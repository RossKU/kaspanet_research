import QuHash.Kaspa.Block

/-! # Rollback: per-block undo journals and reorgs

A MuHash state has constant size. A QuHash state holds the whole queue, so a
node that must follow reorgs keeps an undo journal per block. This file
defines the journal produced while applying a block and proves that undoing
it restores the previous node state exactly: the paper's full queue state
(head, events, tail, length and the minus-count index) and the UTXO database.

The queue journal has one entry per endpoint action of the paper's updater
(`Cost.updatePlan`). An `appended` entry records the appended event and the
previous tail and length. A `consumed` entry records the event taken from the
head, the previous head, the previous length and the previous minus count of
its key. A rotation is a `consumed` entry followed by an `appended` entry.
Hashes are not inverted: the previous head and tail are stored. With these
fields the undo is exact for every state, without assuming the consistency
invariant. The database journal stores the previous value at each touched
outpoint.

Main results:

* `undoEntry_perform`: one action is undone exactly.
* `undo_applyDiff`, `undo_applyBlock`: `undo (apply n d) journal = n`.
* `journal_size`, `blockJournal_size`: at most `13·|R| + |A|` queue entries
  and `|R| + |A|` database entries. The constant 13 is the paper's per-edit
  bound (`Cost.worstCaseUpdate`: one append plus at most six inspections,
  each a pop and possibly a rotation append).
* `undoChain_applyChainJ`, `undo_suffix`: undoing `k` journals returns to the
  common ancestor.
* `reorg_eq`, `reorg_suffix`: undoing `k` blocks and applying `k'` others
  equals applying the new chain from the common ancestor, including the new
  journals. `reorg_inv`: the node invariant holds after a legal reorg.
-/

namespace QuHash.Kaspa

open Auth Binding

variable {R O α D : Type}

/-- Undo information for one endpoint action of the paper's updater. -/
inductive Entry (α D : Type) where
  | appended (e : Event α) (oldTail : D) (oldLength : Nat)
  | consumed (e : Event α) (oldHead : D) (oldLength : Nat) (oldCount : Nat)
  | idle

section Queue

variable [DecidableEq α]

def entryOf (s : State α D) : Cost.Action α → Entry α D
  | .append e => .appended e s.tail s.length
  | .pop _ =>
    match s.events with
    | [] => .idle
    | e :: _ => .consumed e s.head s.length (s.counts e.key)

def undoEntry (s : State α D) : Entry α D → State α D
  | .appended e t n =>
    ⟨s.head, s.events.dropLast, t, n,
      fun x => s.counts x - (if e.key = x ∧ e.plus = false then 1 else 0)⟩
  | .consumed e h n c => ⟨h, e :: s.events, s.tail, n, fun x => if e.key = x then c else s.counts x⟩
  | .idle => s

/-- One endpoint action is undone exactly, for every state. -/
theorem undoEntry_perform (H : Hash α D) (s : State α D) (a : Cost.Action α) :
    undoEntry (perform H s a) (entryOf s a) = s := by
  cases s with
  | mk head events tail length counts =>
  cases a with
  | append e =>
    simp only [perform, entryOf, undoEntry, List.dropLast_concat, Nat.add_sub_cancel]
  | pop _ =>
    cases events with
    | nil => rfl
    | cons e q =>
      simp only [perform, entryOf, undoEntry, State.mk.injEq, true_and]
      funext x
      by_cases h : e.key = x
      · subst h; simp
      · simp [h]

/-- Run a plan and record one entry per action, in execution order. -/
def runJ (H : Hash α D) : State α D → List (Cost.Action α) → State α D × List (Entry α D)
  | s, [] => (s, [])
  | s, a :: p =>
    let r := runJ H (perform H s a) p
    (r.1, entryOf s a :: r.2)

/-- Undo a journal: the last entry first. -/
def undoAll (s : State α D) (j : List (Entry α D)) : State α D :=
  j.foldr (fun e acc => undoEntry acc e) s

theorem runJ_fst (H : Hash α D) (s : State α D) (p : List (Cost.Action α)) :
    (runJ H s p).1 = p.foldl (perform H) s := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih => exact ih _

theorem runJ_length (H : Hash α D) (s : State α D) (p : List (Cost.Action α)) :
    (runJ H s p).2.length = p.length := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih => simp [runJ, ih]

theorem undoAll_runJ (H : Hash α D) (s : State α D) (p : List (Cost.Action α)) :
    undoAll (runJ H s p).1 (runJ H s p).2 = s := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    change undoEntry (undoAll (runJ H (perform H s a) p).1 (runJ H (perform H s a) p).2)
      (entryOf s a) = s
    rw [ih, undoEntry_perform]

/-- The paper's update step with its journal. -/
def stepJ (H : Hash α D) (s : State α D) (e : Event α) : State α D × List (Entry α D) :=
  runJ H s (Cost.updatePlan s.events e)

theorem stepJ_fst (H : Hash α D) (s : State α D) (e : Event α) : (stepJ H s e).1 = step H s e :=
  runJ_fst H s _

/-- Journal entries per edit: 1 for an insertion, at most 13 for a deletion. -/
def entryCost (e : Event α) : Nat := if e.plus then 1 else 13

theorem stepJ_length (H : Hash α D) (s : State α D) (e : Event α) :
    (stepJ H s e).2.length ≤ entryCost e := by
  rw [stepJ, runJ_length]
  have len : (Cost.updatePlan s.events e).length = (Cost.updateCosts s.events e).linkHashes := rfl
  cases hp : e.plus with
  | true =>
    have exact := Cost.exactInsert s.events e hp
    simp [entryCost, hp, len, exact]
  | false =>
    have bound := (Cost.worstCaseUpdate s.events e).1
    simp only [entryCost, hp, Bool.false_eq_true, if_false]
    omega

/-- Apply a list of edits, concatenating the per-edit journals. -/
def eventsJ (H : Hash α D) : State α D → List (Event α) → State α D × List (Entry α D)
  | s, [] => (s, [])
  | s, e :: es =>
    let r := stepJ H s e
    let r' := eventsJ H r.1 es
    (r'.1, r.2 ++ r'.2)

theorem eventsJ_fst (H : Hash α D) (s : State α D) (es : List (Event α)) :
    (eventsJ H s es).1 = es.foldl (step H) s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change (eventsJ H (stepJ H s e).1 es).1 = es.foldl (step H) (step H s e)
    rw [ih, stepJ_fst]

theorem undoAll_eventsJ (H : Hash α D) (s : State α D) (es : List (Event α)) :
    undoAll (eventsJ H s es).1 (eventsJ H s es).2 = s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change ((stepJ H s e).2 ++ (eventsJ H (stepJ H s e).1 es).2).foldr
      (fun e acc => undoEntry acc e) (eventsJ H (stepJ H s e).1 es).1 = s
    rw [List.foldr_append]
    change undoAll (undoAll (eventsJ H (stepJ H s e).1 es).1 (eventsJ H (stepJ H s e).1 es).2)
      (stepJ H s e).2 = s
    rw [ih]
    exact undoAll_runJ H s _

theorem eventsJ_length (H : Hash α D) (s : State α D) (es : List (Event α)) :
    (eventsJ H s es).2.length ≤ (es.map entryCost).sum := by
  induction es generalizing s with
  | nil => simp [eventsJ]
  | cons e es ih =>
    have here := stepJ_length H s e
    have rest := ih (stepJ H s e).1
    simp only [eventsJ, List.length_append, List.map_cons, List.sum_cons]
    omega

end Queue

/-! ## Node journals -/

/-- The undo journal of one block. -/
structure Journal (R O α D : Type) where
  queue : List (Entry α D)
  db : List (O × Option R)

section NodeJournal

variable [DecidableEq O] [DecidableEq α]

/-- The previous value at every outpoint the diff touches. -/
def dbJournal (V : RecordView R O α) (d : Diff R) (db : O → Option R) : List (O × Option R) :=
  (d.spent.map V.outpoint ++ d.created.map V.outpoint).map fun p => (p, db p)

def restoreDb (db : O → Option R) (j : List (O × Option R)) : O → Option R :=
  j.foldr (fun pv f x => if pv.1 = x then pv.2 else f x) db

def applyDiffJ (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) (n : Node R O α D)
    (d : Diff R) : Node R O α D × Journal R O α D :=
  let r := eventsJ H n.queue (diffEvents ord V d)
  (⟨r.1, insertRecords V d.created (removeOutpoints V d.spent n.db)⟩,
    ⟨r.2, dbJournal V d n.db⟩)

def undoDiff (n : Node R O α D) (j : Journal R O α D) : Node R O α D :=
  ⟨undoAll n.queue j.queue, restoreDb n.db j.db⟩

omit [DecidableEq α] in
private theorem restoreDb_map (db db' : O → Option R) (ps : List O) (x : O) :
    restoreDb db' (ps.map fun p => (p, db p)) x = if x ∈ ps then db x else db' x := by
  induction ps with
  | nil => simp [restoreDb]
  | cons p ps ih =>
    change (if p = x then db p else restoreDb db' (ps.map fun p => (p, db p)) x) = _
    rw [ih]
    by_cases h : p = x
    · subst h; simp
    · simp [h, Ne.symm h]

theorem applyDiffJ_fst (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) (d : Diff R) : (applyDiffJ ord H V n d).1 = applyDiff ord H V n d := by
  simp only [applyDiffJ, applyDiff, eventsJ_fst]

/-- **Exact undo.** Undoing the journal of a diff restores the full previous
node state, including the queue's minus-count index and the database. No
legality or consistency hypothesis is needed. -/
theorem undo_applyDiff (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) (d : Diff R) :
    undoDiff (applyDiffJ ord H V n d).1 (applyDiffJ ord H V n d).2 = n := by
  cases n with
  | mk queue db =>
  simp only [undoDiff, applyDiffJ, undoAll_eventsJ, dbJournal, Node.mk.injEq, true_and]
  funext x
  rw [restoreDb_map]
  split
  · rfl
  · rename_i hx
    have hs : x ∉ d.spent.map V.outpoint := fun h => hx (List.mem_append_left _ h)
    have hc : x ∉ d.created.map V.outpoint := fun h => hx (List.mem_append_right _ h)
    have none : utxoMap V d.created x = none := by
      apply List.find?_eq_none.mpr
      intro a ha e
      exact hc (List.mem_map.mpr ⟨a, ha, by simpa using e⟩)
    have any : d.spent.any (fun r => V.outpoint r == x) = false := by
      cases h : d.spent.any (fun r => V.outpoint r == x) with
      | false => rfl
      | true =>
        obtain ⟨r, hr, e⟩ := List.any_eq_true.mp h
        exact absurd (List.mem_map.mpr ⟨r, hr, by simpa using e⟩) hs
    simp [insertRecords, removeOutpoints, none, any]

omit [DecidableEq O] [DecidableEq α] in
theorem diffEvents_cost (ord : KeyOrder α) (V : RecordView R O α) (d : Diff R) :
    ((diffEvents ord V d).map entryCost).sum = 13 * d.spent.length + d.created.length := by
  have hs := (ord.sort_perm (d.spent.map V.rid)).length_eq
  have hc := (ord.sort_perm (d.created.map V.rid)).length_eq
  simp only [List.length_map] at hs hc
  have minus : ∀ xs : List α,
      ((xs.map (fun x => (⟨x, false⟩ : Event α))).map entryCost).sum = 13 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, entryCost, List.length_cons]; simp; omega
  have plus : ∀ xs : List α,
      ((xs.map (fun x => (⟨x, true⟩ : Event α))).map entryCost).sum = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, entryCost, List.length_cons]; simp; omega
  have app : ∀ l l' : List Nat, (l ++ l').sum = l.sum + l'.sum := by
    intro l l'
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.cons_append, List.sum_cons, ih]; omega
  rw [diffEvents, List.map_append, app, minus, plus, hs, hc]

/-- **Journal size.** At most `13·|R| + |A|` queue entries and exactly
`|R| + |A|` database entries, each of constant size. -/
theorem journal_size (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) (d : Diff R) :
    let j := (applyDiffJ ord H V n d).2
    j.queue.length ≤ 13 * d.spent.length + d.created.length ∧
      j.db.length = d.spent.length + d.created.length := by
  refine ⟨?_, by simp [applyDiffJ, dbJournal]⟩
  have h := eventsJ_length H n.queue (diffEvents ord V d)
  rw [diffEvents_cost] at h
  exact h

/-! ## Blocks, chains and reorgs -/

section Chains

variable [DecidableEq R]

def applyBlockJ (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) (n : Node R O α D)
    (b : Block R) : Node R O α D × Journal R O α D :=
  applyDiffJ ord H V n b.net

theorem undo_applyBlock (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) (b : Block R) :
    (applyBlockJ ord H V n b).1 = applyBlock ord H V n b ∧
      undoDiff (applyBlockJ ord H V n b).1 (applyBlockJ ord H V n b).2 = n :=
  ⟨applyDiffJ_fst ord H V n b.net, undo_applyDiff ord H V n b.net⟩

theorem blockJournal_size (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) (b : Block R) :
    let j := (applyBlockJ ord H V n b).2
    j.queue.length ≤ 13 * b.spent.length + b.created.length ∧
      j.db.length ≤ b.spent.length + b.created.length := by
  obtain ⟨hq, hd⟩ := journal_size ord H V n b.net
  have ls : b.net.spent.length ≤ b.spent.length := List.length_filter_le _ _
  have lc : b.net.created.length ≤ b.created.length := List.length_filter_le _ _
  exact ⟨by simp only [applyBlockJ] at hq ⊢; omega, by simp only [applyBlockJ] at hd ⊢; omega⟩

def applyChain (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) (n : Node R O α D)
    (bs : List (Block R)) : Node R O α D :=
  bs.foldl (applyBlock ord H V) n

/-- Apply blocks in order, keeping one journal per block. -/
def applyChainJ (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) :
    Node R O α D → List (Block R) → Node R O α D × List (Journal R O α D)
  | n, [] => (n, [])
  | n, b :: bs =>
    let r := applyBlockJ ord H V n b
    let r' := applyChainJ ord H V r.1 bs
    (r'.1, r.2 :: r'.2)

/-- Undo journals, the last block first. -/
def undoChain (n : Node R O α D) (js : List (Journal R O α D)) : Node R O α D :=
  js.foldr (fun j acc => undoDiff acc j) n

variable (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)

theorem applyChainJ_fst (n : Node R O α D) (bs : List (Block R)) :
    (applyChainJ ord H V n bs).1 = applyChain ord H V n bs := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    change (applyChainJ ord H V (applyBlockJ ord H V n b).1 bs).1 = applyChain ord H V (applyBlock ord H V n b) bs
    rw [ih, (undo_applyBlock ord H V n b).1]

theorem applyChainJ_length (n : Node R O α D) (bs : List (Block R)) :
    (applyChainJ ord H V n bs).2.length = bs.length := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih => simp [applyChainJ, ih]

theorem applyChainJ_append (n : Node R O α D) (bs cs : List (Block R)) :
    applyChainJ ord H V n (bs ++ cs) =
      ((applyChainJ ord H V (applyChainJ ord H V n bs).1 cs).1,
        (applyChainJ ord H V n bs).2 ++ (applyChainJ ord H V (applyChainJ ord H V n bs).1 cs).2) := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih => simp [applyChainJ, ih]

/-- Undoing all journals of a chain returns to its starting node. -/
theorem undoChain_applyChainJ (n : Node R O α D) (bs : List (Block R)) :
    undoChain (applyChainJ ord H V n bs).1 (applyChainJ ord H V n bs).2 = n := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    change undoDiff (undoChain (applyChainJ ord H V (applyBlockJ ord H V n b).1 bs).1
      (applyChainJ ord H V (applyBlockJ ord H V n b).1 bs).2) (applyBlockJ ord H V n b).2 = n
    rw [ih]
    exact (undo_applyBlock ord H V n b).2

/-- Undoing the last `k = |old|` journals of `pre ++ old` returns to the
common ancestor, the node after `pre`. -/
theorem undo_suffix (n : Node R O α D) (pre old : List (Block R)) :
    let r := applyChainJ ord H V n (pre ++ old)
    undoChain r.1 (r.2.drop pre.length) = applyChain ord H V n pre := by
  simp only [applyChainJ_append]
  rw [List.drop_left' (applyChainJ_length ord H V n pre), undoChain_applyChainJ,
    applyChainJ_fst]

/-- A reorg: undo the kept journals, then apply the new blocks with journals. -/
def reorg (tip : Node R O α D) (js : List (Journal R O α D)) (newBlocks : List (Block R)) :
    Node R O α D × List (Journal R O α D) :=
  applyChainJ ord H V (undoChain tip js) newBlocks

/-- **Reorg.** Undoing the `k` old blocks and applying `k'` new ones gives the
node state and journals of applying the new chain from the common ancestor. -/
theorem reorg_eq (anc : Node R O α D) (old new : List (Block R)) :
    reorg ord H V (applyChainJ ord H V anc old).1 (applyChainJ ord H V anc old).2 new =
      applyChainJ ord H V anc new := by
  simp only [reorg, undoChain_applyChainJ]

/-- The same for a node that keeps journals for its whole chain `pre ++ old`
and rolls back only the last `|old|` blocks. -/
theorem reorg_suffix (n : Node R O α D) (pre old new : List (Block R)) :
    let r := applyChainJ ord H V n (pre ++ old)
    (reorg ord H V r.1 (r.2.drop pre.length) new).1 = applyChain ord H V n (pre ++ new) := by
  simp only [reorg]
  rw [undo_suffix, applyChainJ_fst]
  simp only [applyChain, List.foldl_append]

/-- Legality of each block against the node it is applied to. -/
inductive ChainLegal : Node R O α D → List (Block R) → Prop where
  | nil (n : Node R O α D) : ChainLegal n []
  | cons {n : Node R O α D} {b : Block R} {bs : List (Block R)}
      (here : BlockLegal V n.db b) (rest : ChainLegal (applyBlock ord H V n b) bs) :
      ChainLegal n (b :: bs)

theorem applyChain_inv {n : Node R O α D} {bs : List (Block R)} {η S}
    (inv : NodeInv H V η n S) (legal : ChainLegal ord H V n bs) :
    ∃ η' S', NodeInv H V η' (applyChain ord H V n bs) S' := by
  induction legal generalizing η S with
  | nil => exact ⟨η, S, inv⟩
  | cons here _ ih => exact ih (applyBlock_correct ord H V inv here).1

/-- After a reorg to a legal new chain, the node invariant holds, so the
queue bounds, honest re-import and snapshot binding of `Block.lean` apply. -/
theorem reorg_inv (anc : Node R O α D) (old new : List (Block R)) {η S}
    (inv : NodeInv H V η anc S) (legal : ChainLegal ord H V anc new) :
    ∃ η' S', NodeInv H V η'
      (reorg ord H V (applyChainJ ord H V anc old).1 (applyChainJ ord H V anc old).2 new).1 S' := by
  rw [reorg_eq, applyChainJ_fst]
  exact applyChain_inv ord H V inv legal

end Chains

end NodeJournal

end QuHash.Kaspa
