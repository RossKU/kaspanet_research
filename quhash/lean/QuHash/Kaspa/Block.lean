import QuHash.Kaspa.Records

/-! # Block-level update

The paper models one linear sequence of edits. A Kaspa node applies a block's
UTXO diff at once. This file fixes one canonical order for the queue events of
a diff and proves the per-block guarantees from the paper's per-edit results.

**Modeling choice (ours, not Kaspa consensus).** A diff `(R, A)` is applied as
all removals `-x` with `x` in ascending key order, then all insertions `+x`
in ascending key order, where the key of a record `u` is its queue element
`V.rid u` and the order is a `KeyOrder` on keys (for `BitVec` keys: numeric
order of the big-endian value). A record that is created and spent in the same
block is netted out (`Block.net`): it contributes no queue event and is never
written to the UTXO database.

Main results:

* `diffEvents_perm`, `applyDiff_perm`, `applyDiff_sets`: the result depends
  only on the previous node state and on `R`, `A` as sets.
* `applyDiff_db`: the new database is `(db \ R) ∪ A` at the record level.
* `applyDiff_correct`: under `DiffLegal`, the node invariant (paper `History`
  plus database consistency) is preserved, and the decoded set becomes
  `diffSet V S d = (S \ rid R) ∪ rid A`.
* `applyDiff_queue`: the queue invariants after a block, including the
  length bound `≤ 2n` (`QuHash.queue_length`).
* `node_snapshot_complete`, `node_snapshot_binding`, `block_snapshot_binding`:
  completeness and binding of the record-level snapshot after a block.
* `applyBlock_correct`, `applyBlock_perm`, `net_drops_intra`: raw blocks with intra-block
  create-and-spend.
-/

namespace QuHash.Kaspa

open Auth Binding

/-- A linear order on queue keys given by a Boolean `≤`. -/
structure KeyOrder (α : Type) where
  le : α → α → Bool
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  total : ∀ a b, (le a b || le b a) = true
  antisymm : ∀ a b, le a b = true → le b a = true → a = b

/-- Numeric order of the unsigned value of a fixed-width key. -/
def KeyOrder.bitVec (bits : Nat) : KeyOrder (BitVec bits) where
  le x y := decide (x.toNat ≤ y.toNat)
  trans := by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
  total := by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  antisymm := by
    intro a b h1 h2
    apply BitVec.eq_of_toNat_eq
    simp only [decide_eq_true_eq] at *
    omega

namespace KeyOrder

variable {α : Type} (ord : KeyOrder α)

def sort (xs : List α) : List α := xs.mergeSort ord.le

theorem sort_perm (xs : List α) : (ord.sort xs).Perm xs := List.mergeSort_perm xs ord.le

theorem sort_sorted (xs : List α) : (ord.sort xs).Pairwise (fun a b => ord.le a b = true) :=
  List.sorted_mergeSort ord.trans ord.total xs

/-- Two sorted permutations of each other are equal. -/
theorem sorted_perm_eq {l l' : List α} (hl : l.Pairwise (fun a b => ord.le a b = true))
    (hl' : l'.Pairwise (fun a b => ord.le a b = true)) (p : l.Perm l') : l = l' := by
  induction l generalizing l' with
  | nil => exact p.nil_eq
  | cons a l ih =>
    cases l' with
    | nil => exact absurd p.length_eq (by simp)
    | cons b l' =>
      rw [List.pairwise_cons] at hl hl'
      have ab : a = b := by
        have ha := p.mem_iff.mp (List.mem_cons_self (a := a) (l := l))
        have hb := p.mem_iff.mpr (List.mem_cons_self (a := b) (l := l'))
        rcases List.mem_cons.mp ha with e | ha
        · exact e
        rcases List.mem_cons.mp hb with e | hb
        · exact e.symm
        exact ord.antisymm a b (hl.1 b hb) (hl'.1 a ha)
      subst ab
      rw [ih hl.2 hl'.2 p.cons_inv]

theorem sort_eq_of_perm {xs ys : List α} (p : xs.Perm ys) : ord.sort xs = ord.sort ys :=
  ord.sorted_perm_eq (ord.sort_sorted xs) (ord.sort_sorted ys)
    ((ord.sort_perm xs).trans (p.trans (ord.sort_perm ys).symm))

theorem mem_sort {xs : List α} {x : α} : x ∈ ord.sort xs ↔ x ∈ xs := (ord.sort_perm xs).mem_iff

end KeyOrder

section ListFacts

variable {β : Type}

theorem perm_of_nodup_of_mem [DecidableEq β] {l l' : List β} (h : l.Nodup) (h' : l'.Nodup)
    (same : ∀ x, x ∈ l ↔ x ∈ l') : l.Perm l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact .nil
    | cons y ys => exact absurd ((same y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    have hx : x ∈ l' := (same x).mp List.mem_cons_self
    refine (List.Perm.cons x (ih h.2 (h'.erase x) ?_)).trans (List.perm_cons_erase hx).symm
    intro y
    rw [List.Nodup.mem_erase_iff h']
    constructor
    · intro hy
      exact ⟨fun e => h.1 (e ▸ hy), (same y).mp (List.mem_cons_of_mem _ hy)⟩
    · rintro ⟨ne, hy⟩
      rcases List.mem_cons.mp ((same y).mpr hy) with e | hy'
      · exact absurd e ne
      · exact hy'

theorem nodup_append_of {l l' : List β} (h : l.Nodup) (h' : l'.Nodup)
    (disj : ∀ a ∈ l, a ∉ l') : (l ++ l').Nodup :=
  List.pairwise_append.mpr ⟨h, h', fun a ha _ hb e => disj a ha (e ▸ hb)⟩

theorem nodup_filter {l : List β} (p : β → Bool) (h : l.Nodup) : (l.filter p).Nodup :=
  List.Nodup.sublist List.filter_sublist h

theorem nodup_map_filter {γ : Type} {l : List β} (f : β → γ) (p : β → Bool)
    (h : (l.map f).Nodup) : ((l.filter p).map f).Nodup :=
  List.Nodup.sublist (List.filter_sublist.map f) h

end ListFacts

variable {R O α D : Type}

/-- A netted UTXO diff: records spent and records created. -/
structure Diff (R : Type) where
  spent : List R
  created : List R

/-- The canonical queue events of a diff: removals in ascending key order,
then insertions in ascending key order. -/
def diffEvents (ord : KeyOrder α) (V : RecordView R O α) (d : Diff R) : List (Event α) :=
  (ord.sort (d.spent.map V.rid)).map (fun x => ⟨x, false⟩) ++
    (ord.sort (d.created.map V.rid)).map (fun x => ⟨x, true⟩)

/-- Full node state: the paper's queue state (head, events, tail, length and
the minus-count index) and the UTXO database keyed by outpoint. -/
structure Node (R O α D : Type) where
  queue : State α D
  db : O → Option R

section Apply

variable [DecidableEq O] [DecidableEq α]

def removeOutpoints (V : RecordView R O α) (rs : List R) (db : O → Option R) : O → Option R :=
  fun p => if rs.any (fun r => V.outpoint r == p) then none else db p

def insertRecords (V : RecordView R O α) (as : List R) (db : O → Option R) : O → Option R :=
  fun p => match utxoMap V as p with
    | some a => some a
    | none => db p

def applyDiff (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) (n : Node R O α D)
    (d : Diff R) : Node R O α D :=
  ⟨(diffEvents ord V d).foldl (step H) n.queue,
    insertRecords V d.created (removeOutpoints V d.spent n.db)⟩

/-- The decoded set after a diff: `(S \ rid R) ∪ rid A`. -/
def diffSet (V : RecordView R O α) (S : α → Bool) (d : Diff R) : α → Bool :=
  fun x => decide (x ∈ d.created.map V.rid) || (S x && !decide (x ∈ d.spent.map V.rid))

/-! ## Order independence -/

omit [DecidableEq O] [DecidableEq α] in
theorem diffEvents_perm (ord : KeyOrder α) (V : RecordView R O α) {d d' : Diff R}
    (hs : d.spent.Perm d'.spent) (hc : d.created.Perm d'.created) :
    diffEvents ord V d = diffEvents ord V d' := by
  simp only [diffEvents, ord.sort_eq_of_perm (hs.map V.rid), ord.sort_eq_of_perm (hc.map V.rid)]

private theorem any_perm {l l' : List R} (p : l.Perm l') (f : R → Bool) : l.any f = l'.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, fx⟩ => ⟨x, p.mem_iff.mp hx, fx⟩, fun ⟨x, hx, fx⟩ => ⟨x, p.mem_iff.mpr hx, fx⟩⟩

omit [DecidableEq α] in
private theorem utxoMap_perm (V : RecordView R O α) {l l' : List R} (p : l.Perm l')
    (h : (l.map V.outpoint).Nodup) : utxoMap V l = utxoMap V l' := by
  have h' : (l'.map V.outpoint).Nodup := ((p.map V.outpoint).nodup_iff).mp h
  funext q
  apply Option.ext
  intro u
  change utxoMap V l q = some u ↔ utxoMap V l' q = some u
  rw [utxoMap, utxoMap, find_key_spec h, find_key_spec h', p.mem_iff]

/-- **Order independence.** The node state after a diff depends only on the
previous node state and on the lists of spent and created records up to
permutation. Unique outpoints among created records are part of legality. -/
theorem applyDiff_perm (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) {d d' : Diff R} (hs : d.spent.Perm d'.spent)
    (hc : d.created.Perm d'.created) (unique : (d.created.map V.outpoint).Nodup) :
    applyDiff ord H V n d = applyDiff ord H V n d' := by
  simp only [applyDiff, diffEvents_perm ord V hs hc]
  congr 1
  funext q
  simp only [insertRecords, removeOutpoints, utxoMap_perm V hc unique, any_perm hs]

/-- **Set dependence.** For duplicate-free lists only the record sets matter. -/
theorem applyDiff_sets [DecidableEq R] (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) {d d' : Diff R} (ns : d.spent.Nodup) (ns' : d'.spent.Nodup)
    (nc : d.created.Nodup) (nc' : d'.created.Nodup)
    (sameSpent : ∀ u, u ∈ d.spent ↔ u ∈ d'.spent)
    (sameCreated : ∀ u, u ∈ d.created ↔ u ∈ d'.created)
    (unique : (d.created.map V.outpoint).Nodup) :
    applyDiff ord H V n d = applyDiff ord H V n d' :=
  applyDiff_perm ord H V n (perm_of_nodup_of_mem ns ns' sameSpent)
    (perm_of_nodup_of_mem nc nc' sameCreated) unique

end Apply

/-! ## Legality and the node invariant -/

/-- Legality of a netted diff against the database: spent records are live
and distinct, created records have fresh distinct outpoints and distinct
digests, and no created digest is live after the removals. -/
structure DiffLegal (V : RecordView R O α) (db : O → Option R) (d : Diff R) : Prop where
  spentNodup : d.spent.Nodup
  spentLive : ∀ r ∈ d.spent, db (V.outpoint r) = some r
  createdOutpoints : (d.created.map V.outpoint).Nodup
  createdFresh : ∀ a ∈ d.created, db (V.outpoint a) = none
  createdDigests : (d.created.map V.rid).Nodup
  createdNotLive : ∀ a ∈ d.created, ∀ p u, db p = some u → u ∉ d.spent → V.rid u ≠ V.rid a

/-- The node invariant: the queue is a legal history of the paper with decoded
set `S`, the database is keyed by outpoint, `S` is the digest image of the
database, and live digests identify live records. -/
structure NodeInv [DecidableEq α] (H : Hash α D) (V : RecordView R O α) (η : List (Event α))
    (n : Node R O α D) (S : α → Bool) : Prop where
  history : History H η n.queue S
  keyed : ∀ p u, n.db p = some u → V.outpoint u = p
  members : ∀ x, S x = true ↔ ∃ p u, n.db p = some u ∧ V.rid u = x
  digestInj : ∀ p p' u u', n.db p = some u → n.db p' = some u' → V.rid u = V.rid u' → u = u'

section Correct

variable [DecidableEq O] [DecidableEq α]

def emptyNode (H : Hash α D) : Node R O α D := ⟨init H, fun _ => none⟩

omit [DecidableEq O] in
theorem emptyNode_inv (H : Hash α D) (V : RecordView R O α) :
    NodeInv H V [] (emptyNode H : Node R O α D) (fun _ => false) :=
  ⟨.empty, by simp [emptyNode], by simp [emptyNode], by simp [emptyNode]⟩

omit [DecidableEq O] in
private theorem foldl_minus (xs : List α) (S : α → Bool) :
    (xs.map (fun x => (⟨x, false⟩ : Event α))).foldl editSet S =
      fun y => S y && !decide (y ∈ xs) := by
  induction xs generalizing S with
  | nil => funext y; simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, ih]
    funext y
    by_cases h : x = y
    · subst h; simp [editSet]
    · simp [editSet, h, Ne.symm h]

omit [DecidableEq O] in
private theorem foldl_plus (xs : List α) (S : α → Bool) :
    (xs.map (fun x => (⟨x, true⟩ : Event α))).foldl editSet S =
      fun y => S y || decide (y ∈ xs) := by
  induction xs generalizing S with
  | nil => funext y; simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, ih]
    funext y
    by_cases h : x = y
    · subst h; simp [editSet]
    · simp [editSet, h, Ne.symm h]

omit [DecidableEq O] in
private theorem legal_minus (xs : List α) (S : α → Bool) (nd : xs.Nodup)
    (live : ∀ x ∈ xs, S x = true) :
    LegalFrom S (xs.map (fun x => (⟨x, false⟩ : Event α))) := by
  induction xs generalizing S with
  | nil => trivial
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    refine ⟨live x List.mem_cons_self, ih _ nd.2 fun y hy => ?_⟩
    have ne : x ≠ y := fun e => nd.1 (e ▸ hy)
    simpa [editSet, ne] using live y (List.mem_cons_of_mem _ hy)

omit [DecidableEq O] in
private theorem legal_plus (xs : List α) (S : α → Bool) (nd : xs.Nodup)
    (dead : ∀ x ∈ xs, S x = false) :
    LegalFrom S (xs.map (fun x => (⟨x, true⟩ : Event α))) := by
  induction xs generalizing S with
  | nil => trivial
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    refine ⟨dead x List.mem_cons_self, ih _ nd.2 fun y hy => ?_⟩
    have ne : x ≠ y := fun e => nd.1 (e ▸ hy)
    simpa [editSet, ne] using dead y (List.mem_cons_of_mem _ hy)

omit [DecidableEq O] in
/-- A legal continuation extends a paper history. -/
theorem history_extend {H : Hash α D} {η s S} (hist : History H η s S) (δ : List (Event α))
    (legal : LegalFrom S δ) : History H (η ++ δ) (δ.foldl (step H) s) (δ.foldl editSet S) := by
  induction δ generalizing η s S with
  | nil => simpa using hist
  | cons e es ih =>
    have next := ih (hist.snoc e legal.1) legal.2
    simpa [List.append_assoc] using next

omit [DecidableEq O] in
theorem diffEvents_set (ord : KeyOrder α) (V : RecordView R O α) (S : α → Bool) (d : Diff R) :
    (diffEvents ord V d).foldl editSet S = diffSet V S d := by
  rw [diffEvents, List.foldl_append, foldl_minus, foldl_plus]
  funext x
  simp only [diffSet, ord.mem_sort]
  cases S x <;> cases decide (x ∈ d.created.map V.rid) <;> simp

/-- Record-level effect: the new database is the old one minus the spent
records, plus the created records. -/
theorem applyDiff_db [DecidableEq R] (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n : Node R O α D} {d : Diff R} {η S} (inv : NodeInv H V η n S)
    (legal : DiffLegal V n.db d) (p : O) (u : R) :
    (applyDiff ord H V n d).db p = some u ↔
      (u ∈ d.created ∧ V.outpoint u = p) ∨ (n.db p = some u ∧ u ∉ d.spent) := by
  simp only [applyDiff, insertRecords, removeOutpoints]
  constructor
  · intro h
    cases hm : utxoMap V d.created p with
    | some a =>
      simp only [hm, Option.some.injEq] at h
      subst h
      exact Or.inl ((find_key_spec legal.createdOutpoints p a).mp hm)
    | none =>
      simp only [hm] at h
      by_cases ha : d.spent.any (fun r => V.outpoint r == p) = true
      · simp [ha] at h
      · simp only [ha, Bool.false_eq_true, if_false] at h
        refine Or.inr ⟨h, fun hu => ha ?_⟩
        exact List.any_eq_true.mpr ⟨u, hu, by simp [inv.keyed p u h]⟩
  · rintro (⟨hu, hp⟩ | ⟨hdb, hu⟩)
    · have hm : utxoMap V d.created p = some u :=
        (find_key_spec legal.createdOutpoints p u).mpr ⟨hu, hp⟩
      simp [hm]
    · have hm : utxoMap V d.created p = none := by
        cases hm : utxoMap V d.created p with
        | none => rfl
        | some a =>
          obtain ⟨ha, hp⟩ := (find_key_spec legal.createdOutpoints p a).mp hm
          have fresh := legal.createdFresh a ha
          rw [hp, hdb] at fresh
          cases fresh
      have hany : d.spent.any (fun r => V.outpoint r == p) = false := by
        cases hany : d.spent.any (fun r => V.outpoint r == p) with
        | false => rfl
        | true =>
          obtain ⟨r, hr, hrp⟩ := List.any_eq_true.mp hany
          have live := legal.spentLive r hr
          rw [show V.outpoint r = p by simpa using hrp, hdb] at live
          cases Option.some.inj live
          exact absurd hr hu
      simp [hm, hany, hdb]

/-- **Per-block correctness.** A legal diff preserves the node invariant. The
queue history is extended by the canonical events and the decoded set becomes
`(S \ rid R) ∪ rid A`. -/
theorem applyDiff_correct [DecidableEq R] (ord : KeyOrder α) (H : Hash α D)
    (V : RecordView R O α) {n : Node R O α D} {d : Diff R} {η S} (inv : NodeInv H V η n S)
    (legal : DiffLegal V n.db d) :
    NodeInv H V (η ++ diffEvents ord V d) (applyDiff ord H V n d) (diffSet V S d) := by
  have db := applyDiff_db ord H V inv legal
  -- spent digests: distinct and live
  have spentDigests : (d.spent.map V.rid).Nodup :=
    nodup_map_of_inj legal.spentNodup fun a ha b hb e =>
      inv.digestInj _ _ a b (legal.spentLive a ha) (legal.spentLive b hb) e
  have spentLive : ∀ x ∈ d.spent.map V.rid, S x = true := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact (inv.members _).mpr ⟨_, r, legal.spentLive r hr, rfl⟩
  have legalEvents : LegalFrom S (diffEvents ord V d) := by
    rw [diffEvents, legalFrom_append, foldl_minus]
    refine ⟨legal_minus _ S (((ord.sort_perm _).nodup_iff).mpr spentDigests)
      (fun x hx => spentLive x (ord.mem_sort.mp hx)), ?_⟩
    refine legal_plus _ _ (((ord.sort_perm _).nodup_iff).mpr legal.createdDigests) ?_
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (ord.mem_sort.mp hx)
    simp only [ord.mem_sort, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    cases hS : S (V.rid a) with
    | false => exact Or.inl rfl
    | true =>
      obtain ⟨p, u, hu, hr⟩ := (inv.members _).mp hS
      by_cases us : u ∈ d.spent
      · exact Or.inr (List.mem_map.mpr ⟨u, us, hr⟩)
      · exact absurd hr (legal.createdNotLive a ha p u hu us)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := history_extend inv.history _ legalEvents
    rwa [diffEvents_set] at h
  · intro p u hu
    rcases (db p u).mp hu with ⟨_, hp⟩ | ⟨hdb, _⟩
    · exact hp
    · exact inv.keyed p u hdb
  · intro x
    simp only [diffSet, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro (hx | ⟨hS, hx⟩)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact ⟨_, a, (db _ a).mpr (Or.inl ⟨ha, rfl⟩), rfl⟩
      · obtain ⟨p, u, hu, rfl⟩ := (inv.members _).mp hS
        exact ⟨p, u, (db p u).mpr (Or.inr ⟨hu, fun us => hx (List.mem_map_of_mem us)⟩), rfl⟩
    · rintro ⟨p, u, hu, rfl⟩
      rcases (db p u).mp hu with ⟨ha, _⟩ | ⟨hdb, us⟩
      · exact Or.inl (List.mem_map_of_mem ha)
      · refine Or.inr ⟨(inv.members _).mpr ⟨p, u, hdb, rfl⟩, fun hx => ?_⟩
        obtain ⟨r, hr, e⟩ := List.mem_map.mp hx
        have same := inv.digestInj _ _ r u (legal.spentLive r hr) hdb e
        exact us (same ▸ hr)
  · intro p p' u u' hu hu' e
    rcases (db p u).mp hu with ⟨ha, _⟩ | ⟨hdb, us⟩ <;>
      rcases (db p' u').mp hu' with ⟨ha', _⟩ | ⟨hdb', us'⟩
    · exact nodup_map_inj legal.createdDigests ha ha' e
    · exact absurd e.symm (legal.createdNotLive u ha p' u' hdb' us')
    · exact absurd e (legal.createdNotLive u' ha' p u hdb us)
    · exact inv.digestInj p p' u u' hdb hdb' e

variable [DecidableEq D]

/-- The paper's queue guarantees after a legal diff: the length bound
`≤ 2n`, the sign-alternation invariant, consistency of the cached fields and
the minus-count index, the decoded set, and exact honest re-import. -/
theorem applyDiff_queue [DecidableEq R] (ord : KeyOrder α) (H : Hash α D)
    (V : RecordView R O α) {n : Node R O α D} {d : Diff R} {η S} (inv : NodeInv H V η n S)
    (legal : DiffLegal V n.db d) :
    let q := (applyDiff ord H V n d).queue
    q.events.length ≤ 2 * Bridge.size q.events ∧ valid q.events ∧
      live q.events = diffSet V S d ∧ Consistent H q ∧
      importOpening H (commit H q) (opening q) = some (diffSet V S d, q) := by
  have hist := (applyDiff_correct ord H V inv legal).history
  have imp := honest_import hist
  exact ⟨queue_length hist, (importOpening_spec.mp imp).1, history_live hist,
    history_consistent hist, imp⟩

/-! ## Snapshots of a node -/

/-- A duplicate-free list of exactly the records in the database. -/
def Enumerates (V : RecordView R O α) (db : O → Option R) (rs : List R) : Prop :=
  rs.Nodup ∧ ∀ p u, db p = some u ↔ u ∈ rs ∧ V.outpoint u = p

omit [DecidableEq O] [DecidableEq D] in
theorem emptyNode_enumerates (H : Hash α D) (V : RecordView R O α) :
    Enumerates V (emptyNode H : Node R O α D).db [] :=
  ⟨List.nodup_nil, by simp [emptyNode]⟩

omit [DecidableEq O] [DecidableEq D] in
theorem enumerates_match {H : Hash α D} {V : RecordView R O α} {η n S rs}
    (inv : NodeInv H V η n S) (en : Enumerates V n.db rs) : RecordsMatch V S rs := by
  have inDb : ∀ u ∈ rs, n.db (V.outpoint u) = some u := fun u hu => (en.2 _ u).mpr ⟨hu, rfl⟩
  refine ⟨fun x hx => ?_, fun u hu => ?_, ?_, ?_⟩
  · obtain ⟨p, u, hu, rfl⟩ := (inv.members x).mp hx
    exact ⟨u, ((en.2 p u).mp hu).1, rfl⟩
  · exact (inv.members _).mpr ⟨_, u, inDb u hu, rfl⟩
  · exact nodup_map_of_inj en.1 fun a ha b hb e => inv.digestInj _ _ a b (inDb a ha) (inDb b hb) e
  · refine nodup_map_of_inj en.1 fun a ha b hb e => ?_
    have h := inDb b hb
    rw [← e, inDb a ha] at h
    exact Option.some.inj h

omit [DecidableEq D] in
theorem enumerates_applyDiff [DecidableEq R] (ord : KeyOrder α) (H : Hash α D)
    (V : RecordView R O α) {n : Node R O α D} {d : Diff R} {η S rs} (inv : NodeInv H V η n S)
    (legal : DiffLegal V n.db d) (en : Enumerates V n.db rs) :
    Enumerates V (applyDiff ord H V n d).db (rs.filter (fun u => decide (u ∉ d.spent)) ++ d.created) := by
  have db := applyDiff_db ord H V inv legal
  refine ⟨nodup_append_of (nodup_filter _ en.1) (nodup_of_nodup_map legal.createdOutpoints) ?_, ?_⟩
  · intro a ha hc
    have inDb := (en.2 _ a).mpr ⟨(List.mem_filter.mp ha).1, rfl⟩
    rw [legal.createdFresh a hc] at inDb
    cases inDb
  · intro p u
    rw [db, List.mem_append, List.mem_filter]
    constructor
    · rintro (⟨hu, hp⟩ | ⟨hdb, us⟩)
      · exact ⟨Or.inr hu, hp⟩
      · obtain ⟨hu, hp⟩ := (en.2 p u).mp hdb
        exact ⟨Or.inl ⟨hu, by simpa using us⟩, hp⟩
    · rintro ⟨⟨hu, us⟩ | hu, hp⟩
      · exact Or.inr ⟨(en.2 p u).mpr ⟨hu, hp⟩, by simpa using us⟩
      · exact Or.inl ⟨hu, hp⟩

/-- **Completeness for a node.** The node's opening and any enumeration of its
database are accepted at the node's commitment. -/
theorem node_snapshot_complete [DecidableEq R] {H : Hash α D} {V : RecordView R O α}
    {η n S rs} (inv : NodeInv H V η n S) (en : Enumerates V n.db rs) :
    importSnapshot H V (commit H n.queue) (opening n.queue) rs = some (S, n.queue) :=
  honest_snapshot inv.history (enumerates_match inv en)

/-- **Binding for a node.** A snapshot accepted at the node's commitment is
the node's own state and database, or the extractor run against the honest
snapshot returns a collision. -/
theorem node_snapshot_binding [DecidableEq R] {H : Hash α D} {V : RecordView R O α}
    {η n S rs₀ o rs A t} (inv : NodeInv H V η n S) (en : Enumerates V n.db rs₀)
    (accept : importSnapshot H V (commit H n.queue) o rs = some (A, t)) :
    (o = opening n.queue ∧ A = S ∧ t = n.queue ∧ ∀ p, utxoMap V rs p = n.db p) ∨
      ∃ c, extractSnapshot H V (opening n.queue) rs₀ o rs = some c ∧ c.Valid H V := by
  have honest := node_snapshot_complete inv en
  rcases snapshot_binding honest accept with ⟨eo, eS, et, _, maps⟩ | found
  · refine Or.inl ⟨eo.symm, eS.symm, et.symm, fun p => ?_⟩
    rw [← maps]
    have m := enumerates_match inv en
    apply Option.ext
    intro u
    change utxoMap V rs₀ p = some u ↔ n.db p = some u
    rw [m.utxoMap_iff, en.2]
  · exact Or.inr found

/-- **Per-block binding.** After a legal diff, a snapshot accepted at the new
header commitment equals the new node state and database, or a collision is
extracted. -/
theorem block_snapshot_binding [DecidableEq R] (ord : KeyOrder α) {H : Hash α D}
    {V : RecordView R O α} {η n S rs₀ d o rs A t} (inv : NodeInv H V η n S)
    (legal : DiffLegal V n.db d) (en : Enumerates V n.db rs₀)
    (accept : importSnapshot H V (commit H (applyDiff ord H V n d).queue) o rs = some (A, t)) :
    let n' := applyDiff ord H V n d
    let rs₁ := rs₀.filter (fun u => decide (u ∉ d.spent)) ++ d.created
    (o = opening n'.queue ∧ A = diffSet V S d ∧ t = n'.queue ∧ ∀ p, utxoMap V rs p = n'.db p) ∨
      ∃ c, extractSnapshot H V (opening n'.queue) rs₁ o rs = some c ∧ c.Valid H V :=
  node_snapshot_binding (applyDiff_correct ord H V inv legal)
    (enumerates_applyDiff ord H V inv legal en) accept

end Correct

/-! ## Raw blocks and intra-block create-and-spend -/

/-- A block's raw UTXO effect, before netting: every record spent and every
record created, in any order. A record may be created and spent in the same
block. -/
structure Block (R : Type) where
  spent : List R
  created : List R

section Raw

variable [DecidableEq R]

/-- Netting: a record both created and spent in the block is dropped from both
sides. It never reaches the queue or the database. -/
def Block.net (b : Block R) : Diff R :=
  ⟨b.spent.filter (fun u => decide (u ∉ b.created)), b.created.filter (fun u => decide (u ∉ b.spent))⟩

theorem net_drops_intra (b : Block R) {u : R} (hs : u ∈ b.spent) (hc : u ∈ b.created) :
    u ∉ b.net.spent ∧ u ∉ b.net.created := by
  simp [Block.net, hs, hc]

theorem net_perm {b b' : Block R} (hs : b.spent.Perm b'.spent) (hc : b.created.Perm b'.created) :
    b.net.spent.Perm b'.net.spent ∧ b.net.created.Perm b'.net.created := by
  constructor
  · have congr : b'.spent.filter (fun u => decide (u ∉ b.created)) =
        b'.spent.filter (fun u => decide (u ∉ b'.created)) :=
      List.filter_congr fun u _ => by simp [hc.mem_iff]
    exact (hs.filter _).trans (congr ▸ List.Perm.refl _)
  · have congr : b'.created.filter (fun u => decide (u ∉ b.spent)) =
        b'.created.filter (fun u => decide (u ∉ b'.spent)) :=
      List.filter_congr fun u _ => by simp [hs.mem_iff]
    exact (hc.filter _).trans (congr ▸ List.Perm.refl _)

variable [DecidableEq O] [DecidableEq α]

def applyBlock (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) (n : Node R O α D)
    (b : Block R) : Node R O α D :=
  applyDiff ord H V n b.net

/-- Order independence for raw blocks. -/
theorem applyBlock_perm (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) {b b' : Block R} (hs : b.spent.Perm b'.spent)
    (hc : b.created.Perm b'.created) (unique : (b.created.map V.outpoint).Nodup) :
    applyBlock ord H V n b = applyBlock ord H V n b' :=
  applyDiff_perm ord H V n (net_perm hs hc).1 (net_perm hs hc).2
    (nodup_map_filter _ _ unique)

/-- Legality of a raw block: each spent record is live or created in the same
block; created records have fresh distinct outpoints and distinct digests not
live after the removals. -/
structure BlockLegal (V : RecordView R O α) (db : O → Option R) (b : Block R) : Prop where
  spentNodup : b.spent.Nodup
  spentSource : ∀ r ∈ b.spent, db (V.outpoint r) = some r ∨ r ∈ b.created
  createdOutpoints : (b.created.map V.outpoint).Nodup
  createdFresh : ∀ a ∈ b.created, db (V.outpoint a) = none
  createdDigests : (b.created.map V.rid).Nodup
  createdNotLive : ∀ a ∈ b.created, ∀ p u, db p = some u → u ∉ b.spent → V.rid u ≠ V.rid a

omit [DecidableEq O] [DecidableEq α] in
theorem BlockLegal.net {V : RecordView R O α} {db : O → Option R} {b : Block R}
    (keyed : ∀ p u, db p = some u → V.outpoint u = p) (legal : BlockLegal V db b) :
    DiffLegal V db b.net := by
  refine ⟨nodup_filter _ legal.spentNodup, ?_, nodup_map_filter _ _ legal.createdOutpoints, ?_,
    nodup_map_filter _ _ legal.createdDigests, ?_⟩
  · intro r hr
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hr
    exact (legal.spentSource r hr).resolve_right (by simpa using hc)
  · intro a ha
    exact legal.createdFresh a (List.mem_filter.mp ha).1
  · intro a ha p u hu us
    have ha' := (List.mem_filter.mp ha).1
    by_cases uc : u ∈ b.created
    · have fresh := legal.createdFresh u uc
      rw [keyed p u hu, hu] at fresh
      cases fresh
    · have us' : u ∉ b.spent := fun h => us (List.mem_filter.mpr ⟨h, by simpa using uc⟩)
      exact legal.createdNotLive a ha' p u hu us'

/-- **Raw-block correctness.** Netting then applying preserves the node
invariant. The new database removes every spent record and adds every created
record that is not also spent in the block. -/
theorem applyBlock_correct (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n : Node R O α D} {b : Block R} {η S} (inv : NodeInv H V η n S)
    (legal : BlockLegal V n.db b) :
    NodeInv H V (η ++ diffEvents ord V b.net) (applyBlock ord H V n b) (diffSet V S b.net) ∧
      ∀ p u, (applyBlock ord H V n b).db p = some u ↔
        (u ∈ b.created ∧ u ∉ b.spent ∧ V.outpoint u = p) ∨ (n.db p = some u ∧ u ∉ b.spent) := by
  have nl := legal.net inv.keyed
  refine ⟨applyDiff_correct ord H V inv nl, fun p u => ?_⟩
  rw [applyBlock, applyDiff_db ord H V inv nl]
  simp only [Block.net, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨⟨hc, hs⟩, hp⟩ | ⟨hdb, hu⟩)
    · exact Or.inl ⟨hc, hs, hp⟩
    · refine Or.inr ⟨hdb, fun hs => hu ⟨hs, fun hc => ?_⟩⟩
      have fresh := legal.createdFresh u hc
      rw [inv.keyed p u hdb, hdb] at fresh
      cases fresh
  · rintro (⟨hc, hs, hp⟩ | ⟨hdb, hs⟩)
    · exact Or.inl ⟨⟨hc, hs⟩, hp⟩
    · exact Or.inr ⟨hdb, fun h => hs h.1⟩

end Raw

end QuHash.Kaspa
