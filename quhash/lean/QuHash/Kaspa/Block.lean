import QuHash.Kaspa.Records

/-! # Block-level update

The paper models one linear sequence of edits. A Kaspa node applies a block's
UTXO diff at once. This file fixes one canonical order for the queue events of
a diff and proves the per-block guarantees from the paper's per-edit results.

**Modeling choice (ours, not Kaspa consensus).** A diff `(R, A)` names the
spent outpoints `R` and the created records `A`. The record removed at a spent
outpoint is the one in the node's database. The diff is applied as all
removals `-x` with `x` in ascending key order, then all insertions `+x` in
ascending key order, where the key of a record `u` is its queue element
`V.rid u` and the order is a `KeyOrder` on keys (for `BitVec` keys: numeric
order of the big-endian value). A created record whose outpoint is spent in
the same block is netted out (`Block.net`): it contributes no queue event and
is never written to the UTXO database.

Main results:

* `diffEvents_perm`, `applyDiff_perm`, `applyDiff_sets`: the result depends
  only on the previous node state and on `R`, `A` as sets.
* `applyDiff_db`: the new database is `(db \ R) ∪ A` at the outpoint level.
* `applyDiff_correct`: under `DiffLegal`, the node invariant (paper `History`
  plus database consistency) is preserved, and the decoded set becomes
  `diffSet V S db d = (S \ rid db[R]) ∪ rid A`.
* `applyDiff_queue`: the queue invariants after a block, including the
  length bound `≤ 2n` (`QuHash.queue_length`).
* `node_snapshot_complete`, `node_snapshot_binding`, `block_snapshot_binding`:
  completeness and binding of the record-level snapshot after a block.
* `checkDiff_iff`, `applyDiff?`: the executable check decides `DiffLegal`
  under the node invariant, and the checked update returns `none` on a diff
  that fails it. `applyDiff?_correct`, `applyDiff?_db`, `applyDiff?_queue`,
  `applyDiff?_perm`, `applyDiff?_sets`, `applyDiff?_snapshot_binding` restate
  the results above for the checked update; `applyDiff?_getD_inv` says that
  no submitted diff breaks the invariant.
* `applyBlock_correct`, `applyBlock_perm`, `net_drops_intra`, `checkBlock_iff`,
  `applyBlock?_correct`: raw blocks with intra-block create-and-spend.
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

/-- A netted UTXO diff: the outpoints it spends and the records it creates.
The spent records are read from the node's database, not from the diff. -/
structure Diff (R O : Type) where
  spent : List O
  created : List R

/-- The records at the spent outpoints, read from the database. -/
def spentRecords (db : O → Option R) (d : Diff R O) : List R := d.spent.filterMap db

theorem mem_spentRecords {db : O → Option R} {d : Diff R O} {u : R} :
    u ∈ spentRecords db d ↔ ∃ p ∈ d.spent, db p = some u := List.mem_filterMap

/-- The canonical queue events of a diff: removals of the database's records
at the spent outpoints in ascending key order, then insertions in ascending
key order. -/
def diffEvents (ord : KeyOrder α) (V : RecordView R O α) (db : O → Option R) (d : Diff R O) :
    List (Event α) :=
  (ord.sort ((spentRecords db d).map V.rid)).map (fun x => ⟨x, false⟩) ++
    (ord.sort (d.created.map V.rid)).map (fun x => ⟨x, true⟩)

/-- Full node state: the paper's queue state (head, events, tail, length and
the minus-count index) and the UTXO database keyed by outpoint. -/
structure Node (R O α D : Type) where
  queue : State α D
  db : O → Option R

section Apply

variable [DecidableEq O] [DecidableEq α]

def removeOutpoints (ps : List O) (db : O → Option R) : O → Option R :=
  fun p => if p ∈ ps then none else db p

def insertRecords (V : RecordView R O α) (as : List R) (db : O → Option R) : O → Option R :=
  fun p => match utxoMap V as p with
    | some a => some a
    | none => db p

/-- The unchecked update. `applyDiff?` below runs `checkDiff` first. -/
def applyDiff (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) (n : Node R O α D)
    (d : Diff R O) : Node R O α D :=
  ⟨(diffEvents ord V n.db d).foldl (step H) n.queue,
    insertRecords V d.created (removeOutpoints d.spent n.db)⟩

/-- The decoded set after a diff: `(S \ rid db[R]) ∪ rid A`, where `db[R]` are
the database's records at the spent outpoints. -/
def diffSet (V : RecordView R O α) (S : α → Bool) (db : O → Option R) (d : Diff R O) : α → Bool :=
  fun x => decide (x ∈ d.created.map V.rid) ||
    (S x && !decide (x ∈ (spentRecords db d).map V.rid))

/-! ## Order independence -/

omit [DecidableEq O] [DecidableEq α] in
theorem diffEvents_perm (ord : KeyOrder α) (V : RecordView R O α) (db : O → Option R)
    {d d' : Diff R O} (hs : d.spent.Perm d'.spent) (hc : d.created.Perm d'.created) :
    diffEvents ord V db d = diffEvents ord V db d' := by
  simp only [diffEvents, spentRecords, ord.sort_eq_of_perm ((hs.filterMap db).map V.rid),
    ord.sort_eq_of_perm (hc.map V.rid)]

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
previous node state and on the lists of spent outpoints and created records up
to permutation. Unique outpoints among created records are part of legality. -/
theorem applyDiff_perm (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) {d d' : Diff R O} (hs : d.spent.Perm d'.spent)
    (hc : d.created.Perm d'.created) (unique : (d.created.map V.outpoint).Nodup) :
    applyDiff ord H V n d = applyDiff ord H V n d' := by
  simp only [applyDiff, diffEvents_perm ord V n.db hs hc]
  congr 1
  funext q
  simp only [insertRecords, removeOutpoints, utxoMap_perm V hc unique, hs.mem_iff]

/-- **Set dependence.** For duplicate-free lists only the sets matter. -/
theorem applyDiff_sets [DecidableEq R] (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) {d d' : Diff R O} (ns : d.spent.Nodup) (ns' : d'.spent.Nodup)
    (nc : d.created.Nodup) (nc' : d'.created.Nodup)
    (sameSpent : ∀ p, p ∈ d.spent ↔ p ∈ d'.spent)
    (sameCreated : ∀ u, u ∈ d.created ↔ u ∈ d'.created)
    (unique : (d.created.map V.outpoint).Nodup) :
    applyDiff ord H V n d = applyDiff ord H V n d' :=
  applyDiff_perm ord H V n (perm_of_nodup_of_mem ns ns' sameSpent)
    (perm_of_nodup_of_mem nc nc' sameCreated) unique

end Apply

/-! ## Legality and the node invariant -/

/-- Legality of a netted diff against the database: spent outpoints are
distinct and present in the database; created records have fresh distinct
outpoints and distinct digests, and no created digest is live after the
removals. -/
structure DiffLegal (V : RecordView R O α) (db : O → Option R) (d : Diff R O) : Prop where
  spentNodup : d.spent.Nodup
  spentLive : ∀ p ∈ d.spent, ∃ u, db p = some u
  createdOutpoints : (d.created.map V.outpoint).Nodup
  createdFresh : ∀ a ∈ d.created, db (V.outpoint a) = none
  createdDigests : (d.created.map V.rid).Nodup
  createdNotLive : ∀ a ∈ d.created, ∀ p u, db p = some u → p ∉ d.spent → V.rid u ≠ V.rid a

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
theorem diffEvents_set (ord : KeyOrder α) (V : RecordView R O α) (S : α → Bool)
    (db : O → Option R) (d : Diff R O) :
    (diffEvents ord V db d).foldl editSet S = diffSet V S db d := by
  rw [diffEvents, List.foldl_append, foldl_minus, foldl_plus]
  funext x
  simp only [diffSet, ord.mem_sort]
  cases S x <;> cases decide (x ∈ d.created.map V.rid) <;> simp

omit [DecidableEq O] [DecidableEq α] in
/-- Distinct keys after a partial lookup, from injectivity on the keys hit. -/
theorem nodup_filterMap_map {f : O → Option R} {g : R → α} {l : List O} (nd : l.Nodup)
    (inj : ∀ p ∈ l, ∀ q ∈ l, ∀ u v, f p = some u → f q = some v → g u = g v → p = q) :
    ((l.filterMap f).map g).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    have rest := ih nd.2 fun p hp q hq =>
      inj p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    cases hx : f x with
    | none => simpa [List.filterMap_cons, hx] using rest
    | some u =>
      rw [List.filterMap_cons, hx, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, rest⟩
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hm
      obtain ⟨q, hq, fq⟩ := List.mem_filterMap.mp hv
      have same := inj x List.mem_cons_self q (List.mem_cons_of_mem _ hq) u v hx fq e.symm
      exact nd.1 (same ▸ hq)

omit [DecidableEq O] in
/-- Under the invariant, a live digest is a spent digest exactly when its
record sits at a spent outpoint. -/
theorem spent_rid_iff {H : Hash α D} {V : RecordView R O α} {η n S}
    (inv : NodeInv H V η n S) (spent : List O) {p : O} {u : R} (hu : n.db p = some u) :
    V.rid u ∈ (spent.filterMap n.db).map V.rid ↔ p ∈ spent := by
  constructor
  · intro hm
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hm
    obtain ⟨q, hq, hqv⟩ := List.mem_filterMap.mp hv
    have same := inv.digestInj q p v u hqv hu e
    subst same
    rw [← inv.keyed q v hqv, inv.keyed p v hu] at hq
    exact hq
  · intro hp
    exact List.mem_map_of_mem (List.mem_filterMap.mpr ⟨p, hp, hu⟩)

/-- Record-level effect: the new database is the old one without the spent
outpoints, plus the created records. -/
theorem applyDiff_db (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n : Node R O α D} {d : Diff R O} (legal : DiffLegal V n.db d) (p : O) (u : R) :
    (applyDiff ord H V n d).db p = some u ↔
      (u ∈ d.created ∧ V.outpoint u = p) ∨ (n.db p = some u ∧ p ∉ d.spent) := by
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
      by_cases hp : p ∈ d.spent
      · simp [hp] at h
      · simp only [hp, if_false] at h
        exact Or.inr ⟨h, hp⟩
  · rintro (⟨hu, hp⟩ | ⟨hdb, hp⟩)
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
      simp [hm, hp, hdb]

/-- **Per-block correctness.** A legal diff preserves the node invariant. The
queue history is extended by the canonical events and the decoded set becomes
`(S \ rid db[R]) ∪ rid A`. -/
theorem applyDiff_correct (ord : KeyOrder α) (H : Hash α D)
    (V : RecordView R O α) {n : Node R O α D} {d : Diff R O} {η S} (inv : NodeInv H V η n S)
    (legal : DiffLegal V n.db d) :
    NodeInv H V (η ++ diffEvents ord V n.db d) (applyDiff ord H V n d) (diffSet V S n.db d) := by
  have db := applyDiff_db ord H V legal
  -- spent digests: distinct and live
  have spentDigests : ((spentRecords n.db d).map V.rid).Nodup :=
    nodup_filterMap_map legal.spentNodup fun p _ q _ u v hu hv e => by
      have same := inv.digestInj p q u v hu hv e
      subst same
      rw [← inv.keyed p u hu, inv.keyed q u hv]
  have spentLive : ∀ x ∈ (spentRecords n.db d).map V.rid, S x = true := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, _, hp⟩ := mem_spentRecords.mp hr
    exact (inv.members _).mpr ⟨p, r, hp, rfl⟩
  have legalEvents : LegalFrom S (diffEvents ord V n.db d) := by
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
      by_cases ps : p ∈ d.spent
      · exact Or.inr (hr ▸ (spent_rid_iff inv d.spent hu).mpr ps)
      · exact absurd hr (legal.createdNotLive a ha p u hu ps)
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
        exact ⟨p, u, (db p u).mpr (Or.inr ⟨hu, fun ps => hx ((spent_rid_iff inv d.spent hu).mpr ps)⟩), rfl⟩
    · rintro ⟨p, u, hu, rfl⟩
      rcases (db p u).mp hu with ⟨ha, _⟩ | ⟨hdb, ps⟩
      · exact Or.inl (List.mem_map_of_mem ha)
      · exact Or.inr ⟨(inv.members _).mpr ⟨p, u, hdb, rfl⟩,
          fun hx => ps ((spent_rid_iff inv d.spent hdb).mp hx)⟩
  · intro p p' u u' hu hu' e
    rcases (db p u).mp hu with ⟨ha, _⟩ | ⟨hdb, ps⟩ <;>
      rcases (db p' u').mp hu' with ⟨ha', _⟩ | ⟨hdb', ps'⟩
    · exact nodup_map_inj legal.createdDigests ha ha' e
    · exact absurd e.symm (legal.createdNotLive u ha p' u' hdb' ps')
    · exact absurd e (legal.createdNotLive u' ha' p u hdb ps)
    · exact inv.digestInj p p' u u' hdb hdb' e

variable [DecidableEq D]

/-- The paper's queue guarantees after a legal diff: the length bound
`≤ 2n`, the sign-alternation invariant, consistency of the cached fields and
the minus-count index, the decoded set, and exact honest re-import. -/
theorem applyDiff_queue (ord : KeyOrder α) (H : Hash α D)
    (V : RecordView R O α) {n : Node R O α D} {d : Diff R O} {η S} (inv : NodeInv H V η n S)
    (legal : DiffLegal V n.db d) :
    let q := (applyDiff ord H V n d).queue
    q.events.length ≤ 2 * Bridge.size q.events ∧ valid q.events ∧
      live q.events = diffSet V S n.db d ∧ Consistent H q ∧
      importOpening H (commit H q) (opening q) = some (diffSet V S n.db d, q) := by
  have hist := (applyDiff_correct ord H V inv legal).history
  have imp := honest_import hist
  exact ⟨queue_length hist, (importOpening_spec.mp imp).1, history_live hist,
    history_consistent hist, imp⟩

/-! ## Snapshots of a node -/

/-- A duplicate-free list of exactly the records in the database. -/
def Enumerates (V : RecordView R O α) (db : O → Option R) (rs : List R) : Prop :=
  rs.Nodup ∧ ∀ p u, db p = some u ↔ u ∈ rs ∧ V.outpoint u = p

/-- The honest record list after a diff. -/
def diffRecords (V : RecordView R O α) (rs : List R) (d : Diff R O) : List R :=
  rs.filter (fun u => decide (V.outpoint u ∉ d.spent)) ++ d.created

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
theorem enumerates_applyDiff (ord : KeyOrder α) (H : Hash α D)
    (V : RecordView R O α) {n : Node R O α D} {d : Diff R O} {rs}
    (legal : DiffLegal V n.db d) (en : Enumerates V n.db rs) :
    Enumerates V (applyDiff ord H V n d).db (diffRecords V rs d) := by
  have db := applyDiff_db ord H V legal
  refine ⟨nodup_append_of (nodup_filter _ en.1) (nodup_of_nodup_map legal.createdOutpoints) ?_, ?_⟩
  · intro a ha hc
    have inDb := (en.2 _ a).mpr ⟨(List.mem_filter.mp ha).1, rfl⟩
    rw [legal.createdFresh a hc] at inDb
    cases inDb
  · intro p u
    rw [db, diffRecords, List.mem_append, List.mem_filter]
    constructor
    · rintro (⟨hu, hp⟩ | ⟨hdb, ps⟩)
      · exact ⟨Or.inr hu, hp⟩
      · obtain ⟨hu, hp⟩ := (en.2 p u).mp hdb
        exact ⟨Or.inl ⟨hu, by simpa [hp] using ps⟩, hp⟩
    · rintro ⟨⟨hu, ps⟩ | hu, hp⟩
      · exact Or.inr ⟨(en.2 p u).mpr ⟨hu, hp⟩, by simpa [hp] using ps⟩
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
    (o = opening n'.queue ∧ A = diffSet V S n.db d ∧ t = n'.queue ∧ ∀ p, utxoMap V rs p = n'.db p) ∨
      ∃ c, extractSnapshot H V (opening n'.queue) (diffRecords V rs₀ d) o rs = some c ∧
        c.Valid H V :=
  node_snapshot_binding (applyDiff_correct ord H V inv legal)
    (enumerates_applyDiff ord H V legal en) accept

end Correct

/-! ## The checked update

`applyDiff` trusts its argument. A node runs `checkDiff` first: `applyDiff?`
returns `none` on a diff that fails the check and leaves the node unchanged.
Under the node invariant the check decides `DiffLegal` (`checkDiff_iff`), so
every main theorem above holds for `applyDiff?` with the legality hypothesis
replaced by acceptance. -/

section Checked

variable [DecidableEq O] [DecidableEq α]

/-- The executable legality check. The last condition is tested against the
queue's live set, which under `NodeInv` is the digest image of the database. -/
def checkDiff (V : RecordView R O α) (n : Node R O α D) (d : Diff R O) : Bool :=
  decide d.spent.Nodup &&
    d.spent.all (fun p => (n.db p).isSome) &&
    decide (d.created.map V.outpoint).Nodup &&
    d.created.all (fun a => (n.db (V.outpoint a)).isNone) &&
    decide (d.created.map V.rid).Nodup &&
    d.created.all (fun a =>
      !live n.queue.events (V.rid a) || decide (V.rid a ∈ (spentRecords n.db d).map V.rid))

omit [DecidableEq O] in
/-- The live-set form of `createdNotLive`. -/
theorem notLive_iff {H : Hash α D} {V : RecordView R O α} {η n S} (inv : NodeInv H V η n S)
    (spent : List O) (created : List R) :
    (∀ a ∈ created, live n.queue.events (V.rid a) = true →
        V.rid a ∈ (spent.filterMap n.db).map V.rid) ↔
      ∀ a ∈ created, ∀ p u, n.db p = some u → p ∉ spent → V.rid u ≠ V.rid a := by
  rw [history_live inv.history]
  constructor
  · intro h a ha p u hu ps e
    have hm := h a ha ((inv.members _).mpr ⟨p, u, hu, e⟩)
    rw [← e] at hm
    exact ps ((spent_rid_iff inv spent hu).mp hm)
  · intro h a ha hS
    obtain ⟨p, u, hu, e⟩ := (inv.members _).mp hS
    by_cases ps : p ∈ spent
    · exact e ▸ (spent_rid_iff inv spent hu).mpr ps
    · exact absurd e (h a ha p u hu ps)

/-- **The check decides legality** for every node satisfying the invariant. -/
theorem checkDiff_iff {H : Hash α D} {V : RecordView R O α} {η n S} (inv : NodeInv H V η n S)
    (d : Diff R O) : checkDiff V n d = true ↔ DiffLegal V n.db d := by
  have nl := notLive_iff inv d.spent d.created
  simp only [checkDiff, spentRecords, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isSome_iff_exists, Option.isNone_iff_eq_none, Bool.or_eq_true, Bool.not_eq_true'] at *
  constructor
  · rintro ⟨⟨⟨⟨⟨sn, sl⟩, co⟩, cf⟩, cd⟩, cl⟩
    refine ⟨sn, sl, co, cf, cd, nl.mp fun a ha hl => ?_⟩
    rcases cl a ha with h | h
    · rw [hl] at h; cases h
    · exact h
  · rintro ⟨sn, sl, co, cf, cd, cl⟩
    refine ⟨⟨⟨⟨⟨sn, sl⟩, co⟩, cf⟩, cd⟩, fun a ha => ?_⟩
    cases hl : live n.queue.events (V.rid a) with
    | false => exact Or.inl rfl
    | true => exact Or.inr (nl.mpr cl a ha hl)

/-- The checked update: `none` on a diff that fails `checkDiff`. -/
def applyDiff? (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) (n : Node R O α D)
    (d : Diff R O) : Option (Node R O α D) :=
  if checkDiff V n d then some (applyDiff ord H V n d) else none

theorem applyDiff?_eq_some {ord : KeyOrder α} {H : Hash α D} {V : RecordView R O α}
    {n n' : Node R O α D} {d : Diff R O} :
    applyDiff? ord H V n d = some n' ↔ checkDiff V n d = true ∧ applyDiff ord H V n d = n' := by
  unfold applyDiff?
  cases checkDiff V n d <;> simp

/-- **Rejection.** A diff that fails the check produces no new node, so the
node keeps its state. -/
theorem applyDiff?_rejected {ord : KeyOrder α} {H : Hash α D} {V : RecordView R O α}
    {n : Node R O α D} {d : Diff R O} (h : checkDiff V n d = false) :
    applyDiff? ord H V n d = none ∧ (applyDiff? ord H V n d).getD n = n := by
  simp [applyDiff?, h]

theorem applyDiff?_eq_none {ord : KeyOrder α} {H : Hash α D} {V : RecordView R O α}
    {n : Node R O α D} {d : Diff R O} {η S} (inv : NodeInv H V η n S) :
    applyDiff? ord H V n d = none ↔ ¬ DiffLegal V n.db d := by
  rw [← checkDiff_iff inv]
  unfold applyDiff?
  cases checkDiff V n d <;> simp

theorem applyDiff?_legal {ord : KeyOrder α} {H : Hash α D} {V : RecordView R O α}
    {n n' : Node R O α D} {d : Diff R O} {η S} (inv : NodeInv H V η n S)
    (ok : applyDiff? ord H V n d = some n') : DiffLegal V n.db d ∧ n' = applyDiff ord H V n d := by
  obtain ⟨c, e⟩ := applyDiff?_eq_some.mp ok
  exact ⟨(checkDiff_iff inv d).mp c, e.symm⟩

/-- `applyDiff_correct` for the checked update. -/
theorem applyDiff?_correct (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n n' : Node R O α D} {d : Diff R O} {η S} (inv : NodeInv H V η n S)
    (ok : applyDiff? ord H V n d = some n') :
    NodeInv H V (η ++ diffEvents ord V n.db d) n' (diffSet V S n.db d) := by
  obtain ⟨legal, rfl⟩ := applyDiff?_legal inv ok
  exact applyDiff_correct ord H V inv legal

/-- **No inconsistent state.** Whatever diff is submitted, the node after the
checked update (the new node, or the old one on rejection) satisfies the
invariant. -/
theorem applyDiff?_getD_inv (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n : Node R O α D} {η S} (inv : NodeInv H V η n S) (d : Diff R O) :
    ∃ η' S', NodeInv H V η' ((applyDiff? ord H V n d).getD n) S' := by
  cases h : applyDiff? ord H V n d with
  | none => exact ⟨η, S, inv⟩
  | some n' => exact ⟨_, _, applyDiff?_correct ord H V inv h⟩

/-- `applyDiff_db` for the checked update. -/
theorem applyDiff?_db (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n n' : Node R O α D} {d : Diff R O} {η S} (inv : NodeInv H V η n S)
    (ok : applyDiff? ord H V n d = some n') (p : O) (u : R) :
    n'.db p = some u ↔ (u ∈ d.created ∧ V.outpoint u = p) ∨ (n.db p = some u ∧ p ∉ d.spent) := by
  obtain ⟨legal, rfl⟩ := applyDiff?_legal inv ok
  exact applyDiff_db ord H V legal p u

/-- `applyDiff_queue` for the checked update. -/
theorem applyDiff?_queue [DecidableEq D] (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n n' : Node R O α D} {d : Diff R O} {η S} (inv : NodeInv H V η n S)
    (ok : applyDiff? ord H V n d = some n') :
    let q := n'.queue
    q.events.length ≤ 2 * Bridge.size q.events ∧ valid q.events ∧
      live q.events = diffSet V S n.db d ∧ Consistent H q ∧
      importOpening H (commit H q) (opening q) = some (diffSet V S n.db d, q) := by
  obtain ⟨legal, rfl⟩ := applyDiff?_legal inv ok
  exact applyDiff_queue ord H V inv legal

omit [DecidableEq O] [DecidableEq α] in
private theorem all_perm {β : Type} {l l' : List β} (p : l.Perm l') (f : β → Bool) : l.all f = l'.all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h x hx => h x (p.mem_iff.mpr hx), fun h x hx => h x (p.mem_iff.mp hx)⟩

theorem checkDiff_perm (V : RecordView R O α) (n : Node R O α D) {d d' : Diff R O}
    (hs : d.spent.Perm d'.spent) (hc : d.created.Perm d'.created) :
    checkDiff V n d = checkDiff V n d' := by
  have ms : ∀ x, x ∈ (spentRecords n.db d).map V.rid ↔ x ∈ (spentRecords n.db d').map V.rid :=
    fun x => ((hs.filterMap n.db).map V.rid).mem_iff
  simp only [checkDiff, ms, all_perm hs, all_perm hc, hs.nodup_iff, (hc.map V.outpoint).nodup_iff,
    (hc.map V.rid).nodup_iff]

/-- **Order independence, checked.** No uniqueness hypothesis is needed: it is
part of the check. -/
theorem applyDiff?_perm (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) {d d' : Diff R O} (hs : d.spent.Perm d'.spent)
    (hc : d.created.Perm d'.created) :
    applyDiff? ord H V n d = applyDiff? ord H V n d' := by
  unfold applyDiff?
  rw [← checkDiff_perm V n hs hc]
  cases h : checkDiff V n d with
  | false => rfl
  | true =>
    have unique : (d.created.map V.outpoint).Nodup := by
      simp only [checkDiff, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.2
    simp [applyDiff_perm ord H V n hs hc unique]

/-- **Set dependence, checked.** -/
theorem applyDiff?_sets [DecidableEq R] (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) {d d' : Diff R O} (ns : d.spent.Nodup) (ns' : d'.spent.Nodup)
    (nc : d.created.Nodup) (nc' : d'.created.Nodup)
    (sameSpent : ∀ p, p ∈ d.spent ↔ p ∈ d'.spent)
    (sameCreated : ∀ u, u ∈ d.created ↔ u ∈ d'.created) :
    applyDiff? ord H V n d = applyDiff? ord H V n d' :=
  applyDiff?_perm ord H V n (perm_of_nodup_of_mem ns ns' sameSpent)
    (perm_of_nodup_of_mem nc nc' sameCreated)

/-- Enumerations carried through the checked update. -/
theorem applyDiff?_enumerates (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n n' : Node R O α D} {d : Diff R O} {η S rs} (inv : NodeInv H V η n S)
    (ok : applyDiff? ord H V n d = some n') (en : Enumerates V n.db rs) :
    Enumerates V n'.db (diffRecords V rs d) := by
  obtain ⟨legal, rfl⟩ := applyDiff?_legal inv ok
  exact enumerates_applyDiff ord H V legal en

/-- `block_snapshot_binding` for the checked update. -/
theorem applyDiff?_snapshot_binding [DecidableEq R] [DecidableEq D] (ord : KeyOrder α)
    {H : Hash α D} {V : RecordView R O α} {η n n' S rs₀ d o rs A t} (inv : NodeInv H V η n S)
    (ok : applyDiff? ord H V n d = some n') (en : Enumerates V n.db rs₀)
    (accept : importSnapshot H V (commit H n'.queue) o rs = some (A, t)) :
    (o = opening n'.queue ∧ A = diffSet V S n.db d ∧ t = n'.queue ∧ ∀ p, utxoMap V rs p = n'.db p) ∨
      ∃ c, extractSnapshot H V (opening n'.queue) (diffRecords V rs₀ d) o rs = some c ∧
        c.Valid H V := by
  obtain ⟨legal, rfl⟩ := applyDiff?_legal inv ok
  exact block_snapshot_binding ord inv legal en accept

end Checked

/-! ## Raw blocks and intra-block create-and-spend -/

/-- A block's raw UTXO effect, before netting: every outpoint spent and every
record created, in any order. An output may be created and spent in the same
block. -/
structure Block (R O : Type) where
  spent : List O
  created : List R

section Raw

variable [DecidableEq O]

/-- Netting: a created record whose outpoint is spent in the same block is
dropped together with that spend. It never reaches the queue or the
database. -/
def Block.net (V : RecordView R O α) (b : Block R O) : Diff R O :=
  ⟨b.spent.filter (fun p => decide (p ∉ b.created.map V.outpoint)),
    b.created.filter (fun u => decide (V.outpoint u ∉ b.spent))⟩

theorem net_drops_intra (V : RecordView R O α) (b : Block R O) {u : R}
    (hs : V.outpoint u ∈ b.spent) (hc : u ∈ b.created) :
    V.outpoint u ∉ (b.net V).spent ∧ u ∉ (b.net V).created := by
  simp only [Block.net, List.mem_filter, decide_eq_true_eq, not_and, Decidable.not_not]
  exact ⟨fun _ => List.mem_map_of_mem hc, fun _ => hs⟩

theorem net_perm (V : RecordView R O α) {b b' : Block R O} (hs : b.spent.Perm b'.spent)
    (hc : b.created.Perm b'.created) :
    (b.net V).spent.Perm (b'.net V).spent ∧ (b.net V).created.Perm (b'.net V).created := by
  constructor
  · have congr : b'.spent.filter (fun p => decide (p ∉ b.created.map V.outpoint)) =
        b'.spent.filter (fun p => decide (p ∉ b'.created.map V.outpoint)) :=
      List.filter_congr fun p _ => by simp [(hc.map V.outpoint).mem_iff]
    exact (hs.filter _).trans (congr ▸ List.Perm.refl _)
  · have congr : b'.created.filter (fun u => decide (V.outpoint u ∉ b.spent)) =
        b'.created.filter (fun u => decide (V.outpoint u ∉ b'.spent)) :=
      List.filter_congr fun u _ => by simp [hs.mem_iff]
    exact (hc.filter _).trans (congr ▸ List.Perm.refl _)

variable [DecidableEq α]

def applyBlock (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) (n : Node R O α D)
    (b : Block R O) : Node R O α D :=
  applyDiff ord H V n (b.net V)

/-- Order independence for raw blocks. -/
theorem applyBlock_perm (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    (n : Node R O α D) {b b' : Block R O} (hs : b.spent.Perm b'.spent)
    (hc : b.created.Perm b'.created) (unique : (b.created.map V.outpoint).Nodup) :
    applyBlock ord H V n b = applyBlock ord H V n b' :=
  applyDiff_perm ord H V n (net_perm V hs hc).1 (net_perm V hs hc).2
    (nodup_map_filter _ _ unique)

/-- Legality of a raw block: spent outpoints are distinct, and each is in the
database or is the outpoint of a record created in the same block; created
records have fresh distinct outpoints and distinct digests not live after the
removals. -/
structure BlockLegal (V : RecordView R O α) (db : O → Option R) (b : Block R O) : Prop where
  spentNodup : b.spent.Nodup
  spentSource : ∀ p ∈ b.spent, (∃ u, db p = some u) ∨ p ∈ b.created.map V.outpoint
  createdOutpoints : (b.created.map V.outpoint).Nodup
  createdFresh : ∀ a ∈ b.created, db (V.outpoint a) = none
  createdDigests : (b.created.map V.rid).Nodup
  createdNotLive : ∀ a ∈ b.created, ∀ p u, db p = some u → p ∉ b.spent → V.rid u ≠ V.rid a

omit [DecidableEq α] in
theorem BlockLegal.net {V : RecordView R O α} {db : O → Option R} {b : Block R O}
    (legal : BlockLegal V db b) : DiffLegal V db (b.net V) := by
  refine ⟨nodup_filter _ legal.spentNodup, ?_, nodup_map_filter _ _ legal.createdOutpoints, ?_,
    nodup_map_filter _ _ legal.createdDigests, ?_⟩
  · intro p hp
    obtain ⟨hp, hc⟩ := List.mem_filter.mp hp
    exact (legal.spentSource p hp).resolve_right (by simpa using hc)
  · intro a ha
    exact legal.createdFresh a (List.mem_filter.mp ha).1
  · intro a ha p u hu ps
    have ha' := (List.mem_filter.mp ha).1
    by_cases pb : p ∈ b.spent
    · have pc : p ∈ b.created.map V.outpoint := Classical.byContradiction fun h =>
        ps (List.mem_filter.mpr ⟨pb, by simpa using h⟩)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp pc
      rw [legal.createdFresh c hc] at hu
      cases hu
    · exact legal.createdNotLive a ha' p u hu pb

/-- **Raw-block correctness.** Netting then applying preserves the node
invariant. The new database removes every spent outpoint and adds every
created record whose outpoint is not also spent in the block. -/
theorem applyBlock_correct (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n : Node R O α D} {b : Block R O} {η S} (inv : NodeInv H V η n S)
    (legal : BlockLegal V n.db b) :
    NodeInv H V (η ++ diffEvents ord V n.db (b.net V)) (applyBlock ord H V n b)
        (diffSet V S n.db (b.net V)) ∧
      ∀ p u, (applyBlock ord H V n b).db p = some u ↔
        (u ∈ b.created ∧ V.outpoint u ∉ b.spent ∧ V.outpoint u = p) ∨
          (n.db p = some u ∧ p ∉ b.spent) := by
  have nl := legal.net
  refine ⟨applyDiff_correct ord H V inv nl, fun p u => ?_⟩
  rw [applyBlock, applyDiff_db ord H V nl]
  simp only [Block.net, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨⟨hc, hs⟩, hp⟩ | ⟨hdb, hu⟩)
    · exact Or.inl ⟨hc, hs, hp⟩
    · refine Or.inr ⟨hdb, fun hs => hu ⟨hs, fun hm => ?_⟩⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      rw [legal.createdFresh c hc] at hdb
      cases hdb
  · rintro (⟨hc, hs, hp⟩ | ⟨hdb, hs⟩)
    · exact Or.inl ⟨⟨hc, hs⟩, hp⟩
    · exact Or.inr ⟨hdb, fun h => hs h.1⟩

/-- The executable check of `BlockLegal`, against the queue's live set. -/
def checkBlock (V : RecordView R O α) (n : Node R O α D) (b : Block R O) : Bool :=
  decide b.spent.Nodup &&
    b.spent.all (fun p => (n.db p).isSome || decide (p ∈ b.created.map V.outpoint)) &&
    decide (b.created.map V.outpoint).Nodup &&
    b.created.all (fun a => (n.db (V.outpoint a)).isNone) &&
    decide (b.created.map V.rid).Nodup &&
    b.created.all (fun a =>
      !live n.queue.events (V.rid a) || decide (V.rid a ∈ (b.spent.filterMap n.db).map V.rid))

theorem checkBlock_iff {H : Hash α D} {V : RecordView R O α} {η n S} (inv : NodeInv H V η n S)
    (b : Block R O) : checkBlock V n b = true ↔ BlockLegal V n.db b := by
  have nl := notLive_iff inv b.spent b.created
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isSome_iff_exists, Option.isNone_iff_eq_none, Bool.or_eq_true, Bool.not_eq_true'] at *
  constructor
  · rintro ⟨⟨⟨⟨⟨sn, sl⟩, co⟩, cf⟩, cd⟩, cl⟩
    refine ⟨sn, sl, co, cf, cd, nl.mp fun a ha hl => ?_⟩
    rcases cl a ha with h | h
    · rw [hl] at h; cases h
    · exact h
  · rintro ⟨sn, sl, co, cf, cd, cl⟩
    refine ⟨⟨⟨⟨⟨sn, sl⟩, co⟩, cf⟩, cd⟩, fun a ha => ?_⟩
    cases hl : live n.queue.events (V.rid a) with
    | false => exact Or.inl rfl
    | true => exact Or.inr (nl.mpr cl a ha hl)

/-- The checked raw-block update. -/
def applyBlock? (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α) (n : Node R O α D)
    (b : Block R O) : Option (Node R O α D) :=
  if checkBlock V n b then some (applyBlock ord H V n b) else none

/-- `applyBlock_correct` for the checked update. -/
theorem applyBlock?_correct (ord : KeyOrder α) (H : Hash α D) (V : RecordView R O α)
    {n n' : Node R O α D} {b : Block R O} {η S} (inv : NodeInv H V η n S)
    (ok : applyBlock? ord H V n b = some n') :
    BlockLegal V n.db b ∧ n' = applyBlock ord H V n b ∧
    NodeInv H V (η ++ diffEvents ord V n.db (b.net V)) n' (diffSet V S n.db (b.net V)) ∧
      ∀ p u, n'.db p = some u ↔
        (u ∈ b.created ∧ V.outpoint u ∉ b.spent ∧ V.outpoint u = p) ∨
          (n.db p = some u ∧ p ∉ b.spent) := by
  unfold applyBlock? at ok
  cases c : checkBlock V n b with
  | false => simp [c] at ok
  | true =>
    simp only [c, if_true, Option.some.injEq] at ok
    subst ok
    have legal := (checkBlock_iff inv b).mp c
    exact ⟨legal, rfl, applyBlock_correct ord H V inv legal⟩

end Raw

end QuHash.Kaspa
