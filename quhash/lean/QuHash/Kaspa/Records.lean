import QuHash.Wire

/-! # Record layer: the snapshot import check

`main.tex` (subsection "Snapshot transfer") describes the check a joining node
runs on a UTXO snapshot. The queue elements are record digests `x = H(u)`.
The node verifies the queue opening against the header commitment and then
requires that

* exactly one supplied record matches each live digest,
* there are no extra records, and
* the live outpoints are distinct.

This file states that check on top of the paper's verifier `importOpening`
(the parsed-opening stage of `Wire.verify`). The record type is abstract. A
`RecordView` exposes its outpoint and its queue element. Instantiations put
`rid u = H (enc u)` (see `wireSnapshot` below and `Kaspa/Encoding.lean`).

Main results:

* `checkRecords_iff`: the executable check decides `RecordsMatch`.
* `honest_snapshot`: completeness for every honest history.
* `RecordsMatch.utxoMap_iff`, `RecordsMatch.functional`: an accepted record
  list is a function from outpoints to records.
* `snapshot_binding`: two accepted snapshots for one commitment agree on the
  opening, the decoded set, the restored state, the record set and the
  outpoint map, or the explicit extractor `extractSnapshot` returns a
  collision, either in the queue hash (via the paper's `extract`) or between
  two record digests.
* `wire_snapshot_binding`: the same statement for the paper's bit-level
  verifier `Wire.verify`, ending in a collision of `H` on bit strings.

At this typed level the queue hash `H` and the record digest `V.rid` are
separate functions, so the record branch is a collision of `V.rid`, not of
`H`. A collision of one hash function is obtained when both are derived from
it: `wire_snapshot_binding` here (`rid u = H (enc u)`) and
`byte_snapshot_binding` in `Kaspa/Encoding.lean`.
-/

namespace QuHash.Kaspa

open Auth Binding

/-- A UTXO record seen through its outpoint and its queue element. -/
structure RecordView (R O α : Type) where
  outpoint : R → O
  rid : R → α

section Lists

variable {β γ : Type}

theorem nodup_map_inj {f : β → γ} {l : List β} (h : (l.map f).Nodup) {a b : β}
    (ha : a ∈ l) (hb : b ∈ l) (eq : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with ha0 | ha1 <;> rcases List.mem_cons.mp hb with hb0 | hb1
    · exact ha0.trans hb0.symm
    · subst ha0
      exact absurd (List.mem_map.mpr ⟨b, hb1, eq.symm⟩) h.1
    · subst hb0
      exact absurd (List.mem_map.mpr ⟨a, ha1, eq⟩) h.1
    · exact ih h.2 ha1 hb1

theorem nodup_map_of_inj {f : β → γ} {l : List β} (hl : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hl.2 fun a ha b hb =>
      inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp hm
    have same := inj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self eq
    exact hl.1 (same ▸ hy)

theorem nodup_of_nodup_map {f : β → γ} {l : List β} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

/-- Looking up a key in a list whose keys are distinct. -/
theorem find_key_spec [DecidableEq γ] {k : β → γ} {l : List β} (h : (l.map k).Nodup)
    (p : γ) (u : β) : l.find? (fun v => k v == p) = some u ↔ u ∈ l ∧ k u = p := by
  constructor
  · intro hf
    exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  · rintro ⟨hu, rfl⟩
    cases hf : l.find? (fun v => k v == k u) with
    | none => exact absurd (List.find?_eq_none.mp hf u hu) (by simp)
    | some v =>
      have kv : k v = k u := by simpa using List.find?_some hf
      rw [nodup_map_inj h (List.mem_of_find?_eq_some hf) hu kv]

end Lists

variable {R O α D : Type}

/-- The receiver's conditions on the supplied records against a decoded live
set `S`. Together, `covers` and `digestsUnique` say that exactly one record
matches each live digest. `onlyLive` excludes extra records. -/
structure RecordsMatch (V : RecordView R O α) (S : α → Bool) (rs : List R) : Prop where
  covers : ∀ x, S x = true → ∃ u ∈ rs, V.rid u = x
  onlyLive : ∀ u ∈ rs, S (V.rid u) = true
  digestsUnique : (rs.map V.rid).Nodup
  outpointsUnique : (rs.map V.outpoint).Nodup

section Check

variable [DecidableEq O] [DecidableEq α]

/-- The executable check. Coverage is tested on `Bridge.keys q`, the list of
distinct live keys, so it does not enumerate the key universe. -/
def checkRecords (V : RecordView R O α) (q : List (Event α)) (rs : List R) : Bool :=
  (Bridge.keys q).all (fun x => rs.any (fun u => V.rid u == x)) &&
    rs.all (fun u => live q (V.rid u)) &&
    decide (rs.map V.rid).Nodup && decide (rs.map V.outpoint).Nodup

theorem checkRecords_iff (V : RecordView R O α) (q : List (Event α)) (rs : List R) :
    checkRecords V q rs = true ↔ RecordsMatch V (live q) rs := by
  simp only [checkRecords, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨cov, only⟩, d⟩, o⟩
    exact ⟨fun x hx => cov x ((Bridge.mem_keys_iff q x).mpr hx), only, d, o⟩
  · rintro ⟨cov, only, d, o⟩
    exact ⟨⟨⟨fun x hx => cov x ((Bridge.mem_keys_iff q x).mp hx), only⟩, d⟩, o⟩

end Check

section Match

variable {V : RecordView R O α} {S : α → Bool} {rs : List R}

theorem RecordsMatch.live_iff (h : RecordsMatch V S rs) (x : α) :
    S x = true ↔ ∃ u ∈ rs, V.rid u = x :=
  ⟨h.covers x, fun ⟨u, hu, hx⟩ => hx ▸ h.onlyLive u hu⟩

/-- Exactly one record per live digest. -/
theorem RecordsMatch.exactlyOne (h : RecordsMatch V S rs) {x : α} (hx : S x = true) :
    ∃ u, (u ∈ rs ∧ V.rid u = x) ∧ ∀ v, v ∈ rs ∧ V.rid v = x → v = u := by
  obtain ⟨u, hu, hr⟩ := h.covers x hx
  exact ⟨u, ⟨hu, hr⟩, fun v ⟨hv, hvr⟩ => nodup_map_inj h.digestsUnique hv hu (hvr.trans hr.symm)⟩

/-- Distinct live outpoints: two accepted records with one outpoint are equal. -/
theorem RecordsMatch.functional (h : RecordsMatch V S rs) {u v : R} (hu : u ∈ rs) (hv : v ∈ rs)
    (same : V.outpoint u = V.outpoint v) : u = v :=
  nodup_map_inj h.outpointsUnique hu hv same

theorem RecordsMatch.nodup (h : RecordsMatch V S rs) : rs.Nodup :=
  nodup_of_nodup_map h.digestsUnique

end Match

section Map

variable [DecidableEq O]

/-- The outpoint map of a record list: the first record with the outpoint. -/
def utxoMap (V : RecordView R O α) (rs : List R) (p : O) : Option R :=
  rs.find? (fun u => V.outpoint u == p)

theorem RecordsMatch.utxoMap_iff {V : RecordView R O α} {S rs} (h : RecordsMatch V S rs)
    (p : O) (u : R) : utxoMap V rs p = some u ↔ u ∈ rs ∧ V.outpoint u = p :=
  find_key_spec h.outpointsUnique p u

/-- The outpoint map depends only on the record set. -/
theorem utxoMap_eq {V : RecordView R O α} {S S' rs rs'} (h : RecordsMatch V S rs)
    (h' : RecordsMatch V S' rs') (same : ∀ u, u ∈ rs ↔ u ∈ rs') :
    utxoMap V rs = utxoMap V rs' := by
  funext p
  apply Option.ext
  intro u
  change utxoMap V rs p = some u ↔ utxoMap V rs' p = some u
  rw [h.utxoMap_iff, h'.utxoMap_iff, same]

end Map

variable [DecidableEq R] [DecidableEq O] [DecidableEq α] [DecidableEq D]

/-- The receiver: the paper's verifier on the parsed opening, then the record
check against the decoded set. -/
def importSnapshot (H : Hash α D) (V : RecordView R O α) (C : D) (o : Opening D (Event α))
    (rs : List R) : Option ((α → Bool) × State α D) :=
  match importOpening H C o with
  | some (S, s) => if checkRecords V o.events rs then some (S, s) else none
  | none => none

omit [DecidableEq R] in
theorem importSnapshot_spec {H : Hash α D} {V : RecordView R O α} {C o rs S s} :
    importSnapshot H V C o rs = some (S, s) ↔
      importOpening H C o = some (S, s) ∧ RecordsMatch V S rs := by
  cases h : importOpening H C o with
  | none => simp [importSnapshot, h]
  | some r =>
    obtain ⟨S', s'⟩ := r
    have hS : S' = live o.events := (importOpening_spec.mp h).2.2.1
    by_cases c : checkRecords V o.events rs = true
    · have m := (checkRecords_iff V o.events rs).mp c
      rw [← hS] at m
      simp only [importSnapshot, h, c, if_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, m⟩
      · rintro ⟨⟨rfl, rfl⟩, _⟩
        exact ⟨rfl, rfl⟩
    · simp only [importSnapshot, h, c, Bool.false_eq_true, if_false, reduceCtorEq, false_iff,
        not_and, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩ m
      rw [hS] at m
      exact c ((checkRecords_iff V o.events rs).mpr m)

omit [DecidableEq R] in
/-- **Completeness.** The honest opening with any record list matching the
honest set is accepted and restores the full queue state. -/
theorem honest_snapshot {H : Hash α D} {V : RecordView R O α} {η s S rs}
    (hist : History H η s S) (hm : RecordsMatch V S rs) :
    importSnapshot H V (commit H s) (opening s) rs = some (S, s) :=
  importSnapshot_spec.mpr ⟨honest_import hist, hm⟩

/-- Find a record present on one side only, then a record on the other side
with the same digest. -/
def recordCollision (V : RecordView R O α) (rs rs' : List R) : Option (R × R) :=
  match rs.find? (fun u => decide (u ∉ rs')) with
  | some u => (rs'.find? (fun v => V.rid v == V.rid u)).map fun v => (u, v)
  | none =>
    match rs'.find? (fun u => decide (u ∉ rs)) with
    | some u => (rs.find? (fun v => V.rid v == V.rid u)).map fun v => (u, v)
    | none => none

omit [DecidableEq R] [DecidableEq O] in
private theorem partner {V : RecordView R O α} {S rs rs'} (h : RecordsMatch V S rs)
    (h' : RecordsMatch V S rs') {u : R} (hu : u ∈ rs) (hu' : u ∉ rs') :
    ∃ v, rs'.find? (fun v => V.rid v == V.rid u) = some v ∧ u ≠ v ∧ V.rid u = V.rid v := by
  obtain ⟨w, hw, hrid⟩ := h'.covers _ (h.onlyLive u hu)
  cases hf : rs'.find? (fun v => V.rid v == V.rid u) with
  | none => exact absurd (List.find?_eq_none.mp hf w hw) (by simp [hrid])
  | some v =>
    have rv : V.rid v = V.rid u := by simpa using List.find?_some hf
    exact ⟨v, rfl, fun e => hu' (e ▸ List.mem_of_find?_eq_some hf), rv.symm⟩

omit [DecidableEq O] in
/-- Two record lists that match the same decoded set and differ as sets give a
record-digest collision. -/
theorem recordCollision_spec {V : RecordView R O α} {S rs rs'} (h : RecordsMatch V S rs)
    (h' : RecordsMatch V S rs') (differ : ¬ ∀ u, u ∈ rs ↔ u ∈ rs') :
    ∃ u v, recordCollision V rs rs' = some (u, v) ∧ u ≠ v ∧ V.rid u = V.rid v := by
  unfold recordCollision
  cases f1 : rs.find? (fun u => decide (u ∉ rs')) with
  | some u =>
    have hu := List.mem_of_find?_eq_some f1
    have hu' : u ∉ rs' := by simpa using List.find?_some f1
    obtain ⟨v, hv, ne, eq⟩ := partner h h' hu hu'
    exact ⟨u, v, by simp [hv], ne, eq⟩
  | none =>
    have sub : ∀ u ∈ rs, u ∈ rs' := fun u hu => by
      simpa using List.find?_eq_none.mp f1 u hu
    cases f2 : rs'.find? (fun u => decide (u ∉ rs)) with
    | some u =>
      have hu := List.mem_of_find?_eq_some f2
      have hu' : u ∉ rs := by simpa using List.find?_some f2
      obtain ⟨v, hv, ne, eq⟩ := partner h' h hu hu'
      exact ⟨u, v, by simp [hv], ne, eq⟩
    | none =>
      have sup : ∀ u ∈ rs', u ∈ rs := fun u hu => by
        simpa using List.find?_eq_none.mp f2 u hu
      exact absurd (fun u => ⟨sub u, sup u⟩) differ

/-- The output of the snapshot extractor. A `record` output is valid when the
two records are distinct and have the same `V.rid`; it is a collision of the
record digest, which is a collision of a hash function only for views of the
form `rid u = G (enc u)` with injective `enc` (`wireView`, `recordView`). -/
inductive SnapshotCollision (D E R : Type) where
  | queue (pair : Input D E × Input D E)
  | record (left right : R)

def SnapshotCollision.Valid (H : Hash α D) (V : RecordView R O α) :
    SnapshotCollision D (Event α) R → Prop
  | .queue p => Collision H p
  | .record u v => u ≠ v ∧ V.rid u = V.rid v

/-- The extractor compares the two openings. Distinct openings go to the
paper's extractor. Equal openings go to the record-level search. -/
def extractSnapshot (H : Hash α D) (V : RecordView R O α) (a : Opening D (Event α))
    (rs : List R) (b : Opening D (Event α)) (rs' : List R) :
    Option (SnapshotCollision D (Event α) R) :=
  if a = b then (recordCollision V rs rs').map fun (u, v) => .record u v
  else (extract H a b).map .queue

/-- **Snapshot binding.** Two snapshots accepted for one commitment agree on
everything the node keeps, or the extractor returns a collision. -/
theorem snapshot_binding {H : Hash α D} {V : RecordView R O α} {C : D}
    {a b : Opening D (Event α)} {rs rs' : List R} {A B s t}
    (ha : importSnapshot H V C a rs = some (A, s)) (hb : importSnapshot H V C b rs' = some (B, t)) :
    (a = b ∧ A = B ∧ s = t ∧ (∀ u, u ∈ rs ↔ u ∈ rs') ∧ utxoMap V rs = utxoMap V rs') ∨
      ∃ c, extractSnapshot H V a rs b rs' = some c ∧ c.Valid H V := by
  obtain ⟨oa, ma⟩ := importSnapshot_spec.mp ha
  obtain ⟨ob, mb⟩ := importSnapshot_spec.mp hb
  by_cases eq : a = b
  · subst eq
    rw [oa] at ob
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ob)
    by_cases same : ∀ u, u ∈ rs ↔ u ∈ rs'
    · exact Or.inl ⟨rfl, rfl, rfl, same, utxoMap_eq ma mb same⟩
    · obtain ⟨u, v, found, ne, rid⟩ := recordCollision_spec ma mb same
      exact Or.inr ⟨.record u v, by simp [extractSnapshot, found], ne, rid⟩
  · obtain ⟨p, found, coll⟩ := accepted_openings_collision oa ob eq
    exact Or.inr ⟨.queue p, by simp [extractSnapshot, eq, found], coll⟩

/-- The binding game's win conditions: different openings, decoded sets,
restored states, record sets or outpoint maps. Each yields a collision. This
is the negation of the agreement clause of `snapshot_binding`. -/
theorem snapshot_binding_differ {H : Hash α D} {V : RecordView R O α} {C : D}
    {a b : Opening D (Event α)} {rs rs' : List R} {A B s t}
    (ha : importSnapshot H V C a rs = some (A, s)) (hb : importSnapshot H V C b rs' = some (B, t))
    (differ : a ≠ b ∨ A ≠ B ∨ s ≠ t ∨ (¬ ∀ u, u ∈ rs ↔ u ∈ rs') ∨ utxoMap V rs ≠ utxoMap V rs') :
    ∃ c, extractSnapshot H V a rs b rs' = some c ∧ c.Valid H V := by
  rcases snapshot_binding ha hb with ⟨op, sets, st, same, maps⟩ | found
  · rcases differ with d | d | d | d | d
    · exact absurd op d
    · exact absurd sets d
    · exact absurd st d
    · exact absurd same d
    · exact absurd maps d
  · exact found

/-! ## The same check on the paper's bit-level verifier -/

section WireLevel

open Wire

variable {bits : Nat}

/-- The record view with `rid u = H (enc u)` and the paper's bit-level hash. -/
def wireView (bits : Nat) (H : Bits → Key bits) (enc : R → Bits) (op : R → O) :
    RecordView R O (Key bits) := ⟨op, fun u => H (enc u)⟩

/-- `Wire.verify` at the header commitment, then the record check. -/
def wireSnapshot (bits : Nat) (H : Bits → Key bits) (enc : R → Bits) (op : R → O)
    (C : Key bits) (bs : Bits) (rs : List R) :
    Option ((Key bits → Bool) × State (Key bits) (Key bits)) :=
  match Wire.verify bits H C bs with
  | some (S, s) => if checkRecords (wireView bits H enc op) s.events rs then some (S, s) else none
  | none => none

/-- Distinct frames go to the paper's `Wire.reduce`. Equal frames go to the
record search. The output is a pair of bit strings for the collision game. -/
def wireReduce (bits : Nat) (H : Bits → Key bits) (enc : R → Bits) (op : R → O)
    (left : Bits) (rs : List R) (right : Bits) (rs' : List R) : Option (Bits × Bits) :=
  if left = right then
    (recordCollision (wireView bits H enc op) rs rs').map fun (u, v) => (enc u, enc v)
  else Wire.reduce bits H left right

omit [DecidableEq R] in
private theorem wireSnapshot_spec {H : Bits → Key bits} {enc : R → Bits} {op : R → O}
    {C bs rs S s} (ok : wireSnapshot bits H enc op C bs rs = some (S, s)) :
    Wire.verify bits H C bs = some (S, s) ∧ RecordsMatch (wireView bits H enc op) S rs := by
  unfold wireSnapshot at ok
  cases hv : Wire.verify bits H C bs with
  | none => simp [hv] at ok
  | some r =>
    obtain ⟨S', s'⟩ := r
    by_cases c : checkRecords (wireView bits H enc op) s'.events rs = true
    · simp only [hv, c, if_true, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨o, _, _, _, _, hS, hs⟩ := Wire.verify_spec.mp hv
      have m := (checkRecords_iff _ _ _).mp c
      have events : s'.events = o.events := by rw [hs]; rfl
      rw [events, ← hS] at m
      rw [← ok.1, ← ok.2]
      exact ⟨rfl, m⟩
    · simp [hv, c] at ok

omit [DecidableEq R] in
/-- Completeness at the bit level. -/
theorem honest_wireSnapshot {H : Bits → Key bits} {enc : R → Bits} {op : R → O} {η s S rs}
    (hist : History (typedHash bits H) η s S) (hm : RecordsMatch (wireView bits H enc op) S rs) :
    wireSnapshot bits H enc op (commit (typedHash bits H) s) (serialize (opening s)) rs =
      some (S, s) := by
  have live := QuHash.history_live hist
  have c : checkRecords (wireView bits H enc op) s.events rs = true := by
    rw [checkRecords_iff, live]
    exact hm
  simp [wireSnapshot, Wire.honest_verify hist, c]

/-- **Bit-level snapshot binding.** With an injective record encoding, two
snapshots accepted for one commitment agree on the frame, the decoded set, the
restored state, the record set and the outpoint map, or `wireReduce` returns
two distinct bit strings with equal `H`. -/
theorem wire_snapshot_binding {H : Bits → Key bits} {enc : R → Bits} {op : R → O}
    (encInj : ∀ u v, enc u = enc v → u = v) {C left right rs rs' A B s t}
    (ha : wireSnapshot bits H enc op C left rs = some (A, s))
    (hb : wireSnapshot bits H enc op C right rs' = some (B, t)) :
    (left = right ∧ A = B ∧ s = t ∧ (∀ u, u ∈ rs ↔ u ∈ rs') ∧
        utxoMap (wireView bits H enc op) rs = utxoMap (wireView bits H enc op) rs') ∨
      ∃ x y, wireReduce bits H enc op left rs right rs' = some (x, y) ∧ x ≠ y ∧ H x = H y := by
  obtain ⟨va, ma⟩ := wireSnapshot_spec ha
  obtain ⟨vb, mb⟩ := wireSnapshot_spec hb
  by_cases eq : left = right
  · subst eq
    rw [va] at vb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj vb)
    by_cases same : ∀ u, u ∈ rs ↔ u ∈ rs'
    · exact Or.inl ⟨rfl, rfl, rfl, same, utxoMap_eq ma mb same⟩
    · obtain ⟨u, v, found, ne, rid⟩ := recordCollision_spec ma mb same
      exact Or.inr ⟨enc u, enc v, by simp [wireReduce, found], fun e => ne (encInj u v e), rid⟩
  · obtain ⟨x, y, out, ne, coll⟩ := Wire.distinct_accepted_reduce va vb eq
    exact Or.inr ⟨x, y, by simp [wireReduce, eq, out], ne, coll⟩

/-- The win-condition form of `wire_snapshot_binding`. -/
theorem wire_snapshot_binding_differ {H : Bits → Key bits} {enc : R → Bits} {op : R → O}
    (encInj : ∀ u v, enc u = enc v → u = v) {C left right rs rs' A B s t}
    (ha : wireSnapshot bits H enc op C left rs = some (A, s))
    (hb : wireSnapshot bits H enc op C right rs' = some (B, t))
    (differ : left ≠ right ∨ A ≠ B ∨ s ≠ t ∨ (¬ ∀ u, u ∈ rs ↔ u ∈ rs') ∨
      utxoMap (wireView bits H enc op) rs ≠ utxoMap (wireView bits H enc op) rs') :
    ∃ x y, wireReduce bits H enc op left rs right rs' = some (x, y) ∧ x ≠ y ∧ H x = H y := by
  rcases wire_snapshot_binding encInj ha hb with ⟨fr, sets, st, same, maps⟩ | found
  · rcases differ with d | d | d | d | d
    · exact absurd fr d
    · exact absurd sets d
    · exact absurd st d
    · exact absurd same d
    · exact absurd maps d
  · exact found

end WireLevel

end QuHash.Kaspa
