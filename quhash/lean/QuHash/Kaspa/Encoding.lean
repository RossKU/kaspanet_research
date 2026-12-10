import QuHash.Kaspa.Block
import QuHash.Probability

/-! # Domain-separated byte encoding

The paper's wire format hashes untagged bit strings whose kinds are separated
by length only (`Wire.encodeHash`). A Kaspa node also hashes UTXO records into
queue elements with the same function. This file fixes a byte encoding that
separates all hash inputs by a leading tag byte and gives each queue kind a
fixed length.

**Modeling choice (ours, not Kaspa consensus).** Digests are `m` bytes.

| kind   | bytes                                                        | length    |
|--------|--------------------------------------------------------------|-----------|
| init   | `0x00`                                                       | 1         |
| link   | `0x01 ‖ previous ‖ sign ‖ key` (sign `0x01` plus, `0x00` minus) | `2m + 2` |
| root   | `0x02 ‖ head ‖ length (u64 little-endian) ‖ tail`            | `2m + 9`  |
| record | `0x03 ‖ enc(u)` for an injective record encoding `enc`       | variable  |

Main results:

* `encodeInput_injective`, `encodeRecord_injective`: injective within each
  kind (roots: for lengths below `2^64`).
* `encode_head`, `kinds_disjoint`, `encode_injective`: the kinds are
  disjoint, so the combined encoding of all hash inputs is injective.
* `queue_collision_bytes`: a collision of the paper's typed game under this
  encoding is a collision of the byte-level hash.
* `byte_snapshot_complete`, `byte_node_snapshot_complete`: completeness of
  the byte-level receiver for honest queues of fewer than `2^64` events.
* `byte_snapshot_binding`: the record-layer binding of `Records.lean` ends
  in two distinct byte strings with equal byte-level hash.
* `KeyOrder.digest`, `byte_block_snapshot_binding`,
  `byte_applyDiff?_snapshot_binding`: the canonical block order on byte
  digests and per-block binding ending in a byte collision.
* `SnapshotTrial.winsGame_iff`, `SnapshotTrial.reduce`, `snapshot_negligible`:
  the same as a pointwise game reduction in the style of `QuHash/Security.lean`.
* `UtxoEntry.encode_injective`: an injective encoding of a record with the
  fields of rusty-kaspa's `UtxoEntry` and its outpoint (the byte layout is our
  proposal).
-/

namespace QuHash.Kaspa

open Auth Binding Probability

abbrev Byte := BitVec 8

/-- A digest of exactly `m` bytes. -/
structure Digest (m : Nat) where
  bytes : List Byte
  size : bytes.length = m
  deriving DecidableEq

theorem Digest.eq_of_bytes {m : Nat} {a b : Digest m} (h : a.bytes = b.bytes) : a = b := by
  cases a; cases b; cases h; rfl

/-- Little-endian fixed-width encoding of a natural number. -/
def leBytes : Nat → Nat → List Byte
  | 0, _ => []
  | k+1, n => BitVec.ofNat 8 n :: leBytes k (n / 256)

def leValue : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leValue bs

@[simp] theorem leBytes_length (k n : Nat) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

theorem leValue_leBytes (k n : Nat) : leValue (leBytes k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [leBytes, leValue, Nat.mod_one]
  | succ k ih =>
    show (BitVec.ofNat 8 n).toNat + 256 * leValue (leBytes k (n / 256)) = n % 256 ^ (k + 1)
    have byte : (2 : Nat) ^ 8 = 256 := rfl
    rw [ih, BitVec.toNat_ofNat, byte, Nat.pow_succ', Nat.mod_mul]

theorem leBytes_inj {k n n' : Nat} (hn : n < 256 ^ k) (hn' : n' < 256 ^ k)
    (h : leBytes k n = leBytes k n') : n = n' := by
  have v := congrArg leValue h
  rwa [leValue_leBytes, leValue_leBytes, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at v

theorem bitVec_bytes_inj {w k : Nat} (hw : 2 ^ w = 256 ^ k) {x y : BitVec w}
    (h : leBytes k x.toNat = leBytes k y.toNat) : x = y :=
  BitVec.eq_of_toNat_eq (leBytes_inj (hw ▸ x.isLt) (hw ▸ y.isLt) h)

def signByte (b : Bool) : Byte := if b then 1#8 else 0#8

theorem signByte_inj {a b : Bool} (h : signByte a = signByte b) : a = b := by
  cases a <;> cases b <;> simp_all [signByte]

/-! ## Queue inputs -/

def tagInit : Byte := 0#8
def tagLink : Byte := 1#8
def tagRoot : Byte := 2#8
def tagRecord : Byte := 3#8

/-- The byte encoding of the paper's typed hash inputs. -/
def encodeInput (m : Nat) : Input (Digest m) (Event (Digest m)) → List Byte
  | .init => [tagInit]
  | .link h e => tagLink :: (h.bytes ++ (signByte e.plus :: e.key.bytes))
  | .root h n t => tagRoot :: (h.bytes ++ (leBytes 8 n ++ t.bytes))

/-- Fixed lengths per kind. -/
theorem encodeInput_length (m : Nat) (h t : Digest m) (e : Event (Digest m)) (n : Nat) :
    (encodeInput m .init).length = 1 ∧ (encodeInput m (.link h e)).length = 2 * m + 2 ∧
      (encodeInput m (.root h n t)).length = 2 * m + 9 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [encodeInput, h.size, t.size, e.key.size] <;> omega

theorem encodeInput_injective {m : Nat} {a b : Input (Digest m) (Event (Digest m))}
    (ha : a.Fits (2 ^ 64)) (hb : b.Fits (2 ^ 64)) (h : encodeInput m a = encodeInput m b) :
    a = b := by
  cases a <;> cases b <;> simp only [encodeInput, List.cons.injEq, tagInit, tagLink, tagRoot] at h
  all_goals try (exact absurd h.1 (by decide))
  · rfl
  · rename_i h1 e1 h2 e2
    obtain ⟨hh, rest⟩ := List.append_inj h.2 (by rw [h1.size, h2.size])
    obtain ⟨sign, key⟩ := List.cons.inj rest
    have he : e1 = e2 := by
      cases e1; cases e2
      cases signByte_inj sign
      cases Digest.eq_of_bytes key
      rfl
    rw [Digest.eq_of_bytes hh, he]
  · rename_i h1 n1 t1 h2 n2 t2
    obtain ⟨hh, rest⟩ := List.append_inj h.2 (by rw [h1.size, h2.size])
    obtain ⟨hn, ht⟩ := List.append_inj rest (by simp)
    have bound : (2 : Nat) ^ 64 = 256 ^ 8 := by decide
    change n1 < 2 ^ 64 at ha
    change n2 < 2 ^ 64 at hb
    rw [Digest.eq_of_bytes hh, leBytes_inj (bound ▸ ha) (bound ▸ hb) hn, Digest.eq_of_bytes ht]

/-! ## Records and the combined encoding -/

/-- A record type with an outpoint and an injective byte encoding. -/
structure RecordCodec (R O : Type) where
  outpoint : R → O
  encode : R → List Byte
  injective : ∀ u v, encode u = encode v → u = v

variable {R O : Type}

def encodeRecord (c : RecordCodec R O) (u : R) : List Byte := tagRecord :: c.encode u

theorem encodeRecord_injective (c : RecordCodec R O) {u v : R}
    (h : encodeRecord c u = encodeRecord c v) : u = v :=
  c.injective u v (List.cons.inj h).2

/-- Every input of the byte-level hash. -/
inductive HashInput (m : Nat) (R : Type) where
  | queue (i : Input (Digest m) (Event (Digest m)))
  | record (u : R)

def HashInput.Fits {m : Nat} : HashInput m R → Prop
  | .queue i => i.Fits (2 ^ 64)
  | .record _ => True

def HashInput.tag {m : Nat} : HashInput m R → Byte
  | .queue .init => tagInit
  | .queue (.link ..) => tagLink
  | .queue (.root ..) => tagRoot
  | .record _ => tagRecord

def encode {m : Nat} (c : RecordCodec R O) : HashInput m R → List Byte
  | .queue i => encodeInput m i
  | .record u => encodeRecord c u

theorem encode_head {m : Nat} (c : RecordCodec R O) (x : HashInput m R) :
    (encode c x).head? = some x.tag := by
  cases x with
  | queue i => cases i <;> rfl
  | record u => rfl

/-- **Domain separation.** Inputs of different kinds never share an encoding. -/
theorem kinds_disjoint {m : Nat} (c : RecordCodec R O) {x y : HashInput m R}
    (h : x.tag ≠ y.tag) : encode c x ≠ encode c y := fun eq =>
  h (Option.some.inj ((encode_head c x).symm.trans ((congrArg List.head? eq).trans (encode_head c y))))

theorem encode_injective {m : Nat} (c : RecordCodec R O) {x y : HashInput m R}
    (hx : x.Fits) (hy : y.Fits) (h : encode c x = encode c y) : x = y := by
  cases x with
  | queue i =>
    cases y with
    | queue j => exact congrArg HashInput.queue (encodeInput_injective hx hy h)
    | record v =>
      exfalso
      apply kinds_disjoint c (x := .queue i) (y := .record v) _ h
      cases i <;> simp only [HashInput.tag] <;> decide
  | record u =>
    cases y with
    | queue j =>
      exfalso
      apply kinds_disjoint c (x := .record u) (y := .queue j) _ h
      cases j <;> simp only [HashInput.tag] <;> decide
    | record v => exact congrArg HashInput.record (encodeRecord_injective c h)

/-! ## Byte-level instantiation of the record layer -/

variable {m : Nat}

/-- The paper's typed hash, evaluated on the byte encoding. -/
def queueHash (Hb : List Byte → Digest m) : Hash (Digest m) (Digest m) :=
  fun i => Hb (encodeInput m i)

/-- Records hashed with the same function, under the record tag. -/
def recordView (c : RecordCodec R O) (Hb : List Byte → Digest m) : RecordView R O (Digest m) :=
  ⟨c.outpoint, fun u => Hb (encodeRecord c u)⟩

/-- A collision in the paper's typed game, on representable inputs, is a
collision of the byte-level hash. -/
theorem queue_collision_bytes {Hb : List Byte → Digest m}
    {p : Input (Digest m) (Event (Digest m)) × Input (Digest m) (Event (Digest m))}
    (fits : p.1.Fits (2 ^ 64) ∧ p.2.Fits (2 ^ 64)) (h : Collision (queueHash Hb) p) :
    encodeInput m p.1 ≠ encodeInput m p.2 ∧ Hb (encodeInput m p.1) = Hb (encodeInput m p.2) :=
  ⟨fun eq => h.1 (encodeInput_injective fits.1 fits.2 eq), h.2⟩

variable [DecidableEq R] [DecidableEq O]

/-- The receiver at the byte level. The opening length must fit the root's
u64 length field. `Wire.verify` has the same kind of test for its field of
`bits + 3` bits, which every honest queue fits (`QuHash.length_field_fits`);
the u64 field is not shown to fit, so completeness here assumes fewer than
`2^64` events (`byte_snapshot_complete`). -/
def byteImport (c : RecordCodec R O) (Hb : List Byte → Digest m) (C : Digest m)
    (o : Opening (Digest m) (Event (Digest m))) (rs : List R) :
    Option ((Digest m → Bool) × State (Digest m) (Digest m)) :=
  if o.events.length < 2 ^ 64 then importSnapshot (queueHash Hb) (recordView c Hb) C o rs else none

def collisionBytes (c : RecordCodec R O) :
    SnapshotCollision (Digest m) (Event (Digest m)) R → List Byte × List Byte
  | .queue p => (encodeInput m p.1, encodeInput m p.2)
  | .record u v => (encodeRecord c u, encodeRecord c v)

/-- The byte-level extractor: the snapshot extractor followed by encoding. -/
def byteReduce (c : RecordCodec R O) (Hb : List Byte → Digest m)
    (a : Opening (Digest m) (Event (Digest m))) (rs : List R)
    (b : Opening (Digest m) (Event (Digest m))) (rs' : List R) : Option (List Byte × List Byte) :=
  (extractSnapshot (queueHash Hb) (recordView c Hb) a rs b rs').map (collisionBytes c)

omit [DecidableEq O] in
private theorem extractSnapshot_queue {H : Hash (Digest m) (Digest m)} {V : RecordView R O (Digest m)}
    {a b rs rs' p} (h : extractSnapshot H V a rs b rs' = some (.queue p)) : extract H a b = some p := by
  unfold extractSnapshot at h
  split at h
  · cases hr : recordCollision V rs rs' <;> simp [hr] at h
  · cases he : extract H a b <;> simp_all

omit [DecidableEq R] in
theorem byteImport_spec {c : RecordCodec R O} {Hb : List Byte → Digest m} {C o rs S s}
    (h : byteImport c Hb C o rs = some (S, s)) :
    o.events.length < 2 ^ 64 ∧ importSnapshot (queueHash Hb) (recordView c Hb) C o rs = some (S, s) := by
  unfold byteImport at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

omit [DecidableEq O] in
/-- Every valid output of the snapshot extractor on representable openings is
a collision of the byte-level hash. -/
theorem snapshotCollision_bytes {c : RecordCodec R O} {Hb : List Byte → Digest m} {a b rs rs' col}
    (found : extractSnapshot (queueHash Hb) (recordView c Hb) a rs b rs' = some col)
    (valid : col.Valid (queueHash Hb) (recordView c Hb))
    (la : a.events.length < 2 ^ 64) (lb : b.events.length < 2 ^ 64) :
    ∃ x y, byteReduce c Hb a rs b rs' = some (x, y) ∧ x ≠ y ∧ Hb x = Hb y := by
  cases col with
  | queue p =>
    have fits := extract_fits _ a b la lb (extractSnapshot_queue found)
    obtain ⟨ne, eq⟩ := queue_collision_bytes fits valid
    exact ⟨_, _, by simp [byteReduce, found, collisionBytes], ne, eq⟩
  | record u v =>
    obtain ⟨ne, eq⟩ := valid
    exact ⟨_, _, by simp [byteReduce, found, collisionBytes],
      fun e => ne (encodeRecord_injective c e), eq⟩

omit [DecidableEq R] in
/-- **Byte-level completeness.** An honest opening whose queue has fewer than
`2^64` events, with a record list matching the honest set, is accepted. -/
theorem byte_snapshot_complete {c : RecordCodec R O} {Hb : List Byte → Digest m} {η s S rs}
    (hist : History (queueHash Hb) η s S) (hm : RecordsMatch (recordView c Hb) S rs)
    (small : s.events.length < 2 ^ 64) :
    byteImport c Hb (commit (queueHash Hb) s) (opening s) rs = some (S, s) := by
  unfold byteImport
  rw [if_pos (show (opening s).events.length < 2 ^ 64 from small)]
  exact honest_snapshot hist hm

omit [DecidableEq R] in
/-- Byte-level completeness for a node. -/
theorem byte_node_snapshot_complete {c : RecordCodec R O} {Hb : List Byte → Digest m} {η n S rs}
    (inv : NodeInv (queueHash Hb) (recordView c Hb) η n S)
    (en : Enumerates (recordView c Hb) n.db rs) (small : n.queue.events.length < 2 ^ 64) :
    byteImport c Hb (commit (queueHash Hb) n.queue) (opening n.queue) rs = some (S, n.queue) :=
  byte_snapshot_complete inv.history (enumerates_match inv en) small

/-- **Byte-level snapshot binding.** Two snapshots accepted for one
commitment whose openings, decoded sets, restored states, record sets or
outpoint maps differ give two distinct byte strings with equal hash, found by
`byteReduce`. -/
theorem byte_snapshot_binding {c : RecordCodec R O} {Hb : List Byte → Digest m} {C a b rs rs' A B s t}
    (ha : byteImport c Hb C a rs = some (A, s)) (hb : byteImport c Hb C b rs' = some (B, t))
    (differ : a ≠ b ∨ A ≠ B ∨ s ≠ t ∨ (¬ ∀ u, u ∈ rs ↔ u ∈ rs') ∨
      utxoMap (recordView c Hb) rs ≠ utxoMap (recordView c Hb) rs') :
    ∃ x y, byteReduce c Hb a rs b rs' = some (x, y) ∧ x ≠ y ∧ Hb x = Hb y := by
  obtain ⟨la, ia⟩ := byteImport_spec ha
  obtain ⟨lb, ib⟩ := byteImport_spec hb
  obtain ⟨col, found, valid⟩ := snapshot_binding_differ ia ib differ
  exact snapshotCollision_bytes found valid la lb

/-! ## Canonical order on byte digests and per-block binding -/

theorem leBytes_leValue (bs : List Byte) : leBytes bs.length (leValue bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have lt := b.isLt
    have byte : (2 : Nat) ^ 8 = 256 := rfl
    rw [byte] at lt
    simp only [List.length_cons, leBytes, leValue, List.cons.injEq]
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, byte]
      omega
    · have div : (b.toNat + 256 * leValue bs) / 256 = leValue bs := by omega
      rw [div, ih]

/-- Byte digests in ascending big-endian order, which is bytewise
lexicographic order for equal lengths. -/
def KeyOrder.digest (m : Nat) : KeyOrder (Digest m) where
  le a b := decide (leValue a.bytes.reverse ≤ leValue b.bytes.reverse)
  trans := by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
  total := by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  antisymm := by
    intro a b h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    have same : leValue a.bytes.reverse = leValue b.bytes.reverse := by omega
    have ra := leBytes_leValue a.bytes.reverse
    have rb := leBytes_leValue b.bytes.reverse
    rw [List.length_reverse, a.size] at ra
    rw [List.length_reverse, b.size] at rb
    apply Digest.eq_of_bytes
    rw [← List.reverse_reverse a.bytes, ← List.reverse_reverse b.bytes, ← ra, ← rb, same]

/-- **Per-block binding at the byte level.** After a legal diff, a snapshot
accepted by the byte-level receiver at the new header commitment is the new
node state and database, or two distinct byte strings with equal hash are
extracted. The honest queue length must fit the u64 length field. -/
theorem byte_block_snapshot_binding {c : RecordCodec R O}
    {Hb : List Byte → Digest m} {η n S rs₀ d o rs A t}
    (inv : NodeInv (queueHash Hb) (recordView c Hb) η n S)
    (legal : DiffLegal (recordView c Hb) n.db d) (en : Enumerates (recordView c Hb) n.db rs₀)
    (small : (applyDiff (KeyOrder.digest m) (queueHash Hb) (recordView c Hb) n d).queue.events.length
      < 2 ^ 64)
    (accept : byteImport c Hb (commit (queueHash Hb)
      (applyDiff (KeyOrder.digest m) (queueHash Hb) (recordView c Hb) n d).queue) o rs = some (A, t)) :
    let n' := applyDiff (KeyOrder.digest m) (queueHash Hb) (recordView c Hb) n d
    (o = opening n'.queue ∧ A = diffSet (recordView c Hb) S n.db d ∧ t = n'.queue ∧
        ∀ p, utxoMap (recordView c Hb) rs p = n'.db p) ∨
      ∃ x y, byteReduce c Hb (opening n'.queue) (diffRecords (recordView c Hb) rs₀ d) o rs =
        some (x, y) ∧ x ≠ y ∧ Hb x = Hb y := by
  obtain ⟨lo, io⟩ := byteImport_spec accept
  rcases block_snapshot_binding (KeyOrder.digest m) inv legal en io with same | ⟨col, found, valid⟩
  · exact Or.inl same
  · exact Or.inr (snapshotCollision_bytes found valid small lo)

/-- `byte_block_snapshot_binding` for the checked update. -/
theorem byte_applyDiff?_snapshot_binding {c : RecordCodec R O}
    {Hb : List Byte → Digest m} {η n n' S rs₀ d o rs A t}
    (inv : NodeInv (queueHash Hb) (recordView c Hb) η n S)
    (ok : applyDiff? (KeyOrder.digest m) (queueHash Hb) (recordView c Hb) n d = some n')
    (en : Enumerates (recordView c Hb) n.db rs₀) (small : n'.queue.events.length < 2 ^ 64)
    (accept : byteImport c Hb (commit (queueHash Hb) n'.queue) o rs = some (A, t)) :
    (o = opening n'.queue ∧ A = diffSet (recordView c Hb) S n.db d ∧ t = n'.queue ∧
        ∀ p, utxoMap (recordView c Hb) rs p = n'.db p) ∨
      ∃ x y, byteReduce c Hb (opening n'.queue) (diffRecords (recordView c Hb) rs₀ d) o rs =
        some (x, y) ∧ x ≠ y ∧ Hb x = Hb y := by
  obtain ⟨legal, rfl⟩ := applyDiff?_legal inv ok
  exact byte_block_snapshot_binding inv legal en small accept

/-! ## The game form -/

/-- Record sets differ, decided without enumerating the record universe. -/
def recordsDiffer (rs rs' : List R) : Bool :=
  rs.any (fun u => decide (u ∉ rs')) || rs'.any (fun u => decide (u ∉ rs))

omit [DecidableEq O] in
theorem recordsDiffer_iff (rs rs' : List R) :
    recordsDiffer rs rs' = true ↔ ¬ ∀ u, u ∈ rs ↔ u ∈ rs' := by
  simp only [recordsDiffer, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨u, hu, hu'⟩ | ⟨u, hu, hu'⟩) same
    · exact hu' ((same u).mp hu)
    · exact hu' ((same u).mpr hu)
  · intro h
    apply Classical.byContradiction
    intro none
    apply h
    intro u
    constructor
    · intro hu
      exact Classical.byContradiction fun hu' => none (Or.inl ⟨u, hu, hu'⟩)
    · intro hu
      exact Classical.byContradiction fun hu' => none (Or.inr ⟨u, hu, hu'⟩)

omit [DecidableEq R] in
/-- Accepted snapshots with equal record sets have equal decoded sets, so the
record-set condition covers every win of the binding game. -/
theorem decoded_of_records {H : Hash (Digest m) (Digest m)} {V : RecordView R O (Digest m)}
    {C a b rs rs' A B s t}
    (ha : importSnapshot H V C a rs = some (A, s)) (hb : importSnapshot H V C b rs' = some (B, t))
    (same : ∀ u, u ∈ rs ↔ u ∈ rs') : A = B := by
  have ma := (importSnapshot_spec.mp ha).2
  have mb := (importSnapshot_spec.mp hb).2
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [ma.live_iff, mb.live_iff]
  exact ⟨fun ⟨u, hu, e⟩ => ⟨u, (same u).mp hu, e⟩, fun ⟨u, hu, e⟩ => ⟨u, (same u).mpr hu, e⟩⟩

/-- One joint outcome of setup and adversary in the snapshot binding game. -/
structure SnapshotTrial (m : Nat) (R : Type) where
  H : List Byte → Digest m
  commitment : Digest m
  left : Opening (Digest m) (Event (Digest m))
  leftRecords : List R
  right : Opening (Digest m) (Event (Digest m))
  rightRecords : List R

/-- The adversary wins if both snapshots are accepted and their openings or
their record sets differ. By `winsGame_iff` this is exactly acceptance of both
with different openings, decoded sets, restored states, record sets or
outpoint maps. -/
def SnapshotTrial.winsGame (c : RecordCodec R O) (t : SnapshotTrial m R) : Bool :=
  match byteImport c t.H t.commitment t.left t.leftRecords,
      byteImport c t.H t.commitment t.right t.rightRecords with
  | some _, some _ => decide (t.left ≠ t.right) || recordsDiffer t.leftRecords t.rightRecords
  | _, _ => false

/-- The collision challenger tests the exact byte strings returned by the
extractor. -/
def SnapshotTrial.collision (c : RecordCodec R O) (t : SnapshotTrial m R) : Bool :=
  match byteReduce c t.H t.left t.leftRecords t.right t.rightRecords with
  | some (x, y) => x != y && t.H x == t.H y
  | none => false

/-- The win condition is the negation of the agreement clause of
`snapshot_binding`, for two accepted snapshots. -/
theorem SnapshotTrial.winsGame_iff (c : RecordCodec R O) (t : SnapshotTrial m R) :
    t.winsGame c = true ↔ ∃ A s B u,
      byteImport c t.H t.commitment t.left t.leftRecords = some (A, s) ∧
      byteImport c t.H t.commitment t.right t.rightRecords = some (B, u) ∧
      (t.left ≠ t.right ∨ A ≠ B ∨ s ≠ u ∨ (¬ ∀ x, x ∈ t.leftRecords ↔ x ∈ t.rightRecords) ∨
        utxoMap (recordView c t.H) t.leftRecords ≠ utxoMap (recordView c t.H) t.rightRecords) := by
  unfold SnapshotTrial.winsGame
  constructor
  · intro win
    cases ha : byteImport c t.H t.commitment t.left t.leftRecords with
    | none => simp [ha] at win
    | some ra =>
      cases hb : byteImport c t.H t.commitment t.right t.rightRecords with
      | none => simp [ha, hb] at win
      | some rb =>
        obtain ⟨A, s⟩ := ra
        obtain ⟨B, u⟩ := rb
        simp only [ha, hb, Bool.or_eq_true, decide_eq_true_eq] at win
        refine ⟨A, s, B, u, rfl, rfl, ?_⟩
        rcases win with d | d
        · exact Or.inl d
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((recordsDiffer_iff _ _).mp d))))
  · rintro ⟨A, s, B, u, ha, hb, differ⟩
    simp only [ha, hb, Bool.or_eq_true, decide_eq_true_eq]
    by_cases eq : t.left = t.right
    · refine Or.inr ((recordsDiffer_iff _ _).mpr fun same => ?_)
      obtain ⟨oa, ma⟩ := importSnapshot_spec.mp (byteImport_spec ha).2
      obtain ⟨ob, mb⟩ := importSnapshot_spec.mp (byteImport_spec hb).2
      rw [eq, ob] at oa
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj oa)
      rcases differ with d | d | d | d | d
      · exact d eq
      · exact d rfl
      · exact d rfl
      · exact d same
      · exact d (utxoMap_eq ma mb same)
    · exact Or.inl eq

theorem SnapshotTrial.reduce (c : RecordCodec R O) (t : SnapshotTrial m R)
    (win : t.winsGame c = true) : t.collision c = true := by
  obtain ⟨A, s, B, u, ha, hb, differ⟩ := (t.winsGame_iff c).mp win
  obtain ⟨x, y, out, ne, eq⟩ := byte_snapshot_binding ha hb differ
  simp [SnapshotTrial.collision, out, ne, eq]

/-- Advantage transfer for any exact joint law, in the paper's form. -/
theorem snapshot_negligible (c : RecordCodec R O) (law : (m : Nat) → OutcomeLaw (SnapshotTrial m R))
    (cr : LawNegligible law (fun _ => SnapshotTrial.collision c)) :
    LawNegligible law (fun _ => SnapshotTrial.winsGame c) :=
  law_negligible_of_reduction (fun _ => SnapshotTrial.reduce c) cr

/-! ## A Kaspa-shaped UTXO record

The fields follow rusty-kaspa master at commit `68cf8a51` (2026-11-29):
`TransactionOutpoint { transaction_id: Hash, index: u32 }` in
`consensus/core/src/tx.rs`, and `UtxoEntry { amount: u64, script_public_key:
ScriptPublicKey, block_daa_score: u64, is_coinbase: bool, covenant_id:
Option<Hash> }` in `consensus/core/src/utxo/utxo_entry.rs`, with
`ScriptPublicKey { version: u16, script }` in
`consensus/core/src/tx/script_public_key.rs`. -/

/-- An outpoint: a 32-byte transaction id and a 32-bit output index. -/
structure Outpoint where
  transactionId : Digest 32
  index : BitVec 32
  deriving DecidableEq

/-- A script public key: a 16-bit version and a script of any length. -/
structure ScriptPublicKey where
  version : BitVec 16
  script : List Byte
  deriving DecidableEq

/-- The fields of rusty-kaspa's `UtxoEntry`, with the entry's outpoint. -/
structure UtxoEntry where
  outpoint : Outpoint
  amount : BitVec 64
  scriptPublicKey : ScriptPublicKey
  blockDaaScore : BitVec 64
  isCoinbase : Bool
  covenantId : Option (Digest 32)
  deriving DecidableEq

/-- `0x00` for `none`, `0x01` followed by the 32 bytes for `some`. -/
def encodeCovenant : Option (Digest 32) → List Byte
  | none => [0#8]
  | some h => 1#8 :: h.bytes

theorem encodeCovenant_append_inj {a b : Option (Digest 32)} {r r' : List Byte}
    (h : encodeCovenant a ++ r = encodeCovenant b ++ r') : a = b ∧ r = r' := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨rfl, (List.cons.inj h).2⟩
    | some y => exact absurd (List.cons.inj h).1 (by decide)
  | some x =>
    cases b with
    | none => exact absurd (List.cons.inj h).1 (by decide)
    | some y =>
      obtain ⟨hx, hr⟩ := List.append_inj (List.cons.inj h).2 (by rw [x.size, y.size])
      exact ⟨congrArg some (Digest.eq_of_bytes hx), hr⟩

/-- Outpoint (transaction id, u32 index), amount (u64), script version (u16),
block DAA score (u64), coinbase flag (one byte), covenant id (`0x00`, or
`0x01` and 32 bytes), then the script with a u64 length prefix. Integers are
little-endian. This byte layout is a proposal; it is not rusty-kaspa's
serialization, which places the script before the DAA score. The script is
last so that the encoding is injective without a bound on its length. -/
def UtxoEntry.encode (u : UtxoEntry) : List Byte :=
  u.outpoint.transactionId.bytes ++ (leBytes 4 u.outpoint.index.toNat ++
    (leBytes 8 u.amount.toNat ++ (leBytes 2 u.scriptPublicKey.version.toNat ++
      (leBytes 8 u.blockDaaScore.toNat ++ (signByte u.isCoinbase :: (encodeCovenant u.covenantId ++
        (leBytes 8 u.scriptPublicKey.script.length ++ u.scriptPublicKey.script)))))))

theorem UtxoEntry.encode_injective (u v : UtxoEntry) (h : u.encode = v.encode) : u = v := by
  obtain ⟨⟨tx, ix⟩, am, ⟨ver, sc⟩, daa, cb, cov⟩ := u
  obtain ⟨⟨tx', ix'⟩, am', ⟨ver', sc'⟩, daa', cb', cov'⟩ := v
  simp only [UtxoEntry.encode] at h
  obtain ⟨htx, h⟩ := List.append_inj h (by rw [tx.size, tx'.size])
  obtain ⟨hix, h⟩ := List.append_inj h (by simp)
  obtain ⟨ham, h⟩ := List.append_inj h (by simp)
  obtain ⟨hver, h⟩ := List.append_inj h (by simp)
  obtain ⟨hdaa, h⟩ := List.append_inj h (by simp)
  obtain ⟨hcb, h⟩ := List.cons.inj h
  obtain ⟨hcov, h⟩ := encodeCovenant_append_inj h
  obtain ⟨_, hsc⟩ := List.append_inj h (by simp)
  cases Digest.eq_of_bytes htx
  cases bitVec_bytes_inj (by decide) hix
  cases bitVec_bytes_inj (by decide) ham
  cases bitVec_bytes_inj (by decide) hver
  cases bitVec_bytes_inj (by decide) hdaa
  cases signByte_inj hcb
  cases hcov
  cases hsc
  rfl

def utxoCodec : RecordCodec UtxoEntry Outpoint :=
  ⟨UtxoEntry.outpoint, UtxoEntry.encode, UtxoEntry.encode_injective⟩

end QuHash.Kaspa
