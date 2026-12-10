import QuHash.Kaspa.Records
import QuHash.Kaspa.Block
import QuHash.Kaspa.Rollback
import QuHash.Kaspa.Encoding
import QuHash.Kaspa.Examples

/-! # Kaspa node layer

An extension of the QuHash development with the layer a Kaspa node uses on
top of the paper's queue commitment. See `QuHash/Kaspa/README.md`.

* `QuHash.Kaspa.Records`: the snapshot import check (records, outpoints,
  completeness, binding to a queue or record-digest collision).
* `QuHash.Kaspa.Block`: canonical per-block update, order independence,
  `(S \ R) ∪ A`, preserved queue invariants, per-block binding, the
  executable legality check and the checked update.
* `QuHash.Kaspa.Encoding`: domain-separated byte encoding, injectivity,
  disjoint kinds, byte-level collision reductions and the game form.
* `QuHash.Kaspa.Rollback`: per-block undo journals, exact undo, linear
  journal size, reorgs.
* `QuHash.Kaspa.Examples`: regression examples on a toy instance.

The ordering and the encoding are proposals made for this model. They are
not Kaspa consensus rules.
-/
