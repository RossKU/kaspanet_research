# QuHash: Kaspa node layer (Lean 4)

This directory extends the Lean development of the QuHash paper with the layer
a Kaspa node uses on top of the queue commitment: the snapshot import check
on UTXO records, per-block updates, a byte encoding of hash inputs, and undo
journals for reorgs. It is built by the library `QuHashKaspa` (root
`QuHash/Kaspa.lean`) and reuses the paper's definitions: the queue state
`Auth.State`, the updater `Auth.step` and its action plan `Cost.updatePlan`,
legal histories `Auth.History`, the verifier `importOpening` / `Wire.verify`,
the decoded set `live`, and the extractor `Binding.extract`. The paper's files
are unchanged. `lakefile.toml` gains the second library.

The hash is an arbitrary function throughout. There is no `sorry`, `admit` or
`axiom`. Security statements are pointwise collision reductions with an
explicit extractor, in the style of `QuHash/Theorems.lean` and
`QuHash/Security.lean`.

Build: `lake build` in `quhash/lean` (Lean `v4.19.0`, no Mathlib).

## Modules

### `Records.lean`: snapshot import check

A record type is seen through a `RecordView` (outpoint, queue element
`rid u`). Instantiations put `rid u = H (enc u)`.

* `RecordsMatch V S rs`: each live digest has a record, no record is outside
  the live set, record digests are distinct (so exactly one record per live
  digest, `RecordsMatch.exactlyOne`), outpoints are distinct.
* `checkRecords_iff`: the executable check, which iterates over
  `Bridge.keys`, decides `RecordsMatch`.
* `importSnapshot`: `importOpening` at the commitment, then the record check.
* `honest_snapshot`: completeness for every honest history.
* `RecordsMatch.functional`, `RecordsMatch.utxoMap_iff`: an accepted record
  list is a function from outpoints to records (`utxoMap`).
* `snapshot_binding`: two snapshots accepted for one commitment agree on
  the opening, decoded set, restored state, record set and outpoint map, or
  `extractSnapshot` returns a valid collision: a queue collision from the
  paper's `extract` (distinct openings) or two distinct records with equal
  digest (equal openings). `snapshot_binding_differ` is the win-condition form.
* `wireSnapshot`, `honest_wireSnapshot`, `wire_snapshot_binding`: the same on
  the paper's bit-level `Wire.verify`, ending in two distinct bit strings with
  equal `H` (via `Wire.reduce` or the record search).

### `Block.lean`: block-level update

* `diffEvents`: the canonical queue events of a diff `(R, A)`.
* `applyDiff`: the paper's `step` over these events, and the database update
  keyed by outpoint. The node state `Node` is the full paper queue state plus
  the database.
* `diffEvents_perm`, `applyDiff_perm`, `applyDiff_sets`, `applyBlock_perm`:
  the result depends only on the previous state and on `R`, `A` up to
  permutation (as sets, for duplicate-free lists). The database part uses
  distinct outpoints among created records, which is part of legality.
* `DiffLegal`: spent records are live and distinct; created records have
  fresh distinct outpoints and distinct digests not live after the removals.
* `NodeInv`: a paper `History` for the queue, the database is keyed by
  outpoint, the decoded set is the digest image of the database, and live
  digests identify live records.
* `applyDiff_db`: the new database is `(db \ R) ∪ A`.
* `applyDiff_correct`: a legal diff preserves `NodeInv`; the history is
  extended by the canonical events and the decoded set becomes
  `diffSet V S d = (S \ rid R) ∪ rid A`.
* `applyDiff_queue`: after a legal diff the queue satisfies the paper's
  bound `length ≤ 2·size` (`queue_length`), sign alternation, consistency of
  the cached fields and minus-count index, and exact honest re-import.
* `node_snapshot_complete`, `node_snapshot_binding`, `block_snapshot_binding`:
  completeness and binding of snapshots taken after a block.
  `enumerates_applyDiff` carries an honest record list through a block.
* `Block.net`, `BlockLegal.net`, `applyBlock_correct`, `net_drops_intra`: raw
  blocks in which a record may be created and spent in the same block.

### `Encoding.lean`: byte encoding

* `encodeInput` and `encodeRecord`: tag byte `0x00` init, `0x01` link
  (`previous ‖ sign ‖ key`, length `2m+2`), `0x02` root (`head ‖ u64 LE
  length ‖ tail`, length `2m+9`), `0x03` record (`enc u`, injective `enc`).
* `encodeInput_injective`, `encodeRecord_injective`: injective within each
  kind (roots with length below `2^64`). `encode_head`, `kinds_disjoint`,
  `encode_injective`: the kinds are disjoint and the combined encoding is
  injective.
* `queue_collision_bytes`: a collision in the paper's typed game under this
  encoding is a collision of the byte-level hash `Hb`.
* `byteImport`, `byteReduce`, `byte_snapshot_binding`: the record-layer
  binding at the byte level; `KeyOrder.digest`, `byte_block_snapshot_binding`:
  per-block binding with byte digests.
* `SnapshotTrial.reduce`, `snapshot_negligible`: the game form, transferred
  with the paper's `law_negligible_of_reduction`.
* `UtxoEntry`, `UtxoEntry.encode_injective`, `utxoCodec`: a record with Kaspa's
  UTXO fields (outpoint, amount, script version, script, DAA score, coinbase
  flag) and an injective encoding.

### `Rollback.lean`: undo journals and reorgs

* `Entry`: per endpoint action, `appended` (event, previous tail, previous
  length) or `consumed` (event, previous head, previous length, previous minus
  count of its key). A rotation is `consumed` followed by `appended`. Hashes
  are not inverted; previous endpoints are stored.
* `undoEntry_perform`, `undo_applyDiff`, `undo_applyBlock`: undoing a block's
  journal restores the full previous node state, including the minus-count
  index and the database. No invariant is assumed.
* `journal_size`, `blockJournal_size`: at most `13·|R| + |A|` queue entries and
  at most `|R| + |A|` database entries, each of constant size. The constant
  13 comes from `Cost.worstCaseUpdate`: one append plus at most six
  inspections, each a pop and possibly a rotation append. An insertion adds
  one entry.
* `undoChain_applyChainJ`, `undo_suffix`: undoing `k` journals returns to the
  common ancestor.
* `reorg_eq`, `reorg_suffix`: undoing `k` blocks and applying `k'` blocks gives
  the node state (and journals) of applying the new chain from the common
  ancestor. `reorg_inv`: the node invariant holds after a reorg to a legal
  chain.

## Modeling choices

These are proposals made for this model. They are not Kaspa consensus rules
and are not claimed to match rusty-kaspa.

* **Ordering.** A diff is applied as all removals in ascending key order, then
  all insertions in ascending key order. The key of a record is its queue
  element `rid u`. For `BitVec` keys the order is numeric
  (`KeyOrder.bitVec`), for byte digests it is big-endian numeric, which is
  bytewise lexicographic (`KeyOrder.digest`). `main.tex` mentions outpoint
  order as an example; ordering by digest makes the event list a function of
  the digest multiset.
* **Intra-block create and spend.** Netted out (`Block.net`): such a record
  produces no queue event and no database write.
* **Encoding.** Tag byte plus fixed widths as listed above; digests are `m`
  bytes; the root length field is a little-endian u64, so the byte-level
  receiver rejects openings of `2^64` or more events, as `Wire.verify` does
  for its own length field. The `UtxoEntry` field order and widths are a
  proposal.
* **Records and outpoints.** Abstract types with a `RecordView`; created
  outpoints must be fresh (absent from the database).
* **Transport.** The byte-level results are stated on parsed openings. The
  bit-level results (`wireSnapshot`) use the paper's serialized frames.
* **Journal.** Entries store previous head, tail, length and one minus count,
  so undo is exact for every state. A node that relies on the consistency
  invariant could recompute some of these fields.

## Outside the model

* Serving and verifying pruning-point snapshots over the network, chunking,
  and the relation of the commitment to Kaspa header fields.
* The rusty-kaspa code, its UTXO serialization and its database layout.
* Timing, I/O and memory costs beyond the entry counts above; concurrency.
* Probabilistic or quantum execution models beyond reuse of the paper's
  `OutcomeLaw` interface.
* Consensus validation of transactions and the derivation of a block's diff
  from its transactions (mergeset handling in the DAG); the model starts from
  the diff.
