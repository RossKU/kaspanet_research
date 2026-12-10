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

The hash is an arbitrary function throughout. There is no `sorry`, `admit`,
`axiom`, `native_decide`, `opaque` or `implemented_by`; `#print axioms` on the
main theorems lists only the standard `propext`, `Quot.sound` and
`Classical.choice`. Security statements are pointwise collision reductions
with an explicit extractor, in the style of `QuHash/Theorems.lean` and
`QuHash/Security.lean`.

Build: `lake build` in `quhash/lean` (Lean `v4.19.0`, no Mathlib).

## Modules

### `Records.lean`: snapshot import check

The check is the one in the "Snapshot transfer" subsection of `main.tex`.
A record type is seen through a `RecordView` (outpoint, queue element
`rid u`).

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
  `extractSnapshot` returns a valid `SnapshotCollision`: a queue collision
  from the paper's `extract` (distinct openings) or two distinct records with
  equal `V.rid` (equal openings). `snapshot_binding_differ` is the
  win-condition form: different openings, decoded sets, restored states,
  record sets or outpoint maps.
* `wireSnapshot`, `honest_wireSnapshot`, `wire_snapshot_binding`: the same on
  the paper's bit-level `Wire.verify` with `rid u = H (enc u)` and injective
  `enc`: the two snapshots agree on the frame, decoded set, restored state,
  record set and outpoint map, or `wireReduce` returns two distinct bit
  strings with equal `H` (via `Wire.reduce` or the record search).
  `wire_snapshot_binding_differ` is the win-condition form.

### `Block.lean`: block-level update

* `Diff`: the spent outpoints `R` and the created records `A`. The record
  removed at a spent outpoint is read from the database (`spentRecords`).
* `diffEvents`: the canonical queue events of a diff against a database.
* `applyDiff`: the paper's `step` over these events, and the database update
  keyed by outpoint. The node state `Node` is the full paper queue state plus
  the database. `applyDiff` does not check its argument; see `applyDiff?`.
* `diffEvents_perm`, `applyDiff_perm`, `applyDiff_sets`, `applyBlock_perm`:
  the result depends only on the previous state and on `R`, `A` up to
  permutation (as sets, for duplicate-free lists). `applyDiff_perm`,
  `applyDiff_sets` and `applyBlock_perm` assume distinct outpoints among
  created records.
* `DiffLegal`: spent outpoints are distinct and present in the database;
  created records have fresh distinct outpoints and distinct digests not live
  after the removals.
* `NodeInv`: a paper `History` for the queue, the database is keyed by
  outpoint, the decoded set is the digest image of the database, and live
  digests identify live records.
* `applyDiff_db`: under `DiffLegal`, the new database holds `u` at `p` iff
  `u` is created with outpoint `p`, or the old database holds `u` at `p` and
  `p` is not spent.
* `applyDiff_correct`: a legal diff preserves `NodeInv`; the history is
  extended by the canonical events and the decoded set becomes
  `diffSet V S db d = (S \ rid db[R]) ∪ rid A`.
* `applyDiff_queue`: after a legal diff the queue satisfies the paper's
  bound `length ≤ 2·size` (`queue_length`), sign alternation, consistency of
  the cached fields and minus-count index, and exact honest re-import.
* `node_snapshot_complete`, `node_snapshot_binding`, `block_snapshot_binding`:
  completeness and binding of snapshots taken after a block.
  `enumerates_applyDiff` carries an honest record list through a block
  (`diffRecords`).
* **Checked update.** `checkDiff` is an executable check; `checkDiff_iff`:
  for a node satisfying `NodeInv`, `checkDiff V n d = true ↔ DiffLegal V n.db d`.
  `applyDiff?` returns `none` when the check fails (`applyDiff?_rejected`:
  the result is `none` and `getD n` is `n`; `applyDiff?_eq_none`: under
  `NodeInv`, `none` iff the diff is not legal). `applyDiff?_correct`,
  `applyDiff?_db`, `applyDiff?_queue`, `applyDiff?_enumerates`,
  `applyDiff?_snapshot_binding` state the results above with the legality
  hypothesis replaced by acceptance (`applyDiff? … = some n'`).
  `applyDiff?_perm` needs no uniqueness hypothesis, `applyDiff?_sets` takes
  duplicate-free lists. `applyDiff?_getD_inv`: from a node satisfying
  `NodeInv`, the node after any submitted diff (`getD n`) satisfies `NodeInv`.
* `Block`, `Block.net`, `BlockLegal.net`, `applyBlock_correct`,
  `net_drops_intra`: raw blocks, in which an output may be created and spent
  in the same block. `checkBlock_iff` and `applyBlock?_correct` are the
  checked forms.

### `Encoding.lean`: byte encoding

* `encodeInput` and `encodeRecord`: tag byte `0x00` init, `0x01` link
  (`previous ‖ sign ‖ key`, length `2m+2`), `0x02` root (`head ‖ u64 LE
  length ‖ tail`, length `2m+9`), `0x03` record (`enc u`, injective `enc`).
* `encodeInput_injective`, `encodeRecord_injective`: injective within each
  kind (roots with length below `2^64`). `encode_head`, `kinds_disjoint`,
  `encode_injective`: the kinds are disjoint and the combined encoding is
  injective on inputs that fit.
* `queue_collision_bytes`: a collision in the paper's typed game under this
  encoding, on a pair whose inputs both fit (`Input.Fits (2 ^ 64)`: root
  lengths below `2^64`), is a collision of the byte-level hash `Hb`.
* `byteImport`: `importSnapshot` with `rid u = Hb (encodeRecord c u)`, for
  openings of fewer than `2^64` events. `byte_snapshot_complete`,
  `byte_node_snapshot_complete`: completeness for honest queues of fewer than
  `2^64` events.
* `byteReduce`, `byte_snapshot_binding`: two snapshots accepted by
  `byteImport` for one commitment whose openings, decoded sets, restored
  states, record sets or outpoint maps differ give two distinct byte strings
  with equal `Hb`. `KeyOrder.digest`, `byte_block_snapshot_binding`,
  `byte_applyDiff?_snapshot_binding`: per-block binding with byte digests,
  assuming the new queue has fewer than `2^64` events.
* `SnapshotTrial.winsGame_iff`, `SnapshotTrial.reduce`, `snapshot_negligible`:
  the game form, transferred with the paper's `law_negligible_of_reduction`.
  `winsGame_iff`: the adversary wins iff both snapshots are accepted and they
  differ in opening, decoded set, restored state, record set or outpoint map.
* `UtxoEntry`, `UtxoEntry.encode_injective`, `utxoCodec`: a record with the
  fields of rusty-kaspa's `UtxoEntry` and its outpoint, and an injective
  encoding. The fields follow rusty-kaspa master at commit `68cf8a51`
  (2026-11-29; `consensus/core/src/utxo/utxo_entry.rs`, `tx.rs`,
  `tx/script_public_key.rs`), in this order:
  * `outpoint`: `transactionId` (32 bytes), `index` (u32);
  * `amount` (u64);
  * `scriptPublicKey`: `version` (u16), `script` (bytes);
  * `blockDaaScore` (u64);
  * `isCoinbase` (bool);
  * `covenantId` (`Option` of a 32-byte hash).

  `UtxoEntry.encode` writes: transaction id, index (u32 LE), amount (u64 LE),
  script version (u16 LE), block DAA score (u64 LE), coinbase byte (`0x01` or
  `0x00`), covenant id (`0x00`, or `0x01` followed by 32 bytes), script length
  (u64 LE), script.

### `Rollback.lean`: undo journals and reorgs

A QuHash state holds the whole queue, so a node that follows reorgs keeps an
undo journal per block.

* `Entry`: per endpoint action, `appended` (event, previous tail, previous
  length) or `consumed` (event, previous head, previous length, previous minus
  count of its key). A rotation is `consumed` followed by `appended`. Hashes
  are not inverted; previous endpoints are stored.
* `undoEntry_perform`, `undo_applyDiff`, `undo_applyBlock`: undoing a block's
  journal restores the full previous node state, including the minus-count
  index and the database. No invariant is assumed.
* `journal_size`, `blockJournal_size`: a block's journal has a bounded number
  of entries: at most `13·|R| + |A|` queue entries and at most `|R| + |A|`
  database entries. A queue entry holds one event, one digest and one or two
  natural numbers; a database entry holds one outpoint and one optional
  record. The constant 13 comes from `Cost.worstCaseUpdate`: one append plus
  at most six inspections, each a pop and possibly a rotation append. An
  insertion adds one entry.
* `undoChain_applyChainJ`, `undo_suffix`: undoing `k` journals returns to the
  common ancestor.
* `reorg_eq`, `reorg_suffix`: undoing `k` blocks and applying `k'` blocks gives
  the node state (and journals) of applying the new chain from the common
  ancestor. For a new chain that is legal block by block (`ChainLegal`):
  `reorg_inv` (from an ancestor satisfying `NodeInv`, the node invariant
  holds), `reorg_enumerates` (an enumeration of the ancestor's database is
  carried to the new node, `chainRecords`) and `reorg_snapshot_binding` (with
  both hypotheses, a snapshot accepted at the new commitment is the new node's
  opening, queue state and database, or a collision is extracted).
* Checked chains: `applyBlockJ?` and `applyChainJ?` check each block with
  `checkBlock` and stop with `none` at the first failure; `reorg?` undoes
  journals and applies the new blocks with checks. `undo_applyBlockJ?`,
  `undo_applyChainJ?`: exact undo of accepted blocks and chains.
  `applyChainJ?_eq`, `applyChainJ?_legal`: an accepted chain is the unchecked
  chain and is `ChainLegal` (from a node satisfying `NodeInv`). `reorg?_eq`:
  after an accepted old chain, `reorg?` equals the checked application of the
  new chain from the ancestor. `reorg?_inv`: from an ancestor satisfying
  `NodeInv` with an enumeration of its database, after an accepted old chain
  and an accepted reorg, the node is the new chain applied to the ancestor,
  satisfies `NodeInv`, and carries the enumeration.

### `Examples.lean`: regression examples

A toy instance on `Nat` keys. A spend of outpoint `2` removes the database's
record `(2, 7)` and its digest `2007` is no longer live. Creating over a live
outpoint, spending an outpoint twice, and spending an outpoint absent from the
database are rejected by `applyDiff?`; creating over a live outpoint is shown
not legal (`¬ DiffLegal`). A raw block creating over a live outpoint fails
`checkBlock`, and a block that creates and spends one outpoint nets it out.

## Scope of the typed results

At the typed level (`Records.lean`, `Block.lean`, `Rollback.lean`) the queue
hash `H` and the record digest `V.rid` are separate functions. The record
branch of `snapshot_binding`, `node_snapshot_binding`, `block_snapshot_binding`
and `reorg_snapshot_binding` is a collision of `V.rid` (two distinct records
with equal `V.rid`), not of `H`. A collision of a single hash function is
given by `wire_snapshot_binding` (bit level, `rid u = H (enc u)`) and by
`byte_snapshot_binding`, `byte_block_snapshot_binding` and
`byte_applyDiff?_snapshot_binding` (byte level, `rid u = Hb (encodeRecord c u)`).

## Weaker than you might expect

* **u64 length field.** `byteImport` rejects openings of `2^64` or more
  events. Byte-level completeness (`byte_snapshot_complete`,
  `byte_node_snapshot_complete`) and the per-block byte theorems
  (`byte_block_snapshot_binding`, `byte_applyDiff?_snapshot_binding`, which
  use it as hypothesis `small`) assume the queue has fewer than `2^64`
  events; this is not derived. The paper's `Wire.verify` uses a field of
  `bits + 3` bits, and `QuHash.length_field_fits` shows that every honest
  queue of `bits`-bit keys fits it (length `≤ 2·size ≤ 2·2^bits`). The
  analogous bound for `m`-byte digests is `2·256^m`, which exceeds `2^64` for
  `m ≥ 8`.
* **Typed record collisions** are collisions of `V.rid`; see the previous
  section.
* **Checks against the live set.** `checkDiff_iff` and `checkBlock_iff` hold
  for nodes satisfying `NodeInv`: the last condition of `DiffLegal` quantifies
  over the database, and the check tests it on the queue's live set.
  `emptyNode` satisfies `NodeInv` (`emptyNode_inv`), and `applyDiff?_getD_inv`
  preserves it for any submitted diff.
* **Unchecked functions remain.** `applyDiff`, `applyBlock`, `applyChainJ`
  and `reorg` do not check their arguments; their theorems take `DiffLegal`,
  `BlockLegal` or `ChainLegal` as hypotheses.
* **Byte layout.** The `UtxoEntry` field set follows rusty-kaspa; the byte
  layout does not. rusty-kaspa's serialization places the script before the
  block DAA score; here the script is last, so that injectivity needs no bound
  on its length.
* **Not modeled:**
  * serving and verifying pruning-point snapshots over the network, chunking,
    and the relation of the commitment to Kaspa header fields;
  * the rusty-kaspa code, its UTXO serialization and its database layout;
  * timing, I/O and memory costs beyond the entry counts above, and
    concurrency;
  * consensus validation of transactions and the derivation of a block's
    diff from its transactions (mergeset handling in the DAG); the model
    starts from the diff;
  * probabilistic or quantum execution models beyond reuse of the paper's
    `OutcomeLaw` interface.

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
* **Spends by outpoint.** A diff names spent outpoints; the removed record is
  the database's record at that outpoint.
* **Intra-block create and spend.** Netted out (`Block.net`): a created record
  whose outpoint is spent in the same block produces no queue event and no
  database write.
* **Encoding.** Tag byte plus fixed widths as listed above; digests are `m`
  bytes; the root length field is a little-endian u64. The `UtxoEntry` byte
  layout is listed above.
* **Records and outpoints.** Abstract types with a `RecordView`; created
  outpoints must be fresh (absent from the database).
* **Transport.** The byte-level results are stated on parsed openings. The
  bit-level results (`wireSnapshot`) use the paper's serialized frames.
* **Journal.** Entries store previous head, tail, length and one minus count,
  so undo is exact for every state. A node that relies on the consistency
  invariant could recompute some of these fields.
