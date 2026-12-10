import QuHash.Kaspa.Rollback
import QuHash.Kaspa.Encoding

/-! # Regression examples

A toy instance on `Nat` keys (the hash is not collision resistant; it only
makes the statements concrete). Records are pairs `(outpoint, amount)` with
digest `1000 * outpoint + amount`. The examples check that the diffs an
earlier version of `applyDiff` accepted without a check are now rejected by
`applyDiff?`, and that a spend removes the database's record. -/

namespace QuHash.Kaspa.Examples

open Auth

def H : Hash Nat Nat
  | .init => 1
  | .link p e => p * 7919 + e.key * 2 + (if e.plus then 1 else 0) + 3
  | .root h n t => h * 31 + n * 17 + t

abbrev Rec := Nat × Nat

def V : RecordView Rec Nat Nat := ⟨Prod.fst, fun u => u.1 * 1000 + u.2⟩

def ord : KeyOrder Nat where
  le a b := decide (a ≤ b)
  trans := by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
  total := by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  antisymm := by intro a b h1 h2; simp only [decide_eq_true_eq] at *; omega

def n0 : Node Rec Nat Nat Nat := emptyNode H
def d1 : Diff Rec Nat := ⟨[], [(1, 5), (2, 7)]⟩
def n1 := applyDiff ord H V n0 d1
def d2 : Diff Rec Nat := ⟨[1], [(3, 9)]⟩
def n2 := applyDiff ord H V n1 d2

theorem inv0 : NodeInv H V [] n0 (fun _ => false) := emptyNode_inv H V

/-- The first diff passes the check against the empty node. -/
theorem legal1 : DiffLegal V n0.db d1 := (checkDiff_iff inv0 d1).mp (by decide)

theorem inv1 : NodeInv H V (diffEvents ord V n0.db d1) n1 (diffSet V (fun _ => false) n0.db d1) :=
  applyDiff_correct ord H V inv0 legal1

theorem legal2 : DiffLegal V n1.db d2 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, ?_⟩
  · intro p hp
    simp only [d2, List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp
    exact ⟨(1, 5), by decide⟩
  intro a ha p u hu ps
  simp only [d2, List.mem_cons, List.mem_nil_iff, or_false] at ha ps
  subst ha
  rcases (applyDiff_db ord H V legal1 p u).mp hu with ⟨hm, _⟩ | ⟨h, _⟩
  · simp only [d1, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  · simp [n0, emptyNode] at h

/-- The decoded set after `d1` and `d2`. -/
def S2 : Nat → Bool := diffSet V (diffSet V (fun _ => false) n0.db d1) n1.db d2

theorem inv2 : NodeInv H V (diffEvents ord V n0.db d1 ++ diffEvents ord V n1.db d2) n2 S2 :=
  applyDiff_correct ord H V inv1 legal2

/-! ### Spending reads the record from the database

The diff names the outpoint `2`. The removed digest is that of the record in
the database, `(2, 7)`, so `2007` is no longer live after the block. -/

def spend2 : Diff Rec Nat := ⟨[2], []⟩

example : spentRecords n2.db spend2 = [(2, 7)] := by decide

theorem spend2_ok : applyDiff? ord H V n2 spend2 = some (applyDiff ord H V n2 spend2) :=
  applyDiff?_eq_some.mpr ⟨by decide, rfl⟩

example : live (applyDiff ord H V n2 spend2).queue.events 2007 = false := by
  rw [(applyDiff?_queue ord H V inv2 spend2_ok).2.2.1]
  decide

example : (applyDiff ord H V n2 spend2).db 2 = none := by
  cases h : (applyDiff ord H V n2 spend2).db 2 with
  | none => rfl
  | some u =>
    rcases (applyDiff?_db ord H V inv2 spend2_ok 2 u).mp h with ⟨hu, _⟩ | ⟨_, hs⟩
    · simp [spend2] at hu
    · simp [spend2] at hs

/-! ### Diffs that are now rejected -/

/-- Creating a record over the live outpoint `3`. -/
def createOverLive : Diff Rec Nat := ⟨[], [(3, 1)]⟩

example : checkDiff V n2 createOverLive = false := by decide
example : applyDiff? ord H V n2 createOverLive = none :=
  (applyDiff?_rejected (ord := ord) (H := H) (by decide)).1
example : ¬ DiffLegal V n2.db createOverLive :=
  (applyDiff?_eq_none inv2).mp (applyDiff?_rejected (ord := ord) (H := H) (by decide)).1

/-- Spending one outpoint twice. -/
def doubleSpend : Diff Rec Nat := ⟨[2, 2], []⟩

example : applyDiff? ord H V n2 doubleSpend = none := (applyDiff?_rejected (ord := ord) (H := H) (by decide)).1

/-- Spending an outpoint that is not in the database (`1` was spent by `d2`). -/
def spendAbsent : Diff Rec Nat := ⟨[1], []⟩

example : applyDiff? ord H V n2 spendAbsent = none := (applyDiff?_rejected (ord := ord) (H := H) (by decide)).1

/-- A raw block that creates over a live outpoint is rejected as well. -/
example : checkBlock V n2 ⟨[], [(2, 3)]⟩ = false := by decide

/-- A raw block that creates and spends outpoint `5` nets to nothing at that
outpoint. -/
example : (Block.net V ⟨[5, 2], [(5, 1)]⟩).spent = [2] ∧
    (Block.net V ⟨[5, 2], [(5, 1)]⟩).created = [] := by decide

end QuHash.Kaspa.Examples
