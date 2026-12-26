module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Ruzsa

section Energy

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def cnt (A : Finset G) (f : G → G → G) (x : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => f p.1 p.2 = x)).card

def diagonal (A : Finset G) (x : G) : ℤ :=
  ∑ a ∈ A, if a + a = x then (1 : ℤ) else 0

def defect (j v : ℤ) : ℤ := (v - j) * (v - j - 1)

def remainder (A : Finset G) (j : ℤ) : ℤ :=
  ∑ x ∈ (Finset.univ.erase (0 : G)),
    defect j (cnt A (· - ·) x)

end Energy

def sigma (m : ℕ) (A : Finset (ZMod m)) (n : ZMod m) : ℕ :=
  cnt A (· + ·) n

def IsBounded (m r : ℕ) (A : Finset (ZMod m)) : Prop :=
  ∀ n : ZMod m, 1 ≤ sigma m A n ∧ sigma m A n ≤ r

open scoped Classical in
noncomputable def ruzsaNumber (m : ℕ) : ℕ :=
  if h : ∃ r : ℕ, ∃ A : Finset (ZMod m), IsBounded m r A
  then Nat.find h
  else 0

def extremalSets (m : ℕ) : Set (Finset (ZMod m)) :=
  {A | IsBounded m (ruzsaNumber m) A}

theorem ruzsaNumber_ge_six_eventually (m : ℕ) (hm : 46 ≤ m) :
    6 ≤ ruzsaNumber m := by
  sorry

theorem extremal_seven_structure (m : ℕ) [NeZero m]
    (hr : ruzsaNumber m ≤ 7)
    (A : Finset (ZMod m)) (hA : A ∈ extremalSets m) :
    3 * (m : ℤ) + 3 ≤ (A.card : ℤ) * A.card + 5 * A.card ∧
    (A.card : ℤ) * A.card + 10 ≤ 4 * (m : ℤ) + 7 * A.card ∧
    remainder A 3 ≤ 12 * ((A.card : ℤ) - 1) := by
  sorry

end Ruzsa

open Ruzsa
