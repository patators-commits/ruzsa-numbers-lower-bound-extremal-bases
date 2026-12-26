module

public import RuzsaNumbersLowerBoundExtremalBases.Defs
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

theorem expand_cnt (A : Finset G) (f : G → G → G) (x : G) :
    (cnt A f x : ℤ) =
      ∑ a ∈ A, ∑ b ∈ A, if f a b = x then (1 : ℤ) else 0 := by
  calc
    _ = ∑ p ∈ A ×ˢ A,
        if f p.1 p.2 = x then (1 : ℤ) else 0 := by
          rw [← Finset.sum_filter]
          simp [cnt]
    _ = _ := by rw [Finset.sum_product]

theorem weighted (A : Finset G) (f : G → G → G) (w : G → ℤ) :
    (∑ x, (cnt A f x : ℤ) * w x) =
      ∑ a ∈ A, ∑ b ∈ A, w (f a b) := by
  simp_rw [expand_cnt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b _
  simp [ite_mul]

theorem mass (A : Finset G) (f : G → G → G) :
    (∑ x, (cnt A f x : ℤ)) = (A.card : ℤ) * A.card := by
  simpa [nsmul_eq_mul] using weighted A f (fun _ => 1)

theorem diagonal_mass (A : Finset G) :
    (∑ x, diagonal A x) = (A.card : ℤ) := by
  unfold diagonal
  rw [Finset.sum_comm]
  simp

theorem diagonal_nonneg (A : Finset G) (x : G) :
    0 ≤ diagonal A x := by
  unfold diagonal
  apply Finset.sum_nonneg
  intro a _
  split <;> norm_num

theorem difference_zero (A : Finset G) :
    (cnt A (· - ·) 0 : ℤ) = A.card := by
  rw [expand_cnt]
  calc
    _ = ∑ _a ∈ A, (1 : ℤ) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      simp [sub_eq_zero, ha]
    _ = _ := by simp

theorem energy (A : Finset G) :
    (∑ x, (cnt A (· + ·) x : ℤ) * cnt A (· + ·) x) =
    (∑ x, (cnt A (· - ·) x : ℤ) * cnt A (· - ·) x) := by
  rw [weighted A (· + ·) (fun x => (cnt A (· + ·) x : ℤ)),
      weighted A (· - ·) (fun x => (cnt A (· - ·) x : ℤ))]
  simp only [expand_cnt]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d _
  refine Finset.sum_congr rfl ?_
  intro b _
  simp only [sub_eq_sub_iff_add_eq_add, add_comm d c]

theorem representation_parity (A : Finset G) (x : G) :
    ∃ k : ℤ, (cnt A (· + ·) x : ℤ) = 2 * k + diagonal A x := by
  let e := Fintype.equivFin G
  let p : G → G → ℤ := fun a b =>
    if e a < e b ∧ a + b = x then 1 else 0
  refine ⟨∑ a ∈ A, ∑ b ∈ A, p a b, ?_⟩
  have hd :
      (∑ a ∈ A, ∑ b ∈ A,
        if b = a then (if a + a = x then (1 : ℤ) else 0)
        else 0) = diagonal A x := by
    unfold diagonal
    refine Finset.sum_congr rfl ?_
    intro a ha
    simp [ha]
  have hs :
      (∑ a ∈ A, ∑ b ∈ A, p b a) =
      ∑ a ∈ A, ∑ b ∈ A, p a b := by
    rw [Finset.sum_comm]
  rw [expand_cnt]
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A,
        (p a b + p b a +
          (if b = a then (if a + a = x then (1 : ℤ) else 0)
           else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      refine Finset.sum_congr rfl ?_
      intro b _
      rcases lt_trichotomy (e a) (e b) with h | h | h
      · have hn : b ≠ a :=
          fun q => (ne_of_lt h) (congrArg e q.symm)
        simp [p, h, not_lt_of_ge h.le, hn]
      · have hab : a = b := e.injective h
        subst b
        simp [p]
      · have hn : b ≠ a :=
          fun q => (ne_of_lt h) (congrArg e q)
        simp [p, h, not_lt_of_ge h.le, hn, add_comm b a]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hd, hs]
      ring

theorem defect_nonneg (j v : ℤ) : 0 ≤ defect j v := by
  unfold defect
  by_cases h : v ≤ j
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem remainder_nonneg (A : Finset G) (j : ℤ) :
    0 ≤ remainder A j := by
  unfold remainder
  exact Finset.sum_nonneg fun _ _ => defect_nonneg _ _

theorem defect_sum (A : Finset G) (j : ℤ) :
    (∑ x, defect j (cnt A (· - ·) x)) =
      (∑ x, (cnt A (· + ·) x : ℤ) * cnt A (· + ·) x) -
      (2 * j + 1) * ((A.card : ℤ) * A.card) +
      (Fintype.card G : ℤ) * (j * (j + 1)) := by
  calc
    _ = ∑ x, ((cnt A (· - ·) x : ℤ) * cnt A (· - ·) x -
          (2 * j + 1) * (cnt A (· - ·) x : ℤ) +
          j * (j + 1)) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      unfold defect
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, mass, ← energy]

theorem local_estimate (s k d u : ℤ)
    (hu : u = 4 ∨ u = 6)
    (hl : 1 ≤ s) (hh : s ≤ u + 1)
    (hd : 0 ≤ d) (hp : s = 2 * k + d) :
    s * s + 2 * u ≤ (u + 2) * s + (u - 1) * d := by
  have hs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨
      s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hu with rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

theorem energy_budget (A : Finset G) (u j : ℤ)
    (hu : u = 4 ∨ u = 6)
    (h : ∀ x, (1 : ℤ) ≤ cnt A (· + ·) x ∧
      (cnt A (· + ·) x : ℤ) ≤ u + 1) :
    remainder A j + defect j A.card + 2 * u * Fintype.card G ≤
      (u + 2) * ((A.card : ℤ) * A.card) +
      (u - 1) * A.card -
      (2 * j + 1) * ((A.card : ℤ) * A.card) +
      (Fintype.card G : ℤ) * (j * (j + 1)) := by
  have hb :
      (∑ x, ((cnt A (· + ·) x : ℤ) * cnt A (· + ·) x +
        2 * u)) ≤
      ∑ x, ((u + 2) * (cnt A (· + ·) x : ℤ) +
        (u - 1) * diagonal A x) := by
    apply Finset.sum_le_sum
    intro x _
    obtain ⟨k, hk⟩ := representation_parity A x
    exact local_estimate _ k _ u hu (h x).1 (h x).2
      (diagonal_nonneg A x) hk
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, mass, diagonal_mass] at hb
  have he := defect_sum A j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : G)),
      difference_zero] at he
  unfold remainder
  linarith only [hb, he]

theorem five_classification (A : Finset G)
    (hm : 42 ≤ Fintype.card G)
    (h : ∀ x, 1 ≤ cnt A (· + ·) x ∧ cnt A (· + ·) x ≤ 5) :
    Fintype.card G = 45 ∧ A.card = 12 ∧
      ∀ x : G, x ≠ 0 → cnt A (· - ·) x = 3 := by
  have hh : ∀ x, (1 : ℤ) ≤ cnt A (· + ·) x ∧
      (cnt A (· + ·) x : ℤ) ≤ 4 + 1 := by
    intro x
    have hx := h x
    omega
  have b₂ := energy_budget A 4 2 (Or.inl rfl) hh
  have b₃ := energy_budget A 4 3 (Or.inl rfl) hh
  have n₂ := remainder_nonneg A 2
  have n₃ := remainder_nonneg A 3
  unfold defect at b₂ b₃
  have hupper : (Fintype.card G : ℤ) ≤ 4 * (A.card : ℤ) - 3 := by
    linarith only [b₂, n₂]
  have hlower : (A.card : ℤ) * A.card + 6 ≤
      2 * (Fintype.card G : ℤ) + 5 * A.card := by
    linarith only [b₃, n₃]
  have ha_le : A.card ≤ 12 := by
    by_contra ht
    have hp : 0 ≤ ((A.card : ℤ) - 13) * (A.card : ℤ) :=
      mul_nonneg (by omega) (by omega)
    linarith only [hp, hupper, hlower]
  have ha : A.card = 12 := by omega
  rw [ha] at hupper hlower
  norm_num at hupper hlower
  have hm' : Fintype.card G = 45 := by omega
  rw [ha, hm'] at b₂ b₃
  norm_num at b₂ b₃
  have z₂ : remainder A 2 = 0 := by omega
  have z₃ : remainder A 3 = 0 := by omega
  refine ⟨hm', ha, ?_⟩
  intro x hx
  have hz (j : ℤ) (hj : remainder A j = 0) :
      defect j (cnt A (· - ·) x) = 0 := by
    unfold remainder at hj
    have hn : ∀ y ∈ (Finset.univ.erase (0 : G)),
        0 ≤ defect j (cnt A (· - ·) y) :=
      fun _ _ => defect_nonneg _ _
    exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hj x
      (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
  have e₂ := hz 2 z₂
  have e₃ := hz 3 z₃
  unfold defect at e₂ e₃
  rw [mul_eq_zero] at e₂ e₃
  omega

theorem seven_structure (A : Finset G)
    (h : ∀ x, 1 ≤ cnt A (· + ·) x ∧ cnt A (· + ·) x ≤ 7) :
    3 * (Fintype.card G : ℤ) + 3 ≤
        (A.card : ℤ) * A.card + 5 * A.card ∧
    (A.card : ℤ) * A.card + 10 ≤
        4 * (Fintype.card G : ℤ) + 7 * A.card ∧
    remainder A 3 ≤ 12 * ((A.card : ℤ) - 1) := by
  have hh : ∀ x, (1 : ℤ) ≤ cnt A (· + ·) x ∧
      (cnt A (· + ·) x : ℤ) ≤ 6 + 1 := by
    intro x
    have hx := h x
    omega
  have b₂ := energy_budget A 6 2 (Or.inr rfl) hh
  have b₃ := energy_budget A 6 3 (Or.inr rfl) hh
  have b₄ := energy_budget A 6 4 (Or.inr rfl) hh
  have n₂ := remainder_nonneg A 2
  have n₄ := remainder_nonneg A 4
  unfold defect at b₂ b₃ b₄
  refine ⟨?_, ?_, ?_⟩
  · linarith only [b₂, n₂]
  · linarith only [b₄, n₄]
  · linarith only [b₃]

end Energy

theorem attained_of_exists (m : ℕ)
    (h : ∃ r : ℕ, ∃ A : Finset (ZMod m), IsBounded m r A) :
    ∃ A : Finset (ZMod m), IsBounded m (ruzsaNumber m) A := by
  classical
  unfold ruzsaNumber
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem ruzsaNumber_attained (m : ℕ) [NeZero m] :
    ∃ A : Finset (ZMod m), IsBounded m (ruzsaNumber m) A := by
  apply attained_of_exists
  let A : Finset (ZMod m) := Finset.univ
  refine ⟨(A ×ˢ A).card, A, ?_⟩
  intro n
  unfold sigma cnt
  constructor
  · apply Finset.card_pos.mpr
    refine ⟨(0, n), ?_⟩
    simp [A]
  · exact Finset.card_le_card (Finset.filter_subset _ _)

theorem bounded_five_rigidity (m : ℕ) (hm : 42 ≤ m)
    (A : Finset (ZMod m)) (h : IsBounded m 5 A) :
    m = 45 ∧ A.card = 12 ∧
      ∀ x : ZMod m, x ≠ 0 → cnt A (· - ·) x = 3 := by
  let : NeZero m := ⟨by omega⟩
  have hc : 42 ≤ Fintype.card (ZMod m) := by
    rw [ZMod.card]
    exact hm
  have H := five_classification A hc h
  rw [ZMod.card] at H
  exact H

theorem ruzsaNumber_ge_six (m : ℕ)
    (hm : 42 ≤ m) (hne : m ≠ 45) :
    6 ≤ ruzsaNumber m := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨A, hA⟩ := ruzsaNumber_attained m
  by_contra h
  have h5 : IsBounded m 5 A := by
    intro n
    exact ⟨(hA n).1, le_trans (hA n).2 (by omega)⟩
  exact hne (bounded_five_rigidity m hm A h5).1

theorem ruzsaNumber_ge_six_eventually (m : ℕ) (hm : 46 ≤ m) :
    6 ≤ ruzsaNumber m :=
  ruzsaNumber_ge_six m (by omega) (by omega)

theorem extremal_seven_structure (m : ℕ) [NeZero m]
    (hr : ruzsaNumber m ≤ 7)
    (A : Finset (ZMod m)) (hA : A ∈ extremalSets m) :
    3 * (m : ℤ) + 3 ≤ (A.card : ℤ) * A.card + 5 * A.card ∧
    (A.card : ℤ) * A.card + 10 ≤ 4 * (m : ℤ) + 7 * A.card ∧
    remainder A 3 ≤ 12 * ((A.card : ℤ) - 1) := by
  have ha : IsBounded m (ruzsaNumber m) A := hA
  have hb : IsBounded m 7 A :=
    fun n => ⟨(ha n).1, le_trans (ha n).2 hr⟩
  have H := seven_structure A hb
  rw [ZMod.card] at H
  exact H

end Ruzsa

open Ruzsa
