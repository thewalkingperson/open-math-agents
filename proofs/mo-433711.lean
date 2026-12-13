import OMAStatements.S_mo_433711
import Mathlib

-- Proof: map B_4 to SL(2, Z) by sending σ_1, σ_3 to [[1,1],[0,1]] and σ_2 to [[1,0],[-1,1]];
-- the two braids go to parabolic matrices, and ping-pong on the slopes of first columns
-- (in the coordinates x - y, x + y) shows that their images generate a free group.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_433711
open OMA.S_mo_433711

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The image of `σ_1` (and of `σ_3`). -/
def mA : SL2 := ⟨!![1, 1; 0, 1], by decide⟩

/-- The image of `σ_2`. -/
def mB : SL2 := ⟨!![1, 0; -1, 1], by decide⟩

/-- The image of `σ_1⁻¹ σ_2 σ_1`. -/
def mP : SL2 := ⟨!![2, 1; -1, 0], by decide⟩

/-- The image of `σ_2⁻¹ σ_3 σ_2`. -/
def mQ : SL2 := ⟨!![0, 1; -1, 2], by decide⟩

/-- A witness for the second ping-pong set. -/
def mR : SL2 := ⟨!![1, 0; 1, 1], by decide⟩

lemma vm (A C : SL2) : (A * C).1 = A.1 * C.1 := rfl

lemma braid_AB : mA * mB * mA = mB * mA * mB := by
  apply Subtype.ext
  rw [vm, vm, vm, vm]
  simp [mA, mB]

lemma eqP : mA⁻¹ * mB * mA = mP := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  rw [vm, vm]
  simp [mA, mB, mP]

lemma eqQ : mB⁻¹ * mA * mB = mQ := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  rw [vm, vm]
  simp [mA, mB, mQ]

/-- Generators of `B_4` go to `A, B, A` (through `B_4 → B_3 → SL(2, ℤ)`). -/
def gen (i : Fin (4 - 1)) : SL2 := if (i : ℕ) = 1 then mB else mA

lemma rels : ∀ r ∈ braidRels 4, FreeGroup.lift gen r = 1 := by
  rintro r ⟨⟨i, hi⟩, ⟨j, hj⟩, (⟨hij, rfl⟩ | ⟨hij, rfl⟩)⟩
  · simp only at hij hi hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 2 := by omega
    simp [gen]
  · simp only at hij hi hj
    have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [gen, braid_AB]
    · simp [gen, braid_AB.symm]

/-- The representation `B_4 → SL(2, ℤ)`. -/
def rep : B 4 →* SL2 := PresentedGroup.toGroup rels

lemma r13 : rep b13 = mP := by
  simp [rep, b13, sgen, PresentedGroup.toGroup.of, gen, eqP]

lemma r24 : rep b24 = mQ := by
  simp [rep, b24, sgen, PresentedGroup.toGroup.of, gen, eqQ]

/-- `u = x - y` for the first column `(x, y)` of `M`. -/
def U (M : SL2) : ℤ := M.1 0 0 - M.1 1 0

/-- `w = x + y` for the first column `(x, y)` of `M`. -/
def W (M : SL2) : ℤ := M.1 0 0 + M.1 1 0

lemma uv (M : SL2) : ¬ (U M = 0 ∧ W M = 0) := by
  rintro ⟨h1, h2⟩
  have hx : M.1 0 0 = 0 := by unfold U W at *; omega
  have hy : M.1 1 0 = 0 := by unfold U W at *; omega
  have hd := M.2
  rw [Matrix.det_fin_two, hx, hy] at hd
  simp at hd

lemma pPQ (M : SL2) : U (mP * M) = U M + 2 * W M ∧ W (mP * M) = W M ∧
    U (mQ * M) = U M ∧ W (mQ * M) = W M - 2 * U M := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try unfold U) <;> (try unfold W) <;> rw [vm] <;>
    simp [mP, mQ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma pIi (M : SL2) : U (mP⁻¹ * M) = U M - 2 * W M ∧ W (mP⁻¹ * M) = W M ∧
    U (mQ⁻¹ * M) = U M ∧ W (mQ⁻¹ * M) = W M + 2 * U M := by
  obtain ⟨h1, h2, -, -⟩ := pPQ (mP⁻¹ * M)
  obtain ⟨-, -, h3, h4⟩ := pPQ (mQ⁻¹ * M)
  rw [mul_inv_cancel_left] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma hA1 (u w : ℤ) (h : ¬ (u * w + w ^ 2 < 0)) : w = 0 ∨ w ^ 2 ≤ (u + 2 * w) * w := by
  right; push Not at h; nlinarith

lemma hA2 (u w : ℤ) (h : ¬ (w = 0 ∨ w ^ 2 ≤ u * w)) : (u - 2 * w) * w + w ^ 2 < 0 := by
  push Not at h; nlinarith

lemma hB1 (u w : ℤ) (hnz : ¬ (u = 0 ∧ w = 0)) (h : ¬ (0 < u * w ∧ u * w < w ^ 2)) :
    w - 2 * u ≠ 0 ∧ -((w - 2 * u) ^ 2) ≤ u * (w - 2 * u) ∧ u * (w - 2 * u) ≤ 0 := by
  rcases lt_trichotomy u 0 with hu | hu | hu <;> rcases lt_trichotomy w 0 with hw | hw | hw
  all_goals try (subst hu; subst hw; simp at hnz)
  all_goals
    by_cases h1 : 0 < u * w
    · have h2 : w ^ 2 ≤ u * w := by
        by_contra h3; push Not at h3; exact h ⟨h1, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro h4; nlinarith
      · nlinarith
      · nlinarith
    · push Not at h1
      refine ⟨?_, ?_, ?_⟩
      · intro h4; nlinarith
      · nlinarith
      · nlinarith

lemma hB2 (u w : ℤ) (hnz : ¬ (u = 0 ∧ w = 0)) (h : ¬ (w ≠ 0 ∧ -(w ^ 2) ≤ u * w ∧ u * w ≤ 0)) :
    0 < u * (w + 2 * u) ∧ u * (w + 2 * u) < (w + 2 * u) ^ 2 := by
  rcases lt_trichotomy u 0 with hu | hu | hu <;> rcases lt_trichotomy w 0 with hw | hw | hw
  all_goals try (subst hu; subst hw; simp at hnz)
  all_goals
    by_cases hw0 : w = 0
    · subst hw0
      constructor <;> nlinarith
    · by_cases h1 : 0 < u * w
      · constructor <;> nlinarith
      · push Not at h1
        have h2 : u * w < -(w ^ 2) := by
          by_contra h3; push Not at h3; exact h ⟨hw0, h3, h1⟩
        constructor <;> nlinarith

/-- Ping-pong sets (slopes `s = u / w` of the first column): `X 0 = [1, ∞]`, `X 1 = [-1, 0]`. -/
def X : Fin 2 → Set SL2 :=
  ![{M | W M = 0 ∨ W M ^ 2 ≤ U M * W M},
    {M | W M ≠ 0 ∧ -(W M ^ 2) ≤ U M * W M ∧ U M * W M ≤ 0}]

/-- Ping-pong sets: `Y 0 = [-∞, -1)`, `Y 1 = (0, 1)`. -/
def Y : Fin 2 → Set SL2 :=
  ![{M | U M * W M + W M ^ 2 < 0},
    {M | 0 < U M * W M ∧ U M * W M < W M ^ 2}]

lemma dX : Disjoint (X 0) (X 1) := by
  rw [Set.disjoint_left]; intro M h1 h2
  simp [X] at h1 h2
  obtain ⟨h2a, h2b, h2c⟩ := h2
  rcases h1 with h1 | h1
  · exact h2a h1
  · exact h2a (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

lemma dY : Disjoint (Y 0) (Y 1) := by
  rw [Set.disjoint_left]; intro M h1 h2
  simp [Y] at h1 h2
  nlinarith [sq_nonneg (W M)]

lemma dXY (i j : Fin 2) : Disjoint (X i) (Y j) := by
  rw [Set.disjoint_left]; intro M h1 h2
  fin_cases i <;> fin_cases j <;> simp [X, Y] at h1 h2
  all_goals first
    | nlinarith [sq_nonneg (W M)]
    | (rcases h1 with h1 | h1 <;> (try (rw [h1] at h2; simp at h2)) <;> nlinarith [sq_nonneg (W M)])

lemma disj {Z : Fin 2 → Set SL2} (h : Disjoint (Z 0) (Z 1)) (i j : Fin 2) (hij : i ≠ j) :
    Disjoint (Z i) (Z j) := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact h
      | exact h.symm

-- Forward and inverse ping-pong inclusions, proved together so that the long
-- `simp only` unfolding of `X`/`Y` membership occurs only once.
open scoped Pointwise in
lemma steps : (∀ i, ![mP, mQ] i • (Y i)ᶜ ⊆ X i) ∧
    ∀ i, (![mP, mQ] i)⁻¹ • (X i)ᶜ ⊆ Y i := by
  constructor <;> intro i <;> fin_cases i <;> rw [Set.smul_set_subset_iff] <;> intro M hM <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, X, Y, Set.mem_compl_iff, Set.mem_ofPred_eq, smul_eq_mul] at hM ⊢
  · rw [(pPQ M).1, (pPQ M).2.1]; exact hA1 _ _ hM
  · rw [(pPQ M).2.2.1, (pPQ M).2.2.2]; exact hB1 _ _ (uv M) hM
  · rw [(pIi M).1, (pIi M).2.1]; exact hA2 _ _ hM
  · rw [(pIi M).2.2.1, (pIi M).2.2.2]; exact hB2 _ _ (uv M) hM

lemma free_PQ : Function.Injective (FreeGroup.lift ![mP, mQ]) := by
  apply FreeGroup.injective_lift_of_ping_pong (a := ![mP, mQ]) X Y
  · intro i
    fin_cases i
    · refine ⟨1, ?_⟩
      simp [X, U, W]
    · refine ⟨mR, ?_⟩
      simp only [X, Fin.mk_one, Matrix.cons_val_one, U, W]
      show ¬ ((1 : ℤ) + 1 = 0) ∧ -(((1 : ℤ) + 1) ^ 2) ≤ (1 - 1) * (1 + 1) ∧ ((1 : ℤ) - 1) * (1 + 1) ≤ 0
      norm_num
  · intro i j hij
    exact disj dX i j hij
  · intro i j hij
    exact disj dY i j hij
  · exact dXY
  · exact steps.1
  · simpa using steps.2

theorem solution : Function.Injective (FreeGroup.lift ![b13, b24]) := by
  have hcomp : rep.comp (FreeGroup.lift ![b13, b24]) = FreeGroup.lift ![mP, mQ] := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · simp [r13]
    · simp [r24]
  intro x y hxy
  apply free_PQ
  rw [← hcomp]
  simp [hxy]

end OMA.P_mo_433711

theorem OMA.solution : type_of% @OMA.S_mo_433711.main := OMA.P_mo_433711.solution
