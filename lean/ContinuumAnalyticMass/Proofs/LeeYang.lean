-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContinuumAnalyticMass.Defs.Core

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

@[expose] public section

/-!
# Lemma 2.2 (`cmp:ly`): Lee–Yang Positivity and Uniform Complex Schwinger Bounds

Proves both parts of Lemma 2.2:
1. **Part (i) (`lemma_2_2_ising_pos`, unconditional):** On any finite simple graph `G = (V, E)`
   with nonnegative couplings `β_e ≥ 0` and complex site fields `h_y` with `Re h_y > 0`, the
   partition function `Z_G(β, h)` is nonzero and `Re ⟨σ_x⟩_{G, β, h} > 0` for every `x ∈ V`
   (proved via edge-by-edge Asano contraction and the Lee–Yang polynomial decomposition
   `P(z) = P_+ + z_x P_-`).
2. **Part (ii) (`lemma_2_2_complex_schwinger`):** Combines the Schwarz positive-real-part bound
   along a disc chain in `ℍ_+`, polydisc Cauchy derivative estimates for `mixedPartialZero`, and
   Montel's normal-families theorem + the 1D identity theorem to prove that every continuum
   `n`-point connected Schwinger function `S_conn` extends uniquely to an analytic function on
   `ℍ_+` with a uniform bound `C(K, n)` on every compact `K ⊆ ℍ_+` independent of test centers.
-/

namespace ContinuumAnalyticMass

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

/-! ### Part 1: Finite-Graph Lee–Yang Circle Theorem and Positivity (Lemma 2.2(i)) -/

private lemma one_edge_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {A z₁ z₂ : ℂ} (hA1 : ‖A‖ < 1) (hAim : A.im = 0)
    (hz₁ : ‖z₁‖ < r) (hz₂ : ‖z₂‖ < r) :
    1 + A * (z₁ + z₂) + z₁ * z₂ ≠ 0 := by
  have h1Az₁_ne : 1 + A * z₁ ≠ 0 := by
    intro h
    have h1 : ‖A * z₁‖ = 1 := by
      have : A * z₁ = -1 := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_one]
    have h2 : ‖A * z₁‖ < 1 := by
      rw [norm_mul]
      have hz₁1 : ‖z₁‖ < 1 := lt_trans hz₁ hr1
      nlinarith [norm_nonneg A, norm_nonneg z₁]
    linarith
  have hnorm_ge : ‖A + z₁‖ ≤ ‖1 + A * z₁‖ := by
    have hdiff : ‖1 + A * z₁‖ ^ 2 - ‖A + z₁‖ ^ 2 =
        (1 - ‖A‖ ^ 2) * (1 - ‖z₁‖ ^ 2) - 4 * A.im * z₁.im := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.one_re, Complex.one_im]
      ring
    rw [hAim] at hdiff
    have h1A_pos : 0 < 1 - ‖A‖ ^ 2 := by nlinarith [norm_nonneg A]
    have hz₁1 : ‖z₁‖ < 1 := lt_trans hz₁ hr1
    have h1z_pos : 0 < 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
    have hsq : ‖A + z₁‖ ^ 2 ≤ ‖1 + A * z₁‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (A + z₁), norm_nonneg (1 + A * z₁)]
  intro h0
  have heq : (A + z₁) * z₂ = -(1 + A * z₁) := by linear_combination h0
  have hnorm_eq : ‖A + z₁‖ * ‖z₂‖ = ‖1 + A * z₁‖ := by
    rw [← norm_mul, heq, norm_neg]
  have h1Az₁_pos : 0 < ‖1 + A * z₁‖ := norm_pos_iff.mpr h1Az₁_ne
  have hAz₁_pos : 0 < ‖A + z₁‖ := by
    by_contra h
    push_neg at h
    have hz : ‖A + z₁‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hz, zero_mul] at hnorm_eq
    linarith
  have hz₂_ge : 1 ≤ ‖z₂‖ := by nlinarith
  linarith

private lemma asano_contract_2 {c₀ c₁ c₂ c₁₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : ∀ z₁ z₂ : ℂ, ‖z₁‖ < r₁ → ‖z₂‖ < r₂ →
      c₀ + c₁ * z₁ + c₂ * z₂ + c₁₂ * z₁ * z₂ ≠ 0) :
    ∀ z : ℂ, ‖z‖ < r₁ * r₂ → c₀ + c₁₂ * z ≠ 0 := by
  have hc₀ : c₀ ≠ 0 := by
    have h0 := h 0 0 (by simpa using hr₁) (by simpa using hr₂)
    simpa using h0
  intro z hz
  by_cases hc₁₂ : c₁₂ = 0
  · simp [hc₁₂, hc₀]
  by_cases hz0 : z = 0
  · simp [hz0, hc₀]
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hprod_pos : 0 < r₁ * r₂ := mul_pos hr₁ hr₂
  set t : ℝ := Real.sqrt (‖z‖ / (r₁ * r₂))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hznorm_pos hprod_pos)
  have ht_lt : t < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (div_nonneg hznorm_pos.le hprod_pos.le) ((div_lt_one hprod_pos).mpr hz)
  set ρ₁ : ℝ := t * r₁
  set ρ₂ : ℝ := t * r₂
  have hρ₁_pos : 0 < ρ₁ := mul_pos ht_pos hr₁
  have hρ₂_pos : 0 < ρ₂ := mul_pos ht_pos hr₂
  have hρ₁_lt : ρ₁ < r₁ := by nlinarith
  have hρ₂_lt : ρ₂ < r₂ := by nlinarith
  have hρ_prod : ρ₁ * ρ₂ = ‖z‖ := by
    have ht_sq : t ^ 2 = ‖z‖ / (r₁ * r₂) :=
      Real.sq_sqrt (div_nonneg hznorm_pos.le hprod_pos.le)
    calc ρ₁ * ρ₂ = t ^ 2 * (r₁ * r₂) := by dsimp [ρ₁, ρ₂]; ring
      _ = (‖z‖ / (r₁ * r₂)) * (r₁ * r₂) := by rw [ht_sq]
      _ = ‖z‖ := div_mul_cancel₀ _ hprod_pos.ne'
  set a : ℂ := c₁₂ * (ρ₁ : ℂ) * (ρ₂ : ℂ)
  set b : ℂ := c₁ * (ρ₁ : ℂ) + c₂ * (ρ₂ : ℂ)
  have ha_ne : a ≠ 0 := by
    dsimp [a]
    exact mul_ne_zero (mul_ne_zero hc₁₂ (Complex.ofReal_ne_zero.mpr hρ₁_pos.ne'))
      (Complex.ofReal_ne_zero.mpr hρ₂_pos.ne')
  have hQ_ne : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a * ζ ^ 2 + b * ζ + c₀ ≠ 0 := by
    intro ζ hζ
    have h1 : ‖(ρ₁ : ℂ) * ζ‖ < r₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₁_pos]; nlinarith
    have h2 : ‖(ρ₂ : ℂ) * ζ‖ < r₂ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₂_pos]; nlinarith
    have hne := h ((ρ₁ : ℂ) * ζ) ((ρ₂ : ℂ) * ζ) h1 h2
    have heq : a * ζ ^ 2 + b * ζ + c₀ =
        c₀ + c₁ * ((ρ₁ : ℂ) * ζ) + c₂ * ((ρ₂ : ℂ) * ζ) +
          c₁₂ * ((ρ₁ : ℂ) * ζ) * ((ρ₂ : ℂ) * ζ) := by dsimp [a, b]; ring
    rw [heq]; exact hne
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c₀) (by norm_num : 0 < 2)
  set α : ℂ := (-b + δ) / (2 * a)
  set β : ℂ := (-b - δ) / (2 * a)
  have h2a_ne : (2 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha_ne
  have hα_root : a * α ^ 2 + b * α + c₀ = 0 := by
    dsimp [α]; field_simp [h2a_ne]; linear_combination hδ
  have hβ_root : a * β ^ 2 + b * β + c₀ = 0 := by
    dsimp [β]; field_simp [h2a_ne]; linear_combination hδ
  have hα_gt : 1 < ‖α‖ := by
    by_contra hle; push_neg at hle; exact hQ_ne α hle hα_root
  have hβ_gt : 1 < ‖β‖ := by
    by_contra hle; push_neg at hle; exact hQ_ne β hle hβ_root
  have hvieta : α * β = c₀ / a := by
    dsimp [α, β]; field_simp [h2a_ne]; linear_combination -hδ
  have hprod_gt : 1 < ‖c₀ / a‖ := by rw [← hvieta, norm_mul]; nlinarith
  have ha_norm : ‖a‖ = ‖c₁₂ * z‖ := by
    dsimp [a]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ₁_pos, abs_of_pos hρ₂_pos,
      mul_assoc, hρ_prod, norm_mul]
  rw [norm_div, ha_norm, one_lt_div (norm_pos_iff.mpr (mul_ne_zero hc₁₂ hz0))] at hprod_gt
  intro hsum0
  have heq : c₁₂ * z = -c₀ := eq_neg_of_add_eq_zero_right hsum0
  have hne : ‖c₁₂ * z‖ = ‖c₀‖ := by rw [heq, norm_neg]
  linarith

private def edgePoly {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (A : Sym2 V → ℂ) (z : V → ℂ) : ℂ :=
  ∑ X ∈ (Finset.univ : Finset V).powerset,
    (∏ e ∈ E.filter (fun e => (e.toFinset ∩ X).card = 1), A e) * (∏ x ∈ X, z x)

private def edgeDeg {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (x : V) : ℕ :=
  (E.filter (fun e => x ∈ e)).card

private lemma edgePoly_empty {V : Type*} [Fintype V] [DecidableEq V]
    (A : Sym2 V → ℂ) (z : V → ℂ) :
    edgePoly (∅ : Finset (Sym2 V)) A z = ∏ x : V, (1 + z x) := by
  unfold edgePoly
  simp only [Finset.filter_empty, Finset.prod_empty, one_mul]
  rw [Finset.prod_one_add]

private lemma edgePoly_split_two {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (A : Sym2 V → ℂ) (z : V → ℂ) {u v : V} (huv : u ≠ v) :
    let base : Finset V := (Finset.univ.erase u).erase v
    let coeff (bu bv : Bool) : ℂ :=
      ∑ Y ∈ base.powerset,
        let X := (if bu then insert u else id) ((if bv then insert v else id) Y)
        (∏ e ∈ E.filter (fun e => (e.toFinset ∩ X).card = 1), A e) * (∏ x ∈ Y, z x)
    ∀ w_u w_v : ℂ,
      edgePoly E A (Function.update (Function.update z u w_u) v w_v) =
        coeff false false + coeff true false * w_u + coeff false true * w_v +
          coeff true true * w_u * w_v := by
  intro base coeff w_u w_v
  unfold edgePoly
  let f : Finset V → ℂ := fun X =>
    (∏ e ∈ E.filter (fun e => (e.toFinset ∩ X).card = 1), A e) *
      (∏ x ∈ X, Function.update (Function.update z u w_u) v w_v x)
  have hsplit_u : ∑ X ∈ (Finset.univ : Finset V).powerset, f X =
      (∑ X ∈ (Finset.univ.erase u).powerset, f X) +
      (∑ X ∈ (Finset.univ.erase u).powerset, f (insert u X)) := by
    have h1 : (Finset.univ : Finset V) = insert u (Finset.univ.erase u) :=
      (Finset.insert_erase (Finset.mem_univ u)).symm
    conv_lhs => rw [h1, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun X hX hX' => by
        rw [Finset.mem_image] at hX'
        rcases hX' with ⟨Y, _, rfl⟩
        exact Finset.notMem_erase u _ (Finset.mem_powerset.mp hX (Finset.mem_insert_self u Y)))]
    rw [Finset.sum_image (fun Y₁ hY₁ Y₂ hY₂ h => by
      have h1' : u ∉ Y₁ := fun hu => Finset.notMem_erase u _ (Finset.mem_powerset.mp hY₁ hu)
      have h2' : u ∉ Y₂ := fun hu => Finset.notMem_erase u _ (Finset.mem_powerset.mp hY₂ hu)
      have := congrArg (fun S => S.erase u) h
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this)]
  have hsplit_v : ∀ g : Finset V → ℂ,
      ∑ X ∈ (Finset.univ.erase u).powerset, g X =
        (∑ Y ∈ base.powerset, g Y) + (∑ Y ∈ base.powerset, g (insert v Y)) := by
    intro g
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have h1 : Finset.univ.erase u = insert v base := (Finset.insert_erase hv_mem).symm
    conv_lhs => rw [h1, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun X hX hX' => by
        rw [Finset.mem_image] at hX'
        rcases hX' with ⟨Y, _, rfl⟩
        exact Finset.notMem_erase v _ (Finset.mem_powerset.mp hX (Finset.mem_insert_self v Y)))]
    rw [Finset.sum_image (fun Y₁ hY₁ Y₂ hY₂ h => by
      have h1' : v ∉ Y₁ := fun hv => Finset.notMem_erase v _ (Finset.mem_powerset.mp hY₁ hv)
      have h2' : v ∉ Y₂ := fun hv => Finset.notMem_erase v _ (Finset.mem_powerset.mp hY₂ hv)
      have := congrArg (fun S => S.erase v) h
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this)]
  change ∑ X ∈ (Finset.univ : Finset V).powerset, f X = _
  rw [hsplit_u, hsplit_v f, hsplit_v (fun X => f (insert u X))]
  have hY_prod : ∀ Y ∈ base.powerset,
      ∏ x ∈ Y, Function.update (Function.update z u w_u) v w_v x = ∏ x ∈ Y, z x := by
    intro Y hY
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxb := Finset.mem_powerset.mp hY hx
    have hxv : x ≠ v := (Finset.mem_erase.mp hxb).1
    have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hxb).2).1
    simp [Function.update_of_ne hxv, Function.update_of_ne hxu]
  have hY_not_u : ∀ Y ∈ base.powerset, u ∉ Y := fun Y hY hu =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hY hu)).2).1 rfl
  have hY_not_v : ∀ Y ∈ base.powerset, v ∉ Y := fun Y hY hv =>
    (Finset.mem_erase.mp (Finset.mem_powerset.mp hY hv)).1 rfl
  have hff : ∑ Y ∈ base.powerset, f Y = coeff false false :=
    Finset.sum_congr rfl fun Y hY => by simp [f, coeff, hY_prod Y hY]
  have htf : ∑ Y ∈ base.powerset, f (insert u Y) = coeff true false * w_u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp [f, coeff]
    rw [Finset.prod_insert (hY_not_u Y hY), Function.update_of_ne huv,
      Function.update_self, hY_prod Y hY]
    ring
  have hft : ∑ Y ∈ base.powerset, f (insert v Y) = coeff false true * w_v := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp [f, coeff]
    rw [Finset.prod_insert (hY_not_v Y hY), Function.update_self, hY_prod Y hY]
    ring
  have htt : ∑ Y ∈ base.powerset, f (insert u (insert v Y)) = coeff true true * w_u * w_v := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp [f, coeff]
    have hu_not_iv : u ∉ insert v Y := by simp [huv, hY_not_u Y hY]
    rw [Finset.prod_insert hu_not_iv, Finset.prod_insert (hY_not_v Y hY),
      Function.update_of_ne huv, Function.update_self, Function.update_self, hY_prod Y hY]
    ring
  rw [hff, htf, hft, htt]; ring

private lemma card_inter_edge_pair {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v)
    (X : Finset V) :
    ((s(u, v) : Sym2 V).toFinset ∩ X).card = 1 ↔ (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) := by
  have hto : (s(u, v) : Sym2 V).toFinset = {u, v} := by ext x; simp [Sym2.mem_toFinset]
  rw [hto]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · have h : ({u, v} : Finset V) ∩ X = {u, v} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun hx => ⟨hx, by rcases hx with rfl | rfl <;> assumption⟩⟩
    rw [h, Finset.card_pair huv]; simp [hu, hv]
  · have h : ({u, v} : Finset V) ∩ X = {u} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hv, by rintro rfl; exact ⟨Or.inl rfl, hu⟩⟩
    rw [h, Finset.card_singleton]; simp [hu, hv]
  · have h : ({u, v} : Finset V) ∩ X = {v} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl, hx⟩; exact absurd hx hu; rfl, by rintro rfl; exact ⟨Or.inr rfl, hv⟩⟩
    rw [h, Finset.card_singleton]; simp [hu, hv]
  · have h : ({u, v} : Finset V) ∩ X = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [h, Finset.card_empty]; simp [hu, hv]

private lemma edgePoly_ne_zero_real {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (A : Sym2 V → ℂ) :
    ∀ (E : Finset (Sym2 V)),
      (∀ e ∈ E, ¬ e.IsDiag) →
      (∀ e ∈ E, ‖A e‖ < 1) →
      (∀ e ∈ E, (A e).im = 0) →
      ∀ (z : V → ℂ), (∀ x : V, ‖z x‖ < r ^ edgeDeg E x) →
        edgePoly E A z ≠ 0 := by
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro _ _ _ z hz
    rw [edgePoly_empty]
    refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
    have hzx : ‖z x‖ < 1 := by simpa [edgeDeg] using hz x
    intro h0
    have : ‖z x‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  | @insert e E he_not ih =>
    intro hdiag hA1 hAim z hz
    have hdiag_e : ¬ e.IsDiag := hdiag e (Finset.mem_insert_self e E)
    have hdiag_E : ∀ e' ∈ E, ¬ e'.IsDiag := fun e' he' => hdiag e' (Finset.mem_insert_of_mem he')
    have hA1_e : ‖A e‖ < 1 := hA1 e (Finset.mem_insert_self e E)
    have hA1_E : ∀ e' ∈ E, ‖A e'‖ < 1 := fun e' he' => hA1 e' (Finset.mem_insert_of_mem he')
    have hAim_e : (A e).im = 0 := hAim e (Finset.mem_insert_self e E)
    have hAim_E : ∀ e' ∈ E, (A e').im = 0 := fun e' he' => hAim e' (Finset.mem_insert_of_mem he')
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hdiag_e (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hdeg_u : edgeDeg (insert s(u, v) E) u = edgeDeg E u + 1 := by
        unfold edgeDeg
        rw [Finset.filter_insert, if_pos (Sym2.mem_mk_left u v),
          Finset.card_insert_of_notMem (fun h => he_not (Finset.mem_filter.mp h).1)]
      have hdeg_v : edgeDeg (insert s(u, v) E) v = edgeDeg E v + 1 := by
        unfold edgeDeg
        rw [Finset.filter_insert, if_pos (Sym2.mem_mk_right u v),
          Finset.card_insert_of_notMem (fun h => he_not (Finset.mem_filter.mp h).1)]
      have hdeg_other : ∀ x : V, x ≠ u → x ≠ v → edgeDeg (insert s(u, v) E) x = edgeDeg E x := by
        intro x hxu hxv
        unfold edgeDeg
        rw [Finset.filter_insert, if_neg (by simp [Sym2.mem_iff, hxu, hxv])]
      let base : Finset V := (Finset.univ.erase u).erase v
      let coeff (bu bv : Bool) : ℂ :=
        ∑ Y ∈ base.powerset,
          let X := (if bu then insert u else id) ((if bv then insert v else id) Y)
          (∏ e' ∈ E.filter (fun e' => (e'.toFinset ∩ X).card = 1), A e') * (∏ x ∈ Y, z x)
      have hstep1 : ∀ w_v t_v : ℂ, ‖w_v‖ < r ^ edgeDeg E v → ‖t_v‖ < r →
          ((coeff false false + coeff false true * w_v) * (1 + A s(u, v) * t_v)) +
            ((coeff true false + coeff true true * w_v) * (A s(u, v) + t_v)) * z u ≠ 0 := by
        intro w_v t_v hw_v ht_v
        have hcontr := asano_contract_2 (r₁ := r ^ edgeDeg E u) (r₂ := r)
          (pow_pos hr0 _) hr0
          (c₀ := (coeff false false + coeff false true * w_v) * (1 + A s(u, v) * t_v))
          (c₁ := (coeff true false + coeff true true * w_v) * (1 + A s(u, v) * t_v))
          (c₂ := (coeff false false + coeff false true * w_v) * (A s(u, v) + t_v))
          (c₁₂ := (coeff true false + coeff true true * w_v) * (A s(u, v) + t_v))
          (fun w_u t_u hw_u ht_u => by
            have hfac : (coeff false false + coeff false true * w_v) * (1 + A s(u, v) * t_v) +
                (coeff true false + coeff true true * w_v) * (1 + A s(u, v) * t_v) * w_u +
                (coeff false false + coeff false true * w_v) * (A s(u, v) + t_v) * t_u +
                (coeff true false + coeff true true * w_v) * (A s(u, v) + t_v) * w_u * t_u =
                (coeff false false + coeff true false * w_u + coeff false true * w_v +
                  coeff true true * w_u * w_v) * (1 + A s(u, v) * (t_u + t_v) + t_u * t_v) := by
              ring
            rw [hfac]
            apply mul_ne_zero
            · rw [← edgePoly_split_two E A z huv w_u w_v]
              apply ih hdiag_E hA1_E hAim_E
              intro x
              by_cases hxv : x = v
              · subst hxv; simpa [Function.update_self] using hw_v
              · by_cases hxu : x = u
                · subst hxu; simpa [Function.update_of_ne hxv, Function.update_self] using hw_u
                · rw [Function.update_of_ne hxv, Function.update_of_ne hxu]
                  simpa [hdeg_other x hxu hxv] using hz x
            · exact one_edge_ne_zero hr0 hr1 hA1_e hAim_e ht_u ht_v)
        have hzu : ‖z u‖ < r ^ edgeDeg E u * r := by
          have := hz u; rw [hdeg_u, pow_succ] at this; exact this
        exact hcontr (z u) hzu
      have hstep2 := asano_contract_2 (r₁ := r ^ edgeDeg E v) (r₂ := r)
        (pow_pos hr0 _) hr0
        (c₀ := coeff false false + coeff true false * A s(u, v) * z u)
        (c₁ := coeff false true + coeff true true * A s(u, v) * z u)
        (c₂ := coeff false false * A s(u, v) + coeff true false * z u)
        (c₁₂ := coeff false true * A s(u, v) + coeff true true * z u)
        (fun w_v t_v hw_v ht_v => by
          have heq : coeff false false + coeff true false * A s(u, v) * z u +
              (coeff false true + coeff true true * A s(u, v) * z u) * w_v +
              (coeff false false * A s(u, v) + coeff true false * z u) * t_v +
              (coeff false true * A s(u, v) + coeff true true * z u) * w_v * t_v =
              ((coeff false false + coeff false true * w_v) * (1 + A s(u, v) * t_v)) +
                ((coeff true false + coeff true true * w_v) * (A s(u, v) + t_v)) * z u := by
            ring
          rw [heq]; exact hstep1 w_v t_v hw_v ht_v)
      have hzv : ‖z v‖ < r ^ edgeDeg E v * r := by
        have := hz v; rw [hdeg_v, pow_succ] at this; exact this
      have hres := hstep2 (z v) hzv
      have hident : edgePoly (insert s(u, v) E) A z =
          (coeff false false + coeff true false * A s(u, v) * z u) +
            (coeff false true * A s(u, v) + coeff true true * z u) * z v := by
        have hupd : Function.update (Function.update z u (z u)) v (z v) = z := by
          funext x
          by_cases hxv : x = v
          · subst hxv; simp
          · by_cases hxu : x = u
            · subst hxu; simp [hxv]
            · simp [hxv, hxu]
        have hsp := edgePoly_split_two (insert s(u, v) E) A z huv (z u) (z v)
        rw [hupd] at hsp
        rw [hsp]
        dsimp only
        have hnot_u : ∀ Y ∈ base.powerset, u ∉ Y := fun Y hY hu =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hY hu)).2).1 rfl
        have hnot_v : ∀ Y ∈ base.powerset, v ∉ Y := fun Y hY hv =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp hY hv)).1 rfl
        have hprod_filt : ∀ X : Finset V,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ X).card = 1), A e') =
            (if (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) then A s(u, v) else 1) *
              (∏ e' ∈ E.filter (fun e' => (e'.toFinset ∩ X).card = 1), A e') := by
          intro X
          rw [Finset.filter_insert]
          by_cases hcond : ((s(u, v) : Sym2 V).toFinset ∩ X).card = 1
          · rw [if_pos hcond, Finset.prod_insert (fun h => he_not (Finset.mem_filter.mp h).1),
              if_pos ((card_inter_edge_pair huv X).mp hcond)]
          · rw [if_neg hcond, if_neg (fun h => hcond ((card_inter_edge_pair huv X).mpr h)), one_mul]
        have hff : (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ Y).card = 1), A e') *
              ∏ x ∈ Y, z x) = coeff false false :=
          Finset.sum_congr rfl fun Y hY => by
            rw [hprod_filt Y, if_neg (by simp [hnot_u Y hY, hnot_v Y hY]), one_mul]; rfl
        have htf : (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ insert u Y).card = 1), A e') *
              ∏ x ∈ Y, z x) = coeff true false * A s(u, v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Y hY => ?_
          have hv' : v ∉ insert u Y := by simp [huv.symm, hnot_v Y hY]
          rw [hprod_filt (insert u Y), if_pos (Or.inl ⟨Finset.mem_insert_self u Y, hv'⟩)]
          dsimp [coeff]; ring
        have hft : (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ insert v Y).card = 1), A e') *
              ∏ x ∈ Y, z x) = coeff false true * A s(u, v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Y hY => ?_
          have hu' : u ∉ insert v Y := by simp [huv, hnot_u Y hY]
          rw [hprod_filt (insert v Y), if_pos (Or.inr ⟨hu', Finset.mem_insert_self v Y⟩)]
          dsimp [coeff]; ring
        have htt : (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter
              (fun e' => (e'.toFinset ∩ insert u (insert v Y)).card = 1), A e') *
              ∏ x ∈ Y, z x) = coeff true true :=
          Finset.sum_congr rfl fun Y hY => by
            have hu' : u ∈ insert u (insert v Y) := Finset.mem_insert_self _ _
            have hv' : v ∈ insert u (insert v Y) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            rw [hprod_filt (insert u (insert v Y)), if_neg (by simp [hu', hv']), one_mul]; rfl
        change (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ Y).card = 1), A e') *
              ∏ x ∈ Y, z x) +
          (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ insert u Y).card = 1), A e') *
              ∏ x ∈ Y, z x) * z u +
          (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ insert v Y).card = 1), A e') *
              ∏ x ∈ Y, z x) * z v +
          (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter
              (fun e' => (e'.toFinset ∩ insert u (insert v Y)).card = 1), A e') *
              ∏ x ∈ Y, z x) * z u * z v = _
        rw [hff, htf, hft, htt]; ring
      rw [hident]; exact hres

/-- Lee–Yang circle theorem in the open unit polydisc for nonnegative edge couplings `β ≥ 0`. -/
private lemma lee_yang_unit_polydisc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : Sym2 V → ℝ) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    (z : V → ℂ) (hz : ∀ v : V, ‖z v‖ < 1) :
    edgePoly G.edgeFinset (fun e => Complex.exp ((-2 * β e : ℝ) : ℂ)) z ≠ 0 := by
  let Epos : Finset (Sym2 V) := G.edgeFinset.filter (fun e => 0 < β e)
  have hpoly_eq : edgePoly G.edgeFinset (fun e => Complex.exp ((-2 * β e : ℝ) : ℂ)) z =
      edgePoly Epos (fun e => Complex.exp ((-2 * β e : ℝ) : ℂ)) z := by
    unfold edgePoly
    refine Finset.sum_congr rfl fun X _ => ?_
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (G.edgeFinset.filter (fun e => (e.toFinset ∩ X).card = 1))
      (fun e => 0 < β e)]
    have h1 : (G.edgeFinset.filter (fun e => (e.toFinset ∩ X).card = 1)).filter (fun e => 0 < β e) =
        Epos.filter (fun e => (e.toFinset ∩ X).card = 1) := by
      ext e; simp only [Epos, Finset.mem_filter]; tauto
    have h2 : ∏ e ∈ (G.edgeFinset.filter (fun e => (e.toFinset ∩ X).card = 1)).filter
        (fun e => ¬ 0 < β e), Complex.exp ((-2 * β e : ℝ) : ℂ) = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      have hle : β e ≤ 0 := not_lt.mp (Finset.mem_filter.mp he).2
      have h0 : β e = 0 := le_antisymm hle (hβ e heG)
      simp [h0]
    rw [h1, h2, mul_one]
  rw [hpoly_eq]
  -- Pick `r ∈ (0, 1)` close enough to `1` that `‖z v‖ < r ^ edgeDeg Epos v` for every `v : V`
  let D : ℕ := Fintype.card V + 1
  have hD_pos : 0 < D := Nat.succ_pos _
  have hdeg_le : ∀ v : V, edgeDeg Epos v ≤ D := by
    intro v
    have hsub : Epos.filter (fun e => v ∈ e) ⊆ G.incidenceFinset v := by
      intro e he
      have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨G.mem_edgeFinset.mp heG, (Finset.mem_filter.mp he).2⟩
    calc edgeDeg Epos v ≤ (G.incidenceFinset v).card := Finset.card_le_card hsub
      _ = G.degree v := G.card_incidenceFinset_eq_degree v
      _ ≤ Fintype.card V := G.degree_lt_card_verts v |>.le
      _ ≤ D := Nat.le_succ _
  have hmax : ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ v : V, ‖z v‖ ≤ m := by
    by_cases hV : (Finset.univ : Finset V).Nonempty
    · refine ⟨(Finset.univ : Finset V).sup' hV (fun v => ‖z v‖), ?_, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := hV
        exact (norm_nonneg (z v)).trans (Finset.le_sup' (fun v => ‖z v‖) hv)
      · rw [Finset.sup'_lt_iff]; intro v _; exact hz v
      · intro v; exact Finset.le_sup' (fun v => ‖z v‖) (Finset.mem_univ v)
    · refine ⟨0, le_rfl, by norm_num, fun v => False.elim (hV ⟨v, Finset.mem_univ v⟩)⟩
  obtain ⟨m, hm0, hm1, hzm⟩ := hmax
  set m' : ℝ := (m + 1) / 2
  have hm'_pos : 0 < m' := by dsimp [m']; linarith
  have hm'_lt : m' < 1 := by dsimp [m']; linarith
  have hm_lt_m' : m < m' := by dsimp [m']; linarith
  set r : ℝ := m' ^ ((1 : ℝ) / (D : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hm'_pos _
  have hr1 : r < 1 := Real.rpow_lt_one hm'_pos.le hm'_lt (by positivity)
  have hrD : r ^ D = m' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm'_pos.le]
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    rw [one_div_mul_cancel hDne, Real.rpow_one]
  apply edgePoly_ne_zero_real hr0 hr1 _ Epos
  · intro e he
    exact G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
  · intro e he
    have hβpos : 0 < β e := (Finset.mem_filter.mp he).2
    rw [Complex.norm_exp_ofReal]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  · intro e _
    rw [← Complex.ofReal_exp, Complex.ofReal_im]
  · intro v
    have hpow : r ^ D ≤ r ^ edgeDeg Epos v := pow_le_pow_of_le_one hr0.le hr1.le (hdeg_le v)
    calc ‖z v‖ ≤ m := hzm v
      _ < m' := hm_lt_m'
      _ = r ^ D := hrD.symm
      _ ≤ r ^ edgeDeg Epos v := hpow

/-- Partition function factorization `Z_G(β, h) = exp(∑ β_e + ∑ h_v) * P(z)` and numerator
factorization for `⟨σ_x⟩`. -/
private lemma isingComplex_factorization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : Sym2 V → ℝ) (h : V → ℂ) (x : V) :
    let A : Sym2 V → ℂ := fun e => Complex.exp ((-2 * β e : ℝ) : ℂ)
    let z : V → ℂ := fun v => Complex.exp (-2 * h v)
    let Cpref : ℂ := Complex.exp ((∑ e ∈ G.edgeFinset, (β e : ℂ)) + ∑ v : V, h v)
    let P_plus : ℂ := ∑ Y ∈ (Finset.univ.erase x).powerset,
      (∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ Y).card = 1), A e) * (∏ v ∈ Y, z v)
    let P_minus : ℂ := ∑ Y ∈ (Finset.univ.erase x).powerset,
      (∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ insert x Y).card = 1), A e) *
        (∏ v ∈ Y, z v)
    (∀ w : ℂ, edgePoly G.edgeFinset A (Function.update z x w) = P_plus + w * P_minus) ∧
    isingComplexZ G β h = Cpref * (P_plus + z x * P_minus) ∧
    (∑ σ : V → Bool, isingComplexBoltzmann G β h σ * (isingSpin (σ x) : ℂ)) =
      Cpref * (P_plus - z x * P_minus) := by
  intro A z Cpref P_plus P_minus
  let toSet : (V → Bool) → Finset V := fun σ => Finset.univ.filter (fun v => σ v = false)
  let ofSet : Finset V → (V → Bool) := fun X v => decide (v ∉ X)
  have hboltz : ∀ σ : V → Bool,
      isingComplexBoltzmann G β h σ =
        Cpref * ((∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ toSet σ).card = 1), A e) *
          (∏ v ∈ toSet σ, z v)) := by
    intro σ
    set X : Finset V := toSet σ
    have hspin : ∀ v : V, (isingSpin (σ v) : ℂ) = 1 + if v ∈ X then (-2 : ℂ) else 0 := by
      intro v; simp only [X, toSet, Finset.mem_filter, Finset.mem_univ, true_and, isingSpin]
      cases σ v <;> norm_num
    have hsum_h : ∑ v : V, h v * (isingSpin (σ v) : ℂ) =
        (∑ v : V, h v) + ∑ v ∈ X, (-2 * h v) := by
      calc ∑ v : V, h v * (isingSpin (σ v) : ℂ)
          = ∑ v : V, (h v + if v ∈ X then -2 * h v else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [hspin v]; split_ifs <;> ring
        _ = (∑ v : V, h v) + ∑ v : V, (if v ∈ X then -2 * h v else 0) := Finset.sum_add_distrib
        _ = (∑ v : V, h v) + ∑ v ∈ X, (-2 * h v) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    let bdX : Finset (Sym2 V) := G.edgeFinset.filter (fun e => (e.toFinset ∩ X).card = 1)
    have hedge : ∀ e ∈ G.edgeFinset,
        spinEdgeC e σ = 1 + if e ∈ bdX then (-2 : ℂ) else 0 := by
      intro e he
      have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := fun h => hnd (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hto : (s(u, v) : Sym2 V).toFinset = {u, v} := by ext a; simp [Sym2.mem_toFinset]
        have hmem_bd : s(u, v) ∈ bdX ↔ (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) := by
          dsimp [bdX]; rw [Finset.mem_filter, and_iff_right he]; exact card_inter_edge_pair huv X
        unfold spinEdgeC; rw [hto, Finset.prod_pair huv, hspin u, hspin v]
        by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
        · have hnb : s(u, v) ∉ bdX := by rw [hmem_bd]; simp [hu, hv]
          simp [hu, hv, hnb]; norm_num
        · have hb : s(u, v) ∈ bdX := by rw [hmem_bd]; exact Or.inl ⟨hu, hv⟩
          simp [hu, hv, hb]
        · have hb : s(u, v) ∈ bdX := by rw [hmem_bd]; exact Or.inr ⟨hu, hv⟩
          simp [hu, hv, hb]
        · have hnb : s(u, v) ∉ bdX := by rw [hmem_bd]; simp [hu, hv]
          simp [hu, hv, hnb]
    have hsum_e : ∑ e ∈ G.edgeFinset, (β e : ℂ) * spinEdgeC e σ =
        (∑ e ∈ G.edgeFinset, (β e : ℂ)) + ∑ e ∈ bdX, ((-2 * β e : ℝ) : ℂ) := by
      have hsub : bdX ⊆ G.edgeFinset := Finset.filter_subset _ _
      calc ∑ e ∈ G.edgeFinset, (β e : ℂ) * spinEdgeC e σ
          = ∑ e ∈ G.edgeFinset, ((β e : ℂ) + if e ∈ bdX then ((-2 * β e : ℝ) : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [hedge e he]; split_ifs <;> (push_cast; ring)
        _ = (∑ e ∈ G.edgeFinset, (β e : ℂ)) +
              ∑ e ∈ G.edgeFinset, (if e ∈ bdX then ((-2 * β e : ℝ) : ℂ) else 0) :=
            Finset.sum_add_distrib
        _ = (∑ e ∈ G.edgeFinset, (β e : ℂ)) + ∑ e ∈ bdX, ((-2 * β e : ℝ) : ℂ) := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    unfold isingComplexBoltzmann
    rw [hsum_e, hsum_h]
    have hexp_arg : ((∑ e ∈ G.edgeFinset, (β e : ℂ)) + ∑ e ∈ bdX, ((-2 * β e : ℝ) : ℂ)) +
        ((∑ v : V, h v) + ∑ v ∈ X, (-2 * h v)) =
        ((∑ e ∈ G.edgeFinset, (β e : ℂ)) + ∑ v : V, h v) +
        ((∑ e ∈ bdX, ((-2 * β e : ℝ) : ℂ)) + ∑ v ∈ X, (-2 * h v)) := by ring
    rw [hexp_arg, Complex.exp_add]
    congr 1
    rw [Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
  have hsplit_x : ∀ (g : Finset V → ℂ),
      ∑ X ∈ (Finset.univ : Finset V).powerset, g X =
        (∑ Y ∈ (Finset.univ.erase x).powerset, g Y) +
        (∑ Y ∈ (Finset.univ.erase x).powerset, g (insert x Y)) := by
    intro g
    have h1 : (Finset.univ : Finset V) = insert x (Finset.univ.erase x) :=
      (Finset.insert_erase (Finset.mem_univ x)).symm
    conv_lhs => rw [h1, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun X hX hX' => by
        rw [Finset.mem_image] at hX'
        rcases hX' with ⟨Y, _, rfl⟩
        exact Finset.notMem_erase x _ (Finset.mem_powerset.mp hX (Finset.mem_insert_self x Y)))]
    rw [Finset.sum_image (fun Y₁ hY₁ Y₂ hY₂ heq => by
      have h1' : x ∉ Y₁ := fun hx => Finset.notMem_erase x _ (Finset.mem_powerset.mp hY₁ hx)
      have h2' : x ∉ Y₂ := fun hx => Finset.notMem_erase x _ (Finset.mem_powerset.mp hY₂ hx)
      have := congrArg (fun S => S.erase x) heq
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this)]
  have hupdate : ∀ w : ℂ, edgePoly G.edgeFinset A (Function.update z x w) = P_plus + w * P_minus := by
    intro w
    unfold edgePoly
    rw [hsplit_x]
    have hnot : ∀ Y ∈ (Finset.univ.erase x).powerset, x ∉ Y := fun Y hY hx =>
      Finset.notMem_erase x _ (Finset.mem_powerset.mp hY hx)
    have hprod_Y : ∀ Y ∈ (Finset.univ.erase x).powerset,
        ∏ v ∈ Y, Function.update z x w v = ∏ v ∈ Y, z v := fun Y hY =>
      Finset.prod_congr rfl fun v hv =>
        Function.update_of_ne (fun h => hnot Y hY (by rwa [← h])) w z
    have h1 : (∑ Y ∈ (Finset.univ.erase x).powerset,
        (∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ Y).card = 1), A e) *
          (∏ v ∈ Y, Function.update z x w v)) = P_plus :=
      Finset.sum_congr rfl fun Y hY => by rw [hprod_Y Y hY]
    have h2 : (∑ Y ∈ (Finset.univ.erase x).powerset,
        (∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ insert x Y).card = 1), A e) *
          (∏ v ∈ insert x Y, Function.update z x w v)) = w * P_minus := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y hY => ?_
      rw [Finset.prod_insert (hnot Y hY), Function.update_self, hprod_Y Y hY]; ring
    rw [h1, h2]
  have hbij : ∀ (q : Finset V → ℂ),
      (∑ σ : V → Bool, q (toSet σ)) = ∑ X ∈ (Finset.univ : Finset V).powerset, q X := by
    intro q
    refine Finset.sum_bij (fun σ _ => toSet σ)
      (fun σ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun σ₁ _ σ₂ _ heq => by
        funext v
        have hv := Finset.ext_iff.mp heq v
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        cases h1 : σ₁ v <;> cases h2 : σ₂ v <;> simp_all)
      (fun X _ => ⟨ofSet X, Finset.mem_univ _, by ext v; simp [toSet, ofSet]⟩)
      (fun _ _ => rfl)
  refine ⟨hupdate, ?_, ?_⟩
  · unfold isingComplexZ
    have hZ1 : ∑ σ : V → Bool, isingComplexBoltzmann G β h σ = Cpref * edgePoly G.edgeFinset A z := by
      simp_rw [hboltz]
      rw [← Finset.mul_sum]
      congr 1
      exact hbij (fun X => (∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ X).card = 1), A e) *
        (∏ v ∈ X, z v))
    rw [hZ1]
    have hupd_self : Function.update z x (z x) = z := by
      funext v; by_cases h : v = x <;> simp [h]
    have hspec := hupdate (z x)
    rw [hupd_self] at hspec
    rw [hspec]
  · have hspin_set : ∀ σ : V → Bool,
        (isingSpin (σ x) : ℂ) = if x ∈ toSet σ then (-1 : ℂ) else 1 := by
      intro σ; simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, isingSpin]
      cases σ x <;> simp
    have hN1 : (∑ σ : V → Bool, isingComplexBoltzmann G β h σ * (isingSpin (σ x) : ℂ)) =
        Cpref * ∑ X ∈ (Finset.univ : Finset V).powerset,
          ((∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ X).card = 1), A e) *
            (∏ v ∈ X, z v)) * (if x ∈ X then (-1 : ℂ) else 1) := by
      simp_rw [hboltz, hspin_set, mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      simpa [mul_assoc] using hbij (fun X =>
        ((∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ X).card = 1), A e) *
          (∏ v ∈ X, z v)) * (if x ∈ X then (-1 : ℂ) else 1))
    rw [hN1, hsplit_x]
    have hnot : ∀ Y ∈ (Finset.univ.erase x).powerset, x ∉ Y := fun Y hY hx =>
      Finset.notMem_erase x _ (Finset.mem_powerset.mp hY hx)
    have h1 : (∑ Y ∈ (Finset.univ.erase x).powerset,
        ((∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ Y).card = 1), A e) *
          (∏ v ∈ Y, z v)) * (if x ∈ Y then (-1 : ℂ) else 1)) = P_plus :=
      Finset.sum_congr rfl fun Y hY => by rw [if_neg (hnot Y hY), mul_one]
    have h2 : (∑ Y ∈ (Finset.univ.erase x).powerset,
        ((∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ insert x Y).card = 1), A e) *
          (∏ v ∈ insert x Y, z v)) * (if x ∈ insert x Y then (-1 : ℂ) else 1)) = -(z x * P_minus) := by
      rw [← neg_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y hY => ?_
      rw [if_pos (Finset.mem_insert_self x Y), Finset.prod_insert (hnot Y hY)]; ring
    rw [h1, h2, ← sub_eq_add_neg]

/-- **Lemma 2.2(i) (`cmp:ly`, unconditional finite-graph Lee–Yang positivity):**
On any finite ferromagnetic Ising graph `G = (V, E)` with couplings `β_e ≥ 0` and complex site
fields `h_y` satisfying `Re h_y > 0` for all `y ∈ V`, we have `Z_G(β, h) ≠ 0` and
`Re ⟨σ_x⟩_{G, β, h} > 0` for every `x ∈ V`. -/
theorem lemma_2_2_ising_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : Sym2 V → ℝ) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    (h : V → ℂ) (hh : ∀ v : V, 0 < (h v).re) :
    isingComplexZ G β h ≠ 0 ∧ ∀ x : V, 0 < (isingComplexSpinMean G β h x).re := by
  let A : Sym2 V → ℂ := fun e => Complex.exp ((-2 * β e : ℝ) : ℂ)
  let z : V → ℂ := fun v => Complex.exp (-2 * h v)
  have hz_lt : ∀ v : V, ‖z v‖ < 1 := by
    intro v
    dsimp [z]
    rw [Complex.norm_exp]
    have hre : (-2 * h v).re = -2 * (h v).re := by simp
    rw [hre]
    exact Real.exp_lt_one_iff.mpr (by linarith [hh v])
  have hZ_ne : isingComplexZ G β h ≠ 0 := by
    by_cases hV : Nonempty V
    · obtain ⟨x₀⟩ := hV
      obtain ⟨hupd, hZeq, _⟩ := isingComplex_factorization G β h x₀
      rw [hZeq]
      apply mul_ne_zero (Complex.exp_ne_zero _)
      rw [← hupd (z x₀)]
      have hself : Function.update z x₀ (z x₀) = z := by
        funext v; by_cases hv : v = x₀ <;> simp [hv]
      rw [hself]
      exact lee_yang_unit_polydisc G β hβ z hz_lt
    · unfold isingComplexZ isingComplexBoltzmann
      haveI : IsEmpty V := not_nonempty_iff.mp hV
      have hcard : (Finset.univ : Finset (V → Bool)) = {fun v => IsEmpty.elim ‹IsEmpty V› v} := by
        ext σ; simp [funext_iff]
      rw [hcard, Finset.sum_singleton]
      exact Complex.exp_ne_zero _
  refine ⟨hZ_ne, fun x => ?_⟩
  obtain ⟨hupd, hZeq, hNeq⟩ := isingComplex_factorization G β h x
  set P_plus : ℂ := ∑ Y ∈ (Finset.univ.erase x).powerset,
    (∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ Y).card = 1), A e) * (∏ v ∈ Y, z v)
  set P_minus : ℂ := ∑ Y ∈ (Finset.univ.erase x).powerset,
    (∏ e ∈ G.edgeFinset.filter (fun e => (e.toFinset ∩ insert x Y).card = 1), A e) * (∏ v ∈ Y, z v)
  have hP_ne : ∀ w : ℂ, ‖w‖ < 1 → P_plus + w * P_minus ≠ 0 := by
    intro w hw
    rw [← hupd w]
    apply lee_yang_unit_polydisc G β hβ (Function.update z x w)
    intro v
    by_cases hv : v = x
    · subst hv; simpa [Function.update_self] using hw
    · rw [Function.update_of_ne hv]; exact hz_lt v
  have hPplus_ne : P_plus ≠ 0 := by simpa using hP_ne 0 (by norm_num)
  have hratio_le : ‖P_minus / P_plus‖ ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hPminus_ne : P_minus ≠ 0 := by
      intro h0; rw [h0, zero_div, norm_zero] at hgt; linarith
    set w : ℂ := -(P_plus / P_minus)
    have hw_lt : ‖w‖ < 1 := by
      dsimp [w]
      rw [norm_neg, norm_div]
      rw [norm_div, one_lt_div (norm_pos_iff.mpr hPplus_ne)] at hgt
      exact (div_lt_one (norm_pos_iff.mpr hPminus_ne)).mpr hgt
    have hzero : P_plus + w * P_minus = 0 := by
      dsimp [w]; field_simp [hPminus_ne]; ring
    exact hP_ne w hw_lt hzero
  set W : ℂ := z x * (P_minus / P_plus)
  have hW_lt : ‖W‖ < 1 := by
    dsimp [W]; rw [norm_mul]
    calc ‖z x‖ * ‖P_minus / P_plus‖ ≤ ‖z x‖ * 1 :=
          mul_le_mul_of_nonneg_left hratio_le (norm_nonneg _)
      _ = ‖z x‖ := mul_one _
      _ < 1 := hz_lt x
  have h1W_ne : 1 + W ≠ 0 := by
    intro h0
    have : ‖W‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  have hmean_eq : isingComplexSpinMean G β h x = (1 - W) / (1 + W) := by
    unfold isingComplexSpinMean
    rw [hNeq, hZeq]
    have hCne : Complex.exp ((∑ e ∈ G.edgeFinset, (β e : ℂ)) + ∑ v : V, h v) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [mul_div_mul_left _ _ hCne]
    have hden_eq : P_plus + z x * P_minus = P_plus * (1 + W) := by
      dsimp [W]; field_simp [hPplus_ne]
    have hnum_eq : P_plus - z x * P_minus = P_plus * (1 - W) := by
      dsimp [W]; field_simp [hPplus_ne]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hPplus_ne]
  rw [hmean_eq, Complex.div_re]
  have hnum_re : (1 - W).re * (1 + W).re + (1 - W).im * (1 + W).im = 1 - ‖W‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hden_pos : 0 < Complex.normSq (1 + W) := Complex.normSq_pos.mpr h1W_ne
  have h1W_sq : 0 < 1 - ‖W‖ ^ 2 := by nlinarith [norm_nonneg W]
  rw [← add_div, hnum_re]
  exact div_pos h1W_sq hden_pos

/-! ### Part 2: Schwarz Positive-Real-Part Bound and Polydisc Cauchy Estimates -/

/-- Schwarz-lemma bound for analytic functions of positive real part on a disc `B(w₀, ρ)`:
`‖f w‖ ≤ ((1 + ‖w - w₀‖ / ρ) / (1 - ‖w - w₀‖ / ρ)) * ‖f w₀‖`. -/
lemma schwarz_re_pos_bound {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball w₀ ρ))
    (hf_re : ∀ w ∈ Metric.ball w₀ ρ, 0 < (f w).re) :
    ∀ w ∈ Metric.ball w₀ ρ,
      ‖f w‖ ≤ ((1 + ‖w - w₀‖ / ρ) / (1 - ‖w - w₀‖ / ρ)) * ‖f w₀‖ := by
  intro w hw
  have hw_lt : ‖w - w₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hfw0_re : 0 < (f w₀).re := hf_re w₀ (Metric.mem_ball_self hρ)
  let g : ℂ → ℂ := fun z => (f z - f w₀) / (f z + starRingEnd ℂ (f w₀))
  have hg_den_ne : ∀ z ∈ Metric.ball w₀ ρ, f z + starRingEnd ℂ (f w₀) ≠ 0 := by
    intro z hz h0
    have hre : (f z + starRingEnd ℂ (f w₀)).re = 0 := by rw [h0]; rfl
    simp only [Complex.add_re, Complex.conj_re] at hre
    linarith [hf_re z hz, hfw0_re]
  have hg_lt_one : ∀ z ∈ Metric.ball w₀ ρ, ‖g z‖ < 1 := by
    intro z hz
    dsimp [g]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hg_den_ne z hz))]
    have hsq : ‖f z - f w₀‖ ^ 2 < ‖f z + starRingEnd ℂ (f w₀)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
      nlinarith [hf_re z hz, hfw0_re]
    nlinarith [norm_nonneg (f z - f w₀), norm_nonneg (f z + starRingEnd ℂ (f w₀))]
  have hg_diff : DifferentiableOn ℂ g (Metric.ball w₀ ρ) := by
    intro z hz
    have hfz := hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    exact ((hfz.sub (differentiableAt_const _)).div
      (hfz.add (differentiableAt_const _)) (hg_den_ne z hz)).differentiableWithinAt
  have hg_zero : g w₀ = 0 := by dsimp [g]; simp
  -- By Schwarz lemma (`dslope` + maximum modulus on `closedBall w₀ r` for `r ∈ (‖w - w₀‖, ρ)`):
  have hg_schwarz : ‖g w‖ ≤ ‖w - w₀‖ / ρ := by
    have hstep : ∀ r : ℝ, ‖w - w₀‖ < r → r < ρ → ‖g w‖ ≤ ‖w - w₀‖ / r := by
      intro r hr1 hr2
      have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr1
      have hcb_sub : Metric.closedBall w₀ r ⊆ Metric.ball w₀ ρ :=
        Metric.closedBall_subset_ball hr2
      have hdslope_diff : DifferentiableOn ℂ (dslope g w₀) (Metric.ball w₀ ρ) :=
        (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).mpr
          hg_diff
      have hcl_sub : closure (Metric.ball w₀ r) ⊆ Metric.ball w₀ ρ :=
        Metric.closure_ball_subset_closedBall.trans hcb_sub
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (E := ℂ) (F := ℂ)
        (U := Metric.ball w₀ r) (f := dslope g w₀) (C := 1 / r)
        Metric.isBounded_ball
        ⟨(hdslope_diff.mono (Metric.ball_subset_closedBall.trans hcb_sub)),
          (hdslope_diff.continuousOn.mono hcl_sub)⟩
        (by
          intro z hz
          have hzs : z ∈ Metric.sphere w₀ r := Metric.frontier_ball_subset_sphere hz
          have hz_dist : ‖z - w₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hzs
          have hz_ne : z ≠ w₀ := by intro h; rw [h, sub_self, norm_zero] at hz_dist; linarith
          rw [dslope_of_ne g hz_ne, slope_def_field, hg_zero, sub_zero, norm_div, hz_dist]
          exact div_le_div_of_nonneg_right (hg_lt_one z (hcb_sub (Metric.sphere_subset_closedBall hzs))).le hr0.le)
        (subset_closure (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hr1)))
      by_cases hww0 : w = w₀
      · subst hww0; simp [hg_zero]
      · rw [dslope_of_ne g hww0, slope_def_field, hg_zero, sub_zero, norm_div] at hmax
        have hpos : 0 < ‖w - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hww0)
        rw [div_le_iff₀ hpos] at hmax
        calc ‖g w‖ ≤ 1 / r * ‖w - w₀‖ := hmax
          _ = ‖w - w₀‖ / r := by ring
    have hcont : ContinuousAt (fun r : ℝ => ‖w - w₀‖ / r) ρ :=
      continuousAt_const.div continuousAt_id hρ.ne'
    have hev : ∀ᶠ r : ℝ in 𝓝[<] ρ, ‖g w‖ ≤ ‖w - w₀‖ / r := by
      filter_upwards [Ioo_mem_nhdsLT hw_lt] with r hr
      exact hstep r hr.1 hr.2
    exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  have h1mg_ne : 1 - g w ≠ 0 := by
    intro h0
    have : ‖g w‖ = 1 := by rw [sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [hg_lt_one w hw]
  have hinv : f w = (f w₀ + g w * starRingEnd ℂ (f w₀)) / (1 - g w) := by
    have hden := hg_den_ne w hw
    have hmul : g w * (f w + starRingEnd ℂ (f w₀)) = f w - f w₀ :=
      div_mul_cancel₀ _ hden
    rw [eq_div_iff h1mg_ne]
    linear_combination -hmul
  have h1mg_ge : 1 - ‖g w‖ ≤ ‖1 - g w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (g w); simpa using this
  have h1mg_pos : 0 < 1 - ‖g w‖ := sub_pos.mpr (hg_lt_one w hw)
  have h1mr_pos : 0 < 1 - ‖w - w₀‖ / ρ := by
    have : ‖w - w₀‖ / ρ < 1 := (div_lt_one hρ).mpr hw_lt; linarith
  have hnum_le : ‖f w₀ + g w * starRingEnd ℂ (f w₀)‖ ≤ (1 + ‖g w‖) * ‖f w₀‖ := by
    calc ‖f w₀ + g w * starRingEnd ℂ (f w₀)‖
        ≤ ‖f w₀‖ + ‖g w * starRingEnd ℂ (f w₀)‖ := norm_add_le _ _
      _ = ‖f w₀‖ + ‖g w‖ * ‖f w₀‖ := by rw [norm_mul, Complex.norm_conj]
      _ = (1 + ‖g w‖) * ‖f w₀‖ := by ring
  have hfrac_mono : (1 + ‖g w‖) / (1 - ‖g w‖) ≤ (1 + ‖w - w₀‖ / ρ) / (1 - ‖w - w₀‖ / ρ) := by
    rw [div_le_div_iff₀ h1mg_pos h1mr_pos]
    nlinarith
  calc ‖f w‖ = ‖f w₀ + g w * starRingEnd ℂ (f w₀)‖ / ‖1 - g w‖ := by rw [hinv, norm_div]
    _ ≤ ((1 + ‖g w‖) * ‖f w₀‖) / (1 - ‖g w‖) :=
        div_le_div₀ (by positivity) hnum_le h1mg_pos h1mg_ge
    _ = ((1 + ‖g w‖) / (1 - ‖g w‖)) * ‖f w₀‖ := by ring
    _ ≤ ((1 + ‖w - w₀‖ / ρ) / (1 - ‖w - w₀‖ / ρ)) * ‖f w₀‖ :=
        mul_le_mul_of_nonneg_right hfrac_mono (norm_nonneg _)

/-- Cauchy bound & holomorphicity for `mixedPartialZero` of a bounded jointly holomorphic
function on `U × {z : Fin m → ℂ | ∀ k, ‖z k‖ < R}`. -/
lemma mixedPartialZero_holo_and_bound :
    ∀ (m : ℕ) {U : Set ℂ} (_hU : IsOpen U) {R B : ℝ} (_hR : 0 < R) (_hB : 0 ≤ B)
      (M : ℂ → (Fin m → ℂ) → ℂ),
      DifferentiableOn ℂ (Function.uncurry M)
        (U ×ˢ {z : Fin m → ℂ | ∀ k : Fin m, ‖z k‖ < R}) →
      (∀ u ∈ U, ∀ z : Fin m → ℂ, (∀ k : Fin m, ‖z k‖ < R) → ‖M u z‖ ≤ B) →
      DifferentiableOn ℂ (fun u : ℂ => mixedPartialZero (M u)) U ∧
      (∀ u ∈ U, ‖mixedPartialZero (M u)‖ ≤ B / R ^ m) := by
  intro m
  induction m with
  | zero =>
    intro U hU R B _ _ M hM_diff hM_bdd
    refine ⟨?_, ?_⟩
    · intro u hu
      have h0 : (0 : Fin 0 → ℂ) ∈ {z : Fin 0 → ℂ | ∀ k : Fin 0, ‖z k‖ < R} :=
        fun k => Fin.elim0 k
      have hopen_prod : IsOpen (U ×ˢ {z : Fin 0 → ℂ | ∀ k : Fin 0, ‖z k‖ < R}) :=
        hU.prod (by
          rw [show {z : Fin 0 → ℂ | ∀ k : Fin 0, ‖z k‖ < R} = Set.univ from
            Set.eq_univ_of_forall fun _ k => Fin.elim0 k]
          exact isOpen_univ)
      have hfat := hM_diff.differentiableAt (hopen_prod.mem_nhds (Set.mk_mem_prod hu h0))
      have hpair : DifferentiableAt ℂ (fun v : ℂ => (v, (0 : Fin 0 → ℂ))) u :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      exact (hfat.comp u hpair).differentiableWithinAt
    · intro u hu
      simpa [mixedPartialZero] using hM_bdd u hu 0 (fun k => Fin.elim0 k)
  | succ m ih =>
    intro U hU R B hR hB M hM_diff hM_bdd
    -- Define `N (u, w) z' = M u (Fin.cons w z')` on `(U ×ˢ ball 0 R) ×ˢ polydisc_m(R)`
    -- First, for each fixed `w ∈ ball 0 R`, `u ↦ mixedPartialZero (fun z' => M u (Fin.cons w z'))`
    -- is bounded by `B / R ^ m` and jointly holomorphic in `(u, w)` on `U × ball 0 R`!
    let G : ℂ → ℂ → ℂ := fun u w => mixedPartialZero (fun z' : Fin m → ℂ => M u (Fin.cons w z'))
    have hG_bdd : ∀ u ∈ U, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖G u w‖ ≤ B / R ^ m := by
      intro u hu w hw
      have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hsub : DifferentiableOn ℂ (Function.uncurry (fun v z' => M v (Fin.cons w z')))
          (U ×ˢ {z' : Fin m → ℂ | ∀ k : Fin m, ‖z' k‖ < R}) := by
        intro p hp
        have hcons_mem : (p.1, Fin.cons w p.2) ∈
            U ×ˢ {z : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖z k‖ < R} := by
          refine ⟨hp.1, fun k => ?_⟩
          refine Fin.cases ?_ ?_ k
          · simpa using hwR
          · intro j; simpa using hp.2 j
        have hopen_p : IsOpen (U ×ˢ {z : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖z k‖ < R}) := by
          refine hU.prod ?_
          have heq : {z : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖z k‖ < R} =
              ⋂ k : Fin (m + 1), {z : Fin (m + 1) → ℂ | ‖z k‖ < R} := by ext z; simp
          rw [heq]
          exact isOpen_iInter_of_finite fun k =>
            isOpen_lt (continuous_norm.comp (continuous_apply k)) continuous_const
        have hfat := hM_diff.differentiableAt (hopen_p.mem_nhds hcons_mem)
        have hmap : DifferentiableAt ℂ (fun q : ℂ × (Fin m → ℂ) =>
            (q.1, Fin.cons (α := fun _ => ℂ) w q.2)) p := by
          refine differentiableAt_fst.prodMk ?_
          rw [differentiableAt_pi]
          intro k
          refine Fin.cases ?_ ?_ k
          · simp
          · intro j
            simp only [Fin.cons_succ]
            exact (differentiableAt_pi.mp differentiableAt_snd) j
        exact (hfat.comp p hmap).differentiableWithinAt
      have hbd := (ih hU hR hB (fun v z' => M v (Fin.cons w z')) hsub
        (fun v hv z' hz' => hM_bdd v hv (Fin.cons w z') (Fin.cases (by simpa using hwR) (by intro j; simpa using hz' j)))).2 u hu
      exact hbd
    have hG_diff_w : ∀ u ∈ U, DifferentiableOn ℂ (G u) (Metric.ball (0 : ℂ) R) := by
      intro u hu
      have hsub : DifferentiableOn ℂ (Function.uncurry (fun w z' => M u (Fin.cons w z')))
          (Metric.ball (0 : ℂ) R ×ˢ {z' : Fin m → ℂ | ∀ k : Fin m, ‖z' k‖ < R}) := by
        intro p hp
        have hwR : ‖p.1‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
        have hcons_mem : (u, Fin.cons p.1 p.2) ∈
            U ×ˢ {z : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖z k‖ < R} :=
          ⟨hu, Fin.cases (by simpa using hwR) (by intro j; simpa using hp.2 j)⟩
        have hopen_p : IsOpen (U ×ˢ {z : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖z k‖ < R}) := by
          refine hU.prod ?_
          have heq : {z : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖z k‖ < R} =
              ⋂ k : Fin (m + 1), {z : Fin (m + 1) → ℂ | ‖z k‖ < R} := by ext z; simp
          rw [heq]
          exact isOpen_iInter_of_finite fun k =>
            isOpen_lt (continuous_norm.comp (continuous_apply k)) continuous_const
        have hfat := hM_diff.differentiableAt (hopen_p.mem_nhds hcons_mem)
        have hmap : DifferentiableAt ℂ (fun q : ℂ × (Fin m → ℂ) =>
            (u, Fin.cons (α := fun _ => ℂ) q.1 q.2)) p := by
          refine (differentiableAt_const u).prodMk ?_
          rw [differentiableAt_pi]
          intro k
          refine Fin.cases ?_ ?_ k
          · simp
          · intro j
            simp only [Fin.cons_succ]
            exact (differentiableAt_pi.mp differentiableAt_snd) j
        exact (hfat.comp p hmap).differentiableWithinAt
      exact (ih Metric.isOpen_ball hR hB (fun w z' => M u (Fin.cons w z')) hsub
        (fun w hw z' hz' => hM_bdd u hu (Fin.cons w z')
          (Fin.cases (by simpa [Metric.mem_ball, dist_zero_right] using hw)
            (by intro j; simpa using hz' j)))).1
    have hG_diff_u : ∀ w ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (fun u => G u w) U := by
      intro w hw
      have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hsub : DifferentiableOn ℂ (Function.uncurry (fun v z' => M v (Fin.cons w z')))
          (U ×ˢ {z' : Fin m → ℂ | ∀ k : Fin m, ‖z' k‖ < R}) := by
        intro p hp
        have hcons_mem : (p.1, Fin.cons w p.2) ∈
            U ×ˢ {z : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖z k‖ < R} :=
          ⟨hp.1, Fin.cases (by simpa using hwR) (by intro j; simpa using hp.2 j)⟩
        have hopen_p : IsOpen (U ×ˢ {z : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖z k‖ < R}) := by
          refine hU.prod ?_
          have heq : {z : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖z k‖ < R} =
              ⋂ k : Fin (m + 1), {z : Fin (m + 1) → ℂ | ‖z k‖ < R} := by ext z; simp
          rw [heq]
          exact isOpen_iInter_of_finite fun k =>
            isOpen_lt (continuous_norm.comp (continuous_apply k)) continuous_const
        have hfat := hM_diff.differentiableAt (hopen_p.mem_nhds hcons_mem)
        have hmap : DifferentiableAt ℂ (fun q : ℂ × (Fin m → ℂ) =>
            (q.1, Fin.cons (α := fun _ => ℂ) w q.2)) p := by
          refine differentiableAt_fst.prodMk ?_
          rw [differentiableAt_pi]
          intro k
          refine Fin.cases ?_ ?_ k
          · simp
          · intro j
            simp only [Fin.cons_succ]
            exact (differentiableAt_pi.mp differentiableAt_snd) j
        exact (hfat.comp p hmap).differentiableWithinAt
      exact (ih hU hR hB (fun v z' => M v (Fin.cons w z')) hsub
        (fun v hv z' hz' => hM_bdd v hv (Fin.cons w z')
          (Fin.cases (by simpa using hwR) (by intro j; simpa using hz' j)))).1
    refine ⟨?_, ?_⟩
    · -- Differentiability in `u` of `deriv (G u) 0` via parametric Cauchy circle integral
      intro u₀ hu₀
      obtain ⟨r_u, hr_u, hball_u⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
      set ρ : ℝ := R / 2
      have hρ_pos : 0 < ρ := half_pos hR
      have hcb_sub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) R :=
        Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)
      have hcauchy_eq : ∀ u ∈ Metric.ball u₀ r_u,
          mixedPartialZero (M u) =
            (2 * Real.pi * Complex.I)⁻¹ *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (Complex.I * circleMap 0 ρ θ) *
                  ((circleMap 0 ρ θ - 0)⁻¹ ^ 2 * G u (circleMap 0 ρ θ)) := by
        intro u hu
        have huU : u ∈ U := hball_u hu
        have hcd := Complex.cderiv_eq_deriv Metric.isOpen_ball (hG_diff_w u huU) hρ_pos hcb_sub
        change deriv (G u) 0 = _
        rw [← hcd]
        unfold Complex.cderiv circleIntegral
        simp only [deriv_circleMap, smul_eq_mul, inv_pow, mul_assoc]
        have hmul_comm : ∀ θ : ℝ,
            (circleMap 0 ρ θ * Complex.I) * ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ * G u (circleMap 0 ρ θ) =
              Complex.I * circleMap 0 ρ θ * (((circleMap 0 ρ θ - 0) ^ 2)⁻¹ * G u (circleMap 0 ρ θ)) := by
          intro θ; ring
        have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (circleMap 0 ρ θ * Complex.I) * (((circleMap 0 ρ θ - 0) ^ 2)⁻¹ * G u (circleMap 0 ρ θ)) =
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.I * circleMap 0 ρ θ * (((circleMap 0 ρ θ - 0) ^ 2)⁻¹ * G u (circleMap 0 ρ θ)) := by
          refine intervalIntegral.integral_congr fun θ _ => ?_; ring
        simpa [inv_pow, mul_assoc] using congrArg ((2 * Real.pi * Complex.I)⁻¹ * ·) h1
      -- Differentiate the parametric interval integral in `u` at `u₀`
      let K_int : ℂ → ℝ → ℂ := fun u θ =>
        (Complex.I * circleMap 0 ρ θ) * ((circleMap 0 ρ θ - 0)⁻¹ ^ 2 * G u (circleMap 0 ρ θ))
      let K_int' : ℂ → ℝ → ℂ := fun u θ =>
        (Complex.I * circleMap 0 ρ θ) *
          ((circleMap 0 ρ θ - 0)⁻¹ ^ 2 * deriv (fun v => G v (circleMap 0 ρ θ)) u)
      have hderiv_bd : ∀ u ∈ Metric.ball u₀ (r_u / 2), ∀ θ : ℝ,
          ‖K_int' u θ‖ ≤ ρ * (ρ⁻¹ ^ 2 * ((B / R ^ m) / (r_u / 2))) := by
        intro u hu θ
        have hsub_u : Metric.ball u (r_u / 2) ⊆ U := by
          intro v hv
          apply hball_u
          rw [Metric.mem_ball] at hv hu ⊢
          linarith [dist_triangle v u u₀]
        have hcm_mem : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) R :=
          hcb_sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hρ_pos.le θ))
        have hnorm_cm : ‖circleMap 0 ρ θ‖ = ρ := by
          simpa using norm_circleMap_zero ρ θ |>.trans (abs_of_pos hρ_pos)
        have hcd_u : ∀ s : ℝ, 0 < s → s < r_u / 2 →
            ‖deriv (fun v => G v (circleMap 0 ρ θ)) u‖ ≤ (B / R ^ m) / s := by
          intro s hs0 hs1
          have hcd' := Complex.cderiv_eq_deriv hU (hG_diff_u _ hcm_mem) hs0
            ((Metric.closedBall_subset_ball hs1).trans hsub_u)
          rw [← hcd']
          exact Complex.norm_cderiv_le hs0 fun v hv =>
            hG_bdd v (hsub_u (Metric.closedBall_subset_ball hs1 (Metric.sphere_subset_closedBall hv)))
              _ hcm_mem
        have hdu_le : ‖deriv (fun v => G v (circleMap 0 ρ θ)) u‖ ≤ (B / R ^ m) / (r_u / 2) := by
          have hcont : ContinuousAt (fun s : ℝ => (B / R ^ m) / s) (r_u / 2) :=
            continuousAt_const.div continuousAt_id (half_pos hr_u).ne'
          have hev : ∀ᶠ s : ℝ in 𝓝[<] (r_u / 2),
              ‖deriv (fun v => G v (circleMap 0 ρ θ)) u‖ ≤ (B / R ^ m) / s := by
            filter_upwards [Ioo_mem_nhdsLT (half_pos hr_u)] with s hs
            exact hcd_u s hs.1 hs.2
          exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
        dsimp [K_int']
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hnorm_cm, sub_zero,
          norm_pow, norm_inv, hnorm_cm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu_le (by positivity)) hρ_pos.le
      have hhas := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
        (F := K_int) (F' := K_int') (x₀ := u₀) (s := Metric.ball u₀ (r_u / 2))
        (bound := fun _ : ℝ => ρ * (ρ⁻¹ ^ 2 * ((B / R ^ m) / (r_u / 2))))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr_u)))
        (by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr_u))] with u hu
          have huU : u ∈ U := hball_u (Metric.ball_subset_ball (by linarith) hu)
          have hcont : Continuous (K_int u) := by
            have hGcont : Continuous (fun θ : ℝ => G u (circleMap 0 ρ θ)) :=
              (hG_diff_w u huU).continuousOn.comp_continuous (continuous_circleMap 0 ρ)
                (fun θ => hcb_sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hρ_pos.le θ)))
            have hne : ∀ θ : ℝ, circleMap 0 ρ θ - 0 ≠ 0 := fun θ => by
              rw [sub_zero]; exact circleMap_ne_center hρ_pos.ne'
            exact (continuous_const.mul (continuous_circleMap 0 ρ)).mul
              ((((continuous_circleMap 0 ρ).sub continuous_const).inv₀ hne |>.pow 2).mul hGcont)
          exact hcont.aestronglyMeasurable)
        (by
          have hcont : Continuous (K_int u₀) := by
            have hGcont : Continuous (fun θ : ℝ => G u₀ (circleMap 0 ρ θ)) :=
              (hG_diff_w u₀ hu₀).continuousOn.comp_continuous (continuous_circleMap 0 ρ)
                (fun θ => hcb_sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hρ_pos.le θ)))
            have hne : ∀ θ : ℝ, circleMap 0 ρ θ - 0 ≠ 0 := fun θ => by
              rw [sub_zero]; exact circleMap_ne_center hρ_pos.ne'
            exact (continuous_const.mul (continuous_circleMap 0 ρ)).mul
              ((((continuous_circleMap 0 ρ).sub continuous_const).inv₀ hne |>.pow 2).mul hGcont)
          exact hcont.intervalIntegrable 0 (2 * Real.pi))
        (by
          -- `K_int' u₀` is the pointwise limit of continuous difference quotients
          let seq : ℕ → ℝ → ℂ := fun k θ =>
            let h : ℂ := ((min (r_u / 4) (1 / ((k : ℝ) + 1)) : ℝ) : ℂ)
            (Complex.I * circleMap 0 ρ θ) *
              ((circleMap 0 ρ θ - 0)⁻¹ ^ 2 * ((G (u₀ + h) (circleMap 0 ρ θ) - G u₀ (circleMap 0 ρ θ)) / h))
          have hmeas : ∀ k : ℕ, AEStronglyMeasurable (seq k) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
            intro k
            set hR_k : ℝ := min (r_u / 4) (1 / ((k : ℝ) + 1))
            have hh_pos : 0 < hR_k := lt_min (by positivity) (by positivity)
            have hu_mem : u₀ + (hR_k : ℂ) ∈ U := by
              apply hball_u
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hh_pos]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
            have hG1 : Continuous (fun θ : ℝ => G (u₀ + (hR_k : ℂ)) (circleMap 0 ρ θ)) :=
              (hG_diff_w _ hu_mem).continuousOn.comp_continuous (continuous_circleMap 0 ρ)
                (fun θ => hcb_sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hρ_pos.le θ)))
            have hG0 : Continuous (fun θ : ℝ => G u₀ (circleMap 0 ρ θ)) :=
              (hG_diff_w u₀ hu₀).continuousOn.comp_continuous (continuous_circleMap 0 ρ)
                (fun θ => hcb_sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hρ_pos.le θ)))
            have hne : ∀ θ : ℝ, circleMap 0 ρ θ - 0 ≠ 0 := fun θ => by
              rw [sub_zero]; exact circleMap_ne_center hρ_pos.ne'
            have hcont : Continuous (seq k) :=
              (continuous_const.mul (continuous_circleMap 0 ρ)).mul
                ((((continuous_circleMap 0 ρ).sub continuous_const).inv₀ hne |>.pow 2).mul
                  ((hG1.sub hG0).div_const _))
            exact hcont.aestronglyMeasurable
          have hlim : ∀ θ : ℝ, Tendsto (fun k : ℕ => seq k θ) atTop (nhds (K_int' u₀ θ)) := by
            intro θ
            have hcm_mem : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) R :=
              hcb_sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hρ_pos.le θ))
            have hdG := ((hG_diff_u _ hcm_mem).differentiableAt (hU.mem_nhds hu₀)).hasDerivAt
            have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdG
            have hh_tend : Tendsto (fun k : ℕ => ((min (r_u / 4) (1 / ((k : ℝ) + 1)) : ℝ) : ℂ))
                atTop (𝓝[≠] (0 : ℂ)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
              · have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat
                have hmin : Tendsto (fun k : ℕ => min (r_u / 4) (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
                  have h2 : Tendsto (fun k : ℕ => min (r_u / 4) (1 / ((k : ℝ) + 1))) atTop (nhds (min (r_u / 4) 0)) :=
                    (tendsto_const_nhds (x := r_u / 4)).min h1
                  rwa [min_eq_right (by positivity : (0 : ℝ) ≤ r_u / 4)] at h2
                exact (Complex.continuous_ofReal.tendsto 0).comp hmin
              · exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr
                  (lt_min (by positivity) (by positivity)).ne')
            have hq : Tendsto (fun k : ℕ =>
                (G (u₀ + ((min (r_u / 4) (1 / ((k : ℝ) + 1)) : ℝ) : ℂ)) (circleMap 0 ρ θ) -
                  G u₀ (circleMap 0 ρ θ)) / ((min (r_u / 4) (1 / ((k : ℝ) + 1)) : ℝ) : ℂ))
                atTop (nhds (deriv (fun v => G v (circleMap 0 ρ θ)) u₀)) := by
              refine (hslope.comp hh_tend).congr fun k => ?_
              simp [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
            exact (hq.const_mul _).const_mul _
          exact aestronglyMeasurable_of_tendsto_ae atTop hmeas (Filter.Eventually.of_forall hlim))
        (Filter.Eventually.of_forall fun θ _ u hu => hderiv_bd u hu θ)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun θ _ u hu => by
          have huU : u ∈ U := hball_u (Metric.ball_subset_ball (by linarith) hu)
          have hcm_mem : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) R :=
            hcb_sub (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hρ_pos.le θ))
          have hdG := ((hG_diff_u _ hcm_mem).differentiableAt (hU.mem_nhds huU)).hasDerivAt
          exact (hdG.const_mul _).const_mul _)
      have hdiff_int : DifferentiableAt ℂ (fun u => (2 * Real.pi * Complex.I)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), K_int u θ) u₀ :=
        hhas.2.differentiableAt.const_mul _
      have hev_eq : (fun u => mixedPartialZero (M u)) =ᶠ[𝓝 u₀]
          (fun u => (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), K_int u θ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u)] with u hu
        exact hcauchy_eq u hu
      exact (hdiff_int.congr_of_eventuallyEq hev_eq).differentiableWithinAt
    · -- Norm bound `‖deriv (G u) 0‖ ≤ (B / R ^ m) / R = B / R ^ (m + 1)`
      intro u hu
      change ‖deriv (G u) 0‖ ≤ B / R ^ (m + 1)
      have hstep : ∀ r' : ℝ, 0 < r' → r' < R → ‖deriv (G u) 0‖ ≤ (B / R ^ m) / r' := by
        intro r' hr'0 hr'1
        have hcd := Complex.cderiv_eq_deriv Metric.isOpen_ball (hG_diff_w u hu) hr'0
          (Metric.closedBall_subset_ball hr'1)
        rw [← hcd]
        exact Complex.norm_cderiv_le hr'0 fun w hw =>
          hG_bdd u hu w (Metric.closedBall_subset_ball hr'1 (Metric.sphere_subset_closedBall hw))
      have hcont : ContinuousAt (fun r' : ℝ => (B / R ^ m) / r') R :=
        continuousAt_const.div continuousAt_id hR.ne'
      have hev : ∀ᶠ r' : ℝ in 𝓝[<] R, ‖deriv (G u) 0‖ ≤ (B / R ^ m) / r' := by
        filter_upwards [Ioo_mem_nhdsLT hR] with r' hr'
        exact hstep r' hr'.1 hr'.2
      have hlim := ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
      rwa [div_div, ← pow_succ] at hlim

/-! ### Part 3: One-Shot Half-Plane Schwarz Bound, Montel Selection, and Lemma 2.2(ii) -/

/-- One-shot Harnack/Schwarz bound on the entire right half-plane `ℍ_+`:
if `f` is analytic on `ℍ_+` with `Re f > 0`, then for every real `u₁ > 0` and every `u ∈ ℍ_+`,
`‖f u‖ ≤ ((1 + ‖(u - u₁)/(u + u₁)‖) / (1 - ‖(u - u₁)/(u + u₁)‖)) * ‖f u₁‖`. -/
private lemma halfPlane_re_pos_bound {u₁ : ℝ} (hu₁ : 0 < u₁) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f rightHalfPlane)
    (hf_re : ∀ u ∈ rightHalfPlane, 0 < (f u).re) :
    ∀ u ∈ rightHalfPlane,
      ‖f u‖ ≤ ((1 + ‖(u - (u₁ : ℂ)) / (u + (u₁ : ℂ))‖) /
        (1 - ‖(u - (u₁ : ℂ)) / (u + (u₁ : ℂ))‖)) * ‖f (u₁ : ℂ)‖ := by
  intro u hu
  have hu_re : 0 < u.re := hu
  let φ : ℂ → ℂ := fun w => (u₁ : ℂ) * ((1 + w) / (1 - w))
  have h1mw_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) - w ≠ 0 := by
    intro w hw h0
    have : w = 1 := by linear_combination -h0
    rw [Metric.mem_ball, dist_zero_right, this, norm_one] at hw
    linarith
  have hφ_mem : ∀ w ∈ Metric.ball (0 : ℂ) 1, φ w ∈ rightHalfPlane := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    show 0 < (φ w).re
    dsimp [φ]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.div_re]
    have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    rw [← add_div, hnum]
    exact mul_pos hu₁ (div_pos (by nlinarith [norm_nonneg w]) (Complex.normSq_pos.mpr (h1mw_ne w hw)))
  have hopen_rhp : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hg_diff : DifferentiableOn ℂ (f ∘ φ) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hφ_diff : DifferentiableAt ℂ φ w := by
      have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) + z) w := by fun_prop
      have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) - z) w := by fun_prop
      exact (h1.div h2 (h1mw_ne w hw)).const_mul (u₁ : ℂ)
    exact ((hf_diff.differentiableAt (hopen_rhp.mem_nhds (hφ_mem w hw))).comp w hφ_diff).differentiableWithinAt
  have hg_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < ((f ∘ φ) w).re :=
    fun w hw => hf_re (φ w) (hφ_mem w hw)
  have hup_ne : u + (u₁ : ℂ) ≠ 0 := by
    intro h0
    have hre : (u + (u₁ : ℂ)).re = 0 := by rw [h0]; rfl
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  set w₀ : ℂ := (u - (u₁ : ℂ)) / (u + (u₁ : ℂ))
  have hw₀_lt : ‖w₀‖ < 1 := by
    dsimp [w₀]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hup_ne)]
    have hsq : ‖u - (u₁ : ℂ)‖ ^ 2 < ‖u + (u₁ : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    nlinarith [norm_nonneg (u - (u₁ : ℂ)), norm_nonneg (u + (u₁ : ℂ))]
  have hφ_w₀ : φ w₀ = u := by
    dsimp [φ, w₀]
    have hden_ne : (1 : ℂ) - (u - (u₁ : ℂ)) / (u + (u₁ : ℂ)) ≠ 0 :=
      h1mw_ne w₀ (by simpa [Metric.mem_ball, dist_zero_right] using hw₀_lt)
    have hu₁C : (u₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu₁.ne'
    field_simp [hup_ne, hden_ne, hu₁C]
    ring
  have hφ0 : φ 0 = (u₁ : ℂ) := by dsimp [φ]; simp
  have hbd := schwarz_re_pos_bound (w₀ := 0) (ρ := 1) one_pos hg_diff hg_re w₀
    (by simpa [Metric.mem_ball, dist_zero_right] using hw₀_lt)
  simpa [Function.comp_apply, hφ_w₀, hφ0, sub_zero, div_one] using hbd

/-- Polydisc Schwarz-lemma amplification by `3 ^ m`: if `M : (Fin m → ℂ) → ℂ` is holomorphic
with positive real part on `{z | ∀ k, ‖z k‖ < R}`, then on `{z | ∀ k, ‖z k‖ ≤ R / 2}` we have
`‖M z‖ ≤ 3 ^ m * ‖M 0‖`. -/
private lemma polydisc_re_pos_bound :
    ∀ (m : ℕ) {R : ℝ} (_hR : 0 < R) (M : (Fin m → ℂ) → ℂ),
      DifferentiableOn ℂ M {z : Fin m → ℂ | ∀ k : Fin m, ‖z k‖ < R} →
      (∀ z : Fin m → ℂ, (∀ k : Fin m, ‖z k‖ < R) → 0 < (M z).re) →
      ∀ z : Fin m → ℂ, (∀ k : Fin m, ‖z k‖ ≤ R / 2) → ‖M z‖ ≤ (3 : ℝ) ^ m * ‖M 0‖ := by
  intro m
  induction m with
  | zero =>
    intro R _ M _ _ z _
    have hz0 : z = 0 := funext fun k => Fin.elim0 k
    rw [hz0, pow_zero, one_mul]
  | succ m ih =>
    intro R hR M hM_diff hM_re z hz
    have hopen_p : IsOpen {w : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖w k‖ < R} := by
      have heq : {w : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖w k‖ < R} =
          ⋂ k : Fin (m + 1), {w : Fin (m + 1) → ℂ | ‖w k‖ < R} := by ext w; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun k =>
        isOpen_lt (continuous_norm.comp (continuous_apply k)) continuous_const
    -- Slice 1: fix `z' = Fin.tail z`, vary first coordinate `w ↦ M (Fin.cons w z')` on `ball 0 R`
    let z' : Fin m → ℂ := Fin.tail z
    have hz'_lt : ∀ k : Fin m, ‖z' k‖ < R := fun k =>
      lt_of_le_of_lt (hz k.succ) (by linarith)
    have hslice_diff : DifferentiableOn ℂ (fun w : ℂ => M (Fin.cons w z')) (Metric.ball (0 : ℂ) R) := by
      intro w hw
      have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hmem : Fin.cons w z' ∈ {p : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖p k‖ < R} :=
        Fin.cases (by simpa using hwR) (by intro k; simpa using hz'_lt k)
      have hfat := hM_diff.differentiableAt (hopen_p.mem_nhds hmem)
      have hmap : DifferentiableAt ℂ (fun t : ℂ => Fin.cons (α := fun _ => ℂ) t z') w := by
        rw [differentiableAt_pi]
        intro k; refine Fin.cases ?_ ?_ k
        · simpa using differentiableAt_id
        · intro j; simpa using differentiableAt_const (z' j)
      exact (hfat.comp w hmap).differentiableWithinAt
    have hslice_re : ∀ w ∈ Metric.ball (0 : ℂ) R, 0 < (M (Fin.cons w z')).re := fun w hw =>
      hM_re (Fin.cons w z') (Fin.cases (by simpa [Metric.mem_ball, dist_zero_right] using hw)
        (by intro k; simpa using hz'_lt k))
    have hz0_lt : ‖z 0‖ < R := lt_of_le_of_lt (hz 0) (by linarith)
    have h1 := schwarz_re_pos_bound (w₀ := 0) hR hslice_diff hslice_re (z 0)
      (by simpa [Metric.mem_ball, dist_zero_right] using hz0_lt)
    have hratio : (1 + ‖z 0 - 0‖ / R) / (1 - ‖z 0 - 0‖ / R) ≤ 3 := by
      rw [sub_zero]
      have hd : ‖z 0‖ / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith [hz 0])
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hcons_eq : Fin.cons (z 0) z' = z := Fin.cons_self_tail z
    rw [hcons_eq] at h1
    have hstep1 : ‖M z‖ ≤ 3 * ‖M (Fin.cons 0 z')‖ :=
      h1.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
    -- Slice 2: apply IH to `z'' ↦ M (Fin.cons 0 z'')`
    have htail_diff : DifferentiableOn ℂ (fun z'' : Fin m → ℂ => M (Fin.cons 0 z''))
        {z'' : Fin m → ℂ | ∀ k : Fin m, ‖z'' k‖ < R} := by
      intro z'' hz''
      have hmem : Fin.cons 0 z'' ∈ {p : Fin (m + 1) → ℂ | ∀ k : Fin (m + 1), ‖p k‖ < R} :=
        Fin.cases (by simpa using hR) (by intro k; simpa using hz'' k)
      have hfat := hM_diff.differentiableAt (hopen_p.mem_nhds hmem)
      have hmap : DifferentiableAt ℂ (fun p : Fin m → ℂ => Fin.cons (α := fun _ => ℂ) (0 : ℂ) p) z'' := by
        rw [differentiableAt_pi]
        intro k; refine Fin.cases ?_ ?_ k
        · simpa using differentiableAt_const (0 : ℂ)
        · intro j; simpa using differentiableAt_apply j z''
      exact (hfat.comp z'' hmap).differentiableWithinAt
    have htail_re : ∀ z'' : Fin m → ℂ, (∀ k : Fin m, ‖z'' k‖ < R) → 0 < (M (Fin.cons 0 z'')).re :=
      fun z'' hz'' => hM_re (Fin.cons 0 z'')
        (Fin.cases (by simpa using hR) (by intro k; simpa using hz'' k))
    have h2 := ih hR (fun z'' => M (Fin.cons 0 z'')) htail_diff htail_re z' (fun k => hz k.succ)
    have hzero : Fin.cons (0 : ℂ) (0 : Fin m → ℂ) = (0 : Fin (m + 1) → ℂ) := by
      ext k; refine Fin.cases rfl (fun _ => rfl) k
    rw [hzero] at h2
    calc ‖M z‖ ≤ 3 * ‖M (Fin.cons 0 z')‖ := hstep1
      _ ≤ 3 * (3 ^ m * ‖M 0‖) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 3 ^ (m + 1) * ‖M 0‖ := by rw [pow_succ]; ring

/-- Montel selection on a compact rectangle `K ⊂ U` inside an open set `U ⊆ ℂ`:
a uniformly bounded sequence of holomorphic functions `f_j` on `U` admits a subsequence
converging uniformly on `K` to a function holomorphic on `interior K`. -/
private lemma montel_on_compact_box {a b H δ B : ℝ}
    (ha : 0 < a) (hab : a < b) (hH : 0 < H) (hδ : 0 < δ) (hB : 0 ≤ B)
    (f : ℕ → ℂ → ℂ)
    (hf_diff : ∀ j : ℕ, DifferentiableOn ℂ (f j)
      {u : ℂ | a - δ < u.re ∧ u.re < b + δ ∧ |u.im| < H + δ})
    (hf_bdd : ∀ j : ℕ, ∀ u : ℂ, a - δ < u.re → u.re < b + δ → |u.im| < H + δ → ‖f j u‖ ≤ B) :
    let K : Set ℂ := {u : ℂ | a ≤ u.re ∧ u.re ≤ b ∧ |u.im| ≤ H}
    let V : Set ℂ := {u : ℂ | a < u.re ∧ u.re < b ∧ |u.im| < H}
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ),
      StrictMono φ ∧
      DifferentiableOn ℂ g V ∧
      (∀ u ∈ K, Tendsto (fun k : ℕ => f (φ k) u) atTop (nhds (g u))) ∧
      (∀ u ∈ K, ‖g u‖ ≤ B) := by
  intro K V
  let W : Set ℂ := {u : ℂ | a - δ < u.re ∧ u.re < b + δ ∧ |u.im| < H + δ}
  let W2 : Set ℂ := {u : ℂ | a - δ / 2 < u.re ∧ u.re < b + δ / 2 ∧ |u.im| < H + δ / 2}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hK_sub_W2 : K ⊆ W2 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2]⟩
  have hW2_sub_W : W2 ⊆ W := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2]⟩
  have hW2_conv : Convex ℝ W2 := by
    intro x hx y hy s t hs ht hst
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hs0 : s = 0
      · subst hs0; have ht1 : t = 1 := by linarith
        rw [ht1]; linarith [hy.1]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0); nlinarith [hx.1, hy.1]
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hs0 : s = 0
      · subst hs0; have ht1 : t = 1 := by linarith
        rw [ht1]; linarith [hy.2.1]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0); nlinarith [hx.2.1, hy.2.1]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      calc |s * x.im + t * y.im| ≤ |s * x.im| + |t * y.im| := abs_add_le _ _
        _ = s * |x.im| + t * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ < s * (H + δ / 2) + t * (H + δ / 2) := by
            by_cases hs0 : s = 0
            · subst hs0; have ht1 : t = 1 := by linarith
              subst ht1; linarith [hy.2.2]
            · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
              have h1 : s * |x.im| < s * (H + δ / 2) := mul_lt_mul_of_pos_left hx.2.2 hs_pos
              have h2 : t * |y.im| ≤ t * (H + δ / 2) := mul_le_mul_of_nonneg_left hy.2.2.le ht
              linarith
        _ = H + δ / 2 := by nlinarith
  -- Uniform Lipschitz bound on `W2` via Cauchy derivative bound on discs of radius `δ / 4`
  have hlip : ∀ j : ℕ, ∀ x ∈ W2, ∀ y ∈ W2, ‖f j y - f j x‖ ≤ (4 * B / δ) * ‖y - x‖ := by
    intro j x hx y hy
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (s := W2)
      (fun w hw => (hf_diff j).differentiableAt (hW_open.mem_nhds (hW2_sub_W hw)))
      (fun w hw => ?_) hW2_conv hx hy
    have hball_W : Metric.closedBall w (δ / 4) ⊆ W := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre := (Complex.abs_re_le_norm (z - w)).trans hz
      have him := (Complex.abs_im_le_norm (z - w)).trans hz
      simp only [Complex.sub_re, Complex.sub_im] at hre him
      have hre' := abs_le.mp hre
      have him' := abs_le.mp him
      refine ⟨by linarith [hw.1], by linarith [hw.2.1], ?_⟩
      have habs : |z.im| ≤ |w.im| + δ / 4 := by
        calc |z.im| = |w.im + (z.im - w.im)| := by ring_nf
          _ ≤ |w.im| + |z.im - w.im| := abs_add_le _ _
          _ ≤ |w.im| + δ / 4 := by linarith
      linarith [hw.2.2]
    have hcd := Complex.cderiv_eq_deriv hW_open (hf_diff j) (by positivity : 0 < δ / 4) hball_W
    have hdle : ‖deriv (f j) w‖ ≤ B / (δ / 4) := by
      rw [← hcd]
      exact Complex.norm_cderiv_le (by positivity) fun z hz => by
        have hzW := hball_W (Metric.sphere_subset_closedBall hz)
        exact hf_bdd j z hzW.1 hzW.2.1 hzW.2.2
    have hheq : B / (δ / 4) = 4 * B / δ := by field_simp [hδ.ne']
    rw [hheq] at hdle
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hfd_v : fderiv ℂ (f j) w v = v • deriv (f j) w := by
      have hhas := ((hf_diff j).differentiableAt (hW_open.mem_nhds (hW2_sub_W hw))).hasDerivAt
      simpa using ContinuousLinearMap.congr_fun hhas.hasFDerivAt.fderiv v
    rw [hfd_v, norm_smul]
    calc ‖v‖ * ‖deriv (f j) w‖ ≤ ‖v‖ * (4 * B / δ) := mul_le_mul_of_nonneg_left hdle (norm_nonneg v)
      _ = 4 * B / δ * ‖v‖ := mul_comm _ _
  -- Compactness of `K`
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed K :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hbdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨|a| + |b| + H + 1, fun u hu => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre : |u.re| ≤ |a| + |b| := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2.1, le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b]
      calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
        _ ≤ |a| + |b| + H + 1 := by linarith [hu.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let fK : ℕ → BoundedContinuousFunction K ℂ := fun j =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : K => f j p.1,
        continuousOn_iff_continuous_domRestrict.mp
          ((hf_diff j).continuousOn.mono (hK_sub_W2.trans hW2_sub_W))⟩
  have hcomp_closure : IsCompact (closure (Set.range fK)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) B)
      (isCompact_closedBall (0 : ℂ) B) (Set.range fK) ?_ ?_
    · rintro _ p ⟨j, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hpW := hW2_sub_W (hK_sub_W2 p.2)
      exact hf_bdd j p.1 hpW.1 hpW.2.1 hpW.2.2
    · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (4 * B / δ) * t)
        (by
          have hc : Continuous (fun t : ℝ => (4 * B / δ) * t) := continuous_const.mul continuous_id
          simpa [mul_zero] using hc.tendsto 0)
        ((↑) : Set.range fK → K → ℂ) ?_
      rintro p q ⟨_, j, rfl⟩
      change dist (f j p.1) (f j q.1) ≤ (4 * B / δ) * dist p q
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact hlip j q.1 (hK_sub_W2 q.2) p.1 (hK_sub_W2 p.2)
  obtain ⟨gK, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_closure.tendsto_subseq (fun j => subset_closure (Set.mem_range_self j))
  classical
  let g : ℂ → ℂ := fun u => if hu : u ∈ K then gK ⟨u, hu⟩ else 0
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hV_sub_K : V ⊆ K := fun u hu => ⟨hu.1.le, hu.2.1.le, hu.2.2.le⟩
  have hunif_V : TendstoUniformlyOn (fun k u => f (φ k) u) g atTop V := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk u hu => ?_⟩
    have huK : u ∈ K := hV_sub_K hu
    have hgu : g u = gK ⟨u, huK⟩ := by simp [g, huK]
    rw [hgu, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (x := ⟨u, huK⟩)).trans_lt (hN k hk)
  have hg_diff : DifferentiableOn ℂ g V :=
    hunif_V.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun k => (hf_diff (φ k)).mono (hV_sub_K.trans (hK_sub_W2.trans hW2_sub_W)))
      hV_open
  have hg_tend : ∀ u ∈ K, Tendsto (fun k : ℕ => f (φ k) u) atTop (nhds (g u)) := by
    intro u hu
    have hgu : g u = gK ⟨u, hu⟩ := by simp [g, hu]
    rw [hgu, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε
    exact ⟨N, fun k hk => (BoundedContinuousFunction.dist_coe_le_dist (x := ⟨u, hu⟩)).trans_lt (hN k hk)⟩
  have hg_bdd : ∀ u ∈ K, ‖g u‖ ≤ B := by
    intro u hu
    have huW := hW2_sub_W (hK_sub_W2 hu)
    exact le_of_tendsto' ((continuous_norm.tendsto (g u)).comp (hg_tend u hu))
      (fun k => hf_bdd (φ k) u huW.1 huW.2.1 huW.2.2)
  exact ⟨φ, g, hφ_mono, hg_diff, hg_tend, hg_bdd⟩

/-- **Lemma 2.2(ii) (`cmp:ly`, eq. `cmp:unif`): Analyticity and uniform bounds for continuum
connected Schwinger functions on `ℍ_+`.**
Every `n`-point connected Schwinger function `u ↦ sw.S_conn n hn b u` (`n ≥ 1`) extends uniquely
to an analytic function `S_ext : ℂ → ℂ` on `rightHalfPlane`, and for every compact
`K ⊆ rightHalfPlane` there is a constant `C(K, n)` independent of the test tuple `b` such that
`‖S_ext u‖ ≤ C(K, n)` for all `u ∈ K`. -/
theorem lemma_2_2_complex_schwinger {F : ModelFamily} (sw : LatticeSchwingerInputs F)
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ b : Fin n → sw.TestFun,
      ∃ S_ext : ℂ → ℂ,
        DifferentiableOn ℂ S_ext rightHalfPlane ∧
        (∀ u : ℝ, 0 < u → S_ext (u : ℂ) = (sw.S_conn n hn b u : ℂ)) ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
          ∃ C : ℝ, 0 < C ∧ ∀ u ∈ K, ‖S_ext u‖ ≤ C) ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
      ∃ C : ℝ, 0 < C ∧ ∀ (b : Fin n → sw.TestFun) (S_ext : ℂ → ℂ),
        DifferentiableOn ℂ S_ext rightHalfPlane →
        (∀ u : ℝ, 0 < u → S_ext (u : ℂ) = (sw.S_conn n hn b u : ℂ)) →
        ∀ u ∈ K, ‖S_ext u‖ ≤ C) := by
  -- Step 1: Uniform bound on `f_j(u) = mixedPartialZero (M_approx n hn b j u)` on every open box
  -- `W_box a b H = {a < Re u < b ∧ |Im u| < H}` (`0 < a < b`, `0 < H`), independent of `b` and `j`!
  have hunif_box : ∀ (a b_hi H : ℝ), 0 < a → a < b_hi → 0 < H →
      ∃ B : ℝ, 0 < B ∧ ∀ (b : Fin n → sw.TestFun) (j : ℕ),
        DifferentiableOn ℂ (fun u : ℂ => mixedPartialZero (sw.M_approx n hn b j u))
          {u : ℂ | a < u.re ∧ u.re < b_hi ∧ |u.im| < H} ∧
        ∀ u : ℂ, a < u.re → u.re < b_hi → |u.im| < H →
          ‖mixedPartialZero (sw.M_approx n hn b j u)‖ ≤ B := by
    intro a b_hi H ha hab hH
    obtain ⟨C₂, hC₂, hM_real⟩ := sw.M_approx_real_bound n hn 1 one_pos
    -- Polydisc radius `R = a / (2 * (n + 1))` guarantees `∑_{k : Fin (n - 1)} ‖z k‖ < a / 2 < u.re`
    set R : ℝ := a / (2 * ((n : ℝ) + 1))
    have hR_pos : 0 < R := by positivity
    -- On `W = {a < Re u < b_hi ∧ |Im u| < H}`, `‖(u - 1) / (u + 1)‖` is bounded away from 1:
    -- `‖u + 1‖² - ‖u - 1‖² = 4 u.re ≥ 4 a` and `‖u + 1‖ ≤ b_hi + H + 1`, so
    -- `(1 + |w|) / (1 - |w|) ≤ 2 / (1 - |w|²) = 2 ‖u + 1‖² / (4 u.re) ≤ (b_hi + H + 1)² / (2 a)`!
    set C_harnack : ℝ := (b_hi + H + 1) ^ 2 / a + 1
    have hC_harnack_pos : 0 < C_harnack := by positivity
    set B_M : ℝ := (3 : ℝ) ^ (n - 1) * (C_harnack * C₂)
    have hB_M_pos : 0 < B_M := by positivity
    set B : ℝ := B_M / (R / 2) ^ (n - 1)
    have hB_pos : 0 < B := by positivity
    refine ⟨B, hB_pos, fun b j => ?_⟩
    let W : Set ℂ := {u : ℂ | a < u.re ∧ u.re < b_hi ∧ |u.im| < H}
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hsum_lt : ∀ u ∈ W, ∀ z : Fin (n - 1) → ℂ, (∀ k, ‖z k‖ < R) →
        (∑ k : Fin (n - 1), ‖z k‖) < u.re := by
      intro u hu z hz
      calc ∑ k : Fin (n - 1), ‖z k‖
          ≤ ∑ _k : Fin (n - 1), R := Finset.sum_le_sum fun k _ => (hz k).le
        _ = ((n - 1 : ℕ) : ℝ) * R := by simp
        _ ≤ ((n : ℝ) + 1) * R := by
            apply mul_le_mul_of_nonneg_right _ hR_pos.le
            have : (n - 1 : ℕ) ≤ n := Nat.sub_le n 1
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
            linarith
        _ = a / 2 := by dsimp [R]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        _ < a := half_lt_self ha
        _ < u.re := hu.1
    have hM_sub : DifferentiableOn ℂ (Function.uncurry (sw.M_approx n hn b j))
        (W ×ˢ {z : Fin (n - 1) → ℂ | ∀ k : Fin (n - 1), ‖z k‖ < R / 2}) := by
      refine (sw.M_approx_holo n hn b j).mono ?_
      rintro ⟨u, z⟩ ⟨hu, hz⟩
      exact ⟨lt_trans ha hu.1, hsum_lt u hu z (fun k => lt_trans (hz k) (half_lt_self hR_pos))⟩
    have hM_bdd : ∀ u ∈ W, ∀ z : Fin (n - 1) → ℂ, (∀ k : Fin (n - 1), ‖z k‖ < R / 2) →
        ‖sw.M_approx n hn b j u z‖ ≤ B_M := by
      intro u hu z hz
      -- First bound `‖M u 0‖ ≤ C_harnack * C₂` via `halfPlane_re_pos_bound`
      have hM0_diff : DifferentiableOn ℂ (fun v : ℂ => sw.M_approx n hn b j v 0) rightHalfPlane := by
        intro v hv
        have hopen_dom : IsOpen {p : ℂ × (Fin (n - 1) → ℂ) |
            0 < p.1.re ∧ ∑ k : Fin (n - 1), ‖p.2 k‖ < p.1.re} :=
          (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
            (isOpen_lt (by fun_prop) (Complex.continuous_re.comp continuous_fst))
        have hmem : (v, (0 : Fin (n - 1) → ℂ)) ∈
            {p : ℂ × (Fin (n - 1) → ℂ) | 0 < p.1.re ∧ ∑ k : Fin (n - 1), ‖p.2 k‖ < p.1.re} := by
          have hvre : 0 < v.re := hv
          exact ⟨hvre, by simpa using hvre⟩
        have hfat := (sw.M_approx_holo n hn b j).differentiableAt (hopen_dom.mem_nhds hmem)
        exact (hfat.comp v (differentiableAt_id.prodMk (differentiableAt_const 0))).differentiableWithinAt
      have hM0_re : ∀ v ∈ rightHalfPlane, 0 < (sw.M_approx n hn b j v 0).re := fun v hv => by
        have hvre : 0 < v.re := hv
        exact sw.M_approx_re_pos n hn b j v 0 hvre (by simpa using hvre)
      have hhar := halfPlane_re_pos_bound one_pos hM0_diff hM0_re u (lt_trans ha hu.1)
      have hup_ne : u + (1 : ℂ) ≠ 0 := by
        intro h0; have hre : (u + 1).re = 0 := by rw [h0]; rfl
        simp at hre; linarith [hu.1]
      set w : ℂ := (u - (1 : ℂ)) / (u + (1 : ℂ))
      have hw_lt : ‖w‖ < 1 := by
        dsimp [w]; rw [norm_div, div_lt_one (norm_pos_iff.mpr hup_ne)]
        have hsq : ‖u - (1 : ℂ)‖ ^ 2 < ‖u + (1 : ℂ)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
          nlinarith [hu.1]
        nlinarith [norm_nonneg (u - 1), norm_nonneg (u + 1)]
      have h1mw_sq : 1 - ‖w‖ ^ 2 = 4 * u.re / ‖u + (1 : ℂ)‖ ^ 2 := by
        dsimp [w]
        rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        have hpos : 0 < Complex.normSq (u + 1) := Complex.normSq_pos.mpr hup_ne
        field_simp [hpos.ne']
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
        ring
      have hnorm_u1 : ‖u + (1 : ℂ)‖ ≤ b_hi + H + 1 := by
        calc ‖u + (1 : ℂ)‖ ≤ |(u + 1).re| + |(u + 1).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |u.re + 1| + |u.im| := by simp
          _ = (u.re + 1) + |u.im| := by rw [abs_of_pos (by linarith [hu.1])]
          _ ≤ b_hi + H + 1 := by linarith [hu.2.1, hu.2.2]
      have hfrac_le : (1 + ‖w‖) / (1 - ‖w‖) ≤ C_harnack := by
        have h1mw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
        have h1pw_pos : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
        have hmul_eq : (1 + ‖w‖) / (1 - ‖w‖) = (1 + ‖w‖) ^ 2 / (1 - ‖w‖ ^ 2) := by
          have : 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
          rw [this]; field_simp [h1mw_pos.ne', h1pw_pos.ne']
        rw [hmul_eq, h1mw_sq]
        have h4re_pos : 0 < 4 * u.re := by linarith [hu.1]
        have hup_sq_pos : 0 < ‖u + (1 : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hup_ne)
        have hnum_le : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
        have hre_ge : 4 * a ≤ 4 * u.re := by linarith [hu.1]
        have hsq_le : ‖u + (1 : ℂ)‖ ^ 2 ≤ (b_hi + H + 1) ^ 2 := by
          nlinarith [norm_nonneg (u + 1)]
        calc (1 + ‖w‖) ^ 2 / (4 * u.re / ‖u + (1 : ℂ)‖ ^ 2)
            = (1 + ‖w‖) ^ 2 * ‖u + (1 : ℂ)‖ ^ 2 / (4 * u.re) := by rw [div_div_eq_mul_div]
          _ ≤ 4 * (b_hi + H + 1) ^ 2 / (4 * a) := by
              have hnum2 : (1 + ‖w‖) ^ 2 * ‖u + (1 : ℂ)‖ ^ 2 ≤ 4 * (b_hi + H + 1) ^ 2 :=
                mul_le_mul hnum_le hsq_le hup_sq_pos.le (by norm_num)
              exact div_le_div₀ (by positivity) hnum2 (by positivity) hre_ge
          _ = (b_hi + H + 1) ^ 2 / a := by field_simp [ha.ne']
          _ ≤ C_harnack := by dsimp [C_harnack]; linarith
      have hM0_bd : ‖sw.M_approx n hn b j u 0‖ ≤ C_harnack * C₂ := by
        calc ‖sw.M_approx n hn b j u 0‖
            ≤ ((1 + ‖w‖) / (1 - ‖w‖)) * ‖sw.M_approx n hn b j ((1 : ℝ) : ℂ) 0‖ := by
              simpa [w] using hhar
          _ ≤ C_harnack * C₂ :=
              mul_le_mul hfrac_le (hM_real b j) (norm_nonneg _) hC_harnack_pos.le
      -- Second: polydisc Schwarz amplification in `z`
      have hMz_diff : DifferentiableOn ℂ (sw.M_approx n hn b j u)
          {z' : Fin (n - 1) → ℂ | ∀ k : Fin (n - 1), ‖z' k‖ < R} := by
        intro z' hz'
        have hopen_dom : IsOpen {p : ℂ × (Fin (n - 1) → ℂ) |
            0 < p.1.re ∧ ∑ k : Fin (n - 1), ‖p.2 k‖ < p.1.re} :=
          (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
            (isOpen_lt (by fun_prop) (Complex.continuous_re.comp continuous_fst))
        have hmem : (u, z') ∈
            {p : ℂ × (Fin (n - 1) → ℂ) | 0 < p.1.re ∧ ∑ k : Fin (n - 1), ‖p.2 k‖ < p.1.re} :=
          ⟨lt_trans ha hu.1, hsum_lt u hu z' hz'⟩
        have hfat := (sw.M_approx_holo n hn b j).differentiableAt (hopen_dom.mem_nhds hmem)
        exact (hfat.comp z' ((differentiableAt_const u).prodMk differentiableAt_id)).differentiableWithinAt
      have hMz_re : ∀ z' : Fin (n - 1) → ℂ, (∀ k, ‖z' k‖ < R) → 0 < (sw.M_approx n hn b j u z').re :=
        fun z' hz' => sw.M_approx_re_pos n hn b j u z' (lt_trans ha hu.1) (hsum_lt u hu z' hz')
      have hpoly := polydisc_re_pos_bound (n - 1) hR_pos (sw.M_approx n hn b j u) hMz_diff hMz_re
        z (fun k => (hz k).le)
      exact hpoly.trans (mul_le_mul_of_nonneg_left hM0_bd (by positivity))
    have hmp := mixedPartialZero_holo_and_bound (n - 1) hW_open (half_pos hR_pos) hB_M_pos.le
      (sw.M_approx n hn b j) hM_sub hM_bdd
    exact ⟨hmp.1, fun u hu1 hu2 hu3 => hmp.2 u ⟨hu1, hu2, hu3⟩⟩
  -- Step 2: Montel + Identity Theorem gives global analytic continuation `S_ext` on `ℍ_+`
  have hexists_unique : ∀ b : Fin n → sw.TestFun,
      let S_ext : ℂ → ℂ := fun u =>
        limUnder atTop (fun j : ℕ => mixedPartialZero (sw.M_approx n hn b j u))
      DifferentiableOn ℂ S_ext rightHalfPlane ∧
      (∀ u : ℝ, 0 < u → S_ext (u : ℂ) = (sw.S_conn n hn b u : ℂ)) ∧
      (∀ (a b_hi H : ℝ) (ha : 0 < a) (hab : a < b_hi) (hH : 0 < H),
        ∀ (B : ℝ),
          (∀ j : ℕ, ∀ u : ℂ, a / 2 < u.re → u.re < b_hi + 1 → |u.im| < H + 1 →
            ‖mixedPartialZero (sw.M_approx n hn b j u)‖ ≤ B) →
          ∀ u : ℂ, a ≤ u.re → u.re ≤ b_hi → |u.im| ≤ H → ‖S_ext u‖ ≤ B) := by
    intro b S_ext
    -- On any open box `V = {a < Re u < b_hi ∧ |Im u| < H}` (`0 < a < b_hi`, `0 < H`),
    -- `f_j` converges pointwise on `V` to a holomorphic limit `g_V`!
    have hbox_lim : ∀ (a b_hi H : ℝ), 0 < a → a < b_hi → 0 < H →
        ∃ g : ℂ → ℂ,
          DifferentiableOn ℂ g {u : ℂ | a < u.re ∧ u.re < b_hi ∧ |u.im| < H} ∧
          ∀ u : ℂ, a < u.re → u.re < b_hi → |u.im| < H →
            Tendsto (fun j : ℕ => mixedPartialZero (sw.M_approx n hn b j u)) atTop (nhds (g u)) := by
      intro a b_hi H ha hab hH
      set δ : ℝ := min (a / 2) 1
      have hδ : 0 < δ := lt_min (half_pos ha) one_pos
      have haδ : 0 < a - δ := by have : δ ≤ a / 2 := min_le_left _ _; linarith
      obtain ⟨B, hB, hbox⟩ := hunif_box (a - δ) (b_hi + δ) (H + δ) haδ (by linarith) (by linarith)
      obtain ⟨φ, g, hφ_mono, hg_diff, hg_tend, _⟩ :=
        montel_on_compact_box ha hab hH hδ hB.le
          (fun j u => mixedPartialZero (sw.M_approx n hn b j u))
          (fun j => (hbox b j).1) (fun j u h1 h2 h3 => (hbox b j).2 u h1 h2 h3)
      refine ⟨g, hg_diff, fun u hu1 hu2 hu3 => ?_⟩
      -- Show the FULL sequence converges to `g u` by contradiction (subsequence extraction + identity theorem)
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push_neg at hnot
      obtain ⟨ε₀, hε₀, hbad⟩ := hnot
      -- Build a strictly increasing subsequence `ψ` with `dist (f (ψ k) u) (g u) ≥ ε₀`
      have hψ_ex : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ k : ℕ, ε₀ ≤ dist (mixedPartialZero (sw.M_approx n hn b (ψ k) u)) (g u) := by
        let step : ℕ → ℕ := fun m => Nat.rec
          (Classical.choose (hbad 0))
          (fun _ prev => Classical.choose (hbad (prev + 1))) m
        have hstep_bad : ∀ m : ℕ,
            ε₀ ≤ dist (mixedPartialZero (sw.M_approx n hn b (step m) u)) (g u) := by
          intro m; cases m with
          | zero => exact (Classical.choose_spec (hbad 0)).2
          | succ m => exact (Classical.choose_spec (hbad (step m + 1))).2
        have hstep_mono : StrictMono step :=
          strictMono_nat_of_lt_succ fun m =>
            Nat.lt_of_succ_le (Classical.choose_spec (hbad (step m + 1))).1
        exact ⟨step, hstep_mono, hstep_bad⟩
      obtain ⟨ψ, hψ_mono, hψ_far⟩ := hψ_ex
      obtain ⟨θ, g', hθ_mono, hg'_diff, hg'_tend, _⟩ :=
        montel_on_compact_box ha hab hH hδ hB.le
          (fun k v => mixedPartialZero (sw.M_approx n hn b (ψ k) v))
          (fun k => (hbox b (ψ k)).1) (fun k v h1 h2 h3 => (hbox b (ψ k)).2 v h1 h2 h3)
      -- Both `g` and `g'` agree with `S_conn` on the real interval `(a, b_hi) ⊂ V`
      let V : Set ℂ := {v : ℂ | a < v.re ∧ v.re < b_hi ∧ |v.im| < H}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
      have hV_conv : Convex ℝ V := by
        intro x hx y hy s t hs ht hst
        refine ⟨?_, ?_, ?_⟩
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          by_cases hs0 : s = 0
          · subst hs0; have ht1 : t = 1 := by linarith
            rw [ht1]; linarith [hy.1]
          · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0); nlinarith [hx.1, hy.1]
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          by_cases hs0 : s = 0
          · subst hs0; have ht1 : t = 1 := by linarith
            rw [ht1]; linarith [hy.2.1]
          · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0); nlinarith [hx.2.1, hy.2.1]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          calc |s * x.im + t * y.im| ≤ |s * x.im| + |t * y.im| := abs_add_le _ _
            _ = s * |x.im| + t * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
            _ < s * H + t * H := by
                by_cases hs0 : s = 0
                · subst hs0; have ht1 : t = 1 := by linarith
                  rw [ht1]; linarith [hy.2.2]
                · have h1 := mul_lt_mul_of_pos_left hx.2.2 (lt_of_le_of_ne hs (Ne.symm hs0))
                  have h2 := mul_le_mul_of_nonneg_left hy.2.2.le ht
                  linarith
            _ = H := by nlinarith
      have hg_real : ∀ x : ℝ, a < x → x < b_hi → g (x : ℂ) = (sw.S_conn n hn b x : ℂ) := by
        intro x hx1 hx2
        have hmemK : (x : ℂ) ∈ {v : ℂ | a ≤ v.re ∧ v.re ≤ b_hi ∧ |v.im| ≤ H} := by
          refine ⟨by simpa using hx1.le, by simpa using hx2.le, by simpa using hH.le⟩
        exact tendsto_nhds_unique (hg_tend (x : ℂ) hmemK)
          ((sw.M_approx_deriv_tendsto n hn b x (lt_trans ha hx1)).comp hφ_mono.tendsto_atTop)
      have hg'_real : ∀ x : ℝ, a < x → x < b_hi → g' (x : ℂ) = (sw.S_conn n hn b x : ℂ) := by
        intro x hx1 hx2
        have hmemK : (x : ℂ) ∈ {v : ℂ | a ≤ v.re ∧ v.re ≤ b_hi ∧ |v.im| ≤ H} := by
          refine ⟨by simpa using hx1.le, by simpa using hx2.le, by simpa using hH.le⟩
        exact tendsto_nhds_unique (hg'_tend (x : ℂ) hmemK)
          ((sw.M_approx_deriv_tendsto n hn b x (lt_trans ha hx1)).comp
            (hψ_mono.comp hθ_mono).tendsto_atTop)
      -- Identity theorem on connected open `V`: `g = g'` on `V`
      set x₀ : ℝ := (a + b_hi) / 2
      have hx₀_mem : (x₀ : ℂ) ∈ V := by
        refine ⟨by simp [x₀]; linarith, by simp [x₀]; linarith, by simp [hH]⟩
      have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (x₀ : ℂ), g z = g' z := by
        rw [Filter.frequently_iff]
        intro U_nhds hU_nhds
        obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU_nhds
        set t : ℝ := x₀ + min (r / 2) ((b_hi - a) / 4)
        have hstep_pos : 0 < min (r / 2) ((b_hi - a) / 4) := lt_min (half_pos hr) (by linarith)
        have ht1 : a < t := by dsimp [t, x₀]; linarith
        have ht2 : t < b_hi := by
          have : min (r / 2) ((b_hi - a) / 4) ≤ (b_hi - a) / 4 := min_le_right _ _
          dsimp [t, x₀]; linarith
        have ht_ne : (t : ℂ) ≠ (x₀ : ℂ) := by
          intro heq
          have := congrArg Complex.re heq
          simp [t] at this; linarith
        have ht_mem : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) r ∩ ({(x₀ : ℂ)} : Set ℂ)ᶜ := by
          refine ⟨?_, ht_ne⟩
          rw [Metric.mem_ball, dist_eq_norm,
            show (t : ℂ) - (x₀ : ℂ) = ((min (r / 2) ((b_hi - a) / 4) : ℝ) : ℂ) by
              dsimp [t]; push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hstep_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
        exact ⟨(t : ℂ), hsub ht_mem, by rw [hg_real t ht1 ht2, hg'_real t ht1 ht2]⟩
      have heq_V : Set.EqOn g g' V :=
        AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
          (hg_diff.analyticOnNhd hV_open) (hg'_diff.analyticOnNhd hV_open)
          hV_conv.isPreconnected hx₀_mem hfreq
      have hgu_eq : g' u = g u := (heq_V ⟨hu1, hu2, hu3⟩).symm
      have hlim_u := hg'_tend u ⟨hu1.le, hu2.le, hu3.le⟩
      rw [hgu_eq] at hlim_u
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_u ε₀ hε₀
      linarith [hψ_far (θ N), hN N le_rfl]
    refine ⟨?_, ?_, ?_⟩
    · -- DifferentiableOn ℂ S_ext rightHalfPlane
      intro u hu
      set a : ℝ := u.re / 2
      set b_hi : ℝ := u.re + 1
      set H : ℝ := |u.im| + 1
      have ha : 0 < a := half_pos hu
      have hu_re : 0 < u.re := hu
      have hab : a < b_hi := by dsimp [a, b_hi]; linarith
      have hH : 0 < H := by positivity
      obtain ⟨g, hg_diff, hg_lim⟩ := hbox_lim a b_hi H ha hab hH
      let V : Set ℂ := {v : ℂ | a < v.re ∧ v.re < b_hi ∧ |v.im| < H}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
      have huV : u ∈ V := ⟨by dsimp [a]; linarith, by dsimp [b_hi]; linarith, by dsimp [H]; linarith⟩
      have hcongr : S_ext =ᶠ[𝓝 u] g := by
        filter_upwards [hV_open.mem_nhds huV] with v hv
        exact (hg_lim v hv.1 hv.2.1 hv.2.2).limUnder_eq
      exact ((hg_diff.differentiableAt (hV_open.mem_nhds huV)).congr_of_eventuallyEq hcongr).differentiableWithinAt
    · -- Agrees with `S_conn` on real `u > 0`
      intro u hu
      exact (sw.M_approx_deriv_tendsto n hn b u hu).limUnder_eq
    · -- Uniform box bound
      intro a b_hi H ha hab hH B hB_unif u hu1 hu2 hu3
      obtain ⟨g, _, hg_lim⟩ := hbox_lim (a / 2) (b_hi + 1) (H + 1) (half_pos ha) (by linarith) (by linarith)
      have hlim := hg_lim u (by linarith) (by linarith) (by linarith)
      have hSeq : S_ext u = g u := hlim.limUnder_eq
      rw [hSeq]
      exact le_of_tendsto' ((continuous_norm.tendsto (g u)).comp hlim)
        (fun j => hB_unif j u (by linarith) (by linarith) (by linarith))
  -- Helper: any compact `K ⊆ rightHalfPlane` lies in a compact box `{a ≤ Re u ≤ b_hi ∧ |Im u| ≤ H}`
  have hcomp_box : ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
      ∃ a b_hi H : ℝ, 0 < a ∧ a < b_hi ∧ 0 < H ∧
        ∀ u ∈ K, a ≤ u.re ∧ u.re ≤ b_hi ∧ |u.im| ≤ H := by
    intro K hK_comp hK_sub
    by_cases hKe : K = ∅
    · exact ⟨1, 2, 1, one_pos, by norm_num, one_pos, fun u hu => False.elim (by rwa [hKe] at hu)⟩
    · have hKne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hKe
      obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
        hK_comp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
        hK_comp.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      obtain ⟨u_im, hu_im_mem, hu_im⟩ :=
        hK_comp.exists_isMaxOn hKne (continuous_abs.comp Complex.continuous_im).continuousOn
      refine ⟨u_min.re, u_max.re + 1, |u_im.im| + 1, hK_sub hu_min_mem,
        by
          have h1 : u_min.re ≤ u_max.re := hu_min hu_max_mem
          linarith,
        by positivity, fun u hu =>
        ⟨hu_min hu,
         by have h1 : u.re ≤ u_max.re := hu_max hu; linarith,
         by have h1 : |u.im| ≤ |u_im.im| := hu_im hu; linarith⟩⟩
  -- Uniqueness of analytic continuation on `rightHalfPlane`
  have huniq : ∀ (b : Fin n → sw.TestFun) (S₁ S₂ : ℂ → ℂ),
      DifferentiableOn ℂ S₁ rightHalfPlane → DifferentiableOn ℂ S₂ rightHalfPlane →
      (∀ u : ℝ, 0 < u → S₁ (u : ℂ) = (sw.S_conn n hn b u : ℂ)) →
      (∀ u : ℝ, 0 < u → S₂ (u : ℂ) = (sw.S_conn n hn b u : ℂ)) →
      Set.EqOn S₁ S₂ rightHalfPlane := by
    intro b S₁ S₂ h1 h2 hr1 hr2
    have hopen : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
    have hconv : Convex ℝ rightHalfPlane := fun x hx y hy s t hs ht hst => by
      show 0 < (s • x + t • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hx_re : 0 < x.re := hx
      have hy_re : 0 < y.re := hy
      by_cases hs0 : s = 0
      · subst hs0; have ht1 : t = 1 := by linarith
        rw [ht1]; linarith
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        nlinarith
    have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), S₁ z = S₂ z := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
      set t : ℝ := 1 + min (r / 2) (1 / 2)
      have ht_pos : 0 < t := by dsimp [t]; linarith [lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 2)]
      have ht_ne : (t : ℂ) ≠ (1 : ℂ) := by
        intro heq
        have := congrArg Complex.re heq
        simp [t] at this
        linarith [lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 2)]
      have ht_mem : (t : ℂ) ∈ Metric.ball (1 : ℂ) r ∩ ({(1 : ℂ)} : Set ℂ)ᶜ := by
        refine ⟨?_, ht_ne⟩
        rw [Metric.mem_ball, dist_eq_norm, show (t : ℂ) - 1 = ((min (r / 2) (1 / 2) : ℝ) : ℂ) by
          dsimp [t]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_min (half_pos hr) (by norm_num))]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      exact ⟨(t : ℂ), hsub ht_mem, by rw [hr1 t ht_pos, hr2 t ht_pos]⟩
    exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (h1.analyticOnNhd hopen) (h2.analyticOnNhd hopen)
      hconv.isPreconnected (by show (0 : ℝ) < (1 : ℂ).re; simp) hfreq
  refine ⟨fun b => ?_, fun K hK_comp hK_sub => ?_⟩
  · obtain ⟨hdiff, hreal, hbd⟩ := hexists_unique b
    refine ⟨_, hdiff, hreal, fun K hK_comp hK_sub => ?_⟩
    obtain ⟨a, b_hi, H, ha, hab, hH, hboxK⟩ := hcomp_box K hK_comp hK_sub
    obtain ⟨B, hB, hbu⟩ := hunif_box (a / 2) (b_hi + 1) (H + 1) (half_pos ha) (by linarith) (by linarith)
    refine ⟨B, hB, fun u hu => ?_⟩
    have h1 := hboxK u hu
    exact hbd a b_hi H ha hab hH B (fun j v h1' h2' h3' => (hbu b j).2 v h1' h2' h3') u h1.1 h1.2.1 h1.2.2
  · obtain ⟨a, b_hi, H, ha, hab, hH, hboxK⟩ := hcomp_box K hK_comp hK_sub
    obtain ⟨B, hB, hbu⟩ := hunif_box (a / 2) (b_hi + 1) (H + 1) (half_pos ha) (by linarith) (by linarith)
    refine ⟨B, hB, fun b S_ext hS_diff hS_real u hu => ?_⟩
    obtain ⟨hdiff0, hreal0, hbd0⟩ := hexists_unique b
    have heq := huniq b S_ext _ hS_diff hdiff0 hS_real hreal0 (hK_sub hu)
    rw [heq]
    have h1 := hboxK u hu
    exact hbd0 a b_hi H ha hab hH B (fun j v h1' h2' h3' => (hbu b j).2 v h1' h2' h3') u h1.1 h1.2.1 h1.2.2

end ContinuumAnalyticMass
