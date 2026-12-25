-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContinuumAnalyticMass.Defs.Core
public import ContinuumAnalyticMass.Proofs.ComplexPairCont

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

/-!
# Lemma 4.1 (`ana:recip`): Uniform Real-Parameter Continuation of `1 / g_u(z)`

Given a uniform local spectral gap `σ(M^{(u)}) ∩ (m(u), m(u) + 3 κ) = ∅` on `I' = [u₀ - δ₁, u₀ + δ₁]`,
proves that (after shrinking `δ₁ > 0` if necessary) there exist a connected open domain `D ⊆ ℂ`
containing `[0, m(u₀)]` and a constant `M₁ < ∞` such that for every real `u ∈ I'`, `1 / g_u(z)`
extends analytically to `F_u : D → ℂ` with `‖F_u z‖ ≤ M₁` on `D`, `F_u(m(u)) = 0`, and
`deriv F_u (m(u)) = -1 / Z_f(u) ≠ 0`.
-/

namespace ContinuumAnalyticMass

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

/-! ### Part 1: Bilateral Geometric Series and Stieltjes Representation -/

/-- Equivalence splitting `ℤ` into nonnegative integers `ℕ` and negative integers `Int.negSucc k`. -/
private def intEquivNatSum : ℤ ≃ ℕ ⊕ ℕ where
  toFun
    | Int.ofNat k => Sum.inl k
    | Int.negSucc k => Sum.inr k
  invFun
    | Sum.inl k => Int.ofNat k
    | Sum.inr k => Int.negSucc k
  left_inv n := by cases n <;> rfl
  right_inv s := by cases s <;> rfl

private lemma summable_int_split {α : Type*} [NormedAddCommGroup α] [CompleteSpace α] {f : ℤ → α}
    (h1 : Summable (fun k : ℕ => f (k : ℤ))) (h2 : Summable (fun k : ℕ => f (Int.negSucc k))) :
    Summable f := by
  have hf1 : Summable (fun n : ℤ => if 0 ≤ n then f n else 0) := by
    rw [← (Function.Injective.summable_iff (g := Int.ofNat) (fun _ _ h => Int.ofNat.inj h) ?_)]
    · exact h1.congr fun k => by simp [Function.comp_def]
    · intro n hn; rcases n with k | k
      · exact False.elim (hn ⟨k, rfl⟩)
      · exact if_neg (by omega)
  have hf2 : Summable (fun n : ℤ => if n < 0 then f n else 0) := by
    rw [← (Function.Injective.summable_iff (g := Int.negSucc) (fun _ _ h => Int.negSucc.inj h) ?_)]
    · exact h2.congr fun k => by simp [Function.comp_def]
    · intro n hn; rcases n with k | k
      · exact if_neg (Int.not_lt.mpr (Int.ofNat_nonneg k))
      · exact False.elim (hn ⟨k, rfl⟩)
  refine (hf1.add hf2).congr fun n => ?_
  by_cases hn : 0 ≤ n
  · simp [hn, not_lt.mpr hn]
  · simp [hn, lt_of_not_ge hn]

private lemma tsum_int_split {α : Type*} [NormedAddCommGroup α] [CompleteSpace α] {f : ℤ → α}
    (h1 : Summable (fun k : ℕ => f (k : ℤ))) (h2 : Summable (fun k : ℕ => f (Int.negSucc k))) :
    (∑' n : ℤ, f n) = (∑' k : ℕ, f (k : ℤ)) + ∑' k : ℕ, f (Int.negSucc k) := by
  let f1 : ℤ → α := fun n => if 0 ≤ n then f n else 0
  let f2 : ℤ → α := fun n => if n < 0 then f n else 0
  have hf1 : Summable f1 := by
    rw [← (Function.Injective.summable_iff (g := Int.ofNat) (fun _ _ h => Int.ofNat.inj h) ?_)]
    · exact h1.congr fun k => by simp [f1, Function.comp_def]
    · intro n hn; rcases n with k | k
      · exact False.elim (hn ⟨k, rfl⟩)
      · exact if_neg (by omega)
  have hf2 : Summable f2 := by
    rw [← (Function.Injective.summable_iff (g := Int.negSucc) (fun _ _ h => Int.negSucc.inj h) ?_)]
    · exact h2.congr fun k => by simp [f2, Function.comp_def]
    · intro n hn; rcases n with k | k
      · exact if_neg (Int.not_lt.mpr (Int.ofNat_nonneg k))
      · exact False.elim (hn ⟨k, rfl⟩)
  have hfeq : f = fun n => f1 n + f2 n := by
    ext n; dsimp [f1, f2]; by_cases hn : 0 ≤ n
    · simp [hn, not_lt.mpr hn]
    · simp [hn, lt_of_not_ge hn]
  have hs1 : (∑' n : ℤ, f1 n) = ∑' k : ℕ, f (k : ℤ) := by
    have h1' : HasSum (f1 ∘ Int.ofNat) (∑' k : ℕ, f (k : ℤ)) :=
      h1.hasSum.congr_fun (fun k => by simp [f1, Function.comp_def])
    have h1_z : HasSum f1 (∑' k : ℕ, f (k : ℤ)) :=
      (Function.Injective.hasSum_iff (fun _ _ h => Int.ofNat.inj h) (fun n hn => by
        rcases n with k | k
        · exact False.elim (hn ⟨k, rfl⟩)
        · exact if_neg (by omega))).mp h1'
    exact h1_z.tsum_eq
  have hs2 : (∑' n : ℤ, f2 n) = ∑' k : ℕ, f (Int.negSucc k) := by
    have h2' : HasSum (f2 ∘ Int.negSucc) (∑' k : ℕ, f (Int.negSucc k)) :=
      h2.hasSum.congr_fun (fun k => by simp [f2, Function.comp_def])
    have h2_z : HasSum f2 (∑' k : ℕ, f (Int.negSucc k)) :=
      (Function.Injective.hasSum_iff (fun _ _ h => Int.negSucc.inj h) (fun n hn => by
        rcases n with k | k
        · exact if_neg (Int.not_lt.mpr (Int.ofNat_nonneg k))
        · exact False.elim (hn ⟨k, rfl⟩))).mp h2'
    exact h2_z.tsum_eq
  conv_lhs => rw [hfeq]
  rw [Summable.tsum_add hf1 hf2, hs1, hs2]

/-- Elementary geometric series identity for `|Re z| < E`:
`∑'_{n : ℤ} exp(-|n| E + n z) = sinh E / (cosh E - cosh z)`. -/
lemma tsum_exp_abs_neg_mul_add_eq_stieltjes {E : ℝ} {z : ℂ} (hE : |z.re| < E) :
    (∑' n : ℤ, Complex.exp (-(|n| : ℝ) * (E : ℂ) + (n : ℂ) * z)) =
      (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - Complex.cosh z) := by
  have hE_pos : 0 < E := lt_of_le_of_lt (abs_nonneg _) hE
  have hre_sub : (-(E : ℂ) + z).re < 0 := by
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    linarith [(abs_lt.mp hE).2]
  have hre_add : (-(E : ℂ) - z).re < 0 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    linarith [(abs_lt.mp hE).1]
  set r₁ : ℂ := Complex.exp (-(E : ℂ) + z)
  set r₂ : ℂ := Complex.exp (-(E : ℂ) - z)
  have hr₁ : ‖r₁‖ < 1 := by dsimp [r₁]; rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hre_sub
  have hr₂ : ‖r₂‖ < 1 := by dsimp [r₂]; rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hre_add
  have hs1 : Summable (fun k : ℕ => r₁ ^ k) := summable_geometric_of_norm_lt_one hr₁
  have hs2 : Summable (fun k : ℕ => r₂ ^ k) := summable_geometric_of_norm_lt_one hr₂
  have hs2_succ : Summable (fun k : ℕ => r₂ ^ (k + 1)) :=
    hs2.comp_injective (add_left_injective 1)
  have hpos_eq : ∀ k : ℕ, Complex.exp (-(|(k : ℤ)| : ℝ) * (E : ℂ) + ((k : ℤ) : ℂ) * z) = r₁ ^ k := by
    intro k; dsimp [r₁]; rw [← Complex.exp_natCast_mul]
    congr 1
    have h1 : (|(k : ℤ)| : ℝ) = (k : ℝ) := by simp
    rw [h1]; push_cast; ring
  have hneg_eq : ∀ k : ℕ,
      Complex.exp (-(|Int.negSucc k| : ℝ) * (E : ℂ) + ((Int.negSucc k : ℤ) : ℂ) * z) = r₂ ^ (k + 1) := by
    intro k; dsimp [r₂]; rw [← Complex.exp_natCast_mul]
    congr 1
    have h1 : (|Int.negSucc k| : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      have : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [this]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    have h2 : ((Int.negSucc k : ℤ) : ℂ) = -((k + 1 : ℕ) : ℂ) := by
      have : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [this]; push_cast; rfl
    rw [h1, h2]; push_cast; ring
  have hsum_int : (∑' n : ℤ, Complex.exp (-(|n| : ℝ) * (E : ℂ) + (n : ℂ) * z)) =
      (∑' k : ℕ, r₁ ^ k) + ∑' k : ℕ, r₂ ^ (k + 1) := by
    have h1 : Summable (fun k : ℕ => Complex.exp (-(|(k : ℤ)| : ℝ) * (E : ℂ) + ((k : ℤ) : ℂ) * z)) := by
      simpa only [hpos_eq] using hs1
    have h2 : Summable (fun k : ℕ =>
        Complex.exp (-(|Int.negSucc k| : ℝ) * (E : ℂ) + ((Int.negSucc k : ℤ) : ℂ) * z)) := by
      simpa only [hneg_eq] using hs2_succ
    rw [tsum_int_split h1 h2]
    simp_rw [hpos_eq, hneg_eq]
  rw [hsum_int, tsum_geometric_of_norm_lt_one hr₁]
  have hsum2 : (∑' k : ℕ, r₂ ^ (k + 1)) = r₂ * (1 - r₂)⁻¹ := by
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_norm_lt_one hr₂]
  rw [hsum2]
  have h1mr₁ : 1 - r₁ ≠ 0 := by
    intro h0
    have hnr : ‖r₁‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  have h1mr₂ : 1 - r₂ ≠ 0 := by
    intro h0
    have hnr : ‖r₂‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  have hden_id : (1 - r₁) * (1 - r₂) = 2 * Complex.exp (-(E : ℂ)) * ((Real.cosh E : ℂ) - Complex.cosh z) := by
    dsimp [r₁, r₂]
    rw [Complex.ofReal_cosh, Complex.cosh, Complex.cosh]
    have h1 : Complex.exp (-(E : ℂ) + z) = Complex.exp (-(E : ℂ)) * Complex.exp z := Complex.exp_add _ _
    have h2 : Complex.exp (-(E : ℂ) - z) = Complex.exp (-(E : ℂ)) * Complex.exp (-z) := by
      rw [sub_eq_add_neg, Complex.exp_add]
    have h3 : Complex.exp (-(E : ℂ)) * Complex.exp (E : ℂ) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h4 : Complex.exp z * Complex.exp (-z) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h1, h2]
    linear_combination -h3 + (Complex.exp (-(E : ℂ))) ^ 2 * h4
  have hnum_id : (1 - r₁ * r₂) = 2 * Complex.exp (-(E : ℂ)) * (Real.sinh E : ℂ) := by
    dsimp [r₁, r₂]
    rw [← Complex.exp_add, show (-(E : ℂ) + z) + (-(E : ℂ) - z) = -(E : ℂ) + -(E : ℂ) by ring,
      Complex.exp_add, Complex.ofReal_sinh, Complex.sinh]
    have h3 : Complex.exp (-(E : ℂ)) * Complex.exp (E : ℂ) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination -h3
  have hlhs : (1 - r₁)⁻¹ + r₂ * (1 - r₂)⁻¹ = (1 - r₁ * r₂) / ((1 - r₁) * (1 - r₂)) := by
    field_simp [h1mr₁, h1mr₂]; ring
  rw [hlhs, hnum_id, hden_id]
  have h2e : (2 : ℂ) * Complex.exp (-(E : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rw [mul_div_mul_left _ _ h2e]

/-- Bilateral series `stieltjesSeries` equals `spectralStieltjes (σ_u u) (cosh z)` for `|Re z| < m u`. -/
lemma stieltjesSeries_eq_spectralStieltjes {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (ts : TimeSliceInputs F sw m) {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : |z.re| < m u) :
    stieltjesSeries (fun n => (timeSliceCorr ts u n : ℂ)) z =
      spectralStieltjes (ts.σ_u u) (Complex.cosh z) := by
  haveI : IsFiniteMeasure (ts.σ_u u) := ts.σ_u_finite u hu
  have hsupp : ∀ᵐ E ∂(ts.σ_u u), m u ≤ E := by
    rw [ae_iff]
    have heq : {E : ℝ | ¬ m u ≤ E} = Set.Iio (m u) := by ext E; simp
    rw [heq]; exact ts.σ_u_support u hu
  let f : ℤ → ℝ → ℂ := fun n E => Complex.exp (-(|n| : ℝ) * (E : ℂ) + (n : ℂ) * z)
  have hterm : ∀ n : ℤ, (timeSliceCorr ts u n : ℂ) * Complex.exp ((n : ℂ) * z) =
      ∫ E : ℝ, f n E ∂(ts.σ_u u) := by
    intro n
    have hint_n : Integrable (fun E : ℝ => Real.exp (-(|n| : ℝ) * E)) (ts.σ_u u) := by
      refine (integrable_const (Real.exp (-(|n| : ℝ) * m u))).mono' (by fun_prop) ?_
      filter_upwards [hsupp] with E hE
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (n : ℝ)])
    unfold timeSliceCorr pairCorr
    rw [ts.σ_u_repr u hu n]
    have hcomp := (Complex.ofRealCLM.integral_comp_comm hint_n).symm
    change (Complex.ofRealCLM (∫ E : ℝ, Real.exp (-(|n| : ℝ) * E) ∂(ts.σ_u u))) *
      Complex.exp ((n : ℂ) * z) = _
    rw [hcomp, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
    dsimp [f]
    change (Real.exp (-(|n| : ℝ) * E) : ℂ) * Complex.exp ((n : ℂ) * z) = _
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  unfold stieltjesSeries spectralStieltjes
  simp_rw [hterm]
  -- Swap `∑'_{n : ℤ}` and `∫ E ∂(ts.σ_u u)` via `integral_tsum`
  have hgap : 0 < m u - |z.re| := sub_pos.mpr hz
  have hbound : ∀ n : ℤ, ∀ᵐ E ∂(ts.σ_u u), ‖f n E‖ ≤ Real.exp (-(|n| : ℝ) * (m u - |z.re|)) := by
    intro n
    filter_upwards [hsupp] with E hE
    dsimp [f]
    rw [Complex.norm_exp]
    have hre : (-(|n| : ℝ) * (E : ℂ) + (n : ℂ) * z).re = -(|n| : ℝ) * E + (n : ℝ) * z.re := by
      simp
    rw [hre]
    apply Real.exp_le_exp.mpr
    have h1 : (n : ℝ) * z.re ≤ (|n| : ℝ) * |z.re| := by
      calc (n : ℝ) * z.re ≤ |(n : ℝ) * z.re| := le_abs_self _
        _ = |(n : ℝ)| * |z.re| := abs_mul _ _
        _ = (|n| : ℝ) * |z.re| := by simp
    nlinarith [abs_nonneg (n : ℝ)]
  have hmeas : ∀ n : ℤ, AEStronglyMeasurable (f n) (ts.σ_u u) := fun n =>
    (by fun_prop : Continuous (f n)).aestronglyMeasurable
  have hnorm_sum : (∑' n : ℤ, ∫⁻ E : ℝ, ‖f n E‖ₑ ∂(ts.σ_u u)) ≠ ⊤ := by
    have hle : ∀ n : ℤ, ∫⁻ E : ℝ, ‖f n E‖ₑ ∂(ts.σ_u u) ≤
        ENNReal.ofReal (Real.exp (-(|n| : ℝ) * (m u - |z.re|))) * (ts.σ_u u Set.univ) := by
      intro n
      calc ∫⁻ E : ℝ, ‖f n E‖ₑ ∂(ts.σ_u u)
          ≤ ∫⁻ _E : ℝ, ENNReal.ofReal (Real.exp (-(|n| : ℝ) * (m u - |z.re|))) ∂(ts.σ_u u) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hbound n] with E hE
            have heq_e : ‖f n E‖ₑ = ENNReal.ofReal ‖f n E‖ := by
              rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
            rw [heq_e]
            exact ENNReal.ofReal_le_ofReal hE
        _ = ENNReal.ofReal (Real.exp (-(|n| : ℝ) * (m u - |z.re|))) * (ts.σ_u u Set.univ) :=
            lintegral_const _
    have hgeom : Summable (fun n : ℤ => Real.exp (-(|n| : ℝ) * (m u - |z.re|))) := by
      have hr : Real.exp (-(m u - |z.re|)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h1 : Summable (fun k : ℕ => Real.exp (-(|(k : ℤ)| : ℝ) * (m u - |z.re|))) := by
        have := summable_geometric_of_lt_one (Real.exp_pos _).le hr
        refine this.congr fun k => ?_
        rw [← Real.exp_nat_mul]; congr 1; simp; ring
      have h2 : Summable (fun k : ℕ => Real.exp (-(|Int.negSucc k| : ℝ) * (m u - |z.re|))) := by
        have := (summable_geometric_of_lt_one (Real.exp_pos _).le hr).comp_injective (add_left_injective 1)
        refine this.congr fun k => ?_
        rw [Function.comp_apply, ← Real.exp_nat_mul]; congr 1
        have hns : (|Int.negSucc k| : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          have : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
          rw [this]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
        rw [hns]; push_cast; ring
      exact summable_int_split h1 h2
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hgeom]
    exact ENNReal.ofReal_ne_top
  rw [← integral_tsum hmeas hnorm_sum]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with E hE
  exact tsum_exp_abs_neg_mul_add_eq_stieltjes (lt_of_lt_of_le hz hE)

/-! ### Part 2: Continuity of Lightest-Particle Weight `Z_f(u)` via Weierstrass Approximation -/

/-- Continuity of the lightest-particle atom `Z_f(u) = (σ_u u {m u}).toReal` at `u₀` under a
uniform local spectral gap `(m(u), m(u) + 3 κ)` and convergence `k_u(n) → k_{u₀}(n)`. -/
lemma atom_weight_tendsto {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (hm_pos : ∀ u : ℝ, 0 < u → 0 < m u)
    (ts : TimeSliceInputs F sw m)
    {u₀ δ₁ κ : ℝ} (hu₀ : 0 < u₀) (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < u₀) (hκ : 0 < κ)
    (hm_close : ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁), |m u - m u₀| ≤ κ / 2)
    (hgap : ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
      ts.σ_u u (Set.Ioo (m u) (m u + 3 * κ)) = 0)
    (hk_tend : ∀ n : ℕ, Tendsto (fun u : ℝ => timeSliceCorr ts u (n : ℕ))
      (𝓝 u₀) (nhds (timeSliceCorr ts u₀ (n : ℕ)))) :
    Tendsto (fun u : ℝ => (ts.σ_u u {m u}).toReal) (𝓝 u₀) (nhds (ts.σ_u u₀ {m u₀}).toReal) := by
  set s₁ : ℝ := Real.exp (-(m u₀ + 2 * κ))
  set s₂ : ℝ := Real.exp (-(m u₀ + κ))
  have hs₁₂ : s₁ < s₂ := Real.exp_lt_exp.mpr (by linarith)
  have hs_diff : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  let φ : ℝ → ℝ := fun s => min 1 (max 0 ((s - s₁) / (s₂ - s₁)))
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_one : ∀ s : ℝ, s₂ ≤ s → φ s = 1 := fun s hs => by
    dsimp [φ]
    have hge : 1 ≤ (s - s₁) / (s₂ - s₁) := (one_le_div hs_diff).mpr (by linarith)
    rw [max_eq_right (by linarith), min_eq_left hge]
  have hφ_zero : ∀ s : ℝ, s ≤ s₁ → φ s = 0 := fun s hs => by
    dsimp [φ]
    have hle : (s - s₁) / (s₂ - s₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs_diff.le
    rw [max_eq_left hle, min_eq_right (by norm_num)]
  have hφ_int : ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
      (∫ E : ℝ, φ (Real.exp (-E)) ∂(ts.σ_u u)) = (ts.σ_u u {m u}).toReal := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    haveI : IsFiniteMeasure (ts.σ_u u) := ts.σ_u_finite u hu_pos
    have hsupp : ∀ᵐ E ∂(ts.σ_u u), m u ≤ E := by
      rw [ae_iff]
      have heq : {E : ℝ | ¬ m u ≤ E} = Set.Iio (m u) := by ext E; simp
      rw [heq]; exact ts.σ_u_support u hu_pos
    have hnogap : ∀ᵐ E ∂(ts.σ_u u), ¬ (m u < E ∧ E < m u + 3 * κ) := by
      rw [ae_iff]
      have heq : {E : ℝ | ¬ ¬ (m u < E ∧ E < m u + 3 * κ)} = Set.Ioo (m u) (m u + 3 * κ) := by
        ext E; simp [Set.mem_Ioo]
      rw [heq]; exact hgap u hu
    have hae : ∀ᵐ E ∂(ts.σ_u u),
        φ (Real.exp (-E)) = Set.indicator {m u} (fun _ => (1 : ℝ)) E := by
      filter_upwards [hsupp, hnogap] with E hE1 hE2
      have hclose := abs_le.mp (hm_close u hu)
      rcases eq_or_lt_of_le hE1 with rfl | hgt
      · simp only [Set.indicator_of_mem (Set.mem_singleton _)]
        apply hφ_one
        exact Real.exp_le_exp.mpr (by linarith)
      · have hge3 : m u + 3 * κ ≤ E := by
          by_contra hlt; push Not at hlt; exact hE2 ⟨hgt, hlt⟩
        simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hgt.ne')]
        apply hφ_zero
        exact Real.exp_le_exp.mpr (by linarith)
    rw [integral_congr_ae hae, integral_indicator (measurableSet_singleton (m u)),
      MeasureTheory.integral_singleton, Measure.real_def, smul_eq_mul, mul_one]
  have hk0_eq : ∀ u : ℝ, 0 < u → timeSliceCorr ts u 0 = (ts.σ_u u Set.univ).toReal := by
    intro u hu_pos
    haveI : IsFiniteMeasure (ts.σ_u u) := ts.σ_u_finite u hu_pos
    unfold timeSliceCorr pairCorr
    rw [ts.σ_u_repr u hu_pos 0]
    simp [Measure.real_def]
  have hk0_bdd : ∀ᶠ u : ℝ in 𝓝 u₀, (ts.σ_u u Set.univ).toReal ≤ timeSliceCorr ts u₀ 0 + 1 := by
    have h1 := Metric.tendsto_nhds.mp (hk_tend 0) 1 one_pos
    filter_upwards [h1, Ioo_mem_nhds (by linarith : u₀ - δ₁ < u₀) (by linarith : u₀ < u₀ + δ₁)] with u hu_cl hu_I
    have hu_pos : 0 < u := by linarith [hu_I.1]
    rw [Real.dist_eq] at hu_cl
    have hle := (abs_lt.mp hu_cl).2
    have h0 : timeSliceCorr ts u ((0 : ℕ) : ℤ) = timeSliceCorr ts u 0 := rfl
    have h0' : timeSliceCorr ts u₀ ((0 : ℕ) : ℤ) = timeSliceCorr ts u₀ 0 := rfl
    rw [h0, h0', hk0_eq u hu_pos] at hle
    linarith
  set C₀ : ℝ := max (timeSliceCorr ts u₀ 0 + 1) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (3 * C₀)
  have hη : 0 < η := div_pos hε (by positivity)
  let φ_cm : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x => φ x.1, hφ_cont.comp continuous_subtype_val⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (a := (0 : ℝ)) (b := 1) φ_cm η hη
  have hP_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ s - P.eval s| < η := by
    intro s hs
    have h1 := (ContinuousMap.norm_lt_iff _ hη).mp hP ⟨s, hs⟩
    simpa [φ_cm, Real.norm_eq_abs, abs_sub_comm] using h1
  have hP_int : ∀ u : ℝ, 0 < u →
      (∫ E : ℝ, P.eval (Real.exp (-E)) ∂(ts.σ_u u)) =
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * timeSliceCorr ts u (j : ℕ) := by
    intro u hu_pos
    haveI : IsFiniteMeasure (ts.σ_u u) := ts.σ_u_finite u hu_pos
    have hsupp : ∀ᵐ E ∂(ts.σ_u u), m u ≤ E := by
      rw [ae_iff]
      have heq : {E : ℝ | ¬ m u ≤ E} = Set.Iio (m u) := by ext E; simp
      rw [heq]; exact ts.σ_u_support u hu_pos
    have heval : ∀ E : ℝ, P.eval (Real.exp (-E)) =
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * Real.exp (-((|(j : ℤ)| : ℝ)) * E) := by
      intro E
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_nat_mul]; congr 2; simp
    simp_rw [heval]
    have hint_j : ∀ j : ℕ, Integrable (fun E : ℝ => P.coeff j * Real.exp (-((|(j : ℤ)| : ℝ)) * E)) (ts.σ_u u) := by
      intro j
      refine (integrable_const (|P.coeff j| * Real.exp (-((|(j : ℤ)| : ℝ)) * m u))).mono'
        (by fun_prop) ?_
      filter_upwards [hsupp] with E hE
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hj_nn : (0 : ℝ) ≤ (|(j : ℤ)| : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
    have hsum_int : ∀ S : Finset ℕ,
        (∫ E : ℝ, (∑ j ∈ S, P.coeff j * Real.exp (-((|(j : ℤ)| : ℝ)) * E)) ∂(ts.σ_u u)) =
          ∑ j ∈ S, ∫ E : ℝ, P.coeff j * Real.exp (-((|(j : ℤ)| : ℝ)) * E) ∂(ts.σ_u u) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have h1 : Integrable (fun E => ∑ j ∈ s, P.coeff j * Real.exp (-((|(j : ℤ)| : ℝ)) * E)) (ts.σ_u u) := by
          clear ih ha
          induction s using Finset.induction with
          | empty => simp
          | insert b t hbt iht =>
            simp_rw [Finset.sum_insert hbt]
            exact (hint_j b).add iht
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hint_j a) h1, ih]
    rw [hsum_int]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold timeSliceCorr pairCorr
    rw [integral_const_mul, ts.σ_u_repr u hu_pos (j : ℕ)]
  have hP_tend : Tendsto (fun u : ℝ =>
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * timeSliceCorr ts u (j : ℕ))
      (𝓝 u₀)
      (nhds (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * timeSliceCorr ts u₀ (j : ℕ))) := by
    have hgen : ∀ S : Finset ℕ, Tendsto (fun u : ℝ => ∑ j ∈ S, P.coeff j * timeSliceCorr ts u (j : ℕ))
        (𝓝 u₀) (nhds (∑ j ∈ S, P.coeff j * timeSliceCorr ts u₀ (j : ℕ))) := by
      intro S
      induction S using Finset.induction with
      | empty => simp [tendsto_const_nhds]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hk_tend a).const_mul (P.coeff a)).add ih
    exact hgen _
  have hP_close := Metric.tendsto_nhds.mp hP_tend (ε / 3) (by positivity)
  have hdiff_int : ∀ v ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
      (ts.σ_u v Set.univ).toReal ≤ C₀ →
      |(ts.σ_u v {m v}).toReal -
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * timeSliceCorr ts v (j : ℕ)| ≤ ε / 3 := by
    intro v hv hvol
    have hv_pos : 0 < v := by linarith [hv.1]
    haveI : IsFiniteMeasure (ts.σ_u v) := ts.σ_u_finite v hv_pos
    have hsupp : ∀ᵐ E ∂(ts.σ_u v), m v ≤ E := by
      rw [ae_iff]
      have heq : {E : ℝ | ¬ m v ≤ E} = Set.Iio (m v) := by ext E; simp
      rw [heq]; exact ts.σ_u_support v hv_pos
    rw [← hφ_int v hv, ← hP_int v hv_pos]
    have hint_φ : Integrable (fun E : ℝ => φ (Real.exp (-E))) (ts.σ_u v) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun E => ?_)
      rw [Real.norm_eq_abs, abs_le]
      dsimp [φ]
      exact ⟨by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 0 ((Real.exp (-E) - s₁) / (s₂ - s₁)))],
        min_le_left _ _⟩
    have hint_P : Integrable (fun E : ℝ => P.eval (Real.exp (-E))) (ts.σ_u v) := by
      have hbd : ∀ E : ℝ, 0 ≤ E → |P.eval (Real.exp (-E))| ≤ 1 + η := fun E hE => by
        have hmem : Real.exp (-E) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
        have h1 := hP_pt (Real.exp (-E)) hmem
        have hφ_bd : |φ (Real.exp (-E))| ≤ 1 := by
          rw [abs_le]; dsimp [φ]
          exact ⟨by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 0 ((Real.exp (-E) - s₁) / (s₂ - s₁)))],
            min_le_left _ _⟩
        have htri := abs_sub_abs_le_abs_sub (P.eval (Real.exp (-E))) (φ (Real.exp (-E)))
        rw [abs_sub_comm] at h1
        linarith
      refine (integrable_const (1 + η)).mono' (by fun_prop) ?_
      filter_upwards [hsupp] with E hE
      rw [Real.norm_eq_abs]
      exact hbd E (le_trans (hm_pos v hv_pos).le hE)
    rw [← integral_sub hint_φ hint_P]
    calc |∫ E : ℝ, (φ (Real.exp (-E)) - P.eval (Real.exp (-E))) ∂(ts.σ_u v)|
        ≤ ∫ E : ℝ, |φ (Real.exp (-E)) - P.eval (Real.exp (-E))| ∂(ts.σ_u v) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun E : ℝ => φ (Real.exp (-E)) - P.eval (Real.exp (-E)))
      _ ≤ ∫ _E : ℝ, η ∂(ts.σ_u v) := by
          refine integral_mono_ae (hint_φ.sub hint_P).abs (integrable_const η) ?_
          filter_upwards [hsupp] with E hE
          have hmem : Real.exp (-E) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hm_pos v hv_pos])⟩
          exact (hP_pt (Real.exp (-E)) hmem).le
      _ = (ts.σ_u v Set.univ).toReal * η := by rw [integral_const, Measure.real_def, smul_eq_mul]
      _ ≤ C₀ * η := mul_le_mul_of_nonneg_right hvol hη.le
      _ = ε / 3 := by dsimp [η]; field_simp [hC₀_pos.ne']
  filter_upwards [hP_close, hk0_bdd,
    Ioo_mem_nhds (by linarith : u₀ - δ₁ < u₀) (by linarith : u₀ < u₀ + δ₁)] with u hPu hk0u huI
  have hu_mem : u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁) := ⟨huI.1.le, huI.2.le⟩
  have hu₀_mem : u₀ ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁) := ⟨by linarith, by linarith⟩
  have h1 := hdiff_int u hu_mem (hk0u.trans (le_max_left _ _))
  have h2 := hdiff_int u₀ hu₀_mem (by rw [← hk0_eq u₀ hu₀]; linarith [le_max_left (timeSliceCorr ts u₀ 0 + 1) 1])
  rw [Real.dist_eq] at hPu ⊢
  set S_u := ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * timeSliceCorr ts u (j : ℕ)
  set S_0 := ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * timeSliceCorr ts u₀ (j : ℕ)
  have h2' : |S_0 - (ts.σ_u u₀ {m u₀}).toReal| ≤ ε / 3 := by rwa [abs_sub_comm]
  have hde : (ts.σ_u u {m u}).toReal - (ts.σ_u u₀ {m u₀}).toReal =
      ((ts.σ_u u {m u}).toReal - S_u) + (S_u - S_0) + (S_0 - (ts.σ_u u₀ {m u₀}).toReal) := by ring
  rw [hde]
  have ht1 := abs_add_le (((ts.σ_u u {m u}).toReal - S_u) + (S_u - S_0)) (S_0 - (ts.σ_u u₀ {m u₀}).toReal)
  have ht2 := abs_add_le ((ts.σ_u u {m u}).toReal - S_u) (S_u - S_0)
  linarith

/-! ### Part 3: Lemma 4.1 (`ana:recip`) — Uniform Continuation of `1 / g_u(z)` on `I'` -/

/-- Uniform bound on `sinh E / (cosh E - a)` for `E ≥ E_min > 0` and `a < cosh E_min`. -/
private lemma sinh_div_cosh_sub_le {E_min a : ℝ} (hE_min : 0 < E_min) (ha : a < Real.cosh E_min) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ E : ℝ, E_min ≤ E →
      Real.sinh E / (Real.cosh E - a) ≤ C' := by
  have hden_min : 0 < Real.cosh E_min - a := sub_pos.mpr ha
  set K : ℝ := max (|a| + 1) (Real.cosh E_min)
  refine ⟨1 + |a| / (Real.cosh E_min - a), by positivity, fun E hE => ?_⟩
  have hcosh_ge : Real.cosh E_min ≤ Real.cosh E :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_pos hE_min, abs_of_pos (lt_of_lt_of_le hE_min hE)]; exact hE)
  have hden_pos : 0 < Real.cosh E - a := by linarith
  have hsinh_le : Real.sinh E ≤ Real.cosh E := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-E)]
  rw [div_le_iff₀ hden_pos]
  calc Real.sinh E ≤ Real.cosh E := hsinh_le
    _ = (Real.cosh E - a) + a := by ring
    _ ≤ (Real.cosh E - a) + |a| := by linarith [le_abs_self a]
    _ ≤ (Real.cosh E - a) + |a| * ((Real.cosh E - a) / (Real.cosh E_min - a)) := by
        have hrat : 1 ≤ (Real.cosh E - a) / (Real.cosh E_min - a) :=
          (one_le_div hden_min).mpr (by linarith)
        nlinarith [abs_nonneg a]
    _ = (1 + |a| / (Real.cosh E_min - a)) * (Real.cosh E - a) := by ring

set_option maxHeartbeats 800000 in
/-- **Lemma 4.1 (`ana:recip`): Uniform real-parameter continuation of `1 / g_u(z)` across `m(u)`.** -/
theorem lemma_4_1_reciprocal_stieltjes {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (hm_pos : ∀ u : ℝ, 0 < u → 0 < m u)
    (ts : TimeSliceInputs F sw m)
    {u₀ δ₁_in κ : ℝ} (hu₀ : 0 < u₀) (hδ₁_in : 0 < δ₁_in) (hδ₁_in_lt : δ₁_in < u₀) (hκ : 0 < κ)
    (hgap_in : ∀ u ∈ Set.Icc (u₀ - δ₁_in) (u₀ + δ₁_in),
      ts.σ_u u (Set.Ioo (m u) (m u + 3 * κ)) = 0) :
    ∃ (δ₁ : ℝ) (D : Set ℂ) (M₁ : ℝ) (F_u : ℝ → ℂ → ℂ),
      0 < δ₁ ∧ δ₁ ≤ δ₁_in ∧
      IsOpen D ∧ IsConnected D ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (m u₀), (t : ℂ) ∈ D) ∧
      0 < M₁ ∧
      ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
        DifferentiableOn ℂ (F_u u) D ∧
        (∀ z ∈ D, ‖F_u u z‖ ≤ M₁) ∧
        (∀ z ∈ D, |z.re| < m u →
          F_u u z = (stieltjesSeries (fun n => (timeSliceCorr ts u n : ℂ)) z)⁻¹) ∧
        (m u : ℂ) ∈ D ∧
        F_u u (m u : ℂ) = 0 ∧
        deriv (F_u u) (m u : ℂ) = -((ts.σ_u u {m u}).toReal : ℂ)⁻¹ := by
  -- 1. Continuity of `m` (Prop 2.4) and `k_u(n)` (Prop 2.3) + atom weight `Z_f(u)` (Part 2)
  have hm_cont := (prop_2_4_mass_continuity hm_pos ts).2.1
  obtain ⟨_, k_ext, _, hk_ext_prop, _⟩ := prop_2_3_complex_pair_and_kn ts
  have hk_tend : ∀ n : ℕ, Tendsto (fun u : ℝ => timeSliceCorr ts u (n : ℕ))
      (𝓝 u₀) (nhds (timeSliceCorr ts u₀ (n : ℕ))) := by
    intro n
    have hcontC : ContinuousAt (k_ext (n : ℕ)) (u₀ : ℂ) :=
      ((hk_ext_prop (n : ℕ)).1.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (0 : ℝ) < (u₀ : ℂ).re by simpa using hu₀))).continuousAt
    have hcomp : ContinuousAt (fun u : ℝ => (k_ext (n : ℕ) (u : ℂ)).re) u₀ :=
      Complex.continuous_re.continuousAt.comp (hcontC.comp Complex.continuous_ofReal.continuousAt)
    have hev : (fun u : ℝ => timeSliceCorr ts u (n : ℕ)) =ᶠ[𝓝 u₀]
        (fun u : ℝ => (k_ext (n : ℕ) (u : ℂ)).re) := by
      filter_upwards [Ioi_mem_nhds hu₀] with u hu
      rw [(hk_ext_prop (n : ℕ)).2 u hu, Complex.ofReal_re]
    have hval : (k_ext (n : ℕ) (u₀ : ℂ)).re = timeSliceCorr ts u₀ (n : ℕ) := by
      rw [(hk_ext_prop (n : ℕ)).2 u₀ hu₀, Complex.ofReal_re]
    rw [← hval]
    exact hcomp.tendsto.congr' hev.symm
  -- Shrink `δ₁_a` so `|m u - m u₀| ≤ min (κ / 2) (m u₀ / 2)`
  have hm_contAt : ContinuousAt m u₀ := hm_cont.continuousAt (Ioi_mem_nhds hu₀)
  obtain ⟨δ_m, hδ_m, hδ_m_bd⟩ := Metric.tendsto_nhds_nhds.mp hm_contAt.tendsto
    (min (κ / 2) (m u₀ / 2)) (lt_min (half_pos hκ) (half_pos (hm_pos u₀ hu₀)))
  set δ₁_a : ℝ := min δ₁_in (δ_m / 2)
  have hδ₁_a : 0 < δ₁_a := lt_min hδ₁_in (half_pos hδ_m)
  have hm_close_a : ∀ u ∈ Set.Icc (u₀ - δ₁_a) (u₀ + δ₁_a),
      |m u - m u₀| ≤ min (κ / 2) (m u₀ / 2) := fun u hu => by
    have hdist : dist u u₀ < δ_m := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ₁_a ≤ δ_m / 2 := min_le_right _ _
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (Real.dist_eq _ _ ▸ hδ_m_bd hdist).le
  have hZ_tend := atom_weight_tendsto hm_pos ts hu₀ hδ₁_a (lt_of_le_of_lt (min_le_left _ _) hδ₁_in_lt)
    hκ (fun u hu => (hm_close_a u hu).trans (min_le_left _ _))
    (fun u hu => hgap_in u ⟨by linarith [hu.1, min_le_left δ₁_in (δ_m / 2)],
      by linarith [hu.2, min_le_left δ₁_in (δ_m / 2)]⟩) hk_tend
  set Z₀ : ℝ := (ts.σ_u u₀ {m u₀}).toReal / 2
  have hZ₀_pos : 0 < Z₀ := half_pos (ts.σ_u_atom_pos u₀ hu₀)
  obtain ⟨δ_Z, hδ_Z, hδ_Z_bd⟩ := Metric.tendsto_nhds_nhds.mp hZ_tend Z₀ hZ₀_pos
  obtain ⟨δ_k, hδ_k, hδ_k_bd⟩ := Metric.tendsto_nhds_nhds.mp (hk_tend 0) 1 one_pos
  set δ₁_b : ℝ := min δ₁_a (min (δ_Z / 2) (δ_k / 2))
  have hδ₁_b : 0 < δ₁_b := lt_min hδ₁_a (lt_min (half_pos hδ_Z) (half_pos hδ_k))
  set C₀ : ℝ := timeSliceCorr ts u₀ 0 + 1
  have hC₀_pos : 0 < C₀ := by
    have h1 := (timeSliceCorr_spectral_bounds ts hu₀).2.1 0
    dsimp [C₀]; linarith
  -- 2. Remainder `R_u(w) = ∫_{E ≥ m u + 3 κ} sinh E / (cosh E - w) dσ_u` on `{Re w < w₀ + η₀ / 2}`
  set w₀ : ℝ := Real.cosh (m u₀)
  have hw₀_gt1 : 1 < w₀ := Real.one_lt_cosh.mpr (hm_pos u₀ hu₀).ne'
  have hw₀_pos : 0 < w₀ := by linarith
  set E_min : ℝ := m u₀ + (5 / 2 : ℝ) * κ
  have hE_min_pos : 0 < E_min := by dsimp [E_min]; linarith [hm_pos u₀ hu₀]
  set η₀ : ℝ := Real.cosh (m u₀ + 2 * κ) - w₀
  have hη₀_pos : 0 < η₀ := by
    dsimp [η₀, w₀]
    have hlt : Real.cosh (m u₀) < Real.cosh (m u₀ + 2 * κ) :=
      Real.cosh_lt_cosh.mpr (by rw [abs_of_pos (hm_pos u₀ hu₀), abs_of_pos (by linarith [hm_pos u₀ hu₀])]; linarith)
    linarith
  have hhalf_lt : w₀ + η₀ / 2 < Real.cosh E_min := by
    have hlt : Real.cosh (m u₀ + 2 * κ) < Real.cosh E_min :=
      Real.cosh_lt_cosh.mpr (by
        rw [abs_of_pos (by linarith [hm_pos u₀ hu₀]), abs_of_pos hE_min_pos]
        dsimp [E_min]; linarith)
    dsimp [η₀]; linarith
  obtain ⟨C_rem, hC_rem, hrem_bd⟩ := sinh_div_cosh_sub_le hE_min_pos hhalf_lt
  set C₁ : ℝ := C_rem * C₀
  have hC₁_pos : 0 < C₁ := mul_pos hC_rem hC₀_pos
  -- 3. Fix disc radius `r` around `w₀` and shrink `δ₁` so `|cosh m u - w₀| ≤ r / 4`
  have hsinh_half_pos : 0 < Real.sinh (m u₀ / 2) := Real.sinh_pos_iff.mpr (half_pos (hm_pos u₀ hu₀))
  set r : ℝ := min (η₀ / 8) (min (Z₀ * Real.sinh (m u₀ / 2) / (4 * (C₁ + 1))) ((w₀ - 1) / 2))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hcosh_m_cont : ContinuousAt (fun u : ℝ => Real.cosh (m u)) u₀ :=
    Real.continuous_cosh.continuousAt.comp hm_contAt
  obtain ⟨δ_c, hδ_c, hδ_c_bd⟩ := Metric.tendsto_nhds_nhds.mp hcosh_m_cont.tendsto (r / 4) (by positivity)
  set δ₁ : ℝ := min δ₁_b (δ_c / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₁_b (half_pos hδ_c)
  have hδ₁_le_b : δ₁ ≤ δ₁_b := min_le_left _ _
  have hδ₁_le_a : δ₁ ≤ δ₁_a := hδ₁_le_b.trans (min_le_left _ _)
  have hδ₁_le_in : δ₁ ≤ δ₁_in := hδ₁_le_a.trans (min_le_left _ _)
  -- Properties on `I' = [u₀ - δ₁, u₀ + δ₁]`
  have hI'_props : ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
      0 < u ∧
      m u₀ / 2 ≤ m u ∧
      |m u - m u₀| ≤ κ / 2 ∧
      |Real.cosh (m u) - w₀| ≤ r / 4 ∧
      Z₀ ≤ (ts.σ_u u {m u}).toReal ∧
      (ts.σ_u u Set.univ).toReal ≤ C₀ ∧
      ts.σ_u u (Set.Ioo (m u) (m u + 3 * κ)) = 0 := by
    intro u hu
    have hu_a : u ∈ Set.Icc (u₀ - δ₁_a) (u₀ + δ₁_a) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu_in : u ∈ Set.Icc (u₀ - δ₁_in) (u₀ + δ₁_in) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu_pos : 0 < u := by linarith [hu_in.1]
    have hmcl := hm_close_a u hu_a
    have hZ_cl : dist (ts.σ_u u {m u}).toReal (ts.σ_u u₀ {m u₀}).toReal < Z₀ :=
      hδ_Z_bd (by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ₁ ≤ δ_Z / 2 := hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_left _ _))
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hk_cl : dist (timeSliceCorr ts u 0) (timeSliceCorr ts u₀ 0) < 1 :=
      hδ_k_bd (by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ₁ ≤ δ_k / 2 := hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_right _ _))
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hc_cl : dist (Real.cosh (m u)) w₀ < r / 4 :=
      hδ_c_bd (by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ₁ ≤ δ_c / 2 := min_le_right _ _
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hk0_eq : timeSliceCorr ts u 0 = (ts.σ_u u Set.univ).toReal := by
      haveI := ts.σ_u_finite u hu_pos
      unfold timeSliceCorr pairCorr
      rw [ts.σ_u_repr u hu_pos 0]; simp [Measure.real_def]
    refine ⟨hu_pos, ?_, hmcl.trans (min_le_left _ _), (Real.dist_eq _ _ ▸ hc_cl).le, ?_, ?_, hgap_in u hu_in⟩
    · have := (abs_le.mp (hmcl.trans (min_le_right _ _))).1; linarith
    · rw [Real.dist_eq] at hZ_cl; have := (abs_lt.mp hZ_cl).1; dsimp [Z₀] at this ⊢; linarith
    · rw [Real.dist_eq, hk0_eq] at hk_cl; have := (abs_lt.mp hk_cl).2; dsimp [C₀]; linarith
  -- 4. Uniform bounds on `N_{ρ'}(J)` where `J = [1, w₀ - r / 2]`
  set c₀ : ℝ := Z₀ * Real.sinh (m u₀ / 2) / (w₀ + r / 4 - 1)
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hZ₀_pos hsinh_half_pos) (by linarith)
  have hJ_gap : ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁), ∀ t ∈ Set.Icc (1 : ℝ) (w₀ - r / 2),
      r / 4 ≤ Real.cosh (m u) - t := fun u hu t ht => by
    have hc := (abs_le.mp (hI'_props u hu).2.2.2.1).1
    linarith [ht.2]
  -- Derivative bound `C₂` on `N_{r/8}(J)` for `E ≥ m u` (where `cosh E ≥ w₀ - r / 4`):
  -- For any `E ≥ 0` with `cosh E ≥ w₀ - r / 4` and any `w` with `Re w ≤ w₀ - 3 * r / 8`:
  -- `‖cosh E - w‖ ≥ cosh E - Re w ≥ r / 8 > 0`, and
  -- `sinh E ≤ cosh E ≤ (1 + 8 w₀ / r) * (cosh E - Re w)`.
  set C₂ : ℝ := (1 + 8 * w₀ / r) / (r / 8) * C₀
  have hC₂_pos : 0 < C₂ := by positivity
  set ρ' : ℝ := min (r / 8) (c₀ / (2 * C₂ + 1))
  have hρ'_pos : 0 < ρ' := lt_min (by positivity) (by positivity)
  -- Define open connected domain `W = N_{ρ'}(J) ∪ B_r(w₀)` containing `[1, w₀]`
  let J : Set ℝ := Set.Icc 1 (w₀ - r / 2)
  let N_J : Set ℂ := ⋃ t ∈ J, Metric.ball (t : ℂ) ρ'
  let W : Set ℂ := N_J ∪ Metric.ball (w₀ : ℂ) r
  have hN_J_open : IsOpen N_J := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hW_open : IsOpen W := hN_J_open.union Metric.isOpen_ball
  have hIcc_sub_W : ∀ s ∈ Set.Icc (1 : ℝ) w₀, (s : ℂ) ∈ W := by
    intro s hs
    by_cases hle : s ≤ w₀ - r / 2
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨s, ⟨hs.1, hle⟩, Metric.mem_ball_self hρ'_pos⟩)
    · push Not at hle
      refine Or.inr ?_
      rw [Metric.mem_ball, dist_eq_norm, show (s : ℂ) - (w₀ : ℂ) = ((s - w₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith [hs.2]⟩
  -- Define `D = connectedComponentIn {z : ℂ | Complex.cosh z ∈ W} 0`
  let preW : Set ℂ := {z : ℂ | Complex.cosh z ∈ W}
  have hpreW_open : IsOpen preW := hW_open.preimage Complex.continuous_cosh
  have h0_mem : (0 : ℂ) ∈ preW := by
    show Complex.cosh 0 ∈ W
    rw [Complex.cosh_zero]
    exact hIcc_sub_W 1 ⟨le_rfl, hw₀_gt1.le⟩
  let D : Set ℂ := connectedComponentIn preW 0
  have hD_open : IsOpen D := hpreW_open.connectedComponentIn
  have hD_conn : IsConnected D := ⟨⟨0, mem_connectedComponentIn h0_mem⟩, isPreconnected_connectedComponentIn⟩
  have hD_sub_preW : D ⊆ preW := connectedComponentIn_subset preW 0
  have hseg_sub_D : ∀ t ∈ Set.Icc (0 : ℝ) (m u₀), (t : ℂ) ∈ D := by
    have hseg_sub_preW : (fun t : ℝ => (t : ℂ)) '' Set.Icc 0 (m u₀) ⊆ preW := by
      rintro _ ⟨t, ht, rfl⟩
      show Complex.cosh (t : ℂ) ∈ W
      rw [← Complex.ofReal_cosh]
      apply hIcc_sub_W (Real.cosh t)
      refine ⟨Real.one_le_cosh t, ?_⟩
      exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ht.1, abs_of_pos (hm_pos u₀ hu₀)]; exact ht.2)
    have hseg_conn : IsPreconnected ((fun t : ℝ => (t : ℂ)) '' Set.Icc 0 (m u₀)) :=
      isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
    have h0_in : (0 : ℂ) ∈ (fun t : ℝ => (t : ℂ)) '' Set.Icc 0 (m u₀) :=
      ⟨0, ⟨le_rfl, (hm_pos u₀ hu₀).le⟩, by simp⟩
    intro t ht
    exact hseg_conn.subset_connectedComponentIn h0_in hseg_sub_preW ⟨t, ht, rfl⟩
  -- 5. Construct the remainder `R_u(w)` and reciprocal `invG_u(w)` on `W` for each `u ∈ I'`
  let R_u : ℝ → ℂ → ℂ := fun u w =>
    ∫ E in Set.Ici (m u + 3 * κ), ((Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w)) ∂(ts.σ_u u)
  -- Helper: `R_u u` is holomorphic on `{w : ℂ | w.re < w₀ + η₀ / 2}` and bounded by `C₁`
  have hR_holo_and_bd : ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
      DifferentiableOn ℂ (R_u u) {w : ℂ | w.re < w₀ + η₀ / 2} ∧
      (∀ w : ℂ, w.re < w₀ + η₀ / 2 → ‖R_u u w‖ ≤ C₁) := by
    intro u hu
    obtain ⟨hu_pos, _, hm_cl, _, _, hvol, _⟩ := hI'_props u hu
    haveI : IsFiniteMeasure (ts.σ_u u) := ts.σ_u_finite u hu_pos
    have hE_ge : ∀ E ∈ Set.Ici (m u + 3 * κ), E_min ≤ E := fun E hE => by
      have h1 := (abs_le.mp hm_cl).1
      dsimp [E_min]; linarith [Set.mem_Ici.mp hE]
    have hkern_bd : ∀ (a : ℝ), a < Real.cosh E_min → ∀ w : ℂ, w.re ≤ a →
        ∀ E ∈ Set.Ici (m u + 3 * κ),
          ‖(Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w)‖ ≤
            Real.sinh E / (Real.cosh E - a) := by
      intro a ha w hw E hE
      have hEm := hE_ge E hE
      have hE_pos : 0 < E := lt_of_lt_of_le hE_min_pos hEm
      have hcosh_ge : Real.cosh E_min ≤ Real.cosh E :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_pos hE_min_pos, abs_of_pos hE_pos]; exact hEm)
      have hre_ge : Real.cosh E - a ≤ ((Real.cosh E : ℂ) - w).re := by
        simp only [Complex.sub_re, Complex.ofReal_re]; linarith
      have hden_pos : 0 < Real.cosh E - a := by linarith
      have hnorm_ge : Real.cosh E - a ≤ ‖(Real.cosh E : ℂ) - w‖ :=
        hre_ge.trans (Complex.re_le_norm _)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sinh_pos_iff.mpr hE_pos)]
      exact div_le_div_of_nonneg_left (Real.sinh_pos_iff.mpr hE_pos).le hden_pos hnorm_ge
    refine ⟨?_, ?_⟩
    · intro w₁ hw₁
      have hw₁_lt : w₁.re < w₀ + η₀ / 2 := hw₁
      set s_r : ℝ := (w₀ + η₀ / 2 - w₁.re) / 2
      have hs_r : 0 < s_r := by dsimp [s_r]; linarith
      set a_loc : ℝ := w₁.re + s_r
      have ha_lt : a_loc < Real.cosh E_min := by dsimp [a_loc, s_r]; linarith
      have hgap_loc : 0 < Real.cosh E_min - a_loc := sub_pos.mpr ha_lt
      have hball_re : ∀ w ∈ Metric.ball w₁ s_r, w.re ≤ a_loc := fun w hw => by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hre := (Complex.abs_re_le_norm (w - w₁)).trans hw.le
        simp only [Complex.sub_re] at hre
        dsimp [a_loc]; linarith [(abs_le.mp hre).2]
      have hne : ∀ w ∈ Metric.ball w₁ s_r, ∀ E ∈ Set.Ici (m u + 3 * κ), (Real.cosh E : ℂ) - w ≠ 0 := by
        intro w hw E hE h0
        have hEm := hE_ge E hE
        have hcosh_ge : Real.cosh E_min ≤ Real.cosh E :=
          Real.cosh_le_cosh.mpr (by rw [abs_of_pos hE_min_pos, abs_of_pos (lt_of_lt_of_le hE_min_pos hEm)]; exact hEm)
        have hre0 : ((Real.cosh E : ℂ) - w).re = 0 := by rw [h0]; rfl
        simp only [Complex.sub_re, Complex.ofReal_re] at hre0
        linarith [hball_re w hw]
      let μ_rem := (ts.σ_u u).restrict (Set.Ici (m u + 3 * κ))
      haveI : IsFiniteMeasure μ_rem := MeasureTheory.isFiniteMeasure_restrict.mpr (measure_ne_top _ _)
      have hae_E : ∀ᵐ E ∂μ_rem, E ∈ Set.Ici (m u + 3 * κ) :=
        ae_restrict_mem measurableSet_Ici
      have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ_rem)
        (F := fun w E => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w))
        (F' := fun w E => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w) ^ 2)
        (x₀ := w₁) (s := Metric.ball w₁ s_r)
        (bound := fun _ => C_rem / (Real.cosh E_min - a_loc))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hs_r))
        (Filter.Eventually.of_forall fun w => (by fun_prop : Measurable fun E : ℝ =>
          (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w)).aestronglyMeasurable)
        (by
          refine (integrable_const C_rem).mono'
            (by fun_prop : Measurable fun E : ℝ => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w₁)).aestronglyMeasurable ?_
          filter_upwards [hae_E] with E hE
          exact (hkern_bd (w₀ + η₀ / 2) hhalf_lt w₁ hw₁_lt.le E hE).trans (hrem_bd E (hE_ge E hE)))
        ((by fun_prop : Measurable fun E : ℝ =>
          (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w₁) ^ 2).aestronglyMeasurable)
        (by
          filter_upwards [hae_E] with E hE w hw
          have hEm := hE_ge E hE
          have hE_pos : 0 < E := lt_of_lt_of_le hE_min_pos hEm
          have hcosh_ge : Real.cosh E_min ≤ Real.cosh E :=
            Real.cosh_le_cosh.mpr (by rw [abs_of_pos hE_min_pos, abs_of_pos hE_pos]; exact hEm)
          have hre_ge : Real.cosh E_min - a_loc ≤ ‖(Real.cosh E : ℂ) - w‖ := by
            have : Real.cosh E_min - a_loc ≤ ((Real.cosh E : ℂ) - w).re := by
              simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hball_re w hw]
            exact this.trans (Complex.re_le_norm _)
          have hw₁_re : w₁.re < w₀ + η₀ / 2 := hw₁_lt
          have ha_lt : a_loc < w₀ + η₀ / 2 := by dsimp [a_loc, s_r]; linarith
          have h1 := hkern_bd (w₀ + η₀ / 2) hhalf_lt w ((hball_re w hw).trans ha_lt.le) E hE
          have h2 := h1.trans (hrem_bd E hEm)
          rw [sq, ← div_div, norm_div]
          exact div_le_div₀ hC_rem.le h2 hgap_loc hre_ge)
        (integrable_const _)
        (by
          filter_upwards [hae_E] with E hE w hw
          have hne_w := hne w hw E hE
          have hd_den : HasDerivAt (fun v : ℂ => (Real.cosh E : ℂ) - v) (-1) w :=
            (hasDerivAt_id w).const_sub (Real.cosh E : ℂ)
          have hd_inv := hd_den.inv hne_w
          have hd_mul := hd_inv.const_mul (Real.sinh E : ℂ)
          have heq_f : (fun v : ℂ => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - v)) =
              fun v => (Real.sinh E : ℂ) * ((Real.cosh E : ℂ) - v)⁻¹ := by ext v; rw [div_eq_mul_inv]
          rw [heq_f]
          convert hd_mul using 1
          ring)
      exact hhas.2.differentiableAt.differentiableWithinAt
    · intro w hw
      let μ_rem := (ts.σ_u u).restrict (Set.Ici (m u + 3 * κ))
      haveI : IsFiniteMeasure μ_rem := MeasureTheory.isFiniteMeasure_restrict.mpr (measure_ne_top _ _)
      have hae_E : ∀ᵐ E ∂μ_rem, E ∈ Set.Ici (m u + 3 * κ) := ae_restrict_mem measurableSet_Ici
      calc ‖R_u u w‖ ≤ ∫ E : ℝ, ‖(Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w)‖ ∂μ_rem :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _E : ℝ, C_rem ∂μ_rem := by
            refine integral_mono_ae ?_ (integrable_const C_rem) ?_
            · refine (integrable_const C_rem).mono'
                ((by fun_prop : Measurable fun E : ℝ =>
                  (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w)).aestronglyMeasurable.norm) ?_
              filter_upwards [hae_E] with E hE
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact (hkern_bd (w₀ + η₀ / 2) hhalf_lt w hw.le E hE).trans (hrem_bd E (hE_ge E hE))
            · filter_upwards [hae_E] with E hE
              exact (hkern_bd (w₀ + η₀ / 2) hhalf_lt w hw.le E hE).trans (hrem_bd E (hE_ge E hE))
        _ = (μ_rem Set.univ).toReal * C_rem := by rw [integral_const, Measure.real_def, smul_eq_mul]
        _ ≤ C₀ * C_rem := by
            apply mul_le_mul_of_nonneg_right _ hC_rem.le
            have hle : μ_rem Set.univ ≤ ts.σ_u u Set.univ := by
              dsimp [μ_rem]; rw [Measure.restrict_apply_univ]; exact measure_mono (Set.subset_univ _)
            exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans hvol
        _ = C₁ := mul_comm C₀ C_rem
  -- 6. Spectral decomposition `spectralStieltjes (σ_u u) w = Z_f(u) sinh m u / (cosh m u - w) + R_u u w`
  have hspec_decomp : ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁), ∀ w : ℂ,
      w.re < w₀ + η₀ / 2 → (Real.cosh (m u) : ℂ) - w ≠ 0 →
      spectralStieltjes (ts.σ_u u) w =
        ((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ) / ((Real.cosh (m u) : ℂ) - w) + R_u u w := by
    intro u hu w hw hne_w
    obtain ⟨hu_pos, _, hm_cl, _, _, _, hgap_u⟩ := hI'_props u hu
    haveI : IsFiniteMeasure (ts.σ_u u) := ts.σ_u_finite u hu_pos
    have hsupp : ∀ᵐ E ∂(ts.σ_u u), m u ≤ E := by
      rw [ae_iff]
      have heq : {E : ℝ | ¬ m u ≤ E} = Set.Iio (m u) := by ext E; simp
      rw [heq]; exact ts.σ_u_support u hu_pos
    have hnogap : ∀ᵐ E ∂(ts.σ_u u), ¬ (m u < E ∧ E < m u + 3 * κ) := by
      rw [ae_iff]
      have heq : {E : ℝ | ¬ ¬ (m u < E ∧ E < m u + 3 * κ)} = Set.Ioo (m u) (m u + 3 * κ) := by
        ext E; simp [Set.mem_Ioo]
      rw [heq]; exact hgap_u
    let f_ker : ℝ → ℂ := fun E => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w)
    have hae_split : ∀ᵐ E ∂(ts.σ_u u),
        f_ker E = Set.indicator {m u} f_ker E + Set.indicator (Set.Ici (m u + 3 * κ)) f_ker E := by
      filter_upwards [hsupp, hnogap] with E hE1 hE2
      rcases eq_or_lt_of_le hE1 with rfl | hgt
      · have hnot : m u ∉ Set.Ici (m u + 3 * κ) := by simp; linarith
        simp [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hnot]
      · have hge3 : m u + 3 * κ ≤ E := by by_contra hlt; push Not at hlt; exact hE2 ⟨hgt, hlt⟩
        simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hgt.ne'),
          Set.indicator_of_mem (Set.mem_Ici.mpr hge3)]
    have hint1 : Integrable (Set.indicator {m u} f_ker) (ts.σ_u u) :=
      integrable_indicator_iff (measurableSet_singleton (m u)) |>.mpr (integrableOn_singleton)
    have hint2 : Integrable (Set.indicator (Set.Ici (m u + 3 * κ)) f_ker) (ts.σ_u u) := by
      rw [integrable_indicator_iff measurableSet_Ici]
      refine (integrable_const C_rem).mono' (by fun_prop : Measurable f_ker).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
      have hEm : E_min ≤ E := by dsimp [E_min]; linarith [(abs_le.mp hm_cl).1, Set.mem_Ici.mp hE]
      have hE_pos : 0 < E := lt_of_lt_of_le hE_min_pos hEm
      have hcosh_ge : Real.cosh E_min ≤ Real.cosh E :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_pos hE_min_pos, abs_of_pos hE_pos]; exact hEm)
      have hre_ge : Real.cosh E - (w₀ + η₀ / 2) ≤ ((Real.cosh E : ℂ) - w).re := by
        simp only [Complex.sub_re, Complex.ofReal_re]; linarith
      have hnorm_ge : Real.cosh E - (w₀ + η₀ / 2) ≤ ‖(Real.cosh E : ℂ) - w‖ :=
        hre_ge.trans (Complex.re_le_norm _)
      dsimp [f_ker]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sinh_pos_iff.mpr hE_pos)]
      exact (div_le_div_of_nonneg_left (Real.sinh_pos_iff.mpr hE_pos).le (by linarith) hnorm_ge).trans
        (hrem_bd E hEm)
    unfold spectralStieltjes
    change ∫ E : ℝ, f_ker E ∂(ts.σ_u u) = _
    rw [integral_congr_ae hae_split, integral_add hint1 hint2,
      integral_indicator (measurableSet_singleton (m u)), integral_indicator measurableSet_Ici,
      MeasureTheory.integral_singleton]
    simp only [Measure.real_def, Complex.real_smul, f_ker, mul_div_assoc]
    rfl
  -- 7. Reciprocal on `B_r(w₀)` and on `N_{ρ'}(J)`
  let H_u : ℝ → ℂ → ℂ := fun u w =>
    ((Real.cosh (m u) : ℂ) - w) /
      (((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ) + ((Real.cosh (m u) : ℂ) - w) * R_u u w)
  set denom_min : ℝ := (1 / 2 : ℝ) * (Z₀ * Real.sinh (m u₀ / 2))
  have hdenom_min_pos : 0 < denom_min := by positivity
  have hH_props : ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
      (∀ w ∈ Metric.ball (w₀ : ℂ) r,
        denom_min ≤ ‖((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ) +
          ((Real.cosh (m u) : ℂ) - w) * R_u u w‖) ∧
      DifferentiableOn ℂ (H_u u) (Metric.ball (w₀ : ℂ) r) ∧
      (∀ w ∈ Metric.ball (w₀ : ℂ) r, ‖H_u u w‖ ≤ (5 * r / 4) / denom_min) ∧
      (∀ w ∈ Metric.ball (w₀ : ℂ) r, (Real.cosh (m u) : ℂ) - w ≠ 0 →
        H_u u w = (spectralStieltjes (ts.σ_u u) w)⁻¹) := by
    intro u hu
    obtain ⟨hu_pos, hm_ge, _, hc_cl, hZ_ge, _, _⟩ := hI'_props u hu
    have hball_re : ∀ w ∈ Metric.ball (w₀ : ℂ) r, w.re < w₀ + η₀ / 2 := fun w hw => by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hre := (Complex.abs_re_le_norm (w - (w₀ : ℂ))).trans hw.le
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have hr_le : r ≤ η₀ / 8 := min_le_left _ _
      linarith [(abs_le.mp hre).2]
    have hdiff_le : ∀ w ∈ Metric.ball (w₀ : ℂ) r, ‖(Real.cosh (m u) : ℂ) - w‖ ≤ 5 * r / 4 := fun w hw => by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      calc ‖(Real.cosh (m u) : ℂ) - w‖
          = ‖((Real.cosh (m u) : ℂ) - (w₀ : ℂ)) + ((w₀ : ℂ) - w)‖ := by ring_nf
        _ ≤ ‖(Real.cosh (m u) : ℂ) - (w₀ : ℂ)‖ + ‖(w₀ : ℂ) - w‖ := norm_add_le _ _
        _ = |Real.cosh (m u) - w₀| + ‖w - (w₀ : ℂ)‖ := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
        _ ≤ r / 4 + r := add_le_add hc_cl hw.le
        _ = 5 * r / 4 := by ring
    have hsinh_ge : Real.sinh (m u₀ / 2) ≤ Real.sinh (m u) := Real.sinh_le_sinh.mpr hm_ge
    have hden_ge : ∀ w ∈ Metric.ball (w₀ : ℂ) r,
        denom_min ≤ ‖((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ) +
          ((Real.cosh (m u) : ℂ) - w) * R_u u w‖ := by
      intro w hw
      have h1 : ‖((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ)‖ ≥
          Z₀ * Real.sinh (m u₀ / 2) := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (ts.σ_u_atom_pos u hu_pos), abs_of_pos (Real.sinh_pos_iff.mpr (hm_pos u hu_pos))]
        exact mul_le_mul hZ_ge hsinh_ge hsinh_half_pos.le (ts.σ_u_atom_pos u hu_pos).le
      have h2 : ‖((Real.cosh (m u) : ℂ) - w) * R_u u w‖ ≤ (1 / 2 : ℝ) * (Z₀ * Real.sinh (m u₀ / 2)) := by
        rw [norm_mul]
        have hRbd := (hR_holo_and_bd u hu).2 w (hball_re w hw)
        have hr_bd : r ≤ Z₀ * Real.sinh (m u₀ / 2) / (4 * (C₁ + 1)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have h4 : 4 * (C₁ + 1) * r ≤ Z₀ * Real.sinh (m u₀ / 2) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C₁ + 1))).mp hr_bd
          linarith
        calc ‖(Real.cosh (m u) : ℂ) - w‖ * ‖R_u u w‖
            ≤ (5 * r / 4) * C₁ := mul_le_mul (hdiff_le w hw) hRbd (norm_nonneg _) (by positivity)
          _ ≤ (1 / 2 : ℝ) * (Z₀ * Real.sinh (m u₀ / 2)) := by nlinarith
      have htri := norm_sub_norm_le (((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ))
        (-(((Real.cosh (m u) : ℂ) - w) * R_u u w))
      rw [sub_neg_eq_add, norm_neg] at htri
      dsimp [denom_min]; linarith
    refine ⟨hden_ge, ?_, ?_, ?_⟩
    · intro w hw
      have hR_at := ((hR_holo_and_bd u hu).1.differentiableAt
        ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (hball_re w hw)))
      have hden_ne : ((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ) +
          ((Real.cosh (m u) : ℂ) - w) * R_u u w ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hdenom_min_pos (hden_ge w hw))
      have hnum_d : DifferentiableAt ℂ (fun v : ℂ => (Real.cosh (m u) : ℂ) - v) w := by fun_prop
      have hden_d : DifferentiableAt ℂ (fun v : ℂ =>
          ((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ) +
            ((Real.cosh (m u) : ℂ) - v) * R_u u v) w :=
        (differentiableAt_const _).add (hnum_d.mul hR_at)
      exact (hnum_d.div hden_d hden_ne).differentiableWithinAt
    · intro w hw
      dsimp [H_u]; rw [norm_div]
      exact div_le_div₀ (by positivity) (hdiff_le w hw) hdenom_min_pos (hden_ge w hw)
    · intro w hw hne_w
      rw [hspec_decomp u hu w (hball_re w hw) hne_w]
      dsimp [H_u]
      have hden_ne : ((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ) +
          ((Real.cosh (m u) : ℂ) - w) * R_u u w ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hdenom_min_pos (hden_ge w hw))
      have heq : ((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ) / ((Real.cosh (m u) : ℂ) - w) +
          R_u u w = (((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ) +
            ((Real.cosh (m u) : ℂ) - w) * R_u u w) / ((Real.cosh (m u) : ℂ) - w) := by
        field_simp [hne_w]
      rw [heq, inv_div]
  -- 8. Lower bound `‖spectralStieltjes (σ_u u) w‖ ≥ c₀ / 2` and analyticity on `N_J`
  have hNJ_props : ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
      DifferentiableOn ℂ (fun w => (spectralStieltjes (ts.σ_u u) w)⁻¹) N_J ∧
      (∀ w ∈ N_J, ‖(spectralStieltjes (ts.σ_u u) w)⁻¹‖ ≤ 2 / c₀) ∧
      (∀ w ∈ N_J, (Real.cosh (m u) : ℂ) - w ≠ 0) := by
    intro u hu
    obtain ⟨hu_pos, hm_ge, _, hc_cl, hZ_ge, hvol, _⟩ := hI'_props u hu
    haveI : IsFiniteMeasure (ts.σ_u u) := ts.σ_u_finite u hu_pos
    have hsupp : ∀ᵐ E ∂(ts.σ_u u), m u ≤ E := by
      rw [ae_iff]
      have heq : {E : ℝ | ¬ m u ≤ E} = Set.Iio (m u) := by ext E; simp
      rw [heq]; exact ts.σ_u_support u hu_pos
    have hw₀_pos : 0 < w₀ := by linarith
    have hre_NJ : ∀ w ∈ N_J, w.re < w₀ - 3 * r / 8 := fun w hw => by
      obtain ⟨t, ht, hwt⟩ := Set.mem_iUnion₂.mp hw
      rw [Metric.mem_ball, dist_eq_norm] at hwt
      have hre := (Complex.abs_re_le_norm (w - (t : ℂ))).trans_lt hwt
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have hρ'_le : ρ' ≤ r / 8 := min_le_left _ _
      have ht_le : t ≤ w₀ - r / 2 := ht.2
      linarith [(abs_lt.mp hre).2]
    have hcosh_ge_u : w₀ - r / 4 ≤ Real.cosh (m u) := by linarith [(abs_le.mp hc_cl).1]
    have hne_NJ : ∀ w ∈ N_J, (Real.cosh (m u) : ℂ) - w ≠ 0 := fun w hw h0 => by
      have hre0 : ((Real.cosh (m u) : ℂ) - w).re = 0 := by rw [h0]; rfl
      simp only [Complex.sub_re, Complex.ofReal_re] at hre0
      linarith [hre_NJ w hw]
    -- Analyticity and derivative bound `‖deriv (spectralStieltjes (σ_u u)) w‖ ≤ C₂` on `{Re w < w₀ - 3 r / 8}`
    have hG_diff_half : DifferentiableOn ℂ (spectralStieltjes (ts.σ_u u)) {w : ℂ | w.re < w₀ - 3 * r / 8} ∧
        ∀ w : ℂ, w.re < w₀ - 3 * r / 8 → ‖deriv (spectralStieltjes (ts.σ_u u)) w‖ ≤ C₂ := by
      have hhas_at : ∀ w₁ : ℂ, w₁.re < w₀ - 3 * r / 8 →
          HasDerivAt (spectralStieltjes (ts.σ_u u))
            (∫ E : ℝ, ((Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w₁) ^ 2) ∂(ts.σ_u u)) w₁ := by
        intro w₁ hw₁
        set s_r : ℝ := (w₀ - 3 * r / 8 - w₁.re) / 2
        have hs_r : 0 < s_r := by dsimp [s_r]; linarith
        have hs_r_eq : s_r = (w₀ - 3 * r / 8 - w₁.re) / 2 := rfl
        have hball_re : ∀ w ∈ Metric.ball w₁ s_r, w.re ≤ w₀ - 3 * r / 8 := fun w hw => by
          rw [Metric.mem_ball, dist_eq_norm] at hw
          have hre := (Complex.abs_re_le_norm (w - w₁)).trans hw.le
          simp only [Complex.sub_re] at hre
          linarith [(abs_le.mp hre).2, hs_r_eq]
        have hkern_sq : ∀ w : ℂ, w.re ≤ w₀ - 3 * r / 8 → ∀ E : ℝ, m u ≤ E →
            ‖(Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w) ^ 2‖ ≤ (1 + 8 * w₀ / r) / (r / 8) := by
          intro w hw E hE
          have hE_pos : 0 < E := lt_of_lt_of_le (hm_pos u hu_pos) hE
          have hcosh_E : Real.cosh (m u) ≤ Real.cosh E :=
            Real.cosh_le_cosh.mpr (by rw [abs_of_pos (hm_pos u hu_pos), abs_of_pos hE_pos]; exact hE)
          have hgap_E : r / 8 ≤ Real.cosh E - w.re := by linarith
          have hnorm_E : Real.cosh E - w.re ≤ ‖(Real.cosh E : ℂ) - w‖ := by
            have : Real.cosh E - w.re = ((Real.cosh E : ℂ) - w).re := by simp
            rw [this]; exact Complex.re_le_norm _
          have hsinh_le : Real.sinh E ≤ (1 + 8 * w₀ / r) * (Real.cosh E - w.re) := by
            have hsc : Real.sinh E ≤ Real.cosh E := by
              rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-E)]
            have hw_le : w.re ≤ w₀ := by linarith
            calc Real.sinh E ≤ Real.cosh E := hsc
              _ = (Real.cosh E - w.re) + w.re := by ring
              _ ≤ (Real.cosh E - w.re) + w₀ := by linarith
              _ ≤ (Real.cosh E - w.re) + w₀ * ((Real.cosh E - w.re) / (r / 8)) := by
                  have h1 : 1 ≤ (Real.cosh E - w.re) / (r / 8) := (one_le_div (by positivity)).mpr hgap_E
                  nlinarith [hw₀_gt1]
              _ = (1 + 8 * w₀ / r) * (Real.cosh E - w.re) := by field_simp [hr_pos.ne']
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.sinh_pos_iff.mpr hE_pos)]
          have hden_pos : 0 < (Real.cosh E - w.re) * (r / 8) := mul_pos (by linarith) (by positivity)
          have hsq_ge : (Real.cosh E - w.re) * (r / 8) ≤ ‖(Real.cosh E : ℂ) - w‖ ^ 2 := by
            rw [sq]; exact mul_le_mul hnorm_E (hgap_E.trans hnorm_E) (by positivity) (norm_nonneg _)
          calc Real.sinh E / ‖(Real.cosh E : ℂ) - w‖ ^ 2
              ≤ ((1 + 8 * w₀ / r) * (Real.cosh E - w.re)) / ((Real.cosh E - w.re) * (r / 8)) :=
                div_le_div₀ (mul_nonneg (by positivity) (by linarith)) hsinh_le hden_pos hsq_ge
            _ = (1 + 8 * w₀ / r) / (r / 8) := by
                have hne' : Real.cosh E - w.re ≠ 0 := by linarith
                rw [mul_comm (Real.cosh E - w.re), mul_div_mul_right _ _ hne']
        have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ts.σ_u u)
          (F := fun w E => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w))
          (F' := fun w E => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w) ^ 2)
          (x₀ := w₁) (s := Metric.ball w₁ s_r)
          (bound := fun _ => (1 + 8 * w₀ / r) / (r / 8))
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hs_r))
          (Filter.Eventually.of_forall fun w =>
            (by fun_prop : Measurable fun E : ℝ => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w)).aestronglyMeasurable)
          (by
            refine (integrable_const (1 + 8 * w₀ / r)).mono'
              (by fun_prop : Measurable fun E : ℝ => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w₁)).aestronglyMeasurable ?_
            filter_upwards [hsupp] with E hE
            have hE_pos : 0 < E := lt_of_lt_of_le (hm_pos u hu_pos) hE
            have hcosh_E : Real.cosh (m u) ≤ Real.cosh E :=
              Real.cosh_le_cosh.mpr (by rw [abs_of_pos (hm_pos u hu_pos), abs_of_pos hE_pos]; exact hE)
            have hgap_E : r / 8 ≤ Real.cosh E - w₁.re := by linarith
            have hnorm_E : Real.cosh E - w₁.re ≤ ‖(Real.cosh E : ℂ) - w₁‖ := by
              have : Real.cosh E - w₁.re = ((Real.cosh E : ℂ) - w₁).re := by simp
              rw [this]; exact Complex.re_le_norm _
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sinh_pos_iff.mpr hE_pos)]
            have hsc : Real.sinh E ≤ Real.cosh E := by
              rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-E)]
            have hsinh_le : Real.sinh E ≤ (1 + 8 * w₀ / r) * (Real.cosh E - w₁.re) := by
              calc Real.sinh E ≤ (Real.cosh E - w₁.re) + w₀ := by linarith
                _ ≤ (Real.cosh E - w₁.re) + w₀ * ((Real.cosh E - w₁.re) / (r / 8)) := by
                    have h1 : 1 ≤ (Real.cosh E - w₁.re) / (r / 8) := (one_le_div (by positivity)).mpr hgap_E
                    nlinarith [hw₀_gt1]
                _ = (1 + 8 * w₀ / r) * (Real.cosh E - w₁.re) := by field_simp [hr_pos.ne']
            calc Real.sinh E / ‖(Real.cosh E : ℂ) - w₁‖
                ≤ ((1 + 8 * w₀ / r) * (Real.cosh E - w₁.re)) / (Real.cosh E - w₁.re) :=
                  div_le_div₀ (mul_nonneg (by positivity) (by linarith)) hsinh_le (by linarith) hnorm_E
              _ = 1 + 8 * w₀ / r := mul_div_cancel_right₀ _ (by linarith))
          (by fun_prop : Measurable fun E : ℝ =>
            (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w₁) ^ 2).aestronglyMeasurable
          (by
            filter_upwards [hsupp] with E hE w hw
            exact hkern_sq w (hball_re w hw) E hE)
          (integrable_const _)
          (by
            filter_upwards [hsupp] with E hE w hw
            have hE_pos : 0 < E := lt_of_lt_of_le (hm_pos u hu_pos) hE
            have hcosh_E : Real.cosh (m u) ≤ Real.cosh E :=
              Real.cosh_le_cosh.mpr (by rw [abs_of_pos (hm_pos u hu_pos), abs_of_pos hE_pos]; exact hE)
            have hne_E : (Real.cosh E : ℂ) - w ≠ 0 := fun h0 => by
              have hre0 : ((Real.cosh E : ℂ) - w).re = 0 := by rw [h0]; rfl
              simp only [Complex.sub_re, Complex.ofReal_re] at hre0; linarith [hball_re w hw]
            have hd_den : HasDerivAt (fun v : ℂ => (Real.cosh E : ℂ) - v) (-1) w :=
              (hasDerivAt_id w).const_sub (Real.cosh E : ℂ)
            have heq_f : (fun v : ℂ => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - v)) =
                fun v => (Real.sinh E : ℂ) * ((Real.cosh E : ℂ) - v)⁻¹ := by ext v; rw [div_eq_mul_inv]
            rw [heq_f]
            convert (hd_den.inv hne_E).const_mul (Real.sinh E : ℂ) using 1
            ring)
        exact hhas.2
      refine ⟨fun w hw => (hhas_at w hw).differentiableAt.differentiableWithinAt, fun w hw => ?_⟩
      rw [(hhas_at w hw).deriv]
      calc ‖∫ E : ℝ, ((Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w) ^ 2) ∂(ts.σ_u u)‖
          ≤ ∫ E : ℝ, ‖(Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w) ^ 2‖ ∂(ts.σ_u u) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _E : ℝ, (1 + 8 * w₀ / r) / (r / 8) ∂(ts.σ_u u) := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · refine (integrable_const ((1 + 8 * w₀ / r) / (r / 8))).mono'
                ((by fun_prop : Measurable fun E : ℝ =>
                  (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w) ^ 2).aestronglyMeasurable.norm) ?_
              filter_upwards [hsupp] with E hE
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              have hE_pos : 0 < E := lt_of_lt_of_le (hm_pos u hu_pos) hE
              have hcosh_E : Real.cosh (m u) ≤ Real.cosh E :=
                Real.cosh_le_cosh.mpr (by rw [abs_of_pos (hm_pos u hu_pos), abs_of_pos hE_pos]; exact hE)
              have hgap_E : r / 8 ≤ Real.cosh E - w.re := by linarith
              have hnorm_E : Real.cosh E - w.re ≤ ‖(Real.cosh E : ℂ) - w‖ := by
                have : Real.cosh E - w.re = ((Real.cosh E : ℂ) - w).re := by simp
                rw [this]; exact Complex.re_le_norm _
              rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.sinh_pos_iff.mpr hE_pos)]
              have hsc : Real.sinh E ≤ Real.cosh E := by
                rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-E)]
              have hsinh_le : Real.sinh E ≤ (1 + 8 * w₀ / r) * (Real.cosh E - w.re) := by
                calc Real.sinh E ≤ (Real.cosh E - w.re) + w₀ := by linarith
                  _ ≤ (Real.cosh E - w.re) + w₀ * ((Real.cosh E - w.re) / (r / 8)) := by
                      have h1 : 1 ≤ (Real.cosh E - w.re) / (r / 8) := (one_le_div (by positivity)).mpr hgap_E
                      nlinarith [hw₀_gt1]
                  _ = (1 + 8 * w₀ / r) * (Real.cosh E - w.re) := by field_simp [hr_pos.ne']
              have hsq_ge : (Real.cosh E - w.re) * (r / 8) ≤ ‖(Real.cosh E : ℂ) - w‖ ^ 2 := by
                rw [sq]; exact mul_le_mul hnorm_E (hgap_E.trans hnorm_E) (by positivity) (norm_nonneg _)
              calc Real.sinh E / ‖(Real.cosh E : ℂ) - w‖ ^ 2
                  ≤ ((1 + 8 * w₀ / r) * (Real.cosh E - w.re)) / ((Real.cosh E - w.re) * (r / 8)) :=
                    div_le_div₀ (mul_nonneg (by positivity) (by linarith)) hsinh_le (mul_pos (by linarith) (by positivity)) hsq_ge
                _ = (1 + 8 * w₀ / r) / (r / 8) := by
                    have hne' : Real.cosh E - w.re ≠ 0 := by linarith
                    field_simp [hne', hr_pos.ne']
            · filter_upwards [hsupp] with E hE
              have hE_pos : 0 < E := lt_of_lt_of_le (hm_pos u hu_pos) hE
              have hcosh_E : Real.cosh (m u) ≤ Real.cosh E :=
                Real.cosh_le_cosh.mpr (by rw [abs_of_pos (hm_pos u hu_pos), abs_of_pos hE_pos]; exact hE)
              have hgap_E : r / 8 ≤ Real.cosh E - w.re := by linarith
              have hnorm_E : Real.cosh E - w.re ≤ ‖(Real.cosh E : ℂ) - w‖ := by
                have : Real.cosh E - w.re = ((Real.cosh E : ℂ) - w).re := by simp
                rw [this]; exact Complex.re_le_norm _
              rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.sinh_pos_iff.mpr hE_pos)]
              have hsc : Real.sinh E ≤ Real.cosh E := by
                rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-E)]
              have hsinh_le : Real.sinh E ≤ (1 + 8 * w₀ / r) * (Real.cosh E - w.re) := by
                calc Real.sinh E ≤ (Real.cosh E - w.re) + w₀ := by linarith
                  _ ≤ (Real.cosh E - w.re) + w₀ * ((Real.cosh E - w.re) / (r / 8)) := by
                      have h1 : 1 ≤ (Real.cosh E - w.re) / (r / 8) := (one_le_div (by positivity)).mpr hgap_E
                      nlinarith [hw₀_gt1]
                  _ = (1 + 8 * w₀ / r) * (Real.cosh E - w.re) := by field_simp [hr_pos.ne']
              have hsq_ge : (Real.cosh E - w.re) * (r / 8) ≤ ‖(Real.cosh E : ℂ) - w‖ ^ 2 := by
                rw [sq]; exact mul_le_mul hnorm_E (hgap_E.trans hnorm_E) (by positivity) (norm_nonneg _)
              calc Real.sinh E / ‖(Real.cosh E : ℂ) - w‖ ^ 2
                  ≤ ((1 + 8 * w₀ / r) * (Real.cosh E - w.re)) / ((Real.cosh E - w.re) * (r / 8)) :=
                    div_le_div₀ (mul_nonneg (by positivity) (by linarith)) hsinh_le (mul_pos (by linarith) (by positivity)) hsq_ge
                _ = (1 + 8 * w₀ / r) / (r / 8) := by
                    have hne' : Real.cosh E - w.re ≠ 0 := by linarith
                    field_simp [hne', hr_pos.ne']
        _ = (ts.σ_u u Set.univ).toReal * ((1 + 8 * w₀ / r) / (r / 8)) := by
            rw [integral_const, Measure.real_def, smul_eq_mul]
        _ ≤ C₀ * ((1 + 8 * w₀ / r) / (r / 8)) := mul_le_mul_of_nonneg_right hvol (by positivity)
        _ = C₂ := mul_comm _ _
    -- Real-segment lower bound `c₀ ≤ (spectralStieltjes (σ_u u) (t : ℂ)).re` for `t ∈ J`
    have hreal_lb : ∀ t ∈ J, c₀ ≤ ‖spectralStieltjes (ts.σ_u u) (t : ℂ)‖ := by
      intro t ht
      have hre_ge : c₀ ≤ (spectralStieltjes (ts.σ_u u) (t : ℂ)).re := by
        unfold spectralStieltjes
        have hint : Integrable (fun E : ℝ => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - (t : ℂ))) (ts.σ_u u) := by
          refine (integrable_const (1 + 8 * w₀ / r)).mono'
            (by fun_prop : Measurable fun E : ℝ => (Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - (t : ℂ))).aestronglyMeasurable ?_
          filter_upwards [hsupp] with E hE
          have hE_pos : 0 < E := lt_of_lt_of_le (hm_pos u hu_pos) hE
          have hcosh_E : Real.cosh (m u) ≤ Real.cosh E :=
            Real.cosh_le_cosh.mpr (by rw [abs_of_pos (hm_pos u hu_pos), abs_of_pos hE_pos]; exact hE)
          have hgap_E : r / 8 ≤ Real.cosh E - t := by linarith [ht.2]
          rw [← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (div_pos (Real.sinh_pos_iff.mpr hE_pos) (by linarith))]
          have hsc : Real.sinh E ≤ Real.cosh E := by
            rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-E)]
          rw [div_le_iff₀ (by linarith)]
          calc Real.sinh E ≤ (Real.cosh E - t) + w₀ := by linarith [ht.2]
            _ ≤ (Real.cosh E - t) + w₀ * ((Real.cosh E - t) / (r / 8)) := by
                have h1 : 1 ≤ (Real.cosh E - t) / (r / 8) := (one_le_div (by positivity)).mpr hgap_E
                nlinarith [hw₀_gt1]
            _ = (1 + 8 * w₀ / r) * (Real.cosh E - t) := by field_simp [hr_pos.ne']
        have hre_int : (∫ E : ℝ, ((Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - (t : ℂ))) ∂(ts.σ_u u)).re =
            ∫ E : ℝ, (Real.sinh E / (Real.cosh E - t)) ∂(ts.σ_u u) := by
          have hcomp := Complex.reCLM.integral_comp_comm hint
          simpa only [Complex.reCLM_apply, ← Complex.ofReal_sub, ← Complex.ofReal_div,
            Complex.ofReal_re] using hcomp.symm
        rw [hre_int]
        have hintR : Integrable (fun E : ℝ => Real.sinh E / (Real.cosh E - t)) (ts.σ_u u) := by
          have := Complex.reCLM.integrable_comp hint
          simpa only [Function.comp_def, Complex.reCLM_apply, ← Complex.ofReal_sub,
            ← Complex.ofReal_div, Complex.ofReal_re] using this
        have hnn : ∀ᵐ E ∂(ts.σ_u u), 0 ≤ Real.sinh E / (Real.cosh E - t) := by
          filter_upwards [hsupp] with E hE
          have hE_pos : 0 < E := lt_of_lt_of_le (hm_pos u hu_pos) hE
          have hcosh_E : Real.cosh (m u) ≤ Real.cosh E :=
            Real.cosh_le_cosh.mpr (by rw [abs_of_pos (hm_pos u hu_pos), abs_of_pos hE_pos]; exact hE)
          exact div_nonneg (Real.sinh_pos_iff.mpr hE_pos).le (by linarith [ht.2])
        have h1 := setIntegral_le_integral hintR hnn (s := {m u})
        rw [MeasureTheory.integral_singleton, Measure.real_def, smul_eq_mul] at h1
        have hcosh_le : Real.cosh (m u) - t ≤ w₀ + r / 4 - 1 := by
          linarith [(abs_le.mp hc_cl).2, ht.1]
        have hsinh_ge : Real.sinh (m u₀ / 2) ≤ Real.sinh (m u) := Real.sinh_le_sinh.mpr hm_ge
        have hfrac : Z₀ * Real.sinh (m u₀ / 2) / (w₀ + r / 4 - 1) ≤
            (ts.σ_u u {m u}).toReal * (Real.sinh (m u) / (Real.cosh (m u) - t)) := by
          rw [← mul_div_assoc]
          exact div_le_div₀ (mul_nonneg (ts.σ_u_atom_pos u hu_pos).le (Real.sinh_pos_iff.mpr (hm_pos u hu_pos)).le)
            (mul_le_mul hZ_ge hsinh_ge hsinh_half_pos.le (ts.σ_u_atom_pos u hu_pos).le)
            (by linarith [ht.2]) hcosh_le
        exact hfrac.trans h1
      exact hre_ge.trans (Complex.re_le_norm _)
    -- MVT on `ball (t : ℂ) ρ'` gives `‖spectralStieltjes (σ_u u) w‖ ≥ c₀ / 2` on `N_J`
    have hNJ_lb : ∀ w ∈ N_J, c₀ / 2 ≤ ‖spectralStieltjes (ts.σ_u u) w‖ := by
      intro w hw
      obtain ⟨t, ht, hwt⟩ := Set.mem_iUnion₂.mp hw
      have hball_sub : Metric.ball (t : ℂ) ρ' ⊆ {v : ℂ | v.re < w₀ - 3 * r / 8} := fun v hv =>
        hre_NJ v (Set.mem_iUnion₂.mpr ⟨t, ht, hv⟩)
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := Metric.ball (t : ℂ) ρ')
        (fun v hv => hG_diff_half.1.differentiableAt
          ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (hball_sub hv)))
        (fun v hv => hG_diff_half.2 v (hball_sub hv))
        (convex_ball (t : ℂ) ρ') (Metric.mem_ball_self hρ'_pos) hwt
      have hdist_lt : ‖w - (t : ℂ)‖ < ρ' := by simpa [Metric.mem_ball, dist_eq_norm] using hwt
      have hC2ρ : C₂ * ρ' ≤ c₀ / 2 := by
        have h1 : ρ' ≤ c₀ / (2 * C₂ + 1) := min_le_right _ _
        have h2 : ρ' * (2 * C₂ + 1) ≤ c₀ := (le_div_iff₀ (by positivity)).mp h1
        linarith [hρ'_pos]
      have htri := norm_sub_norm_le (spectralStieltjes (ts.σ_u u) (t : ℂ))
        (spectralStieltjes (ts.σ_u u) w)
      rw [norm_sub_rev] at htri
      have hbase := hreal_lb t ht
      nlinarith
    refine ⟨?_, ?_, hne_NJ⟩
    · intro w hw
      have hd := hG_diff_half.1.differentiableAt
        ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (hre_NJ w hw))
      have hne0 : spectralStieltjes (ts.σ_u u) w ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc₀_pos) (hNJ_lb w hw))
      exact hd.inv hne0 |>.differentiableWithinAt
    · intro w hw
      rw [norm_inv]
      have hlb := hNJ_lb w hw
      calc ‖spectralStieltjes (ts.σ_u u) w‖⁻¹ ≤ (c₀ / 2)⁻¹ :=
            inv_anti₀ (half_pos hc₀_pos) hlb
        _ = 2 / c₀ := by field_simp [hc₀_pos.ne']
  -- 9. Glue `H_u` on `B_r(w₀)` and `(spectralStieltjes)⁻¹` on `N_J` into `invG_u` on `W`,
  --    then pull back via `w = Complex.cosh z` to `D`!
  classical
  let invG_u : ℝ → ℂ → ℂ := fun u w =>
    if w ∈ Metric.ball (w₀ : ℂ) r then H_u u w else (spectralStieltjes (ts.σ_u u) w)⁻¹
  let F_u : ℝ → ℂ → ℂ := fun u z => invG_u u (Complex.cosh z)
  set M₁ : ℝ := max ((5 * r / 4) / denom_min) (2 / c₀)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨δ₁, D, M₁, F_u, hδ₁_pos, hδ₁_le_in, hD_open, hD_conn, hseg_sub_D, hM₁_pos, ?_⟩
  intro u hu
  obtain ⟨hu_pos, _, _, hc_cl, _, _, _⟩ := hI'_props u hu
  have hinvG_eq_NJ : ∀ w ∈ N_J, invG_u u w = (spectralStieltjes (ts.σ_u u) w)⁻¹ := by
    intro w hw
    dsimp [invG_u]; split_ifs with hb
    · exact (hH_props u hu).2.2.2 w hb ((hNJ_props u hu).2.2 w hw)
    · rfl
  have hinvG_diff : DifferentiableOn ℂ (invG_u u) W := by
    intro w hw
    rcases hw with hwNJ | hwB
    · have hd := (hNJ_props u hu).1.differentiableAt (hN_J_open.mem_nhds hwNJ)
      have hev : invG_u u =ᶠ[𝓝 w] (fun v => (spectralStieltjes (ts.σ_u u) v)⁻¹) := by
        filter_upwards [hN_J_open.mem_nhds hwNJ] with v hv
        exact hinvG_eq_NJ v hv
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hd := (hH_props u hu).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hwB)
      have hev : invG_u u =ᶠ[𝓝 w] H_u u := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hwB] with v hv
        dsimp [invG_u]; rw [if_pos hv]
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hinvG_bd : ∀ w ∈ W, ‖invG_u u w‖ ≤ M₁ := by
    intro w hw
    rcases hw with hwNJ | hwB
    · rw [hinvG_eq_NJ w hwNJ]
      exact ((hNJ_props u hu).2.1 w hwNJ).trans (le_max_right _ _)
    · simp only [invG_u, hwB, ↓reduceIte]
      exact ((hH_props u hu).2.2.1 w hwB).trans (le_max_left _ _)
  have hmu_in_B : (Real.cosh (m u) : ℂ) ∈ Metric.ball (w₀ : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hmu_in_D : (m u : ℂ) ∈ D := by
    -- Real segment between `m u₀` and `m u` maps into `B_r(w₀) ⊆ W`, hence stays in `D`!
    have hseg_mu : ∀ s ∈ Set.Icc (min (m u) (m u₀)) (max (m u) (m u₀)), (s : ℂ) ∈ preW := by
      intro s hs
      show Complex.cosh (s : ℂ) ∈ W
      rw [← Complex.ofReal_cosh]
      refine Or.inr ?_
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hs_pos : 0 < s := lt_of_lt_of_le (lt_min (hm_pos u hu_pos) (hm_pos u₀ hu₀)) hs.1
      have hcosh_betw : min (Real.cosh (m u)) w₀ ≤ Real.cosh s ∧
          Real.cosh s ≤ max (Real.cosh (m u)) w₀ := by
        constructor
        · rcases le_total (m u) (m u₀) with hle | hle
          · rw [min_eq_left hle] at hs
            have : Real.cosh (m u) ≤ Real.cosh s :=
              Real.cosh_le_cosh.mpr (by rw [abs_of_pos (hm_pos u hu_pos), abs_of_pos hs_pos]; exact hs.1)
            exact (min_le_left _ _).trans this
          · rw [min_eq_right hle] at hs
            have : w₀ ≤ Real.cosh s :=
              Real.cosh_le_cosh.mpr (by rw [abs_of_pos (hm_pos u₀ hu₀), abs_of_pos hs_pos]; exact hs.1)
            exact (min_le_right _ _).trans this
        · rcases le_total (m u) (m u₀) with hle | hle
          · rw [max_eq_right hle] at hs
            have : Real.cosh s ≤ w₀ :=
              Real.cosh_le_cosh.mpr (by rw [abs_of_pos hs_pos, abs_of_pos (hm_pos u₀ hu₀)]; exact hs.2)
            exact this.trans (le_max_right _ _)
          · rw [max_eq_left hle] at hs
            have : Real.cosh s ≤ Real.cosh (m u) :=
              Real.cosh_le_cosh.mpr (by rw [abs_of_pos hs_pos, abs_of_pos (hm_pos u hu_pos)]; exact hs.2)
            exact this.trans (le_max_left _ _)
      have hc' := abs_le.mp hc_cl
      rw [abs_lt]
      constructor
      · have : w₀ - r / 4 ≤ min (Real.cosh (m u)) w₀ := le_min (by linarith) (by linarith)
        linarith [hcosh_betw.1]
      · have : max (Real.cosh (m u)) w₀ ≤ w₀ + r / 4 := max_le (by linarith) (by linarith)
        linarith [hcosh_betw.2]
    have hconn_seg : IsPreconnected ((fun s : ℝ => (s : ℂ)) '' Set.Icc (min (m u) (m u₀)) (max (m u) (m u₀))) :=
      isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
    have hmu₀_in_D : (m u₀ : ℂ) ∈ D := hseg_sub_D (m u₀) ⟨(hm_pos u₀ hu₀).le, le_rfl⟩
    have hD_eq : connectedComponentIn preW (m u₀ : ℂ) = D :=
      (connectedComponentIn_eq hmu₀_in_D).symm
    rw [← hD_eq]
    exact hconn_seg.subset_connectedComponentIn
      ⟨m u₀, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact hseg_mu s hs)
      ⟨m u, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
  refine ⟨?_, ?_, ?_, hmu_in_D, ?_, ?_⟩
  · -- DifferentiableOn ℂ (F_u u) D
    intro z hz
    exact ((hinvG_diff.differentiableAt (hW_open.mem_nhds (hD_sub_preW hz))).comp z
      Complex.differentiable_cosh.differentiableAt).differentiableWithinAt
  · -- Uniform bound `‖F_u u z‖ ≤ M₁`
    intro z hz
    exact hinvG_bd (Complex.cosh z) (hD_sub_preW hz)
  · -- Agreement with `(stieltjesSeries)⁻¹` when `|z.re| < m u`
    intro z hz hz_re
    rw [stieltjesSeries_eq_spectralStieltjes ts hu_pos hz_re]
    have hcosh_ne : (Real.cosh (m u) : ℂ) - Complex.cosh z ≠ 0 := by
      intro h0
      have hre : (Complex.cosh z).re = Real.cosh (m u) := by
        have := congrArg Complex.re (sub_eq_zero.mp h0)
        simpa using this.symm
      have hre_le : (Complex.cosh z).re ≤ Real.cosh z.re := by
        have hcr : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
          rw [Complex.cosh, Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.exp_re]
          simp only [Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.cosh_eq]
          ring
        rw [hcr]
        have hcos : Real.cos z.im ≤ 1 := Real.cos_le_one _
        nlinarith [Real.cosh_pos z.re]
      have hlt : Real.cosh z.re < Real.cosh (m u) :=
        Real.cosh_lt_cosh.mpr (by rw [abs_of_pos (hm_pos u hu_pos)]; exact hz_re)
      linarith
    rcases hD_sub_preW hz with hwNJ | hwB
    · exact hinvG_eq_NJ (Complex.cosh z) hwNJ
    · dsimp [F_u, invG_u]; rw [if_pos hwB]
      exact (hH_props u hu).2.2.2 (Complex.cosh z) hwB hcosh_ne
  · -- `F_u u (m u) = 0`
    dsimp [F_u, invG_u]
    rw [← Complex.ofReal_cosh, if_pos hmu_in_B]
    simp [H_u]
  · -- `deriv (F_u u) (m u) = -(Z_f u)⁻¹`
    have hev : F_u u =ᶠ[𝓝 (m u : ℂ)] (fun z => H_u u (Complex.cosh z)) := by
      have hopen : IsOpen (Complex.cosh ⁻¹' Metric.ball (w₀ : ℂ) r) :=
        Metric.isOpen_ball.preimage Complex.continuous_cosh
      have hmem : (m u : ℂ) ∈ Complex.cosh ⁻¹' Metric.ball (w₀ : ℂ) r := by
        simpa [← Complex.ofReal_cosh] using hmu_in_B
      filter_upwards [hopen.mem_nhds hmem] with z hz
      dsimp [F_u, invG_u]; rw [if_pos (Set.mem_preimage.mp hz)]
    rw [hev.deriv_eq]
    -- Compute `HasDerivAt (H_u u) (-((Z_f u * sinh m u)⁻¹)) (cosh m u)`
    set A : ℂ := ((ts.σ_u u {m u}).toReal : ℂ) * (Real.sinh (m u) : ℂ)
    have hZ_ne : ((ts.σ_u u {m u}).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ts.σ_u_atom_pos u hu_pos).ne'
    have hsinh_ne : (Real.sinh (m u) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (hm_pos u hu_pos)).ne'
    have hA_ne : A ≠ 0 := mul_ne_zero hZ_ne hsinh_ne
    have hR_at : DifferentiableAt ℂ (R_u u) (Real.cosh (m u) : ℂ) :=
      (hR_holo_and_bd u hu).1.differentiableAt
        ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by
          change ((Real.cosh (m u) : ℂ)).re < w₀ + η₀ / 2
          rw [Complex.ofReal_re]
          have hr_le : r ≤ η₀ / 8 := min_le_left _ _
          linarith [(abs_le.mp hc_cl).2]))
    have hnum_d : HasDerivAt (fun w : ℂ => (Real.cosh (m u) : ℂ) - w) (-1) (Real.cosh (m u) : ℂ) :=
      (hasDerivAt_id _).const_sub (Real.cosh (m u) : ℂ)
    have hden_d : HasDerivAt (fun w : ℂ => A + ((Real.cosh (m u) : ℂ) - w) * R_u u w)
        ((-1) * R_u u (Real.cosh (m u) : ℂ) + 0 * deriv (R_u u) (Real.cosh (m u) : ℂ))
        (Real.cosh (m u) : ℂ) := by
      have hmul := hnum_d.fun_mul hR_at.hasDerivAt
      simpa only [sub_self] using hmul.const_add A
    have hH_d : HasDerivAt (H_u u) (-A⁻¹) (Real.cosh (m u) : ℂ) := by
      have hdiv := hnum_d.div hden_d (by simpa [sub_self] using hA_ne)
      convert hdiv using 1
      simp only [sub_self, zero_mul, add_zero, zero_sub, sub_zero]
      field_simp [hA_ne]
    have hcosh_d : HasDerivAt Complex.cosh (Real.sinh (m u) : ℂ) (m u : ℂ) := by
      rw [Complex.ofReal_sinh]; exact Complex.hasDerivAt_cosh (m u : ℂ)
    have hcomp_d : HasDerivAt (fun z : ℂ => H_u u (Complex.cosh z))
        ((-A⁻¹) * (Real.sinh (m u) : ℂ)) (m u : ℂ) := by
      have hH_d' : HasDerivAt (H_u u) (-A⁻¹) (Complex.cosh (m u : ℂ)) := by
        rwa [← Complex.ofReal_cosh]
      exact hH_d'.comp (m u : ℂ) hcosh_d
    rw [hcomp_d.deriv]
    dsimp [A]
    field_simp [hZ_ne, hsinh_ne]

end ContinuumAnalyticMass
