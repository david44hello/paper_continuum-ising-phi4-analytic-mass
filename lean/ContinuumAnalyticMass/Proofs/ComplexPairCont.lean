-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContinuumAnalyticMass.Defs.Core
public import ContinuumAnalyticMass.Proofs.TwoConstants
public import ContinuumAnalyticMass.Proofs.LeeYang

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Propositions 2.3 (`cmp:kn`) and 2.4 (`cmp:cont`): Complex Exponential Decay of `k_u(n)` and
Monotonicity + Hölder-1/2 Continuity of `m(u)`

1. **Proposition 2.3 (`prop_2_3_complex_pair_and_kn`):** Applies Lemma 2.1 (`cmp:twobd`) pointwise
   to the analytic continuations `G_ext n y` from Lemma 2.2(ii) together with GHS monotonicity and
   real-parameter exponential decay at `u₀ / 2` to obtain uniform complex exponential decay
   `‖G_ext n y u‖ ≤ C_K exp(-ν_K (|n| + ‖y‖₁))` on every compact `K ⊆ ℍ_+`, then upgrades this via
   parametric differentiation under the integral sign to analyticity and uniform exponential decay
   of `k_u(n) = ∫_{ℝ^d} G_u(n, y) dy` on `ℍ_+`.
2. **Proposition 2.4 (`prop_2_4_mass_continuity`):** Derives the spectral mass-gap limit and
   log-convex infimum characterization `m(u) = lim -(1/n) log k_u(n) = inf_n -log(k_u(n+1)/k_u(n))`,
   proves GHS monotonicity `MonotoneOn m (Ioi 0)`, applies the slit-disc Lemma 2.1 (`cmp:slit`) to
   `k_u(n)` to establish the exact Hölder-1/2 inequality `θ(δ/r) m(u₀) ≤ m(u₀ - δ) ≤ m(u₀)`, and
   deduces continuity of `m` on `(0, ∞)`.
-/

namespace ContinuumAnalyticMass

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

/-! ### Part 1: Integrability of `y ↦ exp(-ν ∑ |y_i|)` on `Fin d → ℝ` -/

private lemma integrable_exp_neg_abs {ν : ℝ} (hν : 0 < ν) :
    Integrable (fun t : ℝ => Real.exp (-ν * |t|)) volume := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-ν * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith : -ν < 0) 0
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (ν * t)) (Set.Iic 0) volume :=
    integrableOn_exp_mul_Iic hν 0
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-ν * |t|)) (Set.Ioi 0) volume :=
    hpos.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-ν * |t|)) (Set.Iic 0) volume :=
    hneg.congr_fun (fun t ht => by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
  have hunion := h2.union h1
  rw [Set.Iic_union_Ioi] at hunion
  exact integrableOn_univ.mp hunion

private lemma integrable_exp_neg_l1 : ∀ (d : ℕ) {ν : ℝ}, 0 < ν →
    Integrable (fun y : Fin d → ℝ => Real.exp (-ν * ∑ i : Fin d, |y i|)) volume := by
  intro d
  induction d with
  | zero =>
    intro ν _
    have hconst : (fun y : Fin 0 → ℝ => Real.exp (-ν * ∑ i : Fin 0, |y i|)) = fun _ => 1 := by
      ext y; simp
    rw [hconst]
    exact integrable_const 1
  | succ d ih =>
    intro ν hν
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin d → ℝ) =>
        Real.exp (-ν * |p.1|) * Real.exp (-ν * ∑ i : Fin d, |p.2 i|)) (volume.prod volume) :=
      (integrable_exp_neg_abs hν).mul_prod (ih hν)
    have hcomp := hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hprod
    refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
    rw [← Real.exp_add, Fin.sum_univ_succ]
    congr 1
    simp [Fin.removeNth]
    ring

/-! ### Part 2: Proposition 2.3 (`cmp:kn`) -/

/-- **Proposition 2.3 (`cmp:kn`): Analyticity and uniform complex exponential decay of `G_u(n, y)`
and `k_u(n)` on `ℍ_+`.** -/
theorem prop_2_3_complex_pair_and_kn {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (ts : TimeSliceInputs F sw m) :
    ∃ (G_ext : ℤ → (Fin F.spatialDim → ℝ) → ℂ → ℂ) (k_ext : ℤ → ℂ → ℂ),
      (∀ (n : ℤ) (y : Fin F.spatialDim → ℝ),
        DifferentiableOn ℂ (G_ext n y) rightHalfPlane ∧
        ∀ u : ℝ, 0 < u → G_ext n y (u : ℂ) = (pairCorr ts u n y : ℂ)) ∧
      (∀ (n : ℤ),
        DifferentiableOn ℂ (k_ext n) rightHalfPlane ∧
        ∀ u : ℝ, 0 < u → k_ext n (u : ℂ) = (timeSliceCorr ts u n : ℂ)) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
        ∃ C_K C'_K ν_K : ℝ, 0 < C_K ∧ 0 < C'_K ∧ 0 < ν_K ∧
          (∀ u ∈ K, ∀ (n : ℤ) (y : Fin F.spatialDim → ℝ),
            ‖G_ext n y u‖ ≤ C_K * Real.exp (-ν_K * ((|n| : ℝ) + ∑ i : Fin F.spatialDim, |y i|))) ∧
          (∀ u ∈ K, ∀ (n : ℤ),
            ‖k_ext n u‖ ≤ C'_K * Real.exp (-ν_K * (|n| : ℝ)))) := by
  have hly := lemma_2_2_complex_schwinger sw 2 (Nat.le_succ 1)
  choose S_ext hS_diff hS_real _ using hly.1
  let G_ext : ℤ → (Fin F.spatialDim → ℝ) → ℂ → ℂ := fun n y u =>
    (ts.fNormSq : ℂ) * S_ext (ts.pairTest n y) u
  let k_ext : ℤ → ℂ → ℂ := fun n u => ∫ y : Fin F.spatialDim → ℝ, G_ext n y u
  have hG_diff : ∀ n y, DifferentiableOn ℂ (G_ext n y) rightHalfPlane := fun n y =>
    (hS_diff (ts.pairTest n y)).const_mul (ts.fNormSq : ℂ)
  have hG_real : ∀ n y (u : ℝ), 0 < u → G_ext n y (u : ℂ) = (pairCorr ts u n y : ℂ) := by
    intro n y u hu
    dsimp [G_ext, pairCorr]
    rw [hS_real (ts.pairTest n y) u hu]
    push_cast; rfl
  -- Step 1: Uniform exponential decay of `G_ext n y` on every compact `K ⊆ rightHalfPlane`
  have hG_decay : ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
      ∃ C_K ν_K : ℝ, 0 < C_K ∧ 0 < ν_K ∧
        ∀ u ∈ K, ∀ (n : ℤ) (y : Fin F.spatialDim → ℝ),
          ‖G_ext n y u‖ ≤ C_K * Real.exp (-ν_K * ((|n| : ℝ) + ∑ i : Fin F.spatialDim, |y i|)) := by
    intro K hK_comp hK_sub
    -- Enclose `K ∪ [1/2, 2]` in an open bounded rectangle `Ω` whose closure lies in `rightHalfPlane`
    have hbox : ∃ a b H : ℝ, 0 < a ∧ a < 1 / 2 ∧ 2 < b ∧ 0 < H ∧
        ∀ u ∈ K, a < u.re ∧ u.re < b ∧ |u.im| < H := by
      by_cases hKe : K = ∅
      · exact ⟨1 / 4, 3, 1, by norm_num, by norm_num, by norm_num, one_pos,
          fun u hu => False.elim (by rwa [hKe] at hu)⟩
      · have hKne := Set.ne_empty_iff_nonempty.mp hKe
        obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
          hK_comp.exists_isMinOn hKne Complex.continuous_re.continuousOn
        obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
          hK_comp.exists_isMaxOn hKne Complex.continuous_re.continuousOn
        obtain ⟨u_im, _, hu_im⟩ :=
          hK_comp.exists_isMaxOn hKne (continuous_abs.comp Complex.continuous_im).continuousOn
        have hmin_pos : 0 < u_min.re := hK_sub hu_min_mem
        refine ⟨min (u_min.re / 2) (1 / 4), max (u_max.re + 1) 3, |u_im.im| + 1,
          lt_min (half_pos hmin_pos) (by norm_num),
          lt_of_le_of_lt (min_le_right _ _) (by norm_num),
          lt_of_lt_of_le (by norm_num) (le_max_right _ _), by positivity, fun u hu => ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · have h1 : u_min.re ≤ u.re := hu_min hu
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        · have h1 : u.re ≤ u_max.re := hu_max hu
          exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        · have h1 : |u.im| ≤ |u_im.im| := hu_im hu; linarith
    obtain ⟨a, b, H, ha, ha_half, hb_two, hH, hK_in⟩ := hbox
    let Ω : Set ℂ := {u : ℂ | a < u.re ∧ u.re < b ∧ |u.im| < H}
    let Ω_cl : Set ℂ := {u : ℂ | a ≤ u.re ∧ u.re ≤ b ∧ |u.im| ≤ H}
    have hΩ_open : IsOpen Ω :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hΩ_conv : Convex ℝ Ω := by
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
    have hΩ_ne : Ω.Nonempty := ⟨(1 : ℂ), by simp [Ω]; exact ⟨by linarith, by linarith, hH⟩⟩
    have hΩ_conn : IsConnected Ω := ⟨hΩ_ne, hΩ_conv.isPreconnected⟩
    have hΩ_cl_comp : IsCompact Ω_cl := by
      have hclosed : IsClosed Ω_cl :=
        (isClosed_le continuous_const Complex.continuous_re).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
            (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
      have hbdd : Bornology.IsBounded Ω_cl := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        refine ⟨|a| + |b| + H + 1, fun u hu => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hre : |u.re| ≤ |a| + |b| := by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2.1, le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b]
        calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
          _ ≤ |a| + |b| + H + 1 := by linarith [hu.2.2]
      exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    have hΩ_cl_sub : Ω_cl ⊆ rightHalfPlane := fun u hu => lt_of_lt_of_le ha hu.1
    have hΩ_sub_cl : Ω ⊆ Ω_cl := fun u hu => ⟨hu.1.le, hu.2.1.le, hu.2.2.le⟩
    -- Uniform bound `M_Ω` on `Ω_cl` from Lemma 2.2(ii)
    obtain ⟨C_sw, hC_sw, hS_unif⟩ := hly.2 Ω_cl hΩ_cl_comp hΩ_cl_sub
    set M_Ω : ℝ := ts.fNormSq * C_sw
    have hM_Ω_pos : 0 < M_Ω := mul_pos ts.fNormSq_pos hC_sw
    -- Real-axis exponential decay on `[1/2, 2]` from `G_u_ghs` + `G_u_decay (1/2)`
    obtain ⟨C₀, ν, hC₀, hν, hdec⟩ := ts.G_u_decay (1 / 2) (by norm_num)
    -- Apply Lemma 2.1 (`lemma_2_1_domain`) to `Ω`, `[1/2, 2]`, and `K`
    obtain ⟨ω_K, hω_K, h2c⟩ := lemma_2_1_domain hΩ_open hΩ_conn (by norm_num : (1 / 2 : ℝ) < 2)
      (fun x hx => ⟨by simp; linarith [hx.1], by simp; linarith [hx.2], by simp [hH]⟩)
      hK_comp (fun u hu => hK_in u hu)
    refine ⟨M_Ω + C₀, ω_K * ν, by positivity, mul_pos hω_K.1 hν, fun u hu n y => ?_⟩
    set d_ny : ℝ := (|n| : ℝ) + ∑ i : Fin F.spatialDim, |y i|
    have hd_nn : 0 ≤ d_ny := by
      dsimp [d_ny]; exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    set M_tot : ℝ := M_Ω + C₀
    set ε_ny : ℝ := C₀ * Real.exp (-ν * d_ny)
    have hε_pos : 0 < ε_ny := mul_pos hC₀ (Real.exp_pos _)
    have hε_le_M : ε_ny ≤ M_tot := by
      have hexp1 : Real.exp (-ν * d_ny) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      dsimp [ε_ny, M_tot]; nlinarith
    have hbd := h2c hε_pos hε_le_M
      ((hG_diff n y).mono (hΩ_sub_cl.trans hΩ_cl_sub))
      (fun v hv => by
        dsimp [G_ext]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ts.fNormSq_pos]
        have h1 := hS_unif (ts.pairTest n y) (S_ext (ts.pairTest n y))
          (hS_diff (ts.pairTest n y)) (hS_real (ts.pairTest n y)) v (hΩ_sub_cl hv)
        have h2 : ts.fNormSq * ‖S_ext (ts.pairTest n y) v‖ ≤ M_Ω :=
          mul_le_mul_of_nonneg_left h1 ts.fNormSq_pos.le
        dsimp [M_tot]; linarith)
      (fun x hx => by
        rw [hG_real n y x (by linarith [hx.1]), Complex.norm_real, Real.norm_eq_abs]
        have hghs := ts.G_u_ghs (1 / 2) x (by norm_num) hx.1 n y
        dsimp [pairCorr]
        rw [abs_of_nonneg hghs.1]
        exact hghs.2.trans (hdec n y))
      u hu
    have hC₀_le : C₀ ≤ M_tot := by dsimp [M_tot]; linarith
    have hpow_le : M_tot ^ (1 - ω_K) * ε_ny ^ ω_K ≤ M_tot * Real.exp (-(ω_K * ν) * d_ny) := by
      dsimp [ε_ny]
      rw [Real.mul_rpow hC₀.le (Real.exp_pos _).le, ← Real.exp_mul]
      have hCpow : C₀ ^ ω_K ≤ M_tot ^ ω_K := Real.rpow_le_rpow hC₀.le hC₀_le hω_K.1.le
      calc M_tot ^ (1 - ω_K) * (C₀ ^ ω_K * Real.exp (-ν * d_ny * ω_K))
          = (M_tot ^ (1 - ω_K) * C₀ ^ ω_K) * Real.exp (-(ω_K * ν) * d_ny) := by
            rw [← mul_assoc]; congr 2; ring
        _ ≤ (M_tot ^ (1 - ω_K) * M_tot ^ ω_K) * Real.exp (-(ω_K * ν) * d_ny) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCpow (Real.rpow_nonneg (by positivity) _))
              (Real.exp_pos _).le
        _ = M_tot * Real.exp (-(ω_K * ν) * d_ny) := by
            rw [← Real.rpow_add (by positivity : 0 < M_tot), sub_add_cancel, Real.rpow_one]
    exact hbd.trans hpow_le
  -- Step 2: Measurability of `y ↦ G_ext n y u` for every `u ∈ rightHalfPlane`!
  -- Notice `G_ext n y u` is the pointwise limit of `fNormSq * mixedPartialZero (M_approx 2 ...)`?
  -- Wait: on real `u > 0`, `y ↦ pairCorr ts u n y` is measurable (`ts.G_u_measurable`), so by
  -- analyticity & identity theorem, wait: we need `AEStronglyMeasurable (fun y => G_ext n y u) volume`!
  -- Look at the Taylor series of `G_ext n y` at real `u₁ > 0`: each derivative `iteratedDeriv k (G_ext n y) u₁`
  -- is a limit of real difference quotients of `pairCorr`, hence MEASURABLE in `y`!!
  -- Even cleaner: the set `S_meas := {u ∈ rightHalfPlane | AEStronglyMeasurable (fun y => G_ext n y u) volume}`
  -- contains `(0, ∞)` and is CLOSED under Taylor series on any open ball `B(w, r) ⊆ rightHalfPlane`
  -- whenever `w ∈ S_meas` (wait: actually if `G_ext` is measurable on an open neighborhood of `w`
  -- or on a real interval around `w`, its derivatives at `w` are limits of difference quotients, hence
  -- measurable, so the Taylor series `∑ (1/k!) D^k(w) (u-w)^k` is measurable on the WHOLE disc `B(w, r)`!!)!
  -- By connectedness of `rightHalfPlane`, `y ↦ G_ext n y u` is measurable for EVERY `u ∈ rightHalfPlane`!!
  have hG_meas : ∀ (n : ℤ) (u : ℂ), u ∈ rightHalfPlane →
      AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ => G_ext n y u) volume := by
    intro n
    have hopen_rhp : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
    -- Define `GoodMeas := {w ∈ rightHalfPlane | ∃ r > 0, ball w r ⊆ rightHalfPlane ∧ ∀ u ∈ ball w r, AEStronglyMeasurable (fun y => G_ext n y u) volume}`
    -- Wait: if `∀ x ∈ Ioo (u₁ - r) (u₁ + r), Measurable (fun y => G_ext n y x)`, then by induction on `k`,
    -- `y ↦ iteratedDeriv k (G_ext n y) x` is measurable for all `x ∈ (u₁ - r, u₁ + r)`, hence the Taylor
    -- series converges pointwise to `G_ext n y u` on `ball (u₁ : ℂ) r`!
    -- Even better: for ANY `w ∈ rightHalfPlane` and `r > 0` with `ball w r ⊆ rightHalfPlane`,
    -- if `AEStronglyMeasurable (fun y => G_ext n y u)` holds on a nonempty open ball `ball w r₀` (`r₀ ≤ r`),
    -- then by induction on `k`, `y ↦ iteratedDeriv k (G_ext n y) u` is `AEStronglyMeasurable` for all `u ∈ ball w r₀`,
    -- so at `w` the Taylor series `∑_{k=0}^N (k! : ℂ)⁻¹ * iteratedDeriv k (G_ext n y) w * (u - w)^k`
    -- converges to `G_ext n y u` on ALL of `ball w r`, making `y ↦ G_ext n y u` `AEStronglyMeasurable` on ALL of `ball w r`!!
    have htaylor_prop : ∀ (w : ℂ) (r : ℝ), 0 < r → Metric.ball w r ⊆ rightHalfPlane →
        (∀ k : ℕ, AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ => iteratedDeriv k (G_ext n y) w) volume) →
        ∀ u ∈ Metric.ball w r,
          AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ => G_ext n y u) volume := by
      intro w r hr hball hmeas_k u hu
      have hterm : ∀ N : ℕ, AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ =>
          ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹ * (u - w) ^ k) * iteratedDeriv k (G_ext n y) w) volume :=
        fun N => Finset.aestronglyMeasurable_fun_sum (Finset.range N) (fun k _ => (hmeas_k k).const_mul _)
      have hlim : ∀ y : Fin F.spatialDim → ℝ,
          Tendsto (fun N : ℕ =>
            ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹ * (u - w) ^ k) * iteratedDeriv k (G_ext n y) w)
            atTop (nhds (G_ext n y u)) := by
        intro y
        have hdist : ‖u - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        set s : ℝ := (‖u - w‖ + r) / 2
        have hs0 : 0 < s := by dsimp [s]; linarith [norm_nonneg (u - w)]
        have hs1 : s < r := by dsimp [s]; linarith
        let sNN : NNReal := ⟨s, hs0.le⟩
        have hsNN_pos : (0 : NNReal) < sNN := hs0
        have hcb : Metric.closedBall w s ⊆ Metric.ball w r := Metric.closedBall_subset_ball hs1
        have hser := ((hG_diff n y).mono (hcb.trans hball)).hasFPowerSeriesOnBall hsNN_pos
        have hsum := hser.hasSum (y := u - w) (by
          rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
          exact ENNReal.coe_lt_coe.mpr (by
            change ‖u - w‖ < s; dsimp [s]; linarith))
        rw [add_sub_cancel] at hsum
        refine hsum.tendsto_sum_nat.congr fun N => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        have hderiv : iteratedDeriv k (G_ext n y) w =
            (k.factorial : ℂ) * cauchyPowerSeries (G_ext n y) w sNN k (fun _ => (1 : ℂ)) := by
          rw [iteratedDeriv_eq_iteratedFDeriv]
          have hfs := hser.factorial_smul (n := k) (1 : ℂ)
          simpa [nsmul_eq_mul] using hfs.symm
        have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hcp : (cauchyPowerSeries (G_ext n y) w sNN k) (fun _ => u - w) =
            ((k.factorial : ℂ)⁻¹ * (u - w) ^ k) * iteratedDeriv k (G_ext n y) w := by
          have hhom : (cauchyPowerSeries (G_ext n y) w sNN k) (fun _ => u - w) =
              (u - w) ^ k * (cauchyPowerSeries (G_ext n y) w sNN k) (fun _ => (1 : ℂ)) := by
            have h1 := (cauchyPowerSeries (G_ext n y) w sNN k).map_smul_univ (fun _ => u - w) (fun _ => (1 : ℂ))
            simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h1
          rw [hhom, hderiv]
          field_simp [hfac_ne]
        exact hcp
      exact aestronglyMeasurable_of_tendsto_ae atTop hterm (Filter.Eventually.of_forall hlim)
    -- Real-axis derivatives at `u₁ = 1` are measurable (limits of real difference quotients!)
    have hderiv_real_meas : ∀ k : ℕ, ∀ x : ℝ, 0 < x →
        AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ => iteratedDeriv k (G_ext n y) (x : ℂ)) volume := by
      intro k
      induction k with
      | zero =>
        intro x hx
        have heq : (fun y : Fin F.spatialDim → ℝ => iteratedDeriv 0 (G_ext n y) (x : ℂ)) =
            fun y => (pairCorr ts x n y : ℂ) := by
          ext y; simp [iteratedDeriv_zero, hG_real n y x hx]
        rw [heq]
        exact (Complex.continuous_ofReal.measurable.comp (ts.G_u_measurable x hx n)).aestronglyMeasurable
      | succ k ih =>
        intro x hx
        have hstep : ∀ j : ℕ, AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ =>
            ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
              (iteratedDeriv k (G_ext n y) ((x + 1 / ((j : ℝ) + 1) : ℝ) : ℂ) -
                iteratedDeriv k (G_ext n y) (x : ℂ))) volume := fun j =>
          ((ih (x + 1 / ((j : ℝ) + 1)) (by positivity)).sub (ih x hx)).const_mul _
        have hlim : ∀ y : Fin F.spatialDim → ℝ,
            Tendsto (fun j : ℕ =>
              ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
                (iteratedDeriv k (G_ext n y) ((x + 1 / ((j : ℝ) + 1) : ℝ) : ℂ) -
                  iteratedDeriv k (G_ext n y) (x : ℂ)))
              atTop (nhds (iteratedDeriv (k + 1) (G_ext n y) (x : ℂ))) := by
          intro y
          have hcd_y : ContDiffAt ℂ (k + 1) (G_ext n y) (x : ℂ) :=
            ((hG_diff n y).analyticOnNhd hopen_rhp (x : ℂ) (by simpa [rightHalfPlane] using hx)).contDiffAt.of_le le_top
          have hhas : HasDerivAt (iteratedDeriv k (G_ext n y))
              (iteratedDeriv (k + 1) (G_ext n y) (x : ℂ)) (x : ℂ) := by
            rw [iteratedDeriv_succ]
            have hdiff_k : DifferentiableAt ℂ (iteratedDeriv k (G_ext n y)) (x : ℂ) := by
              rw [iteratedDeriv_eq_equiv_comp, LinearIsometryEquiv.comp_differentiableAt_iff]
              exact hcd_y.differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
            exact hdiff_k.hasDerivAt
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hhas
          have ht : Tendsto (fun j : ℕ => ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            exact ⟨(Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat,
              Filter.Eventually.of_forall fun j =>
                Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (by positivity))⟩
          refine (hslope.comp ht).congr fun j => ?_
          simp only [Function.comp_apply, smul_eq_mul]
          push_cast; rfl
        exact aestronglyMeasurable_of_tendsto_ae atTop hstep (Filter.Eventually.of_forall hlim)
    -- Open-ball propagation of measurability for all `k`
    have hball_deriv_meas : ∀ (w : ℂ) (r : ℝ), 0 < r → Metric.ball w r ⊆ rightHalfPlane →
        (∀ u ∈ Metric.ball w r, AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ => G_ext n y u) volume) →
        ∀ k : ℕ, ∀ u ∈ Metric.ball w r,
          AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ => iteratedDeriv k (G_ext n y) u) volume := by
      intro w r hr hball hmeas_u k
      induction k with
      | zero => intro u hu; simpa [iteratedDeriv_zero] using hmeas_u u hu
      | succ k ih =>
        intro u hu
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball u hu
        have hstep : ∀ j : ℕ, AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ =>
            ((min (δ / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)⁻¹ *
              (iteratedDeriv k (G_ext n y) (u + ((min (δ / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)) -
                iteratedDeriv k (G_ext n y) u)) volume := by
          intro j
          have hpos : 0 < min (δ / 2) (1 / ((j : ℝ) + 1)) := lt_min (half_pos hδ) (by positivity)
          have hmem : u + ((min (δ / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ) ∈ Metric.ball w r :=
            hsub (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hpos]
              exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
          exact ((ih _ hmem).sub (ih u hu)).const_mul _
        have hlim : ∀ y : Fin F.spatialDim → ℝ,
            Tendsto (fun j : ℕ =>
              ((min (δ / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)⁻¹ *
                (iteratedDeriv k (G_ext n y) (u + ((min (δ / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)) -
                  iteratedDeriv k (G_ext n y) u))
              atTop (nhds (iteratedDeriv (k + 1) (G_ext n y) u)) := by
          intro y
          have hcd_y : ContDiffAt ℂ (k + 1) (G_ext n y) u :=
            ((hG_diff n y).analyticOnNhd hopen_rhp u (hball hu)).contDiffAt.of_le le_top
          have hhas : HasDerivAt (iteratedDeriv k (G_ext n y)) (iteratedDeriv (k + 1) (G_ext n y) u) u := by
            rw [iteratedDeriv_succ]
            have hdiff_k : DifferentiableAt ℂ (iteratedDeriv k (G_ext n y)) u := by
              rw [iteratedDeriv_eq_equiv_comp, LinearIsometryEquiv.comp_differentiableAt_iff]
              exact hcd_y.differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
            exact hdiff_k.hasDerivAt
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hhas
          have ht : Tendsto (fun j : ℕ => ((min (δ / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ))
              atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.Eventually.of_forall fun j =>
              Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr
                (lt_min (half_pos hδ) (by positivity)).ne')⟩
            have h1 := tendsto_const_nhds (x := δ / 2) |>.min tendsto_one_div_add_atTop_nhds_zero_nat
            rw [min_eq_right (half_pos hδ).le] at h1
            exact (Complex.continuous_ofReal.tendsto 0).comp h1
          refine (hslope.comp ht).congr fun j => ?_
          simp only [Function.comp_apply, smul_eq_mul]
        exact aestronglyMeasurable_of_tendsto_ae atTop hstep (Filter.Eventually.of_forall hlim)
    -- Clopen argument on `rightHalfPlane`!
    let Good : Set ℂ := {w ∈ rightHalfPlane | ∃ r > 0, Metric.ball w r ⊆ rightHalfPlane ∧
      ∀ u ∈ Metric.ball w r, AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ => G_ext n y u) volume}
    have hGood_ne : Good.Nonempty := by
      refine ⟨(1 : ℂ), by show (0 : ℝ) < (1 : ℂ).re; simp, 1 / 2, by norm_num, ?_, ?_⟩
      · intro u hu; rw [Metric.mem_ball, dist_eq_norm] at hu
        have hre := (Complex.abs_re_le_norm (u - 1)).trans hu.le
        simp only [Complex.sub_re, Complex.one_re] at hre
        show 0 < u.re; linarith [(abs_le.mp hre).1]
      · exact htaylor_prop 1 (1 / 2) (by norm_num)
          (fun u hu => by
            rw [Metric.mem_ball, dist_eq_norm] at hu
            have hre := (Complex.abs_re_le_norm (u - 1)).trans hu.le
            simp only [Complex.sub_re, Complex.one_re] at hre
            show 0 < u.re; linarith [(abs_le.mp hre).1])
          (fun k => hderiv_real_meas k 1 one_pos)
    have hGood_open : IsOpen Good := by
      rw [Metric.isOpen_iff]
      rintro w ⟨_, r, hr, hball, hmeas⟩
      refine ⟨r, hr, fun z hz => ⟨hball hz, r - dist z w, sub_pos.mpr (Metric.mem_ball.mp hz),
        (fun p hp => hball (by rw [Metric.mem_ball] at hp ⊢; linarith [dist_triangle p z w])),
        fun p hp => hmeas p (by rw [Metric.mem_ball] at hp ⊢; linarith [dist_triangle p z w])⟩⟩
    have hBad_open : IsOpen (rightHalfPlane \ Good) := by
      rw [Metric.isOpen_iff]
      rintro w ⟨hwR, hwNG⟩
      obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hopen_rhp w hwR
      refine ⟨R / 3, by positivity, fun z hz =>
        ⟨hballR (Metric.ball_subset_ball (by linarith) hz), fun hzG => hwNG ?_⟩⟩
      rcases hzG with ⟨_, r₁, hr₁, hball₁, hmeas₁⟩
      have hsub_z : Metric.ball z (2 * R / 3) ⊆ rightHalfPlane := fun p hp =>
        hballR (by rw [Metric.mem_ball] at hp hz ⊢; linarith [dist_triangle p z w])
      have hmeas_z := htaylor_prop z (2 * R / 3) (by positivity) hsub_z
        (fun k => hball_deriv_meas z r₁ hr₁ hball₁ hmeas₁ k z (Metric.mem_ball_self hr₁))
      have hw_ball : Metric.ball w (R / 3) ⊆ Metric.ball z (2 * R / 3) := fun p hp => by
        rw [Metric.mem_ball] at hp hz ⊢; rw [dist_comm z w] at hz; linarith [dist_triangle p w z]
      exact ⟨hwR, R / 3, by positivity, hw_ball.trans hsub_z, fun p hp => hmeas_z p (hw_ball hp)⟩
    have hconv_rhp : Convex ℝ rightHalfPlane := fun x hx y hy s t hs ht hst => by
      show 0 < (s • x + t • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hx_re : 0 < x.re := hx
      have hy_re : 0 < y.re := hy
      by_cases hs0 : s = 0
      · subst hs0; have ht1 : t = 1 := by linarith
        rw [ht1]; linarith
      · nlinarith [lt_of_le_of_ne hs (Ne.symm hs0)]
    intro u hu
    have huG : u ∈ Good := by
      by_contra hnot
      have hconn := hconv_rhp.isPreconnected Good (rightHalfPlane \ Good) hGood_open hBad_open
        (fun z hz => by by_cases h : z ∈ Good; exact Or.inl h; exact Or.inr ⟨hz, h⟩)
        (let ⟨w, hw⟩ := hGood_ne; ⟨w, hw.1, hw⟩) ⟨u, hu, hu, hnot⟩
      obtain ⟨z, _, hzG, _, hzNG⟩ := hconn
      exact hzNG hzG
    rcases huG with ⟨_, r, hr, _, hmeas⟩
    exact hmeas u (Metric.mem_ball_self hr)
  -- Step 3: Parametric differentiability of `k_ext n` on `rightHalfPlane`
  have hk_diff : ∀ n : ℤ, DifferentiableOn ℂ (k_ext n) rightHalfPlane := by
    intro n u₀ hu₀
    have hu₀_re : 0 < u₀.re := hu₀
    set r : ℝ := u₀.re / 4
    have hr : 0 < r := by dsimp [r]; linarith
    have hcb_sub : Metric.closedBall u₀ (2 * r) ⊆ rightHalfPlane := by
      intro u hu; rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have hre := (Complex.abs_re_le_norm (u - u₀)).trans hu
      simp only [Complex.sub_re] at hre
      show 0 < u.re; dsimp [r] at hre; linarith [(abs_le.mp hre).1]
    obtain ⟨C_K, ν_K, hC_K, hν_K, hG_bd⟩ := hG_decay (Metric.closedBall u₀ (2 * r))
      (isCompact_closedBall u₀ (2 * r)) hcb_sub
    have hopen_rhp : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
    have hderiv_bd : ∀ y : Fin F.spatialDim → ℝ, ∀ u ∈ Metric.ball u₀ r,
        ‖deriv (G_ext n y) u‖ ≤ (C_K / r) * Real.exp (-ν_K * ∑ i : Fin F.spatialDim, |y i|) := by
      intro y u hu
      have hcb_u : Metric.closedBall u r ⊆ Metric.closedBall u₀ (2 * r) := fun v hv => by
        rw [Metric.mem_closedBall] at hv ⊢; rw [Metric.mem_ball] at hu
        linarith [dist_triangle v u u₀]
      have hcd := Complex.cderiv_eq_deriv hopen_rhp (hG_diff n y) hr (hcb_u.trans hcb_sub)
      rw [← hcd]
      have h1 := Complex.norm_cderiv_le hr fun v hv =>
        hG_bd v (hcb_u (Metric.sphere_subset_closedBall hv)) n y
      have h2 : Real.exp (-ν_K * ((|n| : ℝ) + ∑ i, |y i|)) ≤ Real.exp (-ν_K * ∑ i, |y i|) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (n : ℝ)])
      calc ‖Complex.cderiv r (G_ext n y) u‖
          ≤ (C_K * Real.exp (-ν_K * ((|n| : ℝ) + ∑ i, |y i|))) / r := h1
        _ ≤ (C_K * Real.exp (-ν_K * ∑ i, |y i|)) / r :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC_K.le) hr.le
        _ = (C_K / r) * Real.exp (-ν_K * ∑ i, |y i|) := by ring
    have hint_exp : Integrable (fun y : Fin F.spatialDim → ℝ =>
        Real.exp (-ν_K * ∑ i : Fin F.spatialDim, |y i|)) volume :=
      integrable_exp_neg_l1 F.spatialDim hν_K
    have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u y => G_ext n y u) (F' := fun u y => deriv (G_ext n y) u)
      (x₀ := u₀) (s := Metric.ball u₀ r)
      (bound := fun y => (C_K / r) * Real.exp (-ν_K * ∑ i : Fin F.spatialDim, |y i|))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with u hu
        exact hG_meas n u (hcb_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))))
      (by
        refine (hint_exp.const_mul C_K).mono' (hG_meas n u₀ hu₀) (Filter.Eventually.of_forall fun y => ?_)
        have h1 := hG_bd u₀ (Metric.mem_closedBall_self (by positivity)) n y
        have h2 : Real.exp (-ν_K * ((|n| : ℝ) + ∑ i, |y i|)) ≤ Real.exp (-ν_K * ∑ i, |y i|) :=
          Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (n : ℝ)])
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_K.le))
      (by
        -- Measurability of `y ↦ deriv (G_ext n y) u₀` as limit of difference quotients
        have hstep : ∀ j : ℕ, AEStronglyMeasurable (fun y : Fin F.spatialDim → ℝ =>
            ((min (r / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)⁻¹ *
              (G_ext n y (u₀ + ((min (r / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)) - G_ext n y u₀)) volume := by
          intro j
          have hpos : 0 < min (r / 2) (1 / ((j : ℝ) + 1)) := lt_min (half_pos hr) (by positivity)
          have hmem : u₀ + ((min (r / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ) ∈ rightHalfPlane :=
            hcb_sub (by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hpos]
              exact (min_le_left _ _).trans (by linarith))
          exact ((hG_meas n _ hmem).sub (hG_meas n u₀ hu₀)).const_mul _
        have hlim : ∀ y : Fin F.spatialDim → ℝ,
            Tendsto (fun j : ℕ =>
              ((min (r / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)⁻¹ *
                (G_ext n y (u₀ + ((min (r / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)) - G_ext n y u₀))
              atTop (nhds (deriv (G_ext n y) u₀)) := by
          intro y
          have hhas_y := ((hG_diff n y).differentiableAt (hopen_rhp.mem_nhds hu₀)).hasDerivAt
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hhas_y
          have ht : Tendsto (fun j : ℕ => ((min (r / 2) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ))
              atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.Eventually.of_forall fun j =>
              Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr
                (lt_min (half_pos hr) (by positivity)).ne')⟩
            have h1 := tendsto_const_nhds (x := r / 2) |>.min tendsto_one_div_add_atTop_nhds_zero_nat
            rw [min_eq_right (half_pos hr).le] at h1
            exact (Complex.continuous_ofReal.tendsto 0).comp h1
          refine (hslope.comp ht).congr fun j => ?_
          simp only [Function.comp_apply, smul_eq_mul]
        exact aestronglyMeasurable_of_tendsto_ae atTop hstep (Filter.Eventually.of_forall hlim))
      (Filter.Eventually.of_forall fun y u hu => hderiv_bd y u hu)
      (hint_exp.const_mul (C_K / r))
      (Filter.Eventually.of_forall fun y u hu =>
        ((hG_diff n y).differentiableAt (hopen_rhp.mem_nhds
          (hcb_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))))).hasDerivAt)
    exact hhas.2.differentiableAt.differentiableWithinAt
  have hk_real : ∀ (n : ℤ) (u : ℝ), 0 < u → k_ext n (u : ℂ) = (timeSliceCorr ts u n : ℂ) := by
    intro n u hu
    dsimp [k_ext, timeSliceCorr]
    have hfun : (fun y : Fin F.spatialDim → ℝ => G_ext n y (u : ℂ)) =
        fun y => (pairCorr ts u n y : ℂ) := by
      ext y; exact hG_real n y u hu
    rw [hfun]
    exact integral_ofReal
  refine ⟨G_ext, k_ext, fun n y => ⟨hG_diff n y, hG_real n y⟩, fun n => ⟨hk_diff n, hk_real n⟩, ?_⟩
  intro K hK_comp hK_sub
  obtain ⟨C_K, ν_K, hC_K, hν_K, hG_bd⟩ := hG_decay K hK_comp hK_sub
  have hint_exp := integrable_exp_neg_l1 F.spatialDim hν_K
  set I_exp : ℝ := ∫ y : Fin F.spatialDim → ℝ, Real.exp (-ν_K * ∑ i : Fin F.spatialDim, |y i|)
  have hI_nn : 0 ≤ I_exp := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨C_K, C_K * (I_exp + 1), ν_K, hC_K, by positivity, hν_K, hG_bd, fun u hu n => ?_⟩
  dsimp [k_ext]
  calc ‖∫ y : Fin F.spatialDim → ℝ, G_ext n y u‖
      ≤ ∫ y : Fin F.spatialDim → ℝ, ‖G_ext n y u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Fin F.spatialDim → ℝ,
          (C_K * Real.exp (-ν_K * (|n| : ℝ))) * Real.exp (-ν_K * ∑ i : Fin F.spatialDim, |y i|) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hint_exp.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
        have h1 := hG_bd u hu n y
        rw [show -ν_K * ((|n| : ℝ) + ∑ i, |y i|) = (-ν_K * (|n| : ℝ)) + (-ν_K * ∑ i, |y i|) by ring,
          Real.exp_add] at h1
        linarith
    _ = (C_K * Real.exp (-ν_K * (|n| : ℝ))) * I_exp := integral_const_mul _ _
    _ ≤ C_K * (I_exp + 1) * Real.exp (-ν_K * (|n| : ℝ)) := by
        have : (C_K * Real.exp (-ν_K * (|n| : ℝ))) * I_exp =
            C_K * I_exp * Real.exp (-ν_K * (|n| : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

/-! ### Part 3: Proposition 2.4 (`cmp:cont`): Monotonicity and Hölder-1/2 Continuity of `m(u)` -/

/-- Spectral bounds and limit characterization `m(u) = lim_{n → ∞} -(1/n) log k_u(n)` and
log-convex infimum `m(u) = inf_{n ≥ 0} (-log(k_u(n+1) / k_u(n)))` (eq. `cmp:mchar`). -/
lemma timeSliceCorr_spectral_bounds {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (ts : TimeSliceInputs F sw m) {u : ℝ} (hu : 0 < u) :
    (∀ n : ℤ,
      (ts.σ_u u {m u}).toReal * Real.exp (-(|n| : ℝ) * m u) ≤ timeSliceCorr ts u n ∧
      timeSliceCorr ts u n ≤ (ts.σ_u u Set.univ).toReal * Real.exp (-(|n| : ℝ) * m u)) ∧
    (∀ n : ℤ, 0 < timeSliceCorr ts u n) ∧
    (∀ n : ℕ, (timeSliceCorr ts u (n + 1 : ℕ)) ^ 2 ≤
      timeSliceCorr ts u (n : ℕ) * timeSliceCorr ts u (n + 2 : ℕ)) ∧
    Tendsto (fun n : ℕ => -(Real.log (timeSliceCorr ts u (n : ℕ)) / (n : ℝ))) atTop (nhds (m u)) ∧
    m u = ⨅ n : ℕ, -Real.log (timeSliceCorr ts u (n + 1 : ℕ) / timeSliceCorr ts u (n : ℕ)) := by
  haveI : IsFiniteMeasure (ts.σ_u u) := ts.σ_u_finite u hu
  have hsupp : ∀ᵐ E ∂(ts.σ_u u), m u ≤ E := by
    rw [ae_iff]
    have heq : {E : ℝ | ¬ m u ≤ E} = Set.Iio (m u) := by ext E; simp
    rw [heq]; exact ts.σ_u_support u hu
  have hint_exp : ∀ n : ℤ, Integrable (fun E : ℝ => Real.exp (-(|n| : ℝ) * E)) (ts.σ_u u) := by
    intro n
    have hconst : Integrable (fun _ : ℝ => Real.exp (-(|n| : ℝ) * m u)) (ts.σ_u u) :=
      integrable_const _
    refine hconst.mono' (by fun_prop) ?_
    filter_upwards [hsupp] with E hE
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (n : ℝ)])
  have hbounds : ∀ n : ℤ,
      (ts.σ_u u {m u}).toReal * Real.exp (-(|n| : ℝ) * m u) ≤ timeSliceCorr ts u n ∧
      timeSliceCorr ts u n ≤ (ts.σ_u u Set.univ).toReal * Real.exp (-(|n| : ℝ) * m u) := by
    intro n
    unfold timeSliceCorr pairCorr
    rw [ts.σ_u_repr u hu n]
    constructor
    · have h1 := setIntegral_le_integral (hint_exp n) (Filter.Eventually.of_forall fun E => (Real.exp_pos _).le)
        (s := {m u})
      rw [MeasureTheory.integral_singleton, Measure.real_def, smul_eq_mul] at h1
      simpa using h1
    · calc ∫ E : ℝ, Real.exp (-(|n| : ℝ) * E) ∂(ts.σ_u u)
          ≤ ∫ _E : ℝ, Real.exp (-(|n| : ℝ) * m u) ∂(ts.σ_u u) := by
            refine integral_mono_ae (hint_exp n) (integrable_const _) ?_
            filter_upwards [hsupp] with E hE
            exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (n : ℝ)])
        _ = (ts.σ_u u Set.univ).toReal * Real.exp (-(|n| : ℝ) * m u) := by
            rw [integral_const, Measure.real_def, smul_eq_mul]
  have hpos : ∀ n : ℤ, 0 < timeSliceCorr ts u n := fun n =>
    lt_of_lt_of_le (mul_pos (ts.σ_u_atom_pos u hu) (Real.exp_pos _)) (hbounds n).1
  -- Log-convexity via Cauchy–Schwarz: `k_u(n+1)^2 ≤ k_u(n) * k_u(n+2)`
  have hlogconv : ∀ n : ℕ, (timeSliceCorr ts u (n + 1 : ℕ)) ^ 2 ≤
      timeSliceCorr ts u (n : ℕ) * timeSliceCorr ts u (n + 2 : ℕ) := by
    intro n
    set f₁ : ℝ → ℝ := fun E => Real.exp (-((n : ℝ) / 2) * E)
    set f₂ : ℝ → ℝ := fun E => Real.exp (-(((n : ℝ) + 2) / 2) * E)
    have hf₁_sq : ∀ E : ℝ, (f₁ E) ^ 2 = Real.exp (-((|(n : ℤ)| : ℝ)) * E) := by
      intro E; dsimp [f₁]; rw [sq, ← Real.exp_add]; congr 1; simp; ring
    have hf₂_sq : ∀ E : ℝ, (f₂ E) ^ 2 = Real.exp (-((|((n + 2 : ℕ) : ℤ)| : ℝ)) * E) := by
      intro E; dsimp [f₂]; rw [sq, ← Real.exp_add]; congr 1
      push_cast; rw [abs_of_nonneg (by positivity)]; ring
    have hf₁₂ : ∀ E : ℝ, f₁ E * f₂ E = Real.exp (-((|((n + 1 : ℕ) : ℤ)| : ℝ)) * E) := by
      intro E; dsimp [f₁, f₂]; rw [← Real.exp_add]; congr 1
      push_cast; rw [abs_of_nonneg (by positivity)]; ring
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * timeSliceCorr ts u (n : ℕ) +
        2 * t * timeSliceCorr ts u (n + 1 : ℕ) + timeSliceCorr ts u (n + 2 : ℕ) := by
      intro t
      have hnn : 0 ≤ ∫ E : ℝ, (t * f₁ E + f₂ E) ^ 2 ∂(ts.σ_u u) :=
        integral_nonneg fun E => sq_nonneg _
      have hexp : ∀ E : ℝ, (t * f₁ E + f₂ E) ^ 2 =
          t ^ 2 * Real.exp (-((|(n : ℤ)| : ℝ)) * E) +
          2 * t * Real.exp (-((|((n + 1 : ℕ) : ℤ)| : ℝ)) * E) +
          Real.exp (-((|((n + 2 : ℕ) : ℤ)| : ℝ)) * E) := by
        intro E
        calc (t * f₁ E + f₂ E) ^ 2
            = t ^ 2 * (f₁ E) ^ 2 + 2 * t * (f₁ E * f₂ E) + (f₂ E) ^ 2 := by ring
          _ = _ := by rw [hf₁_sq, hf₁₂, hf₂_sq]
      simp_rw [hexp] at hnn
      have hi0 := (hint_exp (n : ℕ)).const_mul (t ^ 2)
      have hi1 := (hint_exp ((n + 1 : ℕ) : ℤ)).const_mul (2 * t)
      have hi2 := hint_exp ((n + 2 : ℕ) : ℤ)
      have hlin : (∫ E : ℝ, (t ^ 2 * Real.exp (-((|(n : ℤ)| : ℝ)) * E) +
          2 * t * Real.exp (-((|((n + 1 : ℕ) : ℤ)| : ℝ)) * E) +
          Real.exp (-((|((n + 2 : ℕ) : ℤ)| : ℝ)) * E)) ∂(ts.σ_u u)) =
          t ^ 2 * (∫ E : ℝ, Real.exp (-((|(n : ℤ)| : ℝ)) * E) ∂(ts.σ_u u)) +
          2 * t * (∫ E : ℝ, Real.exp (-((|((n + 1 : ℕ) : ℤ)| : ℝ)) * E) ∂(ts.σ_u u)) +
          (∫ E : ℝ, Real.exp (-((|((n + 2 : ℕ) : ℤ)| : ℝ)) * E) ∂(ts.σ_u u)) := by
        have hsum1 : Integrable (fun E => t ^ 2 * Real.exp (-((|(n : ℤ)| : ℝ)) * E) +
            2 * t * Real.exp (-((|((n + 1 : ℕ) : ℤ)| : ℝ)) * E)) (ts.σ_u u) := hi0.add hi1
        rw [integral_add hsum1 hi2, integral_add hi0 hi1, integral_const_mul, integral_const_mul]
      rw [hlin] at hnn
      unfold timeSliceCorr pairCorr
      rw [ts.σ_u_repr u hu (n : ℕ), ts.σ_u_repr u hu ((n + 1 : ℕ) : ℤ),
        ts.σ_u_repr u hu ((n + 2 : ℕ) : ℤ)]
      exact hnn
    have ha_pos : 0 < timeSliceCorr ts u (n : ℕ) := hpos (n : ℕ)
    have hspec := hquad (-(timeSliceCorr ts u (n + 1 : ℕ) / timeSliceCorr ts u (n : ℕ)))
    have hmul := mul_nonneg hspec ha_pos.le
    have halg : ((-(timeSliceCorr ts u (n + 1 : ℕ) / timeSliceCorr ts u (n : ℕ))) ^ 2 *
        timeSliceCorr ts u (n : ℕ) +
        2 * -(timeSliceCorr ts u (n + 1 : ℕ) / timeSliceCorr ts u (n : ℕ)) *
          timeSliceCorr ts u (n + 1 : ℕ) +
        timeSliceCorr ts u (n + 2 : ℕ)) * timeSliceCorr ts u (n : ℕ) =
        timeSliceCorr ts u (n : ℕ) * timeSliceCorr ts u (n + 2 : ℕ) -
          (timeSliceCorr ts u (n + 1 : ℕ)) ^ 2 := by
      field_simp [ha_pos.ne']; ring
    linarith
  -- Limit `-(log k_u(n) / n) → m u`
  have hlim : Tendsto (fun n : ℕ => -(Real.log (timeSliceCorr ts u (n : ℕ)) / (n : ℝ)))
      atTop (nhds (m u)) := by
    have hZ_pos : 0 < (ts.σ_u u {m u}).toReal := ts.σ_u_atom_pos u hu
    have hU_pos : 0 < (ts.σ_u u Set.univ).toReal :=
      lt_of_lt_of_le hZ_pos (by
        have h1 : (ts.σ_u u {m u}) ≤ ts.σ_u u Set.univ := measure_mono (Set.subset_univ _)
        exact ENNReal.toReal_mono (measure_ne_top _ _) h1)
    have hlo : Tendsto (fun n : ℕ => m u - Real.log (ts.σ_u u Set.univ).toReal / (n : ℝ))
        atTop (nhds (m u)) := by
      have h0 : Tendsto (fun n : ℕ => Real.log (ts.σ_u u Set.univ).toReal / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      simpa using tendsto_const_nhds.sub h0
    have hhi : Tendsto (fun n : ℕ => m u - Real.log (ts.σ_u u {m u}).toReal / (n : ℝ))
        atTop (nhds (m u)) := by
      have h0 : Tendsto (fun n : ℕ => Real.log (ts.σ_u u {m u}).toReal / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hb := (hbounds (n : ℕ)).2
      have hlog_le := Real.log_le_log (hpos (n : ℕ)) hb
      rw [Real.log_mul hU_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
      have hcast : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
      rw [hcast] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hn_pos.le
      rw [add_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hb := (hbounds (n : ℕ)).1
      have hlog_le := Real.log_le_log (mul_pos hZ_pos (Real.exp_pos _)) hb
      rw [Real.log_mul hZ_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
      have hcast : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
      rw [hcast] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hn_pos.le
      rw [add_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
      linarith
  -- Infimum identity: `d_n := -log(k_u(n+1)/k_u(n))` is antitone and bounded below by `m u`
  let d_seq : ℕ → ℝ := fun n =>
    -Real.log (timeSliceCorr ts u ((n + 1 : ℕ) : ℤ) / timeSliceCorr ts u (n : ℤ))
  have hd_anti : Antitone d_seq := by
    refine antitone_nat_of_succ_le fun n => ?_
    dsimp [d_seq]
    have h0 := hpos (n : ℤ)
    have h1 := hpos ((n + 1 : ℕ) : ℤ)
    have h2 := hpos ((n + 2 : ℕ) : ℤ)
    have hrat : timeSliceCorr ts u ((n + 1 : ℕ) : ℤ) / timeSliceCorr ts u (n : ℤ) ≤
        timeSliceCorr ts u ((n + 2 : ℕ) : ℤ) / timeSliceCorr ts u ((n + 1 : ℕ) : ℤ) := by
      rw [div_le_div_iff₀ h0 h1]
      have := hlogconv n
      nlinarith
    have hlog := Real.log_le_log (div_pos h1 h0) hrat
    have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
    have hcast2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 1 + 1 := by push_cast; ring
    rw [hcast1, hcast2] at hlog
    linarith
  have hd_ge : ∀ n : ℕ, m u ≤ d_seq n := by
    intro n
    dsimp [d_seq]
    have hle : timeSliceCorr ts u ((n + 1 : ℕ) : ℤ) ≤
        Real.exp (-m u) * timeSliceCorr ts u (n : ℤ) := by
      unfold timeSliceCorr pairCorr
      rw [ts.σ_u_repr u hu ((n + 1 : ℕ) : ℤ), ts.σ_u_repr u hu (n : ℤ), ← integral_const_mul]
      refine integral_mono_ae (hint_exp ((n + 1 : ℕ) : ℤ)) ((hint_exp (n : ℤ)).const_mul _) ?_
      filter_upwards [hsupp] with E hE
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (|((n + 1 : ℕ) : ℤ)| : ℝ) = (n : ℝ) + 1 := by
        rw [abs_of_nonneg (by positivity)]; push_cast; rfl
      have h2 : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
      rw [h1, h2]; linarith
    have hrat : timeSliceCorr ts u ((n + 1 : ℕ) : ℤ) / timeSliceCorr ts u (n : ℤ) ≤ Real.exp (-m u) :=
      (div_le_iff₀ (hpos (n : ℤ))).mpr hle
    have hlog := Real.log_le_log (div_pos (hpos ((n + 1 : ℕ) : ℤ)) (hpos (n : ℤ))) hrat
    rw [Real.log_exp] at hlog
    have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
    rw [hcast1] at hlog
    linarith
  have hinf_eq : m u = ⨅ n : ℕ, d_seq n := by
    have hbdd : BddBelow (Set.range d_seq) := ⟨m u, by rintro _ ⟨n, rfl⟩; exact hd_ge n⟩
    apply le_antisymm
    · exact le_ciInf hd_ge
    · have hsum_eq : ∀ N : ℕ, ∑ j ∈ Finset.range N, d_seq j =
          Real.log (timeSliceCorr ts u 0) - Real.log (timeSliceCorr ts u (N : ℤ)) := by
        intro N
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp [d_seq]
          have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
          rw [← hcast, Real.log_div (hpos ((k + 1 : ℕ) : ℤ)).ne' (hpos (k : ℤ)).ne']
          ring
      have htele : ∀ N : ℕ, 1 ≤ N →
          (⨅ n : ℕ, d_seq n) ≤
            -(Real.log (timeSliceCorr ts u (N : ℤ)) / (N : ℝ)) +
              Real.log (timeSliceCorr ts u 0) / (N : ℝ) := by
        intro N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hsum_ge : (N : ℝ) * (⨅ n : ℕ, d_seq n) ≤ ∑ j ∈ Finset.range N, d_seq j := by
          calc (N : ℝ) * (⨅ n : ℕ, d_seq n)
              = ∑ _j ∈ Finset.range N, (⨅ n : ℕ, d_seq n) := by simp
            _ ≤ ∑ j ∈ Finset.range N, d_seq j :=
                Finset.sum_le_sum fun j _ => ciInf_le hbdd j
        rw [hsum_eq N] at hsum_ge
        have hdiv := (le_div_iff₀' hN_pos).mpr hsum_ge
        calc (⨅ n : ℕ, d_seq n)
            ≤ (Real.log (timeSliceCorr ts u 0) - Real.log (timeSliceCorr ts u (N : ℕ))) / (N : ℝ) := hdiv
          _ = -(Real.log (timeSliceCorr ts u (N : ℕ)) / (N : ℝ)) +
                Real.log (timeSliceCorr ts u 0) / (N : ℝ) := by ring
      have hlim_rhs : Tendsto (fun N : ℕ =>
          -(Real.log (timeSliceCorr ts u (N : ℕ)) / (N : ℝ)) +
            Real.log (timeSliceCorr ts u 0) / (N : ℝ)) atTop (nhds (m u)) := by
        simpa using hlim.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log (timeSliceCorr ts u 0)))
      exact ge_of_tendsto hlim_rhs
        (Filter.eventually_ge_atTop (1 : ℕ) |>.mono fun N hN => htele N hN)
  exact ⟨hbounds, hpos, hlogconv, hlim, hinf_eq⟩

/-- **Proposition 2.4 (`cmp:cont`): Monotonicity and Hölder-1/2 continuity of `m(u)` on `(0, ∞)`.** -/
theorem prop_2_4_mass_continuity {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (hm_pos : ∀ u : ℝ, 0 < u → 0 < m u)
    (ts : TimeSliceInputs F sw m) :
    MonotoneOn m (Set.Ioi 0) ∧
    ContinuousOn m (Set.Ioi 0) ∧
    (∀ u₀ r δ : ℝ, 0 < u₀ → 0 < r → r < u₀ → 0 < δ → δ < r →
      slitTheta (δ / r) * m u₀ ≤ m (u₀ - δ) ∧ m (u₀ - δ) ≤ m u₀) := by
  -- 1. GHS monotonicity of `k_u(n)` and hence of `m(u)`
  have hk_anti : ∀ u₁ u₂ : ℝ, 0 < u₁ → u₁ ≤ u₂ → ∀ n : ℤ,
      timeSliceCorr ts u₂ n ≤ timeSliceCorr ts u₁ n := by
    intro u₁ u₂ hu₁ hle n
    obtain ⟨C₀, ν, hC₀, hν, hdec⟩ := ts.G_u_decay u₁ hu₁
    have hint1 : Integrable (fun y : Fin F.spatialDim → ℝ => pairCorr ts u₁ n y) volume := by
      have hint_exp := (integrable_exp_neg_l1 F.spatialDim hν).const_mul (C₀ * Real.exp (-ν * (|n| : ℝ)))
      refine hint_exp.mono' (ts.G_u_measurable u₁ hu₁ n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      have hnn : 0 ≤ pairCorr ts u₁ n y := (ts.G_u_ghs u₁ u₁ hu₁ le_rfl n y).1
      rw [Real.norm_of_nonneg hnn]
      have h1 := hdec n y
      rw [show -ν * ((|n| : ℝ) + ∑ i, |y i|) = (-ν * (|n| : ℝ)) + (-ν * ∑ i, |y i|) by ring,
        Real.exp_add] at h1
      dsimp [pairCorr]; linarith
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => (ts.G_u_ghs u₁ u₂ hu₁ hle n y).1) hint1
      (Filter.Eventually.of_forall fun y => (ts.G_u_ghs u₁ u₂ hu₁ hle n y).2)
  have hmono : MonotoneOn m (Set.Ioi 0) := by
    intro u₁ hu₁ u₂ hu₂ hle
    have hspec1 := timeSliceCorr_spectral_bounds ts hu₁
    have hspec2 := timeSliceCorr_spectral_bounds ts hu₂
    refine le_of_tendsto_of_tendsto hspec1.2.2.2.1 hspec2.2.2.2.1 ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog := Real.log_le_log (hspec2.2.1 (n : ℕ)) (hk_anti u₁ u₂ hu₁ hle (n : ℕ))
    have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
    linarith
  -- 2. Slit-disc Hölder-1/2 inequality `cmp:holder`
  obtain ⟨_, k_ext, _, hk_ext_prop, hdecay⟩ := prop_2_3_complex_pair_and_kn ts
  have hholder : ∀ u₀ r δ : ℝ, 0 < u₀ → 0 < r → r < u₀ → 0 < δ → δ < r →
      slitTheta (δ / r) * m u₀ ≤ m (u₀ - δ) ∧ m (u₀ - δ) ≤ m u₀ := by
    intro u₀ r δ hu₀ hr hru₀ hδ0 hδr
    have hu_sub_pos : 0 < u₀ - δ := by linarith
    refine ⟨?_, hmono hu_sub_pos hu₀ (by linarith)⟩
    have hcb_sub : Metric.closedBall (u₀ : ℂ) r ⊆ rightHalfPlane := by
      intro u hu; rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have hre := (Complex.abs_re_le_norm (u - (u₀ : ℂ))).trans hu
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      show 0 < u.re; linarith [(abs_le.mp hre).1]
    obtain ⟨_, C'_K, ν_K, _, hC'_K, hν_K, _, hk_bd⟩ := hdecay (Metric.closedBall (u₀ : ℂ) r)
      (isCompact_closedBall (u₀ : ℂ) r) hcb_sub
    have hspec0 := timeSliceCorr_spectral_bounds ts hu₀
    have hspec_sub := timeSliceCorr_spectral_bounds ts hu_sub_pos
    haveI : IsFiniteMeasure (ts.σ_u u₀) := ts.σ_u_finite u₀ hu₀
    set k0_max : ℝ := (ts.σ_u u₀ Set.univ).toReal
    have hk0_pos : 0 < k0_max :=
      lt_of_lt_of_le (ts.σ_u_atom_pos u₀ hu₀)
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _)))
    set M_tot : ℝ := C'_K + k0_max
    have hM_tot_pos : 0 < M_tot := by positivity
    -- Apply slit-disc Lemma 2.1 to `k_ext (n : ℤ)` for each `n ≥ 1`
    have hn_bd : ∀ n : ℕ, 1 ≤ n →
        timeSliceCorr ts (u₀ - δ) (n : ℕ) ≤
          M_tot * Real.exp (-(slitTheta (δ / r) * m u₀) * (n : ℝ)) := by
      intro n hn
      set ε_n : ℝ := k0_max * Real.exp (-m u₀ * (n : ℝ))
      have hε_pos : 0 < ε_n := mul_pos hk0_pos (Real.exp_pos _)
      have hε_le_M : ε_n ≤ M_tot := by
        have h1 : Real.exp (-m u₀ * (n : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hm_pos u₀ hu₀, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        dsimp [ε_n, M_tot]; nlinarith
      have hslit := lemma_2_1_slit hr hδ0 hδr hε_pos hε_le_M
        ((hk_ext_prop (n : ℕ)).1.mono (Metric.ball_subset_closedBall.trans hcb_sub))
        (fun u hu => by
          have h1 := hk_bd u (Metric.ball_subset_closedBall hu) (n : ℕ)
          have hcast : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
          have h2 : Real.exp (-ν_K * (|(n : ℤ)| : ℝ)) ≤ 1 := by
            rw [hcast]; exact Real.exp_le_one_iff.mpr (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          dsimp [M_tot]; nlinarith)
        (fun x hx1 _ => by
          rw [(hk_ext_prop (n : ℕ)).2 x (by linarith), Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ((timeSliceCorr_spectral_bounds ts (by linarith)).2.1 (n : ℕ))]
          have h1 := hk_anti u₀ x hu₀ hx1 (n : ℕ)
          have h2 := (hspec0.1 (n : ℕ)).2
          have hcast : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
          rw [hcast] at h2
          dsimp [ε_n]
          calc timeSliceCorr ts x (n : ℕ) ≤ timeSliceCorr ts u₀ (n : ℕ) := h1
            _ ≤ k0_max * Real.exp (-(n : ℝ) * m u₀) := h2
            _ = k0_max * Real.exp (-m u₀ * (n : ℝ)) := by ring_nf)
      rw [(hk_ext_prop (n : ℕ)).2 (u₀ - δ) hu_sub_pos, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hspec_sub.2.1 (n : ℕ))] at hslit
      have hθ_pos : 0 < slitTheta (δ / r) := by
        unfold slitTheta
        have hs_lt : δ / r < 1 := (div_lt_one hr).mpr hδr
        have hsq_lt : Real.sqrt (δ / r) < 1 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
          exact Real.sqrt_lt_sqrt (div_nonneg hδ0.le hr.le) hs_lt
        have harc : Real.arctan (Real.sqrt (δ / r)) < Real.pi / 4 := by
          rw [← Real.arctan_one]; exact Real.arctan_strictMono hsq_lt
        have hmul : (4 / Real.pi) * Real.arctan (Real.sqrt (δ / r)) <
            (4 / Real.pi) * (Real.pi / 4) := mul_lt_mul_of_pos_left harc (by positivity)
        have h1 : (4 / Real.pi) * (Real.pi / 4) = 1 := by field_simp [Real.pi_pos.ne']
        linarith
      have hk0_le_M : k0_max ≤ M_tot := by dsimp [M_tot]; linarith
      calc timeSliceCorr ts (u₀ - δ) (n : ℕ)
          ≤ M_tot ^ (1 - slitTheta (δ / r)) * ε_n ^ slitTheta (δ / r) := hslit
        _ = M_tot ^ (1 - slitTheta (δ / r)) *
              (k0_max ^ slitTheta (δ / r) * Real.exp (-m u₀ * (n : ℝ) * slitTheta (δ / r))) := by
            dsimp [ε_n]; rw [Real.mul_rpow hk0_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
        _ ≤ (M_tot ^ (1 - slitTheta (δ / r)) * M_tot ^ slitTheta (δ / r)) *
              Real.exp (-(slitTheta (δ / r) * m u₀) * (n : ℝ)) := by
            have hpow : k0_max ^ slitTheta (δ / r) ≤ M_tot ^ slitTheta (δ / r) :=
              Real.rpow_le_rpow hk0_pos.le hk0_le_M hθ_pos.le
            have hexp_eq : -m u₀ * (n : ℝ) * slitTheta (δ / r) = -(slitTheta (δ / r) * m u₀) * (n : ℝ) := by
              ring
            rw [hexp_eq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM_tot_pos.le _))
              (Real.exp_pos _).le
        _ = M_tot * Real.exp (-(slitTheta (δ / r) * m u₀) * (n : ℝ)) := by
            rw [← Real.rpow_add hM_tot_pos, sub_add_cancel, Real.rpow_one]
    -- Take `-(1/n) log` and send `n → ∞`
    have hlim_lo : Tendsto (fun n : ℕ => slitTheta (δ / r) * m u₀ - Real.log M_tot / (n : ℝ))
        atTop (nhds (slitTheta (δ / r) * m u₀)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log M_tot))
    refine le_of_tendsto_of_tendsto hlim_lo hspec_sub.2.2.2.1 ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog := Real.log_le_log (hspec_sub.2.1 (n : ℕ)) (hn_bd n hn)
    rw [Real.log_mul hM_tot_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
    rw [add_div, neg_mul, neg_div, mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv
    linarith
  -- 3. Continuity on `(0, ∞)` directly from `hholder` on both sides!
  have hcont : ContinuousOn m (Set.Ioi 0) := by
    intro u₀ hu₀
    have hu₀_pos : 0 < u₀ := hu₀
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set r : ℝ := u₀ / 2
    have hr : 0 < r := half_pos hu₀_pos
    have hθ_tend : Tendsto (fun δ : ℝ => slitTheta (δ / r)) (𝓝 0) (nhds 1) := by
      have h1 : ContinuousAt (fun δ : ℝ => slitTheta (δ / r)) 0 := by
        unfold slitTheta
        exact continuousAt_const.sub (continuousAt_const.mul
          (Real.continuous_arctan.continuousAt.comp
            (Real.continuous_sqrt.continuousAt.comp
              (continuousAt_id.div continuousAt_const hr.ne'))))
      have h0 : slitTheta (0 / r) = 1 := by simp [slitTheta]
      rw [← h0]; exact h1.tendsto
    -- Pick `η ∈ (0, r)` small enough that `1 - slitTheta (|u - u₀| / r) < min (1/2) (ε / (2 * m u₀ + 1))`
    set α_tol : ℝ := min (1 / 2) (ε / (2 * m u₀ + 1))
    have hα_pos : 0 < α_tol := lt_min (by norm_num) (div_pos hε (by linarith [hm_pos u₀ hu₀_pos]))
    obtain ⟨η₀, hη₀, hη_bd⟩ := Metric.tendsto_nhds_nhds.mp hθ_tend α_tol hα_pos
    set η : ℝ := min η₀ r
    have hη_pos : 0 < η := lt_min hη₀ hr
    refine ⟨η, hη_pos, fun u hu hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hθ_close : 1 - α_tol < slitTheta (|u - u₀| / r) := by
      have h1 := hη_bd (x := |u - u₀|) (by
        rw [Real.dist_eq, sub_zero, abs_abs]
        exact lt_of_lt_of_le hdist (min_le_left _ _))
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hθ_half : (1 / 2 : ℝ) < slitTheta (|u - u₀| / r) := by
      have : α_tol ≤ 1 / 2 := min_le_left _ _; linarith
    have hα_eps : α_tol * (2 * m u₀) < ε := by
      have h1 : α_tol ≤ ε / (2 * m u₀ + 1) := min_le_right _ _
      have h2 : α_tol * (2 * m u₀ + 1) ≤ ε := (le_div_iff₀ (by linarith [hm_pos u₀ hu₀_pos])).mp h1
      linarith [hα_pos]
    rcases lt_trichotomy u u₀ with hlt | rfl | hgt
    · -- Left side: `u = u₀ - δ` with `δ = u₀ - u ∈ (0, r)`
      set δ : ℝ := u₀ - u
      have hδ0 : 0 < δ := sub_pos.mpr hlt
      have hδr : δ < r := by
        have habs : |u - u₀| = δ := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
        rw [← habs]; exact lt_of_lt_of_le hdist (min_le_right _ _)
      have habs : |u - u₀| = δ := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      have hbd := hholder u₀ r δ hu₀_pos hr (by dsimp [r]; linarith) hδ0 hδr
      rw [show u₀ - δ = u by dsimp [δ]; ring] at hbd
      rw [abs_of_nonpos (sub_nonpos.mpr hbd.2)]
      rw [habs] at hθ_close
      nlinarith [hm_pos u₀ hu₀_pos]
    · simpa using hε
    · -- Right side: apply `hholder` at `u` with `δ = u - u₀` and radius `r < u`
      set δ : ℝ := u - u₀
      have hδ0 : 0 < δ := sub_pos.mpr hgt
      have habs : |u - u₀| = δ := abs_of_pos hδ0
      have hδr : δ < r := by rw [← habs]; exact lt_of_lt_of_le hdist (min_le_right _ _)
      have hbd := hholder u r δ hu hr (by dsimp [r]; linarith) hδ0 hδr
      rw [show u - δ = u₀ by dsimp [δ]; ring] at hbd
      rw [abs_of_nonneg (sub_nonneg.mpr hbd.2)]
      rw [habs] at hθ_close hθ_half
      -- `slitTheta (δ/r) * m u ≤ m u₀` and `slitTheta (δ/r) > 1/2` gives `m u < 2 m u₀`,
      -- hence `m u - m u₀ ≤ (1 - slitTheta(δ/r)) * m u < α_tol * (2 m u₀) < ε`!
      have hmu_le : m u ≤ 2 * m u₀ := by nlinarith [hm_pos u hu]
      nlinarith [hm_pos u hu]
  exact ⟨hmono, hcont, hholder⟩

end ContinuumAnalyticMass
