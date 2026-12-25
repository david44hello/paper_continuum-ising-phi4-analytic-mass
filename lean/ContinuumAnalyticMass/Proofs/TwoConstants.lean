-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContinuumAnalyticMass.Defs.Core
public import Mathlib.Analysis.Complex.Hadamard

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
# Lemma 2.1 (`cmp:two`): Two-Constants Lemma and Slit-Disc Harmonic-Measure Bound

Proves both parts of Lemma 2.1 unconditionally from Lean's three standard axioms via Mathlib's
Hadamard three-lines theorem (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`):
1. **Slit-disc bound (`lemma_2_1_slit`, eq. `cmp:slit`):** for any analytic `f` on `D(u₀, r)`
   (`u₀ ∈ ℝ`, `r > 0`) with `‖f‖ ≤ M` on `D(u₀, r)` and `‖f‖ ≤ ε` on `[u₀, u₀ + r)`
   (`0 < ε ≤ M`), we have `‖f(u₀ - δ)‖ ≤ M ^ (1 - θ(δ/r)) * ε ^ θ(δ/r)` for every `0 < δ < r`,
   where `θ(s) = 1 - (4 / π) arctan(√s)`.
2. **General domain bound (`lemma_2_1_domain`, eq. `cmp:twobd`):** for any open connected domain
   `Ω ⊆ ℂ`, compact real interval `[a, b] ⊆ Ω` (`a < b`), and compact `K ⊆ Ω`, there exists
   `ω_K ∈ (0, 1]` such that every analytic `f : Ω → ℂ` with `‖f‖ ≤ M` on `Ω` and `‖f‖ ≤ ε` on
   `[a, b]` (`0 < ε ≤ M`) satisfies `‖f u‖ ≤ M ^ (1 - ω_K) * ε ^ ω_K` for all `u ∈ K`.
-/

namespace ContinuumAnalyticMass

open Complex Filter Set Topology

/-! ### Part 1: Conformal Strip Map and Slit-Disc Two-Constants Bound (`cmp:slit`) -/

private lemma exp_I_mul_re {z : ℂ} :
    (Complex.exp (Complex.I * z)).re = Real.exp (-z.im) * Real.cos z.re := by
  rw [Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

private lemma exp_I_mul_add_one_ne_zero {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ Real.pi / 2) :
    Complex.exp (Complex.I * z) + 1 ≠ 0 := by
  intro h
  have hre : (Complex.exp (Complex.I * z) + 1).re = 0 := by rw [h]; rfl
  have hcos : 0 ≤ Real.cos z.re :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hz1⟩
  have hpos : 0 ≤ Real.exp (-z.im) * Real.cos z.re :=
    mul_nonneg (Real.exp_pos _).le hcos
  simp only [Complex.add_re, Complex.one_re, exp_I_mul_re] at hre
  linarith

private lemma cayley_exp_norm_le_one {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ Real.pi / 2) :
    ‖(Complex.exp (Complex.I * z) - 1) / (Complex.exp (Complex.I * z) + 1)‖ ≤ 1 := by
  set w : ℂ := Complex.exp (Complex.I * z)
  have hw_re : 0 ≤ w.re := by
    rw [show w.re = Real.exp (-z.im) * Real.cos z.re from exp_I_mul_re]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hz1⟩)
  have hden : w + 1 ≠ 0 := exp_I_mul_add_one_ne_zero hz0 hz1
  have hle : ‖w - 1‖ ≤ ‖w + 1‖ := by
    have hsq : ‖w - 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      nlinarith
    nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr hden)).mpr hle

private lemma cayley_exp_at_two_alpha {α : ℝ} (hα0 : -(Real.pi / 2) < α) (hα1 : α < Real.pi / 2) :
    (Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) - 1) /
      (Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) + 1) =
    (Real.tan α : ℂ) * Complex.I := by
  have hcos_ne : Real.cos α ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hα0, hα1⟩).ne'
  have hcosC_ne : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
  have htan : (Real.tan α : ℂ) = (Real.sin α : ℂ) / (Real.cos α : ℂ) := by
    rw [Real.tan_eq_sin_div_cos]; push_cast; rfl
  rw [htan]
  have h2α : ((2 * α : ℝ) : ℂ) = 2 * (α : ℂ) := by push_cast; ring
  have hexp_eq : Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) := by
    rw [← Complex.exp_add, h2α]; congr 1; ring
  have hexp_pos : Complex.exp (Complex.I * (α : ℂ)) =
      (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-(Complex.I * (α : ℂ))) =
      (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  have hmul : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-(Complex.I * (α : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnum : Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) - 1 =
      Complex.exp (Complex.I * (α : ℂ)) * (2 * (Real.sin α : ℂ) * Complex.I) := by
    rw [hexp_eq]
    calc Complex.exp (Complex.I * ↑α) * Complex.exp (Complex.I * ↑α) - 1
        = Complex.exp (Complex.I * ↑α) *
            (Complex.exp (Complex.I * ↑α) - Complex.exp (-(Complex.I * ↑α))) := by
          rw [mul_sub, hmul]
      _ = Complex.exp (Complex.I * ↑α) * (2 * (Real.sin α : ℂ) * Complex.I) := by
          rw [hexp_pos, hexp_neg]; ring
  have hden : Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) + 1 =
      Complex.exp (Complex.I * (α : ℂ)) * (2 * (Real.cos α : ℂ)) := by
    rw [hexp_eq]
    calc Complex.exp (Complex.I * ↑α) * Complex.exp (Complex.I * ↑α) + 1
        = Complex.exp (Complex.I * ↑α) *
            (Complex.exp (Complex.I * ↑α) + Complex.exp (-(Complex.I * ↑α))) := by
          rw [mul_add, hmul]
      _ = Complex.exp (Complex.I * ↑α) * (2 * (Real.cos α : ℂ)) := by
          rw [hexp_pos, hexp_neg]; ring
  rw [hnum, hden]
  have hexp_ne : Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp_ne, hcosC_ne]

private lemma slit_bound_inner {u₀ r r' δ M ε : ℝ}
    (hr' : 0 < r') (hr'lt : r' < r) (hδ0 : 0 < δ) (hδr' : δ < r')
    {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (u₀ : ℂ) r))
    (hf_M : ∀ u ∈ Metric.ball (u₀ : ℂ) r, ‖f u‖ ≤ M)
    (hf_ε : ∀ x : ℝ, u₀ ≤ x → x < u₀ + r → ‖f (x : ℂ)‖ ≤ ε) :
    ‖f ((u₀ - δ : ℝ) : ℂ)‖ ≤
      M ^ (1 - slitTheta (δ / r')) * ε ^ (slitTheta (δ / r')) := by
  let w : ℂ → ℂ := fun ζ =>
    (Complex.exp (Complex.I * ζ) - 1) / (Complex.exp (Complex.I * ζ) + 1)
  let Φ : ℂ → ℂ := fun ζ => (u₀ : ℂ) + (r' : ℂ) * (w ζ) ^ 2
  let g : ℂ → ℂ := f ∘ Φ
  have hΦ_ball : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2),
      Φ ζ ∈ Metric.ball (u₀ : ℂ) r := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : Φ ζ - (u₀ : ℂ) = (r' : ℂ) * (w ζ) ^ 2 := by dsimp [Φ]; ring
    rw [hsub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
    have hw1 : ‖w ζ‖ ≤ 1 := cayley_exp_norm_le_one hζ.1 hζ.2
    have hwsq : ‖w ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w ζ)]
    nlinarith
  have hg_diffAt : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2),
      DifferentiableAt ℂ g ζ := by
    intro ζ hζ
    have hden : Complex.exp (Complex.I * ζ) + 1 ≠ 0 :=
      exp_I_mul_add_one_ne_zero hζ.1 hζ.2
    have hw_diff : DifferentiableAt ℂ w ζ := by
      have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.I * z) - 1) ζ := by fun_prop
      have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.I * z) + 1) ζ := by fun_prop
      exact h1.div h2 hden
    have hΦ_diff : DifferentiableAt ℂ Φ ζ := by
      have hsq : DifferentiableAt ℂ (fun z : ℂ => (w z) ^ 2) ζ := hw_diff.pow 2
      exact (hsq.const_mul (r' : ℂ)).const_add (u₀ : ℂ)
    exact (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hΦ_ball ζ hζ))).comp ζ hΦ_diff
  have hg_diffCont : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) := by
    constructor
    · intro ζ hζ
      exact (hg_diffAt ζ ⟨hζ.1.le, hζ.2.le⟩).differentiableWithinAt
    · intro ζ hζ
      have hcl : closure (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) ⊆
          Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2) :=
        closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
          (isClosed_Icc.preimage Complex.continuous_re)
      exact (hg_diffAt ζ (hcl hζ)).continuousAt.continuousWithinAt
  have hg_bdd : BddAbove ((norm ∘ g) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2)) := by
    refine ⟨M, ?_⟩
    rintro y ⟨ζ, hζ, rfl⟩
    exact hf_M (Φ ζ) (hΦ_ball ζ hζ)
  have hleft : ∀ ζ ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖g ζ‖ ≤ ε := by
    intro ζ hζ
    have hre0 : ζ.re = 0 := hζ
    have hexp : Complex.exp (Complex.I * ζ) = ((Real.exp (-ζ.im) : ℝ) : ℂ) := by
      have hIz : Complex.I * ζ = ((-ζ.im : ℝ) : ℂ) := Complex.ext (by simp [hre0]) (by simp [hre0])
      rw [hIz, Complex.ofReal_exp]
    set t : ℝ := (Real.exp (-ζ.im) - 1) / (Real.exp (-ζ.im) + 1)
    have hw_eq : w ζ = (t : ℂ) := by
      dsimp [w, t]; rw [hexp]; push_cast; rfl
    have ht_abs : |t| < 1 := by
      have hepos : 0 < Real.exp (-ζ.im) := Real.exp_pos _
      rw [abs_lt]
      constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [div_lt_iff₀ (by linarith)]; linarith
    have ht_sq_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have ht_sq_lt : t ^ 2 < 1 := by
      have h1 := (abs_lt.mp ht_abs).1
      have h2 := (abs_lt.mp ht_abs).2
      nlinarith
    have hΦ_eq : Φ ζ = ((u₀ + r' * t ^ 2 : ℝ) : ℂ) := by
      dsimp [Φ]; rw [hw_eq]; push_cast; ring
    change ‖f (Φ ζ)‖ ≤ ε
    rw [hΦ_eq]
    exact hf_ε (u₀ + r' * t ^ 2) (by nlinarith) (by nlinarith)
  have hright : ∀ ζ ∈ Complex.re ⁻¹' ({Real.pi / 2} : Set ℝ), ‖g ζ‖ ≤ M := by
    intro ζ hζ
    have hre : ζ.re = Real.pi / 2 := hζ
    exact hf_M (Φ ζ) (hΦ_ball ζ ⟨by linarith [Real.pi_pos], by linarith⟩)
  set s : ℝ := δ / r'
  have hs_pos : 0 < s := div_pos hδ0 hr'
  have hs_lt : s < 1 := (div_lt_one hr').mpr hδr'
  set α : ℝ := Real.arctan (Real.sqrt s)
  have hα_pos : 0 < α := Real.arctan_pos.mpr (Real.sqrt_pos.mpr hs_pos)
  have hα_lt : α < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt hs_pos.le hs_lt)
  set ζ₀ : ℂ := ((2 * α : ℝ) : ℂ)
  have hζ₀_mem : ζ₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · simp only [ζ₀, Complex.ofReal_re]; linarith
    · simp only [ζ₀, Complex.ofReal_re]; linarith
  have hΦ_eval : Φ ζ₀ = ((u₀ - δ : ℝ) : ℂ) := by
    have hw_eval : w ζ₀ = (Real.sqrt s : ℂ) * Complex.I := by
      dsimp [w, ζ₀]
      rw [cayley_exp_at_two_alpha (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        Real.tan_arctan]
    dsimp [Φ]
    rw [hw_eval, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hs_pos.le]
    have hmul : r' * s = δ := mul_div_cancel₀ δ hr'.ne'
    push_cast
    have hcast : (r' : ℂ) * (s : ℂ) = (δ : ℂ) := by exact_mod_cast hmul
    linear_combination -hcast
  have hbound := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := g) (z := ζ₀) (a := ε) (b := M) (l := 0) (u := Real.pi / 2)
    (by linarith [Real.pi_pos]) hζ₀_mem hg_diffCont hg_bdd hleft hright
  have hg_eval : g ζ₀ = f ((u₀ - δ : ℝ) : ℂ) := by dsimp [g]; rw [hΦ_eval]
  rw [hg_eval] at hbound
  have hexp1 : 1 - (ζ₀.re - 0) / (Real.pi / 2 - 0) = slitTheta s := by
    simp only [ζ₀, Complex.ofReal_re, slitTheta, α]
    field_simp [Real.pi_pos.ne']
    ring
  have hexp2 : (ζ₀.re - 0) / (Real.pi / 2 - 0) = 1 - slitTheta s := by
    linarith [hexp1]
  rw [hexp1, hexp2] at hbound
  calc ‖f ((u₀ - δ : ℝ) : ℂ)‖
      ≤ ε ^ slitTheta s * M ^ (1 - slitTheta s) := hbound
    _ = M ^ (1 - slitTheta s) * ε ^ slitTheta s := mul_comm _ _

/-- **Lemma 2.1 (`cmp:two`, eq. `cmp:slit`): Slit-disc two-constants lemma.** -/
theorem lemma_2_1_slit {u₀ r δ M ε : ℝ}
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hε0 : 0 < ε) (hεM : ε ≤ M)
    {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (u₀ : ℂ) r))
    (hf_M : ∀ u ∈ Metric.ball (u₀ : ℂ) r, ‖f u‖ ≤ M)
    (hf_ε : ∀ x : ℝ, u₀ ≤ x → x < u₀ + r → ‖f (x : ℂ)‖ ≤ ε) :
    ‖f ((u₀ - δ : ℝ) : ℂ)‖ ≤
      M ^ (1 - slitTheta (δ / r)) * ε ^ (slitTheta (δ / r)) := by
  have hM0 : 0 < M := lt_of_lt_of_le hε0 hεM
  have hcont : ContinuousAt (fun r' : ℝ =>
      M ^ (1 - slitTheta (δ / r')) * ε ^ (slitTheta (δ / r'))) r := by
    have hθ_cont : ContinuousAt (fun r' : ℝ => slitTheta (δ / r')) r := by
      unfold slitTheta
      have hdiv : ContinuousAt (fun r' : ℝ => δ / r') r :=
        continuousAt_const.div continuousAt_id hr.ne'
      have hsqrt : ContinuousAt (fun r' : ℝ => Real.sqrt (δ / r')) r :=
        Real.continuous_sqrt.continuousAt.comp hdiv
      have harc : ContinuousAt (fun r' : ℝ => Real.arctan (Real.sqrt (δ / r'))) r :=
        Real.continuous_arctan.continuousAt.comp hsqrt
      exact continuousAt_const.sub (continuousAt_const.mul harc)
    exact (continuousAt_const.rpow (continuousAt_const.sub hθ_cont) (Or.inl hM0.ne')).mul
      (continuousAt_const.rpow hθ_cont (Or.inl hε0.ne'))
  have hev : ∀ᶠ r' : ℝ in 𝓝[<] r,
      ‖f ((u₀ - δ : ℝ) : ℂ)‖ ≤
        M ^ (1 - slitTheta (δ / r')) * ε ^ (slitTheta (δ / r')) := by
    filter_upwards [Ioo_mem_nhdsLT hδr] with r' hr'
    exact slit_bound_inner (lt_trans hδ0 hr'.1) hr'.2 hδ0 hr'.1 hf_diff hf_M hf_ε
  exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev

/-! ### Part 2: Hadamard Three-Circles Lemma and General Domain Two-Constants (`cmp:twobd`) -/

/-- Hadamard three-circles interpolation on concentric open balls `B(z₀, r₁) ⊂ B(z₀, r₂) ⊂ B(z₀, R)`. -/
lemma hadamard_three_circles {z₀ : ℂ} {r₁ r₂ R M B : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h2R : r₂ < R) (hB0 : 0 < B) (hBM : B ≤ M)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hf_M : ∀ u ∈ Metric.ball z₀ R, ‖f u‖ ≤ M)
    (hf_B : ∀ u ∈ Metric.ball z₀ r₁, ‖f u‖ ≤ B) :
    let α : ℝ := Real.log (R / r₂) / Real.log (R / r₁)
    ∀ u ∈ Metric.ball z₀ r₂, ‖f u‖ ≤ M ^ (1 - α) * B ^ α := by
  intro α u hu
  have hM0 : 0 < M := lt_of_lt_of_le hB0 hBM
  have hR_pos : 0 < R := lt_trans (lt_trans hr₁ h12) h2R
  have hr₂_pos : 0 < r₂ := lt_trans hr₁ h12
  have hlog_pos : 0 < Real.log (R / r₁) :=
    Real.log_pos ((one_lt_div hr₁).mpr (lt_trans h12 h2R))
  have hα0 : 0 < α :=
    div_pos (Real.log_pos ((one_lt_div hr₂_pos).mpr h2R)) hlog_pos
  have hα1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one hlog_pos]
    exact Real.log_lt_log (div_pos hR_pos hr₂_pos) (div_lt_div_of_pos_left hR_pos hr₁ h12)
  by_cases hu_in : ‖u - z₀‖ < r₁
  · have h1 : ‖f u‖ ≤ B := hf_B u (by simpa [Metric.mem_ball, dist_eq_norm] using hu_in)
    have hBM_pow : B ≤ M ^ (1 - α) * B ^ α := by
      have hpow : B ^ (1 - α) ≤ M ^ (1 - α) :=
        Real.rpow_le_rpow hB0.le hBM (by linarith)
      calc B = B ^ ((1 - α) + α) := by rw [sub_add_cancel, Real.rpow_one]
        _ = B ^ (1 - α) * B ^ α := Real.rpow_add hB0 _ _
        _ ≤ M ^ (1 - α) * B ^ α := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hB0.le _)
    exact h1.trans hBM_pow
  · -- Pick ρ₁ < r₁ and ρ₂ ∈ (r₂, R), apply Hadamard three-lines to ζ ↦ f(z₀ + exp ζ), then ρ₁ ↑ r₁, ρ₂ ↑ R
    have hnorm_pos : 0 < ‖u - z₀‖ := lt_of_lt_of_le hr₁ (not_lt.mp hu_in)
    have hnorm_lt : ‖u - z₀‖ < r₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hstep : ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ < r₁ → r₂ < ρ₂ → ρ₂ < R →
        ‖f u‖ ≤ M ^ (1 - Real.log (ρ₂ / r₂) / Real.log (ρ₂ / ρ₁)) *
          B ^ (Real.log (ρ₂ / r₂) / Real.log (ρ₂ / ρ₁)) := by
      intro ρ₁ ρ₂ hρ₁0 hρ₁1 hρ₂1 hρ₂2
      have hρ₂_pos : 0 < ρ₂ := lt_trans hr₂_pos hρ₂1
      have hlog_lt : Real.log ρ₁ < Real.log ρ₂ :=
        Real.log_lt_log hρ₁0 (lt_trans (lt_trans hρ₁1 h12) hρ₂1)
      let g : ℂ → ℂ := fun ζ => f (z₀ + Complex.exp ζ)
      have hmem : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip (Real.log ρ₁) (Real.log ρ₂),
          z₀ + Complex.exp ζ ∈ Metric.ball z₀ R := by
        intro ζ hζ
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        exact lt_of_le_of_lt (Real.exp_le_exp.mpr hζ.2) (by rw [Real.exp_log hρ₂_pos]; exact hρ₂2)
      have hg_diffAt : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip (Real.log ρ₁) (Real.log ρ₂),
          DifferentiableAt ℂ g ζ := by
        intro ζ hζ
        exact (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem ζ hζ))).comp ζ
          (Complex.differentiable_exp.differentiableAt.const_add z₀)
      have hg_diffCont : DiffContOnCl ℂ g
          (Complex.HadamardThreeLines.verticalStrip (Real.log ρ₁) (Real.log ρ₂)) := by
        constructor
        · intro ζ hζ; exact (hg_diffAt ζ ⟨hζ.1.le, hζ.2.le⟩).differentiableWithinAt
        · intro ζ hζ
          have hcl : closure (Complex.HadamardThreeLines.verticalStrip (Real.log ρ₁) (Real.log ρ₂)) ⊆
              Complex.HadamardThreeLines.verticalClosedStrip (Real.log ρ₁) (Real.log ρ₂) :=
            closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
              (isClosed_Icc.preimage Complex.continuous_re)
          exact (hg_diffAt ζ (hcl hζ)).continuousAt.continuousWithinAt
      have hg_bdd : BddAbove ((norm ∘ g) ''
          Complex.HadamardThreeLines.verticalClosedStrip (Real.log ρ₁) (Real.log ρ₂)) := by
        refine ⟨M, ?_⟩; rintro y ⟨ζ, hζ, rfl⟩; exact hf_M _ (hmem ζ hζ)
      have hleft : ∀ ζ ∈ Complex.re ⁻¹' ({Real.log ρ₁} : Set ℝ), ‖g ζ‖ ≤ B := by
        intro ζ hζ
        have hre : ζ.re = Real.log ρ₁ := hζ
        apply hf_B
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, hre, Real.exp_log hρ₁0]
        exact hρ₁1
      have hright : ∀ ζ ∈ Complex.re ⁻¹' ({Real.log ρ₂} : Set ℝ), ‖g ζ‖ ≤ M := by
        intro ζ hζ
        have hre : ζ.re = Real.log ρ₂ := hζ
        exact hf_M _ (hmem ζ ⟨hlog_lt.le.trans_eq hre.symm, hre.le⟩)
      set ζu : ℂ := Complex.log (u - z₀)
      have hzu_ne : u - z₀ ≠ 0 := norm_pos_iff.mp hnorm_pos
      have hζu_re : ζu.re = Real.log ‖u - z₀‖ := Complex.log_re (u - z₀)
      have hζu_mem : ζu ∈ Complex.HadamardThreeLines.verticalClosedStrip (Real.log ρ₁) (Real.log ρ₂) := by
        refine ⟨?_, ?_⟩
        · rw [hζu_re]; exact Real.log_le_log hρ₁0 (le_trans hρ₁1.le (not_lt.mp hu_in))
        · rw [hζu_re]; exact Real.log_le_log hnorm_pos (le_trans hnorm_lt.le hρ₂1.le)
      have hbd := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
        (f := g) (z := ζu) (a := B) (b := M) (l := Real.log ρ₁) (u := Real.log ρ₂)
        hlog_lt hζu_mem hg_diffCont hg_bdd hleft hright
      have hgeval : g ζu = f u := by
        dsimp [g, ζu]; rw [Complex.exp_log hzu_ne, add_sub_cancel]
      rw [hgeval] at hbd
      set βu : ℝ := 1 - (ζu.re - Real.log ρ₁) / (Real.log ρ₂ - Real.log ρ₁)
      set β₂ : ℝ := Real.log (ρ₂ / r₂) / Real.log (ρ₂ / ρ₁)
      have hden_pos : 0 < Real.log ρ₂ - Real.log ρ₁ := sub_pos.mpr hlog_lt
      have hβ₂_eq : β₂ = 1 - (Real.log r₂ - Real.log ρ₁) / (Real.log ρ₂ - Real.log ρ₁) := by
        dsimp [β₂]
        rw [Real.log_div hρ₂_pos.ne' hr₂_pos.ne', Real.log_div hρ₂_pos.ne' hρ₁0.ne']
        field_simp [hden_pos.ne']
        ring
      have hβ_le : β₂ ≤ βu := by
        rw [hβ₂_eq]
        dsimp [βu]
        have hnum : ζu.re - Real.log ρ₁ ≤ Real.log r₂ - Real.log ρ₁ := by
          rw [hζu_re]; linarith [Real.log_le_log hnorm_pos hnorm_lt.le]
        have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
        linarith
      have hq_le : B / M ≤ 1 := (div_le_one hM0).mpr hBM
      have hq_pos : 0 < B / M := div_pos hB0 hM0
      have hpow_mono : (B / M) ^ βu ≤ (B / M) ^ β₂ :=
        Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le hβ_le
      have hrewrite : ∀ t : ℝ, B ^ t * M ^ (1 - t) = M * (B / M) ^ t := by
        intro t
        rw [Real.div_rpow hB0.le hM0.le, Real.rpow_sub hM0, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hM0 t).ne']
      calc ‖f u‖
          ≤ B ^ βu * M ^ (1 - βu) := by
            have h2 : (ζu.re - Real.log ρ₁) / (Real.log ρ₂ - Real.log ρ₁) = 1 - βu := by
              dsimp [βu]; ring
            rw [h2] at hbd
            exact hbd
        _ = M * (B / M) ^ βu := hrewrite βu
        _ ≤ M * (B / M) ^ β₂ := mul_le_mul_of_nonneg_left hpow_mono hM0.le
        _ = B ^ β₂ * M ^ (1 - β₂) := (hrewrite β₂).symm
        _ = M ^ (1 - β₂) * B ^ β₂ := mul_comm _ _
    -- Pass ρ₁ ↑ r₁ then ρ₂ ↑ R by continuity
    have hstep1 : ∀ ρ₂ : ℝ, r₂ < ρ₂ → ρ₂ < R →
        ‖f u‖ ≤ M ^ (1 - Real.log (ρ₂ / r₂) / Real.log (ρ₂ / r₁)) *
          B ^ (Real.log (ρ₂ / r₂) / Real.log (ρ₂ / r₁)) := by
      intro ρ₂ hρ₂1 hρ₂2
      have hρ₂_pos : 0 < ρ₂ := lt_trans hr₂_pos hρ₂1
      have hlog_ne : Real.log (ρ₂ / r₁) ≠ 0 :=
        (Real.log_pos ((one_lt_div hr₁).mpr (lt_trans h12 hρ₂1))).ne'
      have hcont1 : ContinuousAt (fun ρ₁ : ℝ =>
          M ^ (1 - Real.log (ρ₂ / r₂) / Real.log (ρ₂ / ρ₁)) *
            B ^ (Real.log (ρ₂ / r₂) / Real.log (ρ₂ / ρ₁))) r₁ := by
        have hden : ContinuousAt (fun ρ₁ : ℝ => Real.log (ρ₂ / ρ₁)) r₁ :=
          (Real.continuousAt_log (div_pos hρ₂_pos hr₁).ne').comp
            (continuousAt_const.div continuousAt_id hr₁.ne')
        have hexp : ContinuousAt (fun ρ₁ : ℝ => Real.log (ρ₂ / r₂) / Real.log (ρ₂ / ρ₁)) r₁ :=
          continuousAt_const.div hden hlog_ne
        exact (continuousAt_const.rpow (continuousAt_const.sub hexp) (Or.inl hM0.ne')).mul
          (continuousAt_const.rpow hexp (Or.inl hB0.ne'))
      have hev1 : ∀ᶠ ρ₁ : ℝ in 𝓝[<] r₁,
          ‖f u‖ ≤ M ^ (1 - Real.log (ρ₂ / r₂) / Real.log (ρ₂ / ρ₁)) *
            B ^ (Real.log (ρ₂ / r₂) / Real.log (ρ₂ / ρ₁)) := by
        filter_upwards [Ioo_mem_nhdsLT hr₁] with ρ₁ hρ₁
        exact hstep ρ₁ ρ₂ hρ₁.1 hρ₁.2 hρ₂1 hρ₂2
      exact ge_of_tendsto (hcont1.tendsto.mono_left nhdsWithin_le_nhds) hev1
    have hcont2 : ContinuousAt (fun ρ₂ : ℝ =>
        M ^ (1 - Real.log (ρ₂ / r₂) / Real.log (ρ₂ / r₁)) *
          B ^ (Real.log (ρ₂ / r₂) / Real.log (ρ₂ / r₁))) R := by
      have hdiv2 : ContinuousAt (fun ρ₂ : ℝ => ρ₂ / r₂) R :=
        continuousAt_id.div continuousAt_const hr₂_pos.ne'
      have hdiv1 : ContinuousAt (fun ρ₂ : ℝ => ρ₂ / r₁) R :=
        continuousAt_id.div continuousAt_const hr₁.ne'
      have hnum : ContinuousAt (fun ρ₂ : ℝ => Real.log (ρ₂ / r₂)) R :=
        hdiv2.log (div_pos hR_pos hr₂_pos).ne'
      have hden : ContinuousAt (fun ρ₂ : ℝ => Real.log (ρ₂ / r₁)) R :=
        hdiv1.log (div_pos hR_pos hr₁).ne'
      have hexp : ContinuousAt (fun ρ₂ : ℝ => Real.log (ρ₂ / r₂) / Real.log (ρ₂ / r₁)) R :=
        hnum.div hden hlog_pos.ne'
      exact (continuousAt_const.rpow (continuousAt_const.sub hexp) (Or.inl hM0.ne')).mul
        (continuousAt_const.rpow hexp (Or.inl hB0.ne'))
    have hev2 : ∀ᶠ ρ₂ : ℝ in 𝓝[<] R,
        ‖f u‖ ≤ M ^ (1 - Real.log (ρ₂ / r₂) / Real.log (ρ₂ / r₁)) *
          B ^ (Real.log (ρ₂ / r₂) / Real.log (ρ₂ / r₁)) := by
      filter_upwards [Ioo_mem_nhdsLT h2R] with ρ₂ hρ₂
      exact hstep1 ρ₂ hρ₂.1 hρ₂.2
    exact ge_of_tendsto (hcont2.tendsto.mono_left nhdsWithin_le_nhds) hev2

/-- Base-disc two-constants bound: if `f` is analytic on `B(x₀, r)` (`x₀ ∈ ℝ`, `r > 0`),
bounded by `M` on `B(x₀, r)` and by `ε` on `[x₀ - r, x₀ + r]` (`0 < ε ≤ M`), then on
`B(x₀, r / 4)` we have `‖f u‖ ≤ M ^ (1 - ω₀) * ε ^ ω₀` with `ω₀ = 1 - (2/π) arctan(4/3) > 0`. -/
private lemma base_ball_two_constants {x₀ r M ε : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hεM : ε ≤ M)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball (x₀ : ℂ) r))
    (hf_M : ∀ u ∈ Metric.ball (x₀ : ℂ) r, ‖f u‖ ≤ M)
    (hf_ε : ∀ x : ℝ, |x - x₀| < r → ‖f (x : ℂ)‖ ≤ ε) :
    let ω₀ : ℝ := 1 - (2 / Real.pi) * Real.arctan (4 / 3)
    ∀ u ∈ Metric.ball (x₀ : ℂ) (r / 4), ‖f u‖ ≤ M ^ (1 - ω₀) * ε ^ ω₀ := by
  intro ω₀ u hu
  have hM0 : 0 < M := lt_of_lt_of_le hε0 hεM
  have hω₀_pos : 0 < ω₀ := by
    dsimp [ω₀]
    have harc : Real.arctan (4 / 3) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hmul : (2 / Real.pi) * Real.arctan (4 / 3) < (2 / Real.pi) * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left harc (by positivity)
    have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_pos.ne']
    linarith
  have hω₀_le : ω₀ ≤ 1 := by
    dsimp [ω₀]
    have : 0 ≤ (2 / Real.pi) * Real.arctan (4 / 3) :=
      mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (by norm_num))
    linarith
  -- Helper for `g` analytic on `ball 0 2`, bounded by `M` on `ball 0 2` and `ε` on `(-2, 2)`,
  -- at any `w₀` with `‖w₀‖ < 1/2` and `0 ≤ w₀.im`.
  have hupper : ∀ (g : ℂ → ℂ),
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 2) →
      (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖g z‖ ≤ M) →
      (∀ t : ℝ, |t| < 2 → ‖g (t : ℂ)‖ ≤ ε) →
      ∀ w₀ : ℂ, ‖w₀‖ < 1 / 2 → 0 ≤ w₀.im →
        ‖g w₀‖ ≤ M ^ (1 - ω₀) * ε ^ ω₀ := by
    intro g hg_diff hg_M hg_ε w₀ hw₀_norm hw₀_im
    let w : ℂ → ℂ := fun ζ =>
      (Complex.exp (Complex.I * ζ) - 1) / (Complex.exp (Complex.I * ζ) + 1)
    let h : ℂ → ℂ := g ∘ w
    have hw_ball : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2),
        w ζ ∈ Metric.ball (0 : ℂ) 2 := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (cayley_exp_norm_le_one hζ.1 hζ.2) (by norm_num)
    have hh_diffAt : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2),
        DifferentiableAt ℂ h ζ := by
      intro ζ hζ
      have hden : Complex.exp (Complex.I * ζ) + 1 ≠ 0 :=
        exp_I_mul_add_one_ne_zero hζ.1 hζ.2
      have hw_diff : DifferentiableAt ℂ w ζ := by
        have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.I * z) - 1) ζ := by fun_prop
        have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.I * z) + 1) ζ := by fun_prop
        exact h1.div h2 hden
      exact (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hw_ball ζ hζ))).comp ζ hw_diff
    have hh_diffCont : DiffContOnCl ℂ h (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) := by
      constructor
      · intro ζ hζ; exact (hh_diffAt ζ ⟨hζ.1.le, hζ.2.le⟩).differentiableWithinAt
      · intro ζ hζ
        have hcl : closure (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) ⊆
            Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2) :=
          closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
            (isClosed_Icc.preimage Complex.continuous_re)
        exact (hh_diffAt ζ (hcl hζ)).continuousAt.continuousWithinAt
    have hh_bdd : BddAbove ((norm ∘ h) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2)) := by
      refine ⟨M, ?_⟩; rintro y ⟨ζ, hζ, rfl⟩; exact hg_M (w ζ) (hw_ball ζ hζ)
    have hleft : ∀ ζ ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖h ζ‖ ≤ ε := by
      intro ζ hζ
      have hre0 : ζ.re = 0 := hζ
      have hexp : Complex.exp (Complex.I * ζ) = ((Real.exp (-ζ.im) : ℝ) : ℂ) := by
        have hIz : Complex.I * ζ = ((-ζ.im : ℝ) : ℂ) := Complex.ext (by simp [hre0]) (by simp [hre0])
        rw [hIz, Complex.ofReal_exp]
      set t : ℝ := (Real.exp (-ζ.im) - 1) / (Real.exp (-ζ.im) + 1)
      have hw_eq : w ζ = (t : ℂ) := by dsimp [w, t]; rw [hexp]; push_cast; rfl
      have ht_abs : |t| < 2 := by
        have hepos : 0 < Real.exp (-ζ.im) := Real.exp_pos _
        rw [abs_lt]
        constructor
        · rw [lt_div_iff₀ (by linarith)]; linarith
        · rw [div_lt_iff₀ (by linarith)]; linarith
      change ‖g (w ζ)‖ ≤ ε
      rw [hw_eq]
      exact hg_ε t ht_abs
    have hright : ∀ ζ ∈ Complex.re ⁻¹' ({Real.pi / 2} : Set ℝ), ‖h ζ‖ ≤ M := by
      intro ζ hζ
      have hre : ζ.re = Real.pi / 2 := hζ
      exact hg_M (w ζ) (hw_ball ζ ⟨by linarith [Real.pi_pos], by linarith⟩)
    -- Construct preimage `ζ₀` with `w ζ₀ = w₀` and `0 ≤ ζ₀.re ≤ arctan(4/3)`
    have h1sub_ne : (1 : ℂ) - w₀ ≠ 0 := by
      intro heq
      have : w₀ = 1 := by linear_combination -heq
      rw [this, norm_one] at hw₀_norm; norm_num at hw₀_norm
    set Z₀ : ℂ := (1 + w₀) / (1 - w₀)
    have hZ₀_re : Z₀.re = (1 - ‖w₀‖ ^ 2) / ‖1 - w₀‖ ^ 2 := by
      dsimp [Z₀]
      rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im]
      have hpos : 0 < (1 - w₀.re) * (1 - w₀.re) + (0 - w₀.im) * (0 - w₀.im) := by
        have hns : 0 < Complex.normSq (1 - w₀) := Complex.normSq_pos.mpr h1sub_ne
        simpa [Complex.normSq_apply] using hns
      field_simp [hpos.ne']
      ring
    have hZ₀_im : Z₀.im = (2 * w₀.im) / ‖1 - w₀‖ ^ 2 := by
      dsimp [Z₀]
      rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im]
      have hpos : 0 < (1 - w₀.re) * (1 - w₀.re) + (0 - w₀.im) * (0 - w₀.im) := by
        have hns : 0 < Complex.normSq (1 - w₀) := Complex.normSq_pos.mpr h1sub_ne
        simpa [Complex.normSq_apply] using hns
      field_simp [hpos.ne']
      ring
    have h1sub_sq_pos : 0 < ‖1 - w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1sub_ne)
    have h1w_pos : (3 / 4 : ℝ) < 1 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
    have hZ₀_re_pos : 0 < Z₀.re := by rw [hZ₀_re]; exact div_pos (by linarith) h1sub_sq_pos
    have hZ₀_im_nn : 0 ≤ Z₀.im := by rw [hZ₀_im]; exact div_nonneg (by linarith) h1sub_sq_pos.le
    have hZ₀_ne : Z₀ ≠ 0 := by intro hz; rw [hz, Complex.zero_re] at hZ₀_re_pos; linarith
    have hw₀_im_le : w₀.im ≤ 1 / 2 := le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm w₀) hw₀_norm.le)
    have hratio : Z₀.im / Z₀.re ≤ 4 / 3 := by
      rw [hZ₀_im, hZ₀_re, div_div_div_cancel_right₀ h1sub_sq_pos.ne']
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    set θ₀ : ℝ := Real.arctan (Z₀.im / Z₀.re)
    have hθ₀_nn : 0 ≤ θ₀ := Real.arctan_nonneg.mpr (div_nonneg hZ₀_im_nn hZ₀_re_pos.le)
    have hθ₀_le : θ₀ ≤ Real.arctan (4 / 3) := Real.arctan_mono hratio
    have hθ₀_lt : θ₀ < Real.pi / 2 := lt_of_le_of_lt hθ₀_le (Real.arctan_lt_pi_div_two _)
    set ζ₀ : ℂ := (θ₀ : ℂ) - Complex.I * (Real.log ‖Z₀‖ : ℂ)
    have hζ₀_re : ζ₀.re = θ₀ := by simp [ζ₀]
    have hζ₀_mem : ζ₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2) :=
      ⟨by rw [hζ₀_re]; exact hθ₀_nn, by rw [hζ₀_re]; exact hθ₀_lt.le⟩
    have hexp_ζ₀ : Complex.exp (Complex.I * ζ₀) = Z₀ := by
      have hIz : Complex.I * ζ₀ = (Real.log ‖Z₀‖ : ℂ) + (θ₀ : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [ζ₀]
      rw [hIz, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hZ₀_ne),
        Complex.exp_mul_I]
      have hsq : Real.sqrt (1 + (Z₀.im / Z₀.re) ^ 2) = ‖Z₀‖ / Z₀.re := by
        have h1 : 1 + (Z₀.im / Z₀.re) ^ 2 = (‖Z₀‖ / Z₀.re) ^ 2 := by
          rw [div_pow, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          field_simp [hZ₀_re_pos.ne']
        rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg Z₀) hZ₀_re_pos.le)]
      have hcos : Real.cos θ₀ = Z₀.re / ‖Z₀‖ := by
        dsimp [θ₀]; rw [Real.cos_arctan, hsq, one_div_div]
      have hsin : Real.sin θ₀ = Z₀.im / ‖Z₀‖ := by
        dsimp [θ₀]; rw [Real.sin_arctan, hsq]
        field_simp [hZ₀_re_pos.ne', (norm_pos_iff.mpr hZ₀_ne).ne']
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
        rw [hcos, mul_div_cancel₀ _ (norm_pos_iff.mpr hZ₀_ne).ne']
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul, zero_add]
        rw [hsin, mul_div_cancel₀ _ (norm_pos_iff.mpr hZ₀_ne).ne']
    have hw_ζ₀ : w ζ₀ = w₀ := by
      dsimp [w]
      rw [hexp_ζ₀]
      dsimp [Z₀]
      have hden_ne : (1 + w₀) / (1 - w₀) + 1 ≠ 0 := by
        have : (1 + w₀) / (1 - w₀) + 1 = 2 / (1 - w₀) := by field_simp [h1sub_ne]; ring
        rw [this]; exact div_ne_zero (by norm_num) h1sub_ne
      field_simp [h1sub_ne, hden_ne]
      ring
    have hbd := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (f := h) (z := ζ₀) (a := ε) (b := M) (l := 0) (u := Real.pi / 2)
      (by linarith [Real.pi_pos]) hζ₀_mem hh_diffCont hh_bdd hleft hright
    have hh_eval : h ζ₀ = g w₀ := by dsimp [h]; rw [hw_ζ₀]
    rw [hh_eval] at hbd
    set β : ℝ := 1 - (ζ₀.re - 0) / (Real.pi / 2 - 0)
    have hβ_ge : ω₀ ≤ β := by
      dsimp [β, ω₀]
      rw [hζ₀_re, sub_zero, sub_zero]
      have : θ₀ / (Real.pi / 2) = (2 / Real.pi) * θ₀ := by field_simp [Real.pi_pos.ne']
      rw [this]
      have := mul_le_mul_of_nonneg_left hθ₀_le (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
      linarith
    have hq_le : ε / M ≤ 1 := (div_le_one hM0).mpr hεM
    have hq_pos : 0 < ε / M := div_pos hε0 hM0
    have hrewrite : ∀ t : ℝ, ε ^ t * M ^ (1 - t) = M * (ε / M) ^ t := by
      intro t
      rw [Real.div_rpow hε0.le hM0.le, Real.rpow_sub hM0, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hM0 t).ne']
    calc ‖g w₀‖
        ≤ ε ^ β * M ^ (1 - β) := by
          have h1 : (ζ₀.re - 0) / (Real.pi / 2 - 0) = 1 - β := by dsimp [β]; ring
          simpa [β, h1] using hbd
      _ = M * (ε / M) ^ β := hrewrite β
      _ ≤ M * (ε / M) ^ ω₀ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le hβ_ge) hM0.le
      _ = ε ^ ω₀ * M ^ (1 - ω₀) := (hrewrite ω₀).symm
      _ = M ^ (1 - ω₀) * ε ^ ω₀ := mul_comm _ _
  -- Rescale `g(z) = f(x₀ + (r/2) * z)` on `ball 0 2`
  let g : ℂ → ℂ := fun z => f ((x₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * z)
  have hg_mem : ∀ z ∈ Metric.ball (0 : ℂ) 2, (x₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * z ∈ Metric.ball (x₀ : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 2) := by
    intro z hz
    have haff : DifferentiableAt ℂ (fun w : ℂ => (x₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * w) z := by fun_prop
    exact ((hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hg_mem z hz))).comp z haff).differentiableWithinAt
  have hg_M : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖g z‖ ≤ M := fun z hz => hf_M _ (hg_mem z hz)
  have hg_ε : ∀ t : ℝ, |t| < 2 → ‖g (t : ℂ)‖ ≤ ε := by
    intro t ht
    have hcast : (x₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * (t : ℂ) = ((x₀ + (r / 2) * t : ℝ) : ℂ) := by
      push_cast; ring
    dsimp [g]; rw [hcast]
    apply hf_ε
    rw [show x₀ + r / 2 * t - x₀ = (r / 2) * t by ring, abs_mul, abs_of_pos (by positivity : 0 < r / 2)]
    nlinarith
  set w₀ : ℂ := (u - (x₀ : ℂ)) / ((r / 2 : ℝ) : ℂ)
  have hw₀_norm : ‖w₀‖ < 1 / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    dsimp [w₀]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
    rw [div_lt_iff₀ (by positivity : 0 < r / 2)]
    linarith
  have hg_w₀ : g w₀ = f u := by
    dsimp [g, w₀]
    have hr2_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [mul_div_cancel₀ _ hr2_ne, add_sub_cancel]
  rw [← hg_w₀]
  by_cases him : 0 ≤ w₀.im
  · exact hupper g hg_diff hg_M hg_ε w₀ hw₀_norm him
  · -- Conjugate reflection `g_bar z = conj (g (conj z))`
    let g_bar : ℂ → ℂ := fun z => starRingEnd ℂ (g (starRingEnd ℂ z))
    have hg_bar_diff : DifferentiableOn ℂ g_bar (Metric.ball (0 : ℂ) 2) := by
      intro z hz
      have hconj_mem : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have hdg := (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hconj_mem)).hasDerivAt
      have hhas : HasDerivAt g_bar (starRingEnd ℂ (deriv g (starRingEnd ℂ z))) z := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdg
        have hcont_conj : Continuous (starRingEnd ℂ) := Complex.continuous_conj
        have hmap := (hcont_conj.tendsto _).comp (hslope.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((hcont_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds |>.trans (by simp))
            (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              exact Set.mem_compl_singleton_iff.mpr
                ((map_ne_zero (starRingEnd ℂ)).mpr (Set.mem_compl_singleton_iff.mp ht)))))
        refine hmap.congr fun t => ?_
        simp only [Function.comp_apply, smul_eq_mul, g_bar, map_mul, map_inv₀, map_sub, map_add,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
      exact hhas.differentiableAt.differentiableWithinAt
    have hg_bar_M : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖g_bar z‖ ≤ M := by
      intro z hz
      dsimp [g_bar]
      rw [Complex.norm_conj]
      exact hg_M _ (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hg_bar_ε : ∀ t : ℝ, |t| < 2 → ‖g_bar (t : ℂ)‖ ≤ ε := by
      intro t ht
      dsimp [g_bar]
      rw [Complex.conj_ofReal, Complex.norm_conj]
      exact hg_ε t ht
    have hconj_norm : ‖starRingEnd ℂ w₀‖ < 1 / 2 := by rwa [Complex.norm_conj]
    have hconj_im : 0 ≤ (starRingEnd ℂ w₀).im := by
      simp only [Complex.conj_im]; linarith
    have hres := hupper g_bar hg_bar_diff hg_bar_M hg_bar_ε (starRingEnd ℂ w₀) hconj_norm hconj_im
    simpa [g_bar] using hres

/-- **Lemma 2.1 (`cmp:two`, eq. `cmp:twobd`): General domain two-constants lemma.** -/
theorem lemma_2_1_domain {Ω K : Set ℂ} {a b : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hab : a < b)
    (hE_sub : ∀ x ∈ Set.Icc a b, (x : ℂ) ∈ Ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ ω_K : ℝ, ω_K ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ {M ε : ℝ} {f : ℂ → ℂ},
        0 < ε → ε ≤ M →
        DifferentiableOn ℂ f Ω →
        (∀ u ∈ Ω, ‖f u‖ ≤ M) →
        (∀ x ∈ Set.Icc a b, ‖f (x : ℂ)‖ ≤ ε) →
        ∀ u ∈ K, ‖f u‖ ≤ M ^ (1 - ω_K) * ε ^ ω_K := by
  let Good : Set ℂ :=
    {z ∈ Ω | ∃ (r ω : ℝ), 0 < r ∧ ω ∈ Set.Ioc (0 : ℝ) 1 ∧ Metric.ball z r ⊆ Ω ∧
      ∀ {M ε : ℝ} {f : ℂ → ℂ}, 0 < ε → ε ≤ M → DifferentiableOn ℂ f Ω →
        (∀ u ∈ Ω, ‖f u‖ ≤ M) → (∀ x ∈ Set.Icc a b, ‖f (x : ℂ)‖ ≤ ε) →
        ∀ u ∈ Metric.ball z r, ‖f u‖ ≤ M ^ (1 - ω) * ε ^ ω}
  have hGood_sub : Good ⊆ Ω := fun z hz => hz.1
  -- 1. `Good` is nonempty: contains midpoint `(a + b) / 2`
  have hGood_nonempty : Good.Nonempty := by
    set x₀ : ℝ := (a + b) / 2
    have hx₀_mem : (x₀ : ℂ) ∈ Ω := hE_sub x₀ ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ_open (x₀ : ℂ) hx₀_mem
    set r : ℝ := min r₀ ((b - a) / 2)
    have hr_pos : 0 < r := lt_min hr₀ (by linarith)
    have hr_ball : Metric.ball (x₀ : ℂ) r ⊆ Ω :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
    let ω₀ : ℝ := 1 - (2 / Real.pi) * Real.arctan (4 / 3)
    have hω₀_pos : 0 < ω₀ := by
      dsimp [ω₀]
      have harc : Real.arctan (4 / 3) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hmul : (2 / Real.pi) * Real.arctan (4 / 3) < (2 / Real.pi) * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left harc (by positivity)
      have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_pos.ne']
      linarith
    have hω₀_le : ω₀ ≤ 1 := by
      dsimp [ω₀]
      have : 0 ≤ (2 / Real.pi) * Real.arctan (4 / 3) :=
        mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (by norm_num))
      linarith
    refine ⟨(x₀ : ℂ), hx₀_mem, r / 4, ω₀, by positivity, ⟨hω₀_pos, hω₀_le⟩,
      (Metric.ball_subset_ball (by linarith)).trans hr_ball, ?_⟩
    intro M ε f hε0 hεM hf_diff hf_M hf_ε u hu
    apply base_ball_two_constants hr_pos hε0 hεM (hf_diff.mono hr_ball)
      (fun v hv => hf_M v (hr_ball hv)) _ u hu
    intro x hx
    apply hf_ε x
    have hr_le : r ≤ (b - a) / 2 := min_le_right _ _
    have hx' := abs_lt.mp hx
    constructor <;> (dsimp [x₀] at hx'; linarith)
  -- 2. `Good` is open
  have hGood_open : IsOpen Good := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzΩ, r, ω, hr, hω, hball, hbd⟩
    refine ⟨r, hr, fun w hw => ?_⟩
    have hwΩ : w ∈ Ω := hball hw
    have hr' : 0 < r - dist w z := sub_pos.mpr (Metric.mem_ball.mp hw)
    have hsub : Metric.ball w (r - dist w z) ⊆ Metric.ball z r := by
      intro p hp
      rw [Metric.mem_ball] at hp ⊢
      linarith [dist_triangle p w z]
    exact ⟨hwΩ, r - dist w z, ω, hr', hω, hsub.trans hball,
      fun hε0 hεM hf_diff hf_M hf_ε u hu => hbd hε0 hεM hf_diff hf_M hf_ε u (hsub hu)⟩
  -- 3. `Ω \ Good` is open (by Hadamard three-circles!)
  have hBad_open : IsOpen (Ω \ Good) := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzΩ, hzNotGood⟩
    obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hΩ_open z hzΩ
    refine ⟨R / 4, by positivity, fun w hw => ⟨hballR (Metric.ball_subset_ball (by linarith) hw), ?_⟩⟩
    intro hwGood
    apply hzNotGood
    rcases hwGood with ⟨_, r₁_raw, ω₁, hr₁_raw, hω₁, _, hbd₁⟩
    set r₁ : ℝ := min r₁_raw (R / 4)
    have hr₁_pos : 0 < r₁ := lt_min hr₁_raw (by positivity)
    have hr₁_lt : r₁ < R / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hsub34 : Metric.ball w (3 * R / 4) ⊆ Metric.ball z R := by
      intro p hp
      rw [Metric.mem_ball] at hp hw ⊢
      linarith [dist_triangle p w z]
    have hsub34Ω : Metric.ball w (3 * R / 4) ⊆ Ω := hsub34.trans hballR
    have hz_in_half : Metric.ball z (R / 4) ⊆ Metric.ball w (R / 2) := by
      intro p hp
      rw [Metric.mem_ball] at hp hw ⊢
      rw [dist_comm w z] at hw
      linarith [dist_triangle p z w]
    set α : ℝ := Real.log ((3 * R / 4) / (R / 2)) / Real.log ((3 * R / 4) / r₁)
    have hlog_den : 0 < Real.log ((3 * R / 4) / r₁) :=
      Real.log_pos ((one_lt_div hr₁_pos).mpr (by linarith))
    have hα_pos : 0 < α :=
      div_pos (Real.log_pos ((one_lt_div (by positivity : 0 < R / 2)).mpr (by linarith))) hlog_den
    have hα_le : α ≤ 1 := by
      dsimp [α]
      rw [div_le_one hlog_den]
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hr₁_pos hr₁_lt.le)
    refine ⟨hzΩ, R / 4, α * ω₁, by positivity,
      ⟨mul_pos hα_pos hω₁.1, by nlinarith [hω₁.1, hω₁.2]⟩,
      (Metric.ball_subset_ball (by linarith)).trans hballR, ?_⟩
    intro M ε f hε0 hεM hf_diff hf_M hf_ε u hu
    have hM0 : 0 < M := lt_of_lt_of_le hε0 hεM
    set B : ℝ := M ^ (1 - ω₁) * ε ^ ω₁
    have hB0 : 0 < B := mul_pos (Real.rpow_pos_of_pos hM0 _) (Real.rpow_pos_of_pos hε0 _)
    have hBM : B ≤ M := by
      dsimp [B]
      have hpow : ε ^ ω₁ ≤ M ^ ω₁ := Real.rpow_le_rpow hε0.le hεM hω₁.1.le
      calc M ^ (1 - ω₁) * ε ^ ω₁
          ≤ M ^ (1 - ω₁) * M ^ ω₁ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM0.le _)
        _ = M ^ ((1 - ω₁) + ω₁) := (Real.rpow_add hM0 _ _).symm
        _ = M := by rw [sub_add_cancel, Real.rpow_one]
    have h3c := hadamard_three_circles hr₁_pos hr₁_lt (by linarith : R / 2 < 3 * R / 4)
      hB0 hBM (hf_diff.mono hsub34Ω) (fun p hp => hf_M p (hsub34Ω hp))
      (fun p hp => hbd₁ hε0 hεM hf_diff hf_M hf_ε p (Metric.ball_subset_ball (min_le_left _ _) hp))
      u (hz_in_half hu)
    have hsimp : M ^ (1 - α) * B ^ α = M ^ (1 - α * ω₁) * ε ^ (α * ω₁) := by
      dsimp [B]
      rw [Real.mul_rpow (Real.rpow_nonneg hM0.le _) (Real.rpow_nonneg hε0.le _),
        ← Real.rpow_mul hM0.le, ← Real.rpow_mul hε0.le, ← mul_assoc, ← Real.rpow_add hM0]
      congr 2 <;> ring
    rwa [hsimp] at h3c
  -- 4. By connectedness of `Ω`, `Ω ⊆ Good`
  have hΩ_sub_Good : Ω ⊆ Good := by
    by_contra hnot
    have hBad_ne : (Ω ∩ (Ω \ Good)).Nonempty := by
      obtain ⟨z, hzΩ, hzG⟩ := Set.not_subset.mp hnot
      exact ⟨z, hzΩ, hzΩ, hzG⟩
    have hGood_inter : (Ω ∩ Good).Nonempty := by
      obtain ⟨z, hz⟩ := hGood_nonempty
      exact ⟨z, hGood_sub hz, hz⟩
    have hcov : Ω ⊆ Good ∪ (Ω \ Good) := fun z hz => by
      by_cases h : z ∈ Good
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
    have hconn := hΩ_conn.isPreconnected Good (Ω \ Good) hGood_open hBad_open hcov
      hGood_inter hBad_ne
    obtain ⟨z, _, hzG, _, hzNG⟩ := hconn
    exact hzNG hzG
  -- 5. Finite open cover of compact `K ⊆ Ω ⊆ Good`
  by_cases hK_empty : K = ∅
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    intro M ε f _ _ _ _ _ u hu; rw [hK_empty] at hu; exact False.elim hu
  · have hK_ne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hK_empty
    choose r ω hr hω hball hbd using fun (z : K) => (hΩ_sub_Good (hK_sub z.2)).2
    have hcov : K ⊆ ⋃ z : K, Metric.ball (z : ℂ) (r z) := fun z hz =>
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr ⟨z, hz⟩)⟩
    obtain ⟨t, ht_cov⟩ := hK_comp.elim_finite_subcover (fun z : K => Metric.ball (z : ℂ) (r z))
      (fun _ => Metric.isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨z, hz⟩ := hK_ne
      obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
      exact ⟨w, hw⟩
    set ω_K : ℝ := t.inf' ht_ne ω
    have hω_K_pos : 0 < ω_K := by
      rw [Finset.lt_inf'_iff]; intro z _; exact (hω z).1
    have hω_K_le : ω_K ≤ 1 := by
      obtain ⟨z, hz⟩ := ht_ne
      exact (Finset.inf'_le ω hz).trans (hω z).2
    refine ⟨ω_K, ⟨hω_K_pos, hω_K_le⟩, ?_⟩
    intro M ε f hε0 hεM hf_diff hf_M hf_ε u hu
    obtain ⟨z, hzt, huz⟩ := Set.mem_iUnion₂.mp (ht_cov hu)
    have h1 := hbd z hε0 hεM hf_diff hf_M hf_ε u huz
    have hM0 : 0 < M := lt_of_lt_of_le hε0 hεM
    have hω_le : ω_K ≤ ω z := Finset.inf'_le ω hzt
    have hq_le : ε / M ≤ 1 := (div_le_one hM0).mpr hεM
    have hq_pos : 0 < ε / M := div_pos hε0 hM0
    have hrewrite : ∀ s : ℝ, M ^ (1 - s) * ε ^ s = M * (ε / M) ^ s := by
      intro s
      rw [Real.div_rpow hε0.le hM0.le, Real.rpow_sub hM0, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hM0 s).ne']
    calc ‖f u‖
        ≤ M ^ (1 - ω z) * ε ^ ω z := h1
      _ = M * (ε / M) ^ ω z := hrewrite (ω z)
      _ ≤ M * (ε / M) ^ ω_K :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le hω_le) hM0.le
      _ = M ^ (1 - ω_K) * ε ^ ω_K := (hrewrite ω_K).symm

end ContinuumAnalyticMass
