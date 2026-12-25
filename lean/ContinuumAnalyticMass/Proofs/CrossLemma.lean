-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContinuumAnalyticMass.Defs.Core
public import ContinuumAnalyticMass.Proofs.TwoConstants

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-!
# Lemma 4.2 (`ana:cross`): Elementary Cross Lemma in `ℂ × ℂ`

Proves Lemma 4.2 unconditionally from Lean's three standard axioms:
Given an open disc `U = B(u₀, r_u) ⊂ ℂ` centered at `u₀ ∈ ℝ`, `I = U ∩ ℝ`, nonempty connected
open sets `D₀ ⊆ D ⊆ ℂ`, and `F : ℂ → ℂ → ℂ` jointly analytic on `U × D₀`, analytic in `z ∈ D`
for each real `u ∈ I`, and bounded by `M` on `(U × D₀) ∪ (I × D)`: for every compact `K ⊆ D`,
there exist an open disc `U_K = B(u₀, r_K) ⊆ U`, an open neighborhood `D_K ⊆ D` of `K`, and a
jointly analytic function `F_ext` on `U_K × D_K` agreeing with `F` on
`(U_K × (D₀ ∩ D_K)) ∪ ((U_K ∩ ℝ) × D_K)`.
-/

namespace ContinuumAnalyticMass

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

/-! ### Part 1: Arbitrary-Exponent Two-Constants Estimate on a Real-Centered Disc -/

private lemma exp_I_mul_add_one_ne_zero' {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ Real.pi / 2) :
    Complex.exp (Complex.I * z) + 1 ≠ 0 := by
  intro h
  have hre : (Complex.exp (Complex.I * z) + 1).re = 0 := by rw [h]; rfl
  have hexp : (Complex.exp (Complex.I * z)).re = Real.exp (-z.im) * Real.cos z.re := by
    rw [Complex.exp_re]; simp [Complex.mul_re, Complex.mul_im]
  have hcos : 0 ≤ Real.cos z.re :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hz1⟩
  have hpos : 0 ≤ Real.exp (-z.im) * Real.cos z.re := mul_nonneg (Real.exp_pos _).le hcos
  simp only [Complex.add_re, Complex.one_re, hexp] at hre
  linarith

private lemma cayley_norm_le_one' {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ Real.pi / 2) :
    ‖(Complex.exp (Complex.I * z) - 1) / (Complex.exp (Complex.I * z) + 1)‖ ≤ 1 := by
  set w : ℂ := Complex.exp (Complex.I * z)
  have hw_re : 0 ≤ w.re := by
    have : w.re = Real.exp (-z.im) * Real.cos z.re := by
      dsimp [w]; rw [Complex.exp_re]; simp [Complex.mul_re, Complex.mul_im]
    rw [this]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hz1⟩)
  have hden : w + 1 ≠ 0 := exp_I_mul_add_one_ne_zero' hz0 hz1
  have hle : ‖w - 1‖ ≤ ‖w + 1‖ := by
    have hsq : ‖w - 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      nlinarith
    nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr hden)).mpr hle

/-- Two-constants estimate on a real-centered disc with exponent arbitrarily close to `1`:
for any `ω ∈ (0, 1)`, there exists `c ∈ (0, 1/2)` such that for every `u₀ : ℝ`, `r > 0`,
`0 < ε ≤ M`, and analytic `f` on `B(u₀, r)` with `‖f‖ ≤ M` on `B(u₀, r)` and `‖f‖ ≤ ε` on
`(u₀ - r, u₀ + r)`, we have `‖f u‖ ≤ M ^ (1 - ω) * ε ^ ω` for all `u ∈ B(u₀, c * r)`. -/
lemma ball_two_constants_close_to_one {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
      ∀ {u₀ r M ε : ℝ} {f : ℂ → ℂ},
        0 < r → 0 < ε → ε ≤ M →
        DifferentiableOn ℂ f (Metric.ball (u₀ : ℂ) r) →
        (∀ u ∈ Metric.ball (u₀ : ℂ) r, ‖f u‖ ≤ M) →
        (∀ x : ℝ, |x - u₀| < r → ‖f (x : ℂ)‖ ≤ ε) →
        ∀ u ∈ Metric.ball (u₀ : ℂ) (c * r), ‖f u‖ ≤ M ^ (1 - ω) * ε ^ ω := by
  set α_max : ℝ := (1 - ω) * (Real.pi / 2)
  have hα_pos : 0 < α_max := mul_pos (sub_pos.mpr hω1) (half_pos Real.pi_pos)
  have hα_lt : α_max < Real.pi / 2 := by
    dsimp [α_max]; nlinarith [Real.pi_pos]
  set T : ℝ := Real.tan α_max
  have hT_pos : 0 < T := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  set δ : ℝ := min (1 / 4) (T / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_leT4 : δ ≤ T / 4 := min_le_right _ _
  refine ⟨δ / 2, half_pos hδ_pos, by linarith, ?_⟩
  intro u₀ r M ε f hr hε0 hεM hf_diff hf_M hf_ε u hu
  have hM0 : 0 < M := lt_of_lt_of_le hε0 hεM
  have hupper : ∀ (g : ℂ → ℂ),
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 2) →
      (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖g z‖ ≤ M) →
      (∀ t : ℝ, |t| < 2 → ‖g (t : ℂ)‖ ≤ ε) →
      ∀ w₀ : ℂ, ‖w₀‖ < δ → 0 ≤ w₀.im →
        ‖g w₀‖ ≤ M ^ (1 - ω) * ε ^ ω := by
    intro g hg_diff hg_M hg_ε w₀ hw₀_norm hw₀_im
    let w : ℂ → ℂ := fun ζ =>
      (Complex.exp (Complex.I * ζ) - 1) / (Complex.exp (Complex.I * ζ) + 1)
    let h : ℂ → ℂ := g ∘ w
    have hw_ball : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2),
        w ζ ∈ Metric.ball (0 : ℂ) 2 := fun ζ hζ => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (cayley_norm_le_one' hζ.1 hζ.2) (by norm_num)
    have hh_diffAt : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2),
        DifferentiableAt ℂ h ζ := fun ζ hζ => by
      have hden : Complex.exp (Complex.I * ζ) + 1 ≠ 0 := exp_I_mul_add_one_ne_zero' hζ.1 hζ.2
      have hw_diff : DifferentiableAt ℂ w ζ :=
        ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.I * z) - 1) ζ).div
          (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.I * z) + 1) ζ) hden)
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
        Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2)) :=
      ⟨M, by rintro y ⟨ζ, hζ, rfl⟩; exact hg_M (w ζ) (hw_ball ζ hζ)⟩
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
        rw [abs_lt]; constructor
        · rw [lt_div_iff₀ (by linarith)]; linarith
        · rw [div_lt_iff₀ (by linarith)]; linarith
      change ‖g (w ζ)‖ ≤ ε; rw [hw_eq]; exact hg_ε t ht_abs
    have hright : ∀ ζ ∈ Complex.re ⁻¹' ({Real.pi / 2} : Set ℝ), ‖h ζ‖ ≤ M := fun ζ hζ =>
      have hre : ζ.re = Real.pi / 2 := hζ
      hg_M (w ζ) (hw_ball ζ ⟨by linarith [Real.pi_pos], by linarith⟩)
    have h1sub_ne : (1 : ℂ) - w₀ ≠ 0 := by
      intro heq
      have : w₀ = 1 := by linear_combination -heq
      rw [this, norm_one] at hw₀_norm; linarith
    set Z₀ : ℂ := (1 + w₀) / (1 - w₀)
    have h1sub_sq_pos : 0 < ‖1 - w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1sub_ne)
    have hZ₀_re : Z₀.re = (1 - ‖w₀‖ ^ 2) / ‖1 - w₀‖ ^ 2 := by
      dsimp [Z₀]
      rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im]
      have hpos : 0 < (1 - w₀.re) * (1 - w₀.re) + (0 - w₀.im) * (0 - w₀.im) := by
        simpa [Complex.normSq_apply] using Complex.normSq_pos.mpr h1sub_ne
      field_simp [hpos.ne']; ring
    have hZ₀_im : Z₀.im = (2 * w₀.im) / ‖1 - w₀‖ ^ 2 := by
      dsimp [Z₀]
      rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im]
      have hpos : 0 < (1 - w₀.re) * (1 - w₀.re) + (0 - w₀.im) * (0 - w₀.im) := by
        simpa [Complex.normSq_apply] using Complex.normSq_pos.mpr h1sub_ne
      field_simp [hpos.ne']; ring
    have h1w_pos : (1 / 2 : ℝ) < 1 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
    have hZ₀_re_pos : 0 < Z₀.re := by rw [hZ₀_re]; exact div_pos (by linarith) h1sub_sq_pos
    have hZ₀_im_nn : 0 ≤ Z₀.im := by rw [hZ₀_im]; exact div_nonneg (by linarith) h1sub_sq_pos.le
    have hZ₀_ne : Z₀ ≠ 0 := by intro hz; rw [hz, Complex.zero_re] at hZ₀_re_pos; linarith
    have hw₀_im_le : w₀.im ≤ δ := le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm w₀) hw₀_norm.le)
    have hratio : Z₀.im / Z₀.re ≤ T := by
      rw [hZ₀_im, hZ₀_re, div_div_div_cancel_right₀ h1sub_sq_pos.ne']
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    set θ₀ : ℝ := Real.arctan (Z₀.im / Z₀.re)
    have hθ₀_nn : 0 ≤ θ₀ := Real.arctan_nonneg.mpr (div_nonneg hZ₀_im_nn hZ₀_re_pos.le)
    have hθ₀_le : θ₀ ≤ α_max := by
      calc θ₀ ≤ Real.arctan T := Real.arctan_mono hratio
        _ = α_max := Real.arctan_tan (by linarith [Real.pi_pos]) hα_lt
    have hθ₀_lt : θ₀ < Real.pi / 2 := lt_of_le_of_lt hθ₀_le hα_lt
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
      dsimp [w]; rw [hexp_ζ₀]; dsimp [Z₀]
      have hden_ne : (1 + w₀) / (1 - w₀) + 1 ≠ 0 := by
        have : (1 + w₀) / (1 - w₀) + 1 = 2 / (1 - w₀) := by field_simp [h1sub_ne]; ring
        rw [this]; exact div_ne_zero (by norm_num) h1sub_ne
      field_simp [h1sub_ne, hden_ne]; ring
    have hbd := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (f := h) (z := ζ₀) (a := ε) (b := M) (l := 0) (u := Real.pi / 2)
      (by linarith [Real.pi_pos]) hζ₀_mem hh_diffCont hh_bdd hleft hright
    have hh_eval : h ζ₀ = g w₀ := by dsimp [h]; rw [hw_ζ₀]
    rw [hh_eval] at hbd
    set β : ℝ := 1 - (ζ₀.re - 0) / (Real.pi / 2 - 0)
    have hβ_ge : ω ≤ β := by
      dsimp [β]; rw [hζ₀_re, sub_zero, sub_zero]
      have hdiv_le : θ₀ / (Real.pi / 2) ≤ 1 - ω := by
        rw [div_le_iff₀ (half_pos Real.pi_pos)]
        exact hθ₀_le
      linarith
    have hq_le : ε / M ≤ 1 := (div_le_one hM0).mpr hεM
    have hq_pos : 0 < ε / M := div_pos hε0 hM0
    have hrewrite : ∀ s : ℝ, ε ^ s * M ^ (1 - s) = M * (ε / M) ^ s := by
      intro s
      rw [Real.div_rpow hε0.le hM0.le, Real.rpow_sub hM0, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hM0 s).ne']
    calc ‖g w₀‖
        ≤ ε ^ β * M ^ (1 - β) := by
          have h1 : (ζ₀.re - 0) / (Real.pi / 2 - 0) = 1 - β := by dsimp [β]; ring
          rw [h1] at hbd; exact hbd
      _ = M * (ε / M) ^ β := hrewrite β
      _ ≤ M * (ε / M) ^ ω :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le hβ_ge) hM0.le
      _ = ε ^ ω * M ^ (1 - ω) := (hrewrite ω).symm
      _ = M ^ (1 - ω) * ε ^ ω := mul_comm _ _
  let g : ℂ → ℂ := fun z => f ((u₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * z)
  have hg_mem : ∀ z ∈ Metric.ball (0 : ℂ) 2, (u₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * z ∈ Metric.ball (u₀ : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 2) := fun z hz => by
    have haff : DifferentiableAt ℂ (fun w : ℂ => (u₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * w) z := by fun_prop
    exact ((hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hg_mem z hz))).comp z haff).differentiableWithinAt
  have hg_M : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖g z‖ ≤ M := fun z hz => hf_M _ (hg_mem z hz)
  have hg_ε : ∀ t : ℝ, |t| < 2 → ‖g (t : ℂ)‖ ≤ ε := fun t ht => by
    have hcast : (u₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * (t : ℂ) = ((u₀ + (r / 2) * t : ℝ) : ℂ) := by
      push_cast; ring
    dsimp [g]; rw [hcast]; apply hf_ε
    rw [show u₀ + r / 2 * t - u₀ = (r / 2) * t by ring, abs_mul, abs_of_pos (half_pos hr)]
    nlinarith
  set w₀ : ℂ := (u - (u₀ : ℂ)) / ((r / 2 : ℝ) : ℂ)
  have hw₀_norm : ‖w₀‖ < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    dsimp [w₀]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr),
      div_lt_iff₀ (half_pos hr)]
    linarith
  have hg_w₀ : g w₀ = f u := by
    dsimp [g, w₀]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (half_pos hr).ne'), add_sub_cancel]
  rw [← hg_w₀]
  by_cases him : 0 ≤ w₀.im
  · exact hupper g hg_diff hg_M hg_ε w₀ hw₀_norm him
  · let g_bar : ℂ → ℂ := fun z => starRingEnd ℂ (g (starRingEnd ℂ z))
    have hg_bar_diff : DifferentiableOn ℂ g_bar (Metric.ball (0 : ℂ) 2) := fun z hz => by
      have hconj_mem : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have hdg := (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hconj_mem)).hasDerivAt
      have hhas : HasDerivAt g_bar (starRingEnd ℂ (deriv g (starRingEnd ℂ z))) z := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdg
        have hmap := (Complex.continuous_conj.tendsto _).comp (hslope.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds |>.trans (by simp))
            (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              exact Set.mem_compl_singleton_iff.mpr
                ((map_ne_zero (starRingEnd ℂ)).mpr (Set.mem_compl_singleton_iff.mp ht)))))
        refine hmap.congr fun t => ?_
        simp only [Function.comp_apply, smul_eq_mul, g_bar, map_mul, map_inv₀, map_sub, map_add,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
      exact hhas.differentiableAt.differentiableWithinAt
    have hg_bar_M : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖g_bar z‖ ≤ M := fun z hz => by
      dsimp [g_bar]; rw [Complex.norm_conj]
      exact hg_M _ (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hg_bar_ε : ∀ t : ℝ, |t| < 2 → ‖g_bar (t : ℂ)‖ ≤ ε := fun t ht => by
      dsimp [g_bar]; rw [Complex.conj_ofReal, Complex.norm_conj]; exact hg_ε t ht
    have hres := hupper g_bar hg_bar_diff hg_bar_M hg_bar_ε (starRingEnd ℂ w₀)
      (by rwa [Complex.norm_conj]) (by simp only [Complex.conj_im]; linarith)
    simpa [g_bar] using hres

/-! ### Part 2: Single-Step Disc Propagation in `ℂ × ℂ` -/

/-- Cauchy coefficient bound for `cauchyPowerSeries f z₁ R k (fun _ => 1)`:
`‖cauchyPowerSeries f z₁ R k (fun _ => 1)‖ ≤ M / R ^ k`. -/
private lemma norm_cauchyPowerSeries_le {f : ℂ → ℂ} {z₁ : ℂ} {r_z : ℝ} {s : NNReal} {M : ℝ}
    (hs0 : 0 < s) (hs1 : (s : ℝ) < r_z) (hM : 0 ≤ M)
    (hbdd : ∀ z ∈ Metric.ball z₁ r_z, ‖f z‖ ≤ M) (k : ℕ) :
    ‖cauchyPowerSeries f z₁ s k (fun _ => (1 : ℂ))‖ ≤ M / (s : ℝ) ^ k := by
  have hs0R : (0 : ℝ) < (s : ℝ) := hs0
  have hcb : Metric.closedBall z₁ (s : ℝ) ⊆ Metric.ball z₁ r_z := Metric.closedBall_subset_ball hs1
  rw [cauchyPowerSeries_apply]
  simp only [smul_eq_mul, Finset.prod_const_one, mul_one]
  rw [norm_mul, norm_inv]
  have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [h2pi]
  have hci := circleIntegral.norm_integral_le_of_norm_le_const (c := z₁) (R := (s : ℝ))
    (f := fun z : ℂ => (1 / (z - z₁)) ^ k * ((z - z₁)⁻¹ * f z))
    (C := (s : ℝ)⁻¹ ^ (k + 1) * M) hs0R.le (fun z hz => by
      have hdist : ‖z - z₁‖ = (s : ℝ) := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hbdz := hbdd z (hcb (Metric.sphere_subset_closedBall hz))
      rw [one_div, norm_mul, norm_mul, norm_pow, norm_inv, hdist]
      calc (s : ℝ)⁻¹ ^ k * ((s : ℝ)⁻¹ * ‖f z‖)
          = (s : ℝ)⁻¹ ^ (k + 1) * ‖f z‖ := by rw [pow_succ]; ring
        _ ≤ (s : ℝ)⁻¹ ^ (k + 1) * M := mul_le_mul_of_nonneg_left hbdz (by positivity))
  have hpi : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(z₁, (s : ℝ)), (1 / (z - z₁)) ^ k * ((z - z₁)⁻¹ * f z)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (s : ℝ) * ((s : ℝ)⁻¹ ^ (k + 1) * M)) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = M / (s : ℝ) ^ k := by
        rw [inv_pow, pow_succ]
        field_simp [hpi.ne', hs0R.ne']

/-- Cauchy derivative bound on an open ball in any complex normed space `E`. -/
private lemma norm_fderiv_ball_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {p : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball p r))
    (hbdd : ∀ q ∈ Metric.ball p r, ‖f q‖ ≤ M) :
    ‖fderiv ℂ f p‖ ≤ M / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hr.le) fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hslice : ∀ s : ℝ, 0 < s → s < r / ‖v‖ → ‖fderiv ℂ f p v‖ ≤ M / s := by
    intro s hs0 hs1
    let g : ℂ → ℂ := fun ζ => f (p + ζ • v)
    have hmem : ∀ ζ ∈ Metric.ball (0 : ℂ) (r / ‖v‖), p + ζ • v ∈ Metric.ball p r := fun ζ hζ => by
      rw [Metric.mem_ball, dist_zero_right] at hζ
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (lt_div_iff₀ hv_pos).mp hζ
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (r / ‖v‖)) := fun ζ hζ =>
      ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem ζ hζ))).comp ζ
        (by fun_prop)).differentiableWithinAt
    have hdg : deriv g 0 = fderiv ℂ f p v := by
      have h1 : HasFDerivAt f (fderiv ℂ f p) (p + (0 : ℂ) • v) := by
        simpa using (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).hasFDerivAt
      have h2 : HasDerivAt (fun ζ : ℂ => p + ζ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add p
      exact (h1.comp_hasDerivAt 0 h2).deriv
    rw [← hdg, ← Complex.cderiv_eq_deriv Metric.isOpen_ball hg_diff hs0 (Metric.closedBall_subset_ball hs1)]
    exact Complex.norm_cderiv_le hs0 fun ζ hζ =>
      hbdd _ (hmem ζ (Metric.closedBall_subset_ball hs1 (Metric.sphere_subset_closedBall hζ)))
  have hcont : ContinuousAt (fun s : ℝ => M / s) (r / ‖v‖) :=
    continuousAt_const.div continuousAt_id (div_pos hr hv_pos).ne'
  have hev : ∀ᶠ s : ℝ in 𝓝[<] (r / ‖v‖), ‖fderiv ℂ f p v‖ ≤ M / s := by
    filter_upwards [Ioo_mem_nhdsLT (div_pos hr hv_pos)] with s hs
    exact hslice s hs.1 hs.2
  have hlim := ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  rw [div_div_eq_mul_div] at hlim
  calc ‖fderiv ℂ f p v‖ ≤ M * ‖v‖ / r := hlim
    _ = M / r * ‖v‖ := by ring

/-- Uniform limit of jointly holomorphic functions on `B(u₀, r_u) × B(z₁, r_z)` is jointly
holomorphic on `B(u₀, r_u) × B(z₁, r_z)`. -/
private lemma differentiableOn_prod_of_tendstoUniformlyOn
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {F : ℕ → ℂ × ℂ → ℂ} {G : ℂ × ℂ → ℂ}
    (hF : ∀ N : ℕ, DifferentiableOn ℂ (F N) (U ×ˢ V))
    (hunif : TendstoUniformlyOn F G atTop (U ×ˢ V)) :
    DifferentiableOn ℂ G (U ×ˢ V) := by
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.prod hV) p hp
  have hsub2 : Metric.ball p (r / 2) ⊆ U ×ˢ V := (Metric.ball_subset_ball (by linarith)).trans hball
  -- Uniform Cauchy on `ball p (r / 2)` for `fderiv ℂ (F N)` via Cauchy bound on `ball q (r / 2)`
  have hdiff_fd : ∀ N M : ℕ, ∀ q ∈ Metric.ball p (r / 2), ∀ ε > 0,
      (∀ w ∈ U ×ˢ V, ‖F N w - F M w‖ ≤ ε) →
      ‖fderiv ℂ (F N) q - fderiv ℂ (F M) q‖ ≤ ε / (r / 2) := by
    intro N M q hq ε hε hbd
    have hsub_q : Metric.ball q (r / 2) ⊆ U ×ˢ V := fun w hw => hball (by
      rw [Metric.mem_ball] at hw hq ⊢; linarith [dist_triangle w q p])
    have hsub_diff : DifferentiableOn ℂ (fun w => F N w - F M w) (Metric.ball q (r / 2)) :=
      ((hF N).mono hsub_q).sub ((hF M).mono hsub_q)
    have hfd_sub : fderiv ℂ (fun w => F N w - F M w) q = fderiv ℂ (F N) q - fderiv ℂ (F M) q :=
      fderiv_sub ((hF N).differentiableAt ((hU.prod hV).mem_nhds (hsub2 hq)))
        ((hF M).differentiableAt ((hU.prod hV).mem_nhds (hsub2 hq)))
    rw [← hfd_sub]
    exact norm_fderiv_ball_le (half_pos hr) hε.le hsub_diff (fun w hw => hbd w (hsub_q hw))
  have hcau_F : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M ≥ N₀, ∀ w ∈ U ×ˢ V, ‖F N w - F M w‖ ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε))
    refine ⟨N₀, fun N hN M hM w hw => ?_⟩
    have h1 := hN₀ N hN w hw
    have h2 := hN₀ M hM w hw
    rw [dist_eq_norm] at h1 h2
    calc ‖F N w - F M w‖ = ‖(F N w - G w) + (G w - F M w)‖ := by ring_nf
      _ ≤ ‖F N w - G w‖ + ‖G w - F M w‖ := norm_add_le _ _
      _ = ‖G w - F N w‖ + ‖G w - F M w‖ := by rw [norm_sub_rev]
      _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2.le
      _ = ε := add_halves ε
  let G' : ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun q => limUnder atTop (fun N : ℕ => fderiv ℂ (F N) q)
  have hG'_tend : ∀ q ∈ Metric.ball p (r / 2),
      Tendsto (fun N : ℕ => fderiv ℂ (F N) q) atTop (nhds (G' q)) := by
    intro q hq
    have hcau_q : CauchySeq (fun N : ℕ => fderiv ℂ (F N) q) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hcau_F (ε * (r / 2) / 2) (by positivity)
      refine ⟨N₀, fun N hN M hM => ?_⟩
      rw [dist_eq_norm]
      have h1 := hdiff_fd N M q hq (ε * (r / 2) / 2) (by positivity) (hN₀ N hN M hM)
      have h2 : ε * (r / 2) / 2 / (r / 2) = ε / 2 := by field_simp [(half_pos hr).ne']
      linarith
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau_q
    have hG'q : G' q = L := hL.limUnder_eq
    rwa [hG'q]
  have hG'_unif : TendstoUniformlyOn (fun N q => fderiv ℂ (F N) q) G' atTop (Metric.ball p (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcau_F (ε * (r / 2) / 2) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN q hq => ?_⟩
    rw [dist_comm]
    have hle : dist (fderiv ℂ (F N) q) (G' q) ≤ ε / 2 := by
      refine le_of_tendsto (tendsto_const_nhds.dist (hG'_tend q hq)) ?_
      filter_upwards [Filter.eventually_ge_atTop N₀] with M hM
      rw [dist_eq_norm]
      have h1 := hdiff_fd N M q hq (ε * (r / 2) / 2) (by positivity) (hN₀ N hN M hM)
      have h2 : ε * (r / 2) / 2 / (r / 2) = ε / 2 := by field_simp [(half_pos hr).ne']
      linarith
    linarith
  have hhas := hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hG'_unif
    (fun N q hq => ((hF N).differentiableAt ((hU.prod hV).mem_nhds (hsub2 hq))).hasFDerivAt)
    (fun q hq => hunif.tendsto_at (hsub2 hq)) (Metric.mem_ball_self (half_pos hr))
  exact hhas.differentiableAt.differentiableWithinAt

/-- Single-step propagation for Lemma 4.2: extends joint analyticity from `B(u₀, r_u) × B(z₁, ρ)`
to `B(u₀, r_u') × B(z₁, 2 * ρ)` given real-`u` analyticity and bound `M` on `B(z₁, 3 * ρ)`. -/
private lemma cross_one_step_1d {u₀ r_u ρ M : ℝ} {z₁ : ℂ}
    (hr_u : 0 < r_u) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (F : ℂ → ℂ → ℂ)
    (hF_joint : DifferentiableOn ℂ (Function.uncurry F)
      (Metric.ball (u₀ : ℂ) r_u ×ˢ Metric.ball z₁ ρ))
    (hF_bdd_joint : ∀ u ∈ Metric.ball (u₀ : ℂ) r_u, ∀ z ∈ Metric.ball z₁ ρ, ‖F u z‖ ≤ M)
    (hF_real_holo : ∀ x : ℝ, |x - u₀| < r_u → DifferentiableOn ℂ (F (x : ℂ)) (Metric.ball z₁ (3 * ρ)))
    (hF_real_bdd : ∀ x : ℝ, |x - u₀| < r_u → ∀ z ∈ Metric.ball z₁ (3 * ρ), ‖F (x : ℂ) z‖ ≤ M) :
    ∃ (r_u' M' : ℝ) (F_ext : ℂ → ℂ → ℂ),
      0 < r_u' ∧ r_u' ≤ r_u ∧ 0 ≤ M' ∧
      DifferentiableOn ℂ (Function.uncurry F_ext)
        (Metric.ball (u₀ : ℂ) r_u' ×ˢ Metric.ball z₁ (2 * ρ)) ∧
      (∀ u ∈ Metric.ball (u₀ : ℂ) r_u', ∀ z ∈ Metric.ball z₁ (2 * ρ), ‖F_ext u z‖ ≤ M') ∧
      (∀ x : ℝ, |x - u₀| < r_u' → ∀ z ∈ Metric.ball z₁ (2 * ρ), F_ext (x : ℂ) z = F (x : ℂ) z) := by
  -- Use `ω = 9 / 10`: note `5 ^ (9 / 10) > 4.2` since `5 ^ 9 = 1953125 > 1708593.75 = (4.2)^10`
  have h5_gt : (4.2 : ℝ) < (5 : ℝ) ^ ((9 : ℝ) / 10) := by
    have hpow : (4.2 : ℝ) ^ (10 : ℕ) < (5 : ℝ) ^ (9 : ℕ) := by norm_num
    have hrpow : ((4.2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) < ((5 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 10) :=
      Real.rpow_lt_rpow (by positivity) hpow (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hrpow
    norm_num at hrpow ⊢
    exact hrpow
  obtain ⟨c, hc0, hc_lt, h2c⟩ := ball_two_constants_close_to_one (ω := 9 / 10) (by norm_num) (by norm_num)
  set r_u' : ℝ := c * r_u
  have hr_u'_pos : 0 < r_u' := mul_pos hc0 hr_u
  have hr_u'_le : r_u' ≤ r_u := by dsimp [r_u']; nlinarith
  -- Taylor coefficients directly via Cauchy circle integral on `C(z₁, ρ / 2)`
  let s_nn : NNReal := ⟨ρ / 2, (half_pos hρ).le⟩
  have hs_nn_pos : (0 : NNReal) < s_nn := half_pos hρ
  let a : ℕ → ℂ → ℂ := fun k u => cauchyPowerSeries (F u) z₁ s_nn k (fun _ => (1 : ℂ))
  -- Analyticity of `u ↦ a k u` on `B(u₀, r_u)` via parametric Cauchy circle integral on `C(z₁, ρ / 2)`
  have ha_diff : ∀ k : ℕ, DifferentiableOn ℂ (a k) (Metric.ball (u₀ : ℂ) r_u) := by
    intro k v₀ hv₀
    obtain ⟨δ_v, hδ_v, hball_v⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball v₀ hv₀
    set s : ℝ := ρ / 2
    have hs_pos : 0 < s := half_pos hρ
    have hs_lt : s < ρ := half_lt_self hρ
    have ha_eq : ∀ u ∈ Metric.ball v₀ δ_v,
        a k u = (2 * Real.pi * Complex.I)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Complex.I * circleMap 0 s θ) * ((circleMap 0 s θ)⁻¹ ^ (k + 1) * F u (z₁ + circleMap 0 s θ)) := by
      intro u _
      dsimp [a]
      rw [cauchyPowerSeries_apply]
      simp only [smul_eq_mul, Finset.prod_const_one, mul_one]
      unfold circleIntegral
      simp only [deriv_circleMap, smul_eq_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hs_eq : (s_nn : ℝ) = s := rfl
      have hcm : circleMap z₁ (s_nn : ℝ) θ - z₁ = circleMap 0 s θ := by rw [hs_eq]; simp [circleMap]
      have hcm' : circleMap z₁ (s_nn : ℝ) θ = z₁ + circleMap 0 s θ := by rw [hs_eq]; simp [circleMap]
      have hcm0 : circleMap 0 (s_nn : ℝ) θ = circleMap 0 s θ := by rw [hs_eq]
      rw [hcm0, one_div, hcm, hcm', pow_succ]; ring
    let K_int : ℂ → ℝ → ℂ := fun u θ =>
      (Complex.I * circleMap 0 s θ) * ((circleMap 0 s θ)⁻¹ ^ (k + 1) * F u (z₁ + circleMap 0 s θ))
    let K_int' : ℂ → ℝ → ℂ := fun u θ =>
      (Complex.I * circleMap 0 s θ) *
        ((circleMap 0 s θ)⁻¹ ^ (k + 1) * deriv (fun v => F v (z₁ + circleMap 0 s θ)) u)
    have hcm_mem : ∀ θ : ℝ, z₁ + circleMap 0 s θ ∈ Metric.ball z₁ ρ := fun θ => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hs_pos]
      exact hs_lt
    have hFu_diff : ∀ θ : ℝ, DifferentiableOn ℂ (fun v => F v (z₁ + circleMap 0 s θ))
        (Metric.ball (u₀ : ℂ) r_u) := fun θ v hv =>
      ((hF_joint.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        (Set.mk_mem_prod hv (hcm_mem θ)))).comp v
          (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
    have hderiv_bd : ∀ u ∈ Metric.ball v₀ (δ_v / 2), ∀ θ : ℝ,
        ‖K_int' u θ‖ ≤ s * (s⁻¹ ^ (k + 1) * (M / (δ_v / 2))) := by
      intro u hu θ
      have hsub_u : Metric.ball u (δ_v / 2) ⊆ Metric.ball (u₀ : ℂ) r_u := fun v hv =>
        hball_v (by rw [Metric.mem_ball] at hv hu ⊢; linarith [dist_triangle v u v₀])
      have hstep : ∀ t : ℝ, 0 < t → t < δ_v / 2 →
          ‖deriv (fun v => F v (z₁ + circleMap 0 s θ)) u‖ ≤ M / t := fun t ht0 ht1 => by
        rw [← Complex.cderiv_eq_deriv Metric.isOpen_ball (hFu_diff θ) ht0
          ((Metric.closedBall_subset_ball ht1).trans hsub_u)]
        exact Complex.norm_cderiv_le ht0 fun v hv =>
          hF_bdd_joint v (hsub_u (Metric.closedBall_subset_ball ht1 (Metric.sphere_subset_closedBall hv)))
            _ (hcm_mem θ)
      have hdu : ‖deriv (fun v => F v (z₁ + circleMap 0 s θ)) u‖ ≤ M / (δ_v / 2) := by
        have hcont : ContinuousAt (fun t : ℝ => M / t) (δ_v / 2) :=
          continuousAt_const.div continuousAt_id (half_pos hδ_v).ne'
        refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (δ_v / 2)))) ?_
        filter_upwards [Ioo_mem_nhdsLT (half_pos hδ_v)] with t ht
        exact hstep t ht.1 ht.2
      have hns : ‖circleMap 0 s θ‖ = s := by rw [norm_circleMap_zero, abs_of_pos hs_pos]
      dsimp [K_int']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hns, norm_pow, norm_inv, hns]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu (by positivity)) hs_pos.le
    have hK_cont : ∀ u ∈ Metric.ball (u₀ : ℂ) r_u, Continuous (K_int u) := fun u hu => by
      have hFu : Continuous (fun θ : ℝ => F u (z₁ + circleMap 0 s θ)) :=
        (hF_joint.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.add (continuous_circleMap 0 s)))
          (fun θ => Set.mk_mem_prod hu (hcm_mem θ)))
      exact (continuous_const.mul (continuous_circleMap 0 s)).mul
        ((((continuous_circleMap 0 s).inv₀ (fun _ => circleMap_ne_center hs_pos.ne')).pow (k + 1)).mul hFu)
    have hhas := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := K_int) (F' := K_int') (x₀ := v₀) (s := Metric.ball v₀ (δ_v / 2))
      (bound := fun _ : ℝ => s * (s⁻¹ ^ (k + 1) * (M / (δ_v / 2))))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ_v)))
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ_v))] with u hu
        exact (hK_cont u (hball_v (Metric.ball_subset_ball (by linarith) hu))).aestronglyMeasurable)
      ((hK_cont v₀ hv₀).intervalIntegrable 0 (2 * Real.pi))
      (by
        let seq : ℕ → ℝ → ℂ := fun j θ =>
          let h : ℂ := ((min (δ_v / 4) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)
          (Complex.I * circleMap 0 s θ) * ((circleMap 0 s θ)⁻¹ ^ (k + 1) *
            ((F (v₀ + h) (z₁ + circleMap 0 s θ) - F v₀ (z₁ + circleMap 0 s θ)) / h))
        have hmeas : ∀ j : ℕ, AEStronglyMeasurable (seq j) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := fun j => by
          have hpos : 0 < min (δ_v / 4) (1 / ((j : ℝ) + 1)) := lt_min (by positivity) (by positivity)
          have hmem : v₀ + ((min (δ_v / 4) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ) ∈ Metric.ball (u₀ : ℂ) r_u :=
            hball_v (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hpos]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
          have h1 : Continuous (fun θ : ℝ => F (v₀ + ((min (δ_v / 4) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)) (z₁ + circleMap 0 s θ)) :=
            hF_joint.continuousOn.comp_continuous
              (continuous_const.prodMk (continuous_const.add (continuous_circleMap 0 s)))
              (fun θ => Set.mk_mem_prod hmem (hcm_mem θ))
          have h0 : Continuous (fun θ : ℝ => F v₀ (z₁ + circleMap 0 s θ)) :=
            hF_joint.continuousOn.comp_continuous
              (continuous_const.prodMk (continuous_const.add (continuous_circleMap 0 s)))
              (fun θ => Set.mk_mem_prod hv₀ (hcm_mem θ))
          exact ((continuous_const.mul (continuous_circleMap 0 s)).mul
            ((((continuous_circleMap 0 s).inv₀ (fun _ => circleMap_ne_center hs_pos.ne')).pow (k + 1)).mul
              ((h1.sub h0).div_const _))).aestronglyMeasurable
        have hlim : ∀ θ : ℝ, Tendsto (fun j : ℕ => seq j θ) atTop (nhds (K_int' v₀ θ)) := fun θ => by
          have hhas_v := ((hFu_diff θ).differentiableAt (Metric.isOpen_ball.mem_nhds hv₀)).hasDerivAt
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hhas_v
          have ht : Tendsto (fun j : ℕ => ((min (δ_v / 4) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ))
              atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.Eventually.of_forall fun j =>
              Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr
                (lt_min (by positivity) (by positivity)).ne')⟩
            have h1 := tendsto_const_nhds (x := δ_v / 4) |>.min tendsto_one_div_add_atTop_nhds_zero_nat
            rw [min_eq_right (by positivity : (0 : ℝ) ≤ δ_v / 4)] at h1
            exact (Complex.continuous_ofReal.tendsto 0).comp h1
          have hq : Tendsto (fun j : ℕ =>
              (F (v₀ + ((min (δ_v / 4) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ)) (z₁ + circleMap 0 s θ) -
                F v₀ (z₁ + circleMap 0 s θ)) / ((min (δ_v / 4) (1 / ((j : ℝ) + 1)) : ℝ) : ℂ))
              atTop (nhds (deriv (fun v => F v (z₁ + circleMap 0 s θ)) v₀)) :=
            (hslope.comp ht).congr fun j => by simp [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
          exact (hq.const_mul _).const_mul _
        exact aestronglyMeasurable_of_tendsto_ae atTop hmeas (Filter.Eventually.of_forall hlim))
      (Filter.Eventually.of_forall fun θ _ u hu => hderiv_bd u hu θ)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ u hu => by
        have hd := ((hFu_diff θ).differentiableAt (Metric.isOpen_ball.mem_nhds
          (hball_v (Metric.ball_subset_ball (by linarith) hu)))).hasDerivAt
        exact (hd.const_mul _).const_mul _)
    have hdiff_int := hhas.2.differentiableAt.const_mul (2 * Real.pi * Complex.I)⁻¹
    have hev : a k =ᶠ[𝓝 v₀] (fun u => (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), K_int u θ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_v)] with u hu
      exact ha_eq u hu
    exact (hdiff_int.congr_of_eventuallyEq hev).differentiableWithinAt
  -- Two-constants bound on `a k u` for `u ∈ B(u₀, r_u')`
  have ha_bd : ∀ k : ℕ, ∀ u ∈ Metric.ball (u₀ : ℂ) r_u',
      ‖a k u‖ ≤ (M + 1) * (2 / (4.2 * ρ)) ^ k := by
    intro k u hu
    set M_k : ℝ := (M + 1) * (2 / ρ) ^ k
    set ε_k : ℝ := (M + 1) * (2 / (5 * ρ)) ^ k
    have hε_pos : 0 < ε_k := by positivity
    have hε_le : ε_k ≤ M_k := by
      dsimp [ε_k, M_k]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact pow_le_pow_left₀ (by positivity) (by rw [div_le_div_iff₀ (by positivity) hρ]; nlinarith) k
    have hbd_all : ∀ v ∈ Metric.ball (u₀ : ℂ) r_u, ‖a k v‖ ≤ M_k := fun v hv => by
      have h1 := norm_cauchyPowerSeries_le (s := s_nn) hs_nn_pos (half_lt_self hρ) hM (hF_bdd_joint v hv) k
      have heq : M / (s_nn : ℝ) ^ k = M * (2 / ρ) ^ k := by
        change M / (ρ / 2) ^ k = M * (2 / ρ) ^ k
        rw [div_pow, div_pow, div_div_eq_mul_div]; ring
      rw [heq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hbd_real : ∀ x : ℝ, |x - u₀| < r_u → ‖a k (x : ℂ)‖ ≤ ε_k := fun x hx => by
      let s_big : NNReal := ⟨(5 / 2 : ℝ) * ρ, by positivity⟩
      have hs_big_pos : (0 : NNReal) < s_big := by change (0 : ℝ) < (5 / 2 : ℝ) * ρ; positivity
      have hser_sm := (hF_real_holo x hx |>.mono (Metric.closedBall_subset_ball (by change (s_nn : ℝ) < 3 * ρ; change ρ / 2 < 3 * ρ; linarith))).hasFPowerSeriesOnBall hs_nn_pos
      have hser_bg := (hF_real_holo x hx |>.mono (Metric.closedBall_subset_ball (by change (5 / 2 : ℝ) * ρ < 3 * ρ; linarith))).hasFPowerSeriesOnBall hs_big_pos
      have ha_eq_bg : a k (x : ℂ) = cauchyPowerSeries (F (x : ℂ)) z₁ s_big k (fun _ => (1 : ℂ)) := by
        have hp_eq := hser_sm.hasFPowerSeriesAt.eq_formalMultilinearSeries hser_bg.hasFPowerSeriesAt
        dsimp [a]; rw [hp_eq]
      rw [ha_eq_bg]
      have h1 := norm_cauchyPowerSeries_le (s := s_big) hs_big_pos (by change (5 / 2 : ℝ) * ρ < 3 * ρ; linarith)
        hM (hF_real_bdd x hx) k
      have heq : M / (s_big : ℝ) ^ k = M * (2 / (5 * ρ)) ^ k := by
        change M / ((5 / 2 : ℝ) * ρ) ^ k = M * (2 / (5 * ρ)) ^ k
        have hsub : (2 / (5 * ρ) : ℝ) = ((5 / 2 : ℝ) * ρ)⁻¹ := by field_simp [hρ.ne']
        rw [hsub, inv_pow, div_eq_mul_inv]
      rw [heq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have h2 := h2c hr_u hε_pos hε_le (ha_diff k) hbd_all hbd_real u hu
    have hpow_simp : M_k ^ (1 - (9 : ℝ) / 10) * ε_k ^ ((9 : ℝ) / 10) =
        (M + 1) * (2 / ((5 : ℝ) ^ ((9 : ℝ) / 10) * ρ)) ^ k := by
      dsimp [M_k, ε_k]
      have hM1_pos : 0 < M + 1 := by linarith
      rw [Real.mul_rpow hM1_pos.le (by positivity), Real.mul_rpow hM1_pos.le (by positivity),
        ← Real.rpow_natCast (2 / ρ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (2 / (5 * ρ)), ← Real.rpow_mul (by positivity)]
      have h1 : (M + 1) ^ (1 - (9 : ℝ) / 10) * (M + 1) ^ ((9 : ℝ) / 10) = M + 1 := by
        rw [← Real.rpow_add hM1_pos]; norm_num
      have h2' : (2 / ρ) ^ ((k : ℝ) * (1 - (9 : ℝ) / 10)) *
          (2 / (5 * ρ)) ^ ((k : ℝ) * ((9 : ℝ) / 10)) =
          (2 / ((5 : ℝ) ^ ((9 : ℝ) / 10) * ρ)) ^ k := by
        rw [← Real.rpow_natCast (2 / ((5 : ℝ) ^ ((9 : ℝ) / 10) * ρ))]
        have hsplit : (2 / (5 * ρ) : ℝ) = (2 / ρ) * (5 : ℝ)⁻¹ := by field_simp [hρ.ne']
        have hsplit2 : (2 / ((5 : ℝ) ^ ((9 : ℝ) / 10) * ρ) : ℝ) =
            (2 / ρ) * ((5 : ℝ) ^ ((9 : ℝ) / 10))⁻¹ := by
          field_simp [hρ.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _).ne']
        rw [hsplit, hsplit2, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
          ← Real.rpow_add (by positivity : 0 < 2 / ρ)]
        have hexp : (k : ℝ) * (1 - (9 : ℝ) / 10) + (k : ℝ) * ((9 : ℝ) / 10) = (k : ℝ) := by ring
        rw [hexp]
        congr 1
        rw [Real.inv_rpow (by norm_num), Real.inv_rpow (by positivity),
          ← Real.rpow_mul (by norm_num), mul_comm ((9 : ℝ) / 10) (k : ℝ)]
      calc (M + 1) ^ (1 - (9 : ℝ) / 10) * (2 / ρ) ^ ((k : ℝ) * (1 - (9 : ℝ) / 10)) *
            ((M + 1) ^ ((9 : ℝ) / 10) * (2 / (5 * ρ)) ^ ((k : ℝ) * ((9 : ℝ) / 10)))
          = ((M + 1) ^ (1 - (9 : ℝ) / 10) * (M + 1) ^ ((9 : ℝ) / 10)) *
              ((2 / ρ) ^ ((k : ℝ) * (1 - (9 : ℝ) / 10)) * (2 / (5 * ρ)) ^ ((k : ℝ) * ((9 : ℝ) / 10))) := by ring
        _ = (M + 1) * (2 / ((5 : ℝ) ^ ((9 : ℝ) / 10) * ρ)) ^ k := by rw [h1, h2']
    rw [hpow_simp] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right h5_gt.le hρ.le)) k
  -- Power series converges uniformly on `B(u₀, r_u') × B(z₁, 2 * ρ)` with geometric ratio `4 / 4.2 = 20 / 21 < 1`
  set q : ℝ := 20 / 21
  have hq0 : 0 ≤ q := by dsimp [q]; norm_num
  have hq1 : q < 1 := by dsimp [q]; norm_num
  have hterm_bd : ∀ k : ℕ, ∀ u ∈ Metric.ball (u₀ : ℂ) r_u', ∀ z ∈ Metric.ball z₁ (2 * ρ),
      ‖a k u * (z - z₁) ^ k‖ ≤ (M + 1) * q ^ k := by
    intro k u hu z hz
    have hz_lt : ‖z - z₁‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [norm_mul, norm_pow]
    calc ‖a k u‖ * ‖z - z₁‖ ^ k
        ≤ ((M + 1) * (2 / (4.2 * ρ)) ^ k) * (2 * ρ) ^ k :=
          mul_le_mul (ha_bd k u hu) (pow_le_pow_left₀ (norm_nonneg _) hz_lt.le k) (by positivity) (by positivity)
      _ = (M + 1) * ((2 / (4.2 * ρ)) * (2 * ρ)) ^ k := by rw [mul_assoc, ← mul_pow]
      _ = (M + 1) * q ^ k := by
          congr 2; dsimp [q]; field_simp [hρ.ne']; norm_num
  let F_ext : ℂ → ℂ → ℂ := fun u z => ∑' k : ℕ, a k u * (z - z₁) ^ k
  have hsumm : ∀ u ∈ Metric.ball (u₀ : ℂ) r_u', ∀ z ∈ Metric.ball z₁ (2 * ρ),
      Summable (fun k : ℕ => a k u * (z - z₁) ^ k) := fun u hu z hz =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left (M + 1))
      (fun k => hterm_bd k u hu z hz)
  have hunif : TendstoUniformlyOn
      (fun N : ℕ => fun p : ℂ × ℂ => ∑ k ∈ Finset.range N, a k p.1 * (p.2 - z₁) ^ k)
      (Function.uncurry F_ext) atTop (Metric.ball (u₀ : ℂ) r_u' ×ˢ Metric.ball z₁ (2 * ρ)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail : Tendsto (fun N : ℕ => (M + 1) * (q ^ N / (1 - q))) atTop (nhds 0) := by
      have hqN : Tendsto (fun N : ℕ => q ^ N) atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
      simpa using (hqN.div_const (1 - q)).const_mul (M + 1)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail ε hε
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN p hp => ?_⟩
    rw [dist_eq_norm, Function.uncurry, show F_ext p.1 p.2 - ∑ k ∈ Finset.range N, a k p.1 * (p.2 - z₁) ^ k =
        ∑' k : ℕ, a (k + N) p.1 * (p.2 - z₁) ^ (k + N) from by
      dsimp [F_ext]; rw [← Summable.sum_add_tsum_nat_add N (hsumm p.1 hp.1 p.2 hp.2)]; ring]
    have hnorm_le : ‖∑' k : ℕ, a (k + N) p.1 * (p.2 - z₁) ^ (k + N)‖ ≤ (M + 1) * (q ^ N / (1 - q)) := by
      calc ‖∑' k : ℕ, a (k + N) p.1 * (p.2 - z₁) ^ (k + N)‖
          ≤ ∑' k : ℕ, ‖a (k + N) p.1 * (p.2 - z₁) ^ (k + N)‖ :=
            norm_tsum_le_tsum_norm (hsumm p.1 hp.1 p.2 hp.2 |>.norm.comp_injective (add_left_injective N))
        _ ≤ ∑' k : ℕ, (M + 1) * q ^ (k + N) :=
            Summable.tsum_le_tsum (fun k => hterm_bd (k + N) p.1 hp.1 p.2 hp.2)
              (hsumm p.1 hp.1 p.2 hp.2 |>.norm.comp_injective (add_left_injective N))
              ((summable_geometric_of_lt_one hq0 hq1).mul_left (M + 1) |>.comp_injective (add_left_injective N))
        _ = (M + 1) * (q ^ N / (1 - q)) := by
            simp_rw [pow_add, mul_comm (q ^ _) (q ^ N), ← mul_assoc, tsum_mul_left,
              tsum_geometric_of_lt_one hq0 hq1]
            ring
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt hnorm_le hlt
  have hpart_diff : ∀ N : ℕ, DifferentiableOn ℂ
      (fun p : ℂ × ℂ => ∑ k ∈ Finset.range N, a k p.1 * (p.2 - z₁) ^ k)
      (Metric.ball (u₀ : ℂ) r_u' ×ˢ Metric.ball z₁ (2 * ρ)) := fun N => by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    have ha_k : DifferentiableOn ℂ (fun p : ℂ × ℂ => a k p.1)
        (Metric.ball (u₀ : ℂ) r_u' ×ˢ Metric.ball z₁ (2 * ρ)) := fun p hp =>
      (((ha_diff k).differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball hr_u'_le hp.1))).comp p differentiableAt_fst).differentiableWithinAt
    have hz_k : DifferentiableOn ℂ (fun p : ℂ × ℂ => (p.2 - z₁) ^ k)
        (Metric.ball (u₀ : ℂ) r_u' ×ˢ Metric.ball z₁ (2 * ρ)) := fun p _ =>
      (by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ => (q.2 - z₁) ^ k) p).differentiableWithinAt
    exact ha_k.mul hz_k
  have hFext_diff := differentiableOn_prod_of_tendstoUniformlyOn Metric.isOpen_ball Metric.isOpen_ball
    hpart_diff hunif
  refine ⟨r_u', (M + 1) / (1 - q), F_ext, hr_u'_pos, hr_u'_le, by positivity, hFext_diff, ?_, ?_⟩
  · intro u hu z hz
    calc ‖F_ext u z‖ ≤ ∑' k : ℕ, ‖a k u * (z - z₁) ^ k‖ :=
          norm_tsum_le_tsum_norm (hsumm u hu z hz).norm
      _ ≤ ∑' k : ℕ, (M + 1) * q ^ k :=
          Summable.tsum_le_tsum (fun k => hterm_bd k u hu z hz) (hsumm u hu z hz).norm
            ((summable_geometric_of_lt_one hq0 hq1).mul_left (M + 1))
      _ = (M + 1) / (1 - q) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  · intro x hx z hz
    have hx_lt : |x - u₀| < r_u := lt_of_lt_of_le hx hr_u'_le
    let s_big : NNReal := ⟨(5 / 2 : ℝ) * ρ, by positivity⟩
    have hs_big_pos : (0 : NNReal) < s_big := by change (0 : ℝ) < (5 / 2 : ℝ) * ρ; positivity
    have hser_sm := (hF_real_holo x hx_lt |>.mono (Metric.closedBall_subset_ball (by change ρ / 2 < 3 * ρ; linarith))).hasFPowerSeriesOnBall hs_nn_pos
    have hser_bg := (hF_real_holo x hx_lt |>.mono (Metric.closedBall_subset_ball (by change (5 / 2 : ℝ) * ρ < 3 * ρ; linarith))).hasFPowerSeriesOnBall hs_big_pos
    have hp_eq := hser_sm.hasFPowerSeriesAt.eq_formalMultilinearSeries hser_bg.hasFPowerSeriesAt
    have hsum := hser_bg.hasSum (y := z - z₁) (by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact ENNReal.coe_lt_coe.mpr (by
        change ‖z - z₁‖ < (5 / 2 : ℝ) * ρ
        have hz2 : ‖z - z₁‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith))
    rw [add_sub_cancel] at hsum
    have hsum' : HasSum (fun k : ℕ => a k (x : ℂ) * (z - z₁) ^ k) (F (x : ℂ) z) := by
      refine hsum.congr_fun fun k => ?_
      have hhom : (cauchyPowerSeries (F (x : ℂ)) z₁ s_big k) (fun _ => z - z₁) =
          (z - z₁) ^ k * (cauchyPowerSeries (F (x : ℂ)) z₁ s_big k) (fun _ => (1 : ℂ)) := by
        have h1 := (cauchyPowerSeries (F (x : ℂ)) z₁ s_big k).map_smul_univ
          (fun _ => z - z₁) (fun _ => (1 : ℂ))
        simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h1
      rw [hhom, ← hp_eq]; dsimp [a]; ring
    exact hsum'.tsum_eq

/-! ### Part 3: Path Chaining and Compact Cover Gluing (Lemma 4.2 `ana:cross`) -/

/-- **Lemma 4.2 (`ana:cross`, Elementary cross lemma in `ℂ × ℂ`):**
Given `u₀ ∈ ℝ`, `r_u > 0`, nonempty connected open `D₀ ⊆ D ⊆ ℂ`, and `F : ℂ → ℂ → ℂ` jointly
analytic on `B(u₀, r_u) × D₀`, analytic in `z ∈ D` for each real `u ∈ (u₀ - r_u, u₀ + r_u)`, and
bounded by `M` on the cross: for every compact `K ⊆ D`, there exist an open disc `B(u₀, r_K)`
(`0 < r_K ≤ r_u`), an open neighborhood `D_K ⊆ D` of `K`, and a jointly analytic extension
`F_ext` on `B(u₀, r_K) × D_K` agreeing with `F` on
`(B(u₀, r_K) × (D₀ ∩ D_K)) ∪ ((u₀ - r_K, u₀ + r_K) × D_K)`. -/
theorem lemma_4_2_cross {u₀ r_u M : ℝ} {D₀ D K : Set ℂ}
    (hr_u : 0 < r_u) (hM : 0 ≤ M)
    (hD₀_open : IsOpen D₀) (hD₀_ne : D₀.Nonempty)
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hD₀_sub : D₀ ⊆ D)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ D)
    (F : ℂ → ℂ → ℂ)
    (hF_joint : DifferentiableOn ℂ (Function.uncurry F) (Metric.ball (u₀ : ℂ) r_u ×ˢ D₀))
    (hF_bdd_joint : ∀ u ∈ Metric.ball (u₀ : ℂ) r_u, ∀ z ∈ D₀, ‖F u z‖ ≤ M)
    (hF_real_holo : ∀ x : ℝ, |x - u₀| < r_u → DifferentiableOn ℂ (F (x : ℂ)) D)
    (hF_real_bdd : ∀ x : ℝ, |x - u₀| < r_u → ∀ z ∈ D, ‖F (x : ℂ) z‖ ≤ M) :
    ∃ (r_K : ℝ) (D_K : Set ℂ) (F_ext : ℂ → ℂ → ℂ),
      0 < r_K ∧ r_K ≤ r_u ∧
      IsOpen D_K ∧ K ⊆ D_K ∧ D_K ⊆ D ∧
      DifferentiableOn ℂ (Function.uncurry F_ext) (Metric.ball (u₀ : ℂ) r_K ×ˢ D_K) ∧
      (∀ u ∈ Metric.ball (u₀ : ℂ) r_K, ∀ z ∈ D₀ ∩ D_K, F_ext u z = F u z) ∧
      (∀ x : ℝ, |x - u₀| < r_K → ∀ z ∈ D_K, F_ext (x : ℂ) z = F (x : ℂ) z) := by
  -- Step 1: Reach any single point `z_end ∈ D` by a finite chain of discs along a path in `D`
  obtain ⟨z_start, hz_start⟩ := hD₀_ne
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hD₀_open z_start hz_start
  have hreach : ∀ z_end ∈ D,
      ∃ (r_u' r_z : ℝ) (F_loc : ℂ → ℂ → ℂ),
        0 < r_u' ∧ r_u' ≤ r_u ∧ 0 < r_z ∧ Metric.ball z_end r_z ⊆ D ∧
        DifferentiableOn ℂ (Function.uncurry F_loc)
          (Metric.ball (u₀ : ℂ) r_u' ×ˢ Metric.ball z_end r_z) ∧
        ∀ x : ℝ, |x - u₀| < r_u' → ∀ z ∈ Metric.ball z_end r_z, F_loc (x : ℂ) z = F (x : ℂ) z := by
    intro z_end hz_end
    have hpath_conn : IsPathConnected D := hD_open.isConnected_iff_isPathConnected.mp hD_conn
    obtain ⟨γ, hγ_mem⟩ := hpath_conn.joinedIn z_start (hD₀_sub hz_start) z_end hz_end
    -- Uniform clearance `4 * ϱ` along the compact image `γ '' Icc 0 1 ⊆ D`
    have hrad_ex : ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ t : unitInterval, Metric.ball (γ t) (4 * ϱ) ⊆ D := by
      have hcomp_im : IsCompact (Set.range γ) := isCompact_range γ.continuous
      have him_sub : Set.range γ ⊆ D := by rintro _ ⟨t, rfl⟩; exact hγ_mem t
      choose δ hδ hballδ using fun z (hz : z ∈ Set.range γ) =>
        Metric.isOpen_iff.mp hD_open z (him_sub hz)
      have hcov : Set.range γ ⊆ ⋃ (z : Set.range γ), Metric.ball z.1 (δ z.1 z.2 / 2) := fun z hz =>
        Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hδ z hz))⟩
      obtain ⟨s, hs_cov⟩ := hcomp_im.elim_finite_subcover
        (fun z : Set.range γ => Metric.ball z.1 (δ z.1 z.2 / 2))
        (fun _ => Metric.isOpen_ball) hcov
      have hs_ne : s.Nonempty := by
        obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_range_self 0))
        exact ⟨z, hz⟩
      set δ_min : ℝ := s.inf' hs_ne (fun z => δ z.1 z.2 / 2)
      have hδ_min_pos : 0 < δ_min := by
        rw [Finset.lt_inf'_iff]; intro z _; exact half_pos (hδ z.1 z.2)
      refine ⟨δ_min / 4, by positivity, fun t p hp => ?_⟩
      obtain ⟨z, hzs, htz⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_range_self t))
      have hle : δ_min ≤ δ z.1 z.2 / 2 := Finset.inf'_le (fun z => δ z.1 z.2 / 2) hzs
      apply hballδ z.1 z.2
      rw [Metric.mem_ball] at hp htz ⊢
      calc dist p z.1 ≤ dist p (γ t) + dist (γ t) z.1 := dist_triangle p (γ t) z.1
        _ < 4 * (δ_min / 4) + δ z.1 z.2 / 2 := add_lt_add hp htz
        _ ≤ δ z.1 z.2 := by linarith
    obtain ⟨ϱ, hϱ0, hϱ_sub⟩ := hrad_ex
    -- Uniform continuity of `γ` on compact `unitInterval`
    have huc := isCompact_univ.uniformContinuousOn_of_continuous γ.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη0, hη⟩ := huc ϱ hϱ0
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
    have hm_pos : 0 < m := by
      by_contra h; push Not at h
      have hm0 : m = 0 := Nat.le_zero.mp h
      rw [hm0, Nat.cast_zero] at hm; linarith [div_pos one_pos hη0]
    let pt : ℕ → unitInterval := fun j =>
      ⟨min 1 ((j : ℝ) / (m : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
    have hpt0 : γ (pt 0) = z_start := by
      have : pt 0 = 0 := Subtype.ext (by simp [pt])
      rw [this]; exact γ.source
    have hptm : γ (pt m) = z_end := by
      have hmR_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have : pt m = 1 := Subtype.ext (by simp [pt, div_self hmR_ne])
      rw [this]; exact γ.target
    have hstep_dist : ∀ j : ℕ, j < m → dist (γ (pt (j + 1))) (γ (pt j)) < ϱ := by
      intro j hj
      apply hη (pt (j + 1)) (Set.mem_univ _) (pt j) (Set.mem_univ _)
      rw [Subtype.dist_eq, Real.dist_eq]
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have h1 : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hj.le)
      have h2 : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hj)
      dsimp [pt]; rw [min_eq_right h1, min_eq_right h2]
      have hdiff : ((j + 1 : ℕ) : ℝ) / (m : ℝ) - (j : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
        push_cast; field_simp [hmR.ne']; ring
      rw [hdiff, abs_of_pos (by positivity)]
      exact (div_lt_iff₀ hmR).mpr ((div_lt_iff₀ hη0).mp hm |>.trans_eq (mul_comm _ _))
    -- Base step `j = 0` at `z_start`
    -- Wait: `r₀` may be `< ϱ`, so first step expands from `min r₀ ϱ`?
    -- Actually `cross_one_step_1d` doubles radius `ρ ↦ 2 ρ` when `3 ρ ⊆ D`!
    -- So iterate doubling `k` times from `min r₀ ϱ` until radius ≥ `ϱ`!
    have hdouble_init : ∀ (k : ℕ) (r_cur : ℝ), 0 < r_cur →
        (∃ (r_u_c M_c : ℝ) (F_c : ℂ → ℂ → ℂ),
          0 < r_u_c ∧ r_u_c ≤ r_u ∧ 0 ≤ M_c ∧
          DifferentiableOn ℂ (Function.uncurry F_c)
            (Metric.ball (u₀ : ℂ) r_u_c ×ˢ Metric.ball z_start r_cur) ∧
          (∀ u ∈ Metric.ball (u₀ : ℂ) r_u_c, ∀ z ∈ Metric.ball z_start r_cur, ‖F_c u z‖ ≤ M_c) ∧
          (∀ x : ℝ, |x - u₀| < r_u_c → ∀ z ∈ Metric.ball z_start r_cur, F_c (x : ℂ) z = F (x : ℂ) z)) →
        (2 : ℝ) ^ k * r_cur ≤ 2 * ϱ →
        ∃ (r_u_d M_d : ℝ) (F_d : ℂ → ℂ → ℂ),
          0 < r_u_d ∧ r_u_d ≤ r_u ∧ 0 ≤ M_d ∧
          DifferentiableOn ℂ (Function.uncurry F_d)
            (Metric.ball (u₀ : ℂ) r_u_d ×ˢ Metric.ball z_start ((2 : ℝ) ^ k * r_cur)) ∧
          (∀ u ∈ Metric.ball (u₀ : ℂ) r_u_d, ∀ z ∈ Metric.ball z_start ((2 : ℝ) ^ k * r_cur), ‖F_d u z‖ ≤ M_d) ∧
          (∀ x : ℝ, |x - u₀| < r_u_d → ∀ z ∈ Metric.ball z_start ((2 : ℝ) ^ k * r_cur), F_d (x : ℂ) z = F (x : ℂ) z) := by
      intro k
      induction k with
      | zero => intro r_cur _ h _; simpa using h
      | succ k ih =>
        intro r_cur hr_cur h hle
        have hle_prev : (2 : ℝ) ^ k * r_cur ≤ 2 * ϱ := by
          have : (2 : ℝ) ^ k * r_cur ≤ (2 : ℝ) ^ (k + 1) * r_cur := by
            rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
          linarith
        obtain ⟨ru1, M1, F1, hru1, hru1_le, hM1, hF1_diff, hF1_bdd, hF1_real⟩ := ih r_cur hr_cur h hle_prev
        set ρ1 : ℝ := (2 : ℝ) ^ k * r_cur
        have hρ1_pos : 0 < ρ1 := by positivity
        have h3ρ1 : Metric.ball z_start (3 * ρ1) ⊆ D := by
          have h3le : 3 * ρ1 ≤ 4 * ϱ := by
            have : 2 * ρ1 ≤ 2 * ϱ := by
              have heq : (2 : ℝ) ^ (k + 1) * r_cur = 2 * ρ1 := by dsimp [ρ1]; rw [pow_succ]; ring
              linarith
            linarith
          rw [← hpt0]
          exact (Metric.ball_subset_ball h3le).trans (hϱ_sub (pt 0))
        classical
        let G1 : ℂ → ℂ → ℂ := fun u z => if z ∈ Metric.ball z_start ρ1 then F1 u z else F u z
        have hG1_joint : DifferentiableOn ℂ (Function.uncurry G1)
            (Metric.ball (u₀ : ℂ) ru1 ×ˢ Metric.ball z_start ρ1) :=
          hF1_diff.congr fun p hp => by simp only [Function.uncurry, G1, hp.2, ↓reduceIte]
        have hG1_bdd : ∀ u ∈ Metric.ball (u₀ : ℂ) ru1, ∀ z ∈ Metric.ball z_start ρ1,
            ‖G1 u z‖ ≤ max M M1 := fun u hu z hz => by
          simp only [G1, hz, ↓reduceIte]; exact (hF1_bdd u hu z hz).trans (le_max_right _ _)
        have hG1_real_eq : ∀ x : ℝ, |x - u₀| < ru1 → ∀ z ∈ Metric.ball z_start (3 * ρ1),
            G1 (x : ℂ) z = F (x : ℂ) z := fun x hx z _ => by
          dsimp [G1]; split_ifs with hz
          · exact hF1_real x hx z hz
          · rfl
        have hG1_real_holo : ∀ x : ℝ, |x - u₀| < ru1 →
            DifferentiableOn ℂ (G1 (x : ℂ)) (Metric.ball z_start (3 * ρ1)) := fun x hx =>
          ((hF_real_holo x (lt_of_lt_of_le hx hru1_le)).mono h3ρ1).congr (hG1_real_eq x hx)
        have hG1_real_bdd : ∀ x : ℝ, |x - u₀| < ru1 → ∀ z ∈ Metric.ball z_start (3 * ρ1),
            ‖G1 (x : ℂ) z‖ ≤ max M M1 := fun x hx z hz => by
          rw [hG1_real_eq x hx z hz]
          exact (hF_real_bdd x (lt_of_lt_of_le hx hru1_le) z (h3ρ1 hz)).trans (le_max_left _ _)
        obtain ⟨ru2, M2, F2, hru2, hru2_le, hM2, hF2_diff, hF2_bdd, hF2_real⟩ :=
          cross_one_step_1d hru1 hρ1_pos (le_trans hM (le_max_left _ _)) G1
            hG1_joint hG1_bdd hG1_real_holo hG1_real_bdd
        have hpow_eq : (2 : ℝ) ^ (k + 1) * r_cur = 2 * ρ1 := by dsimp [ρ1]; rw [pow_succ]; ring
        rw [hpow_eq]
        refine ⟨ru2, M2, F2, hru2, le_trans hru2_le hru1_le, hM2, hF2_diff, hF2_bdd, fun x hx z hz => ?_⟩
        rw [hF2_real x hx z hz, hG1_real_eq x (lt_of_lt_of_le hx hru2_le) z
          (Metric.ball_subset_ball (by linarith) hz)]
    -- Find `k` and `r_init ≤ min r₀ ϱ` such that `2 ^ k * r_init = 2 * ϱ`!
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * ϱ / min r₀ ϱ)
    have h2k_gt : 2 * ϱ / min r₀ ϱ < (2 : ℝ) ^ k :=
      lt_of_lt_of_le hk (by exact_mod_cast Nat.lt_two_pow_self.le)
    set r_init : ℝ := (2 * ϱ) / (2 : ℝ) ^ k
    have hr_init_pos : 0 < r_init := by positivity
    have hr_init_le_min : r_init ≤ min r₀ ϱ := by
      dsimp [r_init]
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ (lt_min hr₀ hϱ0)).mp h2k_gt
      linarith
    have hball_init : Metric.ball z_start r_init ⊆ D₀ :=
      (Metric.ball_subset_ball (hr_init_le_min.trans (min_le_left _ _))).trans hball₀
    have h2k_eq : (2 : ℝ) ^ k * r_init = 2 * ϱ := by
      dsimp [r_init]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']
    obtain ⟨ru0, M0, F0, hru0, hru0_le, hM0, hF0_diff, hF0_bdd, hF0_real⟩ :=
      hdouble_init k r_init hr_init_pos
        ⟨r_u, M, F, hr_u, le_rfl, hM,
          hF_joint.mono (Set.prod_mono_right hball_init),
          fun u hu z hz => hF_bdd_joint u hu z (hball_init hz),
          fun _ _ _ _ => rfl⟩ h2k_eq.le
    rw [h2k_eq] at hF0_diff hF0_bdd hF0_real
    -- Step along the path `j = 0, ..., m`: invariant is joint analyticity on `B(u₀, ru_j) × B(γ (pt j), 2 * ϱ)`
    have hchain : ∀ j : ℕ, j ≤ m →
        ∃ (ru_j M_j : ℝ) (F_j : ℂ → ℂ → ℂ),
          0 < ru_j ∧ ru_j ≤ r_u ∧ 0 ≤ M_j ∧
          DifferentiableOn ℂ (Function.uncurry F_j)
            (Metric.ball (u₀ : ℂ) ru_j ×ˢ Metric.ball (γ (pt j)) (2 * ϱ)) ∧
          (∀ u ∈ Metric.ball (u₀ : ℂ) ru_j, ∀ z ∈ Metric.ball (γ (pt j)) (2 * ϱ), ‖F_j u z‖ ≤ M_j) ∧
          (∀ x : ℝ, |x - u₀| < ru_j → ∀ z ∈ Metric.ball (γ (pt j)) (2 * ϱ), F_j (x : ℂ) z = F (x : ℂ) z) := by
      intro j
      induction j with
      | zero => intro _; rw [hpt0]; exact ⟨ru0, M0, F0, hru0, hru0_le, hM0, hF0_diff, hF0_bdd, hF0_real⟩
      | succ j ih =>
        intro hj_le
        obtain ⟨ru_j, M_j, F_j, hruj, hruj_le, hMj, hFj_diff, hFj_bdd, hFj_real⟩ :=
          ih (Nat.le_of_succ_le hj_le)
        have hsub_ball : Metric.ball (γ (pt (j + 1))) ϱ ⊆ Metric.ball (γ (pt j)) (2 * ϱ) := by
          intro z hz
          rw [Metric.mem_ball] at hz ⊢
          calc dist z (γ (pt j)) ≤ dist z (γ (pt (j + 1))) + dist (γ (pt (j + 1))) (γ (pt j)) :=
                dist_triangle _ _ _
            _ < ϱ + ϱ := add_lt_add hz (hstep_dist j (Nat.lt_of_succ_le hj_le))
            _ = 2 * ϱ := by ring
        have h3_sub : Metric.ball (γ (pt (j + 1))) (3 * ϱ) ⊆ D :=
          (Metric.ball_subset_ball (by linarith)).trans (hϱ_sub (pt (j + 1)))
        classical
        let G_j : ℂ → ℂ → ℂ := fun u z =>
          if z ∈ Metric.ball (γ (pt (j + 1))) ϱ then F_j u z else F u z
        have hGj_joint : DifferentiableOn ℂ (Function.uncurry G_j)
            (Metric.ball (u₀ : ℂ) ru_j ×ˢ Metric.ball (γ (pt (j + 1))) ϱ) :=
          (hFj_diff.mono (Set.prod_mono_right hsub_ball)).congr fun p hp => by
            simp only [Function.uncurry, G_j, hp.2, ↓reduceIte]
        have hGj_bdd : ∀ u ∈ Metric.ball (u₀ : ℂ) ru_j, ∀ z ∈ Metric.ball (γ (pt (j + 1))) ϱ,
            ‖G_j u z‖ ≤ max M M_j := fun u hu z hz => by
          simp only [G_j, hz, ↓reduceIte]
          exact (hFj_bdd u hu z (hsub_ball hz)).trans (le_max_right _ _)
        have hGj_real_eq : ∀ x : ℝ, |x - u₀| < ru_j → ∀ z ∈ Metric.ball (γ (pt (j + 1))) (3 * ϱ),
            G_j (x : ℂ) z = F (x : ℂ) z := fun x hx z _ => by
          dsimp [G_j]; split_ifs with hz
          · exact hFj_real x hx z (hsub_ball hz)
          · rfl
        have hGj_real_holo : ∀ x : ℝ, |x - u₀| < ru_j →
            DifferentiableOn ℂ (G_j (x : ℂ)) (Metric.ball (γ (pt (j + 1))) (3 * ϱ)) := fun x hx =>
          ((hF_real_holo x (lt_of_lt_of_le hx hruj_le)).mono h3_sub).congr (hGj_real_eq x hx)
        have hGj_real_bdd : ∀ x : ℝ, |x - u₀| < ru_j → ∀ z ∈ Metric.ball (γ (pt (j + 1))) (3 * ϱ),
            ‖G_j (x : ℂ) z‖ ≤ max M M_j := fun x hx z hz => by
          rw [hGj_real_eq x hx z hz]
          exact (hF_real_bdd x (lt_of_lt_of_le hx hruj_le) z (h3_sub hz)).trans (le_max_left _ _)
        obtain ⟨ru_n, M_n, F_n, hrun, hrun_le, hMn, hFn_diff, hFn_bdd, hFn_real⟩ :=
          cross_one_step_1d hruj hϱ0 (le_trans hM (le_max_left _ _)) G_j
            hGj_joint hGj_bdd hGj_real_holo hGj_real_bdd
        refine ⟨ru_n, M_n, F_n, hrun, le_trans hrun_le hruj_le, hMn, hFn_diff, hFn_bdd, fun x hx z hz => ?_⟩
        rw [hFn_real x hx z hz, hGj_real_eq x (lt_of_lt_of_le hx hrun_le) z
          (Metric.ball_subset_ball (by linarith) hz)]
    obtain ⟨ru_end, _, F_end, hru_end, hru_end_le, _, hFend_diff, _, hFend_real⟩ := hchain m le_rfl
    rw [hptm] at hFend_diff hFend_real
    have hsub_end : Metric.ball z_end (2 * ϱ) ⊆ D := by
      rw [← hptm]; exact (Metric.ball_subset_ball (by linarith)).trans (hϱ_sub (pt m))
    exact ⟨ru_end, 2 * ϱ, F_end, hru_end, hru_end_le, by positivity, hsub_end, hFend_diff, hFend_real⟩
  -- Step 2: Cover compact `K` by finitely many balls and glue via 1D identity theorem in `u`!
  by_cases hKe : K = ∅
  · refine ⟨r_u, ∅, F, hr_u, le_rfl, isOpen_empty, by simp [hKe], Set.empty_subset D, ?_, ?_, ?_⟩
    · intro p hp; exact False.elim hp.2
    · intro u _ z hz; exact False.elim hz.2
    · intro x _ z hz; exact False.elim hz
  · have hKne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hKe
    choose r_u_z r_z F_z hru_z hru_z_le hrz_pos hball_z hF_z_diff hF_z_real using
      fun z : K => hreach z.1 (hK_sub z.2)
    have hcov : K ⊆ ⋃ z : K, Metric.ball z.1 (r_z z) := fun z hz =>
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrz_pos ⟨z, hz⟩)⟩
    obtain ⟨t, ht_cov⟩ := hK_comp.elim_finite_subcover
      (fun z : K => Metric.ball z.1 (r_z z)) (fun _ => Metric.isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨z, hz⟩ := hKne
      obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
      exact ⟨w, hw⟩
    set r_K : ℝ := t.inf' ht_ne r_u_z
    have hr_K_pos : 0 < r_K := by rw [Finset.lt_inf'_iff]; intro z _; exact hru_z z
    have hr_K_le : r_K ≤ r_u := by
      obtain ⟨z, hz⟩ := ht_ne; exact (Finset.inf'_le r_u_z hz).trans (hru_z_le z)
    let D_K : Set ℂ := ⋃ z ∈ t, Metric.ball z.1 (r_z z)
    have hD_K_open : IsOpen D_K := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hD_K_sub : D_K ⊆ D := by
      rintro w hw; obtain ⟨z, _, hzw⟩ := Set.mem_iUnion₂.mp hw; exact hball_z z hzw
    -- Helper: 1D identity theorem on `B(u₀, r_K)` for functions agreeing on real `(u₀ - r_K, u₀ + r_K)`
    have hident_u : ∀ (g₁ g₂ : ℂ → ℂ),
        DifferentiableOn ℂ g₁ (Metric.ball (u₀ : ℂ) r_K) →
        DifferentiableOn ℂ g₂ (Metric.ball (u₀ : ℂ) r_K) →
        (∀ x : ℝ, |x - u₀| < r_K → g₁ (x : ℂ) = g₂ (x : ℂ)) →
        ∀ u ∈ Metric.ball (u₀ : ℂ) r_K, g₁ u = g₂ u := by
      intro g₁ g₂ hg₁ hg₂ hreal u hu
      have hfreq : ∃ᶠ v : ℂ in 𝓝[≠] (u₀ : ℂ), g₁ v = g₂ v := by
        rw [Filter.frequently_iff]
        intro W hW
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hW
        set s : ℝ := min (δ / 2) (r_K / 2)
        have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hr_K_pos)
        have hmem : ((u₀ + s : ℝ) : ℂ) ∈ Metric.ball (u₀ : ℂ) δ ∩ ({(u₀ : ℂ)} : Set ℂ)ᶜ := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm,
              show ((u₀ + s : ℝ) : ℂ) - (u₀ : ℂ) = (s : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
          · intro heq; have := congrArg Complex.re heq; simp at this; linarith
        refine ⟨((u₀ + s : ℝ) : ℂ), hsub hmem, hreal (u₀ + s) ?_⟩
        rw [add_sub_cancel_left, abs_of_pos hs_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_K_pos)
      exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
        (hg₁.analyticOnNhd Metric.isOpen_ball) (hg₂.analyticOnNhd Metric.isOpen_ball)
        (convex_ball (u₀ : ℂ) r_K).isPreconnected (Metric.mem_ball_self hr_K_pos) hfreq hu
    -- Compatibility on overlaps: for any `z₁, z₂ ∈ t` and `w ∈ B(z₁) ∩ B(z₂)`, `F_z z₁ u w = F_z z₂ u w`
    have hoverlap : ∀ z₁ ∈ t, ∀ z₂ ∈ t, ∀ w ∈ Metric.ball z₁.1 (r_z z₁),
        w ∈ Metric.ball z₂.1 (r_z z₂) → ∀ u ∈ Metric.ball (u₀ : ℂ) r_K,
          F_z z₁ u w = F_z z₂ u w := by
      intro z₁ hz₁ z₂ hz₂ w hw₁ hw₂ u hu
      have hle1 : r_K ≤ r_u_z z₁ := Finset.inf'_le r_u_z hz₁
      have hle2 : r_K ≤ r_u_z z₂ := Finset.inf'_le r_u_z hz₂
      refine hident_u (fun v => F_z z₁ v w) (fun v => F_z z₂ v w) ?_ ?_ ?_ u hu
      · intro v hv
        exact (((hF_z_diff z₁).differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          (Set.mk_mem_prod (Metric.ball_subset_ball hle1 hv) hw₁))).comp v
            (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt
      · intro v hv
        exact (((hF_z_diff z₂).differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          (Set.mk_mem_prod (Metric.ball_subset_ball hle2 hv) hw₂))).comp v
            (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt
      · intro x hx
        rw [hF_z_real z₁ x (lt_of_lt_of_le hx hle1) w hw₁,
            hF_z_real z₂ x (lt_of_lt_of_le hx hle2) w hw₂]
    classical
    let F_ext : ℂ → ℂ → ℂ := fun u w =>
      if hw : w ∈ D_K then
        let z := Classical.choose (Set.mem_iUnion₂.mp hw)
        F_z z u w
      else 0
    have hFext_eq : ∀ z ∈ t, ∀ u ∈ Metric.ball (u₀ : ℂ) r_K, ∀ w ∈ Metric.ball z.1 (r_z z),
        F_ext u w = F_z z u w := by
      intro z hz u hu w hw
      have hwD : w ∈ D_K := Set.mem_iUnion₂.mpr ⟨z, hz, hw⟩
      dsimp [F_ext]; rw [dif_pos hwD]
      have hspec := Classical.choose_spec (Set.mem_iUnion₂.mp hwD)
      exact hoverlap _ hspec.1 z hz w hspec.2 hw u hu
    refine ⟨r_K, D_K, F_ext, hr_K_pos, hr_K_le, hD_K_open, ht_cov, hD_K_sub, ?_, ?_, ?_⟩
    · -- Joint analyticity on `B(u₀, r_K) × D_K`
      intro p hp
      obtain ⟨z, hzt, hpz⟩ := Set.mem_iUnion₂.mp hp.2
      have hle : r_K ≤ r_u_z z := Finset.inf'_le r_u_z hzt
      have hopen_loc : IsOpen (Metric.ball (u₀ : ℂ) r_K ×ˢ Metric.ball z.1 (r_z z)) :=
        Metric.isOpen_ball.prod Metric.isOpen_ball
      have hdiff_loc : DifferentiableAt ℂ (Function.uncurry (F_z z)) p :=
        (hF_z_diff z).differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          (Set.mk_mem_prod (Metric.ball_subset_ball hle hp.1) hpz))
      have hev : Function.uncurry F_ext =ᶠ[𝓝 p] Function.uncurry (F_z z) := by
        filter_upwards [hopen_loc.mem_nhds (Set.mk_mem_prod hp.1 hpz)] with q hq
        exact hFext_eq z hzt q.1 hq.1 q.2 hq.2
      exact (hdiff_loc.congr_of_eventuallyEq hev).differentiableWithinAt
    · -- Agreement with `F` on `B(u₀, r_K) × (D₀ ∩ D_K)` via 1D identity theorem in `u`
      intro u hu w ⟨hw0, hwK⟩
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp hwK
      have hle : r_K ≤ r_u_z z := Finset.inf'_le r_u_z hzt
      rw [hFext_eq z hzt u hu w hwz]
      refine hident_u (fun v => F_z z v w) (fun v => F v w) ?_ ?_ ?_ u hu
      · intro v hv
        exact (((hF_z_diff z).differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          (Set.mk_mem_prod (Metric.ball_subset_ball hle hv) hwz))).comp v
            (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt
      · intro v hv
        exact ((hF_joint.differentiableAt ((Metric.isOpen_ball.prod hD₀_open).mem_nhds
          (Set.mk_mem_prod (Metric.ball_subset_ball hr_K_le hv) hw0))).comp v
            (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt
      · intro x hx; exact hF_z_real z x (lt_of_lt_of_le hx hle) w hwz
    · -- Agreement with `F` on `(u₀ - r_K, u₀ + r_K) × D_K`
      intro x hx w hwK
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp hwK
      have hle : r_K ≤ r_u_z z := Finset.inf'_le r_u_z hzt
      have hx_ball : (x : ℂ) ∈ Metric.ball (u₀ : ℂ) r_K := by
        rw [Metric.mem_ball, dist_eq_norm, show (x : ℂ) - (u₀ : ℂ) = ((x - u₀ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]; exact hx
      rw [hFext_eq z hzt (x : ℂ) hx_ball w hwz]
      exact hF_z_real z x (lt_of_lt_of_le hx hle) w hwz

end ContinuumAnalyticMass
