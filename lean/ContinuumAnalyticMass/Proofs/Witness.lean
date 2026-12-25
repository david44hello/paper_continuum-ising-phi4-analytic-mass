-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContinuumAnalyticMass.Defs.Core
public import ContinuumAnalyticMass.Paper.Statements

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Compiled Non-Vacuity Witness for `ContinuumQFTInputs` and `IsingGrowthInputs`

Exhibits an explicit compiled instance of `ContinuumQFTInputs (.planarIsing 0)` and
`IsingGrowthInputs (.planarIsing 0) qft.m` with `m(u) = |u|^{8/15}`, confirming that the
external-input hypotheses of Theorem 1.1 (`thm:main`) are jointly satisfiable without vacuity.
-/

namespace ContinuumAnalyticMass.Witness

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

noncomputable def witnessMass (u : ℝ) : ℝ := |u| ^ ((8 : ℝ) / 15)

lemma witnessMass_pos {u : ℝ} (hu : 0 < u) : 0 < witnessMass u := by
  unfold witnessMass
  rw [abs_of_pos hu]
  exact Real.rpow_pos_of_pos hu _

lemma witnessMass_even (u : ℝ) : witnessMass (-u) = witnessMass u := by
  unfold witnessMass; rw [abs_neg]

private lemma cpow_eight_fifteenths_re_pos {u : ℂ} (hu : 0 < u.re) :
    0 < (u ^ ((8 : ℂ) / 15)).re := by
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hu; exact lt_irrefl 0 hu
  rw [Complex.cpow_def_of_ne_zero hu_ne]
  have him : (Complex.log u * ((8 : ℂ) / 15)).im = ((8 : ℝ) / 15) * Complex.arg u := by
    simp [Complex.log_im, Complex.mul_im]; ring
  rw [Complex.exp_re, him]
  have harg : |Complex.arg u| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have hcos_pos : 0 < Real.cos (((8 : ℝ) / 15) * Complex.arg u) := by
    apply Real.cos_pos_of_mem_Ioo
    have h1 := abs_lt.mp harg
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact mul_pos (Real.exp_pos _) hcos_pos

/-- Unit-mass compactly supported spatial profile `1_{[0, 1]}(t)` on `ℝ`. -/
noncomputable def spatialBox (t : ℝ) : ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) t

private lemma spatialBox_bounds (t : ℝ) : 0 ≤ spatialBox t ∧ spatialBox t ≤ 1 := by
  unfold spatialBox
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · simp [Set.indicator_of_mem ht]
  · simp [Set.indicator_of_notMem ht]

private lemma integral_spatialBox : (∫ t : ℝ, spatialBox t) = 1 := by
  unfold spatialBox
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
    Real.volume_Icc, smul_eq_mul, mul_one]
  norm_num

noncomputable def witnessSchwinger : LatticeSchwingerInputs (.planarIsing 0) where
  TestFun := ℤ × (Fin 1 → ℝ)
  S_conn n _ b u :=
    if h2 : n = 2 then spatialBox ((b ⟨0, by omega⟩).2 0) *
      Real.exp (-(|(b ⟨0, by omega⟩).1| : ℝ) * witnessMass u) / (u + 1)
    else if n = 1 then 2 else 0
  M_approx n _ b _ u z :=
    if h2 : n = 2 then
      (2 : ℂ) + (spatialBox ((b ⟨0, by omega⟩).2 0) : ℂ) *
        Complex.exp (-((|(b ⟨0, by omega⟩).1| : ℝ) : ℂ) * u ^ ((8 : ℂ) / 15)) *
        (z ⟨0, by omega⟩ * (u + 1)⁻¹)
    else 2
  M_approx_holo n hn b j := by
    by_cases h2 : n = 2
    · subst h2
      intro p hp
      have hu_re : 0 < p.1.re := hp.1
      have hu_slit : p.1 ∈ Complex.slitPlane := Or.inl hu_re
      have hu1_ne : p.1 + 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hd1 : DifferentiableAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => q.1 ^ ((8 : ℂ) / 15)) p :=
        ((differentiableAt_id.cpow_const hu_slit).comp p differentiableAt_fst)
      have hd_exp : DifferentiableAt ℂ (fun q : ℂ × (Fin 1 → ℂ) =>
          Complex.exp (-((|(b 0).1| : ℝ) : ℂ) * q.1 ^ ((8 : ℂ) / 15))) p :=
        (hd1.const_mul _).cexp
      have hd_num : DifferentiableAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => q.2 0) p :=
        (differentiableAt_pi.mp differentiableAt_snd) 0
      have hd_den : DifferentiableAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => (q.1 + (1 : ℂ))⁻¹) p :=
        (differentiableAt_fst.fun_add (differentiableAt_const (1 : ℂ))).inv hu1_ne
      have hd_z : DifferentiableAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => q.2 0 * (q.1 + 1)⁻¹) p :=
        hd_num.fun_mul hd_den
      have hd_all : DifferentiableAt ℂ (fun q : ℂ × (Fin 1 → ℂ) =>
          (2 : ℂ) + (spatialBox ((b 0).2 0) : ℂ) *
            Complex.exp (-((|(b 0).1| : ℝ) : ℂ) * q.1 ^ ((8 : ℂ) / 15)) *
            (q.2 0 * (q.1 + 1)⁻¹)) p :=
        (differentiableAt_const (2 : ℂ)).fun_add ((hd_exp.const_mul _).fun_mul hd_z)
      exact hd_all.differentiableWithinAt
    · intro p hp
      have heq : Function.uncurry (fun (u : ℂ) (z : Fin (n - 1) → ℂ) => if h : n = 2 then
          (2 : ℂ) + (spatialBox ((b ⟨0, by omega⟩).2 0) : ℂ) *
            Complex.exp (-((|(b ⟨0, by omega⟩).1| : ℝ) : ℂ) * u ^ ((8 : ℂ) / 15)) *
            (z ⟨0, by omega⟩ * (u + 1)⁻¹)
        else (2 : ℂ)) = fun _ => (2 : ℂ) := by ext q; exact dif_neg h2
      rw [heq]
      exact differentiableOn_const (2 : ℂ) p hp
  M_approx_re_pos n hn b j u z hu hz := by
    by_cases h2 : n = 2
    · subst h2
      simp only [↓reduceDIte]
      have hsb := spatialBox_bounds ((b 0).2 0)
      have hterm_le : ‖(spatialBox ((b 0).2 0) : ℂ) *
          Complex.exp (-((|(b 0).1| : ℝ) : ℂ) * u ^ ((8 : ℂ) / 15)) *
          (z 0 * (u + 1)⁻¹)‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsb.1,
          Complex.norm_exp, norm_mul, norm_inv]
        have he2 : Real.exp (-((|(b 0).1| : ℝ) : ℂ) * u ^ ((8 : ℂ) / 15)).re ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hre : (-((|(b 0).1| : ℝ) : ℂ) * u ^ ((8 : ℂ) / 15)).re =
              -(|(b 0).1| : ℝ) * (u ^ ((8 : ℂ) / 15)).re := by
            simp [Complex.mul_re]
          rw [hre]
          have hp := cpow_eight_fifteenths_re_pos hu
          nlinarith [abs_nonneg ((b 0).1 : ℝ)]
        have hz0 : ‖z 0‖ < u.re := by simpa using hz
        have hu1_ge : u.re + 1 ≤ ‖u + 1‖ := by
          have : (u + 1).re = u.re + 1 := by simp
          rw [← this]; exact Complex.re_le_norm _
        have hdiv_lt : ‖z 0‖ * ‖u + 1‖⁻¹ < 1 := by
          rw [← div_eq_mul_inv]
          exact (div_lt_one (by linarith)).mpr (by linarith)
        have hprod1 : spatialBox ((b 0).2 0) * Real.exp (-((|(b 0).1| : ℝ) : ℂ) * u ^ ((8 : ℂ) / 15)).re ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul hsb.2 he2 (Real.exp_pos _).le zero_le_one
            _ = 1 := mul_one 1
        calc spatialBox ((b 0).2 0) *
              Real.exp (-((|(b 0).1| : ℝ) : ℂ) * u ^ ((8 : ℂ) / 15)).re * (‖z 0‖ * ‖u + 1‖⁻¹)
            ≤ 1 * (‖z 0‖ * ‖u + 1‖⁻¹) := mul_le_mul_of_nonneg_right hprod1 (by positivity)
          _ < 1 := by linarith
      have hre_lt := (Complex.abs_re_le_norm _).trans_lt hterm_le
      change 0 < ((2 : ℂ) + (spatialBox ((b 0).2 0) : ℂ) *
        Complex.exp (-((|(b 0).1| : ℝ) : ℂ) * u ^ ((8 : ℂ) / 15)) * (z 0 * (u + 1)⁻¹)).re
      rw [Complex.add_re, Complex.re_ofNat]
      linarith [(abs_lt.mp hre_lt).1]
    · simp [h2]
  M_approx_real_bound n hn u₁ _ := ⟨2, by norm_num, fun b j => by
    by_cases h2 : n = 2
    · subst h2; simp
    · simp [h2]⟩
  M_approx_deriv_tendsto n hn b u hu := by
    by_cases h2 : n = 2
    · subst h2
      have hconst : ∀ j : ℕ, mixedPartialZero (fun z : Fin (2 - 1) → ℂ =>
          if h : 2 = 2 then
            (2 : ℂ) + (spatialBox ((b ⟨0, by omega⟩).2 0) : ℂ) *
              Complex.exp (-((|(b ⟨0, by omega⟩).1| : ℝ) : ℂ) * (u : ℂ) ^ ((8 : ℂ) / 15)) *
              (z ⟨0, by omega⟩ * ((u : ℂ) + 1)⁻¹)
          else 2) =
          (((if h : 2 = 2 then spatialBox ((b ⟨0, by omega⟩).2 0) *
            Real.exp (-(|(b ⟨0, by omega⟩).1| : ℝ) * witnessMass u) / (u + 1)
          else if 2 = 1 then 2 else 0 : ℝ) : ℂ)) := by
        intro j
        simp only [↓reduceDIte, mixedPartialZero]
        have hcpow : ((u : ℂ) ^ ((8 : ℂ) / 15)) = ((witnessMass u : ℝ) : ℂ) := by
          unfold witnessMass
          rw [abs_of_pos hu]
          have h1 : ((8 : ℂ) / 15) = (((8 : ℝ) / 15 : ℝ) : ℂ) := by push_cast; rfl
          rw [h1, ← Complex.ofReal_cpow hu.le]
        have hder : HasDerivAt (fun w : ℂ =>
            (2 : ℂ) + (spatialBox ((b 0).2 0) : ℂ) *
              Complex.exp (-((|(b 0).1| : ℝ) : ℂ) * (u : ℂ) ^ ((8 : ℂ) / 15)) *
              (w * ((u : ℂ) + 1)⁻¹))
            ((spatialBox ((b 0).2 0) : ℂ) *
              Complex.exp (-((|(b 0).1| : ℝ) : ℂ) * (u : ℂ) ^ ((8 : ℂ) / 15)) *
              (1 * ((u : ℂ) + 1)⁻¹)) 0 := by
          have h1 := ((hasDerivAt_id (0 : ℂ)).mul_const ((u : ℂ) + 1)⁻¹).const_mul
            ((spatialBox ((b 0).2 0) : ℂ) *
              Complex.exp (-((|(b 0).1| : ℝ) : ℂ) * (u : ℂ) ^ ((8 : ℂ) / 15)))
          exact h1.const_add (2 : ℂ)
        change deriv (fun w : ℂ => (2 : ℂ) + (spatialBox ((b 0).2 0) : ℂ) *
          Complex.exp (-((|(b 0).1| : ℝ) : ℂ) * (u : ℂ) ^ ((8 : ℂ) / 15)) *
          (w * ((u : ℂ) + 1)⁻¹)) 0 = _
        rw [hder.deriv, hcpow]
        push_cast
        ring
      exact tendsto_const_nhds.congr (fun j => (hconst j).symm)
    · have hconst : ∀ j : ℕ, mixedPartialZero (fun z : Fin (n - 1) → ℂ =>
          if h : n = 2 then
            (2 : ℂ) + (spatialBox ((b ⟨0, by omega⟩).2 0) : ℂ) *
              Complex.exp (-((|(b ⟨0, by omega⟩).1| : ℝ) : ℂ) * (u : ℂ) ^ ((8 : ℂ) / 15)) *
              (z ⟨0, by omega⟩ * ((u : ℂ) + 1)⁻¹)
          else (2 : ℂ)) =
          ((if h : n = 2 then spatialBox ((b ⟨0, by omega⟩).2 0) *
            Real.exp (-(|(b ⟨0, by omega⟩).1| : ℝ) * witnessMass u) / (u + 1)
          else if n = 1 then 2 else 0 : ℝ) : ℂ) := by
        intro j
        rw [dite_eq_right_iff.mpr (fun h => absurd h h2)]
        have heq : (fun z : Fin (n - 1) → ℂ =>
            if h : n = 2 then
              (2 : ℂ) + (spatialBox ((b ⟨0, by omega⟩).2 0) : ℂ) *
                Complex.exp (-((|(b ⟨0, by omega⟩).1| : ℝ) : ℂ) * (u : ℂ) ^ ((8 : ℂ) / 15)) *
                (z ⟨0, by omega⟩ * ((u : ℂ) + 1)⁻¹)
            else (2 : ℂ)) = fun _ => (2 : ℂ) := by ext z; exact dite_eq_right_iff.mpr (fun h => absurd h h2)
        rw [heq]
        by_cases h1 : n = 1
        · subst h1; simp [mixedPartialZero]
        · have h0 : mixedPartialZero (fun _ : Fin (n - 1) → ℂ => (2 : ℂ)) = 0 := by
            cases hsub : n - 1 with
            | zero => omega
            | succ k => simp [mixedPartialZero, deriv_const]
          simp [h1, h0]
      exact tendsto_const_nhds.congr (fun j => (hconst j).symm)

noncomputable def witnessTimeSlice :
    TimeSliceInputs (.planarIsing 0) witnessSchwinger witnessMass where
  pairTest n y := fun _ => (n, y)
  fNormSq := 1
  fNormSq_pos := one_pos
  G_u_measurable u _ n := by
    change Measurable (fun y : Fin 1 → ℝ =>
      1 * (spatialBox (y 0) * Real.exp (-(|n| : ℝ) * witnessMass u) / (u + 1)))
    have hsb_meas : Measurable (fun y : Fin 1 → ℝ => spatialBox (y 0)) := by
      unfold spatialBox
      exact (measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply 0)
    exact measurable_const.mul ((hsb_meas.mul measurable_const).div measurable_const)
  G_u_ghs u₁ u₂ hu₁ hle n y := by
    let y0 : ℝ := y (0 : Fin 1)
    change 0 ≤ 1 * (spatialBox y0 * Real.exp (-(|n| : ℝ) * witnessMass u₂) / (u₂ + 1)) ∧
      1 * (spatialBox y0 * Real.exp (-(|n| : ℝ) * witnessMass u₂) / (u₂ + 1)) ≤
      1 * (spatialBox y0 * Real.exp (-(|n| : ℝ) * witnessMass u₁) / (u₁ + 1))
    simp only [one_mul]
    have hu₂ : 0 < u₂ := lt_of_lt_of_le hu₁ hle
    have hsb := (spatialBox_bounds y0).1
    constructor
    · positivity
    · have hm_le : witnessMass u₁ ≤ witnessMass u₂ := by
        unfold witnessMass; rw [abs_of_pos hu₁, abs_of_pos hu₂]
        exact Real.rpow_le_rpow hu₁.le hle (by norm_num)
      have hexp_le : Real.exp (-(|n| : ℝ) * witnessMass u₂) ≤ Real.exp (-(|n| : ℝ) * witnessMass u₁) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (n : ℝ)])
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hexp_le hsb) (by linarith) (by linarith)
  G_u_decay u₀ hu₀ := by
    refine ⟨Real.exp 1, min 1 (witnessMass u₀), Real.exp_pos 1, lt_min one_pos (witnessMass_pos hu₀), fun n y => ?_⟩
    let y0 : ℝ := y (0 : Fin 1)
    change 1 * (spatialBox y0 * Real.exp (-(|n| : ℝ) * witnessMass u₀) / (u₀ + 1)) ≤
      Real.exp 1 * Real.exp (-min 1 (witnessMass u₀) * ((|n| : ℝ) + ∑ i : Fin 1, |y i|))
    simp only [one_mul, Fin.sum_univ_one]
    by_cases hy : y0 ∈ Set.Icc (0 : ℝ) 1
    · have hsb1 : spatialBox y0 = 1 := by unfold spatialBox; exact Set.indicator_of_mem hy _
      rw [hsb1, one_mul]
      have hdiv : Real.exp (-(|n| : ℝ) * witnessMass u₀) / (u₀ + 1) ≤ Real.exp (-(|n| : ℝ) * witnessMass u₀) :=
        div_le_self (Real.exp_pos _).le (by linarith)
      refine hdiv.trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmin1 : min 1 (witnessMass u₀) ≤ 1 := min_le_left _ _
      have hmin2 : min 1 (witnessMass u₀) ≤ witnessMass u₀ := min_le_right _ _
      have habs_y : |y0| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
      change -(|n| : ℝ) * witnessMass u₀ ≤ 1 + -min 1 (witnessMass u₀) * ((|n| : ℝ) + |y0|)
      nlinarith [abs_nonneg (n : ℝ), abs_nonneg y0]
    · have hsb0 : spatialBox y0 = 0 := by unfold spatialBox; exact Set.indicator_of_notMem hy _
      rw [hsb0, zero_mul, zero_div]
      positivity
  σ_u u := ENNReal.ofReal ((u + 1)⁻¹) • Measure.dirac (witnessMass u)
  σ_u_finite u _ := ⟨by simp⟩
  σ_u_support u _ := by
    simp [Measure.dirac_apply' _ measurableSet_Iio]
  σ_u_repr u hu n := by
    change (∫ y : Fin 1 → ℝ, 1 * (spatialBox (y 0) * Real.exp (-(|n| : ℝ) * witnessMass u) / (u + 1))) =
      ∫ E : ℝ, Real.exp (-(|n| : ℝ) * E) ∂(ENNReal.ofReal ((u + 1)⁻¹) • Measure.dirac (witnessMass u))
    have hfactor : (∫ y : Fin 1 → ℝ, 1 * (spatialBox (y 0) *
        Real.exp (-(|n| : ℝ) * witnessMass u) / (u + 1))) =
        (Real.exp (-(|n| : ℝ) * witnessMass u) / (u + 1)) *
          ∫ y : Fin 1 → ℝ, ∏ i : Fin 1, spatialBox (y i) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Fin.prod_univ_one]; ring
    rw [hfactor, integral_fintype_prod_volume_eq_pow, Fintype.card_fin, pow_one,
      integral_spatialBox, mul_one]
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith))]
    ring
  σ_u_atom_pos u hu := by
    have hval : ((ENNReal.ofReal ((u + 1)⁻¹) • Measure.dirac (witnessMass u)) {witnessMass u}).toReal =
        (u + 1)⁻¹ := by
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
      exact ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith))
    rw [hval]
    exact inv_pos.mpr (by linarith)

noncomputable def witnessTower :
    TowerLocalizationInputs (.planarIsing 0) witnessMass where
  H_u _ := ℂ
  FiberH _ := ℂ
  inEnergySubspace _ _ := Set.univ
  inMassSubspace _ _ := Set.univ
  inMassSubspace_span _ _ _ _ _ _ _ _ := trivial
  inMassSubspace_mono _ _ _ _ := subset_rfl
  T_rho _ _ := ContinuousLinearMap.id ℂ ℂ
  T_rho_fiber _ _ _ := ContinuousLinearMap.id ℂ ℂ
  T_rho_nonneg _ _ _ _ v := by
    simp only [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    norm_cast; exact sq_nonneg _
  tower_bounds _ _ _ _ _ := by
    refine ⟨1, 1, 1, 1, 1, 1, le_rfl, one_pos, one_pos, one_pos, one_pos, one_pos,
      fun L_star hL => ⟨1, one_pos, fun u _ => ⟨by simp, fun v hv _ η hη _ => ⟨v, 1, 0, hv,
        by rw [sub_self, norm_zero]; positivity,
        zero_le_one, le_rfl,
        by positivity, by simp; positivity, by
          have hre : (@inner ℂ _ _ v (ContinuousLinearMap.id ℂ ℂ v)).re = 1 := by
            simp only [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, hv]; norm_num
          rw [hre, Real.sqrt_one, mul_one, one_mul]
          linarith [Real.rpow_nonneg (le_trans zero_le_one hL) (-(1 / 2 : ℝ))]⟩⟩⟩⟩
  wavepacket_limit := fun {_ _ _ _ _ ψ} _ _ _ _ hψ _ => by
    refine ⟨fun _ => (1 : ℂ), fun _ => ⟨by simp, trivial⟩, ?_⟩
    have hval : (@inner ℂ _ _ ψ (ContinuousLinearMap.id ℂ ℂ ψ)).re = 1 := by
      simp only [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, hψ]; norm_num
    rw [hval]
    have h1 : (@inner ℂ _ _ (1 : ℂ) (ContinuousLinearMap.id ℂ ℂ (1 : ℂ))).re = 1 := by simp
    simp_rw [h1]
    exact tendsto_const_nhds

noncomputable def witnessHS (u₀ ρ_ball : ℝ) (hu₀ : 0 < u₀) :
    HilbertSchmidtInputs (.planarIsing 0) u₀ ρ_ball where
  M₀ := 1
  M₀_pos := one_pos
  u_min := u₀ / 2
  u_max := 2 * u₀
  hu_min := half_pos hu₀
  hu₀_mem := ⟨by linarith, by linarith⟩
  Ω _ := Unit
  μ₀ _ := Measure.dirac ()
  ρ_loc _ _ _ _ := 1
  ρ_loc_meas _ _ _ := measurable_const
  ρ_loc_nonneg _ _ _ _ := zero_le_one
  ρ_loc_at_u₀ _ _ _ := rfl
  tilt_sandwich _ η hη :=
    ⟨0, 1, fun _ _ => 0, one_pos, fun _ => measurable_const,
      fun _ _ _ _ => ⟨by simp, by simp⟩,
      fun _ _ _ _ _ => by
        simp only [mul_zero, Real.exp_zero, integral_dirac, div_one, mul_one]
        exact ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp hη.le⟩⟩
  ρ_B _ _ _ _ := 1
  ρ_B' _ _ _ _ := 1
  ρ_BB' _ _ _ _ := 1
  ϱ_joint _ _ _ _ := 1
  ρ_B_meas _ _ _ := measurable_const
  ρ_B'_meas _ _ _ := measurable_const
  ρ_BB'_meas _ _ _ := measurable_const
  ϱ_joint_meas _ _ _ := measurable_const
  ρ_B_nonneg _ _ _ _ := zero_le_one
  ρ_B'_nonneg _ _ _ _ := zero_le_one
  ρ_BB'_nonneg _ _ _ _ := zero_le_one
  ρ_B_at_u₀ _ _ _ := rfl
  ρ_B'_at_u₀ _ _ _ := rfl
  ρ_BB'_at_u₀ _ _ _ := rfl
  ϱ_joint_bounds _ _ _ _ := ⟨zero_le_one, le_rfl⟩
  ϱ_bayes _ _ _ _ _ _ := by norm_num
  marginal_L2_integrable _ _ _ _ := ⟨by simp, by simp, by simp⟩
  marginal_L2_le _ _ _ := ⟨by simp, by simp, by simp⟩
  hsNormSq_K _ _ := 1
  hsNormSq_EB'K _ _ _ := 1
  hsNormSq_tailK _ _ _ := 0
  hs_pythagoras _ _ _ := by ring
  hs_EB'_trace _ _ _ := by simp
  hs_tail_bound _ _ := ⟨0, 0, fun _ _ _ _ => ⟨le_rfl, by positivity⟩⟩
  finite_reading _ _ _ :=
    ⟨1, 1, fun _ _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ _ => 1,
      le_rfl, one_pos, fun _ _ _ _ => ⟨by norm_num, by norm_num⟩,
      fun _ _ _ => ⟨measurable_const, measurable_const⟩,
      fun _ _ _ => by simp,
      fun a b => ⟨fun _ => 0, tendsto_const_nhds, fun _ _ => by
        have hab : a = b := Subsingleton.elim a b
        simp [hab]⟩,
      fun _ _ => by norm_num,
      fun ε hε => ⟨0, fun _ _ => by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_pow, mul_one, integral_dirac]; norm_num; positivity⟩⟩

noncomputable def witnessSpectral :
    SpectralGapInputs (.planarIsing 0) witnessSchwinger witnessMass witnessTimeSlice witnessTower where
  massSpectrum u := {witnessMass u}
  massSpectrum_bottom u _ := ⟨Set.mem_singleton _, fun s hs => by rw [Set.mem_singleton_iff.mp hs]⟩
  massSpectrum_gap_to_σ u κ _ _ _ := by
    change (ENNReal.ofReal ((u + 1)⁻¹) • Measure.dirac (witnessMass u))
      (Set.Ioo (witnessMass u) (witnessMass u + 3 * κ)) = 0
    rw [smul_apply, Measure.dirac_apply' _ measurableSet_Ioo]
    simp
  discrete_below_2m _ _ _ hne := by
    obtain ⟨x, hx1, hx2⟩ := hne
    simp only [Set.mem_singleton_iff] at hx1
    linarith [hx2.1]
  m_sharp u₀ := witnessMass u₀ + 1
  m_sharp_gt _ _ := by linarith
  hsInputs u₀ ρ hu₀ _ := witnessHS u₀ ρ hu₀
  fiber_gram_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ₁ φ₂ horth _ := by
    exfalso
    obtain ⟨h1, h2, h12, _, _⟩ := horth 0
    let z₁ : ℂ := φ₁ 0
    let z₂ : ℂ := φ₂ 0
    change ‖z₁‖ = 1 at h1
    change ‖z₂‖ = 1 at h2
    have hmul : z₂ * starRingEnd ℂ z₁ = 0 := by
      change @inner ℂ ℂ _ z₁ z₂ = 0 at h12
      simpa [RCLike.inner_apply] using h12
    rcases mul_eq_zero.mp hmul with h | h
    · rw [h, norm_zero] at h2; norm_num at h2
    · have h0 : z₁ = 0 := star_eq_zero.mp h
      rw [h0, norm_zero] at h1; norm_num at h1

/-- Concrete compiled `ContinuumQFTInputs (.planarIsing 0)` witness with `m(u) = |u|^{8/15}`. -/
noncomputable def witnessQFT : ContinuumQFTInputs (.planarIsing 0) where
  m := witnessMass
  m_pos _ hu := witnessMass_pos hu
  m_even := witnessMass_even
  schwinger := witnessSchwinger
  timeSlice := witnessTimeSlice
  tower := witnessTower
  spectral := witnessSpectral

/-- Concrete compiled `IsingGrowthInputs (.planarIsing 0) witnessQFT.m` witness. -/
noncomputable def witnessIsingGrowth : IsingGrowthInputs (.planarIsing 0) witnessQFT.m where
  m2D _ u := witnessMass u
  m2D_eq _ _ := rfl
  scaling_id _ u hu := by
    unfold witnessMass
    rw [abs_of_pos hu, abs_one, Real.one_rpow, mul_one]
  unif_lower := ⟨1, one_pos, fun _ _ => by simp [witnessMass]⟩

/-- Non-vacuity check: Theorem 1.1 applies cleanly to the compiled witness. -/
theorem witness_satisfies_theorem_1_1 :
    AnalyticOnNhd ℝ witnessQFT.m (Set.Ioi 0) ∧
    StrictMonoOn witnessQFT.m (Set.Ioi 0) ∧
    Tendsto witnessQFT.m atTop atTop := by
  have h := ContinuumAnalyticMass.Paper.theorem_1_1 witnessQFT witnessIsingGrowth
  have hI := h.2.2.2.2.2 rfl
  exact ⟨h.1, hI.2.1, hI.1⟩

end ContinuumAnalyticMass.Witness
