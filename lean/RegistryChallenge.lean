-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
# Core Definitions and External Input Interfaces

Defines the mathematical objects and external-input structures for:
*The Lightest Particle Mass Varies Real-Analytically in Nonzero-Field Continuum 2D/3D Ising and
2D/Above-Critical 3D φ⁴, Growing Strictly in Ising* (version 1).

All definitions used by the compared theorem statements live in this single file in the exact order
used in `RegistryChallenge.lean`:
1. Complex half-plane `rightHalfPlane`, slit-disc harmonic exponent `slitTheta`, and finite-graph
   complex-field Ising partition function / magnetization (`isingComplexZ`, `isingComplexSpinMean`).
2. The four relativistic continuum QFT families `ModelFamily` (A)–(D) and their spatial dimensions.
3. Iterated mixed partial derivative `mixedPartialZero` at `0 ∈ ℂ^m` and the bilateral Stieltjes
   transform `stieltjesSeries`.
4. External-input interfaces for Sections 2–4 (`LatticeSchwingerInputs`,
   `TimeSliceInputs`, `TowerLocalizationInputs`, `HilbertSchmidtInputs`, `SpectralGapInputs`,
   `ContinuumQFTInputs`, `PlanarIsingScalingInputs`, `Ising3DScalingInputs`, `IsingGrowthInputs`),
   packaging cited continuum-limit literature results together with the abstract operator,
   measure-theoretic, and rescaling interfaces used by the proofs in `ContinuumAnalyticMass/Proofs/`.
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace ContinuumAnalyticMass

/-! ### 1. Complex Half-Plane, Slit-Disc Exponent, and Finite-Graph Ising Objects -/

/-- The open right half-plane `ℍ_+ = {u ∈ ℂ : Re u > 0}`. -/
def rightHalfPlane : Set ℂ := {u : ℂ | 0 < u.re}

/-- The slit-disc harmonic-measure exponent `θ(s) = 1 - (4 / π) arctan(√s)` of Lemma 2.1
eq. `(cmp:slit)`. -/
def slitTheta (s : ℝ) : ℝ := 1 - (4 / Real.pi) * Real.arctan (Real.sqrt s)

/-- Ising spin encoding `s : Bool → {-1, +1} ⊆ ℝ` sending `true` to `+1` and `false` to `-1`. -/
def isingSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Complex edge spin product `σ_u σ_v` for an unordered edge `e ∈ Sym2 V`. -/
def spinEdgeC {V : Type*} [DecidableEq V] (e : Sym2 V) (σ : V → Bool) : ℂ :=
  ∏ v ∈ e.toFinset, (isingSpin (σ v) : ℂ)

/-- Complex Boltzmann weight on a finite simple graph `G = (V, E)` with edge couplings `β` and
complex site fields `h : V → ℂ`:
`exp(∑_{e ∈ E} β_e σ_e + ∑_{v ∈ V} h_v σ_v)`. -/
def isingComplexBoltzmann {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : Sym2 V → ℝ) (h : V → ℂ) (σ : V → Bool) : ℂ :=
  Complex.exp
    ((∑ e ∈ G.edgeFinset, (β e : ℂ) * spinEdgeC e σ) +
      ∑ v : V, h v * (isingSpin (σ v) : ℂ))

/-- Complex-field Ising partition function `Z_G(β, h)` on a finite graph `G = (V, E)`. -/
def isingComplexZ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : Sym2 V → ℝ) (h : V → ℂ) : ℂ :=
  ∑ σ : V → Bool, isingComplexBoltzmann G β h σ

/-- Complex-field single-site magnetization `⟨σ_x⟩_{G, β, h}` on a finite graph `G = (V, E)`. -/
def isingComplexSpinMean {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : Sym2 V → ℝ) (h : V → ℂ) (x : V) : ℂ :=
  (∑ σ : V → Bool, isingComplexBoltzmann G β h σ * (isingSpin (σ x) : ℂ)) /
    isingComplexZ G β h

/-! ### 2. The Four Relativistic Continuum QFT Families (A)–(D) -/

/-- The three temperature regimes of 3D Ising scaling limits (family (D)). -/
inductive Ising3DRegime : Type
  | aboveTc
  | atTc
  | belowTc
  deriving DecidableEq, Repr

/-- The four families of relativistic Euclidean QFTs on `ℝ^{1 + d}` (`d ∈ {1, 2}`) in Theorem 1.1:
- `(A)` `planarIsing c`: planar Ising scaling limits (`d = 1`, `β = β_c + c/R`, `h = u R^{-15/8}`).
- `(B)` `phi4Two lam hlam mu`: 2D `φ⁴_2` (`d = 1`, coupling `λ > 0`, renormalized mass `μ ∈ ℝ`).
- `(C)` `phi4Three lam mu mu_c hlam hmu`: 3D `φ⁴_3` above `T_c` (`d = 2`, `λ > 0`, `μ > μ_c(λ)`).
- `(D)` `ising3D regime`: 3D Ising scaling limits (`d = 2`, above / at / below `T_c`). -/
inductive ModelFamily : Type
  | planarIsing (c : ℝ)
  | phi4Two (lam : ℝ) (hlam : 0 < lam) (mu : ℝ)
  | phi4Three (lam mu mu_c : ℝ) (hlam : 0 < lam) (hmu : mu_c < mu)
  | ising3D (regime : Ising3DRegime)

/-- Spatial dimension `d ∈ {1, 2}` of a model family (`1` for (A)–(B), `2` for (C)–(D)). -/
def ModelFamily.spatialDim : ModelFamily → ℕ
  | .planarIsing _ => 1
  | .phi4Two _ _ _ => 1
  | .phi4Three _ _ _ _ _ => 2
  | .ising3D _ => 2

/-- Indicator for the Ising scaling-limit families (A) and (D). -/
def ModelFamily.isIsing : ModelFamily → Bool
  | .planarIsing _ => true
  | .phi4Two _ _ _ => false
  | .phi4Three _ _ _ _ _ => false
  | .ising3D _ => true

/-! ### 3. Mixed Partial Derivatives, Bilateral Stieltjes Transform, and Hermitian Eigenvalues -/

/-- Iterated mixed partial derivative `∂_{z_1} ⋯ ∂_{z_m}|_{z = 0} F(z)` for a function
`F : (Fin m → ℂ) → ℂ`, defined recursively via `deriv` at `0`. -/
def mixedPartialZero : ∀ {m : ℕ}, ((Fin m → ℂ) → ℂ) → ℂ
  | 0, F => F 0
  | _ + 1, F => deriv (fun w : ℂ => mixedPartialZero (fun z' => F (Fin.cons w z'))) 0

/-- The bilateral Fourier–Laplace (Stieltjes) transform `g(z) = ∑'_{n : ℤ} k(n) exp(n z)`. -/
def stieltjesSeries (k : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, k n * Complex.exp ((n : ℂ) * z)

/-- The spectral Stieltjes function in the variable `w = cosh z`:
`𝒢_σ(w) = ∫ E, (sinh E : ℂ) / ((cosh E : ℂ) - w) ∂σ`. -/
def spectralStieltjes (σ : Measure ℝ) (w : ℂ) : ℂ :=
  ∫ E : ℝ, ((Real.sinh E : ℂ) / ((Real.cosh E : ℂ) - w)) ∂σ

/-- Variational second-largest Rayleigh quotient `λ₂(G)` of an `N × N` matrix `G`:
`inf_{u : ℂ^N} sup_{x : ℂ^N, ‖x‖ = 1, ⟨u, x⟩ = 0} Re ⟨x, G x⟩` (returning `0` when `N ≤ 1`).
For a positive semidefinite Hermitian matrix `G`, this equals the second-largest eigenvalue by
Courant–Fischer. -/
def secondEigenvalue {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  if N ≤ 1 then 0
  else
    sInf {r : ℝ | ∃ u : EuclideanSpace ℂ (Fin N),
      ∀ x : EuclideanSpace ℂ (Fin N), ‖x‖ = 1 → @inner ℂ _ _ u x = 0 →
        (@inner ℂ _ _ x (Matrix.toEuclideanLin G x)).re ≤ r}

/-! ### 4. Cited External Input Interfaces for Sections 2–4 -/

/-- **Section 2.2 external inputs (`PartFour`, `PartEight`, `PartJ` Rem. 11.5, `GriffithsSimon`,
`GRS`, `GriffithsII`, `LeeYang`):**
For a continuum QFT family `F`, supplies the admissible nonnegative unit-ball-supported test
functions `TestFun`, the real-parameter connected `n`-point Schwinger functions `S_conn`, and
the finite-volume lattice/cutoff smeared magnetization approximations `M_approx` in the
inhomogeneous complex field `u + ∑_{k=2}^n z_k b_k` (with strictly positive real part from
Lee–Yang / Griffiths–Simon, uniform real-field magnetization bound at every `u₁ > 0`, and
convergence of mixed `z`-derivatives along real `u > 0` to `S_conn`). -/
structure LatticeSchwingerInputs (F : ModelFamily) where
  /-- Admissible nonnegative smooth test functions supported in a unit ball `B_1(y)` with
  `‖b‖_∞ ≤ 1`. -/
  TestFun : Type
  /-- Continuum connected `n`-point Schwinger function `⟨X^{(u)}(b_1); …; X^{(u)}(b_n)⟩_u`
  for real `u > 0` (`n ≥ 1`). -/
  S_conn : (n : ℕ) → 1 ≤ n → (Fin n → TestFun) → ℝ → ℝ
  /-- Finite-volume lattice / cutoff smeared magnetization `M_{Λ_j, R_j}(u, z)` in complex
  inhomogeneous field `u + ∑_{k=2}^n z_k b_k`. -/
  M_approx : (n : ℕ) → 1 ≤ n → (Fin n → TestFun) → ℕ → ℂ → (Fin (n - 1) → ℂ) → ℂ
  /-- Analyticity of `M_approx` on `{(u, z) : Re u > 0 ∧ ∑_k ‖z_k‖ < Re u}` (finite-volume
  partition function nonvanishing by Lee–Yang / Griffiths–Simon). -/
  M_approx_holo : ∀ (n : ℕ) (hn : 1 ≤ n) (b : Fin n → TestFun) (j : ℕ),
    DifferentiableOn ℂ (Function.uncurry (M_approx n hn b j))
      {p : ℂ × (Fin (n - 1) → ℂ) | 0 < p.1.re ∧ ∑ k : Fin (n - 1), ‖p.2 k‖ < p.1.re}
  /-- Positivity of the real part `Re M_approx(u, z) > 0` on the Lee–Yang domain (Ising case
  proved in Lemma 2.2(i); `φ⁴_{2,3}` via Griffiths–Simon approximation). -/
  M_approx_re_pos : ∀ (n : ℕ) (hn : 1 ≤ n) (b : Fin n → TestFun) (j : ℕ)
      (u : ℂ) (z : Fin (n - 1) → ℂ),
    0 < u.re → (∑ k : Fin (n - 1), ‖z k‖) < u.re →
    0 < (M_approx n hn b j u z).re
  /-- Uniform real-axis magnetization bound `‖M_approx(u₁, 0)‖ ≤ C₂(u₁)` independent of
  volume/cutoff index `j` and test centers (`PartFour`, `PartEight`, `PartJ` Rem. 11.5,
  `GriffithsII`). -/
  M_approx_real_bound : ∀ (n : ℕ) (hn : 1 ≤ n) (u₁ : ℝ), 0 < u₁ →
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (b : Fin n → TestFun) (j : ℕ),
      ‖M_approx n hn b j (u₁ : ℂ) 0‖ ≤ C₂
  /-- Convergence of finite-volume cumulants `∂_{z_2}⋯∂_{z_n}|_{z=0} M_approx(u, z)` to
  `S_conn n hn b u` along every real `u > 0` (`PartFour`, `PartEight`, `PartJ` Rem. 11.5,
  `GRS`). -/
  M_approx_deriv_tendsto : ∀ (n : ℕ) (hn : 1 ≤ n) (b : Fin n → TestFun) (u : ℝ), 0 < u →
    Tendsto (fun j : ℕ => mixedPartialZero (M_approx n hn b j (u : ℂ)))
      atTop (nhds (S_conn n hn b u : ℂ))

/-- **Section 2.3 external inputs (`GHS`, `GriffithsSimon`, `PartFour`, `PartEight`, `PartJ`,
`PartK` Thm. 1.1, `PartM` Thm. 1.1, OS/Källén–Lehmann):**
Connects the fixed separated test pair `(Θf, τ_{(|n|, y)} f)` to `S_conn`, supplies GHS
monotonicity, exponential decay at any single real `u₀ > 0`, and the OS/Källén–Lehmann `P = 0`
spectral measure `σ_u` with strictly positive lightest-particle atom `σ_u({m(u)}) > 0`. -/
structure TimeSliceInputs (F : ModelFamily) (sw : LatticeSchwingerInputs F) (m : ℝ → ℝ) where
  /-- The translated separated test pair `(Θf / ‖f‖_∞, τ_{(|n|, y)} f / ‖f‖_∞)` for
  `n ∈ ℤ, y ∈ ℝ^d`. -/
  pairTest : ℤ → (Fin F.spatialDim → ℝ) → (Fin 2 → sw.TestFun)
  /-- Positive scaling factor `‖f‖_∞^2` relating `G_u(n, y)` to the unit-norm pair test. -/
  fNormSq : ℝ
  fNormSq_pos : 0 < fNormSq
  /-- Measurability of `y ↦ G_u(n, y)` for real `u > 0`. -/
  G_u_measurable : ∀ (u : ℝ), 0 < u → ∀ (n : ℤ),
    Measurable (fun y : Fin F.spatialDim → ℝ => fNormSq * sw.S_conn 2 (Nat.le_succ 1) (pairTest n y) u)
  /-- Griffiths–Hurst–Sherman inequality (`GHS`, `GriffithsSimon`): `0 ≤ G_{u₂} ≤ G_{u₁}` for
  `0 < u₁ ≤ u₂`. -/
  G_u_ghs : ∀ (u₁ u₂ : ℝ), 0 < u₁ → u₁ ≤ u₂ → ∀ (n : ℤ) (y : Fin F.spatialDim → ℝ),
    0 ≤ fNormSq * sw.S_conn 2 (Nat.le_succ 1) (pairTest n y) u₂ ∧
    fNormSq * sw.S_conn 2 (Nat.le_succ 1) (pairTest n y) u₂ ≤
      fNormSq * sw.S_conn 2 (Nat.le_succ 1) (pairTest n y) u₁
  /-- Exponential decay of truncated pair correlations at any single real `u₀ > 0`
  (`PartFour`, `PartEight`, `PartJ`). -/
  G_u_decay : ∀ (u₀ : ℝ), 0 < u₀ →
    ∃ C₀ ν : ℝ, 0 < C₀ ∧ 0 < ν ∧ ∀ (n : ℤ) (y : Fin F.spatialDim → ℝ),
      fNormSq * sw.S_conn 2 (Nat.le_succ 1) (pairTest n y) u₀ ≤
        C₀ * Real.exp (-ν * ((|n| : ℝ) + ∑ i : Fin F.spatialDim, |y i|))
  /-- OS / Källén–Lehmann `P = 0` spectral measure `σ_u` of the centered one-test vector `Φ_u`. -/
  σ_u : ℝ → Measure ℝ
  σ_u_finite : ∀ (u : ℝ), 0 < u → IsFiniteMeasure (σ_u u)
  σ_u_support : ∀ (u : ℝ), 0 < u → σ_u u (Set.Iio (m u)) = 0
  /-- Spectral representation `k_u(n) = ∫_{[m(u), ∞)} e^{-|n| E} dσ_u(E)` (eq. `cmp:spec`). -/
  σ_u_repr : ∀ (u : ℝ), 0 < u → ∀ (n : ℤ),
    (∫ y : Fin F.spatialDim → ℝ,
      fNormSq * sw.S_conn 2 (Nat.le_succ 1) (pairTest n y) u) =
      ∫ E : ℝ, Real.exp (-(|n| : ℝ) * E) ∂(σ_u u)
  /-- Positivity of the lightest-particle atom `σ_u({m(u)}) > 0` (`PartK` Thm. 1.1 for (B)/(C),
  `PartM` Thm. 1.1 for (A)/(D)). -/
  σ_u_atom_pos : ∀ (u : ℝ), 0 < u → 0 < (σ_u u {m u}).toReal

/-- Truncated time-slice pair correlation `G_u(n, y)` for real `u > 0`. -/
def pairCorr {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (ts : TimeSliceInputs F sw m) (u : ℝ) (n : ℤ) (y : Fin F.spatialDim → ℝ) : ℝ :=
  ts.fNormSq * sw.S_conn 2 (Nat.le_succ 1) (ts.pairTest n y) u

/-- Integrated time-slice pair correlation `k_u(n) = ∫_{ℝ^d} G_u(n, y) dy` for real `u > 0`. -/
def timeSliceCorr {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (ts : TimeSliceInputs F sw m) (u : ℝ) (n : ℤ) : ℝ :=
  ∫ y : Fin F.spatialDim → ℝ, pairCorr ts u n y

/-- **Section 3.2 external inputs (`PartTwo` §§6.4, 6.7–6.8, 6.12, Lem. 3.1, Lem. 5.10(iii),
`PartFour` §3, `PartEight` §§6–9, `PartJ` Lem. 7.4):**
Supplies the physical Hilbert space `H_u`, the momentum-fiber rest space `FiberH`, the
translation-averaged localization operator `𝒯_ρ^{(u)}` and its momentum fibers `𝒯_ρ^{(u)}(P)`,
and the static multiscale tower estimates of `PartTwo` Lemmas 6.7, 6.8, 6.12 on any compact
interval `I = [u_-, u_+] ⊂ (0, ∞)` with `y < y' < 2 m(u_-)`. -/
structure TowerLocalizationInputs (F : ModelFamily) (m : ℝ → ℝ) where
  /-- Physical non-vacuum Hilbert space `ℋ^{(u)} ⊖ ℂΩ^{(u)}`. -/
  H_u : ℝ → Type
  [H_u_norm : ∀ u : ℝ, NormedAddCommGroup (H_u u)]
  [H_u_inner : ∀ u : ℝ, InnerProductSpace ℂ (H_u u)]
  [H_u_complete : ∀ u : ℝ, CompleteSpace (H_u u)]
  /-- Momentum-fiber rest Hilbert space `𝔥^{(u)}`. -/
  FiberH : ℝ → Type
  [FiberH_norm : ∀ u : ℝ, NormedAddCommGroup (FiberH u)]
  [FiberH_inner : ∀ u : ℝ, InnerProductSpace ℂ (FiberH u)]
  [FiberH_complete : ∀ u : ℝ, CompleteSpace (FiberH u)]
  /-- Spectral subspace predicate `H^{(u)} ≤ y` on `H_u u`. -/
  inEnergySubspace : (u : ℝ) → ℝ → Set (H_u u)
  /-- Spectral subspace predicate `M^{(u)} ≤ s` on `FiberH u`. -/
  inMassSubspace : (u : ℝ) → ℝ → Set (FiberH u)
  /-- `inMassSubspace u s` is a complex linear subspace (closed under linear combinations). -/
  inMassSubspace_span : ∀ (u s : ℝ) (φ₁ φ₂ : FiberH u) (α β : ℂ),
    φ₁ ∈ inMassSubspace u s → φ₂ ∈ inMassSubspace u s →
    α • φ₁ + β • φ₂ ∈ inMassSubspace u s
  /-- Monotonicity of spectral subspaces `M^{(u)} ≤ s₁ ⊆ M^{(u)} ≤ s₂` for `s₁ ≤ s₂`. -/
  inMassSubspace_mono : ∀ (u s₁ s₂ : ℝ), s₁ ≤ s₂ →
    inMassSubspace u s₁ ⊆ inMassSubspace u s₂
  /-- Translation-averaged localization operator `𝒯_ρ^{(u)}` on `H_u u`. -/
  T_rho : (u : ℝ) → ℝ → (H_u u →L[ℂ] H_u u)
  /-- Momentum fiber `𝒯_ρ^{(u)}(P)` on `FiberH u`. -/
  T_rho_fiber : (u : ℝ) → ℝ → (Fin F.spatialDim → ℝ) → (FiberH u →L[ℂ] FiberH u)
  /-- Nonnegativity of `𝒯_ρ^{(u)}` as an operator quadratic form. -/
  T_rho_nonneg : ∀ (u ρ : ℝ), 0 < u → 1 ≤ ρ → ∀ (v : H_u u),
    0 ≤ (@inner ℂ _ _ v (T_rho u ρ v)).re
  /-- Static multiscale tower bounds on a compact interval `I = [u_-, u_+] ⊂ (0, ∞)` for energy
  thresholds `y < y' < 2 m(u_-)`. The operator-norm bound `C_T` depends on the chosen scale
  `L_star` (hence on `ρ = C' * L_star + 2`). -/
  tower_bounds : ∀ {u_min u_max y y' : ℝ},
    0 < u_min → u_min ≤ u_max → m u_min < y → y < y' → y' < 2 * m u_min →
    ∃ (L₀ C_a C_i C_b C_c C' : ℝ),
      1 ≤ L₀ ∧ 0 < C_a ∧ 0 < C_i ∧ 0 < C_b ∧ 0 < C_c ∧ 0 < C' ∧
      (∀ (L_star : ℝ), L₀ ≤ L_star →
        let ρ := C' * L_star + 2
        ∃ C_T : ℝ, 0 < C_T ∧
        ∀ (u : ℝ), u ∈ Set.Icc u_min u_max →
          ‖T_rho u ρ‖ ≤ C_T ∧
          ∀ (v : H_u u), ‖v‖ = 1 → v ∈ inEnergySubspace u y →
          ∀ (η : ℝ), 0 < η → η < 1 / 4 →
          ∃ (v' : H_u u) (normW1sq normW2 : ℝ),
            ‖v'‖ = 1 ∧ ‖v - v'‖ ≤ 3 * η ∧
            0 ≤ normW1sq ∧ 0 ≤ normW2 ∧
            normW2 ≤ C_a * L_star ^ (-(1 / 2 : ℝ)) ∧
            |normW1sq + normW2 ^ 2 - 1| ≤ C_i * L_star ^ (-(1 / 2 : ℝ)) ∧
            normW1sq ≤ C_c * Real.sqrt (@inner ℂ _ _ v' (T_rho u ρ v')).re +
              C_b * L_star ^ (-(1 / 2 : ℝ)))
  /-- Wavepacket localization identity (`PartTwo` Lemma 6.2 norm continuity of `P ↦ 𝒯_ρ^{(u)}(P)`):
  for strict `√(s_+² + |P₀|²) < y` and unit `ψ ∈ FiberH u` with `M^{(u)} ≤ s_+`, there exist unit
  wavepackets `v_n ∈ inEnergySubspace u y` whose `𝒯_ρ^{(u)}`-expectations converge to
  `⟨ψ, 𝒯_ρ^{(u)}(P₀) ψ⟩`. -/
  wavepacket_limit : ∀ {u ρ s_plus y : ℝ} {P₀ : Fin F.spatialDim → ℝ}
      {ψ : FiberH u},
    0 < u → 1 ≤ ρ → 0 < s_plus →
    Real.sqrt (s_plus ^ 2 + ∑ i : Fin F.spatialDim, (P₀ i) ^ 2) < y →
    ‖ψ‖ = 1 → ψ ∈ inMassSubspace u s_plus →
    ∃ v : ℕ → H_u u,
      (∀ k : ℕ, ‖v k‖ = 1 ∧ v k ∈ inEnergySubspace u y) ∧
      Tendsto (fun k : ℕ => (@inner ℂ _ _ (v k) (T_rho u ρ (v k))).re)
        atTop (nhds (@inner ℂ _ _ ψ (T_rho_fiber u ρ P₀ ψ)).re)

attribute [instance] TowerLocalizationInputs.H_u_norm
attribute [instance] TowerLocalizationInputs.H_u_inner
attribute [instance] TowerLocalizationInputs.H_u_complete
attribute [instance] TowerLocalizationInputs.FiberH_norm
attribute [instance] TowerLocalizationInputs.FiberH_inner
attribute [instance] TowerLocalizationInputs.FiberH_complete

/-- **Section 3.3 external inputs (`PartTwo` Lem. 4.1, `PartFour` Cor. 2.11 & Thm. 9.1, `PartEight`
Props. 3.1, 3.6, 3.7, Lem. 11.1, `PartJ` Prop. 7.3 & Lem. 7.4, `FKG`, `Griffiths`, `GriffithsII`):**
Abstracts the finite-scale probability spaces `(Ω_R, ℙ_R^{(u)})`, conditional densities, uniform
pinned/good-bad-pin mixing bounds, finite readings at `u₀`, unpinned mixing sandwich for
interior-tilted laws, and FKG/Griffiths/Prop. 7.3(ii) exponential-moment derivative bounds used
to prove all five steps of Lemma 3.3 (`gap:hs`). -/
structure HilbertSchmidtInputs (F : ModelFamily) (u₀ : ℝ) (ρ_ball : ℝ) where
  /-- Uniform density upper bound `M₀ > 0` (`PartTwo`, `PartFour`, `PartEight` Prop. 3.1(i), `PartJ`). -/
  M₀ : ℝ
  M₀_pos : 0 < M₀
  /-- Compact interval `[u_min, u_max]` containing `u₀` in its interior. -/
  u_min : ℝ
  u_max : ℝ
  hu_min : 0 < u_min
  hu₀_mem : u_min < u₀ ∧ u₀ < u_max
  /-- Scale-`R` probability space `(Ω_R, μ_R)` at base parameter `u₀`. -/
  Ω : ℕ → Type
  [mΩ : ∀ R : ℕ, MeasurableSpace (Ω R)]
  μ₀ : (R : ℕ) → Measure (Ω R)
  [μ₀_prob : ∀ R : ℕ, IsProbabilityMeasure (μ₀ R)]
  /-- Local box Radon–Nikodym density `ρ_{K₀(r), R}(u)` on `Ω_R` with respect to `ℙ_R^{(u₀)}`,
  indexed by the cutoff radius `r : ℕ` (determining `B' = B(0, ρ + r)` and `K₀(r)`). -/
  ρ_loc : (r : ℕ) → (R : ℕ) → ℝ → Ω R → ℝ
  ρ_loc_meas : ∀ (r R : ℕ) (u : ℝ), Measurable (ρ_loc r R u)
  ρ_loc_nonneg : ∀ (r R : ℕ) (u : ℝ) (ω : Ω R), 0 ≤ ρ_loc r R u ω
  ρ_loc_at_u₀ : ∀ (r R : ℕ) (ω : Ω R), ρ_loc r R u₀ ω = 1
  /-- Interior-tilted infinite-volume law inputs: for each cutoff radius `r` and every `η > 0`,
  a large box observable `X_Λ` whose tilted density `e^{(u-u₀) X_Λ} / Z_{Λ,R}(u)` sandwiches
  `ρ_loc r` within `[e^{-η}, e^η]`, with uniform exponential-moment bound `∫ e^{t X_Λ} dμ₀ ≤ C_exp`
  for `|t| ≤ u₀ / 2`. -/
  tilt_sandwich : ∀ (r : ℕ) (η : ℝ), 0 < η →
    ∃ (R₀ : ℕ) (C_exp : ℝ) (X : (R : ℕ) → Ω R → ℝ),
      0 < C_exp ∧
      (∀ (R : ℕ), Measurable (X R)) ∧
      (∀ (R : ℕ), R₀ ≤ R → ∀ (t : ℝ), |t| ≤ u₀ / 2 →
        Integrable (fun ω => Real.exp (t * X R ω)) (μ₀ R) ∧
        (∫ ω, Real.exp (t * X R ω) ∂(μ₀ R)) ≤ C_exp) ∧
      (∀ (R : ℕ), R₀ ≤ R → ∀ (u : ℝ), u ∈ Set.Icc u_min u_max →
        let Z := ∫ ω, Real.exp ((u - u₀) * X R ω) ∂(μ₀ R)
        ∀ (ω : Ω R),
          Real.exp (-η) * (Real.exp ((u - u₀) * X R ω) / Z) ≤ ρ_loc r R u ω ∧
          ρ_loc r R u ω ≤ Real.exp η * (Real.exp ((u - u₀) * X R ω) / Z))
  /-- Marginal Radon–Nikodym densities `ρ_B`, `ρ_{B'(r)}`, `ρ_{B, B'(r)}` and joint density
  `ϱ_{B, B'(r), R}^{(u)} ∈ [0, M₀]`, indexed by the cutoff radius `r : ℕ`. -/
  ρ_B : (r : ℕ) → (R : ℕ) → ℝ → Ω R → ℝ
  ρ_B' : (r : ℕ) → (R : ℕ) → ℝ → Ω R → ℝ
  ρ_BB' : (r : ℕ) → (R : ℕ) → ℝ → Ω R → ℝ
  ϱ_joint : (r : ℕ) → (R : ℕ) → ℝ → Ω R → ℝ
  ρ_B_meas : ∀ (r R : ℕ) (u : ℝ), Measurable (ρ_B r R u)
  ρ_B'_meas : ∀ (r R : ℕ) (u : ℝ), Measurable (ρ_B' r R u)
  ρ_BB'_meas : ∀ (r R : ℕ) (u : ℝ), Measurable (ρ_BB' r R u)
  ϱ_joint_meas : ∀ (r R : ℕ) (u : ℝ), Measurable (ϱ_joint r R u)
  ρ_B_nonneg : ∀ (r R : ℕ) (u : ℝ) (ω : Ω R), 0 ≤ ρ_B r R u ω
  ρ_B'_nonneg : ∀ (r R : ℕ) (u : ℝ) (ω : Ω R), 0 ≤ ρ_B' r R u ω
  ρ_BB'_nonneg : ∀ (r R : ℕ) (u : ℝ) (ω : Ω R), 0 ≤ ρ_BB' r R u ω
  ρ_B_at_u₀ : ∀ (r R : ℕ) (ω : Ω R), ρ_B r R u₀ ω = 1
  ρ_B'_at_u₀ : ∀ (r R : ℕ) (ω : Ω R), ρ_B' r R u₀ ω = 1
  ρ_BB'_at_u₀ : ∀ (r R : ℕ) (ω : Ω R), ρ_BB' r R u₀ ω = 1
  ϱ_joint_bounds : ∀ (r R : ℕ) (u : ℝ) (ω : Ω R), 0 ≤ ϱ_joint r R u ω ∧ ϱ_joint r R u ω ≤ M₀
  /-- Exact Bayes ratio `ϱ^{(u)} = ϱ^{(u₀)} * ρ_{B, B'} / (ρ_B * ρ_{B'})` where denominators are
  positive. -/
  ϱ_bayes : ∀ (r R : ℕ) (u : ℝ) (ω : Ω R),
    0 < ρ_B r R u ω → 0 < ρ_B' r R u ω →
    ϱ_joint r R u ω = ϱ_joint r R u₀ ω * (ρ_BB' r R u ω / (ρ_B r R u ω * ρ_B' r R u ω))
  /-- Contraction of conditional expectation in `L^2`: marginal densities are square-integrable
  whenever `ρ_loc r` is, and are at least as close to `1` in `L^2` as `ρ_loc r`. -/
  marginal_L2_integrable : ∀ (r R : ℕ) (u : ℝ),
    Integrable (fun ω => (ρ_loc r R u ω - 1) ^ 2) (μ₀ R) →
    Integrable (fun ω => (ρ_B r R u ω - 1) ^ 2) (μ₀ R) ∧
    Integrable (fun ω => (ρ_B' r R u ω - 1) ^ 2) (μ₀ R) ∧
    Integrable (fun ω => (ρ_BB' r R u ω - 1) ^ 2) (μ₀ R)
  marginal_L2_le : ∀ (r R : ℕ) (u : ℝ),
    (∫ ω, (ρ_B r R u ω - 1) ^ 2 ∂(μ₀ R)) ≤ (∫ ω, (ρ_loc r R u ω - 1) ^ 2 ∂(μ₀ R)) ∧
    (∫ ω, (ρ_B' r R u ω - 1) ^ 2 ∂(μ₀ R)) ≤ (∫ ω, (ρ_loc r R u ω - 1) ^ 2 ∂(μ₀ R)) ∧
    (∫ ω, (ρ_BB' r R u ω - 1) ^ 2 ∂(μ₀ R)) ≤ (∫ ω, (ρ_loc r R u ω - 1) ^ 2 ∂(μ₀ R))
  /-- Hilbert–Schmidt squared norms `‖K_R^{(u)}‖_{HS}^2` (independent of cutoff `r`),
  `‖E_{B'(r)} K_R^{(u)}‖_{HS}^2`, and tail `‖(1 - E_{B'(r)}) K_R^{(u)}‖_{HS}^2`. -/
  hsNormSq_K : (R : ℕ) → ℝ → ℝ
  hsNormSq_EB'K : (r : ℕ) → (R : ℕ) → ℝ → ℝ
  hsNormSq_tailK : (r : ℕ) → (R : ℕ) → ℝ → ℝ
  /-- Exact orthogonal Pythagorean decomposition and trace identity for `E_{B'(r)} K_R^{(u)}`. -/
  hs_pythagoras : ∀ (r R : ℕ) (u : ℝ),
    hsNormSq_K R u = hsNormSq_EB'K r R u + hsNormSq_tailK r R u
  hs_EB'_trace : ∀ (r R : ℕ) (u : ℝ),
    hsNormSq_EB'K r R u = ∫ ω, ϱ_joint r R u ω * ρ_BB' r R u ω ∂(μ₀ R)
  /-- Uniform HS tail bound (Step 1): for every `δ > 0` there exist a cutoff radius `r` and
  threshold `R₁` such that `0 ≤ hsNormSq_tailK r R u ≤ δ²` for all `R ≥ R₁` and `u ∈ I`. -/
  hs_tail_bound : ∀ (δ : ℝ), 0 < δ →
    ∃ (r R₁ : ℕ), ∀ (R : ℕ), R₁ ≤ R → ∀ (u : ℝ), u ∈ Set.Icc u_min u_max →
      0 ≤ hsNormSq_tailK r R u ∧ hsNormSq_tailK r R u ≤ δ ^ 2
  /-- Finite readings at `u₀` (Step 2) at the chosen cutoff radius `r` and tolerance `δ > 0`:
  supplies `N ≥ 1`, bounded local observables `Y_a`, conditional expectations `X_{u, a}` with
  Bayes `L¹` bound, Gram matrices `G_{ab, R}^{(u)}`, and operator-norm factoring bound at `u₀`. -/
  finite_reading : ∀ (r : ℕ) (δ : ℝ), 0 < δ →
    ∃ (N : ℕ) (M_bd : ℝ)
      (X_val : (R : ℕ) → ℝ → Fin N → Ω R → ℝ)
      (Y_val : (R : ℕ) → Fin N → Ω R → ℝ)
      (G_mat : (R : ℕ) → ℝ → Fin N → Fin N → ℝ),
      1 ≤ N ∧ 0 < M_bd ∧
      (∀ (R : ℕ) (u : ℝ) (a : Fin N) (ω : Ω R),
        |Y_val R a ω| ≤ M_bd ∧ |X_val R u a ω| ≤ M_bd) ∧
      (∀ (R : ℕ) (u : ℝ) (a : Fin N),
        Measurable (Y_val R a) ∧ Measurable (X_val R u a)) ∧
      (∀ (R : ℕ) (u : ℝ) (a : Fin N),
        (∫ ω, ρ_B r R u ω * |X_val R u a ω - X_val R u₀ a ω| ∂(μ₀ R)) ≤
          2 * M_bd * (∫ ω, |ρ_loc r R u ω - 1| ∂(μ₀ R))) ∧
      (∀ (a b : Fin N), ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
        ∀ (R : ℕ) (u : ℝ),
          |G_mat R u a b - (if a = b then 1 else 0)| ≤
            M_bd ^ 2 * (∫ ω, |ρ_loc r R u ω - 1| ∂(μ₀ R)) + err R) ∧
      (∀ (R : ℕ) (u : ℝ),
        0 ≤ hsNormSq_K R u
          - 2 * ∑ a : Fin N, (∫ ω, ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(μ₀ R))
          + ∑ a : Fin N, ∑ b : Fin N,
              G_mat R u a b * (∫ ω, ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(μ₀ R))) ∧
      (∀ (ε_fac : ℝ), 0 < ε_fac →
        ∃ R₂ : ℕ, ∀ (R : ℕ), R₂ ≤ R →
          hsNormSq_K R u₀
            - 2 * ∑ a : Fin N, (∫ ω, ρ_B r R u₀ ω * (X_val R u₀ a ω) ^ 2 ∂(μ₀ R))
            + ∑ a : Fin N, ∑ b : Fin N,
                G_mat R u₀ a b * (∫ ω, ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω) ∂(μ₀ R)) ≤
            ((Real.sqrt M₀ + 1) * δ) ^ 2 + ε_fac)

attribute [instance] HilbertSchmidtInputs.mΩ
attribute [instance] HilbertSchmidtInputs.μ₀_prob

/-- **Section 3.1 external inputs (`PartTwo` Lems. 6.1–6.2, `PartFour`, `PartEight`, `PartJ`,
`PartK` Thm. 1.1, `PartM` Thm. 1.1):**
Supplies the mass spectrum `massSpectrum u`, its discrete-below-`2m` property, simplicity of
`m(u₀)` at `u₀`, the Gevrey-filtered fiber vectors `v_a^{(u)}(P)` and remainder trace
`trQ(P)` with equicontinuity (`PartTwo` Lems. 6.1–6.2) and Fourier-Euclidean pairing. -/
structure SpectralGapInputs (F : ModelFamily) (sw : LatticeSchwingerInputs F)
    (m : ℝ → ℝ) (ts : TimeSliceInputs F sw m) (tl : TowerLocalizationInputs F m) where
  /-- Mass spectrum `σ(M^{(u)}|_{ℋ^{(u)} ⊖ ℂΩ^{(u)}})` for real `u > 0`. -/
  massSpectrum : ℝ → Set ℝ
  /-- `m(u)` is the bottom (minimum) of `massSpectrum u` for every `u > 0`. -/
  massSpectrum_bottom : ∀ (u : ℝ), 0 < u → m u ∈ massSpectrum u ∧ ∀ s ∈ massSpectrum u, m u ≤ s
  /-- Spectral measure `σ_u` is supported inside `massSpectrum u`. -/
  massSpectrum_gap_to_σ : ∀ (u κ : ℝ), 0 < u → 0 < κ →
    Disjoint (massSpectrum u) (Set.Ioo (m u) (m u + 3 * κ)) →
    ts.σ_u u (Set.Ioo (m u) (m u + 3 * κ)) = 0
  /-- Discreteness below `2 m(u)` (`PartFour`, `PartEight`, `PartJ`): if `massSpectrum u` has a
  point in `(m u, s)` with `s < 2 m(u)`, then `FiberH u` contains two orthonormal vectors in
  `inMassSubspace u s`. -/
  discrete_below_2m : ∀ {u s : ℝ}, 0 < u → m u < s → s < 2 * m u →
    (massSpectrum u ∩ Set.Ioo (m u) s).Nonempty →
    ∃ φ₁ φ₂ : tl.FiberH u,
      ‖φ₁‖ = 1 ∧ ‖φ₂‖ = 1 ∧ @inner ℂ _ _ φ₁ φ₂ = 0 ∧
      φ₁ ∈ tl.inMassSubspace u s ∧ φ₂ ∈ tl.inMassSubspace u s
  /-- Uniqueness of the lightest particle at `u₀` (`PartK` Thm. 1.1, `PartM` Thm. 1.1):
  there is a local spectral gap `m_sharp u₀ > m(u₀)` above `m(u₀)` at `u₀` itself. -/
  m_sharp : ℝ → ℝ
  m_sharp_gt : ∀ (u₀ : ℝ), 0 < u₀ → m u₀ < m_sharp u₀
  /-- Hilbert–Schmidt approximation inputs at each `u₀ > 0` and ball radius `ρ ≥ 1`. -/
  hsInputs : ∀ (u₀ ρ : ℝ), 0 < u₀ → 1 ≤ ρ → HilbertSchmidtInputs F u₀ ρ
  /-- Momentum-fiber Gram matrix & remainder data for a contradicting sequence `u_seq → u₀` with
  orthonormal vectors `φ₁ j, φ₂ j ∈ inMassSubspace (u_seq j) (s_seq j)` (`s_seq → m u₀`) and
  small momentum ball `√((m u₀ + η/4)² + δ₀²) < m u₀ + η/2 < m_sharp u₀`, given Lemma 3.3's
  Hilbert–Schmidt approximation at tolerance `ε > 0`. The finite rank `N ≥ 1` is produced
  existentially by the decomposition (not universally quantified). -/
  fiber_gram_data : ∀ (u₀ ρ δ₀ η : ℝ) (hu₀ : 0 < u₀) (hρ : 1 ≤ ρ),
    0 < δ₀ → 0 < η → m u₀ + η < m_sharp u₀ →
    Real.sqrt ((m u₀ + η / 4) ^ 2 + δ₀ ^ 2) < m u₀ + η / 2 →
    ∀ (u_seq s_seq : ℕ → ℝ),
    Tendsto u_seq atTop (nhds u₀) →
    Tendsto s_seq atTop (nhds (m u₀)) →
    (∀ j : ℕ, 0 < u_seq j) →
    ∀ (c_loc : ℝ), 0 < c_loc →
    ∀ (φ₁ φ₂ : ∀ j : ℕ, tl.FiberH (u_seq j)),
    (∀ j : ℕ, ‖φ₁ j‖ = 1 ∧ ‖φ₂ j‖ = 1 ∧ @inner ℂ _ _ (φ₁ j) (φ₂ j) = 0 ∧
      φ₁ j ∈ tl.inMassSubspace (u_seq j) (s_seq j) ∧
      φ₂ j ∈ tl.inMassSubspace (u_seq j) (s_seq j)) →
    (∀ j : ℕ, ∀ P : Fin F.spatialDim → ℝ, (∑ i, (P i) ^ 2) ≤ δ₀ ^ 2 →
      ∀ ψ : tl.FiberH (u_seq j),
        (∃ α β : ℂ, ψ = α • φ₁ j + β • φ₂ j) → ‖ψ‖ = 1 →
        c_loc ≤ (@inner ℂ _ _ ψ (tl.T_rho_fiber (u_seq j) ρ P ψ)).re) →
    ∃ C_star : ℝ, 0 < C_star ∧
    ∀ (ε : ℝ), 0 < ε →
      (∃ (r N_hs : ℕ) (M_bd : ℝ)
        (X_val : (R : ℕ) → ℝ → Fin N_hs → (hsInputs u₀ ρ hu₀ hρ).Ω R → ℝ)
        (G_mat : (R : ℕ) → ℝ → Fin N_hs → Fin N_hs → ℝ)
        (δ_u : ℝ) (R_u : ℕ),
        1 ≤ N_hs ∧ 0 < M_bd ∧ 0 < δ_u ∧
        (∀ R u a ω, |X_val R u a ω| ≤ M_bd) ∧
        ∀ u ∈ Set.Icc (u₀ - δ_u) (u₀ + δ_u), ∀ R : ℕ, R_u ≤ R →
          let hs := hsInputs u₀ ρ hu₀ hρ
          let rem := hs.hsNormSq_K R u
            - 2 * ∑ a : Fin N_hs, (∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R))
            + ∑ a : Fin N_hs, ∑ b : Fin N_hs,
                G_mat R u a b * (∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R))
          0 ≤ rem ∧ rem ≤ ε ^ 2) →
    ∃ (N : ℕ)
      (v_fib : ∀ (u : ℝ), Fin N → (Fin F.spatialDim → ℝ) → tl.FiberH u)
      (trQ : ℕ → (Fin F.spatialDim → ℝ) → ℝ)
      (M_eq : ℝ)
      (eucCorr : ℝ → ℕ → Fin N → Fin N → (Fin F.spatialDim → ℝ) → ℂ)
      (chiSq : ℝ → ℝ),
      1 ≤ N ∧ 0 < M_eq ∧
      -- Remainder trace is nonnegative, measurable, integrable on `B_{δ₀}`, and satisfies the SVD/Tonelli integral bound
      (∀ j : ℕ, Measurable (trQ j)) ∧
      (∀ j : ℕ, ∀ P : Fin F.spatialDim → ℝ, 0 ≤ trQ j P) ∧
      (∀ j : ℕ, Integrable (trQ j) (volume.restrict {P : Fin F.spatialDim → ℝ | (∑ i, (P i) ^ 2) ≤ δ₀ ^ 2})) ∧
      (∀ᶠ j : ℕ in atTop,
        (∫ P in {P : Fin F.spatialDim → ℝ | (∑ i, (P i) ^ 2) ≤ δ₀ ^ 2}, trQ j P) ≤
          2 * (2 * Real.pi) ^ F.spatialDim * ε ^ 2) ∧
      -- Fiber operator inequality on the 2D subspace W_j
      (∀ᶠ j : ℕ in atTop, ∀ P : Fin F.spatialDim → ℝ, (∑ i, (P i) ^ 2) ≤ δ₀ ^ 2 →
        ∀ ψ : tl.FiberH (u_seq j),
          (∃ α β : ℂ, ψ = α • φ₁ j + β • φ₂ j) → ‖ψ‖ = 1 →
          (@inner ℂ _ _ ψ (tl.T_rho_fiber (u_seq j) ρ P ψ)).re ≤
            4 * (2 * Real.pi) ^ F.spatialDim *
              (∑ a : Fin N, ‖@inner ℂ _ _ ψ (v_fib (u_seq j) a P)‖ ^ 2) +
            2 * C_star ^ 2 * trQ j P) ∧
      -- Rank-1 constraint at `u₀` (uniqueness of the lightest particle at `u₀`: `PartK`/`PartM`)
      (∀ P : Fin F.spatialDim → ℝ, (∑ i, (P i) ^ 2) ≤ δ₀ ^ 2 →
        ∃ (e₀ : tl.FiberH u₀) (coeff : Fin N → ℂ),
          ∀ a : Fin N, v_fib u₀ a P = coeff a • e₀) ∧
      -- Uniform boundedness & Hölder-1/2 equicontinuity of Gram matrices (`PartTwo` Lems. 6.1–6.2)
      ((∀ u : ℝ, ∀ P : Fin F.spatialDim → ℝ, ∀ a b : Fin N,
          ‖@inner ℂ _ _ (v_fib u a P) (v_fib u b P)‖ ≤ M_eq) ∧
        (∀ R_ball : ℝ, 0 < R_ball → ∃ L_eq : ℝ, 0 < L_eq ∧
          ∀ u : ℝ, ∀ P Q : Fin F.spatialDim → ℝ,
            (∑ i, (P i) ^ 2) ≤ R_ball ^ 2 → (∑ i, (Q i) ^ 2) ≤ R_ball ^ 2 →
            ∀ a b : Fin N,
              ‖@inner ℂ _ _ (v_fib u a P) (v_fib u b P) -
                @inner ℂ _ _ (v_fib u a Q) (v_fib u b Q)‖ ≤
                L_eq * Real.sqrt (Real.sqrt (∑ i, (P i - Q i) ^ 2))) ∧
        -- Continuous cutoff `s ↦ |χ̃(-log s)|²` vanishing at `s = 0` and `s = 1`
        ContinuousOn chiSq (Set.Icc 0 1) ∧ chiSq 0 = 0 ∧ chiSq 1 = 0 ∧
        -- Euclidean correlation measurability & convergence at each integer time `k ≥ 1`
        (∀ (u : ℝ) (k : ℕ), 1 ≤ k → ∀ (a b : Fin N),
          Measurable (fun x : Fin F.spatialDim → ℝ => eucCorr u k a b x)) ∧
        (∀ (k : ℕ), 1 ≤ k → ∀ (a b : Fin N) (x : Fin F.spatialDim → ℝ),
          Tendsto (fun j : ℕ => eucCorr (u_seq j) k a b x) atTop (nhds (eucCorr u₀ k a b x))) ∧
        (∀ (K_supp : Set (Fin F.spatialDim → ℝ)), IsCompact K_supp →
          ∀ (k : ℕ), 1 ≤ k → ∀ (a b : Fin N),
            ∃ B : ℝ, ∀ (j : ℕ), ∀ x ∈ K_supp, ‖eucCorr (u_seq j) k a b x‖ ≤ B) ∧
        -- Spectral pairing with polynomial approximation `p(s) = ∑_{k=1}^M c_k s^k` on `[0, 1]`
        (∀ (ψ : (Fin F.spatialDim → ℝ) → ℂ) (ψ_hat : (Fin F.spatialDim → ℝ) → ℂ)
            (K_supp : Set (Fin F.spatialDim → ℝ)),
          IsCompact K_supp → Continuous ψ → Continuous ψ_hat →
          (∀ x : Fin F.spatialDim → ℝ, x ∉ K_supp → ψ_hat x = 0) →
          Integrable ψ volume →
          (∀ P : Fin F.spatialDim → ℝ,
            ψ P = ∫ x : Fin F.spatialDim → ℝ,
              Complex.exp (Complex.I * ((∑ i, P i * x i : ℝ) : ℂ)) * ψ_hat x) →
          ∀ (M_deg : ℕ) (coeffs : Fin M_deg → ℝ) (ζ : ℝ), 0 ≤ ζ →
            (∀ s ∈ Set.Icc (0 : ℝ) 1,
              |chiSq s - ∑ k : Fin M_deg, coeffs k * s ^ (k.1 + 1)| ≤ ζ) →
            ∀ (u : ℝ), 0 < u → ∀ (a b : Fin N),
              ‖(∫ P : Fin F.spatialDim → ℝ,
                  ψ P * @inner ℂ _ _ (v_fib u a P) (v_fib u b P)) -
                ∑ k : Fin M_deg, (coeffs k : ℂ) *
                  (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr u (k.1 + 1) a b x)‖ ≤
                ζ * M_eq * (∫ x : Fin F.spatialDim → ℝ, ‖ψ_hat x‖)))

/-- **External-input bundle for a continuum QFT family `F` (all four families (A)–(D)).**
Packages the published/companion continuum-limit results together with the abstract operator,
measure-theoretic, and spectral-fiber interfaces used by Sections 2–4. -/
structure ContinuumQFTInputs (F : ModelFamily) where
  /-- Lightest particle mass `m(u)` for `u ∈ ℝ`. -/
  m : ℝ → ℝ
  /-- Strictly positive mass gap `m(u) > 0` for `u > 0` (`PartFour`, `PartEight`, `PartJ`). -/
  m_pos : ∀ u : ℝ, 0 < u → 0 < m u
  /-- Global `ℤ₂` spin-flip symmetry `m(-u) = m(u)` (`σ ↦ -σ` or `φ ↦ -φ`). -/
  m_even : ∀ u : ℝ, m (-u) = m u
  /-- Section 2.2 lattice/cutoff Schwinger inputs. -/
  schwinger : LatticeSchwingerInputs F
  /-- Section 2.3 time-slice correlation & OS/Källén–Lehmann inputs. -/
  timeSlice : TimeSliceInputs F schwinger m
  /-- Section 3.2 static multiscale tower localization inputs. -/
  tower : TowerLocalizationInputs F m
  /-- Section 3.1/3.3 spectral gap & Hilbert–Schmidt inputs. -/
  spectral : SpectralGapInputs F schwinger m timeSlice tower

/-- **Section 4.3 external inputs for Family (A) (2D planar Ising scaling limits, `PartFour` +
Griffiths II):** exact lattice-spacing rescaling identity `m_{2D}(c, u) = u^{8/15} m_{2D}(c u^{-8/15}, 1)`
and uniform mass lower bound `m_{2D}(c', 1) ≥ ν₁ > 0` for `|c'| ≤ 1`. -/
structure PlanarIsingScalingInputs (c : ℝ) (m : ℝ → ℝ) where
  /-- Two-parameter mass gap `m_{2D}(c', u)` agreeing with `m(u)` at `c' = c`. -/
  m2D : ℝ → ℝ → ℝ
  m2D_eq : ∀ u : ℝ, 0 < u → m2D c u = m u
  /-- Exact lattice rescaling identity `m_{2D}(c', u) = u^{8/15} m_{2D}(c' u^{-8/15}, 1)`. -/
  scaling_id : ∀ (c' u : ℝ), 0 < u →
    m2D c' u = u ^ ((8 : ℝ) / 15) * m2D (c' * u ^ (-((8 : ℝ) / 15))) 1
  /-- Uniform lower bound `m_{2D}(c', 1) ≥ ν₁ > 0` for `|c'| ≤ 1` (`PartFour` Prop. 7.4,
  Lem. 7.5, Prop. 7.6, Thm. 7.7 + Griffiths II). -/
  unif_lower : ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ c' : ℝ, |c'| ≤ 1 → ν₁ ≤ m2D c' 1

/-- **Section 4.3 external inputs for Family (D) (3D Ising scaling limits, `PartEight`, `Goel211`,
`Ordered`, `Hot`, `Huang`, `DSS`):** critical normalization `S_{β_c}(r)`, regime normalization
`S(R)`, two-sided power-law ratio bounds (`1 < p ≤ p_+ < 3/2`), and the rescaled-unit
exponential-decay mass bound. -/
structure Ising3DScalingInputs (regime : Ising3DRegime) (m : ℝ → ℝ) where
  S_bc : ℕ → ℝ
  S_reg : ℕ → ℝ
  p : ℝ
  p_plus : ℝ
  c_star : ℝ
  C_star : ℝ
  c_S : ℝ
  C_S : ℝ
  hp_lo : 1 < p
  hp_le : p ≤ p_plus
  hp_hi : p_plus < (3 : ℝ) / 2
  hc_star : 0 < c_star
  hC_star : 0 < C_star
  hc_S : 0 < c_S
  hC_S : 0 < C_S
  S_bc_pos : ∀ r : ℕ, 1 ≤ r → 0 < S_bc r
  S_reg_pos : ∀ R : ℕ, 1 ≤ R → 0 < S_reg R
  /-- Two-sided critical ratio bound `c_* (r/R)^{3 - p/2} ≤ S_{β_c}(r) / S_{β_c}(R) ≤ C_* (r/R)^{3 - p_+/2}`
  (`PartEight` (2.1), `Huang`). -/
  ratio_bound : ∀ r R : ℕ, 1 ≤ r → r ≤ R →
    c_star * ((r : ℝ) / (R : ℝ)) ^ (3 - p / 2) ≤ S_bc r / S_bc R ∧
    S_bc r / S_bc R ≤ C_star * ((r : ℝ) / (R : ℝ)) ^ (3 - p_plus / 2)
  /-- Regime normalization comparability `c_S S_{β_c}(R) ≤ S(R) ≤ C_S S_{β_c}(R)` (`PartEight`,
  `Goel211` §2). -/
  S_comparable : ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    c_S * S_bc R ≤ S_reg R ∧ S_reg R ≤ C_S * S_bc R
  /-- Rescaled-unit decay bound (`PartEight` Thm. 2.4, `Ordered` Thm. 2.5, `Hot`, `Huang`
  Thm. 14.8 / Cor. 14.10 / (14.16), `DSS` Cor. 1.3): for any `c₀ ∈ (0, 1]` there exist
  `ν₁ > 0` and `u_thresh ≥ 1` such that whenever `u ≥ u_thresh` and a sequence `r(R) ∈ {1,…,R}`
  satisfies `r(R) → ∞`, `u * S_{β_c}(r(R)) / S(R) ∈ [c₀, 1]`, and `R / r(R) ≥ L` eventually,
  we have `m(u) ≥ ν₁ * L`. -/
  rescaled_mass_lower : ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 →
    ∃ (ν₁ u_thresh : ℝ), 0 < ν₁ ∧ 1 ≤ u_thresh ∧
      ∀ (u L : ℝ), u_thresh ≤ u → 0 < L →
        ∀ (r_seq : ℕ → ℕ),
          Tendsto (fun R : ℕ => (r_seq R : ℝ)) atTop atTop →
          (∀ᶠ R : ℕ in atTop,
            1 ≤ r_seq R ∧ r_seq R ≤ R ∧
            c₀ ≤ u * S_bc (r_seq R) / S_reg R ∧
            u * S_bc (r_seq R) / S_reg R ≤ 1 ∧
            L ≤ (R : ℝ) / (r_seq R : ℝ)) →
          ν₁ * L ≤ m u

/-- Large-field scaling inputs for Ising families (A) and (D) (trivial `PUnit` for non-Ising
families (B) and (C)). -/
def IsingGrowthInputs : (F : ModelFamily) → (ℝ → ℝ) → Type
  | .planarIsing c, m => PlanarIsingScalingInputs c m
  | .phi4Two _ _ _, _ => PUnit
  | .phi4Three _ _ _ _ _, _ => PUnit
  | .ising3D regime, m => Ising3DScalingInputs regime m

end ContinuumAnalyticMass

namespace ContinuumAnalyticMass.Paper

open Filter Set

/-- **Theorem 1.1 (`thm:main`):**
For every model family `F` among (A) planar 2D Ising scaling limits (`planarIsing c`),
(B) 2D `φ⁴` (`phi4Two lam hlam mu`), (C) above-critical 3D `φ⁴` (`phi4Three lam mu mu_c hlam hmu`),
and (D) 3D Ising scaling limits (`ising3D regime`), given the explicit external-input bundles
`qft : ContinuumQFTInputs F` and `ig : IsingGrowthInputs F qft.m` (zero custom Lean axioms),
the mass function `m = qft.m` is real-analytic and nondecreasing on `(0, ∞)`, even
(`m(-u) = m(u)`, directly from `qft.m_even`), and real-analytic and nonincreasing on `(-∞, 0)`.
Moreover, in the Ising families (A) and (D) (`F.isIsing = true`), `m(u) → ∞` as `|u| → ∞`, and
`m` is strictly increasing on `(0, ∞)` and strictly decreasing on `(-∞, 0)`. -/
theorem theorem_1_1 {F : ModelFamily}
    (qft : ContinuumQFTInputs F) (ig : IsingGrowthInputs F qft.m) :
    AnalyticOnNhd ℝ qft.m (Set.Ioi 0) ∧
    MonotoneOn qft.m (Set.Ioi 0) ∧
    (∀ u : ℝ, qft.m (-u) = qft.m u) ∧
    AnalyticOnNhd ℝ qft.m (Set.Iio 0) ∧
    AntitoneOn qft.m (Set.Iio 0) ∧
    (F.isIsing = true →
      Tendsto qft.m atTop atTop ∧
      StrictMonoOn qft.m (Set.Ioi 0) ∧
      Tendsto qft.m atBot atTop ∧
      StrictAntiOn qft.m (Set.Iio 0)) := by
  sorry

end ContinuumAnalyticMass.Paper
