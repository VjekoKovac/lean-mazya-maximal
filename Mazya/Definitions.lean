module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The maximal operators and the space in Theorem 1

The ambient `L2 n` consists of complex-valued functions on Euclidean space modulo
Lebesgue-a.e. equality. The inverse Fourier transform is Mathlib's integral with
phase `+2πi⟪ξ,x⟫`. All norms and suprema that may diverge take values in `ℝ≥0∞`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace Mazya

abbrev Domain (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev L2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Domain n))

/-- A smooth, nonincreasing cutoff with the two plateaux in the introduction. -/
structure IsCutoff (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  antitone : Antitone φ
  one : ∀ t ≤ 1, φ t = 1
  zero : ∀ t ≥ 2, φ t = 0

variable {n : ℕ}

/-- Multiplier of the low-frequency projection. -/
def lowSymbol (φ : ℝ → ℝ) (ξ : Domain n) : ℂ := φ ‖ξ‖

/-- Multiplier of the high-frequency projection with paper index `j = k + 1`. -/
def bandSymbol (φ : ℝ → ℝ) (k : ℕ) (ξ : Domain n) : ℂ :=
  ↑(φ (‖ξ‖ / 2 ^ (k + 1)) - φ (‖ξ‖ / 2 ^ k))

/-- Convolve a representative of an L² input with the inverse Fourier
transform of the indicated multiplier, in the paper's convolution convention. -/
def projection (symbol : Domain n → ℂ) (f : L2 n) (x : Domain n) : ℂ :=
  ∫ y, f (x - y) * (𝓕⁻ symbol) y

/-- The inhomogeneous Besov part of the norm from the introduction. -/
def besovNorm (φ : ℝ → ℝ) (f : L2 n) : ℝ≥0∞ :=
  eLpNorm (projection (lowSymbol φ) f) ∞ volume +
    ⨆ k : ℕ, eLpNorm (projection (bandSymbol φ k) f) ∞ volume

/-- The extended norm is finite exactly on the paper's space `B`. -/
def bNorm (φ : ℝ → ℝ) (f : L2 n) : ℝ≥0∞ := besovNorm φ f + ‖f‖ₑ

/-- The space in Theorem 1, as a subset of Lebesgue L². -/
def B (φ : ℝ → ℝ) : Set (L2 n) := {f | bNorm φ f < ⊤}

/-- Unit radial direction, regarded as a vector in complex Euclidean space.
At zero this gives the zero vector. -/
def direction (v : Domain n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => (↑(v i / ‖v‖) : ℂ)

/-- The centered signum average before taking the vector norm. -/
def diamondAverage (f : Domain n → ℂ) (x : Domain n) (r : ℝ) :
    EuclideanSpace ℂ (Fin n) :=
  ⨍ y in Metric.ball x r, f y • direction (y - x)

/-- The centered mean oscillation in the Fefferman–Stein sharp function. -/
def sharpAverage (f : Domain n → ℂ) (x : Domain n) (r : ℝ) : ℝ :=
  ⨍ y in Metric.ball x r, ‖f y - ⨍ z in Metric.ball x r, f z‖

/-- Maz'ya–Shaposhnikova maximal operator with all positive real radii. -/
def diamond (f : Domain n → ℂ) (x : Domain n) : ℝ≥0∞ :=
  ⨆ r : {s : ℝ // 0 < s}, ‖diamondAverage f x r‖ₑ

/-- Fefferman–Stein sharp maximal operator with all positive real radii. -/
def sharp (f : Domain n → ℂ) (x : Domain n) : ℝ≥0∞ :=
  ⨆ r : {s : ℝ // 0 < s}, ENNReal.ofReal (sharpAverage f x r)

/-- The extended-valued output is finite a.e. and equals the L² class `g`
there, via the usual inclusion of nonnegative real scalars in ℂ. -/
def Represents (g : L2 n) (v : Domain n → ℝ≥0∞) : Prop :=
  ∀ᵐ x ∂volume, v x ≠ ⊤ ∧ g x = ((v x).toReal : ℂ)

/-- Nonlinear operator boundedness on the concrete space: a single finite
constant controls a B-valued output for every B-valued input. -/
def BoundedOnB (φ : ℝ → ℝ) (T : (Domain n → ℂ) → Domain n → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f ∈ B φ, ∃ g ∈ B φ, Represents g (T f) ∧ bNorm φ g ≤ C * bNorm φ f

/-- Theorem 1 of V. Kovač, *A Banach space that distinguishes two maximal operators*. -/
def TheoremOne : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (φ : ℝ → ℝ), IsCutoff φ →
    BoundedOnB φ (@diamond n) ∧ ¬ BoundedOnB φ (@sharp n)

end Mazya
