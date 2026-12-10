import Mathlib

open scoped CStarAlgebra ComplexOrder MatrixOrder

abbrev QuantumCernyTarget.DensityState (d : ℕ) :=
  {ρ : CStarMatrix (Fin d) (Fin d) ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

structure QuantumCernyTarget.Channel (d : ℕ) where
  toCompletelyPositiveMap :
    CompletelyPositiveMap (CStarMatrix (Fin d) (Fin d) ℂ) (CStarMatrix (Fin d) (Fin d) ℂ)
  trace_preserving : ∀ ρ : CStarMatrix (Fin d) (Fin d) ℂ,
    Matrix.trace (toCompletelyPositiveMap ρ) = Matrix.trace ρ

noncomputable def QuantumCernyTarget.mapState {d : ℕ} (channel : QuantumCernyTarget.Channel d)
    (ρ : QuantumCernyTarget.DensityState d) : QuantumCernyTarget.DensityState d :=
  ⟨channel.toCompletelyPositiveMap ρ.1, map_nonneg channel.toCompletelyPositiveMap ρ.2.1,
    (channel.trace_preserving ρ.1).trans ρ.2.2⟩

/-- Apply the letters of a word from left to right. -/
noncomputable def QuantumCernyTarget.applyWord {d : ℕ} (A : Fin 2 → QuantumCernyTarget.Channel d) :
    List (Fin 2) → QuantumCernyTarget.DensityState d → QuantumCernyTarget.DensityState d
  | [], ρ => ρ
  | a :: u, ρ => QuantumCernyTarget.applyWord A u (QuantumCernyTarget.mapState (A a) ρ)

def QuantumCernyTarget.reachable {d : ℕ} (A : Fin 2 → QuantumCernyTarget.Channel d)
    (ρ₀ : QuantumCernyTarget.DensityState d) : Set (QuantumCernyTarget.DensityState d) :=
  Set.range fun u => QuantumCernyTarget.applyWord A u ρ₀

def QuantumCernyTarget.Synchronizing {d : ℕ} (A : Fin 2 → QuantumCernyTarget.Channel d)
    (ρ₀ : QuantumCernyTarget.DensityState d) (w : List (Fin 2)) : Prop :=
  ∃ ρ₁ : QuantumCernyTarget.DensityState d, ∀ ρ ∈ QuantumCernyTarget.reachable A ρ₀,
    QuantumCernyTarget.applyWord A w ρ = ρ₁

def QuantumCernyTarget.HasInstance (d : ℕ) (w : List (Fin 2)) : Prop :=
  ∃ (A : Fin 2 → QuantumCernyTarget.Channel d) (ρ₀ : QuantumCernyTarget.DensityState d),
    QuantumCernyTarget.Synchronizing A ρ₀ w ∧
    ∀ u : List (Fin 2), u.length ≤ w.length → u ≠ w →
      ¬ QuantumCernyTarget.Synchronizing A ρ₀ u

noncomputable def QuantumCernyTarget.qc (w : List (Fin 2)) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧ QuantumCernyTarget.HasInstance d w}

/-- The conjecture in Open problem 1 of arXiv:2609.40154v1. -/
def wishpool_target_prop : Prop :=
  QuantumCernyTarget.qc [0, 1, 1, 0, 1, 0, 0, 1] = 2
