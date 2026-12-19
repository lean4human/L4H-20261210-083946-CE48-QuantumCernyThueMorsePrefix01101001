-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.QuantumChannels.QuantumCernyThueMorseRefutation

open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState QuantumChannel)
open D5.S3.Quantum.QuantumChannels.QuantumCernyThueMorseRefutation
  (applyWord reachable Synchronizing HasInstance thueMorsePrefix result)

private def toUpstreamChannel {d : ℕ} (A : QuantumCernyTarget.Channel d) :
    QuantumChannel (Fin d) (Fin d) :=
  ⟨A.toCompletelyPositiveMap, A.trace_preserving⟩

private theorem applyWord_toUpstream {d : ℕ} (A : Fin 2 → QuantumCernyTarget.Channel d)
    (w : List (Fin 2)) (ρ : DensityState (Fin d)) :
    applyWord (fun a => toUpstreamChannel (A a)) w ρ =
      QuantumCernyTarget.applyWord A w ρ := by
  induction w generalizing ρ with
  | nil => rfl
  | cons a w ih =>
    change applyWord (fun b => toUpstreamChannel (A b)) w
        (QuantumCernyTarget.mapState (A a) ρ) =
      QuantumCernyTarget.applyWord A w (QuantumCernyTarget.mapState (A a) ρ)
    exact ih _

private theorem synchronizing_toUpstream {d : ℕ} (A : Fin 2 → QuantumCernyTarget.Channel d)
    (ρ₀ : DensityState (Fin d)) (w : List (Fin 2)) :
    Synchronizing (fun a => toUpstreamChannel (A a)) ρ₀ w ↔
      QuantumCernyTarget.Synchronizing A ρ₀ w := by
  have reach :
      reachable (fun a => toUpstreamChannel (A a)) ρ₀ =
        QuantumCernyTarget.reachable A ρ₀ := by
    unfold reachable QuantumCernyTarget.reachable
    exact congrArg Set.range (funext fun u => applyWord_toUpstream A u ρ₀)
  unfold Synchronizing QuantumCernyTarget.Synchronizing
  simp only [reach, applyWord_toUpstream]
  exact Iff.rfl

private theorem hasInstance_iff (d : ℕ) (w : List (Fin 2)) :
    QuantumCernyTarget.HasInstance d w ↔ HasInstance d w := by
  constructor
  · rintro ⟨A, ρ₀, hw, hshort⟩
    refine ⟨fun a => toUpstreamChannel (A a), ρ₀, (synchronizing_toUpstream A ρ₀ w).mpr hw, ?_⟩
    intro u hlen hne hu
    exact hshort u hlen hne ((synchronizing_toUpstream A ρ₀ u).mp hu)
  · rintro ⟨A, ρ₀, hw, hshort⟩
    let B : Fin 2 → QuantumCernyTarget.Channel d :=
      fun a => ⟨(A a).toCompletelyPositiveMap, (A a).trace_preserving⟩
    refine ⟨B, ρ₀, (synchronizing_toUpstream B ρ₀ w).mp hw, ?_⟩
    intro u hlen hne hu
    exact hshort u hlen hne ((synchronizing_toUpstream B ρ₀ u).mpr hu)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have dimensions :
      {d : ℕ | 1 ≤ d ∧ QuantumCernyTarget.HasInstance d thueMorsePrefix} =
        {d : ℕ | 1 ≤ d ∧ HasInstance d thueMorsePrefix} := by
    apply Set.ext
    intro d
    change (1 ≤ d ∧ QuantumCernyTarget.HasInstance d thueMorsePrefix) ↔
      (1 ≤ d ∧ HasInstance d thueMorsePrefix)
    rw [hasInstance_iff]
  apply result
  change sInf {d : ℕ | 1 ≤ d ∧ HasInstance d thueMorsePrefix} = 2
  rw [← dimensions]
  exact h
