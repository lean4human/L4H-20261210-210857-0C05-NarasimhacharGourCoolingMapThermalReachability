-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.QuantumChannels.CoolingMapThermalOperationRefutation

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open D5.S3.QuantumChannels.CoolingMapThermalOperationRefutation

private theorem groundSet_eq_filter {m : ℕ} (e : Fin m → ℝ)
    [DecidablePred (fun a : Fin m => ∀ b : Fin m, e a ≤ e b)] :
    Finset.univ.filter (fun a : Fin m => ∀ b : Fin m, e a ≤ e b) = groundSet e := by
  apply Finset.ext
  intro a
  simp only [groundSet, Finset.mem_filter]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  apply D5.S3.QuantumChannels.CoolingMapThermalOperationRefutation.result
  unfold claim
  intro d E hMono hGaps ρ σ hρ hσ hCooling
  have hRho : ρ.PosSemidef ∧ Matrix.trace ρ = 1 := hρ
  have hSigma : σ.PosSemidef ∧ Matrix.trace σ = 1 := hσ
  unfold IsCoolingMap at hCooling
  obtain ⟨n, K, hKraus, hComplete, hMap⟩ := hCooling
  simp only [IsCoolingKraus] at hKraus
  have hAction : (∑ a, K a * ρ * (K a)ᴴ) = σ := hMap
  unfold wishpool_target_prop at hTarget
  obtain ⟨m, e, U, hm, hEnergy, hOutput⟩ :=
    hTarget d E hMono hGaps ρ σ hRho hSigma ⟨n, K, hKraus, hComplete, hAction⟩
  refine ⟨m, e, U, hm, ?_, ?_⟩
  · simpa only [IsEnergyConserving] using hEnergy
  · let V : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ := U
    calc
      thermalOutput e U ρ = (fun i j : Fin d =>
        ∑ a : Fin m, (V * Matrix.kronecker ρ (groundState e) * Vᴴ) (i, a) (j, a)) := rfl
      _ = σ := by simpa only [V, groundState, groundSet_eq_filter] using hOutput
