-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.QuantumChannels.CoolingMapThermalOperationRefutation

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open D5.S3.QuantumChannels.CoolingMapThermalOperationRefutation

/-- The upstream Kraus map applied to a matrix is the explicit Kraus sum. -/
private theorem of_kraus_self_apply {d n : ℕ} (K : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap.of_kraus K K ρ =
      ∑ a, K a * ρ * (K a)ᴴ := by
  simp only [D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap.of_kraus,
    LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]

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
  have hAction : (∑ a, K a * ρ * (K a)ᴴ) = σ := by
    rw [← of_kraus_self_apply K ρ]
    exact hMap
  unfold wishpool_target_prop at hTarget
  obtain ⟨m, e, U, hm, hEnergy, hOutput⟩ :=
    hTarget d E hMono hGaps ρ σ hRho hSigma ⟨n, K, hKraus, hComplete, hAction⟩
  refine ⟨m, e, U, hm, ?_, ?_⟩
  · exact hEnergy
  · exact hOutput
