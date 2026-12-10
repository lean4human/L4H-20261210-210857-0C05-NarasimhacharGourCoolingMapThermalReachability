import Mathlib

open Matrix
open scoped BigOperators ComplexOrder Kronecker

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (E : Fin d → ℝ), StrictMono E →
    (∀ i j k l : Fin d, i < j → k < l → E j - E i = E l - E k →
      i = k ∧ j = l) →
    ∀ ρ σ : Matrix (Fin d) (Fin d) ℂ,
      (ρ.PosSemidef ∧ Matrix.trace ρ = 1) →
      (σ.PosSemidef ∧ Matrix.trace σ = 1) →
      (∃ (n : ℕ) (K : Fin n → Matrix (Fin d) (Fin d) ℂ),
        (∀ a, (K a).IsDiag ∨
          ∃ j k : Fin d, j < k ∧ ∃ c : ℂ, K a = c • Matrix.single j k 1) ∧
        (∑ a, (K a)ᴴ * K a) = 1 ∧
        (∑ a, K a * ρ * (K a)ᴴ) = σ) →
      ∃ (m : ℕ) (e : Fin m → ℝ) (U : Matrix.unitaryGroup (Fin d × Fin m) ℂ),
        let G : Finset (Fin m) := by
          classical
          exact Finset.univ.filter (fun a => ∀ b, e a ≤ e b)
        let bath : Matrix (Fin m) (Fin m) ℂ :=
          Matrix.diagonal (fun a => if a ∈ G then (G.card : ℂ)⁻¹ else 0)
        let H : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ :=
          Matrix.diagonal (fun x => ((E x.1 + e x.2 : ℝ) : ℂ))
        let V : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ := U
        let joint := V * Matrix.kronecker ρ bath * Vᴴ
        0 < m ∧ V * H = H * V ∧
          (fun i j : Fin d => ∑ a : Fin m, joint (i, a) (j, a)) = σ
