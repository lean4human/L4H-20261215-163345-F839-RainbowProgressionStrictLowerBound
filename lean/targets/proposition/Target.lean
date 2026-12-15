import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

def RainbowForces (k t : ℕ) : Prop :=
  0 < t ∧ ∀ n : ℕ, 0 < n → ∀ c : ℕ → Fin t,
    (∀ b : Fin t, ((Finset.range (t * n)).filter (fun x => c x = b)).card = n) →
    ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < t * n ∧
      ∀ i j : ℕ, i < j → j < k → c (a + i * d) ≠ c (a + j * d)

def RainbowThreshold (k t : ℕ) : Prop :=
  RainbowForces k t ∧ ∀ u : ℕ, RainbowForces k u → t ≤ u

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ t : ℕ, RainbowThreshold k t ∧ k ^ 2 / 4 < t
