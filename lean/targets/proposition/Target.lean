import Mathlib

def wishpool_target_prop : Prop :=
  let adj := fun (g : PowerSeries ℤ) (i j : ℕ) =>
    i ≠ j ∧
      PowerSeries.coeff (max i j - 1)
        (g * (PowerSeries.X * g) ^ (min i j)) % 2 = 1
  let ioAt := fun (n : ℕ) (g : PowerSeries ℤ) =>
    PowerSeries.coeff 0 g % 2 = 1 ∧
      (∀ i j : ℕ, 2 * i < n → 2 * j < n →
        (adj g (2 * i) (2 * j) ↔ adj g i j)) ∧
      (∀ i j : ℕ, 2 * i + 1 < n → 2 * j + 1 < n →
        ¬ adj g (2 * i + 1) (2 * j + 1))
  let pascal : PowerSeries ℤ := PowerSeries.mk (fun _ : ℕ => (1 : ℤ))
  let catalan : PowerSeries ℤ :=
    PowerSeries.mk (fun k : ℕ => Int.ofNat (Nat.choose (2 * k) k / (k + 1)))
  let walkBound := fun (n : ℕ) (g : PowerSeries ℤ) (d : ℕ) =>
    ∀ u v : Fin n, ∃ (len : ℕ) (p : ℕ → Fin n),
      len ≤ d ∧ p 0 = u ∧ p len = v ∧
        ∀ k : ℕ, k < len → adj g (p k).val (p (k + 1)).val
  let diameterIs := fun (n : ℕ) (g : PowerSeries ℤ) (d : ℕ) =>
    walkBound n g d ∧ ∀ e : ℕ, walkBound n g e → d ≤ e
  (∀ n : ℕ, 4 ≤ n → ∀ g : PowerSeries ℤ, ioAt n g →
    diameterIs n pascal 2 ∧
      ∃ d c : ℕ, diameterIs n g d ∧ diameterIs n catalan c ∧ 2 ≤ d ∧ d ≤ c) ∧
  (∀ g : PowerSeries ℤ,
    (∀ n : ℕ, 1 ≤ n → ioAt n g) →
    (∀ n : ℕ, 4 ≤ n → diameterIs n g 2) →
    ∀ n : ℕ, 1 ≤ n → ∀ i j : Fin n,
      (adj g i.val j.val ↔ adj pascal i.val j.val))
