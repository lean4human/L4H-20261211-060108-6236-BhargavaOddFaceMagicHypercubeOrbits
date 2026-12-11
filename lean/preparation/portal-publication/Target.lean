import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (R : Type*) [Ring R] (n : ℕ), Odd n →
      ∀ (E : Finset R), E.card = 2 ^ n →
        let faceMagic : (Finset (Fin n) → R) → Prop := fun f =>
          ∃ C : R, ∀ (S : Finset (Fin n)) (i j : Fin n),
            i ∉ S → j ∉ S → i ≠ j →
              f S + f (insert i S) + f (insert j S) + f (insert i (insert j S)) = C
        let hasEntries : (Finset (Fin n) → R) → Prop := fun f =>
          Function.Injective f ∧ ∀ r : R, r ∈ E ↔ ∃ S : Finset (Fin n), f S = r
        let sameOrbit : (Finset (Fin n) → R) → (Finset (Fin n) → R) → Prop := fun f g =>
          ∃ (T : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
            ∀ S : Finset (Fin n),
              let permuted := S.map σ.toEmbedding
              g S = f ((T \ permuted) ∪ (permuted \ T))
        let fits : R → Finset R → R → Prop := fun a B C =>
          B ⊆ E ∧ a ∉ B ∧ B.card = n ∧
            (∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ ∃ d ∈ E, C = a + u + v + d) ∧
            ∀ r : R, r ∈ E ↔ ∃ S : Finset {b : R // b ∈ B},
              (-1 : R) ^ S.card *
                ((1 - (S.card : R)) * a - S.sum (fun b => b.val) +
                  ((S.card / 2 : ℕ) : R) * C) = r
        (∃ f g : Finset (Fin n) → R,
          faceMagic f ∧ hasEntries f ∧ faceMagic g ∧ hasEntries g ∧ ¬ sameOrbit f g) ↔
          3 ≤ n ∧ ∀ a ∈ E, ∃ (B₁ B₂ : Finset R) (C₁ C₂ : R),
            fits a B₁ C₁ ∧ fits a B₂ C₂ ∧ (B₁ ≠ B₂ ∨ C₁ ≠ C₂)
