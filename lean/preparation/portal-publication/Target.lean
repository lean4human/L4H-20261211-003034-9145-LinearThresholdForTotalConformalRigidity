import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∃ C : ℝ, C < 1 ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        let Edge := {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}
        letI : Fintype Edge := Fintype.ofFinite Edge
        let uniform : Edge → ℝ := fun _ => 1
        let validWeight : (Edge → ℝ) → Prop := fun w =>
          (∀ e, 0 ≤ w e) ∧
            Finset.univ.sum (fun e : Edge => w e) = (Fintype.card Edge : ℝ)
        let incidence : Edge → Fin n → ℝ := fun e v =>
          (if v = e.val.1 then 1 else 0) - (if v = e.val.2 then 1 else 0)
        let laplacian : (Edge → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun w =>
          Matrix.of fun row col =>
            Finset.univ.sum fun e : Edge => w e * incidence e row * incidence e col
        let eigenvalue : (Edge → ℝ) → Fin n → ℝ := fun w i =>
          let hermitian : (laplacian w).IsHermitian := by
            change Matrix.conjTranspose (laplacian w) = laplacian w
            apply Matrix.ext
            intro row col
            simp only [Matrix.conjTranspose_apply, star_trivial, laplacian, Matrix.of_apply]
            apply Finset.sum_congr rfl
            intro e _
            exact mul_right_comm (w e) (incidence e col) (incidence e row)
          -- Mathlib lists eigenvalues in decreasing order. Reverse the indices.
          hermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)
        let smallestSum : (Edge → ℝ) → ℕ → ℝ := fun w k =>
          Finset.univ.sum fun i : Fin n =>
            if 0 < i.val ∧ i.val ≤ k then eigenvalue w i else 0
        let largestSum : (Edge → ℝ) → ℕ → ℝ := fun w k =>
          Finset.univ.sum fun i : Fin n =>
            if n ≤ i.val + k then eigenvalue w i else 0
        let rigid : ℕ → Prop := fun k =>
          ∀ (w u : Edge → ℝ), validWeight w → validWeight u →
            smallestSum w k ≤ smallestSum uniform k ∧
              largestSum uniform k ≤ largestSum u k
        G.Connected → (∃ a b : Fin n, G.Adj a b) →
          (∀ k : ℕ, 1 ≤ k → k < n → (k : ℝ) ≤ C * (n : ℝ) → rigid k) →
          ∀ k : ℕ, 1 ≤ k → k < n → rigid k
