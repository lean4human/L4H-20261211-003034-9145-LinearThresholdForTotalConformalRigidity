import Target

private lemma lap_quad_nonneg {n : ℕ} {Edge : Type*} [Fintype Edge]
    (inc : Edge → Fin n → ℝ) (w : Edge → ℝ) (hw : ∀ e, 0 ≤ w e) (x : Fin n → ℝ) :
    0 ≤ star x ⬝ᵥ (Matrix.of fun i j => ∑ e : Edge, w e * inc e i * inc e j).mulVec x := by
  have hre :
      star x ⬝ᵥ (Matrix.of fun i j => ∑ e : Edge, w e * inc e i * inc e j).mulVec x =
      ∑ e : Edge, w e * (∑ i : Fin n, x i * inc e i) ^ 2 := by
    have h1 :
        star x ⬝ᵥ (Matrix.of fun i j => ∑ e : Edge, w e * inc e i * inc e j).mulVec x =
        ∑ i : Fin n, ∑ j : Fin n, ∑ e : Edge, w e * (x i * inc e i) * (x j * inc e j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [h1]
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ e : Edge, w e * (x i * inc e i) * (x j * inc e j)) =
        ∑ e : Edge, ∑ i : Fin n, ∑ j : Fin n, w e * (x i * inc e i) * (x j * inc e j) := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ e : Edge, w e * (x i * inc e i) * (x j * inc e j))
          = ∑ i : Fin n, ∑ e : Edge, ∑ j : Fin n, w e * (x i * inc e i) * (x j * inc e j) := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
        _ = ∑ e : Edge, ∑ i : Fin n, ∑ j : Fin n, w e * (x i * inc e i) * (x j * inc e j) :=
            Finset.sum_comm
    rw [h2]
    apply Finset.sum_congr rfl
    intro e _
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hre]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)

private lemma lap_mulVec_one {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}]
    (w : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} → ℝ) :
    (Matrix.of fun row col : Fin n =>
      Finset.univ.sum fun e : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} =>
        w e * ((if row = e.val.1 then (1 : ℝ) else 0) - (if row = e.val.2 then 1 else 0)) *
          ((if col = e.val.1 then 1 else 0) - (if col = e.val.2 then 1 else 0))).mulVec
      (fun _ : Fin n => (1 : ℝ)) = 0 := by
  ext row
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  have hsum : (∑ col : Fin n,
      ((if col = e.val.1 then (1 : ℝ) else 0) - (if col = e.val.2 then 1 else 0))) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp
  calc
    (∑ col : Fin n,
      w e * ((if row = e.val.1 then (1 : ℝ) else 0) - (if row = e.val.2 then 1 else 0)) *
        ((if col = e.val.1 then (1 : ℝ) else 0) - (if col = e.val.2 then 1 else 0)))
      = (w e * ((if row = e.val.1 then (1 : ℝ) else 0) - (if row = e.val.2 then 1 else 0))) *
        (∑ col : Fin n,
          ((if col = e.val.1 then (1 : ℝ) else 0) - (if col = e.val.2 then 1 else 0))) := by
        rw [Finset.mul_sum]
    _ = 0 := by rw [hsum, mul_zero]

private lemma lap_trace {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}]
    (w : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} → ℝ) :
    Matrix.trace (Matrix.of fun row col : Fin n =>
      Finset.univ.sum fun e : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} =>
        w e * ((if row = e.val.1 then (1 : ℝ) else 0) - (if row = e.val.2 then 1 else 0)) *
          ((if col = e.val.1 then 1 else 0) - (if col = e.val.2 then 1 else 0))) =
      2 * Finset.univ.sum (fun e => w e) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
  have hterm : ∀ row : Fin n,
      w e * ((if row = e.val.1 then (1 : ℝ) else 0) - (if row = e.val.2 then 1 else 0)) *
        ((if row = e.val.1 then (1 : ℝ) else 0) - (if row = e.val.2 then 1 else 0)) =
      (if row = e.val.1 then w e else 0) + (if row = e.val.2 then w e else 0) := by
    intro row
    by_cases h1 : row = e.val.1
    · subst h1
      simp [hne]
    · by_cases h2 : row = e.val.2
      · subst h2
        simp [Ne.symm hne]
      · simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp [two_mul]

private lemma smallest_eigenvalue_zero {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (hpsd : ∀ x : Fin n → ℝ, 0 ≤ star x ⬝ᵥ M.mulVec x)
    (hker : M.mulVec (fun _ => (1 : ℝ)) = 0) :
    hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (⟨0, hn⟩ : Fin n).rev) = 0 := by
  have hpos : M.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hM, hpsd⟩
  have hnonneg_ev : ∀ i : Fin n, 0 ≤ hM.eigenvalues i := hpos.eigenvalues_nonneg
  have hnonneg : ∀ j : Fin (Fintype.card (Fin n)), 0 ≤ hM.eigenvalues₀ j := by
    intro j
    have h := hnonneg_ev ((Fintype.equivOfCardEq (by simp)) j)
    simpa [Matrix.IsHermitian.eigenvalues] using h
  have hdet0 : M.det = 0 := by
    by_contra hdet
    have h1 : (fun _ : Fin n => (1 : ℝ)) = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hdet hker
    have h0 := congr_fun h1 ⟨0, hn⟩
    norm_num at h0
  have hprod : ∏ i : Fin n, hM.eigenvalues i = 0 := by
    have hd := hM.det_eq_prod_eigenvalues
    simpa [hdet0] using hd.symm
  obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod
  let j0 : Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (by simp)).symm i0
  have hj0 : hM.eigenvalues₀ j0 = 0 := by
    simpa [Matrix.IsHermitian.eigenvalues, j0] using hi0
  have hle : hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (⟨0, hn⟩ : Fin n).rev) ≤
      hM.eigenvalues₀ j0 := by
    apply hM.eigenvalues₀_antitone
    change j0.val ≤ ((⟨0, hn⟩ : Fin n).rev).val
    simp only [Fin.val_rev]
    have hjlt := j0.isLt
    simp only [Fintype.card_fin] at hjlt
    omega
  linarith [hnonneg (Fin.cast (Fintype.card_fin n).symm (⟨0, hn⟩ : Fin n).rev)]

private lemma sum_rev_eigenvalues_eq_trace {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    (∑ i : Fin n, hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)) = M.trace := by
  rw [hM.trace_eq_sum_eigenvalues]
  let e1 : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)
  let e2 : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (by simp)).symm
  have h1 : (∑ i : Fin n, hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)) =
      ∑ j : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ j :=
    Fintype.sum_equiv e1 _ _ (fun _ => rfl)
  have h2 : (∑ i : Fin n, hM.eigenvalues i) =
      ∑ j : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ j :=
    Fintype.sum_equiv e2 _ _ (fun _ => rfl)
  simpa using h1.trans h2.symm

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro n G
  dsimp only
  intro _hconn ⟨a, b, _hab⟩ hhalf k hk1 hkn
  have hn : 0 < n := Nat.lt_trans Nat.zero_lt_one (Nat.lt_of_le_of_lt hk1 hkn)
  let Edge := {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}
  let instEdge : Fintype Edge := Fintype.ofFinite Edge
  let uniform : Edge → ℝ := fun _ => 1
  let validWeight : (Edge → ℝ) → Prop := fun w =>
    (∀ e, 0 ≤ w e) ∧ Finset.univ.sum (fun e : Edge => w e) = (Fintype.card Edge : ℝ)
  let incidence : Edge → Fin n → ℝ := fun e v =>
    (if v = e.val.1 then 1 else 0) - (if v = e.val.2 then 1 else 0)
  let laplacian : (Edge → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun w =>
    Matrix.of fun row col =>
      Finset.univ.sum fun e : Edge => w e * incidence e row * incidence e col
  let herm : ∀ w : Edge → ℝ, (laplacian w).IsHermitian := fun w => by
    change Matrix.conjTranspose (laplacian w) = laplacian w
    apply Matrix.ext
    intro row col
    simp only [Matrix.conjTranspose_apply, star_trivial, laplacian, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro e _
    exact mul_right_comm (w e) (incidence e col) (incidence e row)
  let eigenvalue : (Edge → ℝ) → Fin n → ℝ := fun w i =>
    (herm w).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)
  let smallestSum : (Edge → ℝ) → ℕ → ℝ := fun w m =>
    Finset.univ.sum fun i : Fin n => if 0 < i.val ∧ i.val ≤ m then eigenvalue w i else 0
  let largestSum : (Edge → ℝ) → ℕ → ℝ := fun w m =>
    Finset.univ.sum fun i : Fin n => if n ≤ i.val + m then eigenvalue w i else 0
  have hsum_pos : ∀ w : Edge → ℝ, validWeight w →
      (∑ i : Fin n, if 0 < i.val then eigenvalue w i else 0) = 2 * (Fintype.card Edge : ℝ) := by
    intro w ⟨hw0, hwsum⟩
    have h0 : eigenvalue w ⟨0, hn⟩ = 0 :=
      smallest_eigenvalue_zero hn (laplacian w) (herm w)
        (lap_quad_nonneg incidence w hw0) (lap_mulVec_one G w)
    have htr : (∑ i : Fin n, eigenvalue w i) = 2 * (Fintype.card Edge : ℝ) := by
      rw [sum_rev_eigenvalues_eq_trace (laplacian w) (herm w), lap_trace G w, hwsum]
    have hsplit : (∑ i : Fin n, eigenvalue w i) =
        eigenvalue w ⟨0, hn⟩ + ∑ i : Fin n, if 0 < i.val then eigenvalue w i else 0 := by
      have h1 : ∀ i : Fin n, eigenvalue w i =
          (if i = ⟨0, hn⟩ then eigenvalue w i else 0) +
          (if 0 < i.val then eigenvalue w i else 0) := by
        intro i
        by_cases hi : i.val = 0
        · have heq : i = ⟨0, hn⟩ := Fin.ext hi
          simp [heq]
        · have hne : i ≠ ⟨0, hn⟩ := fun h => hi (congr_arg Fin.val h)
          have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
          simp [hne, hpos]
      conv_lhs => arg 2; ext i; rw [h1 i]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    linarith
  have hcomp : ∀ w : Edge → ℝ, validWeight w → ∀ m : ℕ, 1 ≤ m → m < n →
      smallestSum w m + largestSum w (n - 1 - m) = 2 * (Fintype.card Edge : ℝ) := by
    intro w hw m hm1 hmn
    rw [← hsum_pos w hw]
    dsimp only [smallestSum, largestSum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi0 : 0 < i.val
    · by_cases him : i.val ≤ m
      · have hnot : ¬ (n ≤ i.val + (n - 1 - m)) := by omega
        simp [hi0, him, hnot]
      · have hge : n ≤ i.val + (n - 1 - m) := by omega
        simp [hi0, him, hge]
    · have hnot : ¬ (n ≤ i.val + (n - 1 - m)) := by omega
      simp [hi0, hnot]
  have hunif : validWeight uniform := by
    refine ⟨fun _ => by norm_num, ?_⟩
    simp [uniform]
  by_cases hlast : k = n - 1
  · subst hlast
    intro w u hw hu
    change smallestSum w (n - 1) ≤ smallestSum uniform (n - 1) ∧
      largestSum uniform (n - 1) ≤ largestSum u (n - 1)
    have hsm_eq : ∀ v : Edge → ℝ, validWeight v →
        smallestSum v (n - 1) = 2 * (Fintype.card Edge : ℝ) := by
      intro v hv
      rw [← hsum_pos v hv]
      dsimp only [smallestSum]
      apply Finset.sum_congr rfl
      intro i _
      have hilt : i.val ≤ n - 1 := by omega
      simp [hilt]
    have hlg_eq : ∀ v : Edge → ℝ, validWeight v →
        largestSum v (n - 1) = 2 * (Fintype.card Edge : ℝ) := by
      intro v hv
      rw [← hsum_pos v hv]
      dsimp only [largestSum]
      apply Finset.sum_congr rfl
      intro i _
      have hiff : (n ≤ i.val + (n - 1)) ↔ (0 < i.val) := by omega
      simp [hiff]
    rw [hsm_eq w hw, hsm_eq uniform hunif, hlg_eq uniform hunif, hlg_eq u hu]
    exact ⟨le_rfl, le_rfl⟩
  · by_cases hle : (k : ℝ) ≤ 1 / 2 * (n : ℝ)
    · exact hhalf k hk1 hkn hle
    · let k' := n - 1 - k
      have hk'1 : 1 ≤ k' := by omega
      have hk'n : k' < n := by omega
      have hk'le : (k' : ℝ) ≤ 1 / 2 * (n : ℝ) := by
        have hgt : (n : ℝ) < 2 * (k : ℝ) := by linarith
        have hgt_nat : n < 2 * k := by exact_mod_cast hgt
        have hle_nat : 2 * k' ≤ n := by omega
        have hle_r : (2 * k' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_nat
        linarith
      have hrig' := hhalf k' hk'1 hk'n hk'le
      intro w u hw hu
      change smallestSum w k ≤ smallestSum uniform k ∧
        largestSum uniform k ≤ largestSum u k
      have h1 : smallestSum u k' ≤ smallestSum uniform k' ∧
          largestSum uniform k' ≤ largestSum w k' := hrig' u w hu hw
      have hc_w := hcomp w hw k hk1 hkn
      have hc_unif := hcomp uniform hunif k hk1 hkn
      have hc_u' := hcomp u hu k' hk'1 hk'n
      have hc_unif' := hcomp uniform hunif k' hk'1 hk'n
      have hk_eq : n - 1 - k' = k := by omega
      rw [hk_eq] at hc_u' hc_unif'
      constructor <;> linarith
