import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
section

open scoped Matrix Topology Polynomial
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenOfHodgeTateBasis
open SmallSequenceLimit SenOperatorIntertwining SenDataBlock SenMatrixLift SenRestriction SenDualCharpoly

variable {n : ℕ}

theorem law_dual (U : Subgroup (Γ p)) (ρ τ : LRep p n) (δ : Γ p) (P : (Qp p)[X])
    (hU : IsOpen (U : Set (Γ p))) (e : ∀ g ∈ U, (τ g).val = (ρ g)⁻¹.valᵀ) (h : IsSen ρ δ P) :
    IsSen τ δ ((-1) ^ n * P.comp (-Polynomial.X)) := by
  obtain ⟨Θ, so, rfl⟩ := h
  obtain ⟨U₀, M, V, sv, d⟩ := senOp_iff.1 so
  obtain ⟨W', l, un, sd⟩ := exists_isSenMatrixPair_dual sv
  let Mt : GL (Fin n) ℂ_[p] := ⟨M⁻¹.valᵀ, M.valᵀ, by simp [← Matrix.transpose_mul],
    by simp [← Matrix.transpose_mul]⟩
  have so' : SenOp τ δ (-Θᵀ) := by
    refine senOp_iff.2 ⟨U ⊓ W', Mt, fun g => ((V g)⁻¹)ᵀ, ?_, fun g hg => ?_⟩
    · have e1 : (-Θᵀ).map padicAlgClosureEmbedding = -(Θ.map padicAlgClosureEmbedding)ᵀ := by
        ext i j; simp
      rw [e1]
      refine isSenMatrixPair_of_le sd (hU.inter sd.op) inf_le_right fun g hg => ?_
      rw [Matrix.transpose_map, inv_map_padicAlgClosureEmbedding (un g hg.2)]
    · have dg := d g (l hg.2)
      have hun := un g hg.2
      have hVV : (V g).map padicAlgClosureEmbedding * ((V g).map padicAlgClosureEmbedding)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hun
      have hmt : Mt.val = M⁻¹.valᵀ := rfl
      rw [e g hg.1, hmt, Matrix.transpose_map, Matrix.transpose_map, Matrix.transpose_map,
        inv_map_padicAlgClosureEmbedding hun, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
      congr 1
      have h1 : (M⁻¹.val.map (σC g)) * M.val.map (σC g) = 1 := by
        rw [← Matrix.map_mul]; simp
      have h2 : ((ρ g)⁻¹.val.map (W.cI δ)) * (ρ g).val.map (W.cI δ) = 1 := by
        rw [← Matrix.map_mul]; simp
      have h3 : M.val * M⁻¹.val = 1 := by simp
      refine left_inv_eq_right_inv (a := (ρ g).val.map (W.cI δ) * M.val.map (σC g)) ?_ ?_
      · calc _ = M⁻¹.val.map (σC g) * (((ρ g)⁻¹.val.map (W.cI δ)) * (ρ g).val.map (W.cI δ)) *
              M.val.map (σC g) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [h2, Matrix.mul_one, h1]
      · rw [dg]
        calc _ = M.val * ((V g).map padicAlgClosureEmbedding * ((V g).map padicAlgClosureEmbedding)⁻¹) * M⁻¹.val := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hVV, Matrix.mul_one, h3]
  refine ⟨_, so', ?_⟩
  have e3 : (- -Θᵀ).charpoly = (-1) ^ n * (-Θ).charpoly.comp (-Polynomial.X) := by
    rw [← charpoly_neg_eq_comp_neg_X, neg_neg, neg_neg, Matrix.charpoly_transpose]
  rw [e3, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_comp]
  simp

theorem isSenMatrixPair_diagonal {U : Subgroup (Γ p)} (ho : IsOpen (U : Set (Γ p))) (w : Fin n → ℤ) :
    IsSenMatrixPair U (fun g => diagonal fun l => chC g ^ (-w l)) (diagonal fun l => -(w l : ℂ_[p])) := by
  refine ⟨ho, fun g _ k _ => ?_, fun ε hε => ?_⟩
  · rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext l
    simp [map_zpow₀, galois_cyclotomicComplex]
  · obtain ⟨m, hm⟩ := small_chi (p := p) hε zero_le_one
    refine ⟨CyclotomicLevelSubgroup₂ p m, CyclotomicGenerator.isOpen_cyclotomicLevelSubgroup₂ m, fun g hg i j => ?_⟩
    have h1 := hm g hg
    rw [one_mul] at h1
    have ne := norm_nonneg (chC g - 1)
    by_cases q : i = j
    · subst q
      have := (norm_zpow_sub_one_le_and_le_sq (norm_cyclotomicComplex g) (-w i)).2
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        smul_eq_mul]
      have e : chC g ^ (-w i) - 1 - (chC g - 1) * -(w i : ℂ_[p]) =
          chC g ^ (-w i) - 1 - ((-w i : ℤ) : ℂ_[p]) * (chC g - 1) := by
        push_cast; ring
      rw [e]
      refine this.trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right h1 ne
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ q, Matrix.one_apply_ne q,
        smul_eq_mul]
      simp
      positivity

theorem law_isSen_of_hodgeBasis (ρ : LRep p n) (δ : Γ p) (w : Fin n → ℤ) (h : W.HasWeightEigenbasis₂ ρ δ w) : IsSen ρ δ (wPol w) := by
  obtain ⟨U, A, ho, h⟩ := h
  have so : SenOp ρ δ (diagonal fun l => -(w l : Qp p)) := by
    refine senOp_iff.2 ⟨U, A, fun g => diagonal fun l => ((epsL g ^ (-w l) : (Qp p)ˣ) : Qp p), ?_,
      fun g hg => ?_⟩
    · have e1 : (diagonal fun l => -(w l : Qp p)).map padicAlgClosureEmbedding = diagonal fun l => -(w l : ℂ_[p]) := by
        rw [Matrix.diagonal_map (map_zero _)]
        congr 1
        funext l
        simp
      rw [e1]
      refine isSenMatrixPair_of_le (isSenMatrixPair_diagonal ho w) ho le_rfl fun g _ => ?_
      rw [Matrix.diagonal_map (map_zero _)]
      congr 1
      funext l
      exact (padicAlgClosureEmbedding_cyclotomic_zpow g _).symm
    · have e1 : (diagonal fun l => ((epsL g ^ (-w l) : (Qp p)ˣ) : Qp p)).map padicAlgClosureEmbedding =
          diagonal fun l => G.eC g ^ (-w l) := by
        rw [Matrix.diagonal_map (map_zero _)]
        congr 1
        funext l
        exact padicAlgClosureEmbedding_cyclotomic_zpow g _
      rw [e1]
      conv_rhs => rw [← h g hg]
      rw [Matrix.mul_assoc _ (diagonal _) (diagonal _), Matrix.diagonal_mul_diagonal]
      have : (fun l => G.eC g ^ w l * G.eC g ^ (-w l)) = fun _ => (1 : ℂ_[p]) := by
        funext l
        rw [← zpow_add₀ (G.cyclotomicCharacter_padicComplex_ne_zero g)]
        simp
      rw [this, Matrix.diagonal_one, Matrix.mul_one]
  refine ⟨_, so, ?_⟩
  have e2 : -(diagonal fun l => -(w l : Qp p)) = diagonal fun l => (w l : Qp p) := by
    ext i j
    by_cases q : i = j
    · subst q; simp
    · simp [Matrix.diagonal_apply_ne _ q]
  rw [e2, Matrix.charpoly_diagonal, wPol, Polynomial.map_prod]
  simp

end SenOfHodgeTateBasis
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology Polynomial
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenDiagonalNorm
open SmallSequenceLimit SenOperatorIntertwining SenDataBlock SenMatrixLift SenRestriction SenDualCharpoly

variable {n : ℕ}

theorem padicComplex_norm_natCast₂ (k : ℕ) : ‖(k : ℂ_[p])‖ = ‖(k : ℚ_[p])‖ := by
  have e : (k : ℂ_[p]) = padicAlgClosureEmbedding (algebraMap ℚ_[p] (Qp p) (k : ℚ_[p])) := by simp
  rw [e, norm_padicAlgClosureEmbedding, PadicAlgCl.norm_extends]

theorem padicComplex_norm_prime₁₄ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [padicComplex_norm_natCast₂, Padic.norm_p]

theorem norm_of_near {S c : ℂ_[p]} (h : ‖S - c‖ < ‖c‖) : ‖S‖ = ‖c‖ := by
  refine le_antisymm ?_ ?_
  · have := IsUltrametricDist.norm_add_le_max (S - c) c
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  · by_contra q
    have q' : ‖S‖ < ‖c‖ := not_le.1 q
    have := IsUltrametricDist.norm_add_le_max (S) (-(S - c))
    rw [norm_neg, show S + -(S - c) = c by ring] at this
    exact absurd this (not_le.2 (max_lt q' h))

theorem norm_unit_near {x : ℂ_[p]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := norm_of_near (c := 1) (S := x) (by simpa using h)
  simpa using this

theorem sum_near {x : ℂ_[p]} (h : ‖x - 1‖ < 1) (k : ℕ) :
    ‖∑ i ∈ Finset.range k, x ^ i - (k : ℂ_[p])‖ ≤ ‖x - 1‖ := by
  have e : ∑ i ∈ Finset.range k, x ^ i - (k : ℂ_[p]) = ∑ i ∈ Finset.range k, (x ^ i - 1) := by
    simp
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have := (norm_zpow_sub_one_le_and_le_sq (norm_unit_near h) (i : ℤ)).1
  simpa using this

theorem pow_eq_mul (x : ℂ_[p]) (k : ℕ) : x ^ k - 1 = (∑ i ∈ Finset.range k, x ^ i) * (x - 1) :=
  (geom_sum_mul x k).symm

theorem norm_pow_p {x : ℂ_[p]} (h : ‖x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) : ‖x ^ p - 1‖ = (p : ℝ)⁻¹ * ‖x - 1‖ := by
  have hp : (1 : ℝ) < p := CyclotomicGenerator.one_lt_p
  have hi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hi0 : 0 < (p : ℝ)⁻¹ := by positivity
  have h1 : ‖x - 1‖ < 1 := h.trans_lt (by nlinarith)
  have := sum_near h1 p
  rw [pow_eq_mul, norm_mul, norm_of_near (c := (p : ℂ_[p])) (this.trans_lt ?_), padicComplex_norm_prime₁₄]
  rw [padicComplex_norm_prime₁₄]
  exact h.trans_lt (by nlinarith)

theorem norm_pow_cop {x : ℂ_[p]} (h : ‖x - 1‖ < 1) {b : ℕ} (hb : ¬ p ∣ b) : ‖x ^ b - 1‖ = ‖x - 1‖ ∧
    ‖(b : ℂ_[p])‖ = 1 := by
  have hn : ‖(b : ℂ_[p])‖ = 1 := by
    rw [padicComplex_norm_natCast₂]
    exact Padic.norm_natCast_eq_one_iff.2 (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hb))
  refine ⟨?_, hn⟩
  rw [pow_eq_mul, norm_mul, norm_of_near (c := (b : ℂ_[p])) ((sum_near h b).trans_lt (by rwa [hn])), hn,
    one_mul]

theorem norm_pow_prime_pow_sub_one₃ {x : ℂ_[p]} (h : ‖x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (a : ℕ) :
    ‖x ^ p ^ a - 1‖ = (p : ℝ)⁻¹ ^ a * ‖x - 1‖ := by
  have hp : (1 : ℝ) < p := CyclotomicGenerator.one_lt_p
  have hi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hi0 : 0 < (p : ℝ)⁻¹ := by positivity
  induction a with
  | zero => simp
  | succ a ih =>
    have b : ‖x ^ p ^ a - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
      rw [ih]
      have : (p : ℝ)⁻¹ ^ a ≤ 1 := pow_le_one₀ hi0.le hi.le
      nlinarith [norm_nonneg (x - 1)]
    rw [pow_succ, pow_mul, norm_pow_p b, ih, pow_succ]
    ring

theorem norm_pow_sub {x : ℂ_[p]} (h : ‖x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) {k : ℕ} (hk : k ≠ 0) :
    ‖x ^ k - 1‖ = ‖(k : ℂ_[p])‖ * ‖x - 1‖ := by
  have hp : (1 : ℝ) < p := CyclotomicGenerator.one_lt_p
  have hi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hi0 : 0 < (p : ℝ)⁻¹ := by positivity
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p (Fact.out : p.Prime).ne_one
  have h1 : ‖x ^ p ^ a - 1‖ < 1 := by
    rw [norm_pow_prime_pow_sub_one₃ h]
    have : (p : ℝ)⁻¹ ^ a ≤ 1 := pow_le_one₀ hi0.le hi.le
    nlinarith [norm_nonneg (x - 1)]
  obtain ⟨c1, c2⟩ := norm_pow_cop h1 hb
  rw [pow_mul, c1, norm_pow_prime_pow_sub_one₃ h]
  push_cast
  rw [norm_mul, norm_pow, padicComplex_norm_prime₁₄, c2, mul_one]

theorem padicComplex_norm_natCast_ne_zero {k : ℕ} (hk : k ≠ 0) : ‖(k : ℂ_[p])‖ ≠ 0 := by
  rw [padicComplex_norm_natCast₂]
  exact norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hk)

theorem exists_pow_mem {S : Subgroup (Γ p)} (hS : IsOpen (S : Set (Γ p))) (g : Γ p) :
    ∃ k : ℕ, k ≠ 0 ∧ g ^ k ∈ S := by
  have := Subgroup.quotient_finite_of_isOpen S hS
  obtain ⟨k, hk, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := S)) g
  exact ⟨k, hk.ne', h.2⟩

theorem char_one {Y : Subgroup (Γ p)} (hY : IsOpen (Y : Set (Γ p))) {f : Γ p → ℂ_[p]}
    (hm : ∀ g ∈ Y, ∀ h ∈ Y, f (g * h) = f g * f h) (h1 : f 1 = 1)
    (hn : ∀ g ∈ Y, ‖f g - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 ∧ ‖chC g - 1‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) ∧
      ∀ g ∈ U', ‖f g - 1‖ ≤ ε * ‖chC g - 1‖) : ∀ g ∈ Y, f g = 1 := by
  intro g hg
  have hpow : ∀ k : ℕ, f (g ^ k) = f g ^ k := fun k => by
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, hm _ (Y.pow_mem hg k) _ hg, ih, pow_succ]
  have hc : ∀ k : ℕ, chC (g ^ k) = chC g ^ k := fun k => by
    induction k with
    | zero => simp [chC, G.eC, cyclotomicCharacter_map_one]
    | succ k ih => rw [pow_succ, cyclotomicComplex_mul, ih, pow_succ]
  have key : ∀ ε : ℝ, 0 < ε → ‖f g - 1‖ ≤ ε * ‖chC g - 1‖ := fun ε hε => by
    obtain ⟨U', o, a⟩ := ha ε hε
    obtain ⟨k, hk, hm'⟩ := exists_pow_mem (S := Y ⊓ U') (hY.inter o) g
    have := a _ hm'.2
    rw [hpow, hc, norm_pow_sub (hn g hg).1 hk, norm_pow_sub (hn g hg).2 hk] at this
    have pos : 0 < ‖(k : ℂ_[p])‖ := (norm_nonneg _).lt_of_ne' (padicComplex_norm_natCast_ne_zero hk)
    refine le_of_mul_le_mul_left ?_ pos
    calc _ ≤ _ := this
      _ = _ := by ring
  have z : ‖f g - 1‖ ≤ 0 := by
    by_contra q
    have q' : 0 < ‖f g - 1‖ := not_le.1 q
    have L := norm_nonneg (chC g - 1)
    have := key (‖f g - 1‖ / (2 * (‖chC g - 1‖ + 1))) (by positivity)
    have e : ‖f g - 1‖ / (2 * (‖chC g - 1‖ + 1)) * ‖chC g - 1‖ ≤ ‖f g - 1‖ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 z)

theorem diag_of {F : Type} [Field F] (A : Matrix (Fin n) (Fin n) F) (d : Fin n → F)
    (hd : Function.Injective d) (hc : A.charpoly = ∏ l, (Polynomial.X - Polynomial.C (d l))) :
    ∃ N : GL (Fin n) F, A * N.val = N.val * diagonal d := by
  have ev : ∀ l, ∃ v : Fin n → F, v ≠ 0 ∧ A *ᵥ v = d l • v := fun l => by
    have z : (Matrix.scalar (Fin n) (d l) - A).det = 0 := by
      rw [← Matrix.eval_charpoly, hc, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 z
    refine ⟨v, v0, ?_⟩
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv, Matrix.scalar_apply]
    ext i
    simp [Matrix.mulVec_diagonal]
  choose v v0 hv using ev
  have li : LinearIndependent F v := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) d hd v
    fun l => ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hv l), v0 l⟩
  obtain ⟨N, hN⟩ : IsUnit (Matrix.of fun i l => v l i) := Matrix.linearIndependent_cols_iff_isUnit.1 li
  refine ⟨N, ?_⟩
  rw [hN]
  ext i l
  rw [Matrix.mul_diagonal]
  have := congrFun (hv l) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using this

end SenDiagonalNorm
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology Polynomial
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenConjugationBound
open SmallSequenceLimit FixedMatricesTower SenOperatorIntertwining SenDataBlock SenMatrixLift SenRestriction SenDualCharpoly SenDiagonalNorm

variable {n : ℕ}

theorem isSenMatrixPair_conj {U : Subgroup (Γ p)} {V : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]}
    {Θ : Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsSenMatrixPair U V Θ) (N : GL (Fin n) ℂ_[p])
    (hN : ∀ g ∈ U, N.val.map (σC g) = N.val) :
    IsSenMatrixPair U (fun g => N⁻¹.val * V g * N.val) (N⁻¹.val * Θ * N.val) := by
  have hi : ∀ g ∈ U, N⁻¹.val.map (σC g) = N⁻¹.val := fun g hg => by
    have : Mfx σC U N.val := fun i j k hk => by
      have := congrFun (congrFun (hN k hk) i) j
      simpa using this
    ext i j
    exact matrixFixed_inv this i j g hg
  refine ⟨h.op, fun g hg k hk => ?_, fun ε hε => ?_⟩
  · rw [Matrix.map_mul, Matrix.map_mul, hi k hk, hN k hk, h.fx g hg k hk]
  · obtain ⟨K₁, k₁, b₁⟩ := exists_entriesNormLe₂ N⁻¹.val
    obtain ⟨K₂, k₂, b₂⟩ := exists_entriesNormLe₂ N.val
    obtain ⟨U', o, a⟩ := h.ap (ε / (K₁ * K₂ + 1)) (by positivity)
    refine ⟨U', o, fun g hg => ?_⟩
    have e : N⁻¹.val * V g * N.val - 1 - (chC g - 1) • (N⁻¹.val * Θ * N.val) =
        N⁻¹.val * (V g - 1 - (chC g - 1) • Θ) * N.val := by
      have : N⁻¹.val * N.val = 1 := by simp
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, this, Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    have ne := norm_nonneg (chC g - 1)
    refine entriesNormLe_mono₂ (entriesNormLe_mul₂ (by positivity) k₂ (entriesNormLe_mul₂ k₁ (by positivity) b₁ (a g hg)) b₂) ?_
    have : K₁ * (ε / (K₁ * K₂ + 1) * ‖chC g - 1‖) * K₂ =
        (K₁ * K₂ / (K₁ * K₂ + 1)) * (ε * ‖chC g - 1‖) := by
      field_simp
    rw [this]
    have h1 : K₁ * K₂ / (K₁ * K₂ + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith [mul_nonneg hε.le ne]

theorem t_mul {Y : Subgroup (Γ p)} {R T : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]} {A : GL (Fin n) ℂ_[p]}
    (e : ∀ g ∈ Y, R g * A.val.map (σC g) = A.val * T g)
    (hR : ∀ g ∈ Y, ∀ h ∈ Y, R (g * h) = R g * (R h).map (σC g))
    (hT : ∀ g ∈ Y, ∀ h ∈ Y, (T h).map (σC g) = T h) {g h : Γ p} (hg : g ∈ Y) (hh : h ∈ Y) :
    T (g * h) = T g * T h := by
  have a := e _ (Y.mul_mem hg hh)
  rw [map_σ_mul, hR g hg h hh, Matrix.mul_assoc, ← Matrix.map_mul, e h hh, Matrix.map_mul, hT g hg h hh,
    ← Matrix.mul_assoc, e g hg, Matrix.mul_assoc] at a
  exact (A.isUnit.mul_left_cancel a).symm

theorem comm_D (hC : NormalisedTracesExist p) {Y : Subgroup (Γ p)} {T : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]}
    {D : Matrix (Fin n) (Fin n) ℂ_[p]} (s : IsSenMatrixPair Y T D)
    (hm : ∀ g ∈ Y, ∀ h ∈ Y, T (g * h) = T g * T h) {g : Γ p} (hg : g ∈ Y) : T g * D = D * T g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_small fun ε hε => ?_
  obtain ⟨K, hK, bK⟩ := exists_entriesNormLe₂ (T g)
  have hε' : 0 < ε / (K + 1) := by positivity
  obtain ⟨U₁, u₁, a₁⟩ := s.ap _ hε'
  have o₂ : IsOpen (U₁.comap (MulAut.conj g).toMonoidHom : Set (Γ p)) :=
    u₁.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨h, hh, hne⟩ := chi_ne hC (H := Y ⊓ U₁ ⊓ U₁.comap (MulAut.conj g).toMonoidHom)
    ((s.op.inter u₁).inter o₂)
  have hY : h ∈ Y := hh.1.1
  have hU : g * h * g⁻¹ ∈ U₁ := by simpa using hh.2
  have hY' : g * h * g⁻¹ ∈ Y := Y.mul_mem (Y.mul_mem hg hY) (Y.inv_mem hg)
  have hch : chC (g * h * g⁻¹) = chC h := by
    have := cyclotomicComplex_conj g⁻¹ h
    simpa using this
  have hcomm : T (g * h * g⁻¹) * T g = T g * T h := by
    rw [← hm _ hY' _ hg, ← hm _ hg _ hY]
    congr 1
    group
  have b2 := a₁ _ hU
  rw [hch] at b2
  have b1 := a₁ _ hh.1.2
  set e := chC h - 1 with he
  have id1 : e • (T g * D - D * T g) = (T (g * h * g⁻¹) - 1 - e • D) * T g - T g * (T h - 1 - e • D) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, hcomm,
      Matrix.mul_one, Matrix.one_mul]
    abel
  have hb : EntriesNormLe₃ (K * (ε / (K + 1) * ‖e‖)) (e • (T g * D - D * T g)) := by
    rw [id1]
    refine entriesNormLe_sub₂ ?_ (entriesNormLe_mul₂ hK (by positivity) bK b1)
    rw [mul_comm K]
    exact entriesNormLe_mul₂ (by positivity) hK b2 bK
  intro i j
  have hb' := hb i j
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul] at hb'
  have hpos : 0 < ‖e‖ := norm_pos_iff.2 hne
  have h3 : ‖(T g * D - D * T g) i j‖ ≤ K * (ε / (K + 1)) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ _ := hb'
      _ = _ := by ring
  refine h3.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

theorem diag_comm {T : Matrix (Fin n) (Fin n) ℂ_[p]} {d : Fin n → ℂ_[p]} (hd : Function.Injective d)
    (h : T * diagonal d = diagonal d * T) : T = diagonal fun l => T l l := by
  ext i j
  by_cases q : i = j
  · subst q; simp
  · rw [Matrix.diagonal_apply_ne _ q]
    have := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    have e : T i j * (d j - d i) = 0 := by rw [mul_sub, this]; ring
    exact (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 fun k => q (hd k).symm)

theorem padicComplex_norm_intCast_le_one₂ (w : ℤ) : ‖(w : ℂ_[p])‖ ≤ 1 := by
  have e : (w : ℂ_[p]) = padicAlgClosureEmbedding (algebraMap ℚ_[p] (Qp p) (w : ℚ_[p])) := by simp
  rw [e, norm_padicAlgClosureEmbedding, PadicAlgCl.norm_extends]
  exact Padic.norm_int_le_one w

theorem f_bound {a t : ℂ_[p]} (ha : ‖a‖ = 1) (w : ℤ) {ε : ℝ} (h1 : ‖a - 1‖ ≤ ε)
    (h2 : ‖t - 1 - (a - 1) * -(w : ℂ_[p])‖ ≤ ε * ‖a - 1‖) : ‖t * a ^ w - 1‖ ≤ ε * ‖a - 1‖ := by
  obtain ⟨d1, d2⟩ := norm_zpow_sub_one_le_and_le_sq ha w
  have hz : ‖a ^ w‖ = 1 := by simp [ha]
  have ne := norm_nonneg (a - 1)
  have e : t * a ^ w - 1 = (t - 1 - (a - 1) * -(w : ℂ_[p])) * a ^ w + (a ^ w - 1 - w * (a - 1)) +
      w * (a - 1) * (1 - a ^ w) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [norm_mul, hz, mul_one]; exact h2
  · refine d2.trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right h1 ne
  · rw [norm_mul, norm_mul, norm_sub_rev 1]
    have w1 := padicComplex_norm_intCast_le_one₂ (p := p) w
    calc ‖(w : ℂ_[p])‖ * ‖a - 1‖ * ‖a ^ w - 1‖ ≤ 1 * ‖a - 1‖ * ‖a - 1‖ := by gcongr
      _ ≤ ε * ‖a - 1‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right h1 ne

end SenConjugationBound
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology Polynomial
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace HodgeTateBasisOfSen
open SmallSequenceLimit FixedMatricesTower SenOperatorIntertwining SenDataBlock SenMatrixLift SenRestriction SenDualCharpoly SenDiagonalNorm SenConjugationBound

variable {n : ℕ}

theorem fix_R {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (δ : Γ p) :
    ∃ F' : Subgroup (Γ p), IsOpen (F' : Set (Γ p)) ∧
      ∀ g ∈ F', ∀ u ∈ H, ((ρ u).val.map (W.cI δ)).map (σC g) = (ρ u).val.map (W.cI δ) := by
  obtain ⟨F, Fo, Ff⟩ := W.fix_fld hρ
  refine ⟨F.comap (MulAut.conj δ).toMonoidHom,
    Fo.preimage ((continuous_const.mul continuous_id).mul continuous_const), fun g hg u hu => ?_⟩
  ext i j
  have h1 : (δ * g * δ⁻¹) ((ρ u).val i j) = (ρ u).val i j :=
    congrFun (congrFun (Ff _ hg u hu) i) j
  have h2 : g (δ⁻¹ ((ρ u).val i j)) = δ⁻¹ ((ρ u).val i j) := by
    have := congrArg (δ⁻¹ : Γ p) h1
    simpa [AlgEquiv.mul_apply] using this
  have h3 : σC g ((δ⁻¹ ((ρ u).val i j) : Qp p) : ℂ_[p]) = ((δ⁻¹ ((ρ u).val i j) : Qp p) : ℂ_[p]) := by
    rw [σC_coe, h2]
  exact h3

theorem law_hodgeBasis_of_isSen (hC : NormalisedTracesExist p) (H : Subgroup (Γ p)) (ρ : LRep p n) (δ : Γ p) (w : Fin n → ℤ)
    (hρ : IsRepL H ρ) (hw : Function.Injective w) (h : IsSen ρ δ (wPol w)) : W.HasWeightEigenbasis₂ ρ δ w := by
  obtain ⟨Θ, so, hP⟩ := h
  obtain ⟨U₀, M, V, sv, d⟩ := senOp_iff.1 so
  have hc : (-Θ).charpoly = ∏ l, (Polynomial.X - Polynomial.C (w l : Qp p)) := by
    refine Polynomial.map_injective (δ : Qp p →+* Qp p) δ.injective ?_
    rw [← hP, wPol, Polynomial.map_prod]
    simp
  have hdi : Function.Injective fun l => (w l : Qp p) := fun a b e => hw (Int.cast_injective e)
  obtain ⟨N, hN⟩ := diag_of (-Θ) _ hdi hc
  obtain ⟨Z, Zo, Zf⟩ := W.fix_mat N.val
  set Nk : GL (Fin n) ℂ_[p] := GeneralLinearGroup.map padicAlgClosureEmbedding N with hNk
  have hNv : Nk.val = N.val.map padicAlgClosureEmbedding := rfl
  have fixN : ∀ g ∈ Z, Nk.val.map (σC g) = Nk.val := fun g hg => by
    ext i j
    exact (σC_coe g _).trans (congrArg _ (Zf g hg i j))
  obtain ⟨F', F'o, fR⟩ := fix_R hρ δ
  set Y : Subgroup (Γ p) := U₀ ⊓ Z ⊓ F' ⊓ H with hY
  have Yo : IsOpen (Y : Set (Γ p)) := ((sv.op.inter Zo).inter F'o).inter hρ.1
  set D : Fin n → ℂ_[p] := fun l => -(w l : ℂ_[p]) with hD
  have hDi : Function.Injective D := fun a b e => hw (Int.cast_injective (neg_injective e))
  have eD : Nk⁻¹.val * Θ.map padicAlgClosureEmbedding * Nk.val = diagonal D := by
    have h1 := congrArg (·.map padicAlgClosureEmbedding) hN
    simp only [Matrix.map_mul] at h1
    have e1 : (-Θ).map padicAlgClosureEmbedding = -(Θ.map padicAlgClosureEmbedding) := by ext i j; simp
    have e2 : (diagonal fun l => (w l : Qp p)).map padicAlgClosureEmbedding = -diagonal D := by
      rw [Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_neg]
      funext l
      simp
    rw [e1, e2, ← hNv, Matrix.neg_mul, Matrix.mul_neg, neg_inj] at h1
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
    simp
  set T : Γ p → Matrix (Fin n) (Fin n) ℂ_[p] := fun g => Nk⁻¹.val * (V g).map padicAlgClosureEmbedding * Nk.val with hT
  have sT : IsSenMatrixPair Y T (diagonal D) := by
    rw [← eD]
    exact isSenMatrixPair_conj (isSenMatrixPair_of_le sv Yo (fun g hg => hg.1.1.1) fun _ _ => rfl) Nk fun g hg => fixN g hg.1.1.2
  set A : GL (Fin n) ℂ_[p] := M * Nk with hA
  set R : Γ p → Matrix (Fin n) (Fin n) ℂ_[p] := fun g => (ρ g).val.map (W.cI δ) with hR
  have eA : ∀ g ∈ Y, R g * A.val.map (σC g) = A.val * T g := fun g hg => by
    have : A.val = M.val * Nk.val := rfl
    have h1 : Nk.val * Nk⁻¹.val = 1 := by simp
    rw [this, Matrix.map_mul, fixN g hg.1.1.2, ← Matrix.mul_assoc, d g hg.1.1.1]
    simp only [hT, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc M.val Nk.val Nk⁻¹.val, h1, Matrix.mul_one]
  have Rmul : ∀ g ∈ Y, ∀ h ∈ Y, R (g * h) = R g * (R h).map (σC g) := fun g hg h hh => by
    rw [fR g hg.1.2 h hh.2]
    simp only [hR, hρ.2.1 g hg.2 h hh.2, Units.val_mul, Matrix.map_mul]
  have Tm : ∀ g ∈ Y, ∀ h ∈ Y, T (g * h) = T g * T h := fun g hg h hh =>
    t_mul eA Rmul (fun a ha b hb => sT.fx b hb a ha) hg hh
  have Tdiag : ∀ g ∈ Y, T g = diagonal fun l => T g l l := fun g hg =>
    diag_comm hDi (comm_D hC sT Tm hg)
  have T1 : T 1 = 1 := by
    obtain ⟨W₁, o, l, -, e⟩ := sT.near one_pos
    exact e 1 W₁.one_mem chi_one
  have key : ∀ l, ∃ Q : Subgroup (Γ p), IsOpen (Q : Set (Γ p)) ∧ ∀ g ∈ Q, T g l l * chC g ^ w l = 1 := by
    intro l
    set f : Γ p → ℂ_[p] := fun g => T g l l * chC g ^ w l with hf
    have ha : ∀ ε : ℝ, 0 < ε → ∃ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) ∧
        ∀ g ∈ U', ‖f g - 1‖ ≤ ε * ‖chC g - 1‖ := fun ε hε => by
      obtain ⟨U₁, o, a⟩ := sT.ap ε hε
      obtain ⟨m, hm⟩ := small_chi (p := p) hε zero_le_one
      refine ⟨U₁ ⊓ CyclotomicLevelSubgroup₂ p m, o.inter (CyclotomicGenerator.isOpen_cyclotomicLevelSubgroup₂ m), fun g hg => ?_⟩
      refine f_bound (norm_cyclotomicComplex g) (w l) (by simpa using hm g hg.2) ?_
      have := a g hg.1 l l
      simpa [hD] using this
    obtain ⟨U₁, o₁, a₁⟩ := ha 1 one_pos
    have hp : (1 : ℝ) < p := CyclotomicGenerator.one_lt_p
    have z2 : ∀ g ∈ CyclotomicLevelSubgroup₂ p 2, ‖chC g - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun g hg => by
      rw [norm_cyclotomicComplex_sub_one]
      have e : (p : ℝ) ^ (-((2 : ℕ) : ℤ)) = (p : ℝ)⁻¹ ^ 2 := by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
      exact le_trans hg (le_of_eq e)
    refine ⟨Y ⊓ U₁ ⊓ CyclotomicLevelSubgroup₂ p 2, (Yo.inter o₁).inter (CyclotomicGenerator.isOpen_cyclotomicLevelSubgroup₂ 2), ?_⟩
    refine char_one ((Yo.inter o₁).inter (CyclotomicGenerator.isOpen_cyclotomicLevelSubgroup₂ 2)) (fun g hg h hh => ?_) ?_ (fun g hg => ?_) ha
    · show T (g * h) l l * chC (g * h) ^ w l = (T g l l * chC g ^ w l) * (T h l l * chC h ^ w l)
      rw [Tm g hg.1.1 h hh.1.1, Tdiag g hg.1.1, Tdiag h hh.1.1, Matrix.diagonal_mul_diagonal, cyclotomicComplex_mul,
        mul_zpow]
      simp only [Matrix.diagonal_apply_eq]
      ring
    · have : chC (1 : Γ p) = 1 := by simp [chC, G.eC, cyclotomicCharacter_map_one]
      show T 1 l l * chC 1 ^ w l = 1
      rw [T1, this]
      simp
    · have b2 := z2 g hg.2
      refine ⟨?_, b2⟩
      have := a₁ g hg.1.2
      rw [one_mul] at this
      exact this.trans b2
  choose Q Qo Qf using key
  refine ⟨Y ⊓ ⨅ l, Q l, A, Yo.inter (show IsOpen ((⨅ l, Q l : Subgroup (Γ p)) : Set (Γ p)) by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite Qo),
    fun g hg => ?_⟩
  change R g * _ * _ = _
  rw [eA g hg.1, Matrix.mul_assoc, Tdiag g hg.1, Matrix.diagonal_mul_diagonal]
  have : (fun l => T g l l * G.eC g ^ w l) = fun _ => (1 : ℂ_[p]) := by
    funext l
    simpa using Qf l g (Subgroup.mem_iInf.1 hg.2 l)
  rw [this, Matrix.diagonal_one, Matrix.mul_one]

end HodgeTateBasisOfSen
end
end PhiModuleTheory.T
end
section

namespace PhiModuleTheory.T
open SenDataBlock SenMatrixLift SenRestriction SenDualCharpoly SenOfHodgeTateBasis HodgeTateBasisOfSen

theorem senPolynomial_laws (p : ℕ) [Fact p.Prime] : NormalisedTracesExist p → TwistPerturbation p → DecompletionOverLambda p → SenDerivativeAtOne p → SenPolynomialLaws p := fun hC hW hD hL =>
  { ex := fun _ H ρ δ h => law_ex hC hD hL H ρ δ h
    uq := fun _ ρ δ P P' h h' => senPolynomial_unique hC hW ρ δ P P' h h'
    res := fun _ U ρ ρ' X s δ P hU e _ h => law_res U ρ ρ' X s δ P hU e h
    dep := fun _ H ρ δ P hρ s hs => law_dep H ρ δ P hρ s hs
    isSen_of_hodgeBasis := fun _ ρ δ w h => law_isSen_of_hodgeBasis ρ δ w h
    hodgeBasis_of_isSen := fun _ H ρ δ w hρ hw h => law_hodgeBasis_of_isSen hC H ρ δ w hρ hw h
    blk := fun _ _ H ρ ρ₁ ρ₂ δ P P₁ P₂ hρ hB h h₁ h₂ => law_blk hC hW H ρ ρ₁ ρ₂ δ P P₁ P₂ hρ hB h h₁ h₂
    twist := fun _ U ρ τ c δ P hU e h => law_twist U ρ τ c δ P hU e h
    dual := fun _ U ρ τ δ P hU e h => law_dual U ρ τ δ P hU e h }

end PhiModuleTheory.T
end
