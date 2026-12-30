import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.HilbertSchmidtNorm
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.EuclideanLatticeReduction

noncomputable section
namespace ShtukaTheory.Abelian.Order.Lifts
open Matrix Polynomial Submodule
open scoped RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Pol.exists_short (A : Pol ι) (B : Pol κ) (U : Submodule ℝ (Matrix κ ι ℝ)) (hU : ∀ f ∈ U, A.Hom B f) {m : ℤ}
    (pos : 0 < m) (dual : ∀ f ∈ U, (∀ u, intMat ℝ u ∈ U → ∃ k : ℤ, (A.polarisationAdjoint B f * intMat ℝ u).trace = k) →
      ∃ u, (m : ℝ) • A.polarisationAdjoint B f = intMat ℝ u) :
    ∃ b : κ × ι → Matrix κ ι ℤ, (∀ k, intMat ℝ (b k) ∈ U ∧ ‖A.intMatrixToEuclidean B (b k)‖ ≤ 6 ^ Fintype.card (κ × ι) * m) ∧
      ∀ u, intMat ℝ u ∈ U → u ∈ span ℤ (Set.range b) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast pos
  obtain ⟨b, hb, sp⟩ := Lifts.exists_short m0.le (Fintype.card (κ × ι)) (U.map (A.vec B))
    (((U.restrictScalars ℤ).comap (intHom ℝ)).map (A.intMatrixToEuclidean B)) ((finrank_le _).trans finrank_euclideanSpace.le)
    (by rintro _ ⟨u, hu, rfl⟩; exact ⟨_, hu, rfl⟩) ⟨1, one_pos, by rintro _ ⟨u, hu, rfl⟩; exact (hU _ hu).one_le⟩ (by
      rintro _ ⟨f, hf, rfl⟩ int ne
      obtain ⟨u, e⟩ := dual f hf fun u hu => (hU f hf).inner _ ▸ int _ ⟨u, hu, rfl⟩
      have n : ‖B.intMatrixToEuclidean A u‖ = m * ‖A.vec B f‖ := by
        rw [intVec_eq_vec_intMat, ← e, map_smul, norm_smul, (hU f hf).norm_vec_realAdjoint, Real.norm_of_nonneg m0.le]
      exact n ▸ Hom.one_le (e ▸ (hU f hf).hom_polarisationAdjoint.smul m) (norm_pos_iff.1 (n ▸ by positivity)))
  choose u hu e using fun k => (hb k).1
  refine ⟨u ∘ Fintype.equivFin _, fun k => ⟨hu _, (e _).symm ▸ (hb _).2⟩, fun x hx => ?_⟩
  rw [EquivLike.range_comp, mem_span_range_iff_exists_fun]
  obtain ⟨c, h⟩ := (mem_span_range_iff_exists_fun ℤ).1 (sp ⟨x, hx, rfl⟩)
  exact ⟨c, A.intVec_injective B (by simpa only [map_sum, map_smul, e] using h)⟩

theorem trace_proj {F ψ : Matrix ι ι ℤ} {m e} (P : Projector F ψ m e) (u v) :
    (adj ψ ψ (e u) * e v).trace = m * (adj ψ ψ (e u) * v).trace := by
  rw [← P.adj, ← P.symm, P.idem, smul_mul_assoc, trace_smul, smul_eq_mul]

theorem shortSpan : ShortSpan := by
  refine fun g => ⟨36 ^ Fintype.card (HomologyBasisIndex g × HomologyBasisIndex g) + 2, fun w D m e P => ?_⟩
  let A := pol D
  let U : Submodule ℝ (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ) :=
    { carrier := {f | Commute (intMat ℝ D.F) f ∧
        ∀ u, (A.polarisationAdjoint A f * intMat ℝ (e u)).trace = m * (A.polarisationAdjoint A f * intMat ℝ u).trace}
      zero_mem' := by simp [Pol.polarisationAdjoint]
      add_mem' a b := ⟨a.1.add_right b.1, fun u => by
        have a := a.2 u
        have b := b.2 u
        simp only [Pol.polarisationAdjoint, transpose_add, mul_add, add_mul, trace_add] at a b ⊢
        rw [a, b]⟩
      smul_mem' c f a := ⟨a.1.smul_right c, fun u => by simp [Pol.realAdjoint_smul, a.2 u, mul_left_comm]⟩ }
  have mem (u) : intMat ℝ (e u) ∈ U := ⟨(int_mul _ _).symm.trans (by rw [P.commute, int_mul]), fun v => by
    simp only [← Pol.int_adj, ← int_mul, ← int_trace]
    exact_mod_cast trace_proj P u v⟩
  obtain ⟨b, hb, sp⟩ := A.exists_short A U (fun f hf => hom_of_commute_frobenius hf.1) P.pos fun f hf int => by
    choose k hk using fun a b => int _ (mem (single b a 1))
    refine ⟨.of k, Matrix.ext fun a b => .trans ?_ (hk a b)⟩
    rw [hf.2, show intMat ℝ (single b a 1) = single b a 1 by ext; simp [single_apply], trace_mul_single]
    simp
  have m1 : 1 ≤ m := P.pos
  have nn : (0 : ℤ) ≤ 36 ^ Fintype.card (HomologyBasisIndex g × HomologyBasisIndex g) := by positivity
  refine ⟨b, 1, one_pos, one_le_mul_of_one_le_of_one_le (by push_cast; omega) (one_le_pow₀ m1), fun k => ⟨?_, ?_⟩,
    fun u => by simpa using sp _ (mem u)⟩
  · exact int_inj (R := ℝ) (by rw [int_mul, int_mul, (hb k).1.1.eq])
  · have : |nsq D.ψ D.ψ (b k)| ≤ (6 ^ Fintype.card (HomologyBasisIndex g × HomologyBasisIndex g) * m) ^ 2 := by
      rify
      rw [← pol_ψ, (hom_of_commute_frobenius (hb k).1.1).nsq, abs_sq]
      gcongr
      exact (hb k).2
    refine this.trans ?_
    rw [mul_pow, pow_right_comm]
    push_cast
    gcongr <;> first | omega | simp

theorem traceBound : TraceBound := by
  intro h c₀ w g g' A D m e z f f' P hz hf hf'
  have m0 : (0 : ℝ) < m := by exact_mod_cast P.pos
  have he := hom (P.commute (adj D.ψ A.ψ f' * f'))
  have h1 : ‖(pol D).intMatrixToEuclidean (pol D) (adj D.ψ A.ψ f' * f')‖ ≤ ‖(pol D).intMatrixToEuclidean (pol A) f'‖ ^ 2 :=
    ((pol D).inorm_mul_le (pol A) _ _ _).trans_eq (by rw [sq]; exact congrArg (· * _) (hom hf').norm_adj)
  generalize adj D.ψ A.ψ f' * f' = β at he h1
  have h2 : ‖(pol D).intMatrixToEuclidean (pol D) (e β)‖ ≤ m * ‖(pol D).intMatrixToEuclidean (pol D) β‖ := by
    have a := he.inner_eq_trace_adj_mul (e β)
    have b := he.inner_eq_trace_adj_mul β
    rw [pol_ψ] at a b
    rw [trace_proj P, Int.cast_mul, ← b, real_inner_self_eq_norm_sq] at a
    have := real_inner_le_norm ((pol D).intMatrixToEuclidean (pol D) (e β)) ((pol D).intMatrixToEuclidean (pol D) β)
    by_contra! lt
    have : 0 ≤ m * ‖(pol D).intMatrixToEuclidean (pol D) β‖ := by positivity
    nlinarith
  have h3 : ‖(pol D).intMatrixToEuclidean (pol D) z‖ ≤ ‖(pol D).intMatrixToEuclidean (pol D) z‖ ^ 2 := by
    by_cases z0 : (pol D).intMatrixToEuclidean (pol D) z = 0
    · simp [z0]
    · exact le_self_pow₀ ((hom hz).one_le z0) two_ne_zero
  rify
  rw [Matrix.mul_assoc, ← pol_ψ A, ← pol_ψ D, ← (hom hf).inner_eq_trace_adj_mul, (hom hz).nsq, (hom hf).nsq, (hom hf').nsq, abs_sq, abs_sq, abs_sq]
  grw [abs_real_inner_le_norm, (pol A).inorm_mul_le (pol D), (pol D).inorm_mul_le (pol D), h2, h1]
  nth_grw 1 [h3]
  exact le_of_eq (by ring)

def idealBound (n : ℕ) (p : ℝ) : ℝ := 6 ^ (n * n) * detBound n (((n * p) ^ n) ^ 2) + n

def factorBound (n : ℕ) (p : ℝ) : ℝ :=
  (1 + 2 * detBound (n * n * (n * n)) ((idealBound n p ^ 2 + (n * n * (n * n) : ℕ) * idealBound n p ^ 2) ^ 2)) * idealBound n p

theorem Pol.exists_factors [Nonempty ι] (A B : Pol ι) {F : Matrix ι ι ℤ} {p c : ℝ} {θ θ' : Matrix ι ι ℝ} (hp : 1 ≤ p)
    (hF : A.Hom A (intMat ℝ F)) (sF : A.polarisationAdjoint A (intMat ℝ F) * intMat ℝ F = p • 1) (hθ : A.Hom B θ)
    (sθ : A.polarisationAdjoint B θ * θ = c • 1) (inv : θ * θ' = 1)
    (one : ∀ P : Submodule ℤ (Matrix ι ι ℝ), (∀ a ∈ Algebra.adjoin ℝ {intMat ℝ F}, ∀ a' ∈ Algebra.adjoin ℝ {intMat ℝ F},
      ∀ u u', θ * a = intMat ℝ u → a' * θ' = intMat ℝ u' → a * a' ∈ P) → 1 ∈ P) :
    ∃ a a' : (ι × ι) × ι × ι → Matrix ι ι ℤ, ∑ k, a' k * a k = 1 ∧ ∀ k,
      (θ' * intMat ℝ (a k) ∈ Algebra.adjoin ℝ {intMat ℝ F} ∧ A.Hom B (intMat ℝ (a k)) ∧
        ‖A.intMatrixToEuclidean B (a k)‖ ≤ factorBound (Fintype.card ι) p) ∧
      intMat ℝ (a' k) * θ ∈ Algebra.adjoin ℝ {intMat ℝ F} ∧ B.Hom A (intMat ℝ (a' k)) ∧
        ‖B.intMatrixToEuclidean A (a' k)‖ ≤ factorBound (Fintype.card ι) p := by
  set R := Algebra.adjoin ℝ {intMat ℝ F} with hR
  set n := Fintype.card ι with hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have np : 1 ≤ n * p := one_le_mul_of_one_le_of_one_le n1 hp
  have inv' := mul_eq_one_comm.1 inv
  have FR : intMat ℝ F ∈ R := Algebra.self_mem_adjoin_singleton ℝ _
  have poly {a} (ha : a ∈ R) : ∃ q : ℝ[X], aeval (intMat ℝ F) q = a := Algebra.adjoin_mem_exists_aeval _ _ ha
  have homR {a} (ha : a ∈ R) : A.Hom A a := Algebra.commute_of_mem_adjoin_singleton_of_commute ha hF
  have adjR {a} (ha : a ∈ R) : A.polarisationAdjoint A a ∈ R := by
    induction ha using Algebra.adjoin_induction with
    | mem x e =>
      rw [Set.mem_singleton_iff.1 e]
      obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := LinearMap.mulLeft ℝ (⟨_, FR⟩ : R)) (fun x y e => by
        have := congrArg (fun z : R => A.polarisationAdjoint A (intMat ℝ F) * z.1) e
        exact Subtype.ext (smul_right_injective _ (zero_lt_one.trans_le hp).ne' (by simpa [← mul_assoc, sF] using this))) 1
      have := congrArg (fun z : R => A.polarisationAdjoint A (intMat ℝ F) * z.1) e
      have : p • y.1 = A.polarisationAdjoint A (intMat ℝ F) := by simpa [← mul_assoc, sF] using this
      exact this ▸ R.smul_mem y.2 p
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, realAdjoint_smul, realAdjoint_one]; exact R.smul_mem R.one_mem r
    | add x y _ _ a b => simpa [polarisationAdjoint, mul_add, add_mul] using! R.add_mem a b
    | mul x y _ _ a b => rw [A.realAdjoint_mul A]; exact R.mul_mem b a
  have adjθ : A.polarisationAdjoint B θ = c • θ' := by rw [← mul_one (A.polarisationAdjoint B θ), ← inv, ← mul_assoc, sθ, smul_one_mul]
  have adjθ' : θ' * B.polarisationAdjoint A θ' = c⁻¹ • 1 := by
    have : c • (θ' * B.polarisationAdjoint A θ') = 1 := by rw [← smul_mul_assoc, ← adjθ, ← realAdjoint_mul, inv', realAdjoint_one]
    exact (eq_inv_smul_iff₀ (by rintro rfl; simp at this)).2 this
  have one_le : ‖A.intMatrixToEuclidean A 1‖ ≤ n := le_of_sq_le_sq (by
    rw [intVec_eq_vec_intMat, int_one, norm_one_sq]; exact le_self_pow₀ n1 two_ne_zero) (by positivity)
  have F_le : ‖A.intMatrixToEuclidean A F‖ ≤ n * p := le_of_sq_le_sq (by
    rw [← real_inner_self_eq_norm_sq, intVec_eq_vec_intMat, hF.inner, sF, trace_smul, trace_one, smul_eq_mul, mul_comm]
    exact le_self_pow₀ np two_ne_zero) (by positivity)
  have pow_le (k : ℕ) : ‖A.intMatrixToEuclidean A (F ^ k)‖ ≤ (n * p) ^ (k + 1) := by
    induction k with
    | zero => simpa using one_le.trans (le_mul_of_one_le_right (by positivity) hp)
    | succ k ih => rw [pow_succ, pow_succ _ (k + 1)]; grw [A.inorm_mul_le A, ih, F_le]
  have powR (k : ℕ) : intMat ℝ (F ^ k) ∈ R := int_pow (R := ℝ) F k ▸ R.pow_mem FR k
  obtain ⟨d, d0, dle, hd⟩ := exists_denominator (v := fun k : Fin n => A.intMatrixToEuclidean A (F ^ k.1)) (one_le_pow₀ (n := n) np)
    (fun k l => ⟨_, (homR (powR k)).inner_eq_trace_adj_mul _⟩) fun k => (pow_le k).trans (pow_le_pow_right₀ np k.2)
  have den {t} (ht : t ∈ R) (int : ∀ k : ℕ, ∃ m : ℤ, (t * intMat ℝ (F ^ k)).trace = m) : ∃ u, (d : ℝ) • t = intMat ℝ u := by
    obtain ⟨x, e, -⟩ := hd (A.vec A (A.polarisationAdjoint A t)) (by
      obtain ⟨q, e⟩ := poly (adjR ht)
      rw [← e, aeval_eq_aeval_mod_charpoly, aeval_eq_sum_range' (n := n), map_sum]
      · exact sum_mem fun k hk => by
          rw [map_smul, ← int_pow]; exact smul_mem _ _ (subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)
      · refine (natDegree_modByMonic_lt _ (charpoly_monic _) fun e => ?_).trans_eq (charpoly_natDegree_eq_dim _)
        simpa using congrArg natDegree e)
      fun k => by rw [real_inner_comm, intVec_eq_vec_intMat, (homR (adjR ht)).inner, realAdjoint_realAdjoint]; exact int k
    refine ⟨adj A.ψ A.ψ (∑ k, x k • F ^ k.1), ?_⟩
    rw [int_adj, ← A.realAdjoint_realAdjoint A t, ← realAdjoint_smul]
    refine congrArg _ (A.vec_injective A ?_)
    rw [map_smul, Int.cast_smul_eq_zsmul, e, ← intVec_eq_vec_intMat]
    simp only [map_sum, map_smul]
  let U := R.toSubmodule.comap (LinearMap.mulLeft ℝ θ')
  have memU {f} : f ∈ U ↔ θ' * f ∈ R := Iff.rfl
  have homU (f) (hf : f ∈ U) : A.Hom B f := by simpa [← mul_assoc, inv] using hθ.mul (homR hf)
  have adjU {f} (hf : f ∈ U) : A.polarisationAdjoint B f * θ ∈ R := by
    rw [← one_mul f, ← inv, mul_assoc, A.realAdjoint_mul A, mul_assoc, sθ, mul_smul_one]
    exact R.smul_mem (adjR hf) c
  obtain ⟨b, hb, sp⟩ := A.exists_short B U homU d0 fun f hf int => by
    obtain ⟨u, e⟩ := one ((LinearMap.range (intHom ℝ)).comap
        (LinearMap.mulRight ℤ θ' ∘ₗ LinearMap.mulLeft ℤ ((d : ℝ) • (A.polarisationAdjoint B f * θ)))) fun a ha a' _ u u' e e' => by
      obtain ⟨x, hx⟩ := den (R.mul_mem (adjU hf) ha) fun k => by
        have := int (u * F ^ k) (by
          rw [memU, int_mul, ← e, ← mul_assoc, ← mul_assoc, inv', one_mul]; exact R.mul_mem ha (powR k))
        simpa only [int_mul, ← e, mul_assoc] using this
      refine ⟨x * u', (int_mul _ _).trans ?_⟩
      rw [← hx, ← e']; simp [mul_assoc]
    exact ⟨u, .trans (by simp [mul_assoc, inv]) e.symm⟩
  have ble (k) : ‖A.intMatrixToEuclidean B (b k)‖ ≤ idealBound n p := by
    rw [Fintype.card_fin] at dle
    grw [(hb k).2, dle, Fintype.card_prod]
    exact le_add_of_nonneg_right (by positivity)
  have nB : n ≤ idealBound n p := le_add_of_nonneg_left (by unfold detBound; positivity)
  have B1 := n1.trans nB
  have homb (k) := homU _ (hb k).1
  let v (k : (ι × ι) × ι × ι) := adj A.ψ B.ψ (b k.1) * b k.2
  obtain ⟨x, hx, e⟩ := one ((span ℤ (Set.range v)).map (intHom ℝ)) fun a ha a' ha' u u' e e' => by
    refine ⟨u' * u, ?_, (int_mul _ _).trans ?_⟩
    · obtain ⟨x, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 (sp u (by rwa [memU, ← e, ← mul_assoc, inv', one_mul]))
      obtain ⟨y, hy⟩ := (mem_span_range_iff_exists_fun ℤ).1 (sp (adj B.ψ A.ψ u') (by
        rw [memU, int_adj, ← e', B.realAdjoint_mul A, ← mul_assoc, adjθ', smul_one_mul]; exact R.smul_mem (adjR ha') _))
      have : u' = ∑ k, y k • adj A.ψ B.ψ (b k) := by
        rw [show u' = adj A.ψ B.ψ (adj B.ψ A.ψ u') from int_inj (R := ℝ) (by rw [int_adj, int_adj, realAdjoint_realAdjoint]), ← hy]
        simp only [adj, transpose_sum, transpose_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      rw [this, Finset.sum_mul_sum]
      exact sum_mem fun k _ => sum_mem fun l _ => by
        rw [smul_mul_smul_comm]; exact smul_mem _ _ (subset_span ⟨(k, l), rfl⟩)
    · rw [← e, ← e', mul_assoc, ← mul_assoc θ', inv', one_mul]
      obtain ⟨q, rfl⟩ := poly ha
      obtain ⟨q', rfl⟩ := poly ha'
      rw [← map_mul, ← map_mul, mul_comm]
  obtain rfl : x = 1 := int_inj (R := ℝ) (e.trans int_one.symm)
  obtain ⟨y, e, small⟩ := exists_small_combination (v := fun k => A.intMatrixToEuclidean A (v k)) (t := A.intMatrixToEuclidean A 1) (one_le_pow₀ (n := 2) B1)
    (fun k l => ⟨_, Hom.inner_eq_trace_adj_mul (by rw [int_mul]; exact (homb _).adj.mul (homb _)) _⟩)
    (fun k => by grw [A.inorm_mul_le B, (homb _).norm_adj, ble, ble, sq])
    (by simpa only [← Set.range_comp] using! apply_mem_span_image_of_mem_span (A.intMatrixToEuclidean A) hx)
    (one_le.trans (nB.trans (le_self_pow₀ B1 two_ne_zero)))
  simp only [Fintype.card_prod, ← hn] at small
  refine ⟨fun k => b k.2, fun k => y k • adj A.ψ B.ψ (b k.1), A.intVec_injective A ?_, fun k => ⟨⟨(hb _).1, homb _, ?_⟩, ?_, ?_, ?_⟩⟩
  · simpa only [smul_mul_assoc, map_sum, map_smul] using e
  · exact (ble _).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right ((abs_nonneg _).trans (small k))))
  · rw [int_smul', int_adj, smul_mul_assoc]; exact R.smul_mem (adjU (hb _).1) _
  · rw [int_smul']; exact (homb _).adj.smul _
  · rw [map_smul, norm_zsmul ℝ, (homb _).norm_adj, Real.norm_eq_abs]
    exact mul_le_mul (by linarith [small k]) (ble _) (norm_nonneg _) (by linarith [small k, abs_nonneg (y k : ℝ)])

end ShtukaTheory.Abelian.Order.Lifts
