import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical

namespace MLieCount

lemma charpoly_idem {κ : Type} [Field κ] {g : ℕ} (D : Matrix (Fin g) (Fin g) κ) (h : D * D = D) :
    ∃ s : ℕ, D.charpoly = (X - 1) ^ D.rank * X ^ s := by
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin' D)) (Matrix.toLin' D) :=
    { map_mem := fun x => LinearMap.mem_range_self _ x
      map_id := by
        rintro _ ⟨x, rfl⟩
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h] }
  refine ⟨Module.finrank κ (LinearMap.ker (Matrix.toLin' D)), ?_⟩
  rw [← Matrix.charpoly_toLin']
  conv_lhs => rw [hp.eq_conj_prodMap]
  rw [LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, LinearMap.charpoly_zero, ← Module.End.one_eq_id, LinearMap.charpoly_one]
  rfl

lemma count_one {κ : Type} [Field κ] {g : ℕ} (w : Fin g → κ) (r s : ℕ) (h : ∏ i, (X - C (w i)) = (X - 1) ^ r * X ^ s) :
    r = Nat.card {i // w i = 1} := by
  have h1 : (∏ i, (X - C (w i))).roots = Finset.univ.val.map w := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map w), Multiset.map_map]
    rfl
  have h2 : ((X - 1) ^ r * X ^ s : κ[X]).roots.count 1 = r := by
    rw [← C_1, roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ X_ne_zero)), roots_pow, roots_X_sub_C, roots_X_pow]
    simp
  rw [← h2, ← h, h1, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [eq_comm (a := (1 : κ))]
  rfl

end MLieCount

open MLieCount in
theorem lie_count : St_lie_count := by
  intro R N _ _ _ _ 𝔓 f g D w hf hch hw hD
  obtain ⟨s, hs⟩ := charpoly_idem _ hD
  let v := 𝔓.valuation N
  let V := v.valuationSubring
  let f' : R →+* V := f.codRestrict V fun x => (hf x).1
  have hw1 : ∀ i, v (w i) ≤ 1 := fun i => by
    rcases hw i with h | h
    · exact h.le
    · have := v.map_add_le h.le (le_of_eq v.map_one)
      rwa [sub_add_cancel] at this
  let w' : Fin g → V := fun i => ⟨w i, hw1 i⟩
  have : IsLocalHom f' := ⟨fun x hx => by
    by_contra hn
    have h1 : f' x ∈ IsLocalRing.maximalIdeal V := (Valuation.mem_maximalIdeal_iff N v).2 ((hf x).2.2 hn)
    exact h1 hx⟩
  have h1 : D.charpoly.map f' = ∏ i, (X - C (w' i)) := by
    apply Polynomial.map_injective V.subtype Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod, ← Matrix.charpoly_map]
    simp only [Polynomial.map_sub, map_X, map_C]
    exact hch
  have h2 : ∏ i, (X - C (IsLocalRing.residue V (w' i))) = (X - 1) ^ (D.map (IsLocalRing.residue R)).rank * X ^ s := by
    have h3 := congrArg (Polynomial.map (IsLocalRing.ResidueField.map f')) hs
    rw [Matrix.charpoly_map, Polynomial.map_map, IsLocalRing.ResidueField.map_comp_residue, ← Polynomial.map_map, h1, Polynomial.map_prod] at h3
    simpa using h3
  rw [count_one _ _ _ h2]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  rw [← sub_eq_zero, ← map_one (IsLocalRing.residue V), ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl

namespace MLieCount

lemma norm_eq {E N : Type} [Field E] [NumberField E] [Field N] [NumberField N] [IsGalois ℚ N] (φ₀ : E →+* N) (x : E) :
    ((Algebra.norm ℚ x : ℚ) : N) = ∏ φ : E →+* N, φ x := by
  have hs : ∀ y : E, ((minpoly ℚ y).map (algebraMap ℚ N)).Splits := fun y => by
    rw [← minpoly.algHom_eq φ₀.toRatAlgHom φ₀.injective y]
    exact Normal.splits inferInstance _
  apply (algebraMap N (AlgebraicClosure N)).injective
  have h := Algebra.norm_eq_prod_embeddings ℚ (AlgebraicClosure N) x
  rw [eq_ratCast] at h
  rw [map_ratCast, h, map_prod]
  exact (Fintype.prod_equiv ((RingHom.equivRatAlgHom E N).trans
    (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (AlgebraicClosure N) N hs)) _ _ fun _ => rfl).symm

end MLieCount

open MLieCount in
theorem norm_valuation : St_norm_valuation := by
  intro E N _ _ _ _ _ 𝔓 φ₀ Q a hQ hc ha h₀ h₁
  set v := 𝔓.valuation N
  have term : ∀ (φ : E →+* N) (i : ℕ), v (φ ((-1) ^ i * Q.coeff (Q.natDegree - i) * a ^ i * (1 - a) ^ (Q.natDegree - i))) =
      v (φ (Q.coeff (Q.natDegree - i))) * v (φ a) ^ i * v (1 - φ a) ^ (Q.natDegree - i) := fun φ i => by
    simp [Valuation.map_neg]
  have other : ∀ φ : E →+* N, φ ≠ φ₀ → v (φ (twisted Q a (1 - a))) = 1 := fun φ hφ => by
    have hb := v.map_one_sub_of_lt (ha φ hφ)
    have h0 : v (φ ((-1) ^ 0 * Q.coeff (Q.natDegree - 0) * a ^ 0 * (1 - a) ^ (Q.natDegree - 0))) = 1 := by
      rw [term, hb, Nat.sub_zero, hQ.coeff_natDegree]
      simp
    rw [twisted, map_sum, v.map_sum_eq_of_lt (j := 0) (by simp), h0]
    intro i hi
    have hi0 : i ≠ 0 := by simpa using (Finset.mem_sdiff.1 hi).2
    rw [h0, term, hb, one_pow, mul_one]
    exact (mul_le_of_le_one_left' (hc φ _)).trans_lt (pow_lt_one' (ha φ hφ) hi0)
  have main : v (φ₀ (twisted Q a (1 - a))) = v (φ₀ (Q.coeff 0)) := by
    have hb : v (1 - φ₀ a) = v (φ₀ a - 1) := v.map_sub_swap _ _
    have ha1 : v (φ₀ a) = 1 := by
      have := v.map_one_sub_of_lt (hb.trans_lt h₀)
      rwa [sub_sub_cancel] at this
    have h0 : v (φ₀ ((-1) ^ Q.natDegree * Q.coeff (Q.natDegree - Q.natDegree) * a ^ Q.natDegree * (1 - a) ^ (Q.natDegree - Q.natDegree))) =
        v (φ₀ (Q.coeff 0)) := by
      rw [term, ha1, Nat.sub_self]
      simp
    rw [twisted, map_sum, v.map_sum_eq_of_lt (j := Q.natDegree) (by simp), h0]
    intro i hi
    have hi1 : i < Q.natDegree + 1 := Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1
    have hi0 : i ≠ Q.natDegree := by simpa using (Finset.mem_sdiff.1 hi).2
    rw [h0, term, hb, ha1, one_pow, mul_one]
    refine lt_of_le_of_lt ((mul_le_of_le_one_left' (hc φ₀ _)).trans ?_) h₁
    exact pow_le_of_le_one zero_le h₀.le (by omega)
  rw [norm_eq φ₀, map_prod, Finset.prod_eq_single φ₀ (fun φ _ hφ => other φ hφ) (by simp), main]

namespace MLieCount

lemma det_twisted {k : Type} [Field k] {n : ℕ} (s : Matrix (Fin n) (Fin n) k) (α β : k) :
    (α • s + β • (1 : Matrix (Fin n) (Fin n) k)).det = twisted s.charpoly α β := by
  have hn : s.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [twisted, hn]
  rcases eq_or_ne α 0 with rfl | hα
  · have h1 : s.charpoly.coeff n = 1 := by
      have := s.charpoly_monic.coeff_natDegree
      rwa [hn] at this
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    simp [h1]
  · have h1 : α • s + β • (1 : Matrix (Fin n) (Fin n) k) = (-α) • (Matrix.scalar (Fin n) (β / (-α)) - s) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
        field_simp
        ring
      · simp [hij]
    rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly, Polynomial.eval_eq_sum_range, hn, Fintype.card_fin, Finset.mul_sum,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi'
    have hα' : (-α) ^ m ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hα)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, div_pow, pow_add, neg_pow α i]
    field_simp

lemma twisted_map {E k : Type} [Field E] [Field k] (ψ : E →+* k) (Q : E[X]) (a b : E) :
    twisted (Q.map ψ) (ψ a) (ψ b) = ψ (twisted Q a b) := by
  simp [twisted, Polynomial.natDegree_map]

lemma norm_eq_closed {E k : Type} [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (x : E) :
    ((Algebra.norm ℚ x : ℚ) : k) = ∏ ψ : E →+* k, ψ x := by
  have h := Algebra.norm_eq_prod_embeddings ℚ k x
  rw [eq_ratCast] at h
  rw [h]
  exact (Fintype.prod_equiv (RingHom.equivRatAlgHom E k) _ _ fun _ => rfl).symm

end MLieCount

open MLieCount in
theorem det_parts (h₁ : St_eigenspaces) : St_det_parts := by
  intro E k _ _ _ _ _ N d z u Q a b h
  obtain ⟨-, π, hsum, hmul, -, hπ⟩ := h₁ E k N z
  have h' : ∀ ψ : E →+* k, ∃ (s : Matrix (Fin Q.natDegree) (Fin Q.natDegree) k) (j : (Fin d → Fin Q.natDegree → k) →ₗ[k] (Fin N → k)),
      Function.Injective j ∧ LinearMap.range j = part z ψ ∧ (∀ x, j (fun i => s *ᵥ x i) = u *ᵥ j x) ∧ s.charpoly = Q.map ψ := fun ψ => by
    obtain ⟨n, s, j, h⟩ := h ψ
    have hn : n = Q.natDegree := by
      rw [← Polynomial.natDegree_map ψ, ← h.2.2.2, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    subst hn
    exact ⟨s, j, h⟩
  choose s j hinj hrange hu hs using h'
  have hmem : ∀ ψ x, j ψ x ∈ part z ψ := fun ψ x => hrange ψ ▸ LinearMap.mem_range_self _ x
  let J : ((E →+* k) → Fin d → Fin Q.natDegree → k) →ₗ[k] (Fin N → k) := ∑ ψ, (j ψ).comp (LinearMap.proj ψ)
  have hJ : ∀ x, J x = ∑ ψ, j ψ (x ψ) := fun x => by simp [J]
  have hproj : ∀ φ x, π φ *ᵥ J x = j φ (x φ) := fun φ x => by
    rw [hJ, Matrix.mulVec_sum, Finset.sum_eq_single φ _ (by simp), ((hπ φ).2 _).1 (hmem φ _)]
    intro ψ _ hψ
    rw [← ((hπ ψ).2 _).1 (hmem ψ (x ψ)), Matrix.mulVec_mulVec, hmul, ite_eq_right hψ.symm, Matrix.zero_mulVec]
  have hbij : Function.Bijective J := by
    refine ⟨fun x y hxy => funext fun φ => hinj φ ?_, fun y => ?_⟩
    · rw [← hproj, ← hproj, hxy]
    · have hy : ∀ ψ, ∃ x, j ψ x = π ψ *ᵥ y := fun ψ => by
        rw [← LinearMap.mem_range, hrange, (hπ ψ).2, Matrix.mulVec_mulVec, hmul, ite_eq_left rfl]
      choose x hx using hy
      refine ⟨x, ?_⟩
      simp only [hJ, hx, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  let e := LinearEquiv.ofBijective J hbij
  let t : (E →+* k) → (Fin Q.natDegree → k) →ₗ[k] (Fin Q.natDegree → k) := fun ψ => Matrix.toLin' (ψ a • s ψ + ψ b • 1)
  let T₁ : (E →+* k) → (Fin d → Fin Q.natDegree → k) →ₗ[k] (Fin d → Fin Q.natDegree → k) := fun ψ =>
    LinearMap.pi fun i => (t ψ).comp (LinearMap.proj i)
  let T : ((E →+* k) → Fin d → Fin Q.natDegree → k) →ₗ[k] ((E →+* k) → Fin d → Fin Q.natDegree → k) :=
    LinearMap.pi fun ψ => (T₁ ψ).comp (LinearMap.proj ψ)
  have hz : ∀ ψ c x, (z c).map (Rat.castHom k) *ᵥ j ψ x = ψ c • j ψ x := fun ψ c x => by
    have := hmem ψ x
    rw [part, Submodule.mem_iInf] at this
    exact Module.End.mem_eigenspace_iff.1 (this c)
  have hT : ∀ x, J (T x) = ((z a).map (Rat.castHom k) * u + (z b).map (Rat.castHom k)) *ᵥ J x := fun x => by
    rw [hJ, hJ, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← hu, hz, hz, ← map_smul, ← map_smul, ← map_add]
    congr 1
    funext i
    simp [T, T₁, t]
  have hconj : Matrix.toLin' ((z a).map (Rat.castHom k) * u + (z b).map (Rat.castHom k)) =
      (e : _ →ₗ[k] _) ∘ₗ T ∘ₗ (e.symm : _ →ₗ[k] _) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply]
    exact (hT x).symm
  rw [← LinearMap.det_toLin', hconj, LinearMap.det_conj, LinearMap.det_pi, norm_eq_closed, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [LinearMap.det_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, LinearMap.det_toLin', det_twisted, hs, twisted_map]

end MainClauses.AbelianCuspForms
