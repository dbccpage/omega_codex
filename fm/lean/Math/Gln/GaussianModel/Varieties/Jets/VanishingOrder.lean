import Gln.GaussianModel.Varieties.Transfer.PolynomialBox

noncomputable section
namespace GaussianVarieties.Jets
open MvPolynomial Finset TensorProduct
open Function hiding eval

theorem pi_induction {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} (P : (∀ i, α i) → Prop) {β : ι → Type} (A : ∀ i, β i → α i) (B : ∀ i, α i)
    (step : ∀ J i, (∀ b, P (update J i (A i b))) → P (update J i (B i))) (h : ∀ b : ∀ i, β i, P fun i => A i (b i)) : P B := by
  suffices ∀ (s : Finset ι) (J : ∀ i, α i), (∀ i ∈ s, J i = B i) → (∀ i ∉ s, ∃ b, J i = A i b) → P J from this univ B (by simp) (by simp)
  intro s
  induction s using Finset.induction with intro J x y
  | empty => choose b q using fun i => y i (notMem_empty i); exact funext q ▸ h b
  | insert i s n ih =>
    refine update_eq_self i J ▸ x i (by simp) ▸ step J i fun b => ih _ (fun l k => by rw [update_of_ne (ne_of_mem_of_not_mem k n), x l (by simp [k])]) fun l k => ?_
    obtain rfl | q := eq_or_ne l i
    exacts [⟨b, update_self ..⟩, by simpa [q, k] using y l]

theorem iSup_update {ι L : Type} [DecidableEq ι] [CompleteLattice L] {α : ι → Type} (F : ∀ i, α i → L) (J : ∀ i, α i) (i a) :
    ⨆ l, F l (update J i a l) = F i a ⊔ ⨆ l ≠ i, F l (J l) := by rw [iSup_split_single _ i]; simp +contextual

section
variable {k A σ : Type} [Field k] [CommRing A] [Algebra k A]

theorem sup_pow_le (I J : Ideal A) {a b n : ℕ} (l : a + b ≤ n + 1) : (I ⊔ J) ^ n ≤ I ^ a ⊔ J ^ b := by
  rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  refine Finset.sup_le fun i _ => (Ideal.mul_le_inf.trans inf_le_left).trans (Ideal.mul_le_inf.trans ?_)
  obtain h | h := le_or_gt a i
  exacts [le_sup_of_le_left (inf_le_of_left_le (Ideal.pow_le_pow_right h)), le_sup_of_le_right (inf_le_of_right_le (Ideal.pow_le_pow_right (by grind)))]

theorem iSup_pow_le [Fintype σ] (I : σ → Ideal A) {n m : ℕ} (l : Fintype.card σ * (n - 1) < m) : (⨆ i, I i) ^ m ≤ ⨆ i, I i ^ n := by
  classical
  simp only [← sup_univ_eq_iSup, ← card_univ] at *
  generalize (univ : Finset σ) = s at *
  induction s using Finset.induction generalizing m with
  | empty => exact Ideal.pow_le_self (by omega)
  | insert i s h ih =>
    rw [card_insert_of_notMem h, add_one_mul] at l
    rw [sup_insert, sup_insert]
    exact (sup_pow_le _ _ (by omega)).trans (sup_le_sup_left (ih (Nat.lt_succ_self _)) (I i ^ n))

def atPoint (x : σ → A) (p : σ → k) : Ideal A := .span (.range fun j => x j - algebraMap k A (p j))

theorem sub_mem_atPoint (x : σ → A) (p : σ → k) (f) : aeval x f - algebraMap k A (eval p f) ∈ atPoint x p := by
  have h (j) := Ideal.Quotient.eq.2 (show _ ∈ atPoint x p from Ideal.subset_span ⟨j, rfl⟩)
  rw [← Ideal.Quotient.eq]
  induction f using MvPolynomial.induction_on <;> simp_all

theorem map_atPoint {B : Type} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (x : σ → A) (p : σ → k) : (atPoint x p).map φ = atPoint (fun j => φ (x j)) p := by
  simp [atPoint, Ideal.map_span, ← Set.range_comp, comp_def]

variable [Fintype σ] [DecidableEq σ]

theorem mem_of_grid (x : σ → A) (s : σ → Finset k) {n m : ℕ} (l : Fintype.card σ * (n - 1) < m) {f} (h : ∀ p ∈ Fintype.piFinset s, f ∈ atPoint x p ^ m) :
    f ∈ ⨆ j, Ideal.span {Polynomial.aeval (x j) (∏ a ∈ s j, (.X - .C a) ^ n : Polynomial k)} := by
  refine pi_induction (fun J => f ∈ ⨆ j, Ideal.span {Polynomial.aeval (R := k) (x j) (J j)}) (fun j (a : s j) => (Polynomial.X - .C a.1) ^ n) _ (fun J j h => ?_) fun p => ?_
  · simp only [iSup_update fun j q => Ideal.span {Polynomial.aeval (R := k) (x j) q}, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton, map_prod] at h ⊢
    exact prod_dvd_of_coprime (fun _ _ _ _ n => (((Polynomial.pairwise_coprime_X_sub_C injective_id n).pow).map (Polynomial.aeval (x j)).toRingHom).map _) fun a m => h ⟨a, m⟩
  · have := h (p ·) (by simp)
    rw [atPoint, Ideal.span_range_eq_iSup] at this
    simpa [Ideal.span_singleton_pow] using iSup_pow_le _ l this

theorem eq_zero_of_grid {s : Finset k} {n m : ℕ} (l : Fintype.card σ * (n - 1) < m) {f : MvPolynomial σ k} (d : f.totalDegree < #s * n)
    (h : ∀ p ∈ Fintype.piFinset fun _ => s, f ∈ atPoint X p ^ m) : f = 0 := by
  have monic : (∏ a ∈ s, (.X - .C a) ^ n : Polynomial k).Monic := Polynomial.monic_prod_of_monic _ _ fun a _ => (Polynomial.monic_X_sub_C a).pow n
  have := Transfer.mem_iSup_leaf (fun _ => monic) (Transfer.mem_box_of_totalDegree fun _ => d) (mem_of_grid X _ l h)
  refine Submodule.iSup_induction _ (motive := (· = 0)) this (fun j g ⟨b, z⟩ => ?_) rfl (by simp +contextual)
  rwa [SetLike.mem_coe, LinearMap.mem_ker, Transfer.remOn_apply, (Polynomial.modByMonic_eq_self_iff (monic.map _)).2, Transfer.eval_along] at z
  exact (Transfer.degree_along_lt b).trans_eq (by rw [monic.degree_map]; simp [Polynomial.degree_prod])

theorem exists_points_domain [IsAlgClosed k] [IsDomain A] (x : σ → A) (onto : Surjective (aeval (R := k) x)) (L : ℕ) : ∃ P : Finset (σ → k), ∀ n > 0,
    ∀ f : MvPolynomial σ k, f.totalDegree ≤ L * n → (∀ p ∈ P, aeval x f ∈ atPoint x p ^ n) → aeval x f = 0 := by
  classical
  have := Algebra.FiniteType.of_surjective _ onto
  obtain ⟨d, g, inj, fin⟩ := exists_finite_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin d) k
  let := g.toAlgebra
  have : Module.Finite B A := fin
  have : IsScalarTower k B A := .of_algHom g
  have := (faithfulSMul_iff_algebraMap_injective B A).2 inj
  obtain ⟨τ, one⟩ : ∃ τ : A →ₗ[B] B, τ 1 ≠ 0 := by
    let := FractionRing.liftAlgebra B (FractionRing A)
    obtain ⟨φ, n⟩ := Module.Projective.exists_dual_ne_zero (FractionRing B) (one_ne_zero (α := FractionRing A))
    have := Module.finitePresentation_of_finite B A
    obtain ⟨τ, s, q⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule (nonZeroDivisors B) (Algebra.linearMap B (FractionRing B))
      (φ.restrictScalars B ∘ₗ (IsScalarTower.toAlgHom B A _).toLinearMap)
    exact ⟨τ, fun z => by simpa [z, n, Submonoid.smul_def] using (LinearMap.congr_fun q 1).symm⟩
  obtain ⟨r, c, span⟩ := Module.Finite.exists_fin (R := B) (M := A)
  choose M hM using fun j i => (Submodule.mem_span_range_iff_exists_fun B).1 (span.ge (Submodule.mem_top (x := x j * c i)))
  obtain ⟨D, big⟩ := (Filter.eventually_all.2 fun i => (Filter.eventually_ge_atTop (τ (c i)).totalDegree).and <|
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun l => Filter.eventually_ge_atTop (M j i l).totalDegree).exists
  have degree (f : MvPolynomial σ k) (i) : (τ (aeval x f * c i)).totalDegree ≤ D * f.totalDegree + D := by
    have (s : Multiset σ) : ∀ i, (τ ((s.map x).prod * c i)).totalDegree ≤ D * s.card + D := by
      induction s using Multiset.induction with intro i
      | empty => simpa using (big i).1
      | cons j s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (x j), mul_assoc, ← hM, mul_sum, map_sum]
        refine totalDegree_finsetSum_le fun l _ => ?_
        rw [mul_smul_comm, map_smul, Multiset.card_cons]
        exact (totalDegree_mul ..).trans (by linarith [ih l, (big i).2 j l])
    rw [aeval_def, eval₂_eq, sum_mul, map_sum]
    refine totalDegree_finsetSum_le fun m h => ?_
    rw [mul_assoc, ← Algebra.smul_def, τ.map_smul_of_tower]
    refine (totalDegree_smul_le ..).trans (le_trans (by simp [prod_multiset_map_count]) ((this m.toMultiset i).trans ?_))
    gcongr; exact m.card_toMultiset.trans_le (le_totalDegree h)
  choose Q monic root using fun j => Algebra.IsIntegral.isIntegral (R := B) (x j)
  obtain ⟨E, le⟩ := Finite.exists_le fun j => (Q j).natDegree
  let N := Fintype.card σ * E * (d + 1) + 1
  obtain ⟨s, size⟩ := Infinite.exists_subset_card_eq k (D * N * L + D + 1)
  refine ⟨(Fintype.piFinset fun _ : Fin d => s).biUnion fun q => Fintype.piFinset fun j => ((Q j).map (eval q)).roots.toFinset, fun n pos f l h => by_contra fun z => ?_⟩
  obtain ⟨b, nz, a, q⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := B) (aeval x f ^ N)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ z))
  refine mul_ne_zero nz one ((τ.map_smul b 1).symm.trans ?_)
  rw [← Algebra.algebraMap_eq_smul_one, q, ← map_pow]
  refine LinearMap.congr_fun (LinearMap.ext_on_range (f := τ ∘ₗ .mulLeft B _) (g := 0) span fun i => eq_zero_of_grid (s := s) (n := n) (m := (d + 1) * n)
    (by simp; nlinarith [n.sub_le 1]) ((degree _ i).trans_lt ?_) fun q m => ?_) a
  · grw [totalDegree_pow, l, size]; nlinarith
  suffices aeval x (f ^ N) ∈ (atPoint X q ^ ((d + 1) * n)).map (algebraMap B A) from
    (Ideal.mul_top _).le (Submodule.smul_top_le_comap_smul_top _ τ ((Ideal.smul_top_eq_map _).ge (Ideal.mul_mem_right _ _ this)))
  refine SetLike.le_def.1 (iSup_le fun j => (Ideal.span_singleton_le_iff_mem _).2 ?_) (mem_of_grid x _ (n := E * ((d + 1) * n)) (m := n * N)
    (by grw [Nat.sub_le]; simp only [N]; nlinarith) fun p k => by rw [map_pow, pow_mul]; exact Ideal.pow_mem_pow (h p (mem_biUnion.2 ⟨q, m, k⟩)) N)
  rw [prod_pow, pow_mul _ E, map_pow, Ideal.map_pow]
  refine Ideal.pow_mem_pow (Ideal.mem_of_dvd _ (map_dvd (Polynomial.aeval (x j)) (a := (Q j).map (eval q)) ?_) ?_) _
  · conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((monic j).map (eval q)), prod_multiset_map_count]
    rw [← prod_pow]
    exact prod_dvd_prod_of_dvd _ _ fun _ _ => pow_dvd_pow _ ((Multiset.count_le_card ..).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (le j))))
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_zero (Ideal.Quotient.mk _), ← root j, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun b => (Ideal.Quotient.eq.2 (by
      simpa only [map_sub, aeval_X_left_apply, IsScalarTower.algebraMap_eq k B A] using! Ideal.mem_map_of_mem (algebraMap B A) (sub_mem_atPoint X q b))).symm

omit [Fintype σ] [DecidableEq σ] in
theorem mem_of_mul_mem {I : Ideal A} {y f : A} {c : k} (n : c ≠ 0) (h : y - algebraMap k A c ∈ I.radical) (m : y * f ∈ I) : f ∈ I := by
  have := IsNilpotent.isUnit_add_right_of_commute (h.imp fun n h => (map_pow ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
    ((n.isUnit.map (algebraMap k A)).map (Ideal.Quotient.mk I)) (.all ..)
  rw [← map_add, sub_add_cancel] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 (this.mul_right_eq_zero.1 (Ideal.Quotient.eq_zero_iff_mem.2 m))

theorem exists_points_ideal [IsAlgClosed k] (I : Ideal (MvPolynomial σ k)) (L : ℕ) : ∃ P : Finset (σ → k), (∀ p ∈ P, p ≠ 0 ∧ ∀ f ∈ I, eval p f = 0) ∧ ∀ n > 0,
    ∀ f : MvPolynomial σ k, f.totalDegree ≤ L * n → (∀ p ∈ P, f ∈ atPoint X p ^ n ⊔ I) → ∀ q ≠ 0, (∀ f ∈ I, eval q f = 0) → eval q f = 0 := by
  classical
  have mk (J : Ideal (MvPolynomial σ k)) := aeval_unique (Ideal.Quotient.mkₐ k J)
  choose P hP using fun J : I.minimalPrimes => have := J.2.isPrime; 
    exists_points_domain (k := k) (Ideal.Quotient.mkₐ k J.1 ∘ X) (by rw [← mk]; exact Ideal.Quotient.mk_surjective) (L + 1)
  have := (I.finite_minimalPrimes_of_isNoetherianRing).fintype
  refine ⟨{p ∈ univ.biUnion P | _}, fun _ m => (mem_filter.1 m).2, fun n pos f l h q nz zero => ?_⟩
  obtain ⟨j, nz : q j ≠ 0⟩ := Function.ne_iff.1 nz
  have := RingHom.ker_isPrime (eval q)
  obtain ⟨J, min, le⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker (eval q)) zero
  simp only [← mk] at hP
  suffices X j ^ n * f ∈ J by simpa [nz] using le this
  refine Ideal.Quotient.eq_zero_iff_mem.1 (hP ⟨J, min⟩ n pos _ ((totalDegree_mul ..).trans (by simp; linarith)) fun p m => ?_)
  suffices X j ^ n * f ∈ atPoint X p ^ n ⊔ I by
    rw [comp_def, ← map_atPoint, ← Ideal.map_pow]
    exact Ideal.mem_quotient_iff_mem_sup.2 (sup_le_sup_left min.le _ this)
  obtain rfl | z := eq_or_ne p 0
  · exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (show X j ∈ atPoint (X (R := k)) (0 : σ → k) from Ideal.subset_span ⟨j, by simp⟩) n))
  by_cases! zero : ∀ f ∈ I, eval p f = 0
  · exact Ideal.mul_mem_left _ _ (h p (mem_filter.2 ⟨mem_biUnion.2 ⟨_, mem_univ _, m⟩, z, zero⟩))
  obtain ⟨g, m, z⟩ := zero
  exact mem_of_mul_mem z ⟨n, Ideal.mem_sup_left (Ideal.pow_mem_pow (sub_mem_atPoint X p g) n)⟩ (Ideal.mem_sup_right (I.mul_mem_right _ (by simpa)))

end

set_option maxHeartbeats 800000 in
theorem eval_eq_zero_of_blocks {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {σ β : ι → Type} (I : ∀ i, β i → Ideal (MvPolynomial (σ i) k)) (q : ∀ i, σ i → k)
    {g : ι → ℤ} (one : ∀ i (f : MvPolynomial (σ i) k), f.totalDegree ≤ (g i).toNat → (∀ b, f ∈ I i b) → eval (q i) f = 0) {f : MvPolynomial (Σ i, σ i) k}
    (hf : f.IsWeightedHomogeneous (fun v => Pi.single v.1 1) g) (h : ∀ b : ∀ i, β i, f ∈ ⨆ i, (I i (b i)).map (rename (R := k) (Sigma.mk i))) :
    eval (fun v => q v.1 v.2) f = 0 := by
  let F (i) (J : Ideal (MvPolynomial (σ i) k)) := J.map (rename (R := k) (Sigma.mk (β := σ) i))
  have le : ⨆ i, F i (RingHom.ker (eval (q i))) ≤ RingHom.ker (eval fun v : Σ i, σ i => q v.1 v.2) :=
    iSup_le fun i => Ideal.map_le_iff_le_comap.2 fun p z => by simpa [eval_rename] using! z
  refine le
    (pi_induction (fun J => f ∈ ⨆ i, F i (J i)) I _ (fun J i h => ?_) h)
  simp only [iSup_update F] at h ⊢
  set K := ⨆ l ≠ i, F l (J l)
  obtain ⟨Q, _, _, π, ker⟩ : ∃ (Q : Type) (_ : CommRing Q) (_ : Algebra k Q) (π : MvPolynomial (Σ i, σ i) k →ₐ[k] Q),
    ∀ {f}, π f = 0 ↔ f ∈ F i (RingHom.ker (eval (q i))) ⊔ K := ⟨_, _, _, Ideal.Quotient.mkₐ k _, Ideal.Quotient.eq_zero_iff_mem⟩
  let θ : MvPolynomial (Σ i, σ i) k →ₐ[k] Q ⊗[k] MvPolynomial (σ i) k :=
    aeval fun v : Σ i, σ i => update (β := fun l => σ l → Q ⊗[k] MvPolynomial (σ i) k) (fun l j => π (X ⟨l, j⟩) ⊗ₜ 1) i (1 ⊗ₜ X ·) v.1 v.2
  have same : θ.comp (rename (Sigma.mk i)) = Algebra.TensorProduct.includeRight := algHom_ext (by simp [θ])
  have other (l) (n : l ≠ i) : θ.comp (rename (Sigma.mk l)) = Algebra.TensorProduct.includeLeft.comp (π.comp (rename (Sigma.mk l))) := algHom_ext (by simp [θ, n])
  let ε := Algebra.TensorProduct.productMap (.id k Q) ((Algebra.ofId k Q).comp (aeval (q i)))
  have back : ε.comp θ = π := algHom_ext fun ⟨l, j⟩ => by
    obtain rfl | n := eq_or_ne l i
    · have : π (rename (Sigma.mk l) (X j - C (q l j))) = 0 := ker.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (by simp)))
      symm; simpa [θ, ε, sub_eq_zero] using this
    · simp [θ, ε, n]
  refine ker.1 ((Module.forall_dual_apply_eq_zero_iff k (π f)).1 fun φ => ?_)
  let ψ : Q ⊗[k] MvPolynomial (σ i) k →ₗ[k] _ := lift (LinearMap.lsmul k (MvPolynomial (σ i) k) ∘ₗ φ)
  refine .trans ?_ (one i (ψ (θ f)) ?_ fun b => ?_)
  · rw [← back]
    exact LinearMap.congr_fun (ext' (by simp [ε, ψ, ← Algebra.commutes, ← Algebra.smul_def, mul_comm (φ _)]) : φ ∘ₗ ε.toLinearMap = (aeval (q i)).toLinearMap ∘ₗ ψ) (θ f)
  · have (m : (Σ i, σ i) →₀ ℕ) : ∃ a p, θ (monomial m 1) = a ⊗ₜ p ∧ totalDegree p ≤ m.weight (fun v => (Pi.single v.1 1 : ι → ℤ)) i := by
      induction m using Finsupp.induction_linear with
      | zero => exact ⟨1, 1, θ.map_one, by simp⟩
      | add m n a b =>
        obtain ⟨a, p, x, l⟩ := a; obtain ⟨b, q, y, k⟩ := b
        exact ⟨a * b, p * q, by rw [← Algebra.TensorProduct.tmul_mul_tmul, ← x, ← y, ← map_mul]; simp, by grw [totalDegree_mul]; simpa using add_le_add l k⟩
      | single v n =>
        obtain ⟨l, j⟩ := v
        obtain rfl | k := eq_or_ne l i
        exacts [⟨1, X j ^ n, by simp [← X_pow_eq_monomial, θ, Finsupp.weight_single]⟩, ⟨π (X ⟨l, j⟩) ^ n, 1, by simp [← X_pow_eq_monomial, θ, Finsupp.weight_single, k]⟩]
    rw [f.as_sum, map_sum, map_sum]
    refine totalDegree_finsetSum_le fun m n => ?_
    obtain ⟨a, p, x, l⟩ := this m
    rw [hf (mem_support_iff.1 n)] at l
    rw [← mul_one (f.coeff m), ← smul_eq_mul, map_smul, map_smul, map_smul, x]
    exact (totalDegree_smul_le ..).trans ((totalDegree_smul_le (φ a) p).trans (by omega))
  · have : F i (I i b) ⊔ K ≤ ((I i b).map Algebra.TensorProduct.includeRight).comap θ := sup_le
      (Ideal.map_le_iff_le_comap.2 fun p m => by rw [Ideal.mem_comap, Ideal.mem_comap, ← θ.comp_apply, same]; exact Ideal.mem_map_of_mem _ m) <|
      iSup₂_le fun l n => Ideal.map_le_iff_le_comap.2 fun p m => by
        have : π (rename (Sigma.mk l) p) = 0 := ker.2 (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem l (Ideal.mem_iSup_of_mem n (Ideal.mem_map_of_mem _ m))))
        rw [Ideal.mem_comap, Ideal.mem_comap, ← θ.comp_apply, other l n]
        simp [this]
    obtain ⟨x, q⟩ := (Ideal.map_includeRight_eq _).le (this (h b))
    exact q ▸ TensorProduct.inductionOn x (fun a p => Submodule.smul_of_tower_mem _ (φ a) p.2) fun _ _ a b => by simpa only [map_add] using add_mem a b

end GaussianVarieties.Jets
