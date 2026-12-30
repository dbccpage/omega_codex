import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.CompletedPoints

namespace RamanujanBound.Tube.Leaves
variable {k E : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] {e d : ℕ} {ℒ : Leaves k e d}
  [CommRing E] [Algebra k E] [Algebra.FiniteType k E] [IsNoetherianRing E] {M : Ideal E} {u : ℒ.Fn →ₐ[k] E} {ξ : Fin e → E}

local notation "ι" => IsScalarTower.toAlgHom k E (AdicCompletion M E)

structure IsLeaf (u : ℒ.Fn →ₐ[k] E) (ξ : Fin e → E) (θ : ℒ.Fn →ₐ[k] AdicCompletion M E) : Prop where
  zero : ∀ f ∈ ℒ.I, u (ℒ.of f) = 0
  span : M = .span (.range ξ)
  gen (B : Subring E) : (∀ f, u f ∈ B) → (∀ i, ξ i ∈ B) → ∀ x, x ∈ B
  y (i) : θ (ℒ.y i) = ι (u (ℒ.y i) + ξ i)
  near (n) : ℒ.Near ((Ideal.Quotient.mkₐ k _).comp u) ((CompletedPolynomialRing.proj k M n).comp θ)

theorem exists_isLeaf (zero : ∀ f ∈ ℒ.I, u (ℒ.of f) = 0) (span : M = .span (.range ξ))
    (gen : ∀ B : Subring E, (∀ f, u f ∈ B) → (∀ i, ξ i ∈ B) → ∀ x, x ∈ B) : ∃ θ, IsLeaf (M := M) u ξ θ := by
  have h : ℒ.Near u u := near_self.2 fun f m => by simp [zero f m]
  choose b r E using fun n => (h.map (Ideal.Quotient.mkₐ k (M ^ n))).move (z := fun i => Ideal.Quotient.mk _ (u (ℒ.y i) + ξ i))
    fun i => by simpa using CompletedPolynomialRing.isNilpotent_mk n (span.ge (Ideal.subset_span ⟨i, rfl⟩))
  refine ⟨AdicCompletion.liftAlgHom M b fun {m n} l => ?_, zero, span, gen, fun i => AdicCompletion.ext_evalₐ fun n => ?_, fun n => ?_⟩
  · exact (((r n).map (Ideal.Quotient.factorₐ k _)).symm.trans (r m)).unique fun i => by simp [E]
  · simp [E]
  · convert r n
    exact AlgHom.ext fun f => by simp [CompletedPolynomialRing.proj]

namespace IsLeaf
variable {θ : ℒ.Fn →ₐ[k] AdicCompletion M E} (H : IsLeaf u ξ θ) {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
include H

local notation "J" => Ideal.map (AlgHom.toRingHom θ) (Ideal.map (algebraMap (Ring k e d) (Fn ℒ)) (Leaves.I ℒ))

theorem near_comp (g : AdicCompletion M E →ₐ[k] S) (h : ∀ x ∈ M, IsNilpotent (g (ι x))) : ℒ.Near ((g.comp ι).comp u) (g.comp θ) := by
  obtain ⟨n, g, rfl⟩ := CompletedPolynomialRing.exists_factor g h
  convert (H.near n).map g using 1
  · exact AlgHom.ext fun f => by simp
  · rfl

theorem mem_radical {x : E} (m : x ∈ M) : ι x ∈ (J).radical := by
  obtain ⟨Q, h⟩ := ℒ.radicial
  refine (Ideal.span_le (I := (J).radical.comap ι)).2 (Set.range_subset_iff.2 fun i => ⟨Q, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩) (H.span.le m)
  refine CompletedPolynomialRing.eq_zero (Ideal.Quotient.mkₐ k J) (.of_surjective _ (Ideal.Quotient.mkₐ_surjective _ _)) fun T _ _ _ g nil => ?_
  have := h T _ _ (H.near_comp (g.comp (Ideal.Quotient.mkₐ k J)) nil).symm
    (fun f m => (congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m)))).trans (map_zero g))
    (fun f m => by simp only [AlgHom.comp_apply, H.zero f m, map_zero]) (.X (.inl i))
  have e : θ (ℒ.of (.X (.inl i))) = ι (u (ℒ.of (.X (.inl i))) + ξ i) := H.y i
  simp only [AlgHom.comp_apply, e, map_add, add_sub_cancel_left] at this
  rwa [map_pow, map_pow]

theorem finite_comp (g : AdicCompletion M E →ₐ[k] S) (nil : ∀ x ∈ M, IsNilpotent (g (ι x))) (s : Function.Surjective (g.comp ι)) :
    (g.comp θ).Finite := by
  let := (g.comp θ).toRingHom.toAlgebra
  have : IsScalarTower k ℒ.Fn S := .of_algHom (g.comp θ)
  have := Algebra.FiniteType.of_restrictScalars_finiteType k ℒ.Fn S
  have int {x : S} : IsNilpotent x → IsIntegral ℒ.Fn x := fun ⟨n, z⟩ => ⟨_, Polynomial.monic_X_pow n, by simpa⟩
  have : Algebra.IsIntegral ℒ.Fn S := ⟨s.forall.2 <| H.gen ((integralClosure ℒ.Fn S).toSubring.comap (g.comp ι).toRingHom)
    (fun f => (congrArg (IsIntegral ℒ.Fn) (sub_add_cancel ..)).mp ((int ((H.near_comp g nil).nil f)).add (isIntegral_algebraMap (x := f))))
    fun i => int (nil _ (H.span.ge (Ideal.subset_span ⟨i, rfl⟩)))⟩
  exact Algebra.IsIntegral.finite

theorem finite : θ.Finite := by
  have e := (H.near 1).unique fun i => by
    simpa [H.y, Ideal.Quotient.eq_zero_iff_mem] using H.span.ge (Ideal.subset_span ⟨i, rfl⟩)
  have : J ≤ M.map (algebraMap E _) := Ideal.map_le_iff_le_comap.2 <| Ideal.map_le_iff_le_comap.2 fun f m => by
    have := CompletedPolynomialRing.sub_mem (x := θ (ℒ.of f)) (f := u (ℒ.of f)) (AlgHom.congr_fun e (ℒ.of f))
    rwa [H.zero f m, map_zero, zero_sub, neg_mem_iff, pow_one] at this
  have : IsHausdorff J (AdicCompletion M E) := .of_map (S := AdicCompletion M E) ((Ideal.map_id _).trans_le this)
  let g := Ideal.Quotient.mkₐ k J
  have nil (x) (m : x ∈ M) : IsNilpotent (g (ι x)) := (H.mem_radical m).imp fun n m => (map_pow ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m)
  have s : Function.Surjective (g.comp ι) := Ideal.Quotient.mk_surjective.forall.2 (CompletedPolynomialRing.exists_eq g.toRingHom nil)
  have := Algebra.FiniteType.of_surjective _ s
  exact CompletedPolynomialRing.finite (I := ℒ.I.map (algebraMap _ ℒ.Fn)) θ.toRingHom (H.finite_comp g nil s)

theorem exists_pow (x : AdicCompletion M E) : ∃ (n : ℕ) (f : _), θ f = x ^ p ^ n := by
  obtain ⟨Q, h⟩ := ℒ.radicial
  have := CharDvd.map p (algebraMap k (AdicCompletion M E))
  refine CompletedPolynomialRing.exists_pow p θ H.finite Q (fun T _ _ _ g g' e nil => ?_) x
  have := CharDvd.map p (algebraMap k T)
  have N (g : _ →ₐ[k] T) (h : ℒ.Near (g.comp θ) (g.comp θ)) (x) (m : x ∈ M) : IsNilpotent (g (ι x)) := by
    have : J ≤ (nilradical T).comap g := Ideal.map_le_iff_le_comap.2 (Ideal.map_le_iff_le_comap.2 (near_self.1 h))
    obtain ⟨n, m⟩ := H.mem_radical m
    exact .of_pow (m := n) (map_pow g .. ▸ this m)
  have r : ℒ.Near (g.comp θ) (g.comp θ) := near_self.2 nil
  have r' := (H.near_comp g (N g r)).trans (e ▸ H.near_comp g' (N g' (e ▸ r))).symm
  let F (g : AdicCompletion M E →ₐ[k] T) := (frob T p Q).comp g.toRingHom
  have U : ∀ f, F g (ι (u f)) = F g' (ι (u f)) := CompletedPolynomialRing.hom_ext ((F g).comp ((ι).comp u).toRingHom) ((F g').comp ((ι).comp u).toRingHom)
    (fun f m => (near_self.1 r'.left f m).map (frob T p Q)) fun f => sub_eq_zero.1 <| (map_sub (frob T p Q) ..).symm.trans <|
      pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le (h T _ _ r' (fun f m => by simp [H.zero f m]) (fun f m => by simp [H.zero f m]) f)
  refine CompletedPolynomialRing.hom_ext (F g) (F g') (fun x m => (N g r x m).map (frob T p Q)) (H.gen (((F g).eqLocus (F g')).comap (ι).toRingHom) U fun i => ?_)
  have : F g (θ (ℒ.y i)) = F g' (θ (ℒ.y i)) := congrArg (frob T p Q) (AlgHom.congr_fun e _)
  rwa [H.y, map_add, map_add, map_add, U, add_right_inj] at this

end IsLeaf

def Extends (ℒ : Leaves k e d) (f g : ℒ.Fn) : Prop := ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a b : _ →ₐ[k] S),
  ℒ.Near a b → (∀ f ∈ ℒ.I, a (ℒ.of f) = 0) → b g = a f

open MvPolynomial in
theorem exists_extends (f : ℒ.Fn) : ∀ᶠ n : ℕ in .atTop, ∃ g, ℒ.Extends (f ^ p ^ n) g := by
  obtain ⟨Z, _, _, _, q, s, z⟩ : ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra k Z) (_ : Algebra.FiniteType k Z) (q : Ring k e d →ₐ[k] Z),
      Function.Surjective q ∧ ∀ f, q f = 0 ↔ f ∈ ℒ.I :=
    ⟨_, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mkₐ k ℒ.I, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have := Algebra.FiniteType.isNoetherianRing k Z
  obtain ⟨u, U⟩ := CompletedPolynomialRing.exists_algHom (I := ℒ.I) ((IsScalarTower.toAlgHom k Z (MvPolynomial (Fin e) Z)).comp q) fun f m => by simp [(z f).2 m]
  replace U (f) : u (ℒ.of f) = C (q f) := U f
  obtain ⟨θ, H⟩ := exists_isLeaf (u := u) (ξ := X) (fun f m => by simp [U, (z f).2 m]) rfl fun B h h' x =>
    MvPolynomial.induction_on x (s.forall.2 fun f => U f ▸ h _) (fun _ _ => add_mem) fun _ i m => mul_mem m (h' i)
  obtain ⟨n, g, G⟩ := H.exists_pow p (algebraMap _ _ (u f))
  suffices ℒ.Extends (f ^ p ^ n) g from Filter.eventually_atTop.2 ⟨n, fun m l => ⟨g ^ p ^ (m - n), fun S _ _ _ a b r z => by
    rw [map_pow, this S a b r z, ← map_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' l]⟩⟩
  intro S _ _ _ a b r o
  let v : MvPolynomial (Fin e) Z →ₐ[k] S := aevalTower (q.liftOfSurjective s (a.comp ℒ.of) fun f m => o f ((z f).1 m)) fun i => b (ℒ.y i) - a (ℒ.y i)
  have x (i) : v (X i) = b (ℒ.y i) - a (ℒ.y i) := aevalTower_X ..
  have nil : Ideal.span (.range X) ≤ (nilradical S).comap v :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => show IsNilpotent (v (X i)) from x i ▸ r.symm.nil _)
  obtain ⟨w, W⟩ := CompletedPolynomialRing.exists_algHom v nil
  have A : ∀ f, a f = v (u f) := CompletedPolynomialRing.hom_ext a.toRingHom (v.comp u).toRingHom (near_self.1 r.left)
    fun f => ((congrArg v (U f)).trans ((aevalTower_C ..).trans (AlgHom.liftOfSurjective_apply ..))).symm
  have : ℒ.Near a (w.comp θ) := by
    convert H.near_comp w fun x m => (congrArg IsNilpotent (W x)).mpr (nil m)
    exact AlgHom.ext fun f => (A f).trans (W _).symm
  rw [(r.symm.trans this).unique fun i => by rw [AlgHom.comp_apply, H.y, IsScalarTower.toAlgHom_apply, W, map_add, x, ← A, add_sub_cancel],
    AlgHom.comp_apply, G, map_pow, W, ← A, map_pow]

end RamanujanBound.Tube.Leaves
