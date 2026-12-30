import Gln.Results.Clauses.Motives.Projectors.NewtonIdentities

set_option autoImplicit false

open Module LinearMap Polynomial TensorProduct

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.PartsLin

variable {K U V W : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def powerSum (s : ℕ) : Multiset K →+ K := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ s))

theorem powerSum_apply (s : ℕ) (A : Multiset K) : powerSum s A = (A.map (· ^ s)).sum := rfl

theorem powerSum_map (s : ℕ) (a : K) (A : Multiset K) : powerSum s (A.map (a * ·)) = a ^ s * powerSum s A := by
  simp only [powerSum_apply, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left]

theorem powerSum_bind (s : ℕ) (A B : Multiset K) : powerSum s (A.bind fun a => B.map (a * ·)) = powerSum s A * powerSum s B := by
  simp only [powerSum_apply, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem ext_powerSum [CharZero K] {A B : Multiset K} (h : ∀ s, powerSum s A = powerSum s B) : A = B := by
  choose e he using Projector.Image.exists_esymm fun s => powerSum s B
  have card : A.card = B.card := by simpa [powerSum_apply] using h 0
  rw [← roots_multiset_prod_X_sub_C A, ← roots_multiset_prod_X_sub_C B, Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, card]
  simp only [fun i => he i K (.id K) A h, fun i => he i K (.id K) B fun _ => rfl]

theorem ext_roots [IsAlgClosed K] {p q : K[X]} (hp : p.Monic) (hq : q.Monic) (h : p.roots = q.roots) : p = q := by
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp, h, ← (IsAlgClosed.splits q).eq_prod_roots_of_monic hq]

theorem powerSum_roots [IsAlgClosed K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (s : ℕ) : powerSum s A.charpoly.roots = trace K _ (A ^ s).toLin' := by
  rw [Matrix.trace_toLin'_eq, Matrix.trace_eq_sum_roots_charpoly, Projector.Image.roots_pow, powerSum_apply]

theorem exists_glue {A : ℤ → Submodule K V} (h : DirectSum.IsInternal A) (f : ℤ → V →ₗ[K] W) : ∃ g : V →ₗ[K] W, ∀ i, ∀ x ∈ A i, g x = f i x := by
  refine ⟨DirectSum.toModule K ℤ W (fun i => f i ∘ₗ (A i).subtype) ∘ₗ (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm.toLinearMap, fun i x m => ?_⟩
  have e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm_apply_eq.2 (DirectSum.coeLinearMap_lof A i ⟨x, m⟩).symm
  exact (congrArg _ e).trans (DirectSum.toModule_lof K i _)

variable [Module.Finite K V]

theorem exists_matrices {G : Type} [Group G] (ρ : Representation K G V) (S : Submodule K V) (h : ∀ g, ∀ x ∈ S, ρ g x ∈ S) :
    ∃ (n : ℕ) (R : G →* GL (Fin n) K) (ι : (Fin n → K) →ₗ[K] V), Function.Injective ι ∧ ι.range = S ∧ ∀ g x, ι ((R g).val.mulVec x) = ρ g (ι x) := by
  let b := finBasis K S
  refine ⟨_, ((toMatrixAlgEquiv b).toMonoidHom.comp (ρ.subrepresentation S h)).toHomUnits, S.subtype ∘ₗ b.equivFun.symm.toLinearMap,
    S.injective_subtype.comp b.equivFun.symm.injective, by rw [range_comp, LinearEquiv.range, Submodule.map_subtype_top], fun g x => ?_⟩
  obtain ⟨y, rfl⟩ := b.equivFun.surjective x
  exact (congrArg S.subtype (b.equivFun.symm_apply_eq.2 (toMatrix_mulVec_repr b b (ρ.subrepresentation S h g) y))).trans
    (congrArg (fun z : S => ρ g z) (b.equivFun.symm_apply_apply y).symm)

variable [Module.Finite K U]

theorem trace_eq {ι : U →ₗ[K] V} (inj : Function.Injective ι) {T : V →ₗ[K] V} {A : U →ₗ[K] U} (h : ∀ y, T y ∈ ι.range) (e : ∀ x, T (ι x) = ι (A x)) :
    trace K V T = trace K U A := by
  let r := (LinearEquiv.ofInjective ι inj).symm.toLinearMap ∘ₗ T.codRestrict _ h
  have a : T = ι ∘ₗ r := LinearMap.ext fun y => (LinearEquiv.ofInjective_symm_apply ι (h := inj) ⟨T y, h y⟩).symm
  have b : A = r ∘ₗ ι := LinearMap.ext fun x => inj ((e x).symm.trans (LinearMap.congr_fun a _))
  rw [b, trace_comp_comm', ← a]

theorem trace_pairing {B : U →ₗ[K] V →ₗ[K] K} (bij : Function.Bijective B) {f : U →ₗ[K] U} {g : V →ₗ[K] V} (h : ∀ x y, B x (g y) = B (f x) y) : trace K U f = trace K V g :=
  (trace_eq bij.1 (fun _ => bij.2 _) fun x => LinearMap.ext (h x)).symm.trans (trace_transpose' g)

theorem trace_cross [Module.Finite K W] {B : U →ₗ[K] V →ₗ[K] W} (bij : Function.Bijective (lift B)) {s : Finset ℤ} {f : ℤ → U →ₗ[K] U} {g : ℤ → V →ₗ[K] V} {T : W →ₗ[K] W}
    (h : ∀ x y, T (B x y) = ∑ a ∈ s, B (f a x) (g a y)) : trace K W T = ∑ a ∈ s, trace K U (f a) * trace K V (g a) := by
  have e : T ∘ₗ lift B = lift B ∘ₗ ∑ a ∈ s, TensorProduct.map (f a) (g a) := TensorProduct.ext' fun x y => by
    simp only [comp_apply, lift.tmul, h, LinearMap.sum_apply, map_sum, TensorProduct.map_tmul]
  simp only [trace_eq bij.1 (fun _ => bij.2 _) (LinearMap.congr_fun e), map_sum, trace_tensorProduct']

end MainClauses.ArithmeticGeometry.Chow.Tensor.PartsLin
