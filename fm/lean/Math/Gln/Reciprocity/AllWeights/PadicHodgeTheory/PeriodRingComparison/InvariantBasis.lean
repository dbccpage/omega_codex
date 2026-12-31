import Mathlib

open TensorProduct Matrix Polynomial

namespace ReciprocityAllWeights.LocalGlobalCompatibility.DeRham

section
variable {B T : Type} [Field B] [CharZero B] [CommRing T] [Algebra B T] [Algebra.IsIntegral B T]

theorem exists_nat_isUnit (p : T[X]) {b : B} (h : IsUnit (p.eval (algebraMap B T b))) : ∃ n : ℕ, IsUnit (p.eval (n : T)) := by
  let A := Algebra.adjoin B (p.coeffs : Set T)
  have : Module.Finite B A := Algebra.finite_adjoin_of_finite_of_isIntegral p.coeffs.finite_toSet fun x _ => Algebra.IsIntegral.isIntegral x
  have : IsArtinianRing A := .of_finite B A
  have : Algebra.IsIntegral A T := .tower_top (R := B)
  obtain ⟨q, rfl'⟩ : ∃ q : A[X], q.map (algebraMap A T) = p := (mem_lifts p).1 <| (lifts_iff_coeffs_subset_range p).2 fun x hx =>
    ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩
  have value (a : A) : p.eval (algebraMap A T a) = algebraMap A T (q.eval a) := by rw [← rfl', eval_map, eval₂_hom]
  have unit : IsUnit (q.eval (algebraMap B A b)) := by
    rw [IsScalarTower.algebraMap_apply B A T, value] at h
    exact isUnit_of_map_unit _ _ h
  have each (m : MaximalSpectrum A) : {n : ℕ | q.eval (n : A) ∈ m.asIdeal}.Finite := by
    have := m.isMaximal
    have : Nontrivial (A ⧸ m.asIdeal) := Ideal.Quotient.nontrivial_iff.2 this.ne_top
    have : CharZero (A ⧸ m.asIdeal) := charZero_of_injective_ringHom ((Ideal.Quotient.mk m.asIdeal).comp (algebraMap B A)).injective
    have ne : q.map (Ideal.Quotient.mk m.asIdeal) ≠ 0 := fun zero => by
      have := (unit.map (Ideal.Quotient.mk m.asIdeal)).ne_zero
      rw [← eval₂_hom, ← eval_map, zero, eval_zero] at this
      exact this rfl
    refine ((finite_setOfPred_isRoot ne).preimage (f := fun n : ℕ => (n : A ⧸ m.asIdeal)) Nat.cast_injective.injOn).subset fun n hn => ?_
    rw [Set.mem_preimage, Set.mem_ofPred_eq, IsRoot, ← map_natCast (Ideal.Quotient.mk m.asIdeal), eval_map, eval₂_hom]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hn
  obtain ⟨n, hn⟩ := (Set.finite_iUnion each).exists_notMem
  refine ⟨n, ?_⟩
  rw [← map_natCast (algebraMap A T), value]
  refine .map _ (by_contra fun no => ?_)
  obtain ⟨m, max, mem⟩ := exists_max_ideal_of_mem_nonunits no
  exact hn (Set.mem_iUnion.2 ⟨⟨m, max⟩, mem⟩)

theorem exists_isUnit {n : Type} [Fintype n] [DecidableEq n] (S : AddSubmonoid (Matrix n n T)) (one : 1 ∈ Submodule.span B (S : Set (Matrix n n T))) :
    ∃ s ∈ S, IsUnit s := by
  have key : ∀ Z ∈ Submodule.span B (S : Set (Matrix n n T)), ∀ (b : B) Y, IsUnit (b • Z + Y).det → ∃ s ∈ S, IsUnit (s + Y).det := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      intro b Y h
      have value (t : T) : ((X : T[X]) • Z.map C + Y.map C).det.eval t = (t • Z + Y).det := by
        rw [← coe_evalRingHom, RingHom.map_det]
        congr 1
        ext i j
        change eval t (X * C (Z i j) + C (Y i j)) = t * Z i j + Y i j
        rw [eval_add, eval_mul, eval_X, eval_C, eval_C]
      obtain ⟨k, hk⟩ := exists_nat_isUnit (b := b) _ (by rwa [value, algebraMap_smul])
      exact ⟨k • Z, nsmul_mem hZ k, by rwa [value, Nat.cast_smul_eq_nsmul] at hk⟩
    | zero => exact fun b Y h => ⟨0, zero_mem _, by rwa [smul_zero] at h⟩
    | add Z Z' _ _ k k' =>
      intro b Y h
      obtain ⟨s, hs, h⟩ := k b (b • Z' + Y) (by rwa [smul_add, add_assoc] at h)
      obtain ⟨s', hs', h⟩ := k' b (s + Y) (by rwa [add_left_comm] at h)
      exact ⟨s' + s, add_mem hs' hs, by rwa [add_assoc]⟩
    | smul c Z _ k => exact fun b Y h => k (b * c) Y (by rwa [smul_smul] at h)
  obtain ⟨s, hs, h⟩ := key 1 one 1 0 (by simp)
  exact ⟨s, hs, (isUnit_iff_isUnit_det s).2 (by rwa [add_zero] at h)⟩

end

variable {Q B k I : Type} [Field Q] [Field B] [CharZero B] [Field k] [Algebra Q B] [Algebra Q k] [Algebra.IsIntegral Q k] {r : ℕ}
  (a : I → B →ₐ[Q] B) (M : I → Matrix (Fin r) (Fin r) k)

theorem span_eq_top_iff :
    Submodule.span B {d : B ⊗[Q] (Fin r → k) | ∀ i, TensorProduct.map (a i).toLinearMap ((M i).mulVecLin.restrictScalars Q) d = d} = ⊤ ↔
    ∃ W : GL (Fin r) (B ⊗[Q] k), ∀ i, (M i).map (fun x => (1 : B) ⊗ₜ[Q] x) * W.val.map (Algebra.TensorProduct.map (a i) (AlgHom.id Q k)) = W.val := by
  let Ψ := TensorProduct.piRight Q B B fun _ : Fin r => k
  let t (i) := Algebra.TensorProduct.map (a i) (AlgHom.id Q k)
  let N (i) : Matrix (Fin r) (Fin r) (B ⊗[Q] k) := (M i).map fun x => (1 : B) ⊗ₜ[Q] x
  have act (i d) : Ψ (TensorProduct.map (a i).toLinearMap ((M i).mulVecLin.restrictScalars Q) d) = N i *ᵥ fun l => t i (Ψ d l) := by
    induction d using TensorProduct.induction_on with
    | zero => ext l; simp [mulVec, dotProduct]
    | tmul b v => ext l; simp [Ψ, t, N, mulVec, dotProduct, tmul_sum]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, ← mulVec_add]
      congr 1
      ext l; simp
  let V : Set (Fin r → B ⊗[Q] k) := {y | ∀ i, (N i *ᵥ fun l => t i (y l)) = y}
  have image : Ψ '' {d | ∀ i, TensorProduct.map (a i).toLinearMap ((M i).mulVecLin.restrictScalars Q) d = d} = V := by
    ext y
    obtain ⟨d, rfl⟩ := Ψ.surjective y
    rw [Ψ.injective.mem_set_image]
    exact forall_congr' fun i => by rw [← act, Ψ.injective.eq_iff]
  have columns (W : Matrix (Fin r) (Fin r) (B ⊗[Q] k)) : (∀ i, N i * W.map (t i) = W) ↔ ∀ j, (fun l => W l j) ∈ V :=
    ⟨fun h j i => funext fun l => congrFun₂ (h i) l j, fun h i => Matrix.ext fun l j => congrFun (h j i) l⟩
  rw [← Submodule.map_eq_top_iff (e := Ψ), Submodule.map_span]
  erw [image]
  constructor
  · intro h
    let S : AddSubmonoid (Matrix (Fin r) (Fin r) (B ⊗[Q] k)) :=
      { carrier := {W | ∀ i, N i * W.map (t i) = W}
        zero_mem' := fun i => by simp
        add_mem' := fun h h' i => by rw [Matrix.map_add _ (map_add _), mul_add, h i, h' i] }
    refine (exists_isUnit (B := B) S ?_).elim fun _ ⟨hs, W, e⟩ => ⟨W, e ▸ hs⟩
    let c (j : Fin r) : (Fin r → B ⊗[Q] k) →ₗ[B] Matrix (Fin r) (Fin r) (B ⊗[Q] k) :=
      { toFun y := .of fun l j' => if j' = j then y l else 0
        map_add' _ _ := by ext l j'; by_cases e : j' = j <;> simp [e]
        map_smul' _ _ := by ext l j'; by_cases e : j' = j <;> simp [e] }
    have sum : (1 : Matrix (Fin r) (Fin r) (B ⊗[Q] k)) = ∑ j, c j (Pi.single j 1) := by
      ext l j
      simp [c, Matrix.sum_apply, Matrix.one_apply, Pi.single_apply]
    rw [sum]
    refine sum_mem fun j _ => Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (c j) (h.ge Submodule.mem_top))
    rintro _ ⟨y, hy, rfl⟩
    refine (columns _).2 fun j' => ?_
    by_cases e : j' = j
    · simpa [c, e] using hy
    · intro i; ext l; simp [c, e, mulVec, dotProduct]
  · rintro ⟨W, hW⟩
    have mem (j) (z : B ⊗[Q] k) : (z • fun l => W.val l j) ∈ Submodule.span B V := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [add_smul]; exact add_mem hx hy
      | tmul b x =>
        rw [show b ⊗ₜ[Q] x = b • ((1 : B) ⊗ₜ[Q] x) by simp [smul_tmul'], smul_assoc]
        refine Submodule.smul_mem _ _ (Submodule.subset_span fun i => ?_)
        conv_rhs => rw [← (columns _).1 hW j i, ← mulVec_smul]
        congr 1
        ext l; simp [t]
    refine Submodule.eq_top_iff'.2 fun y => ?_
    have e : y = ∑ j, (W⁻¹.val *ᵥ y) j • fun l => W.val l j := by
      conv_lhs => rw [← one_mulVec y, ← W.mul_inv, ← mulVec_mulVec]
      ext l; simp [mulVec, dotProduct, mul_comm]
    rw [e]
    exact sum_mem fun j _ => mem j _

theorem span_eq_top_iff' {R A : Type} [CommRing R] [CommRing A] [Algebra R Q] [IsFractionRing R Q] [Algebra R k] [IsScalarTower R Q k] [Algebra R A]
    (f : A ≃+* B) (linear : ∀ c : R, f (algebraMap R A c) = algebraMap Q B (algebraMap R Q c)) (s : I → A →ₐ[R] A) (moves : ∀ i x, f (s i x) = a i (f x)) :
    Submodule.span B {d : B ⊗[Q] (Fin r → k) | ∀ i, TensorProduct.map (a i).toLinearMap ((M i).mulVecLin.restrictScalars Q) d = d} = ⊤ ↔
    ∃ W : GL (Fin r) (k ⊗[R] A), ∀ i, (M i).map (algebraMap k _) * W.val.map (Algebra.TensorProduct.map (AlgHom.id k k) (s i)) = W.val := by
  obtain ⟨θ, hθ⟩ : ∃ θ : k ⊗[R] A ≃+* B ⊗[Q] k, ∀ x y, θ (x ⊗ₜ y) = f y ⊗ₜ x := by
    let _ : Algebra R B := ((algebraMap Q B).comp (algebraMap R Q)).toAlgebra
    have : IsScalarTower R Q B := .of_algebraMap_eq' rfl
    exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl (R := R)) (AlgEquiv.ofRingEquiv (f := f) linear)).toRingEquiv.trans
      ((IsLocalization.algebraTensorEquiv (nonZeroDivisors R) Q k B).symm.toRingEquiv.trans (Algebra.TensorProduct.comm Q k B).toRingEquiv), fun _ _ => rfl⟩
  have comm (i z) : θ (Algebra.TensorProduct.map (AlgHom.id k k) (s i) z) = Algebra.TensorProduct.map (a i) (AlgHom.id Q k) (θ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hθ, moves]
    | add x y hx hy => simp only [map_add, hx, hy]
  have key (i) (W : Matrix (Fin r) (Fin r) (k ⊗[R] A)) :
      (M i).map (fun x => (1 : B) ⊗ₜ[Q] x) * (θ.mapMatrix W).map (Algebra.TensorProduct.map (a i) (AlgHom.id Q k)) = θ.mapMatrix W ↔
      (M i).map (algebraMap k _) * W.map (Algebra.TensorProduct.map (AlgHom.id k k) (s i)) = W := by
    rw [← θ.mapMatrix.injective.eq_iff, map_mul]
    refine Eq.congr_left (congrArg₂ _ ?_ ?_) <;> ext l j <;> simp [hθ, comm]
  rw [span_eq_top_iff]
  constructor
  · rintro ⟨W, h⟩
    obtain ⟨U, e⟩ := θ.mapMatrix.surjective W.val
    obtain ⟨U, rfl⟩ : IsUnit U := by simpa only [← e, RingEquiv.symm_apply_apply] using W.isUnit.map θ.mapMatrix.symm
    exact ⟨U, fun i => (key i _).1 (by rw [e]; exact h i)⟩
  · rintro ⟨W, h⟩
    obtain ⟨U, e⟩ := W.isUnit.map θ.mapMatrix
    exact ⟨U, fun i => by rw [e]; exact (key i _).2 (h i)⟩

theorem bijective_of_complete {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] (f : A →+* B) {ξ : A}
    (irr : Irreducible ξ) [IsAdicComplete (Ideal.span {ξ}) A] (ne : f ξ ≠ 0) [IsHausdorff (Ideal.span {f ξ}) B]
    (onto : ∀ y, ∃ x, y - f x ∈ Ideal.span {f ξ}) : Function.Bijective f := by
  have e : (Ideal.span {ξ}).map f = Ideal.span {f ξ} := by rw [Ideal.map_span, Set.image_singleton]
  refine ⟨(injective_iff_map_eq_zero f).2 fun x zero => by_contra fun no => ?_, ?_⟩
  · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible no irr
    rw [map_mul, map_pow] at zero
    exact mul_ne_zero (u.isUnit.map f).ne_zero (pow_ne_zero n ne) zero
  · have : IsHausdorff ((Ideal.span {ξ}).map f) B := e ▸ ‹_›
    refine surjective_of_mk_map_comp_surjective (I := Ideal.span {ξ}) f fun y => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (onto y).imp fun x h => (Ideal.Quotient.eq.2 (e ▸ h)).symm

theorem continuous_restriction {F K Q k : Type} [Field F] [Field K] [Algebra F K] [Field Q] [Field k] [Algebra Q k] [Algebra.IsIntegral Q k]
    (e : K →+* k) {H : Subgroup Gal(k/Q)} (φ : H →* Gal(K/F)) (h : ∀ g x, e (φ g x) = g.val (e x)) : Continuous φ := by
  refine continuous_of_continuousAt_one φ fun U hU => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, _, le⟩ := hU
  let b := Module.finBasis F E
  have near : ∀ᶠ g : H in nhds 1, ∀ j, g.val (e (b j)) = e (b j) := Filter.eventually_all.2 fun j =>
    ((stabilizer_isOpen_of_isIntegral (K := Q) (e (b j))).preimage continuous_subtype_val).mem_nhds (one_mem (MulAction.stabilizer Gal(k/Q) _))
  refine near.mono fun g fix => le ((IntermediateField.mem_fixingSubgroup_iff ..).2 fun x mem => ?_)
  exact LinearMap.congr_fun (b.ext (f₁ := (φ g).toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun j => e.injective ((h g _).trans (fix j))) ⟨x, mem⟩

end ReciprocityAllWeights.LocalGlobalCompatibility.DeRham
