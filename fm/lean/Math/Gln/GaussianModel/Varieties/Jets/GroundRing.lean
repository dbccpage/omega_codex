import Gln.GaussianModel.Varieties.Jets.Taylor
import Gln.GaussianModel.Varieties.Germ.BoundedSections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety MvPolynomial TensorProduct Function Module

variable {k : Type} [CommRing k] {X Y : Variety k} {S T : Blocks}

attribute [local instance] algebraMvPolynomial in
theorem exists_jacobian (F : Factor) : ∃ D : ℤ, D ≠ 0 ∧ ∀ (k : Type) [CommRing k], IsUnit (D : k) → Jacobian F k := by
  let φ := algebraMap (MvPolynomial F.Var ℤ) (MvPolynomial F.Var ℚ)
  let M : Submonoid (MvPolynomial F.Var ℤ) := (nonZeroDivisors ℤ).map (C (σ := F.Var))
  have ev (x : F.Var → Qbar) (f) : aeval x (φ f) = aeval x f := aeval_map_algebraMap ℚ x f
  have clear {J : Ideal _} {f} (h : φ f ∈ J.map φ) : ∃ D : ℤ, D ≠ 0 ∧ C D * f ∈ J := by
    obtain ⟨_, ⟨D, n, rfl⟩, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M ..).1 h
    exact ⟨D, nonZeroDivisors.ne_zero n, h⟩
  let J := Ideal.span (F.eqs ∪ .range (Chart.f (F := F)))
  have this (j) : ∃ n : ℕ, ∃ D : ℤ, D ≠ 0 ∧ C D * MvPolynomial.X j ^ n ∈ J := by
    suffices φ (.X j) ∈ (J.map φ).radical from this.imp fun n h => clear (map_pow φ .. ▸ h)
    refine (vanishingIdeal_zeroLocus_eq_radical (K := Qbar) _).le fun x z => by_contra fun n => ?_
    replace z (f) (h : f ∈ F.eqs ∪ .range (Chart.f (F := F))) := (ev x f).symm.trans (z _ (Ideal.mem_map_of_mem _ (Ideal.subset_span h)))
    replace n : x ≠ 0 := fun h => n (by rw [ev, aeval_X, h]; rfl)
    obtain ⟨f, mem, ind, span⟩ := F.smooth.jacobian x n (Set.forall_mem_image.2 fun f h => (ev x f).trans (z f (.inl h)))
    choose f' mem q using mem
    obtain rfl : (fun i => φ (f' i)) = f := funext q
    obtain ⟨χ, h⟩ := exists_chart n (fun f h => z f (.inl h)) mem (by convert ind using 3; exact (ev ..).symm.trans (congrArg _ pderiv_map.symm)) fun g m => by
      obtain ⟨u, n, h⟩ := span (φ g) ⟨g, m, rfl⟩
      obtain ⟨⟨v, _, D, d, rfl⟩, q : _ * φ _ = φ _⟩ := IsLocalization.surj M u
      obtain ⟨D', d', h⟩ := clear (J := .span (.range f')) (f := v * g) (by
        rw [Ideal.map_span, ← Set.range_comp, map_mul, ← q, mul_right_comm]; exact Ideal.mul_mem_right _ _ h)
      refine ⟨C D' * v, ?_, by rwa [mul_assoc]⟩
      rw [map_mul, ← ev x v, ← q]
      simp [n, d', nonZeroDivisors.ne_zero d]
    exact h (z _ (.inr ⟨χ, rfl⟩))
  choose n D d h using this
  refine ⟨∏ j, D j, Finset.prod_ne_zero_iff.2 fun j _ => d j, fun k _ unit K _ _ x nz z => ?_⟩
  obtain ⟨χ, n⟩ : ∃ χ : Chart F, aeval x χ.f ≠ 0 := by
    by_contra! all
    obtain ⟨j, nz : x j ≠ 0⟩ := Function.ne_iff.1 nz
    have := (Ideal.span_le (I := RingHom.ker (aeval x))).2 (Set.union_subset z (Set.range_subset_iff.2 all)) (h j)
    have u := (unit.map (algebraMap k K)).ne_zero
    simp [Finset.prod_eq_zero_iff] at u
    simp [u, nz] at this
  refine ⟨χ.eq, χ.mem, .of_comp (LinearMap.funLeft K K fun q => χ.var (.inr q)) ?_, fun g m => ⟨_, n, χ.span g m⟩⟩
  have := ne_zero_of_dvd_ne_zero n (map_dvd (aeval x) χ.det_dvd)
  rw [AlgHom.map_det] at this
  exact Matrix.linearIndependent_rows_of_det_ne_zero this

def vanishing (S : Blocks) : Ideal (S.Poly ℤ) := ((S.ideal ℤ).map (algebraMap _ (Localization ((nonZeroDivisors ℤ).map (C (σ := S.Var)))))).under _

theorem mem_vanishing {f} : f ∈ vanishing S ↔ ∃ D : ℤ, D ≠ 0 ∧ D • f ∈ S.ideal ℤ :=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors ℤ).map (C (σ := S.Var))) ..).trans (by simp)

instance (S) : IsTorsionFree ℤ (S.Poly ℤ ⧸ vanishing S) := .of_smul_eq_zero fun n => Ideal.Quotient.mk_surjective.forall.2 fun f h => or_iff_not_imp_left.2 fun z => by
  rw [← map_zsmul] at h
  obtain ⟨D, d, h⟩ := mem_vanishing.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_vanishing.2 ⟨D * n, mul_ne_zero d z, by rwa [mul_smul]⟩)

def integral (e : Embedded X S) : S.Poly ℤ →+* X.A := e.reduce.toRingHom.comp (MvPolynomial.map (Int.castRingHom k))

theorem integral_eq_zero (e : Embedded X S) {f} (h : f ∈ S.ideal ℤ) : integral e f = 0 :=
  Blocks.ideal_le_ker (φ := (integral e).toIntAlgHom) (fun i f m => by simpa [integral] using! e.aeval_system i f m) h

theorem exists_desc (e : Embedded X S) {B : Type} [CommRing B] [Algebra k B] (ψ : S.Poly ℤ →+* B) (zero : ∀ f ∈ S.ideal ℤ, ψ f = 0) :
    ∃ φ : X.A →ₐ[k] B, ∀ f, φ (integral e f) = ψ f := by
  refine ⟨e.desc (aeval fun v => ψ (.X v)) (Blocks.ideal_le_ker fun i f m => ?_), fun f => (e.desc_reduce ..).trans ?_⟩
  · simp only [aeval_X]
    rw [map_aeval_int ψ fun j => .X ⟨i, j⟩]
    exact zero _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, f, m, by congr!⟩)
  · induction f using MvPolynomial.induction_on <;> simp [*]

theorem exists_toModel (e : Embedded X S) {B : Type} [CommRing B] (π : S.Poly ℤ →+* B) (zero : ∀ f ∈ S.ideal ℤ, π f = 0) :
    ∃ φ : X.A →ₐ[k] k ⊗[ℤ] B, ∀ f, φ (integral e f) = 1 ⊗ₜ π f := by
  let ψ := (Algebra.TensorProduct.includeRight (R := ℤ) (A := k)).toRingHom.comp π
  exact exists_desc e ψ fun f h => by simp [ψ, zero f h]

theorem mk_vanishing (f) (h : f ∈ S.ideal ℤ) : Ideal.Quotient.mk (vanishing S) f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (mem_vanishing.2 ⟨1, one_ne_zero, (one_smul ℤ f).symm ▸ h⟩)

instance {X : Variety Qbar} [Embedded X S] : Base X :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun i => have ⟨_, n, h⟩ := exists_jacobian (S.factor i); h _ (by simpa)⟩

instance [Embedded X S] [Embedded Y T] [a : Base X] [b : Base Y] : Base (X.prod Y) :=
  ⟨a.1, a.2, a.3, have := a.flat; have := b.flat; inferInstanceAs (Flat k (X.A ⊗[k] Y.A)), Sum.rec a.jacobian b.jacobian⟩

theorem exists_base (S : Blocks) : ∃ D : ℕ, 0 < D ∧ ∀ (k : Type) [CommRing k] [IsDomain k] [CharZero k] [IsPrincipalIdealRing k], IsUnit (D : k) →
    ∀ (X : Variety k) [Embedded X S], Base X := by
  choose D d jac using fun i => exists_jacobian (S.factor i)
  obtain ⟨s, span⟩ := IsNoetherian.noetherian (vanishing S)
  choose N n mem using fun f : s => mem_vanishing.1 (span.le (Ideal.subset_span f.2))
  refine ⟨((∏ i, D i) * ∏ f, N f).natAbs, by simp [Finset.prod_eq_zero_iff, d, n], fun k _ _ _ _ unit X e => ?_⟩
  have u {n : ℤ} (h : n ∣ (∏ i, D i) * ∏ f, N f) : IsUnit (n : k) :=
    isUnit_of_dvd_unit (Int.cast_dvd_cast _ _ (Int.dvd_natAbs.2 h)) (by rwa [Int.cast_natCast])
  refine ⟨‹_›, ‹_›, ‹_›, ?_, fun i => jac i k (u ((Finset.dvd_prod_of_mem _ (by simp)).mul_right _))⟩
  obtain ⟨φ, h⟩ := exists_toModel e _ mk_vanishing
  let ψ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k X.A) (Ideal.Quotient.lift (vanishing S) (integral e) fun _ m =>
    (Ideal.span_le (I := RingHom.ker (integral e))).2 (fun f m => RingHom.mem_ker.2 <| (IsUnit.smul_eq_zero (x := integral e f) (u ((Finset.dvd_prod_of_mem N (Finset.mem_univ ⟨f, m⟩)).mul_left _))).1
      (by rw [Int.cast_smul_eq_zsmul, ← map_zsmul, integral_eq_zero e (mem ⟨f, m⟩)])) (span.ge m)).toIntAlgHom
  have : (ψ.comp φ).comp e.reduce = e.reduce := algHom_ext fun v => by
    have : e.reduce (.X v) = integral e (.X v) := by simp [integral]
    simp [this, h, ψ]
  exact .of_retract φ.toLinearMap ψ.toLinearMap (LinearMap.ext (e.surjective.forall.2 (AlgHom.congr_fun this)))

variable (X) [e : Embedded X S] [base : Base X]

theorem finrank_deg_le (g) : finrank k (X.deg (e.degree g)) ≤ finrank Qbar ((S.var Qbar).deg g) := by
  have := base.domain; have := base.charZero; have := base.flat
  let π := (Ideal.Quotient.mkₐ ℤ (vanishing S)).toLinearMap
  have : Module.Finite ℤ ((S.forms ℤ g).map π) := Module.Finite.iff_fg.2 (((S.space ℤ).fg_deg g).map π)
  let b := finBasis ℤ ((S.forms ℤ g).map π)
  choose f hf q using fun i => (b i).2
  have mem {k : Type} [CommRing k] {X : Variety k} (e : Embedded X S) (i) : integral e (f i) ∈ X.deg (e.degree g) :=
    e.reduce_mem fun d n => hf i fun z => n (by rw [coeff_map, z, map_zero])
  have span : X.deg (e.degree g) ≤ .span k (.range fun i => integral e (f i)) := by
    rw [e.deg_eq]
    rintro _ ⟨p, h, rfl⟩
    refine IsWeightedHomogeneous.induction_on (motive := fun p _ => e.reduce.toLinearMap p ∈ Submodule.span k (.range fun i => integral e (f i)))
      (by simp) (fun _ _ _ _ a b => by simpa using add_mem a b) (fun d c w => ?_) h
    let m : (S.forms ℤ g).map π := ⟨_, monomial d 1, isWeightedHomogeneous_monomial _ _ _ w, rfl⟩
    obtain ⟨D, n, z⟩ := mem_vanishing.1 (Ideal.Quotient.eq.1 (show π (∑ i, b.repr m i • f i) = π (monomial d 1) by
      simp only [map_sum, map_zsmul, q]; exact (Submodule.coe_sum ..).symm.trans (congrArg Subtype.val (b.sum_repr m))))
    replace z := integral_eq_zero e z
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul k, smul_eq_zero_iff_right (Int.cast_ne_zero.2 n), map_sub, sub_eq_zero, map_sum] at z
    rw [show e.reduce.toLinearMap (monomial d c) = c • integral e (monomial d 1) by simp [integral, ← map_smul], ← z]
    exact Submodule.smul_mem _ _ (sum_mem fun i _ => map_zsmul (integral e) .. ▸ zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _)
  obtain ⟨φ, h⟩ := exists_toModel (S.embedded Qbar) _ mk_vanishing
  have : Module.Finite k (Submodule.span k (.range fun i => integral e (f i))) := .span_of_finite k (Set.finite_range _)
  have : Module.Finite Qbar ((S.var Qbar).deg g) := Module.Finite.iff_fg.2 ((S.var Qbar).fg_deg g)
  refine (Submodule.finrank_mono span).trans ((finrank_range_le_card _).trans
    (LinearIndependent.fintype_card_le_finrank (b := fun i => ⟨_, mem (S.embedded Qbar) i⟩) (.of_comp (φ.toLinearMap ∘ₗ Submodule.subtype _) ?_)))
  convert Flat.linearIndependent_one_tmul (S := Qbar) (b.linearIndependent.map' _ (Submodule.ker_subtype _)) using 2 with i
  exact (h _).trans (congrArg _ (q i))

theorem exists_basis (c : ℕ) : ∃ C : ℝ, ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → ∀ g : S.ι → ℤ, (∀ i, g i ≤ c * u i) →
    ∃ (β : Idx) (_ : Module.Basis β k (X.deg (e.degree g))), Fintype.card β ≤ C * S.vol fun i => u i := by
  have := base.principal; have := base.domain; have := base.flat
  refine ((S.embedded Qbar).exists_finrank_le fun _ => c).imp fun C h u pos g l => ?_
  have := Module.Finite.iff_fg.2 (X.fg_deg (e.degree g))
  exact ⟨.of _, finBasis .., le_trans (by simpa using! finrank_deg_le X g) (h.2 u g pos fun i => mod_cast l i)⟩

end GaussianVarieties.Jets
