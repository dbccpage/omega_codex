import Gln.GaussianModel.Varieties.Defs
import Gln.GaussianModel.Cohomology.Weil.SmoothEquations
import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Cohomology.Varieties.Geometry.Smooth

noncomputable section
namespace GaussianVarieties
open MvPolynomial GaussianCohomology TensorProduct RamanujanBound RamanujanBound.Variety Function

namespace Blocks
variable (S T : Blocks) (A : Type) [CommRing A]

abbrev space : Variety A := spaces A (Sigma.fst : S.Var → S.ι)

variable {S A} in
theorem aeval_mem_forms {B : Type} [CommRing B] [Algebra B A] {i} {f : MvPolynomial (S.factor i).Var B} {n : ℕ} (h : f.IsHomogeneous n) :
    aeval (fun j => (X ⟨i, j⟩ : S.Poly A)) f ∈ S.forms A (n • Pi.single i 1) := by
  rw [← aeval_map_algebraMap A]
  have h := h.map (algebraMap B A)
  generalize map (algebraMap B A) f = f at h
  rw [f.as_sum, map_sum]
  refine sum_mem fun d m => ?_
  rw [aeval_monomial, ← Algebra.smul_def, ← h (mem_support_iff.1 m), Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul]
  exact Submodule.smul_mem _ _ (IsWeightedHomogeneous.prod _ _ _ fun j _ => by
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using (isWeightedHomogeneous_X A (fun s : S.Var => (Pi.single s.1 1 : S.ι → ℤ)) ⟨i, j⟩).pow (d j))

variable {A} in
theorem map_irr {B : Type} [CommRing B] (φ : S.Poly A →+* B) : Ideal.map (R := S.Poly A) φ (S.space A).irr = ∏ i, Ideal.span (.range fun j => φ (X ⟨i, j⟩)) :=
  (map_prod (Ideal.mapHom φ) (fun i : S.ι => Ideal.span ((X : S.Var → S.Poly A) '' (Sigma.fst ⁻¹' {i}))) .univ).trans <| Finset.prod_congr rfl fun i _ => by
    rw [Ideal.mapHom_apply, Ideal.map_span, ← Set.range_sigmaMk, ← Set.range_comp, ← Set.range_comp]; rfl

instance : (S.space A).Homog (S.ideal A) := homog_span _ <| by
  rintro _ ⟨_, ⟨i, rfl⟩, f, m, rfl⟩
  exact ⟨_, aeval_mem_forms (Factor.homogeneous _ m).choose_spec⟩

@[instance_reducible] def var : Variety A := (S.space A).cut (S.ideal A)

instance embedded : Embedded (S.var A) S where
  degree := .refl _
  reduce := Ideal.Quotient.mkₐ A (S.ideal A)
  reduce_eq_zero := Ideal.Quotient.eq_zero_iff_mem
  deg_eq _ := rfl
  irr_eq := S.map_irr (Ideal.Quotient.mk (S.ideal A))

def inl (s : S.Var) : (S.prod T).Var := ⟨.inl s.1, s.2⟩
def inr (s : T.Var) : (S.prod T).Var := ⟨.inr s.1, s.2⟩

theorem ideal_prod : (S.prod T).ideal A = (S.ideal A).map (rename (R := A) (S.inl T)) ⊔ (T.ideal A).map (rename (R := A) (S.inr T)) := by
  have e {σ τ υ : Type} (a : σ → τ) (b : τ → υ) (f : MvPolynomial σ ℤ) :
      rename b (aeval (fun j => (X (a j) : MvPolynomial τ A)) f) = aeval (fun j => X (b (a j))) f := by
    induction f using MvPolynomial.induction_on <;> simp [*]
  simp only [ideal, Ideal.map_span, ← Ideal.span_union, Set.image_iUnion, Set.image_image, e]
  exact congrArg _ Set.iUnion_sum

@[simp] theorem dim_prod : (S.prod T).dim = S.dim + T.dim := Fintype.sum_sum_type _

theorem vol_prod (u) : (S.prod T).vol u = S.vol (u ∘ .inl) * T.vol (u ∘ .inr) := Fintype.prod_sum_type _

theorem vol_pos {u} (h : ∀ i, 0 < u i) : 0 < S.vol u := Finset.prod_pos fun i _ => pow_pos (h i) _

theorem units_pos {N : Type} [Semiring N] [PartialOrder N] [IsStrictOrderedRing N] {n : N} (h : 0 < n) (i) : 0 < S.units n i := by
  unfold units; split <;> simp [h]

@[simp] theorem cast_units {N : Type} [AddMonoidWithOne N] (n : ℕ) (i) : ((S.units n i : ℕ) : N) = S.units (n : N) i := by simp [units]

theorem axes_mem (u j) : S.axes A u j ∈ S.forms A fun i => u i := by
  convert! IsWeightedHomogeneous.prod .univ _ _ fun i _ =>
    (isWeightedHomogeneous_X A (fun s : S.Var => (Pi.single s.1 1 : S.ι → ℤ)) ⟨i, S.axis j i⟩).pow (u i) using 0
  rw [mem_weightedHomogeneousSubmodule, axes]; congr! 1; ext; simp [Pi.single_apply]

end Blocks

namespace Embedded
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] {X Y : Variety A} {S T : Blocks} (e : Embedded X S) {u : S.ι → ℕ}

theorem reduce_mem {g f} (h : f ∈ S.forms A g) : e.reduce f ∈ X.deg (e.degree g) := e.deg_eq g ▸ ⟨f, h, rfl⟩

theorem surjective : Surjective e.reduce := fun a => by
  induction a using DirectSum.Decomposition.inductionOn X.deg with
  | zero => exact ⟨0, map_zero _⟩
  | @homogeneous g a => exact ((e.deg_eq (e.degree.symm g)).le (by simpa using a.2)).imp fun _ => And.right
  | add _ _ h k => exact e.reduce.range.add_mem h k

def system (i : S.ι) : X.System (S.factor i).Var where
  deg := e.degree (Pi.single i 1)
  val j := e.reduce (.X ⟨i, j⟩)
  mem j := e.reduce_mem (isWeightedHomogeneous_X A _ (⟨i, j⟩ : S.Var))
  irr_le := e.irr_eq.trans_le ((Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans Ideal.le_radical)

theorem irr_le_iff {P : Ideal X.A} [h : P.IsPrime] : X.irr ≤ P ↔ ∃ i, ∀ j, e.reduce (.X ⟨i, j⟩) ∈ P := by
  simp [e.irr_eq, h.prod_le, Ideal.span_le, Set.range_subset_iff]

theorem aeval_system (i) (f) (m : f ∈ (S.factor i).eqs) : aeval (e.system i).val f = 0 :=
  (comp_aeval_apply _ e.reduce.toRingHom.toIntAlgHom f).symm.trans (e.reduce_eq_zero.2 (Ideal.subset_span ⟨_, ⟨i, rfl⟩, f, m, by congr!⟩))

theorem map_irr : (S.space A).irr.map (e.reduce.toRingHom : (S.space A).A →+* X.A) = X.irr :=
  (S.map_irr e.reduce.toRingHom).trans e.irr_eq.symm

def toSpace : Map X (S.space A) := ⟨e.reduce.toRingHom, e.degree.toAddMonoidHom, e.reduce_mem, e.map_irr.ge.trans Ideal.le_radical⟩

instance : e.toSpace.Linear := ⟨e.reduce.commutes⟩

instance (priority := 90) projective [e : Embedded X S] [IsNoetherianRing A] : X.Projective :=
  .of_finite e.toSpace (.of_surjective _ e.surjective) e.degree.bijective (e.map_irr.le.trans Ideal.le_radical)

def unit (u : S.ι → ℕ) : X.G := e.degree fun i => u i

theorem generated {g} (h : ∀ i, 0 ≤ g i) : X.Generated (e.degree g) := fun x =>
  have ⟨_, m, n⟩ := generated_spaces A (Sigma.fst : S.Var → S.ι) h (e.toSpace.pt x); ⟨_, e.reduce_mem m, fun k => n (by
    first | exact k | exact (Map.mem_pt _ m).2 k)⟩

theorem polarises (h : ∀ i, 0 < u i) : X.Polarises (e.unit u) := by
  refine (polarises_spaces A (Sigma.fst : S.Var → S.ι) (g := fun i => u i) (by simpa)).comap e.toSpace (RingHom.isIntegral_of_surjective _ e.surjective)
    e.degree.injective (e.map_irr.le.trans Ideal.le_radical) fun x g => ?_
  obtain ⟨g, rfl⟩ := e.degree.surjective g
  filter_upwards [Filter.eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (-g i)] with n l
  have := e.generated (g := g + n • fun i => (u i : ℤ)) (fun i => by have := h i; simp; nlinarith [l i]) x
  rwa [map_add, map_nsmul] at this

def axes (u : S.ι → ℕ) : X.System (Fin (S.width + 1)) where
  deg := e.unit u
  val j := e.reduce (S.axes A u j)
  mem j := e.reduce_mem (S.axes_mem A u j)
  irr_le := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨l, p⟩ => e.irr_le_iff.2 (by_contra fun n => ?_)
    push Not at n
    choose j n using n
    obtain ⟨j, rfl⟩ := S.axis_surjective j
    have := l (Ideal.subset_span ⟨j, rfl⟩)
    simp only [Blocks.axes, map_prod, map_pow, Ideal.IsPrime.prod_mem_iff] at this
    exact n _ (p.mem_of_pow_mem _ this.choose_spec.2)

section
variable {B : Type} [CommRing B] [Algebra A B] (φ : S.Poly A →ₐ[A] B) (h : S.ideal A ≤ RingHom.ker φ)

def desc : X.A →ₐ[A] B := e.reduce.liftOfSurjective e.surjective φ fun _ m => h (e.reduce_eq_zero.1 m)

@[simp] theorem desc_reduce (f) : e.desc φ h (e.reduce f) = φ f := AlgHom.liftOfSurjective_apply ..

theorem _root_.GaussianVarieties.Blocks.ideal_le_ker {φ : S.Poly A →ₐ[A] B} (h : ∀ i, ∀ f ∈ (S.factor i).eqs, aeval (fun j => φ (.X ⟨i, j⟩)) f = 0) :
    S.ideal A ≤ RingHom.ker φ := Ideal.span_le.2 <| by
  rintro _ ⟨_, ⟨i, rfl⟩, f, m, rfl⟩
  refine Eq.trans ?_ (h i f m)
  clear m; induction f using MvPolynomial.induction_on <;> simp_all

variable (s : ∀ i, Y.System (S.factor i).Var) (h : ∀ i, ∀ f ∈ (S.factor i).eqs, aeval (s i).val f = 0)

def lift : Map Y X where
  ring := (e.desc (aeval fun v : S.Var => (s v.1).val v.2) (Blocks.ideal_le_ker (by simpa))).toRingHom
  deg := (Fintype.linearCombination ℤ fun i => (s i).deg).toAddMonoidHom.comp e.degree.symm.toAddMonoidHom
  map_mem {g a} m := by
    obtain ⟨f, k, rfl⟩ := (e.deg_eq (e.degree.symm g)).le (by simpa using m)
    simpa using Y.aeval_mem (Fintype.linearCombination ℤ fun i => (s i).deg).toAddMonoidHom (v := fun v : S.Var => (s v.1).val v.2)
      (fun v => by simpa using (s v.1).mem v.2) k
  irr_le := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨l, p⟩ => ?_
    obtain ⟨i, m⟩ := e.irr_le_iff.1 (Ideal.map_le_iff_le_comap.1 l)
    exact (s i).irr_le.trans (p.radical_le_iff.2 (by simpa [Ideal.span_le, Set.range_subset_iff] using m))

instance : (e.lift s h).Linear := ⟨fun _ => AlgHom.commutes ..⟩

@[simp] theorem lift_reduce (f) : (e.lift s h).ring (e.reduce f) = aeval (fun v : S.Var => (s v.1).val v.2) f := by simp [lift]

@[simp] theorem lift_degree (g) : (e.lift s h).deg (e.degree g) = ∑ i, g i • (s i).deg := by simp [lift, Fintype.linearCombination_apply]

end

theorem hom_ext {f g : Map Y X} [f.Linear] [g.Linear] (ring : ∀ v, f.ring (e.reduce (.X v)) = g.ring (e.reduce (.X v)))
    (deg : ∀ i, f.deg (e.degree (Pi.single i 1)) = g.deg (e.degree (Pi.single i 1))) : f = g :=
  Map.ext (RingHom.ext (e.surjective.forall.2 (AlgHom.congr_fun (algHom_ext (f := f.alg.comp e.reduce) (g := g.alg.comp e.reduce) ring)))) <|
    AddMonoidHom.ext <| e.degree.surjective.forall.2 <| DFunLike.congr_fun (f := f.deg.comp e.degree.toAddMonoidHom)
      (g := g.deg.comp e.degree.toAddMonoidHom) <| AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int (deg i)

abbrev transport (e' : Embedded Y S) : Map Y X := e.lift e'.system e'.aeval_system

theorem transport_reduce (e' : Embedded Y S) (f) : (e.transport e').ring (e.reduce f) = e'.reduce f :=
  (e.lift_reduce ..).trans (DFunLike.congr_fun (aeval_unique e'.reduce).symm f)

theorem transport_degree (e' : Embedded Y S) (g) : (e.transport e').deg (e.degree g) = e'.degree g := by
  simp only [lift_degree, system, ← map_zsmul, ← map_sum]; congr; ext; simp [Pi.single_apply]

theorem transport_comp (e' : Embedded Y S) : (e.transport e').comp (e'.transport e) = .id X :=
  e.hom_ext (fun _ => (congrArg _ (e.transport_reduce e' _)).trans (e'.transport_reduce e _))
    fun _ => (congrArg _ (e.transport_degree e' _)).trans (e'.transport_degree e _)

section
variable (e' : Embedded Y T)

def prodReduce : (S.prod T).Poly A →ₐ[A] X.A ⊗[A] Y.A := aeval fun
  | ⟨.inl i, j⟩ => e.reduce (.X ⟨i, j⟩) ⊗ₜ 1
  | ⟨.inr i, j⟩ => 1 ⊗ₜ e'.reduce (.X ⟨i, j⟩)

@[simp] theorem prodReduce_inl (f) : e.prodReduce e' (rename (S.inl T) f) = e.reduce f ⊗ₜ 1 :=
  AlgHom.congr_fun (φ₁ := (e.prodReduce e').comp (rename (S.inl T))) (φ₂ := Algebra.TensorProduct.includeLeft.comp e.reduce)
    (algHom_ext fun _ => by simp [prodReduce, Blocks.inl]) f

@[simp] theorem prodReduce_inr (f) : e.prodReduce e' (rename (S.inr T) f) = 1 ⊗ₜ e'.reduce f :=
  AlgHom.congr_fun (φ₁ := (e.prodReduce e').comp (rename (S.inr T))) (φ₂ := Algebra.TensorProduct.includeRight.comp e'.reduce)
    (algHom_ext fun _ => by simp [prodReduce, Blocks.inr]) f

end

instance prod [e : Embedded X S] [e' : Embedded Y T] : Embedded (X.prod Y) (S.prod T) where
  degree := (LinearEquiv.sumArrowLequivProdArrow S.ι T.ι ℤ ℤ).toAddEquiv.trans (e.degree.prodCongr e'.degree)
  reduce := e.prodReduce e'
  reduce_eq_zero {f} := by
    have i := S.ideal_prod T A
    constructor
    · let q := Ideal.Quotient.mkₐ A ((S.prod T).ideal A)
      let ψ := Algebra.TensorProduct.productMap
        (e.desc (q.comp (rename (S.inl T))) fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (i.ge (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m))))
        (e'.desc (q.comp (rename (S.inr T))) fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (i.ge (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m))))
      have : ψ.comp (e.prodReduce e') = q := algHom_ext <| by rintro ⟨i | i, j⟩ <;> simp [ψ, prodReduce, Blocks.inl, Blocks.inr]
      exact fun z => Ideal.Quotient.eq_zero_iff_mem.1 ((AlgHom.congr_fun this f).symm.trans ((congrArg ψ z).trans (map_zero ψ)))
    · refine fun m => (i.trans_le (c := RingHom.ker (e.prodReduce e')) (sup_le ?_ ?_)) m <;> refine Ideal.map_le_iff_le_comap.2 fun f m => ?_
      · simp [e.reduce_eq_zero.2 m]
      · simp [e'.reduce_eq_zero.2 m]
  deg_eq g := by
    refine le_antisymm (Submodule.map₂_le.2 fun a ma b mb => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := (e.deg_eq (g ∘ .inl)).le ma
      obtain ⟨b, hb, rfl⟩ := (e'.deg_eq (g ∘ .inr)).le mb
      refine ⟨rename (S.inl T) a * rename (S.inr T) b, ?_, show e.prodReduce e' _ = _ by simp⟩
      let j := (LinearEquiv.sumArrowLequivProdArrow S.ι T.ι ℤ ℤ).symm.toAddMonoidHom
      have x := isWeightedHomogeneous_X A fun s : (S.prod T).Var => (Pi.single s.1 1 : S.ι ⊕ T.ι → ℤ)
      rw [rename_eq_aeval, rename_eq_aeval]
      refine ((S.prod T).space A).mul_mem (((S.prod T).space A).aeval_mem (j.comp (.inl ..)) (fun s => ?_) ha)
        (((S.prod T).space A).aeval_mem (j.comp (.inr ..)) (fun s => ?_) hb) (funext <| Sum.rec (fun _ => add_zero _) fun _ => zero_add _)
      · exact fun _ n => (x _ n).trans (Sum.elim_single_zero ..).symm
      · exact fun _ n => (x _ n).trans (Sum.elim_zero_single ..).symm
    · rintro _ ⟨f, m, rfl⟩
      refine (X.prod Y).aeval_mem ((LinearEquiv.sumArrowLequivProdArrow S.ι T.ι ℤ ℤ).toAddEquiv.trans (e.degree.prodCongr e'.degree)).toAddMonoidHom ?_ m
      rintro ⟨i | i, j⟩
      · rw [← Sum.elim_single_zero]
        exact Submodule.apply_mem_map₂ _ ((e.system i).mem j) (show 1 ∈ Y.deg (e'.degree 0) by simpa using Y.one_mem)
      · rw [← Sum.elim_zero_single]
        exact Submodule.apply_mem_map₂ _ (show 1 ∈ X.deg (e.degree 0) by simpa using X.one_mem) ((e'.system i).mem j)
  irr_eq := by
    change Ideal.mapHom _ X.irr * Ideal.mapHom _ Y.irr = _
    rw [e.irr_eq, e'.irr_eq, map_prod, map_prod, Fintype.prod_sum_type]
    refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_congr rfl fun i _ => ?_) <;> rw [Ideal.mapHom_apply, Ideal.map_span, ← Set.range_comp]
    · exact congrArg (Ideal.span <| .range ·) (funext fun j => ((congrArg _ (rename_X ..).symm).trans (e.prodReduce_inl e' (.X ⟨i, j⟩))).symm)
    · exact congrArg (Ideal.span <| .range ·) (funext fun j => ((congrArg _ (rename_X ..).symm).trans (e.prodReduce_inr e' (.X ⟨i, j⟩))).symm)

@[simp] theorem prod_reduce [e' : Embedded Y T] (f) : (Embedded.prod (e := e) (e' := e')).reduce f = e.prodReduce e' f := rfl

@[simp] theorem prod_degree [e' : Embedded Y T] (g) : (Embedded.prod (e := e) (e' := e')).degree g = (e.degree (g ∘ .inl), e'.degree (g ∘ .inr)) := rfl

@[simp] theorem prod_unit [e' : Embedded Y T] (u) : (Embedded.prod (e := e) (e' := e')).unit u = (e.unit (u ∘ .inl), e'.unit (u ∘ .inr)) := rfl

variable (S) in
theorem _root_.GaussianVarieties.Blocks.smooth : (S.var Qbar).IsSmooth ∧ (S.var Qbar).PureDim S.dim := by
  classical
  have onto : Surjective (Sigma.fst : S.Var → S.ι) := fun i => ⟨⟨i, 0⟩, rfl⟩
  have : (S.space Qbar).Integral := integral_spaces onto
  have κ := (Fintype.equivFin (Σ i, Fin (S.factor i).c)).symm
  refine Weil.smooth_of_independent (X := S.space Qbar) (c := Fintype.card (Σ i, Fin (S.factor i).c)) ?_ fun x hx => ?_
  · simpa [Finset.sum_add_distrib, Blocks.dim] using dim_spaces (k := Qbar) onto
  obtain ⟨v, l, -⟩ := Point.exists_coords_ne x.ideal.one_notMem
  obtain ⟨z, e⟩ : ∃ z : S.Var → Qbar, ∀ p : S.Poly Qbar, v.eval p = aeval z p := ⟨_, DFunLike.congr_fun (aeval_unique (R := Qbar) v.eval)⟩
  have zero (p : S.Poly Qbar) (m : p ∈ x.ideal) : aeval z p = 0 := e p ▸ core_le (l m)
  let ρ (i) : MvPolynomial (S.factor i).Var ℚ →+* S.Poly Qbar := (aeval fun j => (.X ⟨i, j⟩ : S.Poly Qbar)).toRingHom
  have val (i f) : aeval z (ρ i f) = aeval (fun j => z ⟨i, j⟩) f := by induction f using MvPolynomial.induction_on <;> simp_all [ρ]
  have int (i f) : ρ i (map (Int.castRingHom ℚ) f) = aeval (fun j => (.X ⟨i, j⟩ : S.Poly Qbar)) f := by
    clear val; induction f using MvPolynomial.induction_on <;> simp_all [ρ]
  have mem (i) : ∀ f ∈ map (Int.castRingHom ℚ) '' (S.factor i).eqs, ρ i f ∈ S.ideal Qbar :=
    Set.forall_mem_image.2 fun f m => Ideal.subset_span ⟨_, ⟨i, rfl⟩, f, m, (int ..).symm⟩
  choose f m ind loc using fun i => (S.factor i).smooth.jacobian (fun j => z ⟨i, j⟩)
    (fun z0 => v.relevant <| (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans <| Ideal.span_le.2 <| by
      rintro _ ⟨⟨_, j⟩, rfl, rfl⟩; exact (e _).trans ((aeval_X ..).trans congr($z0 j)))
    fun f m => (val ..).symm.trans (zero _ (hx (mem i f m)))
  choose n hn using fun i a => (S.factor i).smooth.homogeneous _ (m i a)
  let t (a : Σ i, Fin (S.factor i).c) := ρ a.1 (f a.1 a.2)
  refine ⟨fun a => ⟨_, t (κ a), Blocks.aeval_mem_forms (hn ..)⟩, fun _ => mem _ _ (m ..), fun a ha => ?_, ?_⟩
  · refine (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl x.Ring _ a).1 (Ideal.mem_comap.1 ((Ideal.span_le.2 ?_) ha))
    rintro _ ⟨_, ⟨i, rfl⟩, g, mg, rfl⟩
    obtain ⟨u, nu, hu⟩ := loc i _ ⟨g, mg, rfl⟩
    replace hu := Ideal.mem_map_of_mem (ρ i) hu
    rw [Ideal.map_span, ← Set.range_comp, map_mul, int] at hu
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl x.Ring ..).2 ⟨ρ i u, fun m => nu ((val ..).symm.trans (zero _ m)),
      Ideal.span_mono (s := .range (ρ i ∘ f i)) (by rintro _ ⟨a, rfl⟩; exact ⟨κ.symm ⟨i, a⟩, congrArg t (κ.apply_symm_apply _)⟩) hu⟩
  choose M hM using fun i => Matrix.mulVec_surjective_iff_exists_right_inverse (A := .of fun a j => aeval (fun j => z ⟨i, j⟩) (pderiv j (f i a))).1 <|
    LinearMap.range_eq_top (f := Matrix.mulVecLin _).1 <| Submodule.eq_top_of_finrank_eq <|
      (LinearIndependent.rank_matrix (M := .of fun a j => aeval (fun j => z ⟨i, j⟩) (pderiv j (f i a))) (ind i)).trans (by simp)
  let D (a : Σ i, Fin (S.factor i).c) : Derivation Qbar (S.Poly Qbar) (S.Poly Qbar) := ∑ j, M a.1 j a.2 • pderiv ⟨a.1, j⟩
  have same (i j p) : pderiv (⟨i, j⟩ : S.Var) (ρ i p) = ρ i (pderiv j p) := by
    clear * -; induction p using MvPolynomial.induction_on <;> simp_all [ρ, Pi.single_apply, apply_ite]
  have other (i i' j p) (h : i' ≠ i) : pderiv (⟨i, j⟩ : S.Var) (ρ i' p) = 0 := by
    clear * - h; induction p using MvPolynomial.induction_on <;> simp_all [ρ]
  have one (a b) : aeval z (D a (t b)) = if b = a then 1 else 0 := by
    have (p : S.Poly Qbar) : D a p = ∑ j, M a.1 j a.2 • pderiv (⟨a.1, j⟩ : S.Var) p :=
      map_sum (AddMonoidHom.mk' (fun D : Derivation Qbar (S.Poly Qbar) (S.Poly Qbar) => D p) fun _ _ => rfl) _ _
    obtain ⟨⟨i, a⟩, i', b⟩ := a, b
    obtain rfl | h := eq_or_ne i' i
    · simp only [this, t, same, map_sum, map_smul, val]
      simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using congr($(hM i') b a)
    · simp [this, t, other _ _ _ _ h, h]
  have : aeval z (Matrix.of fun a b => D (κ a) (t (κ b))).det = 1 := by
    refine (AlgHom.map_det ..).trans (.trans (congrArg _ ?_) Matrix.det_one); ext
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, one, κ.injective.eq_iff, Matrix.one_apply, eq_comm]
  exact .of_det (D <| κ ·) fun m => one_ne_zero (this.symm.trans (zero _ m))

theorem smooth {X : Variety Qbar} (e : Embedded X S) : X.IsSmooth ∧ X.PureDim S.dim :=
  have a := (S.embedded Qbar).transport_comp e; have b := e.transport_comp (S.embedded Qbar)
  open GaussianCohomology.Statement Statement.Variety in ⟨isSmooth_of_inverse a b S.smooth.1, pureDim_of_inverse a b S.smooth.2⟩

instance (priority := 90) isSmooth {X : Variety Qbar} [e : Embedded X S] : X.IsSmooth := e.smooth.1

end Embedded
end GaussianVarieties
