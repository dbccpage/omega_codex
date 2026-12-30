import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.MultiplicityOneProduct
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFunctors
import Gln.Reciprocity.RegularWeight.Families.Patching.AnnihilatorPullback
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PowerSeriesQuotients
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing

noncomputable section
namespace ChangeOfWeight
namespace NullIdealFibreSum

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

def levelGeneratingSet (𝔇 : PatchedFunctor A Δ Tp U) (Dn : ℕ → Set G) (m : ℕ) (thn : ∀ n, G → ℕ → 𝔇.H n) {nY : ℕ}
    (tY : Fin nY → Tp) (n : ℕ) : Set (𝔇.H n) :=
  {x | ∃ γ ∈ Dn n, ∃ e < m, x = thn n γ e} ∪ Set.range (fun j => 𝔇.ut n (tY j))

def evP (𝔇 : PatchedFunctor A Δ Tp U) (Dn : ℕ → Set G) (m : ℕ) (thn : ∀ n, G → ℕ → 𝔇.H n) :
    MvPolynomial (HeckePolynomialVariable Dn m Tp) A →+* ∀ n, 𝔇.H n :=
  MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s)
    (Sum.elim (fun x n => thn n (x.1.1 n) x.2) (fun t n => 𝔇.ut n t))

def generatorKind (𝔇 : PatchedFunctor A Δ Tp U) (Dn : ℕ → Set G) (m : ℕ) (thn : ∀ n, G → ℕ → 𝔇.H n) {nY : ℕ}
    (tY : Fin nY → Tp) (σ : ∀ n, 𝔇.H n) (n : ℕ) : Fin m ⊕ Fin nY → Prop :=
  Sum.elim (fun e => ∃ γ ∈ Dn n, σ n = thn n γ e) (fun j => 𝔇.ut n (tY j) = σ n)

theorem var_exists (𝔇 : PatchedFunctor A Δ Tp U) (Dn : ℕ → Set G) (m : ℕ) (thn : ∀ n, G → ℕ → 𝔇.H n) {nY : ℕ}
    (tY : Fin nY → Tp) (hD : ∀ n, (Dn n).Nonempty) (σ : ∀ n, 𝔇.H n)
    (hσ : ∀ n, σ n ∈ levelGeneratingSet 𝔇 Dn m thn tY n) :
    ∃ w : HeckePolynomialVariable Dn m Tp, σ - evP 𝔇 Dn m thn (MvPolynomial.X w) ∈ ultrafilterNullIdeal₂ U 𝔇.H := by
  have hR : ∀ n, ∃ i, generatorKind 𝔇 Dn m thn tY σ n i := by
    intro n
    rcases hσ n with ⟨γ, hγ, e, he, h⟩ | ⟨j, hj⟩
    · exact ⟨Sum.inl ⟨e, he⟩, γ, hγ, h⟩
    · exact ⟨Sum.inr j, hj⟩
  obtain ⟨i, hi⟩ := ultra_kind (generatorKind 𝔇 Dn m thn tY σ) hR U
  rcases i with e | j
  · let γ : ℕ → G := fun n => if h : ∃ γ ∈ Dn n, σ n = thn n γ e then h.choose else (hD n).some
    have hγ : ∀ n, γ n ∈ Dn n := fun n => by
      simp only [γ]
      split_ifs with h
      · exact h.choose_spec.1
      · exact (hD n).some_mem
    refine ⟨Sum.inl (⟨γ, hγ⟩, e), ?_⟩
    rw [mem_ultrafilterNullIdeal]
    filter_upwards [Ultrafilter.mem_coe.2 hi] with n hn
    have hn' : ∃ γ ∈ Dn n, σ n = thn n γ e := hn
    have hγn : γ n = hn'.choose := dif_pos hn'
    simp only [evP, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Pi.sub_apply]
    rw [sub_eq_zero, hγn]
    exact hn'.choose_spec.2
  · refine ⟨Sum.inr (tY j), ?_⟩
    rw [mem_ultrafilterNullIdeal]
    filter_upwards [Ultrafilter.mem_coe.2 hi] with n hn
    have hn' : 𝔇.ut n (tY j) = σ n := hn
    simp only [evP, MvPolynomial.eval₂Hom_X', Sum.elim_inr, Pi.sub_apply]
    rw [sub_eq_zero]
    exact hn'.symm

def auxiliaryChoiceDatum (𝔇 : PatchedFunctor A Δ Tp U) (Dn : ℕ → Set G) (m : ℕ) (thn : ∀ n, G → ℕ → 𝔇.H n) {nY : ℕ}
    (tY : Fin nY → Tp) (hD : ∀ n, (Dn n).Nonempty)
    (σ : {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ levelGeneratingSet 𝔇 Dn m thn tY n}) : HeckePolynomialVariable Dn m Tp :=
  (var_exists 𝔇 Dn m thn tY hD σ.1 σ.2).choose

theorem ev_rename (𝔇 : PatchedFunctor A Δ Tp U) (Dn : ℕ → Set G) (m : ℕ) (thn : ∀ n, G → ℕ → 𝔇.H n) {nY : ℕ}
    (tY : Fin nY → Tp) (hD : ∀ n, (Dn n).Nonempty)
    (g : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ levelGeneratingSet 𝔇 Dn m thn tY n} A) :
    MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val g -
      evP 𝔇 Dn m thn (MvPolynomial.rename (auxiliaryChoiceDatum 𝔇 Dn m thn tY hD) g) ∈ ultrafilterNullIdeal₂ U 𝔇.H := by
  rw [← Ideal.Quotient.eq]
  have key : (Ideal.Quotient.mk (ultrafilterNullIdeal₂ U 𝔇.H)).comp (MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val) =
      ((Ideal.Quotient.mk (ultrafilterNullIdeal₂ U 𝔇.H)).comp (evP 𝔇 Dn m thn)).comp
        (MvPolynomial.rename (auxiliaryChoiceDatum 𝔇 Dn m thn tY hD)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evP]
    · intro σ
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X]
      rw [Ideal.Quotient.eq]
      exact (var_exists 𝔇 Dn m thn tY hD σ.1 σ.2).choose_spec
  exact RingHom.congr_fun key g

theorem alpha_eq (𝔇 : PatchedFunctor A Δ Tp U) (Dn : ℕ → Set G) (m : ℕ) (thn : ∀ n, G → ℕ → 𝔇.H n) (p : ℕ)
    (Th : (ℕ → G) → ℕ → 𝔇.Tr p)
    (hTh : ∀ (γ : ℕ → G) (e : ℕ), (∀ n, γ n ∈ Dn n) →
      Th γ e = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => thn n (γ n) e)) :
    MvPolynomial.eval₂Hom (𝔇.alg p)
      (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => Th x.1.1 x.2) (𝔇.utT p)) =
      (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp (evP 𝔇 Dn m thn) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [evP, PatchedFunctor.alg]
    rfl
  · rintro (x | t)
    · simp [evP, hTh x.1.1 x.2 x.1.2]
    · simp [evP, PatchedFunctor.utT]
end

end NullIdealFibreSum
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing

noncomputable section
namespace ChangeOfWeight
namespace NullIdealFibreSum

theorem sum_fiber_C {A R β : Type} [CommRing A] [CommRing R] [DecidableEq R] (C : A →+* R) (φ : β → R)
    (s : Finset β) (c : β → A) :
    ∑ x ∈ s.image φ, C (∑ y ∈ s.filter (fun y => φ y = x), c y) * x = ∑ y ∈ s, C (c y) * φ y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := s.image φ) (fun y hy => Finset.mem_image_of_mem φ hy)]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  rw [(Finset.mem_filter.1 hy).2]

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {Δ : Type} [Monoid Δ] {Tp : Type}
  [One Tp] {U : Ultrafilter ℕ}

theorem core (hS : T.GeneratorSequencesSurject) (l : ℕ) (hl : l.Prime) (hfA : Finite (A ⧸ IsLocalRing.maximalIdeal A))
    (hc : IsAdicComplete (IsLocalRing.maximalIdeal A) A) (hlA : ((l : ℕ) : A) ∈ IsLocalRing.maximalIdeal A)
    (𝔇 : PatchedFunctor A Δ Tp U) (hI : 𝔇.I = IsLocalRing.maximalIdeal A) (t : Tp) (u : A)
    (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ)) (hA : IsAnchoredToCones 𝔇 t u l 𝒦) (Dn : ℕ → Set G) (m : ℕ) (hm : 0 < m)
    (thn : ∀ n, G → ℕ → 𝔇.H n) {nY : ℕ} (tY : Fin nY → Tp) (hD : ∀ n, (Dn n).Nonempty)
    (hgen : ∀ n (h : 𝔇.H n), ∃ h' ∈ Subring.closure (Set.range (𝔇.s n) ∪ levelGeneratingSet 𝔇 Dn m thn tY n ∪
      {y | ∃ x ∈ levelGeneratingSet 𝔇 Dn m thn tY n, x * y = 1}), ∀ (a : FiniteCoefficientModule A Δ),
      (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ j (v : (𝔇.D n a).X j), h • v = h' • v)
    (ι : Type) [Finite ι] (Mι : ι → ProfiniteCoefficientModule A Δ)
    (hF : ∀ i j, ∃ (s : Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (Mι i) j)) (c : ℕ), ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (Mι i) j,
      ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (Mι i) j → A, (((l : ℕ) : ∀ n, 𝔇.H n) ^ c) • x = ∑ y ∈ s, (RingHom.pi 𝔇.s) (coef y) • y) :
    (∀ F : ∀ n, 𝔇.H n, ∃ g : MvPolynomial (HeckePolynomialVariable Dn m Tp) A, algebraMap _ (𝔇.Tr l) F -
      algebraMap _ (𝔇.Tr l) (evP 𝔇 Dn m thn g) ∈ deltaFunctorAnnihilator 𝔇 l 𝒦 (fun M => ∃ i, M = Mι i)) ∧
    ∃ s : Finset (MvPolynomial (HeckePolynomialVariable Dn m Tp) A), ∀ g, ∃ c : MvPolynomial (HeckePolynomialVariable Dn m Tp) A → A,
      algebraMap _ (𝔇.Tr l) (evP 𝔇 Dn m thn (g - ∑ x ∈ s, MvPolynomial.C (c x) * x)) ∈
        deltaFunctorAnnihilator 𝔇 l 𝒦 (fun M => ∃ i, M = Mι i) := by
  set P : ProfiniteCoefficientModule A Δ → Prop := fun M => ∃ i, M = Mι i with hP
  have hne : ∀ n, (levelGeneratingSet 𝔇 Dn m thn tY n).Nonempty := fun n =>
    let ⟨γ, hγ⟩ := hD n
    ⟨thn n γ 0, Or.inl ⟨γ, hγ, 0, hm, rfl⟩⟩
  obtain ⟨h1, h2⟩ := hS l A Δ Tp U 𝔇 t u (levelGeneratingSet 𝔇 Dn m thn tY) ι Mι hl hfA hc hlA hI hne hgen hF
  set v := auxiliaryChoiceDatum 𝔇 Dn m thn tY hD with hv
  have tr : ∀ (c : ℕ) (h : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ levelGeneratingSet 𝔇 Dn m thn tY n} A)
      (F : ∀ n, 𝔇.H n), (∀ i j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (Mι i) j), (((l : ℕ) : ∀ n, 𝔇.H n) ^ c *
        (F - MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val h)) • x = 0) →
      algebraMap _ (𝔇.Tr l) F - algebraMap _ (𝔇.Tr l) (evP 𝔇 Dn m thn (MvPolynomial.rename v h)) ∈
        deltaFunctorAnnihilator 𝔇 l 𝒦 P := by
    intro c h F hx
    have e1 : ((l : ℕ) : ∀ n, 𝔇.H n) ^ c * (F - MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val h) ∈
        limitCohomologyAnnihilator 𝔇 t u P := by
      rintro M ⟨i, rfl⟩ j x
      exact hx i j x
    have e2 := Ideal.mul_mem_left _ (((l : ℕ) : ∀ n, 𝔇.H n) ^ c)
      (ultrafilterNullIdeal_le_limitCohomologyAnnihilator 𝔇 t u P (ev_rename 𝔇 Dn m thn tY hD h))
    have e3 := algebraMap_mem_annT_of_mem_annB 𝔇 t u l 𝒦 hA P _ (Ideal.add_mem _ e1 e2)
    rw [← mul_add, sub_add_sub_cancel, map_mul, map_pow, map_natCast, map_sub] at e3
    exact mem_deltaFunctorAnnihilator_of_pow_mul_mem 𝔇 l 𝒦 P c _ e3
  have ha0 : ∀ F : ∀ n, 𝔇.H n, ∃ h : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ levelGeneratingSet 𝔇 Dn m thn tY n} A,
      algebraMap _ (𝔇.Tr l) F - algebraMap _ (𝔇.Tr l) (evP 𝔇 Dn m thn (MvPolynomial.rename v h)) ∈
        deltaFunctorAnnihilator 𝔇 l 𝒦 P := by
    intro F
    obtain ⟨g, c, hg⟩ := h1 F
    exact ⟨g, tr c g F hg⟩
  refine ⟨fun F => ?_, ?_⟩
  · obtain ⟨h, hh⟩ := ha0 F
    exact ⟨_, hh⟩
  choose φ hφ using fun w => ha0 (evP 𝔇 Dn m thn (MvPolynomial.X w))
  let Φ : MvPolynomial (HeckePolynomialVariable Dn m Tp) A →+*
      MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ levelGeneratingSet 𝔇 Dn m thn tY n} A :=
    MvPolynomial.eval₂Hom MvPolynomial.C φ
  have hΦ : ∀ g, algebraMap _ (𝔇.Tr l) (evP 𝔇 Dn m thn g) -
      algebraMap _ (𝔇.Tr l) (evP 𝔇 Dn m thn (MvPolynomial.rename v (Φ g))) ∈ deltaFunctorAnnihilator 𝔇 l 𝒦 P := by
    intro g
    rw [← Ideal.Quotient.eq]
    have key : ((Ideal.Quotient.mk (deltaFunctorAnnihilator 𝔇 l 𝒦 P)).comp (algebraMap _ (𝔇.Tr l))).comp (evP 𝔇 Dn m thn) =
        ((((Ideal.Quotient.mk (deltaFunctorAnnihilator 𝔇 l 𝒦 P)).comp (algebraMap _ (𝔇.Tr l))).comp (evP 𝔇 Dn m thn)).comp
          (MvPolynomial.rename v).toRingHom).comp Φ := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [Φ]
      · intro w
        simp only [RingHom.comp_apply, Φ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [Ideal.Quotient.eq]
        exact hφ w
    exact RingHom.congr_fun key g
  obtain ⟨s, c, h2'⟩ := h2
  refine ⟨s.image (MvPolynomial.rename v), fun g => ?_⟩
  obtain ⟨coef, hcoef⟩ := h2' (Φ g)
  have e4 := tr c (Φ g - ∑ y ∈ s, MvPolynomial.C (coef y) * y) 0 (fun i j x => by
    rw [zero_sub, mul_neg, ← neg_one_mul, mul_smul, hcoef i j x, smul_zero])
  refine ⟨fun x => ∑ y ∈ s.filter (fun y => MvPolynomial.rename v y = x), coef y, ?_⟩
  rw [sum_fiber_C]
  have e5 := Ideal.add_mem _ (hΦ g) ((Ideal.neg_mem_iff _).2 e4)
  convert e5 using 1
  simp only [map_sub, map_sum, map_mul, MvPolynomial.rename_C, map_zero]
  ring

end
end NullIdealFibreSum
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements Function

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

theorem cosetKernelConvolution_biinvariant₂ {G A : Type} [Group G] [CommRing A] (H : Subgroup G) (f g : G → A)
    (hf : ∀ a ∈ H, ∀ b ∈ H, ∀ x, f (a * x * b) = f x) (hg : ∀ a ∈ H, ∀ b ∈ H, ∀ x, g (a * x * b) = g x) :
    ∀ a ∈ H, ∀ b ∈ H, ∀ x, cosetKernelConvolution₂ H f g (a * x * b) = cosetKernelConvolution₂ H f g x := by
  intro a ha b hb x
  unfold cosetKernelConvolution₂
  have r : ∀ y : G ⧸ H, f y.out * g (y.out⁻¹ * (a * x * b)) = f y.out * g (y.out⁻¹ * (a * x)) := by
    intro y
    have := hg 1 H.one_mem b hb (y.out⁻¹ * (a * x))
    rw [one_mul] at this
    rw [← this, ← mul_assoc (y.out⁻¹)]
  simp_rw [r]
  rw [← finsum_comp_equiv (MulAction.toPerm (α := G) (β := G ⧸ H) a)]
  refine finsum_congr fun y => ?_
  have e : (MulAction.toPerm (α := G) (β := G ⧸ H) a) y = QuotientGroup.mk (a * y.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' y]
    rfl
  have hw := QuotientGroup.eq.1 (e.symm.trans (QuotientGroup.out_eq' _).symm)
  set w := (a * y.out)⁻¹ * ((MulAction.toPerm (α := G) (β := G ⧸ H) a) y).out
  have ew : ((MulAction.toPerm (α := G) (β := G ⧸ H) a) y).out = a * y.out * w := by simp only [w]; group
  rw [ew, hf a ha w hw]
  congr 1
  have := hg w⁻¹ (H.inv_mem hw) 1 H.one_mem (y.out⁻¹ * x)
  rw [mul_one] at this
  rw [← this]
  congr 1
  group

open Classical in
def pick {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (s : GL (Fin m) K) (q : GL (Fin m) K ⧸ iwahoriSubgroup L m) : GL (Fin m) K :=
  if h : ∃ k : iwahoriSubgroup L m, (QuotientGroup.mk ((k : GL (Fin m) K) * s) : GL (Fin m) K ⧸ iwahoriSubgroup L m) = q then
    (h.choose : GL (Fin m) K) else 1

theorem goodK_cosetKernelConvolution (hD : IwahoriHeckeAction.IwahoriDoubleCosetFinite) {K A : Type} [Field K] [CommRing A] (L : DiscretelyValuedFieldData K) (m : ℕ)
    (f g : GL (Fin m) K → A) (hf : GoodK (iwahoriSubgroup L m) f) (hg : GoodK (iwahoriSubgroup L m) g) :
    GoodK (iwahoriSubgroup L m) (cosetKernelConvolution₂ (iwahoriSubgroup L m) f g) := by
  classical
  refine ⟨cosetKernelConvolution_biinvariant₂ _ f g hf.1 hg.1, ?_⟩
  obtain ⟨S₁, h₁⟩ := hf.2
  obtain ⟨S₂, h₂⟩ := hg.2
  refine ⟨S₁.biUnion fun s₁ => S₂.biUnion fun s₂ => (hD K L m s₂).toFinset.image fun q => s₁ * pick L m s₂ q * s₂,
    fun x hx => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : GL (Fin m) K ⧸ iwahoriSubgroup L m, f y.out * g (y.out⁻¹ * x) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (finsum_eq_zero_of_forall_eq_zero h)
  obtain ⟨s₁, hs₁, a, ha, b, hb, e₁⟩ := h₁ _ (left_ne_zero_of_mul hy)
  obtain ⟨s₂, hs₂, c, hc, d, hd, e₂⟩ := h₂ _ (right_ne_zero_of_mul hy)
  have hq : ∃ k : iwahoriSubgroup L m, (QuotientGroup.mk ((k : GL (Fin m) K) * s₂) : GL (Fin m) K ⧸ iwahoriSubgroup L m) =
      QuotientGroup.mk (b * c * s₂) := ⟨⟨b * c, (iwahoriSubgroup L m).mul_mem hb hc⟩, rfl⟩
  have hp : QuotientGroup.mk (pick L m s₂ (QuotientGroup.mk (b * c * s₂)) * s₂) =
      (QuotientGroup.mk (b * c * s₂) : GL (Fin m) K ⧸ iwahoriSubgroup L m) := by
    unfold pick; rw [dif_pos hq]; exact hq.choose_spec
  have hpI : pick L m s₂ (QuotientGroup.mk (b * c * s₂)) ∈ iwahoriSubgroup L m := by
    unfold pick; rw [dif_pos hq]; exact hq.choose.2
  have hh := QuotientGroup.eq.1 hp
  refine ⟨s₁ * pick L m s₂ (QuotientGroup.mk (b * c * s₂)) * s₂, ?_, a, ha,
    (pick L m s₂ (QuotientGroup.mk (b * c * s₂)) * s₂)⁻¹ * (b * c * s₂) * d, (iwahoriSubgroup L m).mul_mem hh hd, ?_⟩
  · refine Finset.mem_biUnion.2 ⟨s₁, hs₁, Finset.mem_biUnion.2 ⟨s₂, hs₂, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨b * c, (iwahoriSubgroup L m).mul_mem hb hc⟩, rfl⟩
  · have hx : x = y.out * (y.out⁻¹ * x) := by group
    rw [hx, e₂, e₁]
    group

end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IntegralCentralShift

theorem good_val {G : Type} [Group G] {B : Type} [Zero B] {H : Subgroup G} {f : G → B} {S : Finset G}
    (hb : ∀ a ∈ H, ∀ b ∈ H, ∀ x, f (a * x * b) = f x)
    (hS : ∀ x, f x ≠ 0 → ∃ s ∈ S, ∃ a ∈ H, ∃ b ∈ H, x = a * s * b) (x : G) (hx : f x ≠ 0) :
    ∃ s ∈ S, f x = f s := by
  obtain ⟨s, hs, a, ha, b, hb', rfl⟩ := hS x hx
  exact ⟨s, hs, hb a ha b hb' s⟩

theorem tors (A : Type) [CommRing A] (p : ℕ) (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)
    (κ : GL (Fin m) K → A) (hκ : GoodK (iwahoriSubgroup L m) κ) (h0 : ∀ x, algebraMap A (IwahoriHeckeAction.Ap A p) (κ x) = 0) :
    ∃ r : ℕ, ∀ x, ((p : ℕ) : A) ^ r * κ x = 0 := by
  obtain ⟨hb, S, hS⟩ := hκ
  have e : ∀ s, ∃ r : ℕ, ((p : ℕ) : A) ^ r * κ s = 0 := fun s => by
    obtain ⟨⟨c, hc⟩, hc0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers ((p : ℕ) : A)) (IwahoriHeckeAction.Ap A p) (κ s)).1 (h0 s)
    obtain ⟨r, rfl⟩ := hc
    exact ⟨r, hc0⟩
  choose rf hrf using e
  refine ⟨S.sup rf, fun x => ?_⟩
  by_cases hx : κ x = 0
  · rw [hx, mul_zero]
  obtain ⟨s, hs, hxs⟩ := good_val hb hS x hx
  rw [hxs, ← Nat.sub_add_cancel (Finset.le_sup (f := rf) hs), pow_add, mul_assoc, hrf, mul_zero]

theorem exists_pow_mul_integral₂ (A : Type) [CommRing A] (p : ℕ) (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)
    (f : GL (Fin m) K → IwahoriHeckeAction.Ap A p) (hf : GoodK (iwahoriSubgroup L m) f) :
    ∃ N : ℕ, ∀ x, ∃ a : A, algebraMap A (IwahoriHeckeAction.Ap A p) a = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ N * f x := by
  obtain ⟨hb, S, hS⟩ := hf
  have e : ∀ s, ∃ n : ℕ, ∃ a : A, algebraMap A (IwahoriHeckeAction.Ap A p) a = ((p : ℕ) : IwahoriHeckeAction.Ap A p) ^ n * f s := fun s => by
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj ((p : ℕ) : A) (f s)
    refine ⟨n, a, ?_⟩
    rw [← h, map_natCast, mul_comm]
  choose nf af haf using e
  refine ⟨S.sup nf, fun x => ?_⟩
  by_cases hx : f x = 0
  · exact ⟨0, by rw [hx, mul_zero, map_zero]⟩
  obtain ⟨s, hs, hxs⟩ := good_val hb hS x hx
  refine ⟨((p : ℕ) : A) ^ (S.sup nf - nf s) * af s, ?_⟩
  rw [hxs, map_mul, haf, map_pow, map_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (f := nf) hs)]

end IntegralCentralShift
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IntegralCentralShift

theorem invertPrimeLift_algebraMap_iwahori {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
    (a : A) : IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) (algebraMap A (IwahoriHeckeAction.Ap A p) a) = 𝔇.alg p a := by
  unfold IwahoriHeckeAction.apM IsLocalization.Away.lift
  exact IsLocalization.lift_eq _ _

theorem linAp (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
    (p : ℕ) (V : ProfiniteCoefficientModule A Δ) (j : ℕ) (F : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j →+ IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j)
    (hF : ∀ (a : A) y, F (𝔇.alg p a • y) = 𝔇.alg p a • F y) (r : IwahoriHeckeAction.Ap A p) (y : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) :
    F (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • y) =
      IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇) r • F y := by
  obtain ⟨⟨x, ⟨c, hc⟩⟩, hr⟩ := IsLocalization.mk'_surjective (Submonoid.powers ((p : ℕ) : A)) (S := IwahoriHeckeAction.Ap A p) r
  dsimp only at hr
  subst hr
  have hu : IsUnit (𝔇.alg p c) := by
    obtain ⟨i, rfl⟩ := hc
    rw [map_pow]
    exact (IwahoriHeckeAction.alg_p_unit p 𝔇).pow i
  set c' := IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇)
    (IsLocalization.mk' (IwahoriHeckeAction.Ap A p) x (⟨c, hc⟩ : Submonoid.powers ((p : ℕ) : A))) with hc'
  have key : c' * 𝔇.alg p c = 𝔇.alg p x := by
    rw [hc', ← invertPrimeLift_algebraMap_iwahori p 𝔇 c, ← map_mul, ← invertPrimeLift_algebraMap_iwahori p 𝔇 x]
    congr 1
    exact IsLocalization.mk'_spec (IwahoriHeckeAction.Ap A p) x (⟨c, hc⟩ : Submonoid.powers ((p : ℕ) : A))
  rw [← hu.smul_left_cancel, ← hF, smul_smul, smul_smul, mul_comm, key, hF]

end IntegralCentralShift
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality MvPolynomial

noncomputable section
namespace ChangeOfWeight

theorem bigTwHolds : ChangeOfWeight.T.BigTw := by
  intro p _ A Γ 𝒢 Δ Tp Y _ _ _ _ _ _ U R R' _ _ 𝒳 𝒴 ρ τ τ' P 𝒜 ℬ e 𝔇 φ ε 𝔇' φ' ε' V z h h' hs hτ hτ' hid hfin hz
  let f : (∀ n, R n) →+* (∀ n, 𝔇'.H n) ⧸ 𝔇'.PatchedCohomologyAnnihilator₂ V := (Ideal.Quotient.mk _).comp
    (RingHom.pi fun n => (φ' n).toRingHom.comp (MvPolynomial.C.comp ((ρ n).comp (Pi.evalRingHom R n))))
  have hcomp : (Ideal.Quotient.mk (𝔇'.PatchedCohomologyAnnihilator₂ V)).comp (RingHom.pi 𝔇'.s) = f.comp (RingHom.pi fun n => 𝒳.s n) := by
    refine RingHom.ext fun a => ?_
    show Ideal.Quotient.mk _ (fun n => 𝔇'.s n a) = Ideal.Quotient.mk _ (fun n => φ' n (C (ρ n (𝒳.s n a))))
    congr 1
    funext n
    rw [h'.s, hs]
  have hf : f.Finite := RingHom.Finite.of_comp_finite (hcomp ▸ hfin)
  have hk : RingHom.ker f ≤ RingHom.ker z := fun r hr => by
    have hr' : (fun n => φ' n (C (ρ n (r n)))) ∈ 𝔇'.PatchedCohomologyAnnihilator₂ V := Ideal.Quotient.eq_zero_iff_mem.1 hr
    apply hz
    refine PatchedChainMapClasses.mem_patched_annihilator_of_retraction 𝔇 𝔇' V
      (PatchedChainMapClasses.chT 𝒳 𝒴 P 𝒜 ℬ e _ τ hτ 𝔇 𝔇' φ φ' ε ε' h h')
      (PatchedChainMapClasses.chT 𝒴 𝒳 P 𝒜 ℬ e _ τ' hτ' 𝔇' 𝔇 φ' φ ε' ε h' h) _ _
      (fun n a c f j v => PatchedChainMapClasses.patchedChainTransfer_naturality 𝒳 𝒴 P 𝒜 ℬ e _ τ hτ 𝔇 𝔇' φ φ' ε ε' h h' n f j v)
      (fun n a j v => PatchedChainMapClasses.patchedChainTransfer_leftInverse 𝒳 𝒴 P 𝒜 ℬ e _ τ hτ 𝔇 𝔇' φ φ' ε ε' h h' _ τ' hτ' hid n a j v)
      (fun n a j v => ?_) hr'
    have := PatchedChainMapClasses.patchedChainTransfer_smul 𝒴 𝒳 P 𝒜 ℬ e _ τ' hτ' 𝔇' 𝔇 φ' φ ε' ε h' h n (ρ n) (RingHom.id _)
      (fun X r w => hτ'.lin n X (ρ n r) r w rfl) (C (r n)) a j v
    rwa [map_C, map_C, RingHom.id_apply] at this
  obtain ⟨z'', hz''⟩ := PatchedChainMapClasses.liftFin f hf z hk
  refine ⟨z''.comp (Ideal.Quotient.mk _), fun x hx => ?_, fun r => hz'' r⟩
  show z'' (Ideal.Quotient.mk _ x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

end ChangeOfWeight
end
end
