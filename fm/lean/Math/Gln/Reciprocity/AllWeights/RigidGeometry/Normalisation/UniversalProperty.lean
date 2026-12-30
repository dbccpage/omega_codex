import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.ProductDecomposition
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Adjoint

theorem exists_adj {C D : Type 1} [Category.{0} C] [Category.{0} D] (G : D ⥤ C) (P : ∀ c d, (c ⟶ G.obj d) → Prop)
    (h : ∀ c, ∃ (d : D) (η : c ⟶ G.obj d), P c d η ∧ ∀ d', Function.Bijective fun f : d ⟶ d' => η ≫ G.map f) :
    ∃ (L : C ⥤ D) (adj : L ⊣ G), ∀ c, P c (L.obj c) (adj.unit.app c) := by
  choose F η hP bij using h
  have he : ∀ X Y Y' (g : Y ⟶ Y') (f : F X ⟶ Y),
      Equiv.ofBijective _ (bij X Y') (f ≫ g) = Equiv.ofBijective _ (bij X Y) f ≫ G.map g := by
    intro X Y Y' g f
    simp
  refine ⟨_, Adjunction.adjunctionOfEquivLeft (fun X Y => Equiv.ofBijective _ (bij X Y)) he, fun c => ?_⟩
  change P c (F c) (η c ≫ G.map (𝟙 (F c)))
  rw [G.map_id, Category.comp_id]
  exact hP c

variable {p : ℕ} [Fact p.Prime]

theorem closed (c : PerfectTestObject p) : Closed p c.A :=
  ⟨(basic c).tz.td.1, (c.genA.loc (Localization.Away (p : c.A))).2.2.1, (c.splitP (Localization.Away (p : c.A))).sec⟩

theorem exists_testObject_of_finite_product (c : PerfectTestObject p) {B ι : Type} [CommRing B] [Algebra c.A B] (e : ι → c.A) (he : ∀ i, IsIdempotentElem (e i))
    (φ : B ≃ₐ[c.A] ∀ i, c.A ⧸ Ideal.span {1 - e i}) :
    ∃ (d : PerfectTestObject p) (a : c ⟶ d) (ψ : B ≃+* d.A), ∀ x, ψ (algebraMap c.A B x) = a.g x := by
  have h : ∀ i, ∃ (c' : PerfectTestObject p) (a : c ⟶ c'), Function.Surjective a.g ∧ Ideal.span {1 - e i} = RingHom.ker a.g := fun i => by
    obtain ⟨ε, ⟨h₁, h₂⟩, -⟩ := (basic c).idem (e i) (he i)
    obtain ⟨c', a, -, -, h₃, h₄, -⟩ := (piece (p := p)).ob c ε h₁
    exact ⟨c', a, h₃, by rw [h₄, h₂]⟩
  choose c' a ha hk using h
  obtain ⟨d, π, -, bij, up⟩ := (piece (p := p)).existsCommonSource ι c'
  obtain ⟨b, hb, -⟩ := up c a
  let ψ₁ : (∀ i, c.A ⧸ Ideal.span {1 - e i}) ≃+* ∀ i, (c' i).A :=
    RingEquiv.piCongrRight fun i => (Ideal.quotEquivOfEq (hk i)).trans (RingHom.quotientKerEquivOfSurjective (ha i))
  let ψ₂ : d.A ≃+* ∀ i, (c' i).A := RingEquiv.ofBijective (RingHom.pi fun i => (π i).g) bij
  refine ⟨d, b, (φ.toRingEquiv.trans ψ₁).trans ψ₂.symm, fun x => ?_⟩
  change ψ₂.symm (ψ₁ (φ (algebraMap c.A B x))) = b.g x
  rw [RingEquiv.symm_apply_eq, φ.commutes]
  funext i
  exact (congrArg (fun u : c ⟶ c' i => u.g x) (hb i)).symm

variable {Λ R₀ R : Type} [CommRing Λ] [CommRing R₀] [CommRing R] [Algebra Λ R₀] [Algebra Λ R] (ι : Λ →+* PadicComplexIntegers₃ p)

theorem hom_ext {c d : PerfectTestObject p} {a b : c ⟶ d} (h : a.g = b.g) : a = b :=
  ((basic c).full' d b.g (PerfectTestObject.Hom.ho b)).unique h rfl

theorem bijective_of_same (φ : R₀ →ₐ[Λ] R) (h : SamePoints p φ.toRingHom) (v : ptR ι R ⟶ ptR ι R₀)
    (hv : ∀ c (y : (ptR ι R).obj c), (v.app c y).1 = y.1.comp φ.toRingHom) (c : PerfectTestObject p) : Function.Bijective (v.app c) := by
  haveI := (basic c).tz.cpl
  have b := h c.A (closed c).tf
  refine ⟨fun y y' e => Subtype.ext (b.1 ((hv c y).symm.trans ((congrArg Subtype.val e).trans (hv c y')))), fun z => ?_⟩
  obtain ⟨y, hy⟩ := b.2 z.1
  refine ⟨⟨y, ?_⟩, Subtype.ext ((hv c _).trans hy)⟩
  refine Eq.trans ?_ z.2
  rw [← hy]
  exact RingHom.ext fun a => congrArg y (φ.commutes a).symm

theorem exists_adjoint [Algebra R₀ R] [IsScalarTower Λ R₀ R] [Module.Finite R₀ R] (h : FiniteEtale p R₀ R) (v : ptR ι R ⟶ ptR ι R₀)
    (hv : ∀ c (y : (ptR ι R).obj c), (v.app c y).1 = y.1.comp (algebraMap R₀ R)) :
    ∃ (L : TestObjectOver ι R₀ ⥤ TestObjectOver ι R) (adj : L ⊣ NatTrans.mapElements v),
      ∀ c : TestObjectOver ι R₀, ∃ e : Hull p R c.2.1 ≃+* (L.obj c).1.A,
        (∀ a, e (algebraMap c.1.A _ a) = (adj.unit.app c).1.g a) ∧ ∀ x, e (Hull.r p R c.2.1 x) = (L.obj c).2.1 x := by
  refine exists_adj (NatTrans.mapElements v) (fun c d η => ∃ e : Hull p R c.2.1 ≃+* d.1.A,
    (∀ a, e (algebraMap c.1.A _ a) = η.1.g a) ∧ ∀ x, e (Hull.r p R c.2.1 x) = d.2.1 x) ?_
  rintro @⟨c, ⟨y, hy⟩⟩
  obtain ⟨n, e, he, ⟨φ⟩⟩ := Hull.exists_pieces h (closed c) y
  obtain ⟨d, a, ψ, hψ⟩ := exists_testObject_of_finite_product c e he φ
  have hz : (ψ.toRingHom.comp (Hull.r p R y)).comp (algebraMap R₀ R) = a.g.comp y :=
    RingHom.ext fun x => (congrArg ψ (Hull.r_alg y x)).trans (hψ _)
  have hz' : (ψ.toRingHom.comp (Hull.r p R y)).comp (algebraMap Λ R) = d.o.comp ι := by
    rw [IsScalarTower.algebraMap_eq Λ R₀ R, ← RingHom.comp_assoc, hz, RingHom.comp_assoc, hy, ← RingHom.comp_assoc, PerfectTestObject.Hom.ho]
  refine ⟨(ptR ι R).elementsMk d ⟨_, hz'⟩, ⟨a, Subtype.ext (hz.symm.trans (hv d ⟨_, hz'⟩).symm)⟩, ⟨ψ, hψ, fun _ => rfl⟩, ?_⟩
  rintro @⟨d', ⟨z, hz₁⟩⟩
  constructor
  · rintro ⟨f, hf⟩ ⟨f', hf'⟩ e
    have e₁ : a ≫ f = a ≫ f' := congrArg CategoryTheory.Functor.Elements.Hom.hom e
    have e₂ : f.g.comp (ψ.toRingHom.comp (Hull.r p R y)) = z := congrArg Subtype.val hf
    have e₃ : f'.g.comp (ψ.toRingHom.comp (Hull.r p R y)) = z := congrArg Subtype.val hf'
    have e₄ : f.g.comp ψ.toRingHom = f'.g.comp ψ.toRingHom :=
      Hull.ext (closed d').tf
        (fun x => (congrArg f.g (hψ x)).trans ((congrArg (fun u : c ⟶ d' => u.g x) e₁).trans (congrArg f'.g (hψ x)).symm))
        fun x => RingHom.congr_fun (e₂.trans e₃.symm) x
    refine CategoryTheory.Functor.Elements.hom_ext (hom_ext (RingHom.ext fun x => ?_))
    obtain ⟨w, rfl⟩ := ψ.surjective x
    exact RingHom.congr_fun e₄ w
  · rintro ⟨u, hu⟩
    have e₁ : u.g.comp y = z.comp (algebraMap R₀ R) := (congrArg Subtype.val hu).trans (hv d' ⟨z, hz₁⟩)
    obtain ⟨b, hb, hb'⟩ := Hull.exists_lift (closed d') u.g z e₁.symm
    have e₂ : (b.comp ψ.symm.toRingHom).comp a.g = u.g :=
      RingHom.ext fun x => (congrArg b (ψ.symm_apply_eq.2 (hψ x).symm)).trans (hb x)
    obtain ⟨f, hf, -⟩ := (basic d).full' d' (b.comp ψ.symm.toRingHom) (by
      rw [← PerfectTestObject.Hom.ho a, ← RingHom.comp_assoc, e₂]; exact PerfectTestObject.Hom.ho u)
    refine ⟨⟨f, Subtype.ext (RingHom.ext fun x => ?_)⟩, CategoryTheory.Functor.Elements.hom_ext (hom_ext ((congrArg (·.comp a.g) hf).trans e₂))⟩
    exact (RingHom.congr_fun hf _).trans ((congrArg b (ψ.symm_apply_apply _)).trans (hb' x))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Adjoint
