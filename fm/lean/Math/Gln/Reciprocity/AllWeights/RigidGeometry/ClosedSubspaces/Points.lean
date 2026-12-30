import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Inclusion

variable {p : ℕ} [Fact p.Prime]
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X P : Scheme.{0}} {π : P ⟶ Spec (.of R₀)} {f : X ⟶ Spec (.of R₀)} {e : X ⟶ P}

theorem hom_eq {c c' : TestObjectOverScheme ι π} (u : c ⟶ c') : Spec.map (CommRingCat.ofHom u.1.g) ≫ c.2.1 = c'.2.1 := congrArg Subtype.val u.2

theorem off {c c' : TestObjectOverScheme ι π} (u : c ⟶ c') (𝔞 : Ideal c.1.A) (h : ∀ q : PrimeSpectrum c.1.A, c.2.1 q ∈ Set.range e ↔ 𝔞 ≤ q.asIdeal)
    (s : c.1.A) (j : ℕ) (hj : (p : c.1.A) ^ j * s ∈ 𝔞) (hs : u.1.g s = 1)
    (q : PrimeSpectrum c'.1.A) (hq : (p : c'.1.A) ∉ q.asIdeal) : c'.2.1 q ∉ Set.range e := by
  intro hr
  replace hr := (congrArg (fun z : Spec (.of c'.1.A) ⟶ P => z q ∈ Set.range e) (hom_eq u)).mpr hr
  replace hr := (congrArg (· ∈ Set.range e) (Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom u.1.g)) c.2.1 q)).mp hr
  have h1 : u.1.g ((p : c.1.A) ^ j * s) ∈ q.asIdeal := (h (PrimeSpectrum.comap u.1.g q)).1 hr hj
  rw [map_mul, hs, mul_one, map_pow, map_natCast] at h1
  exact hq (q.2.mem_of_pow_mem j h1)

theorem lift [Mono e] (he : e ≫ π = f) (c : TestObjectOverScheme ι π) (𝔞 : Ideal c.1.A)
    (hb : ∀ (A' : Type) [CommRing A'] (g : c.1.A →+* A'),
      (∃ y : Spec (.of A') ⟶ X, y ≫ e = Spec.map (CommRingCat.ofHom g) ≫ c.2.1) ↔ 𝔞 ≤ RingHom.ker g)
    {d : PerfectTestObject p} (a : c.1 ⟶ d) (hk : 𝔞 ≤ RingHom.ker a.g)
    (hu : ∀ (d' : PerfectTestObject p) (b : c.1 ⟶ d'), 𝔞 ≤ RingHom.ker b.g → ∃! b' : d ⟶ d', a ≫ b' = b) :
    ∃ y : (pt ι f).obj d, Spec.map (CommRingCat.ofHom a.g) ≫ c.2.1 = y.1 ≫ e ∧ ∀ (d' : TestObjectOverScheme ι f) (b : c.1 ⟶ d'.1),
      Spec.map (CommRingCat.ofHom b.g) ≫ c.2.1 = d'.2.1 ≫ e → ∃! b' : @Quiver.Hom (TestObjectOverScheme ι f) _ ((pt ι f).elementsMk d y) d', a ≫ b'.1 = b := by
  obtain ⟨y, hy⟩ := (hb d.A a.g).2 hk
  have hy' : y ≫ f = Spec.map (CommRingCat.ofHom (d.o.comp ι)) :=
    (congrArg (y ≫ ·) he.symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) hy).trans ((pt ι π).map a c.2).2))
  refine ⟨⟨y, hy'⟩, hy.symm, fun d' b hb1 => ?_⟩
  obtain ⟨b', hb', hu'⟩ := hu d'.1 b ((hb d'.1.A b.g).1 ⟨d'.2.1, hb1.symm⟩)
  have hg : b'.g.comp a.g = b.g := congrArg PerfectTestObject.Hom.g hb'
  have hm : Spec.map (CommRingCat.ofHom b'.g) ≫ y = d'.2.1 := by
    rw [← cancel_mono e, Category.assoc, hy, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hg]
    exact hb1
  exact ⟨⟨b', Subtype.ext hm⟩, hb', fun v hv => CategoryTheory.Functor.Elements.hom_ext (hu' v.1 hv)⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Inclusion
