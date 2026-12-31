import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.TopClass
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology PerfectRingCohomology.EtaleSheafToFunctor PerfectRingCohomology.EtaleSheafToFunctor.EtalePullbackFunctoriality

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.LocalisationBaseTransfer

variable (p : ℕ) [Fact p.Prime]

instance prime : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).2 (Nat.prime_iff_prime_int.1 Fact.out)

abbrev IntLocalizationAtPrime : Type := Localization.AtPrime (Ideal.span {(p : ℤ)})

variable {p}

theorem hom_ext {S : Type} [CommRing S] (f g : IntLocalizationAtPrime p →+* S) : f = g :=
  IsLocalization.ringHom_ext (Ideal.span {(p : ℤ)}).primeCompl (RingHom.ext_int _ _)

theorem exists_hom (S : Type) [CommRing S] (h : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → IsUnit (a : S)) : Nonempty (IntLocalizationAtPrime p →+* S) :=
  ⟨IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom S)
    fun y => h y.1 fun d => y.2 (Ideal.mem_span_singleton.2 d)⟩

theorem exists_hom_field (S : Type) [Field S] [CharZero S] : Nonempty (IntLocalizationAtPrime p →+* S) :=
  exists_hom S fun a h => IsUnit.mk0 _ (Int.cast_ne_zero.2 fun e => h (e ▸ dvd_zero _))

theorem exists_hom_padic : Nonempty (IntLocalizationAtPrime p →+* ℤ_[p]) :=
  exists_hom _ fun a h => PadicInt.isUnit_iff.2
    (le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun l => h ((PadicInt.norm_int_lt_one_iff_dvd a).1 l)))

theorem injective {S : Type} [CommRing S] [CharZero S] (f : IntLocalizationAtPrime p →+* S) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun a h => ?_
  obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl a
  have e' := congrArg f e
  rw [map_mul, h, zero_mul, eq_intCast, map_intCast, eq_comm, Int.cast_eq_zero] at e'
  rw [e', map_zero] at e
  exact (IsLocalization.map_units (IntLocalizationAtPrime p) s).mul_left_eq_zero.1 e

theorem max_eq : IsLocalRing.maximalIdeal (IntLocalizationAtPrime p) = Ideal.span {(p : IntLocalizationAtPrime p)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton, map_natCast]

theorem ne_bot : Ideal.span {(p : ℤ)} ≠ ⊥ := by
  simpa using (Fact.out : p.Prime).ne_zero

theorem finite_quot : Finite (IntLocalizationAtPrime p ⧸ Ideal.span {(p : IntLocalizationAtPrime p)}) := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := (prime p).isMaximal ne_bot
  have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)} ^ 1) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ ne_bot)
  rw [← max_eq, ← pow_one (IsLocalRing.maximalIdeal (IntLocalizationAtPrime p))]
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdealPow (Ideal.span {(p : ℤ)}) (IntLocalizationAtPrime p) 1).toEquiv

theorem base (ι : IntLocalizationAtPrime p →+* PadicComplexIntegers₃ p) : Base ι where
  dom := inferInstance
  dvr := ⟨inferInstance, IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (ne_bot (p := p)) _⟩
  inj := Function.Injective.of_comp (f := algebraMap (PadicComplexIntegers₃ p) ℂ_[p]) (injective ((algebraMap (PadicComplexIntegers₃ p) ℂ_[p]).comp ι))
  loc a h := by
    by_contra n
    have m : a ∈ IsLocalRing.maximalIdeal (IntLocalizationAtPrime p) := n
    rw [max_eq, Ideal.mem_span_singleton] at m
    have u := isUnit_of_dvd_unit (map_dvd ι m) h
    rw [map_natCast, Z.isUnit_padicComplexInteger_iff_norm_eq_one] at u
    exact (norm_p_lt (p := p)).ne (by simpa using u)
  fin := finite_quot
  alg a := by
    obtain ⟨φ⟩ := exists_hom_field (p := p) (Qp p)
    exact ⟨φ a, RingHom.congr_fun (hom_ext ((algebraMap (PadicComplexIntegers₃ p) ℂ_[p]).comp ι) ((algebraMap (Qp p) ℂ_[p]).comp φ)) a⟩
  op := by
    have : (Fix ι : Set (Γ p)) = Set.univ := Set.eq_univ_of_forall fun g a => RingHom.congr_fun (hom_ext ((σO g).comp ι) ι) a
    rw [this]
    exact isOpen_univ

set_option backward.isDefEq.respectTransparency false

variable {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] {ι : R₀ →+* PadicComplexIntegers₃ p} {ι₁ : R₁ →+* PadicComplexIntegers₃ p} {X X₁ : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {f₁ : X₁ ⟶ UnitarySimilitudeShimura.Sp R₁} {Ω Ω₁ : Type} [CommRing Ω] [CommRing Ω₁] {φ₀ : R₀ →+* Ω} {φ₁ : R₁ →+* Ω₁}
  {ψ : R₀ →+* R₁} {a : X₁ ⟶ X}

theorem specMap_comp₁₉ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (u : A →+* B) (v : B →+* C) :
    UnitarySimilitudeShimura.spectrumMap₂ v ≫ UnitarySimilitudeShimura.spectrumMap₂ u = UnitarySimilitudeShimura.spectrumMap₂ (v.comp u) := (Spec.map_comp _ _).symm

theorem isEquivalence (h1 : ι₁.comp ψ = ι) (sq : IsPullback a f₁ f (UnitarySimilitudeShimura.spectrumMap₂ ψ)) : (ptG ψ a h1 sq.w).IsEquivalence where
  faithful := ⟨fun h => CategoryTheory.Functor.Elements.hom_ext (congrArg CategoryTheory.Functor.Elements.Hom.hom h :)⟩
  full := ⟨fun {c c'} m => ⟨⟨m.1, Subtype.ext (sq.hom_ext
    ((Category.assoc _ _ _).trans (congrArg Subtype.val m.2))
    (((pt ι₁ f₁).map m.1 c.2).2.trans c'.2.2.symm))⟩, CategoryTheory.Functor.Elements.hom_ext rfl⟩⟩
  essSurj := ⟨fun c => by
    have w : c.2.1 ≫ f = UnitarySimilitudeShimura.spectrumMap₂ (c.1.o.comp ι₁) ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ := by
      rw [specMap_comp₁₉, RingHom.comp_assoc, h1]
      exact c.2.2
    exact ⟨(pt ι₁ f₁).elementsMk c.1 ⟨sq.lift _ _ w, sq.lift_snd _ _ w⟩,
      ⟨eqToIso (congrArg (fun x => ((pt ι f).elementsMk c.1 x : TestObjectOverScheme ι f)) (Subtype.ext (sq.lift_fst _ _ w)))⟩⟩⟩

def data (J : Emb ι φ₀) (J₁ : Emb ι₁ φ₁) (s : Ω →+* Ω₁) (a' : GeometricFibre₂ f₁ φ₁ ⟶ GeometricFibre₂ f φ₀) (h1 : ι₁.comp ψ = ι) (hj : J₁.j.comp s = J.j)
    (h2 : a ≫ f = f₁ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ) (h3 : a' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a)
    (h4 : a' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ s) : EtalePullbackDatum J J₁ (ptG ψ a h1 h2) a' where
  B c := 𝟙 (UnitarySimilitudeShimura.Sp (TestRingInvertP c.1))
  iso c := IsIso.id _
  y c := by
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, h3, ← Category.assoc]
      refine (pullback.lift_fst _ _ _).trans ?_
      rw [show EtaleSheafToFunctor.y J₁ c ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _, Category.assoc]
      rfl
    · rw [Category.assoc, h4, ← Category.assoc]
      refine (pullback.lift_snd _ _ _).trans ?_
      rw [show EtaleSheafToFunctor.y J₁ c ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _, specMap_comp₁₉, RingHom.comp_assoc, hj]
      rfl
  nat a := by
    rw [Category.id_comp, Category.comp_id]
    rfl

theorem transfer (J : Emb ι φ₀) (J₁ : Emb ι₁ φ₁) (s : Ω →+* Ω₁) (h1 : ι₁.comp ψ = ι) (hj : J₁.j.comp s = J.j)
    (hs : φ₁.comp ψ = s.comp φ₀) (sq : IsPullback a f₁ f (UnitarySimilitudeShimura.spectrumMap₂ ψ)) (i n : ℕ) (x : EtaleCohomologyModPower p (GeometricFibre₂ f φ₀) i n) :
    ∃ x₁ : EtaleCohomologyModPower p (GeometricFibre₂ f₁ φ₁) i n, ∀ r : ℤ_[p], r • αf (f := f₁) J₁ i n x₁ = 0 → r • αf (f := f) J i n x = 0 := by
  let a' : GeometricFibre₂ f₁ φ₁ ⟶ GeometricFibre₂ f φ₀ := pullback.map _ _ _ _ a (UnitarySimilitudeShimura.spectrumMap₂ s) (UnitarySimilitudeShimura.spectrumMap₂ ψ) sq.w.symm (by rw [specMap_comp₁₉, specMap_comp₁₉, hs])
  have D : EtalePullbackDatum J J₁ (ptG ψ a h1 sq.w) a' := data J J₁ s a' h1 hj sq.w (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have e : αf (f := f₁) J₁ i n (EtaleCohomologyModPower.pb a' x) = FunctorExtGroup.res (ptG ψ a h1 sq.w) (αf (f := f) J i n x) :=
    (pull_eq D (u J ℤ_[p]) (u J₁ ℤ_[p]) (w J n) (w J₁ n) (𝟙 _) (fun _ _ => rfl) (u_of J ℤ_[p]) (u_of J₁ ℤ_[p])
      (w_cs J n) (w_cs J₁ n) x).trans (Ext.comp_mk₀_id _)
  refine ⟨EtaleCohomologyModPower.pb a' x, fun r h => ?_⟩
  have := isEquivalence h1 sq
  refine (PerfectRingCohomology.eqv _ _ (ptG ψ a h1 sq.w) _ _ _ i).1 ?_
  rw [map_smul, map_zero]
  rw [e] at h
  exact h

theorem exists_class {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp (IntLocalizationAtPrime p)} {ψ : IntLocalizationAtPrime p →+* R₁} {a : X₁ ⟶ X} (J₁ : Emb ι₁ φ₁) (s : CharactersWithLocalConditions.Qb →+* Ω₁)
    (sq : IsPullback a f₁ f (UnitarySimilitudeShimura.spectrumMap₂ ψ)) {d : ℕ} (sp : UnitarySimilitudeShimura.SP d f) (int : IsIntegral X) :
    ∃ c : ℕ, ∀ n, ∃ h : EtaleCohomologyModPower p (GeometricFibre₂ f₁ φ₁) (d + d) n, ∀ k : ℕ, (p : ℤ_[p]) ^ k • αf (f := f₁) J₁ (d + d) n h = 0 → n ≤ k + c := by
  obtain ⟨φ₀⟩ := exists_hom_field (p := p) CharactersWithLocalConditions.Qb
  let J : Emb (ι₁.comp ψ) φ₀ := ⟨J₁.j.comp s, hom_ext _ _⟩
  have top : TopClassCompatible (EtaleSheafToFunctor.alpha (p := p)) := etaTop p topClassNotTorsion_holds _ EtaleSheafToFunctor.alpha_char
  obtain ⟨c, hc⟩ := top f J d (base _) sp int
  refine ⟨c, fun n => ?_⟩
  obtain ⟨η, hη⟩ := hc n
  obtain ⟨x₁, hx⟩ := transfer J J₁ s rfl rfl (hom_ext _ _) sq (d + d) n η
  exact ⟨x₁, fun k h => hη k (hx _ h)⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.LocalisationBaseTransfer
