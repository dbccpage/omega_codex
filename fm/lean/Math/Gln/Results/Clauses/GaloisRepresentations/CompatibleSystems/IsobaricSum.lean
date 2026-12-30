import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.Statement
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.AlmostEverywhereMatching
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.GoodPlaces
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrongCompatibility

set_option autoImplicit false

open NumberField IsDedekindDomain Polynomial Filter FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.System

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {r : ℕ} {A : AutomorphicTensorProduct.Isob F} {v : HeightOneSpectrum (𝓞 F)}

theorem unramified_iff (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {U : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P ℂ r} (h : U.par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) A) :
    AutomorphicTensorProduct.SphI A v ↔ ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne U := by
  have one (π : AutomorphicTensorProduct.CF F) := (LocalCoefficients.Det.parOps S π.rk (WeilDeligneTheory.ptV F v) π.f).2.2.2.2.2.1
  refine ⟨fun s => AutomorphicRepresentationsGL.GaloisRepresentationBasics.of_unr _ fun a ha => ?_, fun u π mem => (one π).2 fun a ha => (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of _ u.1 u.2).1 a ?_⟩
  · obtain ⟨π, mem, ha⟩ := Multiset.mem_bind.1 (Multiset.mem_of_le h.le ha)
    exact (one π).1 (s π mem) a ha
  · exact Multiset.mem_of_le h.ge (Multiset.mem_bind.2 ⟨π, mem, ha⟩)

theorem charpoly_eq (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {U : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P ℂ r} (h : U.par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) A) (s : AutomorphicTensorProduct.SphI A v)
    (Φ : (WeilDeligneTheory.ptV F v).W) (deg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1) : (U.ρ Φ).charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v) := by
  have u := (unramified_iff S h).1 s
  have poly := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of _ u.1 u.2).2
  have same := AutomorphicRepresentationsGL.GaloisRepresentationBasics.rho_eq (x := WeilDeligneTheory.ptV F v) U.ρ u.2 Φ
  rw [show WeilDeligneTheory.deg (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P Φ = -1 from deg, neg_neg, zpow_one] at same
  rw [h] at poly
  refine (congrArg Matrix.charpoly same).trans (poly.trans (congrArg AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ?_))
  refine (Multiset.map_bind _ _ _).trans (Multiset.bind_congr fun π mem => ?_)
  obtain ⟨α, a⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM (s π mem)
  exact (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (x := WeilDeligneTheory.ptV F v) (LocalCoefficients.locF_holds _ _ π.f v).1.1 a).2.trans (IsobaricReciprocityDirectSums.sat_eq a).symm

theorem pol_iff {f : ℂ[X]} (monic : f.Monic) {Z : Multiset ℂ} : f = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Z ↔ f.roots = Z :=
  ⟨fun h => h ▸ roots_multiset_prod_X_sub_C Z, fun h => h ▸
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq monic IsAlgClosed.card_roots_eq_natDegree).symm⟩

theorem pol_mem {E : IntermediateField ℚ ℂ} {Z : Multiset ℂ} (h : ∀ k, Z.esymm k ∈ E) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Z ∈ lifts (algebraMap E ℂ) := by
  rw [show AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Z = _ from Multiset.prod_X_sub_X_eq_sum_esymm Z]
  refine sum_mem fun j _ => mul_mem (pow_mem ?_ _) (mul_mem (C_mem_lifts (algebraMap E ℂ) ⟨_, h j⟩) (X_pow_mem_lifts _ _))
  simpa using C_mem_lifts (algebraMap E ℂ) (-1)

theorem exists_field (ar : ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic) (alg : IsLAlgebraic A) : ∃ E : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ E ∧ E ≤ ReciprocityAllWeights.GaloisConjugates.central ∧ ∀ v, AutomorphicTensorProduct.SphI A v → ∀ n, (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v)).coeff n ∈ E := by
  obtain ⟨k, π, rfl⟩ := IsobaricReciprocityDirectSums.exists_fam A
  have a (j) := ar F _ (π j).f (π j).2 ((IsobaricReciprocityDirectSums.forall_fam (Q := fun a => ReciprocityAllWeights.GaloisAwayFromEll.IsLAlgebraic a.f)).1 alg j)
  have fin (j : Fin k) : FiniteDimensional ℚ (ReciprocityAllWeights.GaloisConjugates.heckeField (π j).f) := (a j).finite
  refine ⟨⨆ j, ReciprocityAllWeights.GaloisConjugates.heckeField (π j).f, inferInstance, iSup_le fun j => IntermediateField.adjoin_le_iff.2 ?_, fun v s n => ?_⟩
  · rintro _ ⟨v, α, n, b, rfl⟩
    obtain ⟨w, -, pure⟩ := (a j).pure
    exact ReciprocityAllWeights.GaloisConjugates.esymm_mem (fun z hz => ReciprocityAllWeights.GaloisConjugates.mem_central (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)) (pure v α b z hz)) n
  · have : AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI (IsobaricReciprocityDirectSums.fam π) v) ∈ lifts (algebraMap (⨆ j, ReciprocityAllWeights.GaloisConjugates.heckeField (π j).f : IntermediateField ℚ ℂ) ℂ) := by
      have eq : AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI (IsobaricReciprocityDirectSums.fam π) v) = ((IsobaricReciprocityDirectSums.fam π).map fun a => AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.sat (a.f.loc v))).prod :=
        (congrArg Multiset.prod (Multiset.map_bind _ _ _)).trans (Multiset.prod_bind _ _)
      rw [eq]
      refine multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 (IsobaricReciprocityDirectSums.forall_fam.2 fun j => pol_mem fun k => ?_))
      obtain ⟨α, b⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM ((IsobaricReciprocityDirectSums.forall_fam (Q := fun a => (a.f.loc v).Sph)).1 s j)
      rw [IsobaricReciprocityDirectSums.sat_eq b]
      exact le_iSup (fun j => ReciprocityAllWeights.GaloisConjugates.heckeField (π j).f) j (IntermediateField.subset_adjoin _ _ ⟨v, α, k, b, rfl⟩)
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 this n
    exact hy ▸ y.2

variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {wt : AutomorphicTensorProduct.CF F → ℤ}

theorem snd_eq (h : IsExact σ R A wt) {π} (mem : π ∈ A) (e : CharactersWithLocalConditions.Qb →+* ℂ) :
    ∀ x ∈ π.f.parameterAtEmbedding (e.comp (algebraMap F CharactersWithLocalConditions.Qb)), x.2 = -(wt π : ℂ) / 2 := fun x hx => by
  obtain ⟨⟨b, hb, -⟩, all⟩ := h.weights (σ.symm.toRingHom.comp e)
  obtain ⟨a, -, par⟩ := all b hb
  have back : e.comp (algebraMap F CharactersWithLocalConditions.Qb) = σ.toRingHom.comp ((σ.symm.toRingHom.comp e).comp (algebraMap F CharactersWithLocalConditions.Qb)) :=
    RingHom.ext fun x => (σ.apply_symm_apply _).symm
  rw [back, par π mem] at hx
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx
  rfl

theorem weight_eq {ℓ₁ : ℕ} [Fact ℓ₁.Prime] {σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ} {R₁ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ₁)} {wt₁ : AutomorphicTensorProduct.CF F → ℤ}
    (h : IsExact σ R A wt) (h₁ : IsExact σ₁ R₁ A wt₁) {π} (mem : π ∈ A) : wt₁ π = wt π := by
  let e : CharactersWithLocalConditions.Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := CharactersWithLocalConditions.Qb) (M := ℂ)).toRingHom
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (π.2.trans_eq (ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f (e.comp (algebraMap F CharactersWithLocalConditions.Qb))).symm)
  have eq := (snd_eq h mem e x hx).symm.trans (snd_eq h₁ mem e x hx)
  have : (wt₁ π : ℂ) = wt π := by linear_combination (2 : ℂ) * eq
  exact_mod_cast this

theorem weights_iff (h : IsExact σ R A wt) (e b) : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e b ↔
    b = A.bind fun π => (π.f.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))).map fun x => (wt π - x.1) / 2 := by
  obtain ⟨⟨c, hc, -⟩, all⟩ := h.weights e
  have key (b) (hb : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e b) :
      b = A.bind fun π => (π.f.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))).map fun x => (wt π - x.1) / 2 := by
    obtain ⟨a, rfl, par⟩ := all b hb
    refine Multiset.bind_congr fun π mem => ?_
    rw [par π mem, Multiset.map_map]
    exact ((Multiset.map_congr rfl fun b _ => show (wt π - (wt π - 2 * b)) / 2 = id b by simp).trans (Multiset.map_id _)).symm
  exact ⟨key b, fun k => (k.trans (key c hc).symm) ▸ hc⟩

theorem compatibleSystems_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (rec : IsobaricReciprocity) (ind : IsobaricIndependence)
    (ar : ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic) : CompatibleSystems := by
  intro F _ i ℓ _ σ r ρ g s
  obtain ⟨A, alg, m⟩ := (rec.2 F i ℓ σ).automorphic r ρ g s
  obtain ⟨-, irr, wt, ex⟩ := (rec.2 F i ℓ σ).compatible r ρ A g s m
  obtain ⟨E, fin, central, coeff⟩ := exists_field ar alg
  choose V hV using fun v => (ex.finite v).1
  have bad : {v | ¬ AutomorphicTensorProduct.SphI A v}.Finite := Filter.Eventually.mono m fun v h π mem => (h.1 π mem).elim fun α a => a.1
  have good (v) : v ∉ bad.toFinset ↔ AutomorphicTensorProduct.SphI A v := by simp
  let 𝒮 : CompatibleSystem F r := ⟨E, bad.toFinset, fun v => AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v), fun v => (V v).map σ.toRingHom,
    fun e => A.bind fun π => (π.f.parameterAtEmbedding e).map fun x => (wt π - x.1) / 2,
    fun v => (A.map fun π => Complex.I ^ wt π * ((π.f.parR v).map traceOfJ).sum).sum, fin, ReciprocityAllWeights.GaloisConjugates.realOrCM ReciprocityAllWeights.GaloisConjugates.extension E central,
    fun v k => coeff v ((good v).1 k), fun v => ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV F v) ((rec.2 F i ℓ σ).frobenius r ρ g s v _ (hV v)) _,
    fun v => (good v).trans (unramified_iff S ((ex.finite v).2 _ (hV v))),
    fun v k => charpoly_eq S ((ex.finite v).2 _ (hV v)) ((good v).1 k)⟩
  have poly (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)) :
      𝒮.HasPolynomials σ₁ ρ₁ ↔ Matches σ₁ ρ₁ A := by
    refine eventually_congr (Filter.Eventually.mono m fun v h => ?_)
    rw [and_iff_right h.1]
    exact forall₅_congr fun _ _ _ _ _ => pol_iff ((Matrix.charpoly_monic _).map _)
  have member (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁))
      (g₁ : IsGeometric ρ₁) (s₁ : IsSemisimple ρ₁) (m₁ : Matches σ₁ ρ₁ A) : 𝒮.IsMember i σ₁ ρ₁ := by
    obtain ⟨-, -, wt₁, ex₁⟩ := (rec.2 F i ℓ₁ σ₁).compatible r ρ₁ A g₁ s₁ m₁
    have iff (v U) (hU : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ₁.comp i.autCongr.toMonoidHom) v U) : v ∉ 𝒮.S ↔ ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne U :=
      (good v).trans ((unramified_iff S ((ex₁.finite v).2 _ hU)).trans ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_map)
    refine ⟨g₁, s₁, (poly _ _ _).2 m₁, fun v no 𝔓 max lies => ?_, fun v mem e along => ?_,
      fun v => ⟨(ex₁.finite v).1, fun U hU => ind F i ℓ₁ ℓ σ₁ σ r ρ₁ ρ A g₁ s₁ g s m₁ m v U _ hU (hV v)⟩,
      fun e b => (weights_iff ex₁ e b).trans (Eq.congr_right (Multiset.bind_congr fun π mem => by rw [weight_eq ex ex₁ mem])),
      fun v e c place conj => (ex₁.sign v e c place conj).trans
        (congrArg Multiset.sum (Multiset.map_congr rfl fun π mem => by rw [weight_eq ex ex₁ mem]))⟩
    · obtain ⟨U, hU⟩ := (ex₁.finite v).1
      have hU' := (hU.resolve_right fun k => no k.1).2
      refine ⟨(iff v U hU).trans (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_iff no hU' max lies), fun k x frob => ?_⟩
      obtain ⟨Φ, deg, eq⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_charpoly_eq hU' ((iff v U hU).1 k) max lies frob
      exact (congrArg (Polynomial.map σ₁.toRingHom) eq).trans ((Matrix.charpoly_map _ _).symm.trans
        (charpoly_eq S ((ex₁.finite v).2 _ hU) ((good v).1 k) Φ deg))
    · obtain ⟨U, hU⟩ := (ex₁.finite v).1
      obtain ⟨e₀, H, ι, b, hU'⟩ := (hU.resolve_left fun k => k.1 mem).2
      have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
      have cont : Continuous (ρ₁.comp i.autCongr.toMonoidHom) := g₁.1.comp (Character.Euler.continuous_autCongr i)
      have dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ₁) ⊤ (ρ₁.comp i.autCongr.toMonoidHom) := fun e φ v => by
        obtain ⟨f, mem, eq⟩ := g₁.3.coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
        exact ⟨f, mem, fun g s k => eq g _ fun x => by simpa using k (i.symm x)⟩
      have same (z : 𝓞 F) : ‖e₀ (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1 ↔ ‖e (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1 :=
        (hU'.mem_iff (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb z)).symm.trans ((SetLike.ext_iff.1 (WeilDeligneTheory.ptV F v).ov z).trans (along z))
      exact (iff v U hU).trans ⟨fun u => (ReciprocityAllWeights.LocalGlobalCompatibility.isCrystalline_of_isUnramifiedWeilDeligne cont dR hU' u).move same,
        fun c => ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_of_isCrystalline cont dR hU' (c.move fun z => (same z).symm)⟩
  refine ⟨𝒮, member ℓ σ ρ g s m, fun k => ?_, fun ℓ₁ _ σ₁ => ?_⟩
  · obtain ⟨π, eq⟩ := Multiset.card_eq_one.1 (irr.1 k)
    have mem : π ∈ A := eq ▸ Multiset.mem_singleton_self π
    obtain ⟨w, -, pure⟩ := (ar F _ π.f π.2 (alg π mem)).pure
    refine ⟨w, fun v no z hz => ?_⟩
    obtain ⟨α, a⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM ((good v).1 no π mem)
    refine pure v α a z (Multiset.mem_of_le (Eq.le ?_) hz)
    exact (roots_multiset_prod_X_sub_C _).trans ((congrArg (AutomorphicTensorProduct.satI · v) eq).trans ((Multiset.singleton_bind _ _).trans (IsobaricReciprocityDirectSums.sat_eq a)))
  obtain ⟨ρ₁, g₁, s₁, m₁⟩ : ∃ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁), IsGeometric ρ₁ ∧ IsSemisimple ρ₁ ∧ Matches σ₁ ρ₁ A :=
    ex.rank ▸ (rec.2 F i ℓ₁ σ₁).galois A alg
  exact ⟨ρ₁, member ℓ₁ σ₁ ρ₁ g₁ s₁ m₁, ((rec.2 F i ℓ₁ σ₁).compatible r ρ₁ A g₁ s₁ m₁).2.1.trans irr.symm, fun ρ₂ c₂ s₂ =>
    (poly _ _ _).trans ((rec.2 F i ℓ₁ σ₁).representation_unique r ρ₁ ρ₂ A g₁.1 s₁ c₂ s₂ m₁)⟩

end MainClauses.ArithmeticGeometry.System
