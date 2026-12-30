import Gln.Results.AllFields.WeilDeligne.Steps
import Gln.Results.AllFields.WeilDeligne.ReadingsGaloisTransport
import Gln.Functoriality.Statements.LocalFields.Transport.Completions
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions

set_option autoImplicit false

open NumberField IsDedekindDomain

noncomputable section
namespace MainClauses.ArithmeticGeometry.Place
open LocalCorrespondence (LF lf LocalFieldModel)
open CharactersWithLocalConditions (Fld Qb)

namespace LocalGaloisReading

section
variable {K F Ω : Type} [Field K] [Field F] [NumberField F] [Field Ω] [Algebra K Ω]

theorem factor (i : Qb →+* Ω) (j : AlgebraicClosure F →+* Ω) : ∃ J : Qb ≃+* AlgebraicClosure F, ∀ z, j (J z) = i z := by
  have := (i.charZero_iff i.injective).1 inferInstance
  let e := (IsAlgClosure.equivOfAlgebraic ℚ F (AlgebraicClosure F) Qb).toRingEquiv.symm
  obtain ⟨s, h⟩ := LocalCorrespondence.KrasnerRootRange.emb_aux i (j.comp e.toRingHom)
  exact ⟨s.toRingEquiv.trans e, fun z => (h z).symm⟩

theorem differ (j j' : AlgebraicClosure F →+* Ω) (h : ∀ a, j (algebraMap F _ a) = j' (algebraMap F _ a)) :
    ∃ g : Gal(AlgebraicClosure F/F), ∀ z, j (g z) = j' z := by
  let e := (IsAlgClosure.equivOfAlgebraic ℚ F (AlgebraicClosure F) Qb).toRingEquiv
  obtain ⟨J, c⟩ := factor (j'.comp e.symm.toRingHom) j
  have c (z) : j (J (e z)) = j' z := (c _).trans (congrArg j' (e.symm_apply_apply z))
  exact ⟨.ofRingEquiv (f := e.trans J) fun a => j.injective ((c _).trans (h a).symm), c⟩

theorem restrict [Algebra.IsIntegral K Ω] (j : AlgebraicClosure F →+* Ω) {f : F → K} (h : ∀ a, j (algebraMap F _ a) = algebraMap K _ (f a)) :
    ∃ φ : Gal(Ω/K) →* Gal(AlgebraicClosure F/F), Continuous φ ∧ ∀ s z, j (φ s z) = s (j z) :=
  exists_hom j fun s => differ j (s.toRingEquiv.toRingHom.comp j) fun a => show _ = s (j _) by rw [h, s.commutes]
end

theorem exists_local_galois_reading (x : LF) {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)) (h : (ℓ : 𝓞 x.F) ∈ x.v.asIdeal) :
    ∃ b K R', IsLocalGaloisReading R b K R' := by
  classical
  obtain ⟨_, _, -⟩ := LocalCorrespondence.CompletionIsLocalField.second x
  have := LocalCorrespondence.KrasnerRootRange.charZero x
  obtain ⟨p, _, j, cont, fin⟩ := LocalCorrespondence.PadicEmbeddingLocalField.padic_emb x.K
  obtain rfl : p = ℓ := (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 (Padic.norm_natCast_lt_one_iff.1
    ((norm_lt_one_iff (K := ℚ_[p]) j cont ℓ).1 (by simpa using (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ _).2 h)))
  obtain ⟨b, K, c, m⟩ := exists_closure (PadicAlgCl p) j cont fin
  refine ⟨b, K, fun g => if e : ∃ s : Gal(x.Kb/x.K), ∀ z, b (s z) = g (b z) then R e.choose else 1, c, m, fun g s e => ?_⟩
  have e' : ∃ s : Gal(x.Kb/x.K), ∀ z, b (s z) = g (b z) := ⟨s, e⟩
  exact (dite_eq_left e').trans (congrArg R (AlgEquiv.ext fun z => b.injective ((e'.choose_spec z).trans (e z).symm)))

end LocalGaloisReading
open LocalGaloisReading

theorem reading_holds : ReadingExistence := fun x ℓ r _ R => ⟨exists_local_galois_reading x R, fun b K R' h => by
  refine ⟨fun g m => conjugate b g fun a => m ⟨_, (h.range _).2 ⟨a, rfl⟩⟩, fun s => ?_, ?_⟩
  · have fix (y) (m : y ∈ K) : s (b.symm y) = b.symm y := by
      obtain ⟨a, rfl⟩ := (h.range y).1 m
      rw [b.symm_apply_apply, s.commutes]
    obtain ⟨g, e⟩ := conjugate (F := ℚ_[ℓ]) b.symm s fun a => fix _ (K.algebraMap_mem a)
    exact ⟨g, fun y => b.symm.injective ((e y).trans (fix y y.2)), fun z => b.symm.injective (by rw [e, b.symm_apply_apply, b.symm_apply_apply])⟩
  rintro M _ rfl
  refine ⟨fun z => (M.ind z).trans ?_, le_antisymm (fun y m => ?_) (IntermediateField.adjoin_le_iff.2 ?_)⟩
  · let := spectralNorm.normedField x.K x.Kb
    let := spectralNorm.normedAlgebra x.K x.Kb
    exact (norm_lt_one_iff b.toRingHom h.continuous (M.ι z)).symm
  · obtain ⟨a, rfl⟩ := (h.range y).1 m
    obtain ⟨a, rfl⟩ := M.c.surjective a
    have c := h.continuous.comp M.tp.cont
    rw [← InfiniteGalois.fixedField_fixingSubgroup (Ring.completion ..)]
    refine fun g => WeilDeligneTheory.F.dense_ext ((AddMonoidHomClass.isometry_of_norm g.1 (PadicHodge.norm_gal g.1)).continuous.comp c) c (fun a => ?_) a
    have e := g.2 ⟨_, IntermediateField.subset_adjoin _ _ ⟨a, a.2, congrArg b (M.alg a)⟩⟩
    exact e
  · rintro _ ⟨a, m, rfl⟩
    exact (h.range _).2 ⟨_, congrArg b (M.alg ⟨a, m⟩).symm⟩⟩

theorem st_frame : St_frame := fun F _ _ ℓ r _ ρ v => by
  have res (j : AlgebraicClosure F →+* (lf v).Kb) (h : ∀ a : F, j (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)) :
      ∃ R : Gal((lf v).Kb/(lf v).K) →* GL (Fin r) (PadicAlgCl ℓ), ∀ s g, (∀ z, j (g z) = s (j z)) → R s = ρ g := by
    obtain ⟨φ, -, c⟩ := restrict j h
    exact ⟨ρ.comp φ, fun s g e => congrArg ρ (AlgEquiv.ext fun z => j.injective ((c s z).trans (e z).symm))⟩
  refine ⟨res, ⟨?_, fun R ⟨j, h, e⟩ => ?_⟩, fun k _ σ => ⟨WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v, fun M pt ext => ?_⟩⟩
  · let j : AlgebraicClosure F →ₐ[F] (lf v).Kb := IsAlgClosed.lift
    exact (res j j.commutes).imp fun R e => ⟨j, j.commutes, e⟩
  · obtain ⟨φ, cont, c⟩ := restrict j h
    refine ⟨fun hρ => (hρ.comp cont).congr fun s => (e s _ (c s)).symm, fun R₁ ⟨j₁, h₁, e₁⟩ => ?_⟩
    obtain ⟨t, ht⟩ := differ j₁ j fun a => (h₁ a).trans (h a).symm
    refine ⟨ρ t, fun s => ?_⟩
    rw [e s _ (c s), ← map_inv, ← map_mul, ← map_mul]
    exact e₁ s _ fun z => (ht _).trans ((c s _).trans (congrArg s ((ht _).symm.trans (congrArg j₁ (t.apply_symm_apply z)))))
  have along (j : AlgebraicClosure F →+* (lf v).Kb) (J : Qb ≃+* AlgebraicClosure F) (θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F))
      (R : Gal((lf v).Kb/(lf v).K) →* GL (Fin r) (PadicAlgCl ℓ))
      (hJ : ∀ z, j (J z) = M.ι z) (c : ∀ g z, θ g (J z) = J (g z)) (e : ∀ s g, (∀ z, j (g z) = s (j z)) → R s = ρ g) : Along M R (ρ.comp θ.toMonoidHom) :=
    fun s g a => e s (θ g) (J.surjective.forall.2 fun z => by rw [c, hJ, hJ, a])
  have base := WeilDeligneDictionary.CompletionModels.iota_of M pt ext
  refine ⟨fun R ⟨j, h, e⟩ => ?_, fun θ ⟨J, h, c⟩ => ?_⟩
  · obtain ⟨J, hJ⟩ := factor M.ι j
    have h (a) : J (algebraMap k _ a) = algebraMap F _ (σ a) := j.injective ((hJ _).trans ((base a).trans (h _).symm))
    obtain ⟨θ, c⟩ := exists_equiv J h
    exact ⟨θ, ⟨J, h, c⟩, along j J θ R hJ c e⟩
  · let j := M.ι.comp J.symm.toRingHom
    have hJ (z) : j (J z) = M.ι z := congrArg M.ι (J.symm_apply_apply z)
    have h : ∀ a : F, j (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a) := σ.surjective.forall.2 fun a => by rw [← h, hJ]; exact base a
    exact (res j h).imp fun R e => ⟨⟨j, h, e⟩, along j J θ R hJ c e⟩

end MainClauses.ArithmeticGeometry.Place
