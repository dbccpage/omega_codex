import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.IdeleCharacterExtension
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnramifiedPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TaylorWilesPrimes
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.IdeleCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.Adequacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CharacterStatements
section
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace RayClassCharacterExistence
open NumberField IsDedekindDomain WeightedShifting.IdeleCharacterStatements CharactersWithLocalConditions
open scoped Classical

theorem charEx (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (q₂ : AdelicSymplecticBasics.Pl L) (l₂ : ℕ)
    (hl : l₂.Prime) (hh : ¬ l₂ ∣ Fintype.card (ClassGroup (𝓞 L))) (hd : l₂ ∣ Ideal.absNorm q₂.asIdeal - 1)
    (hu : ∀ u : (𝓞 L)ˣ, ∃ z : 𝓞 L, (u : 𝓞 L) - z ^ l₂ ∈ q₂.asIdeal) :
    ∃ (η : LocalGlobalTorsion.RC L (ZMod (l₂ ^ 2))) (ψ : (ZMod (l₂ ^ 2))ˣ →* (AutomorphyLiftingStatement.Ol l)ˣ), (∀ a, ψ a ^ l₂ = 1) ∧
      (∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, (∀ v, Valued.v (x.val v) = 1) → Valued.v (x.val q₂ - 1) < 1 → ψ (η.η x) = 1) ∧
      (∃ y : TameTaylorWilesSystems.Fv q₂, Valued.v y = 1 ∧ ψ (η.loc q₂ y) ≠ 1) := by
  obtain ⟨θ, hθ, hθ1, hθP, x₀, hx₀, hx₀v⟩ := WeightedShifting.LocalCharacterConstruction.locCh_holds L q₂ l₂ hl hd hu
  obtain ⟨V, hVo, hV⟩ := WeightedShifting.IdeleKernelOpen.oneUnitIdelesContainOpenSubgroup_holds L q₂
  obtain ⟨ψ, hψ, hψ1⟩ := WeightedShifting.RootOfUnityCharacter.psiEx_holds l l₂ hl
  obtain ⟨h', hh'⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hh)) hl.one_lt
  have hG : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, ∃ p ∈ (FiniteAdeleRing.unitEmbedding (𝓞 L) L).range,
      ∃ u : UnitIdeles L, x ^ Fintype.card (ClassGroup (𝓞 L)) = p * u := by
    intro x
    obtain ⟨a, ha⟩ := WeightedShifting.PrincipalIdeleDecomposition.trivialClassIdeleDecomposition_holds L (x ^ Fintype.card (ClassGroup (𝓞 L))) (by rw [map_pow, pow_card_eq_one])
    refine ⟨FiniteAdeleRing.unitEmbedding (𝓞 L) L a⁻¹, ⟨_, rfl⟩, ⟨_, ha⟩, ?_⟩
    show _ = _ * (x ^ _ * _)
    rw [map_inv, mul_comm (x ^ _), inv_mul_cancel_left]
  obtain ⟨η₀, hηP, hηU⟩ := WeightedShifting.CharacterExtensionLemmas.ext_char _ h' l₂ hh'.2 hG θ hθ hθP
  have : NeZero (l₂ ^ 2) := ⟨pow_ne_zero 2 hl.ne_zero⟩
  have hker : V ≤ η₀.ker := fun x hx => by
    rw [MonoidHom.mem_ker]
    have := hηU ⟨x, (hV x hx).1⟩
    rw [this]; exact hθ1 _ (hV x hx).2
  let η : LocalGlobalTorsion.RC L (ZMod (l₂ ^ 2)) :=
    ⟨η₀, Subgroup.isOpen_mono hker hVo, fun a => hηP _ ⟨a, rfl⟩⟩
  refine ⟨η, ψ, hψ, ?_, ?_⟩
  · intro x hx hx1
    have hm : x ∈ UnitIdeles L := mem_unitIdeles_iff₂.2 hx
    have := hηU ⟨x, hm⟩
    show ψ (η₀ x) = 1
    rw [this, hθ1 ⟨x, hm⟩ hx1, map_one]
  · set y : TameTaylorWilesSystems.Fv q₂ := ((x₀ : (FiniteAdeleRing (𝓞 L) L)ˣ) : FiniteAdeleRing (𝓞 L) L) q₂ with hy
    have hyv : Valued.v y = 1 := mem_unitIdeles_iff₂.1 x₀.2 q₂
    have hy0 : y ≠ 0 := fun e => by simp [e] at hyv
    refine ⟨y, hyv, ?_⟩
    have he : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ (Units.mk0 y hy0)).2 = x₀ := by
      refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun v => ?_)
      show ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ (Units.mk0 y hy0)).2 : FiniteAdeleRing (𝓞 L) L) v = _
      rw [WeightedShifting.IdeleCharacterExtension.localIdele_val₂]
      by_cases hv : v = q₂
      · subst hv; rw [AutomorphicRepresentationsGL.ev_update_self]; rfl
      · rw [AutomorphicRepresentationsGL.ev_update_ne hv]
        exact (hx₀ v hv).symm
    show ψ (if h : y = 0 then 1 else η₀ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ (Units.mk0 y h)).2) ≠ 1
    rw [dif_neg hy0, he]
    have := hηU x₀
    rw [this]
    exact hψ1 _ hx₀v
open NumberField IsDedekindDomain CharactersWithLocalConditions
open scoped Classical

section
variable {L : Fld} [NumberField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]

def locU (η : LocalGlobalTorsion.RC L A) (w : AdelicSymplecticBasics.Pl L) : (w.adicCompletion L)ˣ →* Aˣ :=
  η.η.comp ((MonoidHom.snd _ _).comp (AutomorphicRepresentationsGL.jIH w))

theorem loc_eq (η : LocalGlobalTorsion.RC L A) (w : AdelicSymplecticBasics.Pl L) (y : (w.adicCompletion L)ˣ) : η.loc w (y : w.adicCompletion L) = locU η w y := by
  have hy : (y : w.adicCompletion L) ≠ 0 := y.ne_zero
  show (if h : (y : w.adicCompletion L) = 0 then 1 else η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 _ h)).2) = _
  rw [dif_neg hy]
  simp only [Units.mk0_val]
  rfl

theorem jI_finite_component (w v : AdelicSymplecticBasics.Pl L) (y : (w.adicCompletion L)ˣ) :
    ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 : FiniteAdeleRing (𝓞 L) L) v = AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w 1 (y : w.adicCompletion L)) := rfl

theorem jI_finite_component_inv (w v : AdelicSymplecticBasics.Pl L) (y : (w.adicCompletion L)ˣ) :
    (((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2)⁻¹ : (FiniteAdeleRing (𝓞 L) L)ˣ).val v = AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w 1 ((y⁻¹ : (w.adicCompletion L)ˣ) : w.adicCompletion L)) := rfl

theorem emb_comp (a : Lˣ) (v : AdelicSymplecticBasics.Pl L) :
    ((FiniteAdeleRing.unitEmbedding (𝓞 L) L a).val v) = ((a : L) : v.adicCompletion L) := rfl

end

section
variable {L : Fld} [NumberField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]
variable (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (AutomorphyLiftingStatement.Ol l)ˣ) {q₂ : AdelicSymplecticBasics.Pl L} {l₂ : ℕ}

theorem unr_of (hU : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, (∀ v, Valued.v (x.val v) = 1) → Valued.v (x.val q₂ - 1) < 1 →
      ψ (η.η x) = 1) {w : AdelicSymplecticBasics.Pl L} (hw : w ≠ q₂) (y : (w.adicCompletion L)ˣ) (hy : Valued.v (y : w.adicCompletion L) = 1) :
    ψ (locU η w y) = 1 := by
  apply hU
  · intro v
    show Valued.v (((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 : FiniteAdeleRing (𝓞 L) L) v) = 1
    rw [jI_finite_component]
    by_cases h : v = w
    · subst h; rw [AutomorphicRepresentationsGL.ev_update_self]; exact hy
    · rw [AutomorphicRepresentationsGL.ev_update_ne h]; exact map_one _
  · show Valued.v (((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 : FiniteAdeleRing (𝓞 L) L) q₂ - 1) < 1
    rw [jI_finite_component, AutomorphicRepresentationsGL.ev_update_ne (Ne.symm hw)]
    show Valued.v ((1 : q₂.adicCompletion L) - 1) < 1
    rw [sub_self, map_zero]; exact zero_lt_one

theorem tame_of (hU : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, (∀ v, Valued.v (x.val v) = 1) → Valued.v (x.val q₂ - 1) < 1 →
      ψ (η.η x) = 1) (y : (q₂.adicCompletion L)ˣ) (hy : Valued.v ((y : q₂.adicCompletion L) - 1) < 1) :
    ψ (locU η q₂ y) = 1 := by
  have hy1 : Valued.v (y : q₂.adicCompletion L) = 1 := by
    have := Valuation.map_eq_of_sub_lt (Valued.v : Valuation (q₂.adicCompletion L) _) (y := (y : q₂.adicCompletion L)) (x := 1)
      (by rw [map_one]; exact hy)
    rw [this, map_one]
  apply hU
  · intro v
    show Valued.v (((AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ y).2 : FiniteAdeleRing (𝓞 L) L) v) = 1
    rw [jI_finite_component]
    by_cases h : v = q₂
    · subst h; rw [AutomorphicRepresentationsGL.ev_update_self]; exact hy1
    · rw [AutomorphicRepresentationsGL.ev_update_ne h]; exact map_one _
  · show Valued.v (((AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ y).2 : FiniteAdeleRing (𝓞 L) L) q₂ - 1) < 1
    rw [jI_finite_component, AutomorphicRepresentationsGL.ev_update_self]; exact hy
end

section
variable {L : Fld} [NumberField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]
variable (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (AutomorphyLiftingStatement.Ol l)ˣ) {q₂ : AdelicSymplecticBasics.Pl L} {l₂ : ℕ}

theorem v_one {w : AdelicSymplecticBasics.Pl L} {a : 𝓞 L} (ha : a ∉ w.asIdeal) : Valued.v (algebraMap (𝓞 L) (w.adicCompletion L) a) = 1 := by
  refine Eq.trans (HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := L) (v := w) a) ?_
  refine le_antisymm (HeightOneSpectrum.valuation_le_one w a) ?_
  by_contra h
  exact ha ((HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w a).1 (lt_of_not_ge h))

theorem v_lt {w : AdelicSymplecticBasics.Pl L} {a : 𝓞 L} (ha : a ∈ w.asIdeal) : Valued.v (algebraMap (𝓞 L) (w.adicCompletion L) a) < 1 := by
  refine (Eq.trans_lt (HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := L) (v := w) a) ?_)
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w a).2 ha

theorem ne_zero_of {w : AdelicSymplecticBasics.Pl L} {a : 𝓞 L} (ha : a ∉ w.asIdeal) : algebraMap (𝓞 L) (w.adicCompletion L) a ≠ 0 := fun h => by
  have := v_one ha; rw [h, map_zero] at this; exact zero_ne_one this

theorem ev_mul (x y : (FiniteAdeleRing (𝓞 L) L)ˣ) (w : AdelicSymplecticBasics.Pl L) :
    AutomorphicRepresentationsGL.ev w (x * y).val = AutomorphicRepresentationsGL.ev w x.val * AutomorphicRepresentationsGL.ev w y.val := map_mul (AutomorphicRepresentationsGL.ev w) _ _

theorem ev_pow (x : (FiniteAdeleRing (𝓞 L) L)ˣ) (w : AdelicSymplecticBasics.Pl L) (n : ℕ) :
    AutomorphicRepresentationsGL.ev w (x ^ n).val = AutomorphicRepresentationsGL.ev w x.val ^ n := by rw [Units.val_pow_eq_pow_val, map_pow]

theorem gen_of (hψ : ∀ a, ψ a ^ l₂ = 1) (hU : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, (∀ v, Valued.v (x.val v) = 1) →
      Valued.v (x.val q₂ - 1) < 1 → ψ (η.η x) = 1) (hl₂ : 0 < l₂) {v : AdelicSymplecticBasics.Pl L} (hv : v ≠ q₂) (a z : 𝓞 L)
    (ha : ∀ w : AdelicSymplecticBasics.Pl L, w ≠ v → a ∉ w.asIdeal) (hz : a - z ^ l₂ ∈ q₂.asIdeal) (av : (v.adicCompletion L)ˣ)
    (hav : (av : v.adicCompletion L) = algebraMap (𝓞 L) (v.adicCompletion L) a) : ψ (locU η v av) = 1 := by
  have haq := ha q₂ hv.symm
  have hzq : z ∉ q₂.asIdeal := fun h => haq (by
    have := q₂.asIdeal.add_mem hz (q₂.asIdeal.pow_mem_of_mem h l₂ hl₂)
    simpa using this)
  have ha0 : (algebraMap (𝓞 L) L a) ≠ 0 := fun h => haq (by
    rw [show a = 0 from (IsFractionRing.injective (𝓞 L) L) (by rw [h, map_zero])]; exact zero_mem _)
  set a' : Lˣ := Units.mk0 _ ha0
  set zq : (q₂.adicCompletion L)ˣ := Units.mk0 _ (ne_zero_of hzq)
  set x : (FiniteAdeleRing (𝓞 L) L)ˣ :=
    (FiniteAdeleRing.unitEmbedding (𝓞 L) L a')⁻¹ * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v av).2 * ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ zq).2) ^ l₂ with hx
  have hc : ∀ w, AutomorphicRepresentationsGL.ev w x.val = (algebraMap (𝓞 L) (w.adicCompletion L) a)⁻¹ *
      AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 (av : v.adicCompletion L)) * (AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd q₂ 1 (zq : q₂.adicCompletion L))) ^ l₂ := by
    intro w
    rw [hx, ev_mul, ev_mul, ev_pow, map_units_inv]
    rfl
  have hA0 : ∀ w : AdelicSymplecticBasics.Pl L, algebraMap (𝓞 L) (w.adicCompletion L) a ≠ 0 := fun w => by
    rw [IsScalarTower.algebraMap_apply (𝓞 L) L (w.adicCompletion L)]; exact (map_ne_zero _).2 ha0
  have h1 : ψ (η.η x) = 1 := by
    apply hU
    · intro w
      show Valued.v (AutomorphicRepresentationsGL.ev w x.val) = 1
      rw [hc]
      by_cases hw : w = v
      · subst hw
        rw [AutomorphicRepresentationsGL.ev_update_self, AutomorphicRepresentationsGL.ev_update_ne hv, hav, map_one, one_pow, mul_one, inv_mul_cancel₀ (hA0 _), map_one]
      · rw [AutomorphicRepresentationsGL.ev_update_ne hw, map_one, mul_one]
        by_cases hq : w = q₂
        · subst hq
          rw [AutomorphicRepresentationsGL.ev_update_self, map_mul, map_inv₀, map_pow, v_one haq]
          show (1 : _)⁻¹ * Valued.v (algebraMap (𝓞 L) (w.adicCompletion L) z) ^ l₂ = 1
          rw [v_one hzq, one_pow, inv_one, one_mul]
        · rw [AutomorphicRepresentationsGL.ev_update_ne hq, map_one, one_pow, mul_one, map_inv₀, v_one (ha w hw), inv_one]
    · show Valued.v (AutomorphicRepresentationsGL.ev q₂ x.val - 1) < 1
      rw [hc, AutomorphicRepresentationsGL.ev_update_ne hv.symm, AutomorphicRepresentationsGL.ev_update_self, map_one, mul_one]
      have e : (algebraMap (𝓞 L) (q₂.adicCompletion L) a)⁻¹ * (zq : q₂.adicCompletion L) ^ l₂ - 1 =
          (algebraMap (𝓞 L) (q₂.adicCompletion L) a)⁻¹ * algebraMap (𝓞 L) (q₂.adicCompletion L) (-(a - z ^ l₂)) := by
        rw [map_neg, map_sub, map_pow]
        show _ * (algebraMap (𝓞 L) (q₂.adicCompletion L) z) ^ l₂ - 1 = _
        rw [mul_neg, mul_sub, inv_mul_cancel₀ (hA0 _)]; ring
      rw [e, map_mul, map_inv₀, v_one haq, inv_one, one_mul]
      exact v_lt (q₂.asIdeal.neg_mem hz)
  have ht : η.η (FiniteAdeleRing.unitEmbedding (𝓞 L) L a') = 1 := η.triv a'
  have hq : ψ (η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ zq).2) ^ l₂ = 1 := hψ _
  have e : ψ (η.η x) = ψ (locU η v av) := by
    rw [hx]
    simp only [map_mul, map_inv, map_pow, ht, hq, inv_one, one_mul, mul_one]
    rfl
  rw [← e]; exact h1
end

section
variable {L : Fld} [NumberField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]
variable (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (AutomorphyLiftingStatement.Ol l)ˣ) {q₂ : AdelicSymplecticBasics.Pl L} {l₂ : ℕ}

theorem all_of (hψ : ∀ a, ψ a ^ l₂ = 1) (hU : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, (∀ v, Valued.v (x.val v) = 1) →
      Valued.v (x.val q₂ - 1) < 1 → ψ (η.η x) = 1) (hl₂ : 0 < l₂) {v : AdelicSymplecticBasics.Pl L} (hv : v ≠ q₂) (a z : 𝓞 L)
    (ha : ∀ w : AdelicSymplecticBasics.Pl L, w ≠ v → a ∉ w.asIdeal) (hz : a - z ^ l₂ ∈ q₂.asIdeal) (e : ℕ)
    (he : Valued.v (algebraMap (𝓞 L) (v.adicCompletion L) a) = WithZero.exp (-(e : ℤ))) (hcop : Nat.Coprime e l₂)
    (y : (v.adicCompletion L)ˣ) : ψ (locU η v y) = 1 := by
  have hA0 : algebraMap (𝓞 L) (v.adicCompletion L) a ≠ 0 := fun h => by
    rw [h, map_zero] at he; exact WithZero.exp_ne_zero he.symm
  set av : (v.adicCompletion L)ˣ := Units.mk0 _ hA0
  have hg := gen_of η ψ hψ hU hl₂ hv a z ha hz av rfl
  have hy0 : Valued.v (y : v.adicCompletion L) ≠ 0 := by simp
  set n : ℤ := WithZero.log (Valued.v (y : v.adicCompletion L))
  have hn : Valued.v (y : v.adicCompletion L) = WithZero.exp n := (WithZero.exp_log hy0).symm
  set t : (v.adicCompletion L)ˣ := y ^ e * av ^ n
  have ht : Valued.v (t : v.adicCompletion L) = 1 := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, map_mul, map_pow, map_zpow₀, hn]
    show WithZero.exp n ^ e * (Valued.v (algebraMap (𝓞 L) (v.adicCompletion L) a)) ^ n = 1
    rw [he, ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← WithZero.exp_zero]
    congr 1; simp; ring
  have h1 := unr_of η ψ hU hv t ht
  have h2 : ψ (locU η v y) ^ e = 1 := by
    have : ψ (locU η v t) = ψ (locU η v y) ^ e * ψ (locU η v av) ^ n := by
      simp only [t, map_mul, map_pow, map_zpow]
    rw [this, hg, one_zpow, mul_one] at h1; exact h1
  have h3 := pow_gcd_eq_one.2 ⟨h2, hψ (locU η v y)⟩
  rwa [hcop, pow_one] at h3
end
end RayClassCharacterExistence
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace RootOfUnityCharacterOnto
open NumberField CharactersWithLocalConditions IsDedekindDomain
open AutomorphyLiftingStatement (Ol loc)
open scoped Classical

theorem one_of {L : Fld} {A : Type} [CommRing A] {Θ : G → Aˣ} (hH : AutomorphyLiftingStatement.IsHom (Gal L) Θ) : Θ 1 = 1 := by
  have e := hH 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  have e2 := congrArg (fun z => (Θ 1)⁻¹ * z) e
  simpa using e2.symm

section
variable {L : Fld} [NumberField L] [IsCMField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]

theorem theta (η : LocalGlobalTorsion.RC L A) [Finite A] (ψ : Aˣ →* (Ol l)ˣ) :
    ∃ θ : G → (Ol l)ˣ, AutomorphyLiftingStatement.IsHom (Gal L) θ ∧ LocalLiftingRing.Sm (Gal L) θ ∧
      (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal L, ∀ u ∈ Gal L, u ∈ Gal N → θ (g * u) = θ g) ∧
      (∀ (w : AdelicSymplecticBasics.Pl L) P g, TameTaylorWilesSystems.Ov w P → g ∈ loc L P → TameTaylorWilesSystems.rc w P g ≠ 0 → θ g = ψ (η.loc w (TameTaylorWilesSystems.rc w P g))) ∧
      ∀ g, ∃ a : Aˣ, θ g = ψ a := by
  obtain ⟨Θ, hH, ⟨N, hNf, hNc⟩, hloc⟩ := LocalGlobalTorsion.T.cft_holds L A η inferInstance
  have h1 := one_of hH
  refine ⟨fun g => ψ (Θ g), ?_, ⟨N, hNf, fun g hg hgN => ?_⟩, ⟨N, hNf, fun g hg u hu huN => ?_⟩, ?_, ?_⟩
  · intro g hg h hh
    simp only [hH g hg h hh, map_mul]
  · have e := hNc 1 (one_mem _) g hg hgN
    simp only [one_mul] at e
    simp only [e, h1, map_one]
  · simp only [hNc g hg u hu huN]
  · intro w P g hw hg hne
    simp only [hloc w P g hw hg hne]
  · exact fun g => ⟨Θ g, rfl⟩
end

section
variable {L : Fld} [NumberField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]
variable (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ) (θ : G → (Ol l)ˣ)

theorem rc_W {w : AdelicSymplecticBasics.Pl L} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) {g : G} (hg : g ∈ WeilDeligneTheory.WW L P) : TameTaylorWilesSystems.rc w P g ≠ 0 := by
  rw [NormFunctor.TaylorWilesLocalData.rc_eq hO hg]; exact Units.ne_zero _

theorem character_eq_localUnit_of_artin (hA : ∀ (w : AdelicSymplecticBasics.Pl L) P g, TameTaylorWilesSystems.Ov w P → g ∈ loc L P → TameTaylorWilesSystems.rc w P g ≠ 0 → θ g = ψ (η.loc w (TameTaylorWilesSystems.rc w P g)))
    {w : AdelicSymplecticBasics.Pl L} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) {g : G} (hg : g ∈ loc L P) (hne : TameTaylorWilesSystems.rc w P g ≠ 0) :
    θ g = ψ (RayClassCharacterExistence.locU η w (Units.mk0 _ hne)) := by
  rw [hA w P g hO hg hne, ← RayClassCharacterExistence.loc_eq η w (Units.mk0 _ hne), Units.val_mk0]

theorem dec_triv (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal L, ∀ u ∈ Gal L, u ∈ Gal N → θ (g * u) = θ g)
    (hA : ∀ (w : AdelicSymplecticBasics.Pl L) P g, TameTaylorWilesSystems.Ov w P → g ∈ loc L P → TameTaylorWilesSystems.rc w P g ≠ 0 → θ g = ψ (η.loc w (TameTaylorWilesSystems.rc w P g)))
    {w : AdelicSymplecticBasics.Pl L} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) (hw : ∀ y : (w.adicCompletion L)ˣ, ψ (RayClassCharacterExistence.locU η w y) = 1) :
    ∀ g ∈ loc L P, θ g = 1 := by
  intro g hg
  obtain ⟨N, hNf, hNc⟩ := hN
  obtain ⟨u, hu, e⟩ := WeilDeligneTheory.weil.dense (NormFunctor.TaylorWilesLocalData.ptW hO) N hNf g hg
  have huD : u ∈ loc L P := (WeilDeligneTheory.weil.le (NormFunctor.TaylorWilesLocalData.ptW hO)).2 hu
  have hne := rc_W hO hu
  have h1 : θ g = θ u := by
    have := hNc u huD.2 (u⁻¹ * g) (mul_mem (inv_mem huD.2) hg.2) e
    rwa [mul_inv_cancel_left] at this
  rw [h1, character_eq_localUnit_of_artin η ψ θ hA hO huD hne]
  exact hw _

theorem unramified {q₂ : AdelicSymplecticBasics.Pl L} (hU : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, (∀ v, Valued.v (x.val v) = 1) →
      Valued.v (x.val q₂ - 1) < 1 → ψ (η.η x) = 1)
    (hA : ∀ (w : AdelicSymplecticBasics.Pl L) P g, TameTaylorWilesSystems.Ov w P → g ∈ loc L P → TameTaylorWilesSystems.rc w P g ≠ 0 → θ g = ψ (η.loc w (TameTaylorWilesSystems.rc w P g)))
    {w : AdelicSymplecticBasics.Pl L} {P : Ideal Zb} (hw : w ≠ q₂) (hO : TameTaylorWilesSystems.Ov w P) {g : G} (hg : g ∈ Ine P ⊓ Gal L) : θ g = 1 := by
  have hl : g ∈ loc L P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  have hne := NormFunctor.TaylorWilesLocalData.rc_ne hO hg
  rw [character_eq_localUnit_of_artin η ψ θ hA hO hl hne]
  exact RayClassCharacterExistence.unr_of η ψ hU hw _ (NormFunctor.TaylorWilesLocalData.valued_rc_eq_one_of_mem_inertia hO hg)

theorem frob {q₂ : AdelicSymplecticBasics.Pl L} (hU : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, (∀ v, Valued.v (x.val v) = 1) →
      Valued.v (x.val q₂ - 1) < 1 → ψ (η.η x) = 1)
    (hA : ∀ (w : AdelicSymplecticBasics.Pl L) P g, TameTaylorWilesSystems.Ov w P → g ∈ loc L P → TameTaylorWilesSystems.rc w P g ≠ 0 → θ g = ψ (η.loc w (TameTaylorWilesSystems.rc w P g)))
    {w : AdelicSymplecticBasics.Pl L} {P : Ideal Zb} (hw : w ≠ q₂) (hO : TameTaylorWilesSystems.Ov w P) {φ : G} (hφ : IsFrob L P φ)
    (y : (w.adicCompletion L)ˣ) (hy : Valued.v (y : w.adicCompletion L) = WithZero.exp (-1 : ℤ)) :
    θ φ⁻¹ = ψ (RayClassCharacterExistence.locU η w y) := by
  have := hO.1
  have hl : φ⁻¹ ∈ loc L P := inv_mem (show φ ∈ loc L P from ⟨BaseChangeAndInduction.Ch.frob_dec hφ, hφ.1⟩)
  have hne := NormFunctor.TaylorWilesLocalData.rc_ne' hO hφ
  rw [character_eq_localUnit_of_artin η ψ θ hA hO hl hne]
  set t : (w.adicCompletion L)ˣ := Units.mk0 _ hne * y⁻¹
  have ht : Valued.v (t : w.adicCompletion L) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_mk0, NormFunctor.TaylorWilesLocalData.v_frob hO hφ, Units.val_inv_eq_inv_val, map_inv₀, hy,
      mul_inv_cancel₀ (WithZero.exp_ne_zero)]
  have h1 := RayClassCharacterExistence.unr_of η ψ hU hw t ht
  have e : Units.mk0 _ hne = t * y := by simp [t]
  rw [e, map_mul, map_mul, h1, one_mul]
end
open NumberField CharactersWithLocalConditions IsDedekindDomain
open AutomorphyLiftingStatement (Ol loc cyc)
open UnitaryLift (cP)
open scoped Classical Pointwise

section
variable {L : Fld} [NumberField L] [IsCMField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]

def thetaH (θ : G → (Ol l)ˣ) (hH : AutomorphyLiftingStatement.IsHom (Gal L) θ) : Gal L →* (Ol l)ˣ :=
  MonoidHom.mk' (fun g => θ g) fun a b => hH a a.2 b b.2

theorem galoisHom_map_zpow (θ : G → (Ol l)ˣ) (hH : AutomorphyLiftingStatement.IsHom (Gal L) θ) {g : G} (hg : g ∈ Gal L) (n : ℤ) :
    θ (g ^ n) = θ g ^ n := by
  have := map_zpow (thetaH θ hH) ⟨g, hg⟩ n
  exact this

theorem ramified (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ) (θ : G → (Ol l)ˣ)
    (hA : ∀ (w : AdelicSymplecticBasics.Pl L) P g, TameTaylorWilesSystems.Ov w P → g ∈ loc L P → TameTaylorWilesSystems.rc w P g ≠ 0 → θ g = ψ (η.loc w (TameTaylorWilesSystems.rc w P g)))
    {q₂ : AdelicSymplecticBasics.Pl L} {Q₂ : Ideal Zb} (hQ : TameTaylorWilesSystems.Ov q₂ Q₂) (y : TameTaylorWilesSystems.Fv q₂) (hy1 : Valued.v y = 1) (hy : ψ (η.loc q₂ y) ≠ 1) :
    ∃ g ∈ Ine Q₂ ⊓ Gal L, θ g ≠ 1 := by
  have hy0 : y ≠ 0 := fun e => by rw [e] at hy1; simp at hy1
  obtain ⟨g, hgl, hgr, hgi, -⟩ := (TameTaylorWilesSystems.T.rc L q₂ Q₂ hQ).2.1 (Units.mk0 y hy0)
  rw [Units.val_mk0] at hgr
  refine ⟨g, ⟨hgi hy1, hgl.2⟩, ?_⟩
  rw [hA q₂ Q₂ g hQ hgl (by rw [hgr]; exact hy0), hgr]
  exact hy
end

section
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime]

theorem root_pow {ζ z : (Ol l)ˣ} {l₂ : ℕ} (hl : l₂.Prime) (hζ : ζ ^ l₂ = 1) (hζ1 : ζ ≠ 1) (hz : z ^ l₂ = 1) :
    ∃ n : ℤ, ζ ^ n = z := by
  have : NeZero l₂ := ⟨hl.ne_zero⟩
  have ho : orderOf ζ = l₂ := orderOf_eq_prime (hp := ⟨hl⟩) hζ hζ1
  have hp : IsPrimitiveRoot ζ l₂ := ho ▸ IsPrimitiveRoot.orderOf ζ
  have : z ∈ Subgroup.zpowers ζ := by
    rw [hp.zpowers_eq]
    exact (mem_rootsOfUnity _ _).2 hz
  exact Subgroup.mem_zpowers_iff.1 this

theorem onto (θ : G → (Ol l)ˣ) (hH : AutomorphyLiftingStatement.IsHom (Gal L) θ) {l₂ : ℕ} (hl : l₂.Prime) (hord : ∀ g ∈ Gal L, θ g ^ l₂ = 1)
    {q₂ : AdelicSymplecticBasics.Pl L} {Q₂ : Ideal Zb} (hQ : TameTaylorWilesSystems.Ov q₂ Q₂)
    (hun : ∀ P, TameTaylorWilesSystems.Ov (cP q₂) P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1) (M : Fld)
    (hI : ∀ P : Ideal Zb, TameTaylorWilesSystems.Ov q₂ P ∨ TameTaylorWilesSystems.Ov (cP q₂) P → Ine P ≤ Gal M ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)))
    {τ : G} (hτ : τ ∈ Ine Q₂ ⊓ Gal L) (hτ1 : θ τ ≠ 1) (cx : G) (hc : AutomorphicRepresentationsGL.IsCx cx) :
    ∀ z₁ z₂ : (Ol l)ˣ, z₁ ^ l₂ = 1 → z₂ ^ l₂ = 1 →
      ∃ g ∈ Gal M ⊓ (Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n))), θ g = z₁ ∧ θ (cx * g * cx⁻¹) = z₂ := by
  intro z₁ z₂ h₁ h₂
  obtain ⟨hτI, hτL⟩ := Subgroup.mem_inf.1 hτ
  obtain ⟨a, ha⟩ := root_pow hl (hord τ hτL) hτ1 h₁
  obtain ⟨b, hb⟩ := root_pow hl (hord τ hτL) hτ1 h₂
  have hcc := WeightedShifting.CyclotomicUnramifiedStatement.complexConj_inv_eq_self cx hc
  set τ' := cx⁻¹ * τ * cx with hτ'
  have hτ'L : τ' ∈ Gal L := (WeightedShifting.CyclotomicUnramifiedStatement.complexConj_conj_mem_galoisGroup L cx hc τ hτL).2
  have hov : TameTaylorWilesSystems.Ov (cP q₂) (cx⁻¹ • Q₂) := by
    rw [hcc]; exact LocalGlobalTorsion.T.HeckeDataPlaces.liesOver_conjugatePlace hQ (WeightedShifting.CyclotomicUnramifiedStatement.complexConj_induces_cmConj L cx hc)
  have hτ'I : τ' ∈ Ine (cx⁻¹ • Q₂) := by
    have := WeightedShifting.CyclotomicUnramifiedStatement.conj_mem_inertia_smul₅ Q₂ cx⁻¹ τ hτI
    rwa [inv_inv] at this
  have hσL : cx * τ * cx⁻¹ ∈ Gal L := (WeightedShifting.CyclotomicUnramifiedStatement.complexConj_conj_mem_galoisGroup L cx hc τ hτL).1
  have hov2 : TameTaylorWilesSystems.Ov (cP q₂) (cx • Q₂) := LocalGlobalTorsion.T.HeckeDataPlaces.liesOver_conjugatePlace hQ (WeightedShifting.CyclotomicUnramifiedStatement.complexConj_induces_cmConj L cx hc)
  have hσ1 : θ (cx * τ * cx⁻¹) = 1 := hun _ hov2 _ ⟨WeightedShifting.CyclotomicUnramifiedStatement.conj_mem_inertia_smul₅ Q₂ cx τ hτI, hσL⟩
  have hτ'1 : θ τ' = 1 := hun _ hov _ ⟨hτ'I, hτ'L⟩
  set H : Subgroup G := Gal M ⊓ (Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)))
  have mH : ∀ {g : G} {P : Ideal Zb}, (TameTaylorWilesSystems.Ov q₂ P ∨ TameTaylorWilesSystems.Ov (cP q₂) P) → g ∈ Ine P → g ∈ Gal L → g ∈ H :=
    fun hP hg hgL => Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (hI _ hP hg)).1, Subgroup.mem_inf.2 ⟨hgL, (Subgroup.mem_inf.1 (hI _ hP hg)).2⟩⟩
  have hτH : τ ∈ H := mH (Or.inl hQ) hτI hτL
  have hτ'H : τ' ∈ H := mH (Or.inr hov) hτ'I hτ'L
  refine ⟨τ ^ a * τ' ^ b, H.mul_mem (H.zpow_mem hτH a) (H.zpow_mem hτ'H b), ?_, ?_⟩
  · rw [hH _ (zpow_mem hτL a) _ (zpow_mem hτ'L b), galoisHom_map_zpow θ hH hτL, galoisHom_map_zpow θ hH hτ'L, hτ'1, one_zpow, mul_one, ha]
  · have e : cx * (τ ^ a * τ' ^ b) * cx⁻¹ = (cx * τ * cx⁻¹) ^ a * τ ^ b := by
      have h1 : cx * (τ ^ a * τ' ^ b) * cx⁻¹ = MulAut.conj cx (τ ^ a * τ' ^ b) := rfl
      have h2 : MulAut.conj cx τ' = τ := by simp [τ', mul_assoc]
      rw [h1, map_mul, map_zpow, map_zpow, h2]; rfl
    rw [e, hH _ (zpow_mem hσL a) _ (zpow_mem hτL b), galoisHom_map_zpow θ hH hσL, galoisHom_map_zpow θ hH hτL, hσ1, one_zpow, one_mul, hb]
end
end RootOfUnityCharacterOnto
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace DeterminantCharacterLevel
open NumberField IsDedekindDomain CharactersWithLocalConditions
open scoped Classical

section
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))

theorem prod_close {ι : Type} (s : Finset ι) (a b : ι → K) (ha : ∀ i, v (a i) ≤ 1) (hb : ∀ i, v (b i) ≤ 1)
    (hab : ∀ i, v (a i - b i) < 1) : v (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j = a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    rw [e]
    have hB : v (∏ j ∈ s, b j) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one' fun j _ => hb j
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (ha i)) ih
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hB) (hab i)

theorem sign_smul {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (x : K) : v (Equiv.Perm.sign σ • x) = v x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp [Units.smul_def]

theorem det_close {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (ha : ∀ i j, v (A i j) ≤ 1)
    (h1 : ∀ i j, v (A i j - (1 : Matrix ι ι K) i j) < 1) : v (A.det - 1) < 1 := by
  have e : A.det - 1 = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • (∏ i, A (σ i) i - ∏ i, (1 : Matrix ι ι K) (σ i) i) := by
    rw [show (1 : K) = (1 : Matrix ι ι K).det from Matrix.det_one.symm, Matrix.det_apply, Matrix.det_apply,
      ← Finset.sum_sub_distrib]
    simp only [smul_sub]
  rw [e]
  refine Valuation.map_sum_lt v one_ne_zero fun σ _ => ?_
  rw [sign_smul]
  refine prod_close v _ _ _ (fun i => ha _ _) (fun i => ?_) (fun i => h1 _ _)
  by_cases h : σ i = i <;> simp [Matrix.one_apply, h]
end

section
variable {L : Fld} [NumberField L]

theorem v_le {w : AdelicSymplecticBasics.Pl L} {x : w.adicCompletion L} (h : ‖x‖ ≤ 1) : Valued.v x ≤ 1 :=
  (ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff w x).1 h

theorem v_lt {w : AdelicSymplecticBasics.Pl L} {x : w.adicCompletion L} (h : ‖x‖ < 1) : Valued.v x < 1 :=
  (BaseChangeAndInduction.norm_lt_one_iff' x).1 h

theorem v_eq {w : AdelicSymplecticBasics.Pl L} {x : w.adicCompletion L} (h : ‖x‖ = 1) : Valued.v x = 1 :=
  le_antisymm (v_le h.le) (not_lt.1 fun h' => (ne_of_lt ((BaseChangeAndInduction.norm_lt_one_iff' x).2 h')) h)

theorem det_K {w : AdelicSymplecticBasics.Pl L} {m : ℕ} {g : GL (Fin m) (w.adicCompletion L)} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) :
    Valued.v g.val.det = 1 :=
  v_eq (SymplecticTransfer.norm_det_integralGLSubgroup hg)

theorem det_sub_one_lt_one_of_principalCongruence {w : AdelicSymplecticBasics.Pl L} {m : ℕ} {g : GL (Fin m) (w.adicCompletion L)} (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1) :
    Valued.v ((Matrix.GeneralLinearGroup.det g : (w.adicCompletion L)ˣ) - 1 : w.adicCompletion L) < 1 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨hK, hc⟩ := hx
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    have hI := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hK).1
    refine det_close Valued.v x.val (fun i j => v_le (hI i j)) (fun i j => v_lt ?_)
    have := hc i j
    rw [Matrix.sub_apply, pow_one] at this
    exact this.trans_lt (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
  | one => simp
  | mul x y _ _ hx hy =>
    have hx1 : Valued.v ((Matrix.GeneralLinearGroup.det x : (w.adicCompletion L)ˣ) : w.adicCompletion L) = 1 := by
      have := Valuation.map_eq_of_sub_lt (Valued.v : Valuation (w.adicCompletion L) _) (x := 1) (by rw [map_one]; exact hx)
      rwa [map_one] at this
    rw [map_mul, Units.val_mul]
    have e : ((Matrix.GeneralLinearGroup.det x : (w.adicCompletion L)ˣ) : w.adicCompletion L) *
        (Matrix.GeneralLinearGroup.det y : (w.adicCompletion L)ˣ) - 1 =
        (Matrix.GeneralLinearGroup.det x : (w.adicCompletion L)ˣ) * ((Matrix.GeneralLinearGroup.det y : (w.adicCompletion L)ˣ) - 1) +
        ((Matrix.GeneralLinearGroup.det x : (w.adicCompletion L)ˣ) - 1) := by ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ hx
    rw [map_mul, hx1, one_mul]; exact hy
  | inv x _ hx =>
    have hx1 : Valued.v ((Matrix.GeneralLinearGroup.det x : (w.adicCompletion L)ˣ) : w.adicCompletion L) = 1 := by
      have := Valuation.map_eq_of_sub_lt (Valued.v : Valuation (w.adicCompletion L) _) (x := 1) (by rw [map_one]; exact hx)
      rwa [map_one] at this
    set d : (w.adicCompletion L)ˣ := Matrix.GeneralLinearGroup.det x
    rw [map_inv, Units.val_inv_eq_inv_val]
    have e : ((d : w.adicCompletion L))⁻¹ - 1 = -((d : w.adicCompletion L))⁻¹ * ((d : w.adicCompletion L) - 1) := by
      field_simp; ring
    rw [e, map_mul, Valuation.map_neg, map_inv₀, hx1, inv_one, one_mul]; exact hx
end

section
variable {L : Fld} [NumberField L]

theorem mapMatrix_localInclusion_self {m : ℕ} (w : AdelicSymplecticBasics.Pl L) (X : Matrix (Fin m) (Fin m) (w.adicCompletion L)) :
    (AutomorphicRepresentationsGL.ev w).mapMatrix (AutomorphicRepresentationsGL.jM w X) = X := by
  refine Matrix.ext fun i j => ?_
  show AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd w _ (X i j)) = X i j
  rw [AutomorphicRepresentationsGL.ev_update_self]

theorem mapMatrix_localInclusion_of_ne {m : ℕ} {w v : AdelicSymplecticBasics.Pl L} (h : v ≠ w) (X : Matrix (Fin m) (Fin m) (w.adicCompletion L)) :
    (AutomorphicRepresentationsGL.ev v).mapMatrix (AutomorphicRepresentationsGL.jM w X) = 1 := by
  refine Matrix.ext fun i j => ?_
  show AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w _ (X i j)) = _
  rw [AutomorphicRepresentationsGL.ev_update_ne h, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem det_loc {m : ℕ} (w : AdelicSymplecticBasics.Pl L) (X : GL (Fin m) (w.adicCompletion L)) :
    Matrix.GeneralLinearGroup.det (ArithmeticGroupCohomology.localToAdelicGL w X) = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Matrix.GeneralLinearGroup.det X)).2 := by
  refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun v => ?_)
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]
  show ((AutomorphicRepresentationsGL.ev v).mapMatrix (AutomorphicRepresentationsGL.jM w X.val)).det = AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w 1 _)
  by_cases h : v = w
  · subst h; rw [mapMatrix_localInclusion_self, AutomorphicRepresentationsGL.ev_update_self, Matrix.GeneralLinearGroup.val_det_apply]
  · rw [mapMatrix_localInclusion_of_ne h, AutomorphicRepresentationsGL.ev_update_ne h, Matrix.det_one, map_one]

theorem det_rat {m : ℕ} (γ : GL (Fin m) L) :
    Matrix.GeneralLinearGroup.det (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ) = FiniteAdeleRing.unitEmbedding (𝓞 L) L (Matrix.GeneralLinearGroup.det γ) := by
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  show ((algebraMap L (FiniteAdeleRing (𝓞 L) L)).mapMatrix γ.val).det = algebraMap L _ (γ.val.det)
  rw [RingHom.map_det]
end
open NumberField IsDedekindDomain CharactersWithLocalConditions
open AutomorphyLiftingStatement (Ol)
open scoped Classical

section
variable {L : Fld} [NumberField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]
variable (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ)

def thetaA (m : ℕ) : ArithmeticGroupCohomology.GLa L m →* (Ol l)ˣ := (ψ.comp η.η).comp Matrix.GeneralLinearGroup.det

theorem thetaA_rational {m : ℕ} (γ : GL (Fin m) L) : thetaA η ψ m (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ) = 1 := by
  show ψ (η.η (Matrix.GeneralLinearGroup.det (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ))) = 1
  rw [DeterminantCharacterLevel.det_rat]
  have : η.η (FiniteAdeleRing.unitEmbedding (𝓞 L) L (Matrix.GeneralLinearGroup.det γ)) = 1 := η.triv _
  rw [this, map_one]

theorem thetaA_local {m : ℕ} (w : AdelicSymplecticBasics.Pl L) (g : GL (Fin m) (w.adicCompletion L)) :
    thetaA η ψ m (ArithmeticGroupCohomology.localToAdelicGL w g) = ψ (RayClassCharacterExistence.locU η w (Matrix.GeneralLinearGroup.det g)) := by
  show ψ (η.η (Matrix.GeneralLinearGroup.det (ArithmeticGroupCohomology.localToAdelicGL w g))) = _
  rw [DeterminantCharacterLevel.det_loc]; rfl
end

section
variable {L : Fld} [NumberField L] [IsCMField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]
variable (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ)

theorem v_unif (w : AdelicSymplecticBasics.Pl L) : Valued.v ((SymplecticTransfer.unif w : (w.adicCompletion L)ˣ) : w.adicCompletion L) = WithZero.exp (-1 : ℤ) := by
  have h0 : ((SymplecticTransfer.unif w : (w.adicCompletion L)ˣ) : w.adicCompletion L) ≠ 0 := Units.ne_zero _
  have h := UnitaryTraceFormula.UnramifiedReciprocity.log_of_norm h0 (m := -1) (by rw [SymplecticTransfer.norm_unif, zpow_neg_one])
  rw [← h, WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)]

theorem thetaA_local_eq_frobenius_pow {q₂ : AdelicSymplecticBasics.Pl L} (hU : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, (∀ v, Valued.v (x.val v) = 1) →
      Valued.v (x.val q₂ - 1) < 1 → ψ (η.η x) = 1) {m : ℕ} {w : AdelicSymplecticBasics.Pl L} (hw : w ≠ q₂) (z : (Ol l)ˣ)
    (hz : ∀ y : (w.adicCompletion L)ˣ, Valued.v (y : w.adicCompletion L) = WithZero.exp (-1 : ℤ) → z = ψ (RayClassCharacterExistence.locU η w y))
    (g : GL (Fin m) (w.adicCompletion L)) (k : ℤ)
    (hk : ‖g.val.det‖ = ‖((SymplecticTransfer.unif w : (w.adicCompletion L)ˣ) : w.adicCompletion L)‖ ^ k) :
    thetaA η ψ m (ArithmeticGroupCohomology.localToAdelicGL w g) = z ^ k := by
  rw [thetaA_local]
  set ϖ : (w.adicCompletion L)ˣ := SymplecticTransfer.unif w
  set d : (w.adicCompletion L)ˣ := Matrix.GeneralLinearGroup.det g
  set u : (w.adicCompletion L)ˣ := d * ϖ ^ (-k)
  have hu : ‖(u : w.adicCompletion L)‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow]
    show ‖g.val.det‖ * _ = 1
    rw [hk, zpow_neg, mul_inv_cancel₀]
    exact zpow_ne_zero _ (norm_ne_zero_iff.2 (Units.ne_zero _))
  have h1 := RayClassCharacterExistence.unr_of η ψ hU hw u (DeterminantCharacterLevel.v_eq hu)
  have e : d = u * ϖ ^ k := by simp [u]
  rw [e, map_mul, map_zpow, map_mul, h1, one_mul, map_zpow, ← hz ϖ (v_unif w)]
end

section
variable {L : Fld} [NumberField L] [IsCMField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]
variable (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ)

theorem ev_det {m : ℕ} (g : ArithmeticGroupCohomology.GLa L m) (w : AdelicSymplecticBasics.Pl L) :
    AutomorphicRepresentationsGL.ev w ((Matrix.GeneralLinearGroup.det g : (FiniteAdeleRing (𝓞 L) L)ˣ) : FiniteAdeleRing (𝓞 L) L) =
      ((Matrix.GeneralLinearGroup.det (ArithmeticGroupCohomology.localComponentGL w g) : (w.adicCompletion L)ˣ) : w.adicCompletion L) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem thetaA_eq_one_of_mem_level {q₂ : AdelicSymplecticBasics.Pl L} (hU : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, (∀ v, Valued.v (x.val v) = 1) →
      Valued.v (x.val q₂ - 1) < 1 → ψ (η.η x) = 1)
    (hl : ∀ v ∈ UnitaryTraceFormula.ovP L l, ∀ y : (v.adicCompletion L)ˣ, ψ (RayClassCharacterExistence.locU η v y) = 1) (hq : q₂ ∉ UnitaryTraceFormula.ovP L l) {m : ℕ}
    (g : ArithmeticGroupCohomology.GLa L m) (hg : g ∈ ArithmeticGroupCohomology.prodGL fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else if w = q₂ then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 else
      SymplecticTransfer.IntegralGLSubgroup w (Fin m)) : thetaA η ψ m g = 1 := by
  have hmem : ∀ w : AdelicSymplecticBasics.Pl L, ArithmeticGroupCohomology.localComponentGL w g ∈ (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else if w = q₂ then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 else
      SymplecticTransfer.IntegralGLSubgroup w (Fin m)) := fun w => Subgroup.mem_iInf.1 hg w
  set T : Finset (AdelicSymplecticBasics.Pl L) := (UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := L) (p := l)).toFinset
  have hT : ∀ w, w ∈ T ↔ w ∈ UnitaryTraceFormula.ovP L l := fun w => Set.Finite.mem_toFinset _
  set dv : ∀ w : AdelicSymplecticBasics.Pl L, (w.adicCompletion L)ˣ := fun w => Matrix.GeneralLinearGroup.det (ArithmeticGroupCohomology.localComponentGL w g)
  set x : (FiniteAdeleRing (𝓞 L) L)ˣ := Matrix.GeneralLinearGroup.det g
  set y : (FiniteAdeleRing (𝓞 L) L)ˣ := ∏ v ∈ T, (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (dv v)).2
  have hyψ : ψ (η.η y) = 1 := by
    rw [map_prod, map_prod]
    exact Finset.prod_eq_one fun v hv => hl v ((hT v).1 hv) (dv v)
  have hy : ∀ w, AutomorphicRepresentationsGL.ev w (y : FiniteAdeleRing (𝓞 L) L) = if w ∈ T then (dv w : w.adicCompletion L) else 1 := by
    intro w
    rw [Units.coe_prod, map_prod]
    split_ifs with hw
    · rw [Finset.prod_eq_single_of_mem w hw fun b _ hb => by
        show AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd b 1 _) = 1
        rw [AutomorphicRepresentationsGL.ev_update_ne (Ne.symm hb)]; exact map_one _]
      show AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd w 1 _) = _
      rw [AutomorphicRepresentationsGL.ev_update_self]
    · refine Finset.prod_eq_one fun v hv => ?_
      show AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 _) = 1
      rw [AutomorphicRepresentationsGL.ev_update_ne (by rintro rfl; exact hw hv)]; exact map_one _
  have hz : ψ (η.η (x * y⁻¹)) = 1 := by
    have hc : ∀ w, ((x * y⁻¹ : (FiniteAdeleRing (𝓞 L) L)ˣ) : FiniteAdeleRing (𝓞 L) L) w =
        if w ∈ T then 1 else (dv w : w.adicCompletion L) := by
      intro w
      change AutomorphicRepresentationsGL.ev w ((x * y⁻¹ : (FiniteAdeleRing (𝓞 L) L)ˣ) : FiniteAdeleRing (𝓞 L) L) = _
      rw [Units.val_mul, map_mul, map_units_inv, hy, ev_det]
      split_ifs
      · exact mul_inv_cancel₀ (Units.ne_zero _)
      · rw [inv_one, mul_one]
    have hK : ∀ w, w ∉ T → Valued.v (dv w : w.adicCompletion L) = 1 := by
      intro w hw
      have h2 := hmem w
      rw [if_neg (fun h => hw ((hT w).2 h))] at h2
      by_cases hwq : w = q₂
      · rw [if_pos hwq] at h2
        have h3 := DeterminantCharacterLevel.det_sub_one_lt_one_of_principalCongruence h2
        have := Valuation.map_eq_of_sub_lt (Valued.v : Valuation (w.adicCompletion L) _) (x := 1) (by rw [map_one]; exact h3)
        rwa [map_one] at this
      · rw [if_neg hwq] at h2
        have := DeterminantCharacterLevel.det_K h2
        rwa [← Matrix.GeneralLinearGroup.val_det_apply] at this
    have hqT : q₂ ∉ T := fun h => hq ((hT q₂).1 h)
    apply hU
    · intro w
      rw [hc]
      split_ifs with hw
      · exact map_one _
      · exact hK w hw
    · rw [hc, if_neg hqT]
      have h2 := hmem q₂
      rw [if_neg hq, if_pos rfl] at h2
      exact DeterminantCharacterLevel.det_sub_one_lt_one_of_principalCongruence h2
  show ψ (η.η x) = 1
  have e : x = x * y⁻¹ * y := by group
  rw [e, map_mul, map_mul, hz, hyψ, one_mul]
end
end DeterminantCharacterLevel
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace AuxiliaryPrimeChoice
open NumberField IsDedekindDomain CharactersWithLocalConditions
open scoped Classical nonZeroDivisors

section
variable {L : Fld} [NumberField L]

theorem gen_ex (v : AdelicSymplecticBasics.Pl L) : ∃ a : 𝓞 L, Ideal.span {a} = v.asIdeal ^ Fintype.card (ClassGroup (𝓞 L)) := by
  let J : (Ideal (𝓞 L))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have e0 : ClassGroup.mk0 J ^ Fintype.card (ClassGroup (𝓞 L)) = 1 := pow_card_eq_one
  have e : ClassGroup.mk0 (J ^ Fintype.card (ClassGroup (𝓞 L))) = 1 := by rw [map_pow, e0]
  obtain ⟨π, hπ⟩ := ((ClassGroup.mk0_eq_one_iff (J ^ Fintype.card (ClassGroup (𝓞 L))).2).1 e).principal
  exact ⟨π, hπ.symm⟩

theorem gen_not_mem {v w : AdelicSymplecticBasics.Pl L} {a : 𝓞 L} {h : ℕ} (ha : Ideal.span {a} = v.asIdeal ^ h) (hw : w ≠ v) :
    a ∉ w.asIdeal := by
  intro haw
  have h1 : v.asIdeal ^ h ≤ w.asIdeal := by rw [← ha, Ideal.span_le]; simpa using haw
  have h2 : v.asIdeal ≤ w.asIdeal := w.isPrime.le_of_pow_le h1
  exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h2).symm)

theorem gen_val {v : AdelicSymplecticBasics.Pl L} {a : 𝓞 L} {h : ℕ} (ha : Ideal.span {a} = v.asIdeal ^ h) :
    Valued.v (algebraMap (𝓞 L) (v.adicCompletion L) a) = WithZero.exp (-(h : ℤ)) := by
  refine Eq.trans (HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := L) (v := v) a) ?_
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  have hmem : a ∈ v.asIdeal ^ h := by rw [← ha]; exact Ideal.mem_span_singleton_self a
  have hnot : a ∉ v.asIdeal ^ (h + 1) := by
    intro h1
    have : v.asIdeal ^ h ≤ v.asIdeal ^ (h + 1) := by rw [← ha, Ideal.span_le]; simpa using h1
    exact (Ideal.pow_succ_lt_pow v.ne_bot h).not_ge this
  have hle := (HeightOneSpectrum.intValuation_le_pow_iff_mem v a h).2 hmem
  have hlt : ¬ v.intValuation a ≤ WithZero.exp (-((h + 1 : ℕ) : ℤ)) :=
    fun h2 => hnot ((HeightOneSpectrum.intValuation_le_pow_iff_mem v a (h + 1)).1 h2)
  have h0 : v.intValuation a ≠ 0 := fun h3 => hlt (by rw [h3]; exact zero_le)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, v.intValuation a = WithZero.exp n := ⟨_, (WithZero.exp_log h0).symm⟩
  rw [hn] at hle hlt ⊢
  rw [WithZero.exp_le_exp] at hle
  rw [WithZero.exp_le_exp] at hlt
  congr 1; push_cast at hlt; omega
end

section
variable (L : Fld) [NumberField L]

def rootSet (T : Finset (𝓞 L)) (d : ℕ) : Set Qb :=
  {z | z ^ d = 1 ∨ ∃ a ∈ T, z ^ d = (((a : 𝓞 L) : L) : Qb)}

theorem rootSet_finite₂ (T : Finset (𝓞 L)) {d : ℕ} (hd : 0 < d) : (rootSet L T d).Finite := by
  refine ((Polynomial.nthRoots d (1 : Qb)).toFinset.finite_toSet.union
    (T.biUnion fun a => (Polynomial.nthRoots d (((a : 𝓞 L) : L) : Qb)).toFinset).finite_toSet).subset ?_
  rintro z (hz | ⟨a, ha, hz⟩)
  · exact Or.inl (by simpa [Polynomial.mem_nthRoots hd] using hz)
  · exact Or.inr (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨a, ha, by simpa [Polynomial.mem_nthRoots hd] using hz⟩)

def kummerRootField (T : Finset (𝓞 L)) (d : ℕ) : Fld := IntermediateField.adjoin ℚ (rootSet L T d)

theorem finiteDimensional_kumS (T : Finset (𝓞 L)) {d : ℕ} (hd : 0 < d) : FiniteDimensional ℚ (kummerRootField L T d) := by
  have := (rootSet_finite₂ L T hd).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem mem_kumS_of_mem_rootSet (T : Finset (𝓞 L)) (d : ℕ) {z : Qb} (hz : z ∈ rootSet L T d) : z ∈ kummerRootField L T d :=
  IntermediateField.subset_adjoin ℚ _ hz

variable {L}

theorem pow_mod (P : Ideal Zb) [P.IsMaximal] {φ : G} (hφ : IsFrob L P φ) {l₂ : ℕ} (hl₂0 : 0 < l₂)
    (hdvd : l₂ ∣ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1) (a : 𝓞 L) (haP : a ∉ P.under (𝓞 L))
    (fix : ∀ α : Qb, α ^ l₂ = (((a : 𝓞 L) : L) : Qb) → φ α = α) : ∃ z : 𝓞 L, a - z ^ l₂ ∈ P.under (𝓞 L) := by
  have : Finite (𝓞 L ⧸ P.under (𝓞 L)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot L P)
  have hQ0 : 0 < Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := Nat.card_pos
  let uZ : Zb := algebraMap (𝓞 L) Zb a
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (uZ : Qb) hl₂0
  have hαi : IsIntegral ℤ α := IsIntegral.of_pow hl₂0 (hα ▸ RingOfIntegers.isIntegral_coe uZ)
  let y : Zb := ⟨α, hαi⟩
  have hy : y ^ l₂ = uZ := RingOfIntegers.ext (by push_cast; exact hα)
  have hfy : φ • y = y := RingOfIntegers.ext (fix α hα)
  have h1 : y - y ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) ∈ P := by simpa [hfy] using hφ.2 y
  have huZ : uZ ∉ P := fun h => haP (by rw [Ideal.under, Ideal.mem_comap]; exact h)
  have hyP : y ∉ P := fun h => huZ (hy ▸ P.pow_mem_of_mem h l₂ hl₂0)
  have h2 : y * (y ^ (Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1) - 1) ∈ P := by
    have : y * (y ^ (Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1) - 1) =
        -(y - y ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L))) := by
      rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hQ0]; ring
    rw [this]; exact P.neg_mem h1
  have h3 := ((inferInstance : P.IsPrime).mem_or_mem h2).resolve_left hyP
  refine WeightedShifting.PowerResidueAuxPrime.res_root (P.under (𝓞 L)) hdvd haP ?_
  rw [Ideal.under, Ideal.mem_comap, map_sub, map_pow, map_one]
  change uZ ^ ((Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1) / l₂) - 1 ∈ P
  rw [← hy, ← pow_mul, Nat.mul_div_cancel' hdvd]
  exact h3
end
open NumberField IsDedekindDomain CharactersWithLocalConditions
open AutomorphyLiftingStatement (Off cyc)
open scoped Classical Pointwise

theorem prime_eq {R : Type} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpI : (p : R) ∈ I) (hqI : (q : R) ∈ I) : p = q := by
  by_contra hne
  have hc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  obtain ⟨a, b, e⟩ := hc.map (Int.castRingHom R)
  apply hI
  rw [Ideal.eq_top_iff_one, ← e]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ hpI) (I.mul_mem_left _ hqI)

section
variable {L : Fld} [NumberField L]

theorem mem_factors (w : AdelicSymplecticBasics.Pl L) {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 L) ∈ w.asIdeal) :
    p ∈ (Ideal.absNorm w.asIdeal).primeFactors := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  obtain ⟨p', hp', hp'w⟩ := WeightedShifting.UnitRootsFiniteSet.prime_factor_mem w.asIdeal _ h0 (Ideal.absNorm_mem _)
  rwa [prime_eq w.asIdeal w.isPrime.ne_top hp (Nat.prime_of_mem_primeFactors hp') h hp'w]

theorem dec_all {N : Fld} (hN : Normal ℚ N) {P : Ideal Zb} (hP : P.IsMaximal) (hD : Dec P ≤ Gal N) {r : ℕ} (hr : r.Prime)
    (hrP : (r : Zb) ∈ P) : ∀ P' : Ideal Zb, P'.IsMaximal → (r : Zb) ∈ P' → Dec P' ≤ Gal N := by
  intro P' hP' hrP' x hx
  obtain ⟨g, rfl⟩ := AutomorphyLiftingStatement.same_bot hr hP hP' hrP hrP'
  have h1 : g⁻¹ * x * g ∈ Dec P := AutomorphyLiftingStatement.mem_Dec_smul.1 hx
  have h2 := SolubleTowers.FrobeniusMatching.normal_conj hN g (hD h1)
  simpa [mul_assoc] using h2

theorem off_all {B : Finset ℕ} {P : Ideal Zb} (hP : P.IsMaximal) (hO : Off B P) {r : ℕ} (hr : r.Prime)
    (hrP : (r : Zb) ∈ P) : ∀ P' : Ideal Zb, P'.IsMaximal → (r : Zb) ∈ P' → Off B P' := by
  intro P' hP' hrP'
  obtain ⟨g, rfl⟩ := AutomorphyLiftingStatement.same_bot hr hP hP' hrP hrP'
  exact TotallyRealModularity.PlaceOrbitRepresentatives₂.A.off_smul hO g

theorem place_eq_placeUnder (P : Ideal Zb) (hP : P.IsMaximal) : (UnitarySimilitudeShimura.FromSplitPrimes.pk L P hP).v = WeightedShifting.PlaceUnderConjugate.plU L P := by
  have := hP
  exact HeightOneSpectrum.ext ((UnitarySimilitudeShimura.FromSplitPrimes.pk L P hP).ov.symm.trans rfl)
end

section
variable {L : Fld} [NumberField L] [IsCMField L]

theorem choice (l : ℕ) [Fact l.Prime] (M E₀ : Fld) (S : Finset (AdelicSymplecticBasics.Pl L)) (N₀ m : ℕ) (hM : FiniteDimensional ℚ M)
    (hE : UnitarySimilitudeShimura.Base L E₀) : ∃ (l₂ : ℕ) (q₂ : AdelicSymplecticBasics.Pl L) (Q₂ : Ideal Zb) (r : ℕ),
    l₂.Prime ∧ (2 * m).choose m ≤ l₂ ∧ N₀ < l₂ ∧ l₂ ≠ l ∧ ¬ l₂ ∣ Fintype.card (ClassGroup (𝓞 L)) ∧
    l₂ ∣ Ideal.absNorm q₂.asIdeal - 1 ∧ (∀ u : (𝓞 L)ˣ, ∃ z : 𝓞 L, (u : 𝓞 L) - z ^ l₂ ∈ q₂.asIdeal) ∧
    (∀ v ∈ UnitaryTraceFormula.ovP L l, ∃ a z : 𝓞 L, (∀ w : AdelicSymplecticBasics.Pl L, w ≠ v → a ∉ w.asIdeal) ∧ a - z ^ l₂ ∈ q₂.asIdeal ∧
      Valued.v (algebraMap (𝓞 L) (v.adicCompletion L) a) = WithZero.exp (-(Fintype.card (ClassGroup (𝓞 L)) : ℤ))) ∧
    UnitaryLift.cP q₂ ≠ q₂ ∧ UnitarySimilitudeShimura.SplitE E₀ q₂ ∧ q₂ ∉ UnitaryTraceFormula.ovP L l ∧ TameTaylorWilesSystems.Ov q₂ Q₂ ∧ r.Prime ∧ (r : 𝓞 L) ∈ q₂.asIdeal ∧
    ∀ r' : ℕ, r'.Prime → (r' : 𝓞 L) ∈ q₂.asIdeal → r' ≠ l ∧ MiddleDegreeVanishing.SplitsCompletelyIn L r' ∧ (∀ w ∈ S, (r' : 𝓞 L) ∉ w.asIdeal) ∧
      ∀ P' : Ideal Zb, P'.IsMaximal → (r' : Zb) ∈ P' → Ine P' ≤ Gal L ⊓ Gal M ∧ Ine P' ≤ ⨅ n : ℕ, Gal (cyc (l ^ n)) := by
  set h := Fintype.card (ClassGroup (𝓞 L))
  obtain ⟨l₂, hl₂, hN, hl, hh⟩ := WeightedShifting.PowerResidueAuxPrime.exists_l2 (max N₀ ((2 * m).choose m)) l h Fintype.card_pos
  have hl₂0 : 0 < l₂ := hl₂.pos
  obtain ⟨U, hU⟩ := (Monoid.FG.fg_top : (⊤ : Submonoid (𝓞 L)ˣ).FG)
  choose av hav using (AuxiliaryPrimeChoice.gen_ex (L := L))
  set Tl : Finset (AdelicSymplecticBasics.Pl L) := (UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := L) (p := l)).toFinset
  set T : Finset (𝓞 L) := Finset.image (fun u : (𝓞 L)ˣ => (u : 𝓞 L)) U ∪ Finset.image av Tl
  obtain ⟨BM, hBM⟩ := SolubleTowers.FrobeniusMatching.unram M hM
  set B : Finset ℕ := BM ∪ {l, l₂} ∪ S.biUnion (fun w => (Ideal.absNorm w.asIdeal).primeFactors)
  have := AuxiliaryPrimeChoice.finiteDimensional_kumS L T hl₂0
  set K0 : Fld := L ⊔ AuxiliaryPrimeChoice.kummerRootField L T l₂
  have fdK0 : FiniteDimensional ℚ K0 := inferInstance
  obtain ⟨N, hKN, fdN, nN⟩ := SolubleTowers.FrobeniusMatching.exists_finite_normal_extension_ge K0 fdK0
  obtain ⟨P, hPm, hOff, hDec, -, -⟩ := TotallyRealModularity.chebotarevDegreeOne_holds N N le_rfl fdN 1 (one_mem _) B
  have := hPm
  have hDL : Dec P ≤ Gal L := hDec.trans (Gal_anti (le_sup_left.trans hKN))
  have hDk : Dec P ≤ Gal (AuxiliaryPrimeChoice.kummerRootField L T l₂) := hDec.trans (Gal_anti (le_sup_right.trans hKN))
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  have hφD : φ ∈ Dec P := BaseChangeAndInduction.Ch.frob_dec hφ
  have fix : ∀ z ∈ AuxiliaryPrimeChoice.rootSet L T l₂, φ z = z := fun z hz =>
    mem_Gal.1 (hDk hφD) z (AuxiliaryPrimeChoice.mem_kumS_of_mem_rootSet L T l₂ hz)
  have : Finite (𝓞 L ⧸ P.under (𝓞 L)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot L P)
  have hQ0 : 0 < Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := Nat.card_pos
  have hl₂P : (l₂ : Zb) ∉ P := hOff l₂ (by simp [B]) hl₂
  have hlP : (l : Zb) ∉ P := hOff l (by simp [B]) (Fact.out)
  have hNZ : NeZero (l₂ : Qb) := ⟨by exact_mod_cast hl₂.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l₂ Qb)
    (Polynomial.degree_cyclotomic_pos l₂ Qb hl₂0).ne'
  have hprim : IsPrimitiveRoot ζ l₂ := Polynomial.isRoot_cyclotomic_iff.1 hζ
  have hζ1 : ζ ^ l₂ = 1 := hprim.pow_eq_one
  have e1 : φ ζ = ζ ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := TotallyRealModularity.CyclotomicInertiaAction.apply_rootOfUnity_eq_pow₂ hl₂P hφ.2 hζ1
  have e2 : φ ζ = ζ := fix ζ (Or.inl hζ1)
  have hdvd : l₂ ∣ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) - 1 :=
    WeightedShifting.PowerResidueAuxPrime.dvd_of_fix hprim hl₂0 hQ0 (e1.symm.trans e2)
  have pm : ∀ a ∈ T, a ∉ P.under (𝓞 L) → ∃ z : 𝓞 L, a - z ^ l₂ ∈ P.under (𝓞 L) := fun a ha haP =>
    AuxiliaryPrimeChoice.pow_mod P hφ hl₂0 hdvd a haP fun α hα => fix α (Or.inr ⟨a, ha, hα⟩)
  set q₂ := WeightedShifting.PlaceUnderConjugate.plU L P
  have hq₂ : q₂.asIdeal = P.under (𝓞 L) := rfl
  have hqov : q₂ ∉ UnitaryTraceFormula.ovP L l := fun h' => hlP ((nat_mem_under L P l).1 h')
  have hunits := WeightedShifting.UnitRootsFiniteSet.all_units L (P.under (𝓞 L)) l₂ U hU fun u hu =>
    pm u (Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hu, rfl⟩)) fun h' =>
      (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ h' u.isUnit)
  have hgen : ∀ v ∈ UnitaryTraceFormula.ovP L l, ∃ a z : 𝓞 L, (∀ w : AdelicSymplecticBasics.Pl L, w ≠ v → a ∉ w.asIdeal) ∧ a - z ^ l₂ ∈ q₂.asIdeal ∧
      Valued.v (algebraMap (𝓞 L) (v.adicCompletion L) a) = WithZero.exp (-(h : ℤ)) := by
    intro v hv
    have hqv : q₂ ≠ v := fun e => hqov (e ▸ hv)
    have haq : av v ∉ P.under (𝓞 L) := AuxiliaryPrimeChoice.gen_not_mem (hav v) hqv
    obtain ⟨z, hz⟩ := pm (av v) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨v,
      (UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := L) (p := l)).mem_toFinset.2 hv, rfl⟩)) haq
    exact ⟨av v, z, fun w hw => AuxiliaryPrimeChoice.gen_not_mem (hav v) hw, hz, AuxiliaryPrimeChoice.gen_val (hav v)⟩
  have h0 : Ideal.absNorm q₂.asIdeal ≠ 0 := fun e => q₂.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  obtain ⟨r, hrf, hrq⟩ := WeightedShifting.UnitRootsFiniteSet.prime_factor_mem q₂.asIdeal _ h0 (Ideal.absNorm_mem _)
  have hr := Nat.prime_of_mem_primeFactors hrf
  have hsplit : UnitarySimilitudeShimura.SplitE E₀ q₂ := by
    have := UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec hE.iq hE.le hPm (hDec.trans (Gal_anti (hE.le.trans (le_sup_left.trans hKN))))
    rwa [place_eq_placeUnder] at this
  refine ⟨l₂, q₂, P, r, hl₂, ((le_max_right _ _).trans_lt hN).le, (le_max_left _ _).trans_lt hN, hl, hh, ?_,
    hunits, hgen, WeightedShifting.PlaceUnderConjugate.conjPlace_ne_of_decomposition_le L P hDL, hsplit, hqov, ⟨hPm, rfl⟩, hr, hrq, ?_⟩
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hdvd
  intro r' hr' hr'q
  have hr'P : (r' : Zb) ∈ P := (nat_mem_under L P r').1 hr'q
  have hnB : r' ∉ B := fun hb => hOff r' hb hr' hr'P
  have hD : ∀ P' : Ideal Zb, P'.IsMaximal → (r' : Zb) ∈ P' → Dec P' ≤ Gal L := fun P' h1 h2 =>
    (dec_all nN hPm hDec hr' hr'P P' h1 h2).trans (Gal_anti (le_sup_left.trans hKN))
  refine ⟨fun e => hnB (by simp [B, e]), MiddleDegreeVanishing.PlacesUpToConjugation.splitC hr' hD, fun w hw hrw => hnB (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨w, hw, mem_factors w hr' hrw⟩)), fun P' hP' hrP' => ⟨le_inf
    ((Ideal.inertia_le_stabilizer P').trans (hD P' hP' hrP'))
    (hBM P' hP' fun p hp => off_all hPm hOff hr' hr'P P' hP' hrP' p (by simp [B, hp])), le_iInf fun n => ?_⟩⟩
  have := hP'.isPrime
  refine TotallyRealModularity.CyclotomicInertiaAction.inertia_le_gal_cyclotomic₂ ?_
  push_cast
  exact fun h' => off_all hPm hOff hr' hr'P P' hP' hrP' l (by simp [B]) Fact.out (hP'.isPrime.mem_of_pow_mem n h')
end
end AuxiliaryPrimeChoice
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace LocalThetaCharacter
open NumberField IsDedekindDomain CharactersWithLocalConditions
open AutomorphyLiftingStatement (Ol)
open scoped Classical

theorem thetaV : Classicality.T.ThetaV := by
  intro l _ L _ _ m S N₀ M E₀ cx hN₀ hM hE₀ hB hcx
  obtain ⟨l₂, q₂, Q₂, r, hl₂, hC, hN, hl, hh, hdvd, hunits, hgen, hcq, hsplit, hqov, hQ, hr, hrq, he⟩ :=
    AuxiliaryPrimeChoice.choice l M E₀ S N₀ m hM hB
  obtain ⟨η, ψ, hψ, hU, y₀, hy₀1, hy₀⟩ := RayClassCharacterExistence.charEx L l q₂ l₂ hl₂ hh hdvd hunits
  have hcop : Nat.Coprime (Fintype.card (ClassGroup (𝓞 L))) l₂ :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl₂).2 hh)
  have hlt : ∀ v ∈ UnitaryTraceFormula.ovP L l, ∀ y : (v.adicCompletion L)ˣ, ψ (RayClassCharacterExistence.locU η v y) = 1 := fun v hv y => by
    obtain ⟨a, z, ha, hz, hval⟩ := hgen v hv
    exact RayClassCharacterExistence.all_of η ψ hψ hU hl₂.pos (fun e => hqov (e ▸ hv)) a z ha hz _ hval hcop y
  have : NeZero (l₂ ^ 2) := ⟨pow_ne_zero 2 hl₂.ne_zero⟩
  obtain ⟨θ, hH, hSm, hN', hA, hψθ⟩ := RootOfUnityCharacterOnto.theta (L := L) η ψ
  have hord : ∀ g ∈ Gal L, θ g ^ l₂ = 1 := fun g _ => by
    obtain ⟨a, ha⟩ := hψθ g; rw [ha]; exact hψ a
  have hun : ∀ (w : AdelicSymplecticBasics.Pl L) P, w ≠ q₂ → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1 :=
    fun w P hw hO g hg => RootOfUnityCharacterOnto.unramified η ψ θ hU hA hw hO hg
  obtain ⟨τ, hτ, hτ1⟩ := RootOfUnityCharacterOnto.ramified η ψ θ hA hQ y₀ hy₀1 hy₀
  have hI : ∀ P : Ideal Zb, TameTaylorWilesSystems.Ov q₂ P ∨ TameTaylorWilesSystems.Ov (UnitaryLift.cP q₂) P → Ine P ≤ Gal M ⊓ ⨅ n : ℕ, Gal (AutomorphyLiftingStatement.cyc (l ^ n)) := by
    intro P hP
    have hm : P.IsMaximal := hP.elim (·.1) (·.1)
    have hrP : (r : Zb) ∈ P := by
      rcases hP with ⟨-, e⟩ | ⟨-, e⟩
      · rw [← nat_mem_under L P r, e]; exact hrq
      · rw [← nat_mem_under L P r, e, UnitaryLift.cP, UnitarySimilitudeShimura.E.nat_mem_cPl]; exact hrq
    obtain ⟨h1, h2⟩ := (he r hr hrq).2.2.2 P hm hrP
    exact le_inf (h1.trans inf_le_right) h2
  refine ⟨⟨l₂, q₂, Q₂, θ, DeterminantCharacterLevel.thetaA η ψ m⟩, ⟨⟨hl₂, hC, hl, ?_⟩, ⟨hcq, hQ, hsplit, fun r' hr' hr'q => ?_⟩,
    ⟨hH, hSm, hord⟩, hun, ⟨τ, hτ, hτ1⟩, ?_, ?_, DeterminantCharacterLevel.thetaA_rational η ψ, fun g hg => DeterminantCharacterLevel.thetaA_eq_one_of_mem_level η ψ hU hlt hqov g hg, ?_⟩⟩
  · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl₂).2 fun d => absurd (Nat.le_of_dvd hN₀ d) (by omega))
  · obtain ⟨a1, a2, a3, a4⟩ := he r' hr' hr'q
    exact ⟨a1, a2, a3, fun P hP hrP => (a4 P hP hrP).1⟩
  · intro P hP hlP g hg
    obtain ⟨w, hO⟩ := WeightedShifting.CyclotomicUnramifiedProof.ovW L P hP
    have hw : w ∈ UnitaryTraceFormula.ovP L l := by
      show (l : 𝓞 L) ∈ w.asIdeal
      rw [← hO.2, nat_mem_under]; exact hlP
    exact RootOfUnityCharacterOnto.dec_triv η ψ θ hN' hA hO (hlt w hw) g hg
  · exact RootOfUnityCharacterOnto.onto θ hH hl₂ hord hQ (fun P hP g hg => hun _ P hcq hP g hg) M hI hτ hτ1 cx hcx
  · intro w φ g k hw hφ hk
    obtain ⟨P, hO, hF⟩ := hφ
    exact DeterminantCharacterLevel.thetaA_local_eq_frobenius_pow η ψ hU hw (θ φ⁻¹) (fun y hy => RootOfUnityCharacterOnto.frob η ψ θ hU hA hw hO hF y hy) g k hk
end LocalThetaCharacter
end NonPolarizableAndCovers

theorem Classicality.thetaV_holds : Classicality.T.ThetaV := NonPolarizableAndCovers.LocalThetaCharacter.thetaV
end
end
