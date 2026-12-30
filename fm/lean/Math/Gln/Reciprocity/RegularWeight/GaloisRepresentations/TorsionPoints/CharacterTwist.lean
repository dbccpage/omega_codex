import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistedSatakeEvaluation
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}
def evG (m : ℕ) (S' : Finset (Pl L)) (f : Pl L → ℕ → Bool → Ql l) : HeckeRingGLAwayS l m S' →ₐ[Ol l] Ql l :=
  aeval fun x => f x.1.1 x.2.1 x.2.2

theorem eval_heckeVariable (S' : Finset (Pl L)) (f : Pl L → ℕ → Bool → Ql l) (w : Pl L) (i : ℕ) (b : Bool) :
    evG m S' f (tv l m S' w i b) = if i = 0 then 1 else if w ∉ S' ∧ cP w ≠ w ∧ i ≤ m then f w i b else 0 := by
  unfold tv
  split_ifs <;> simp_all [evG]

theorem evG_tv_eq_evG_empty (S' : Finset (Pl L)) (w : Pl L) (hw : w ∉ S') (f : Pl L → ℕ → Bool → Ql l) (i : ℕ) (b : Bool) :
    evG m S' f (tv l m S' w i b) = evG m ∅ f (tv l m ∅ w i b) := by
  rw [eval_heckeVariable, eval_heckeVariable]; simp [hw]

def fj (f : Pl L → ℕ → Bool → Ql l) (j : ℤ) : Pl L → ℕ → Bool → Ql l := fun w i b =>
  algebraMap (Ol l) (Ql l) (((qu l w : (Ol l)ˣ) ^ (if b then j * (i : ℤ) else -(j * (i : ℤ))) : (Ol l)ˣ) : Ol l) * f w i b

theorem evG_tw (S' : Finset (Pl L)) (f : Pl L → ℕ → Bool → Ql l) (j : ℤ) (t : HeckeRingGLAwayS l m S') :
    evG m S' f (tw l m S' j t) = evG m S' (fj f j) t := by
  have h : (evG m S' f).comp (tw l m S' j) = evG m S' (fj f j) := by
    apply MvPolynomial.algHom_ext; intro x; simp [evG, tw, fj]
  exact AlgHom.congr_fun h t

theorem evG_satU_tu_eq_evG_empty (S' : Finset (Pl L)) (f : Pl L → ℕ → Bool → Ql l) (j : ℤ) (w : Pl L) (hw : w ∉ S') (hc : cP w ∉ S')
    (i : ℕ) : evG m S' f (siegelSatake l m S' j (tu l (2 * m) S' w i)) = evG m ∅ f (siegelSatake l m ∅ j (tu l (2 * m) ∅ w i)) := by
  unfold tu
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h : cP w ≠ w ∧ i ≤ 2 * m
  · rw [if_neg h0, if_neg h0, dif_pos ⟨hw, h⟩, dif_pos ⟨Finset.notMem_empty w, h⟩]
    simp only [siegelSatake, AlgHom.comp_apply, aeval_X, evG_tw, map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp only [map_mul, map_pow, evG_tv_eq_evG_empty S' w hw, evG_tv_eq_evG_empty S' (cP w) hc]; simp [evG]
    · simp
  · have h' : ¬ (w ∉ S' ∧ cP w ≠ w ∧ i ≤ 2 * m) := fun h'' => h h''.2
    have h'' : ¬ (w ∉ (∅ : Finset (Pl L)) ∧ cP w ≠ w ∧ i ≤ 2 * m) := fun h'' => h h''.2
    rw [if_neg h0, if_neg h0, dif_neg h', dif_neg h'']
    simp
end TwistedSatakeEvaluation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericElementFinitePlaces
open TwistedSatakeEvaluation
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem finite_over (ℓ : ℕ) (hℓ : ℓ.Prime) : {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(ℓ : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  simp only [Set.mem_setOf_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw

theorem mem_cPl' (w : Pl L) (x : 𝓞 L) :
    x ∈ (cP w).asIdeal ↔ IsCMField.ringOfIntegersComplexConj L x ∈ w.asIdeal := Iff.rfl

theorem natCast_mem_conjPlace_iff₃ (w : Pl L) (p : ℕ) : (p : 𝓞 L) ∈ (cP w).asIdeal ↔ (p : 𝓞 L) ∈ w.asIdeal := by
  rw [mem_cPl', map_natCast]

theorem alg_finprod {A B : Type} [CommRing A] [CommRing B] [Algebra (Ol l) A] [Algebra (Ol l) B] (φ : A →ₐ[Ol l] B)
    (g : Pl L → A) (s : Set (Pl L)) (hs : s.Finite) : φ (∏ᶠ w ∈ s, g w) = ∏ᶠ w ∈ s, φ (g w) :=
  MonoidHom.map_finprod_mem g φ.toRingHom.toMonoidHom hs

theorem map_genN₄ {T T' : Type} [CommRing T] [CommRing T'] (h : T →+* T') (N ℓ : ℕ) (t : ℕ → T) :
    h (heckeResultantGenericElement N ℓ t) = heckeResultantGenericElement N ℓ (fun i => h (t i)) := by
  unfold heckeResultantGenericElement
  rw [map_mul, map_prod]
  congr 1
  · simp
  · rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _

theorem gen_eq (S' : Finset (Pl L)) (f : Pl L → ℕ → Bool → Ql l) (j : ℤ) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hS : ∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal) :
    evG m S' f (siegelSatake l m S' j (gen l (2 * m) S' ℓ)) = evG m ∅ f (siegelSatake l m ∅ j (gen l (2 * m) ∅ ℓ)) := by
  have hfin := finite_over (L := L) ℓ hℓ
  unfold gen
  rw [alg_finprod (siegelSatake l m S' j) _ _ hfin, alg_finprod (evG m S' f) _ _ hfin,
    alg_finprod (siegelSatake l m ∅ j) _ _ hfin, alg_finprod (evG m ∅ f) _ _ hfin]
  refine finprod_mem_congr rfl fun w hw => ?_
  have hw' : (ℓ : 𝓞 L) ∈ w.asIdeal := hw
  have e1 := map_genN₄ ((evG m S' f).toRingHom.comp (siegelSatake l m S' j).toRingHom) (2 * m) ℓ (tu l (2 * m) S' w)
  have e2 := map_genN₄ ((evG m ∅ f).toRingHom.comp (siegelSatake l m ∅ j).toRingHom) (2 * m) ℓ (tu l (2 * m) ∅ w)
  refine e1.trans (Eq.trans ?_ e2.symm)
  congr 1
  funext i
  exact evG_satU_tu_eq_evG_empty S' f j w (fun h => hS w h hw') (fun h => hS _ h ((natCast_mem_conjPlace_iff₃ w ℓ).2 hw')) i
end GenericElementFinitePlaces
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericResultantEquality
open TwistedSatakeEvaluation GenericElementFinitePlaces
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem comp_eq (S' : Finset (Pl L)) (u : Pl L) (hu : u ∉ S') (f : Pl L → ℕ → Bool → Ql l) (b : Bool) :
    ((evG m S' f).toRingHom ∘ fun i => tv l m S' u i b) = ((evG m ∅ f).toRingHom ∘ fun i => tv l m ∅ u i b) :=
  funext fun i => evG_tv_eq_evG_empty S' u hu f i b

theorem res_eq (S' : Finset (Pl L)) (f : Pl L → ℕ → Bool → Ql l) (c : Ol l) (ℓ : ℕ) (w : Pl L) (hw : w ∉ S')
    (hc : cP w ∉ S') :
    evG m S' f (Polynomial.resultant (UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m S' w i true)
      ((UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m S' (cP w) i false).comp (Polynomial.C (C c) * Polynomial.X)) m m) =
    evG m ∅ f (Polynomial.resultant (UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m ∅ w i true)
      ((UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m ∅ (cP w) i false).comp (Polynomial.C (C c) * Polynomial.X)) m m) := by
  have e1 := (Polynomial.resultant_map_map (evG m S' f).toRingHom (f := UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m S' w i true)
    (g := (UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m S' (cP w) i false).comp (Polynomial.C (C c) * Polynomial.X)) (m := m) (n := m)).symm
  have e2 := (Polynomial.resultant_map_map (evG m ∅ f).toRingHom (f := UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m ∅ w i true)
    (g := (UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m ∅ (cP w) i false).comp (Polynomial.C (C c) * Polynomial.X)) (m := m) (n := m)).symm
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [Polynomial.map_comp, Polynomial.map_comp, UnitarySimilitudeShimura.CC.hpoly_map, UnitarySimilitudeShimura.CC.hpoly_map, UnitarySimilitudeShimura.CC.hpoly_map, UnitarySimilitudeShimura.CC.hpoly_map,
    Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, Polynomial.map_X]
  have h1 := comp_eq (m := m) S' w hw f true
  have h2 := comp_eq (m := m) S' (cP w) hc f false
  have h3 : (evG m S' f).toRingHom (C c : HeckeRingGLAwayS l m S') = (evG m ∅ f).toRingHom (C c : HeckeRingGLAwayS l m ∅) := by
    show evG m S' f (C c : HeckeRingGLAwayS l m S') = evG m ∅ f (C c : HeckeRingGLAwayS l m ∅)
    simp only [evG, aeval_C]
  rw [h1, h2, h3]

theorem evG_res0_eq_evG_empty (S' : Finset (Pl L)) (f : Pl L → ℕ → Bool → Ql l) (j : ℤ) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hS : ∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal) : evG m S' f (twistedBlockResultant l m S' j ℓ) = evG m ∅ f (twistedBlockResultant l m ∅ j ℓ) := by
  have hfin := finite_over (L := L) ℓ hℓ
  unfold twistedBlockResultant
  rw [alg_finprod (evG m S' f) _ _ hfin, alg_finprod (evG m ∅ f) _ _ hfin]
  refine finprod_mem_congr rfl fun w hw => ?_
  have hw' : (ℓ : 𝓞 L) ∈ w.asIdeal := hw
  exact res_eq S' f _ ℓ w (fun h => hS w h hw') (fun h => hS _ h ((natCast_mem_conjPlace_iff₃ w ℓ).2 hw'))

theorem evG_gJ_eq_evG_gJ_empty (S' : Finset (Pl L)) (f : Pl L → ℕ → Bool → Ql l) (j : ℤ) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hS : ∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal) : evG m S' f (twistedSatakeGeneric l m S' j ℓ) = evG m ∅ f (twistedSatakeGeneric l m ∅ j ℓ) := by
  unfold twistedSatakeGeneric
  rw [map_mul, map_mul, map_natCast, map_natCast, gen_eq S' f j ℓ hℓ hS]

theorem gr_eq (S' : Finset (Pl L)) (f : Pl L → ℕ → Bool → Ql l) (j : ℤ) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hS : ∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal) :
    evG m S' f (twistedSatakeGeneric l m S' j ℓ * twistedBlockResultant l m S' j ℓ) = evG m ∅ f (twistedSatakeGeneric l m ∅ j ℓ * twistedBlockResultant l m ∅ j ℓ) := by
  rw [map_mul, map_mul, evG_gJ_eq_evG_gJ_empty S' f j ℓ hℓ hS, evG_res0_eq_evG_empty S' f j ℓ hℓ hS]
end GenericResultantEquality
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistedRepresentationBox

def twR {l n : ℕ} [Fact l.Prime] (χ : G → (Ol l)ˣ) (e : ℤ) (r : Rep n (Ol l)) : Rep n (Ol l) :=
  fun g => Units.map (Matrix.scalar (Fin n) : Ol l →+* Matrix (Fin n) (Fin n) (Ol l)).toMonoidHom (χ g ^ e) * r g

theorem twist_rep_val {l n : ℕ} [Fact l.Prime] (χ : G → (Ol l)ˣ) (e : ℤ) (r : Rep n (Ol l)) (g : G) :
    (twR χ e r g).val = ((χ g ^ e : (Ol l)ˣ) : Ol l) • (r g).val := by
  rw [twR, Units.val_mul, Units.coe_map]
  change Matrix.scalar (Fin n) _ * _ = _
  rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem gen_twist_rep_val {l n : ℕ} [Fact l.Prime] (χ : G → (Ol l)ˣ) (e : ℤ) (r : Rep n (Ol l)) (g : G) :
    (AutomorphyLiftingStatement.gen (twR χ e r) g).val = (((χ g ^ e : (Ol l)ˣ) : Ol l) : Ql l) • (AutomorphyLiftingStatement.gen r g).val := by
  ext i j
  simp [AutomorphyLiftingStatement.gen, twist_rep_val]

theorem zsmul_eq {l : ℕ} [Fact l.Prime] {a b : Type} (c : ℤ_[l]) (M : Matrix a b (Ql l)) : c • M = (c : Ql l) • M := by
  rw [← algebraMap_smul (Ql l) c M]
  rfl

theorem coe_unit_zpow_Ql {l : ℕ} [Fact l.Prime] (u : (Ol l)ˣ) (e : ℤ) :
    (((u ^ e : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l) ^ e := by
  have h := map_zpow (Units.map (algebraMap (Ol l) (Ql l) : Ol l →* Ql l)) u e
  have h2 := congrArg Units.val h
  rw [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at h2
  exact h2

theorem isRep_twist_of_character {l n : ℕ} [Fact l.Prime] (H : Subgroup G) (χ : G → (Ol l)ˣ) (e : ℤ) (r : Rep n (Ol l))
    (hχ : ∀ g ∈ H, ∀ h ∈ H, χ (g * h) = χ g * χ h) (hc : Continuous (fun g => ((χ g : Ol l) : Ql l)))
    (hr : IsRep H r) : IsRep H (twR χ e r) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, twist_rep_val, twist_rep_val, twist_rep_val, hχ a ha b hb, hr.1 a ha b hb, mul_zpow, Units.val_mul,
      Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · have h0 : Continuous (fun g => ((χ g : Ol l) : Ql l) ^ e) :=
      hc.zpow₀ e (fun g => Or.inl (by
        intro h
        have hu := (Units.map (algebraMap (Ol l) (Ql l) : Ol l →* Ql l) (χ g)).ne_zero
        exact hu h))
    have h1 : ContinuousOn (fun g => (((χ g ^ e : (Ol l)ˣ) : Ol l) : Ql l)) H := by
      simp only [coe_unit_zpow_Ql]
      exact h0.continuousOn
    have h2 := h1.smul hr.2
    refine h2.congr (fun g _ => ?_)
    exact gen_twist_rep_val χ e r g

theorem torsionBoxOf_of_twistedTorsionCondition {m l : ℕ} [Fact l.Prime] (C : FramedDeformation.LocalRepCondition l (2 * m)) (Bx : ∀ n, Fld → Ideal Zb → Rep n (Ol l) → Prop)
    (χ' : G → (Ol l)ˣ) (e : ℤ) (F : Fld) (P : Ideal Zb) (E' : Cf l) (K : ℕ) (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K))
    (hχ : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ h ∈ AutomorphyLiftingStatement.loc F P, χ' (g * h) = χ' g * χ' h) (hc : Continuous (fun g => ((χ' g : Ol l) : Ql l)))
    (hC : ∀ r : Rep (2 * m) (Ol l), C F P r → IsRep (AutomorphyLiftingStatement.loc F P) r)
    (hB : ∀ r : Rep (2 * m) (Ol l), C F P r → ∀ σ : Rep (2 * m) (Ol l), IsRep (AutomorphyLiftingStatement.loc F P) σ →
      (∀ g ∈ AutomorphyLiftingStatement.loc F P, (AutomorphyLiftingStatement.gen σ g).val = (((χ' g ^ e : (Ol l)ˣ) : Ol l) : Ql l) • (AutomorphyLiftingStatement.gen r g).val) → Bx (2 * m) F P σ)
    (ht : twistedTorsionCondition C χ' e F P E' K ρ) : torsionBoxOf m Bx F P E' K ρ := by
  obtain ⟨κ, hκ, σ, D, hD, hcl, hCσ, hrel⟩ := ht
  refine ⟨κ, hκ, fun _ => 2 * m, fun j => twR χ' e (σ j), D, hD, hcl,
    fun j => hB (σ j) (hCσ j) _ (isRep_twist_of_character _ χ' e (σ j) hχ hc (hC _ (hCσ j))) (fun g _ => gen_twist_rep_val χ' e (σ j) g), ?_⟩
  intro c hcD hz ρ' hρ'
  have h := hrel c hcD (fun j => by
    have hj := hz j
    simp only [gen_twist_rep_val, zsmul_eq] at hj
    exact hj) ρ' hρ'
  simp only [zsmul_eq]
  exact h

end TwistedRepresentationBox
end WeightedShifting
end
end
