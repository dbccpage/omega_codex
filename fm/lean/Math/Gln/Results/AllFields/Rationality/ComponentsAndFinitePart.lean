import Gln.Results.AllFields.Rationality.Steps
import Gln.Results.AllFields.Rationality.IdentityConjugation
import Gln.Reciprocity.LocalLanglands.Conjugates.ChosenObjects

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter

namespace SectionsAndComplements.Close.RationalityOfParameters
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp IsAutC IsIsomorphicRep FiniteAdelicGLAwayFrom)
open AutomorphicTensorProduct (CF Isob Pl rank satI SphI cf)
open MainClauses.ArithmeticGeometry (normTwist IsLAlgebraic)
open LocalLanglandsCorrespondence.Top (localLanglands_supercuspidal)
open LocalLanglandsTheory (finiteParameter)
open SymmetricPowerDeduction.Loc GhChoicesIso

namespace GhChoices

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {A : Isob F} {n : ℕ} {v : Pl F} {σ : Rp (GLv (Fin n) v)}

theorem rank_pos (h : A ≠ 0) : 0 < rank A := by
  obtain ⟨π, m⟩ := Multiset.exists_mem_of_ne_zero h
  exact π.2.trans_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem CF.rk m))

theorem dim (A : Isob F) (v) : parameterDim (finiteParameter (ptV F v) A) = rank A := by
  rw [parameterDim, finiteParameter, Multiset.map_bind, Multiset.sum_bind]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => (LocalCoefficients.Det.parOps localLanglands_supercuspidal _ (ptV F v) π.f).2.2.2.2.1)

theorem recF_twist (A : Isob F) (v) (y : ℝ) : finiteParameter (ptV F v) (A.map (normTwist y)) = shift (l := WeilDeligneTheory.locOf (ptV F v)) y (finiteParameter (ptV F v) A) :=
  (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => (LocalCoefficients.Det.parOps localLanglands_supercuspidal π.rk (ptV F v) π.f).2.2.1 y) (Multiset.map_bind ..).symm)

theorem recF_lTwist (A : Isob F) (v) : finiteParameter (ptV F v) (lTwist A) = shift (l := WeilDeligneTheory.locOf (ptV F v)) ((1 - (rank A : ℝ)) / 2) (finiteParameter (ptV F v) A) := by
  rw [lTwist, show (1 - (rank A : ℂ)) / 2 = ((1 - (rank A : ℝ)) / 2 : ℝ) by push_cast; rfl]
  exact recF_twist A v _

theorem exists_component (A : Isob F) (v) : ∃ σ : Rp (GLv (Fin (rank A)) v), IsComponent A v σ :=
  ((LocalCoefficients.recs localLanglands_supercuspidal).1 (ptV F v)).surj _ _ ((dim A v).trans (Fintype.card_fin _).symm)

theorem component_iff (h : IsComponent A v σ) (σ') : IsComponent A v σ' ↔ IsIsomorphicRep σ σ' :=
  ⟨fun k => ((LocalCoefficients.recs localLanglands_supercuspidal).1 (ptV F v)).inj _ _ _ h.1 k.1 (h.2.trans k.2.symm),
    fun e => ⟨good_iso (x := ptV F v) e h.1, (LocalCoefficients.Det.rec_iso localLanglands_supercuspidal (x := ptV F v) h.1 e).symm.trans h.2⟩⟩

theorem sph_iff (A : Isob F) (v) : SphI A v ↔ Unr (finiteParameter (ptV F v) A) := by
  have u (π : CF F) := (LocalCoefficients.Det.parOps localLanglands_supercuspidal π.rk (ptV F v) π.f).2.2.2.2.2.1
  refine ⟨fun s a m => ?_, fun s π m => (u π).2 fun a k => s a (Multiset.mem_bind.2 ⟨π, m, k⟩)⟩
  obtain ⟨π, mπ, m⟩ := Multiset.mem_bind.1 m
  exact (u π).1 (s π mπ) a m

theorem sph_ae (A : Isob F) : ∀ᶠ v in cofinite, SphI A v :=
  (eventually_all_finite (I := {π | π ∈ A}) (Multiset.finite_toSet A)).2 fun π _ => (LocalHarmonicAnalysis.flathAll _ _ π.f).unr.mono fun w j => j _ (LocalCoefficients.locF_holds _ _ π.f w).1

theorem component_sph (h : IsComponent A v σ) : σ.Sph ↔ SphI A v :=
  ((LocalCoefficients.Det.locP localLanglands_supercuspidal).cas (ptV F v) _ σ h.1).trans (by rw [h.2, sph_iff])

theorem hecke_ex (g : σ.Good) (s : σ.Sph) : ∃ α, AutomorphicRepresentationsGL.HeckeM σ α :=
  let ⟨_, h, _⟩ := AutomorphicRepresentationsGL.Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP localLanglands_supercuspidal) (x := ptV F v) g s; ⟨_, h⟩

theorem hecke_sat (g : σ.Good) {α} (h : AutomorphicRepresentationsGL.HeckeM σ α) : sat (AutomorphicRepresentationsGL.rec' (ptV F v) (Fin n) σ) = AutomorphicRepresentationsGL.ms α :=
  (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP localLanglands_supercuspidal) (x := ptV F v) g h).2

theorem sat_eq (g : σ.Good) {α} (h : AutomorphicRepresentationsGL.HeckeM σ α) : AutomorphicTensorProduct.sat σ = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨β, b, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM σ α ∧ t = AutomorphicRepresentationsGL.ms α) ⟨_, α, h, rfl⟩
  exact e.trans ((hecke_sat g b).symm.trans (hecke_sat g h))

theorem sat_recF (s : SphI A v) : sat (finiteParameter (ptV F v) A) = satI A v := by
  rw [sat, finiteParameter, Multiset.map_bind]
  refine Multiset.bind_congr fun π m => ?_
  have g := (LocalCoefficients.locF_holds _ _ π.f v).1.1
  obtain ⟨α, a⟩ := hecke_ex g (s π m)
  exact (hecke_sat g a).trans (sat_eq g a).symm

theorem finitePart_iff (p : St_product) (pos : 0 < n) {σ : ∀ v : Pl F, Rp (GLv (Fin n) v)} {ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ n)} (h : ∀ v, IsComponent A v (σ v))
    (f : Factors ρ σ) (ρ') : IsFinitePart A ρ' ↔ IsIsomorphicRep ρ ρ' := by
  have q := (p F n σ ρ pos (fun v => (h v).1) ((sph_ae A).mono fun v => (component_sph (h v)).2) f).1 (.refl ℂ)
  exact ⟨fun ⟨σ', h', f'⟩ => aut_refl_iff.1 ((q σ' ρ' fun v => aut_refl_iff.2 ((component_iff (h v) _).1 (h' v))).1 f'),
    fun e => ⟨σ, h, (q σ ρ' fun _ => aut_refl_iff.2 AutomorphicRepresentationsGL.Lc.RIso.refl).2 (aut_refl_iff.2 e)⟩⟩

theorem rank_twist (A : Isob F) (z : ℂ) : rank (A.map (normTwist z)) = rank A := congrArg Multiset.sum (Multiset.map_map ..)

theorem twist_twist (A : Isob F) {a b : ℂ} (h : a + b = 0) : (A.map (normTwist a)).map (normTwist b) = A := by
  refine (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun π _ => ?_).trans (Multiset.map_id' A))
  exact congrArg (cf · π.2) ((BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add π.f a b).trans (by rw [h, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]))

theorem transport {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] {ρ ρ' : Rp H} (e : IsIsomorphicRep ρ ρ') {P : X → Prop} {t : H → X → X}
    (h : ∃ j : ρ.Y →ₗ[ℂ] X, j ≠ 0 ∧ (∀ y, P (j y)) ∧ ∀ g y, j (ρ.π g y) = t g (j y)) :
    ∃ j : ρ'.Y →ₗ[ℂ] X, j ≠ 0 ∧ (∀ y, P (j y)) ∧ ∀ g y, j (ρ'.π g y) = t g (j y) := by
  obtain ⟨e, he⟩ := AutomorphicRepresentationsGL.Lc.RIso.symm e
  obtain ⟨j, a, b, c⟩ := h
  refine ⟨j ∘ₗ e.toLinearMap, fun k => a (LinearMap.ext fun y => ?_), fun _ => b _, fun g y => (congrArg j (he g y)).trans (c g _)⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  exact LinearMap.congr_fun k y

theorem rank_single (π : CF F) : rank {π} = π.rk := by rw [rank, Multiset.map_singleton, Multiset.sum_singleton]

theorem component_loc (π : CF F) (v) : IsComponent {π} v (π.f.loc v) := ⟨(LocalCoefficients.locF_holds _ _ π.f v).1.1, (Multiset.singleton_bind ..).symm⟩

theorem heckeField_single (π : CF F) : heckeField {π} = ReciprocityAllWeights.GaloisConjugates.heckeField π.f := by
  have g (v) := (LocalCoefficients.locF_holds _ _ π.f v).1.1
  have e (v) : satI {π} v = AutomorphicTensorProduct.sat (π.f.loc v) := Multiset.singleton_bind ..
  refine congrArg (IntermediateField.adjoin ℚ) (Set.ext fun x => ⟨fun ⟨v, k, s, h⟩ => ?_, fun ⟨v, α, k, a, h⟩ => ⟨v, k, fun π' m => ?_, ?_⟩⟩)
  · obtain ⟨α, a⟩ := hecke_ex (g v) (s π (Multiset.mem_singleton_self π))
    exact ⟨v, α, k, a, by rw [h, e, sat_eq (g v) a]⟩
  · obtain rfl := Multiset.mem_singleton.1 m
    exact a.1
  · rw [h, e, sat_eq (g v) a]

end GhChoices
open GhChoices

theorem choices (e : St_exists) (p : St_product) : St_choices := fun F _ A ne => by
  have pos := rank_pos ne
  refine ⟨fun v => (exists_component A v).imp fun _ h => component_iff h, ?_, fun v σ h => ?_,
    ⟨sph_ae A, fun v => ⟨?_, fun σ h => ⟨component_sph h, hecke_ex h.1, fun α a => ?_⟩⟩⟩, ⟨?_, ?_⟩,
    ⟨A.map (normTwist (-((1 - (rank A : ℂ)) / 2))), ?_, ?_⟩, ?_⟩
  · choose σ h using exists_component A
    obtain ⟨ρ, f⟩ := (e F _ pos).1 σ (fun v => (h v).1) ((sph_ae A).mono fun v => (component_sph (h v)).2)
    exact ⟨ρ, finitePart_iff p pos h f⟩
  · rw [recF_lTwist, ← h.2]
    exact LocalLanglandsTheory.ConjugatesUnderAutComplex.recTateNormalised_eq_shift localLanglands_supercuspidal (x := ptV F v) h.1
  · rw [sph_iff, sph_iff, recF_lTwist]
    exact Multiset.forall_mem_map_iff
  · rw [← sat_recF ((component_sph h).1 a.1), ← h.2]
    exact hecke_sat h.1 a
  · rw [IsLAlgebraic, lTwist, Multiset.forall_mem_map_iff]
    refine forall₂_congr fun π _ => forall_congr' fun τ => ?_
    show _ ↔ ∀ z ∈ (π.f.twAbs _).inf τ, _
    rw [ReciprocityAllWeights.GaloisAwayFromEll.inf_twAbs π.2, Multiset.forall_mem_map_iff]
    exact forall₂_congr fun z _ => exists_congr fun a => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  · refine forall₂_congr fun π _ => forall_congr' fun τ => ?_
    rw [cTwist, ReciprocityAllWeights.GaloisAwayFromEll.inf_twAbs π.2, Multiset.forall_mem_map_iff]
    exact forall₂_congr fun z _ => exists_congr fun a => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  · show lTwist _ = A
    rw [lTwist, rank_twist]
    exact twist_twist A (neg_add_cancel _)
  · rintro A₀ rfl
    rw [lTwist, rank_twist]
    exact (twist_twist A₀ (add_neg_cancel _)).symm
  · rintro π rfl
    have l (v) := LocalCoefficients.locF_holds _ _ π.f v
    refine ⟨fun v σ => (component_iff (component_loc π v) σ).trans ⟨fun i => ⟨good_iso (x := ptV F v) i (l v).1.1, transport i (l v).1.2⟩,
      fun h => AutomorphicRepresentationsGL.Lc.RIso.symm ((l v).2.2.1 σ h)⟩, fun ρ => ⟨fun h => ?_, fun h => ⟨_, component_loc π, (e F _ π.2).2 π.f ρ h⟩⟩, ?_, ?_, heckeField_single π⟩
    · obtain ⟨ρ₀, h₀⟩ := (LocalLanglandsTheory.ConjugatesUnderAutComplex.choices F _ π.f π.2).finitePart
      have i := (finitePart_iff p π.2 (component_loc π) ((e F _ π.2).2 π.f ρ₀ h₀) ρ).1 h
      exact ⟨DefiniteUnitaryGroup.good_aut (aut_refl_iff.2 i) h₀.1, transport i h₀.2⟩
    · rw [cTwist, rank_single, sub_self, zero_div, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]
    · rw [lTwist, rank_single, Multiset.map_singleton]
      rfl

end SectionsAndComplements.Close.RationalityOfParameters
