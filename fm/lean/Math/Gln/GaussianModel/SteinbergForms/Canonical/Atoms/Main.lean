import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.Centre
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.KernelEstimates.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericFibre.FilledFibres
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.AtomsInFibre
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChartsOnLimitFibres

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling
open Cover.Points (Pos leafLattice step)
open scoped MatrixGroups

variable [Datum] [SteinbergRankThree.Datum]

open MeasureTheory in
theorem Share.exists_forgets (𝔭 : SplitPrime D SteinbergRankThree.Datum.ℓ) (j) {act : Pos 𝔭 →* 𝔾c} (proper : IsProperMap act) (onto : Function.Surjective act) :
    ∃ (R : Type) (_ : TopologicalSpace R) (_ : T2Space R) (_ : CompactSpace R) (_ : SecondCountableTopology R) (_ : MeasurableSpace R) (_ : BorelSpace R)
      (_ : MulAction 𝔾c R) (_ : ContinuousSMul 𝔾c R) (φ : Pos 𝔭 → R), Forgets j (leafLattice 𝔭) φ act (Cover.Points.haar 𝔭) := by
  let A : GL (Fin n) ℚ_[SteinbergRankThree.Datum.ℓ] := .mkOfDetNeZero (.diagonal (step j)) (Graph.det_ne Graph.det_step)
  obtain ⟨κ, conj⟩ := Types.exists_conj A
  obtain ⟨ρ, proper, onto, eq⟩ : ∃ ρ : Pos 𝔭 →* 𝔾c, IsProperMap ρ ∧ Function.Surjective ρ ∧ ∀ u : Pos 𝔭, ρ (u.1, κ u.2) = act u :=
    ⟨act.comp (.prodMap (.id _) κ.symm.toMonoidHom), proper.comp ((Homeomorph.refl 𝔭.G).prodCongr κ.symm.toHomeomorph).isProperMap,
      onto.comp ((Homeomorph.refl 𝔭.G).prodCongr κ.symm.toHomeomorph).surjective, fun u => congrArg act (Prod.ext rfl (κ.symm_apply_apply _))⟩
  have L : Graph.Embeds (leafLattice 𝔭) := .of Cover.Points.isLattice_leaf Cover.Points.faithful_leaf
  have := L.discrete
  have : IsClosed ((leafLattice 𝔭).map ρ : Set 𝔾c) := proper.isClosedMap _ Subgroup.isClosed_of_discreteTopology
  let R := 𝔾c ⧸ (leafLattice 𝔭).map ρ
  let m : MeasurableSpace R := borel R
  have : BorelSpace R := ⟨rfl⟩
  let φ (w) : R := QuotientGroup.mk (ρ w)⁻¹
  have cont : Continuous φ := QuotientGroup.continuous_mk.comp proper.continuous.inv
  have left (γ) (m : γ ∈ leafLattice 𝔭) (w) : φ (γ * w) = φ w := QuotientGroup.eq.2 ⟨γ, m, by simp⟩
  have all : φ.Surjective := QuotientGroup.mk_surjective.comp (inv_surjective.comp onto)
  obtain ⟨Z, c, co⟩ := L.compact
  refine ⟨R, inferInstance, inferInstance, ⟨(c.image cont).of_isClosed_subset isClosed_univ (all.forall.2 fun w _ => let ⟨γ, a, b⟩ := co w; ⟨_, b, left γ a w⟩)⟩,
    inferInstance, m, this, inferInstance, inferInstance, φ, L, Cover.Points.spreads, cont, left, fun w u c e => ?_, all.forall.2 fun w => ?_⟩
  · obtain rfl : c = κ u.2 := Subtype.ext (A.isUnit.mul_left_cancel (e.trans (conj _).symm))
    simp only [φ, map_mul, eq, mul_inv_rev]; rfl
  rw [Measure.map_apply cont.measurable (measurableSet_singleton _), Cover.Points.haar,
    Measure.map_apply (map_continuous _).measurable (cont.measurable (measurableSet_singleton _))]
  refine (Measure.absolutelyContinuous_restrict.smul_left _) (measure_mono_null (fun z e => ?_) (measure_iUnion_null fun γ => null_fibre MeasureTheory.volume
    (ρ.comp Cover.Points.flip.toMonoidHom) (proper.continuous.comp Cover.Points.flip.continuous) (onto.comp Cover.Points.flip.surjective)
      (ρ (Cover.Points.flip (𝔭.diag γ)) * ρ w)))
  obtain ⟨_, ⟨γ, rfl⟩, e⟩ := QuotientGroup.eq.1 e
  exact Set.mem_iUnion_of_mem γ (eq_mul_of_mul_inv_eq (e.trans (by rw [inv_inv]; rfl)).symm)

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed}
  {T : Legs.Tower C.N} {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} {A : Approach X 𝒱} [𝓜.S.Generating] (L : A.Limit) (s : Φ)

namespace Approach.Limit

abbrev twistedMaps : L.sequence.Maps 𝔾c (A.widths s) :=
  Sequence.Coverings.maps (v := 𝓜.v) ⟨fun i => (A.mapping s (L.π i)).cover, fun _ => Mapping.pulls _, fun _ => rfl, fun _ => rfl, rfl⟩

theorem atoms_of_tubes (tubes : Graph.HasTubes (j := A.kind) (Γ := leafLattice A.G.c.𝔭))
    {F : ∀ i, letI f := A.mapping s (L.π i); Cover.Framed (A.fibre (L.π i)).Y.toFibre (𝓜.variety f.σ) (f.φ.mapped f.σ).pt} (inv : ∀ i w, (F i).width (A.widths s w) = w) :
    L.sequence.Atoms (L.twistedMaps s) F := by
  let act : Pos A.G.c.𝔭 →* 𝔾c := (𝓕.scaling s).aut.symm.toMonoidHom.comp (Filling.Map.toModel A.G.c)
  have eq (i) : (A.mapping s i).φ.act = act := congrArg (MonoidHom.comp _) (A.exists_mapping i).choose_spec.2
  have proper : IsProperMap act := (𝓕.scaling s).aut.symm.toHomeomorph.isProperMap.comp
    (Share.isProperMap_toGc.comp (f := A.G.c.lift) (Types.lift_eq A.G.c ▸ (Types.unlift A.G.c).symm.toHomeomorph.isProperMap))
  have onto : Function.Surjective act := eq 0 ▸ (A.mapping s 0).φ.onto
  obtain ⟨R, _, _, _, _, _, _, _, _, φ, f⟩ := Share.exists_forgets _ A.kind proper onto
  have near {P} (h : Graph.Nearby A.kind (leafLattice A.G.c.𝔭) @P) : ∀ᶠ i in L.𝒰, P (A.fibre (L.π i)).Y (A.M (L.π i)) :=
    ((A.big.comp L.tendsto).eventually h).mono fun i h => h _ (A.fibre _).tubular.bumps (A.onCircle _)
  have rules : Share.Rules (𝓝[>] 0) A.kind act (L.𝒰 : Filter L.I) (Y := fun i => (A.fibre (L.π i)).Y) (S := fun i => 𝓜.variety (A.mapping s (L.π i)).σ) F (A.M <| L.π ·) := by
    refine ⟨le_rfl, fun _ => (A.fibre _).sound.sized.level (A.fibre _).stationary, ⟨1, one_pos, fun _ => Filled.unit_eq _⟩, fun i => ?_, ?_, fun ε e => ?_⟩
    · exact eq (L.π i) ▸ ((A.mapping s (L.π i)).φ.mapped (A.mapping s (L.π i)).σ).ae_move ((A.mapping s (L.π i)).φ.chow (A.mapping s (L.π i)).σ).le
    · exact tubes.imp fun _ => .imp_right fun h N m => (h N m).imp fun _ => .imp_right fun h Ω W σ a b c d e f =>
        (near (h Ω W σ a b c d e f)).mono fun _ h => h (A.fibre _).sound
    have width (i j) : (F i).width = (F j).width := LinearMap.ext <|
      ((A.widths s).1.surjective_of_injective (Function.LeftInverse.injective (inv i))).forall.2 fun w => (inv i w).trans (inv j w).symm
    exact ((A.alike s L.π F width).tiles e).imp fun _ => .imp_right fun h N m t p => (h N m t p).mono fun _ => .imp fun _ => .imp_right .of_forall
  exact (rules.atoms (map_one act ▸ (act.isOpenMap_of_sigmaCompact onto proper.continuous).map_nhds_eq proper.continuous.continuousAt) f (A.fibre 0).tubular.big near
    (A.big.comp L.tendsto) L.c_pos).imp fun _ => .imp_right fun h N => (h N).imp fun _ => .imp_right fun h => h.mono fun _ => .imp fun _ => .imp_right fun h =>
      h.mono fun _ ⟨e, ⟨a, b, c⟩, d⟩ => ⟨e, ⟨a, b, c⟩, d⟩

theorem atoms {F : ∀ i, letI f := A.mapping s (L.π i); Cover.Framed (A.fibre (L.π i)).Y.toFibre (𝓜.variety f.σ) (f.φ.mapped f.σ).pt}
    (inv : ∀ i w, (F i).width (A.widths s w) = w) : L.sequence.Atoms (L.twistedMaps s) F :=
  L.atoms_of_tubes s (Graph.hasTubes (Filling.FilledFibreOverMultiple.gap A.G.c.𝔭) (A.fibre 0).tubular.big (.of Cover.Points.isLattice_leaf Cover.Points.faithful_leaf) _) inv

end SteinbergForms.Canonical.Approach.Limit
