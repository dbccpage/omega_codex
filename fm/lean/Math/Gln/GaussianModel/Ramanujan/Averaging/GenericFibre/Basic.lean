import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.Defs
import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.RestrictScalars
import Gln.GaussianModel.Ramanujan.Lifting.GenericFibre
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

namespace RamanujanBound.Variety
open CategoryTheory Function Average GrMod

theorem Family.flatOn_of_isCohenMacaulay {k K ι C : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [SmallCategory C] [Abelian C] {P : Variety k} [P.Projective]
    (F : P.Family ι) {a : ι → K} (ha : IsGeneric k a) [(F.fibre a).Integral] {N : (F.fibre a).Sheaf C} {β} (h : N.IsCM β) {M : P.Mod}
    {R : Type} [Ring R] {U : C ⥤ ModuleCat.{0} R} [U.Additive] [Limits.PreservesFiniteLimits U] [Limits.PreservesFiniteColimits U]
    {r : M →ₛₗ[(F.fibreMap a).ring] N.mod U} (bij : Bijective r) {I : Ideal P.A} (smooth : P.SmoothAlong I) : P.FlatOn (P.zeros I) M := by
  have frac := F.exists_fraction ha
  have same := F.nonempty_ringEquiv ha
  have ker y s (z : (F.fibreMap a).ring s = 0) : algebraMap P.A ((F.fibreMap a).pt y).Ring s = 0 :=
    (F.bijective_localMap y ha.1 ha.exists_mul).1 (by rw [Family.localMap_algebraMap, z, RingHom.map_zero, RingHom.map_zero])
  have inj : Injective (F.fibreMap a).deg := injective_id
  have af : (F.fibreMap a).Affine := inferInstance
  have : (F.fibre a).Projective := inferInstance
  generalize F.fibreMap a = f at *
  generalize F.fibre a = Y at *
  refine Lift.flatOn_of_fractions f (fun y m => ?_) (fun y s z => ?_) bij fun y ⟨x, z, le⟩ => ?_
  · obtain ⟨u, s, n, e⟩ := frac m
    exact ⟨u, s, (f.mem_pt u.mem).not.2 (n y), e⟩
  · have : P.O.Homog (RingHom.ker f.ring) := P.O.homog_of_proj fun g m (z : _ = 0) =>
      (P.O.proj_comm Y.O f.ring inj (fun _ _ => f.map_mem) g m).symm.trans ((congrArg _ z).trans (map_zero _))
    refine P.O.exists_form_of_deg (S := ⊥) (T := RingHom.ker f.ring) (fun _ s _ z => ?_) z
    obtain ⟨u, e⟩ := (IsLocalization.map_eq_zero_iff (f.pt y).ideal.primeCompl _ s).1 (ker y s z)
    exact ⟨u, u.2, e⟩
  obtain ⟨y', le', max, sm⟩ := Point.exists_isMax_mem (x := y) (isOpen_smooth.preimage f.continuous_pt)
    (Point.mem_of_isOpen (X := P) isOpen_smooth (smooth x z) le)
  have flat (reg : Y.RegularAlong y'.ideal) : Y.FlatOn (Y.zeros y'.ideal) (N.mod U) := have := h.isRegular
    (GrMod.deep_mod (𝟭 C) U h.deep).flatOn β.polarises (isClosed_zeros _) reg (GrMod.regular_mod (𝟭 C) U β.polarises h.regular)
  refine (flat fun w l => ?_).generise (T := {y}) (fun _ e => ⟨y', le_refl y'.ideal, e ▸ le'⟩) y rfl
  obtain rfl := max.eq_of_le l
  have : Algebra.IsSmoothAt k _ := sm
  have := RegularLocal.of_formallySmooth (R := (f.pt y').Ring) k
  exact .of_ringEquiv (same y').some

namespace Params

variable {k : Type} [Field k] {P : Variety k} (B : P.Params) {C : Type} [SmallCategory C] [Abelian C] (I : Ideal P.A) [P.Homog I]

theorem localises : B.genericMap.Localises := fun y c n => by
  obtain ⟨u, s, n', e⟩ := (family B).exists_fraction isGeneric c.val
  have : B.genericMap.ring (P.O.proj (u.deg + (show P.G from c.deg)) s) = B.genericMap.ring u.val * c.val := by
    rw [← P.O.proj_comm (O _) B.genericMap.ring (e := B.genericMap.deg) (fun _ _ => id) fun _ _ h => B.genericMap.map_mem h, e]
    exact Mod.proj_of_mem _ (B.genericMap.form u * c).mem
  exact ⟨⟨_, _, P.O.proj_mem _ s⟩, ((family B).mem_pt_fibre y).not.2 (this ▸ y.isPrime.mul_notMem (n' y) n), _, this⟩

theorem image_zeros : B.genericMap.pt '' B.generic.zeros (I.map B.genericMap.ring) = horizontal B I := by
  rw [Map.zeros_map, Set.image_preimage_eq_inter_range, (family B).range_pt_fibre isGeneric.1]; rfl

theorem exists_restricts {E : P.Sheaf C} {N : B.generic.Sheaf C} (e : E ≅ B.res N) :
    ∃ r : E.el →ₛₗ[B.genericMap.ring] N.el, B.genericMap.Restricts r := by
  obtain ⟨r, bij, mem⟩ : ∃ r : E.el →ₛₗ[B.genericMap.ring] N.el, Bijective r ∧ ∀ g, ∀ m ∈ E.el.deg g, r m ∈ N.el.deg (B.genericMap.deg g) :=
    let ⟨r, bij, mem⟩ := Lift.exists_restrict B.genericMap N bijective_id
    ⟨r.comp e.hom.el.hom, bij.comp ((isIso_iff_mod (FreydMitchellEmbedding C) e.hom).1 inferInstance), fun g _ d => mem g _ (e.hom.el.map_mem d)⟩
  refine ⟨r, bij, fun {g m} => ⟨fun d => ?_, mem g m⟩⟩
  have := (E.el.proj_comm N.el r (e := B.genericMap.deg) (fun _ _ => id) mem g m).symm.trans (N.el.proj_of_mem d)
  exact bij.1 this ▸ E.el.proj_mem g m

theorem same (N : B.generic.Sheaf C) : B.genericMap.Same (B.res N).el N.el :=
  let ⟨r, R⟩ := B.exists_restricts (.refl (B.res N))
  (B.genericMap.tight_of_le Map.Affine.out).same injective_id r R.bijective fun _ _ => R.mem.2

theorem polarises {h : P.G} (hh : P.Polarises h) : B.generic.Polarises h := (hh.extend _).cut _

variable [P.Projective] [G : B.Good I]

theorem regularAlong : B.generic.RegularAlong (I.map B.genericMap.ring) := G.smooth.regular.comap _ ((family B).nonempty_ringEquiv isGeneric)

variable {B} in
theorem _root_.RamanujanBound.GrMod.OnGeneric.flatOn {β : B.generic.CMBound} {E : P.Sheaf C} (h : E.OnGeneric B β) : P.FlatOn (P.zeros I) E.el := by
  obtain ⟨N, h, rfl⟩ := h
  obtain ⟨r, R⟩ := B.exists_restricts (.refl (B.res N))
  have := G.integral
  exact (family B).flatOn_of_isCohenMacaulay isGeneric h R.bijective G.smooth

end Params
end RamanujanBound.Variety
