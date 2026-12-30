import Gln.GaussianModel.Ramanujan.Averaging.Poles.FramedModules
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

namespace RamanujanBound.Average

open CategoryTheory Limits Variety

variable {k K : Type} [Field k] [Field K] [Algebra k K] {P : Variety k}

def Summand {Y : Variety K} {C : Type} [SmallCategory C] [Abelian C] (φ : Map Y P) (Z : Set Y.Point) (β : Y.CMBound) (d : P.G) (c : P.Form)
    (N : P.Sheaf C) : Prop :=
  ∃ (E F : Y.Sheaf C) (f : E ⟶ F), E.IsCM β ∧ GrMod.IsSat Z f ∧
    ∃ (u : N ⟶ (F.restrict φ.deg φ.ring fun _ _ => φ.map_mem).twist d) (v : _ ⟶ N.twist c.deg), ∀ b, (u ≫ v).app b = N.act b _ c.val

theorem Poles.exists_restrict {Y : Variety K} {C : Type} [SmallCategory C] [Abelian C] (φ : Map Y P) (N : Y.Sheaf C) {S : Type*} [Ring S]
    (U : C ⥤ ModuleCat.{0} S) [U.Additive] : letI M : P.Sheaf C := N.restrict φ.deg φ.ring fun _ _ => φ.map_mem
    ∃ r : M.mod U →ₛₗ[φ.ring] N.mod U, ∀ g, Set.BijOn r ((M.mod U).deg g) ((N.mod U).deg (φ.deg g)) := by
  let M : P.Sheaf C := N.restrict φ.deg φ.ring fun _ _ => φ.map_mem
  obtain ⟨r, e⟩ : ∃ r : M.mod U →+ N.mod U, ∀ g m, r (M.of U g m) = N.of U (φ.deg g) m := ⟨M.desc U fun g => N.of U _, fun _ _ => GrMod.desc_of ..⟩
  refine ⟨Mod.linearOf _ _ r fun g h a ha m hm => ?_, fun g => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨m, rfl⟩ := (M.mem_deg U).1 hm
    rw [M.smul_of U ha rfl, e, e, GrMod.restrict_act _ _ _ _ (by simpa)]
    exact (N.smul_of U (φ.map_mem ha) (map_add ..).symm m).symm
  all_goals intro _ hm; obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm
  · exact (N.mem_deg U).2 ⟨m, (e g m).symm⟩
  · intro _ hm' h
    obtain ⟨m', rfl⟩ := (GrMod.mem_deg ..).1 hm'
    exact congrArg _ (N.of_injective U _ ((e g m).symm.trans (h.trans (e g m'))))
  · exact ⟨_, M.of_mem U m, e g m⟩

theorem Poles.exists_twist {C : Type} [SmallCategory C] [Abelian C] (N : P.Sheaf C) {S : Type*} [Ring S] (U : C ⥤ ModuleCat.{0} S) [U.Additive]
    (d : P.G) : ∃ τ : (N.twist d).mod U ≃ₗ[P.A] N.mod U, ∀ g m, τ ((N.twist d).of U g m) = N.of U (g + d) m := by
  obtain ⟨τ, e⟩ : ∃ τ : (N.twist d).mod U ⟶ (N.mod U).twist d, ∀ g m, τ ((N.twist d).of U g m) = N.of U (g + d) m :=
    ⟨(N.twist d).descHom U _ (fun _ => N.of U _) (fun _ _ _ _ => N.of_act U (by simpa)) fun _ => N.of_mem U, fun _ _ => GrMod.descHom_of ..⟩
  refine ⟨.ofBijective τ.hom ⟨(Mod.injective_iff τ).2 fun g m hm z => ?_, (Mod.surjective_iff τ).2 fun g _ hm =>
    let ⟨m, h⟩ := (N.mem_deg U).1 hm; ⟨_, (e g m).trans h⟩⟩, e⟩
  obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm
  exact (GrMod.of_eq_zero ..).2 ((N.of_eq_zero U).1 ((e g m).symm.trans z))

theorem Poles.isoOn_mod {C : Type} [SmallCategory C] [Abelian C] {E N : P.Sheaf C} {f : E ⟶ N} {Z} (h : GrMod.IsoNear Z f) {S : Type*} [Ring S]
    (U : C ⥤ ModuleCat.{0} S) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] : P.IsoOn Z (GrMod.modMap U f).hom := by
  refine .mk (Mod.injOn_of_deg _ fun x hx a m hm e => ?_) (Mod.surjOn_of_deg _ fun x hx a m hm => ?_) <;>
    obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm <;> obtain ⟨s, n, p, q⟩ := h a x hx <;> refine ⟨_, n, ?_⟩ <;> rw [GrMod.smul_of _ U s.mem rfl]
  · rw [(GrMod.kills_ker_iff U _ _).2 ((congrArg U.map ((GrMod.smul_ker_iff ..).1 p)).trans (U.map_zero ..)) m (by simpa using e), map_zero]
  · obtain ⟨y, e⟩ := (GrMod.kills_coker_iff U _ _).2 ((congrArg U.map ((GrMod.smul_coker_iff ..).1 q)).trans (U.map_zero ..)) m
    exact ⟨E.of U _ y, by rw [GrMod.modMap_of, e]⟩

theorem Poles.isFibre [P.Integral] {B : P.Params} (I : Ideal P.A) [P.Homog I] {a : B.τ → K} [((family B).fibre a).Integral] (ha : IsGeneric k a) :
    IsFibre ((family B).fibreMap a) (horizontal B I) (I.map ((family B).fibreMap a).ring) := by
  have range := (family B).range_pt_fibre ha.1
  refine ⟨Function.bijective_id, fun y g m hm => ?_, ?_, fun z m => range.ge m.2, ?_⟩
  · obtain ⟨u, s, n, e⟩ := (family B).exists_fraction ha m
    refine ⟨u, n y, _, P.O.proj_mem _ s, ?_⟩
    rw [← P.O.proj_comm (O _) ((family B).fibreMap a).ring (e := ((family B).fibreMap a).deg) (fun _ _ => id)
      fun _ _ h => ((family B).fibreMap a).map_mem h, e, map_add]
    exact Mod.proj_of_mem _ (Variety.mul_mem _ (Map.map_mem _ u.mem) hm rfl)
  · obtain ⟨y, e⟩ := range.ge (Family.Horizontal.of_le (range.le ⟨generic _, rfl⟩) (generic_le _))
    exact le_antisymm (e ▸ Map.pt_mono _ (generic_le y)) (generic_le _)
  · rw [Map.zeros_map]; exact Set.ext fun y => and_iff_left (range.le ⟨y, rfl⟩)

variable [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [P.Projective] [P.Integral] {B : P.Params} {I : Ideal P.A} [P.Homog I]
  {a : B.τ → K} [((family B).fibre a).Integral]

include p in
theorem Roots.exists_poleBound (R : Roots B) (smooth : P.SmoothAlong I) (ha : IsGeneric k a)
    (w : ((family B).fibre a).WeakLefschetz₃ (I.map ((family B).fibreMap a).ring)) :
    ∃ n H, (R.stage n).Polarises H ∧ ∀ ε > 0, ∃ G : Graph (horizontal B I) n, ∀ l ≠ 0, ∀ β,
      ∀ {ι : Type} (c : ι → P.Form) (d : ι → P.G), P.Avoids (horizontal B I) c →
      ∃ b : (R.stage n).PoleBound ((R.toBase n).pt ⁻¹' horizontal B I) (l • H),
        ∀ {C : Type} [SmallCategory C] [Abelian C] (N : (R.stage n).Sheaf C), R.Lies G N.el →
          (∀ i, Summand ((family B).fibreMap a) (zeros _ (I.map ((family B).fibreMap a).ring)) β (d i) (c i) (R.res N)) →
          ∀ {S : Type*} [Ring S] (U : C ⥤ ModuleCat.{0} S) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U],
            b.Holds ε (N.mod U) := by
  obtain ⟨F, _, _, _, Φ, framed⟩ := (Poles.isFibre I ha).exists_functions w (smooth.regular.comap _ ((family B).nonempty_ringEquiv ha))
  have := Infinite.of_injective _ (algebraMap k K).injective
  obtain ⟨n, H, hH, main⟩ := Φ.exists_poleBound R p fun z m => smooth.regular z m.1
  refine ⟨n, H, hH, fun ε pos => (main ε pos).imp fun G main l ne β ι c d av => ?_⟩
  obtain ⟨d₀, framed⟩ := framed β
  choose s ns framed using fun z : horizontal B I => framed z z.2
  refine (main l ne _ (fun i => d₀ + ((c i.2).deg - d i.2)) (Avoids.mul (s := s) (fun z m => ⟨_, ns ⟨z, m⟩⟩) av)).imp
    fun b main C _ _ N lies summand S _ U _ _ _ => main _ ⟨lies.mod (𝟭 C) U, ?_⟩
  obtain ⟨r, bij⟩ := Poles.exists_restrict (R.toBase n) N U
  refine ⟨_, r, bij, fun ⟨z, i⟩ => ?_⟩
  obtain ⟨E, W, f, cm, sat, u, v, e⟩ := summand i
  obtain ⟨r, bij⟩ := Poles.exists_restrict ((family B).fibreMap a) W U
  have := cm.isRegular
  obtain ⟨τ, hτ⟩ := Poles.exists_twist (W.restrict _ _ fun _ _ => ((family B).fibreMap a).map_mem) U (d i)
  obtain ⟨τ', hτ'⟩ := Poles.exists_twist (R.res N) U (c i).deg
  refine (framed z (GrMod.modMap U f) r (GrMod.saturated_mod sat.saturated (𝟭 C) U) (Poles.isoOn_mod sat.near U)
    (GrMod.regular_mod (𝟭 C) U β.polarises cm.regular) (GrMod.deep_mod (𝟭 C) U cm.deep) bij).summand (c i) (a := d i)
    (u := τ ∘ₗ (GrMod.modMap U u).hom) (v := τ' ∘ₗ (GrMod.modMap U v).hom ∘ₗ τ.symm) (fun g m hm => ?_) (fun g m hm => ?_) (fun m => ?_) rfl
  · obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm
    exact (GrMod.mem_deg ..).2 ⟨_, ((congrArg τ (GrMod.modMap_of U u m)).trans (hτ ..)).symm⟩
  · obtain ⟨g, rfl⟩ := add_right_surjective (d i) g
    obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm
    rw [add_add_sub_cancel]
    exact (GrMod.mem_deg ..).2
      ⟨_, ((congrArg τ' ((congrArg _ (τ.symm_apply_eq.2 (hτ g m).symm)).trans (GrMod.modMap_of U v m))).trans (hτ' ..)).symm⟩
  · induction m using GrMod.mod_induction with
    | add _ _ a b => simp only [map_add, smul_add, a, b]
    | of g m =>
      rw [GrMod.smul_of _ U (c i).mem (add_comm ..), ← e, ← hτ', ← GrMod.modMap_of, GrMod.modMap_comp]
      exact congrArg (τ' ∘ GrMod.modMap U v) (τ.symm_apply_apply _)

end RamanujanBound.Average
