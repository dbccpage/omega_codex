import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Forms
import Gln.GaussianModel.Ramanujan.Tube.Components.Display
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Frames.Basic

noncomputable section
namespace RamanujanBound.Tube.Setup.Base
open TopologicalSpace
variable {𝔖 : Setup} (𝔅 : 𝔖.Base)

theorem mem_of_domain {S : Type} [CommRing S] [IsDomain S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (x : 𝔖.Display S) {U : Set 𝔅.Z} (c : IsClopen U)
    (s t) (m : 𝔅.pt (x.map s).pair ∈ U) : 𝔅.pt (x.map t).pair ∈ U := by
  by_contra n
  obtain ⟨f, a, o⟩ := exists_over (U := ⟨U, c.2⟩) m
  obtain ⟨g, b, o'⟩ := exists_over (U := ⟨Uᶜ, c.compl.2⟩) n
  obtain ⟨u, -, h⟩ := Affine.exists_algHom (k := 𝔖.k) (I := ⊥) (r := f * g) (by
    rw [Ideal.radical_bot_of_isReduced]; exact mul_ne_zero (ne_zero_of_map a) (ne_zero_of_map b))
  rw [map_mul, mul_ne_zero_iff] at h
  exact o' (.of 𝔖.k) u h.2.isUnit (.id _ _) (o (.of 𝔖.k) u h.1.isUnit (.id _ _))

instance : ConnectedSpace 𝔅.Z := by
  obtain ⟨z, -⟩ := Pair.exists_between (F := 𝔖.F) (n := 𝔖.m + 1) 𝔖.k (Lat.scale_anti (A := .std ..) (a := -1) (b := 0) (by simp)) (by simp) (by simp)
  refine connectedSpace_iff_clopen.2 ⟨⟨𝔅.pt z⟩, fun U c => U.eq_empty_or_nonempty.imp_right fun ⟨z, m⟩ => Set.eq_univ_of_forall fun w => ?_⟩
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (𝔅.exists_display z) (𝔅.exists_display w)
  refine Pair.connected (P := (𝔅.pt · ∈ U)) (fun B z w a b => ?_) m
  have l := Finset.mem_Icc.1 a.level_mem
  obtain ⟨I, sub, card⟩ := Finset.exists_subset_card_eq (s := 𝔖.firstᶜ) (n := (𝔖.m + 1 - B.level).toNat) (by simp [Finset.card_compl]; omega)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL 𝔖.N 𝔖.F.K) (.std ..) B
  let P : 𝔖.Part I := ⟨g, fun h => by simpa using sub h, by omega⟩
  obtain ⟨⟨z, rfl⟩, w, rfl⟩ := And.intro (P.range_pair.2 a) (P.range_pair.2 b)
  have := Frame.isDomain_functionRing (k := 𝔖.k) 𝔖.F 𝔖.p_mul_r' P.zero
  have e (w : 𝔖.Frames I 𝔖.k) : P.pair w = ((P.display Gram.universal).map (Gram.value w)).pair := by
    rw [← P.display_map]; exact congrArg P.pair (Gram.frameOf_value w).symm
  rw [e, e]; exact 𝔅.mem_of_domain _ c _ _

abbrev space : Formal.Space 𝔖.k 𝔖.F.p where
  toRings := 𝔅.rings
  d := 𝔖.m + 𝔖.m
  r := 𝔖.m
  c := 𝔖.m
  d_eq := rfl
  two_le := 𝔅.two_le
  IsChart := 𝔅.IsChart
  weight := 𝔖.weight
  weight_pos := 𝔖.weight_pos
  t := t
  t_mem j c := (c.isEquation j).1
  t_res l j c c' := c.t_res c' l j
  exists_unit c := let ⟨y, u⟩ := c.jac; ⟨_, jac_mem y, u⟩
  noetherian c := c.sheet.some.noetherian
  complete c := c.sheet.some.complete c.radical_eq
  exists_basis c := c.jac.imp fun _ => c.sheet.some.isPBasis
  finiteType c := c.sheet.some.finiteType c.radical_eq.ge
  exists_point {U} φ c z := by
    obtain ⟨T, a, s, -, k, x, o, e⟩ := c.sheet.some.exists_display φ (fun f m => (c.radical_eq.ge m).imp fun _ m => (map_pow ..).symm.trans (z _ m)) (.id _ _)
    have := val₀_of_pt (o.map s) (over_pick (o s)) (pt_pick ..).symm
    rw [val₀_map o, e, ← AlgHom.comp_assoc, k] at this
    exact ⟨_, o s, AlgHom.congr_fun this⟩
  exists_basic c := c.exists_basic
  exists_function h c := c.sheet.some.exists_function h
  fraction l f g n c m b m' := c.fraction l (f := ⟨f, m⟩) b n ⟨g, m'⟩
  kernel l f a _ c m b m' := c.kernel l (f := ⟨f, m⟩) (a := ⟨a, m'⟩) b
  ample := ample
  finite := finite
  proper := proper

abbrev jacobian : 𝔅.space.Jacobian where
  weight := 1
  jac := jac
  mem y _ := jac_mem y
  leibniz y i f g _ := jac_leibniz y i f g
  res l y _ _ := res_jac l y
  exists_ne _ c := c.jac.imp fun _ u => (u.map _).ne_zero

end RamanujanBound.Tube.Setup.Base
