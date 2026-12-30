import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.TriangularUnits
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.JetOrders
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Place.Main

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Leaf
open Orbits.Galois (Carries)
open scoped Kronecker

variable {τ : Scale} {L F K : Lin} [World L] {W : AllFields τ L} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K}
  {x : GaussianFoundations.Galois.Point L K} {Φ : Frame W (.N τ)} {Q Q' : Width τ}

variable (V x Φ) in
structure Through : Prop where
  acts {Q : Width τ} (Ψ : Frame W Q) : ∃ ℬ : Acts Q Adm K, ℬ.Faithful ∧ Carries x.toSpec Ψ.toActs ℬ ∧ IsAdic ℬ V.p V.abs Ψ.sites
  sites : V.polys.sites = Φ.sites
  polys : Carries x.toSpec Φ.toActs V.polys.toActs

namespace Through
variable (h : Through V x Φ)
include h

theorem paired {Ψ : Frame W Q} {Ψ' : Frame W Q'} {ℬ ℬ'} (a : Carries x.toSpec Ψ.toActs ℬ) (b : Carries x.toSpec Ψ'.toActs ℬ') (d : Disjoint Ψ.sites Ψ'.sites) :
    Paired ℬ ℬ' := by
  obtain ⟨G, -, -, eq⟩ := Points.Far.exists_tens Ψ Ψ' (Finset.disjoint_coe.1 d)
  obtain ⟨𝒞, -, c, -⟩ := h.acts G
  refine ⟨fun a => 𝒞.act fun i => (a i).reindex finProdFinEquiv finProdFinEquiv, fun _ _ _ p q e => ?_, fun _ _ p q => DFunLike.coe_injective ?_⟩
  · exact (𝒞.act_mul (p.submatrix ..) (q.submatrix ..)).symm.trans (𝒞.act_congr ((p.submatrix ..).mul (q.submatrix ..) (Space.block (Q.mul Q')).poly)
      (e.mono fun _ e => e ▸ Matrix.submatrix_mul_equiv ..))
  have := (c ((p.kronecker q fun _ _ => Adm.mul).submatrix (fun _ => finProdFinEquiv.symm) fun _ => finProdFinEquiv.symm)).trans (congrArg (x ·.graph) (eq p q))
  exact ((reduces_of (a p).symm).comp (reduces_of (b q).symm)).unique (reduces_of (φ := x.toSpec) this.symm)

theorem exists_split {m : ℕ} [NeZero m] [Q.Linear] {C : Frame W Q} (w : Wide Φ m C) :
    ∃ t : K.Map Unit (Fin m), x w.split.graph = t.graph ∧ Splits w.digits.sites t ∧ t.submodulePreimage (ball 0) = ball 0 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, x (C.polys Unit (1 - s)) = t.preimage (V.polys.cut _ (m * s)).ker := by
  obtain ⟨𝒞, -, c, adic⟩ := h.acts C
  choose a bit eq using w.exists_act
  have val (k l) : x (w.unit k l).graph = (𝒞.act (a k l)).graph := eq k l ▸ (c (.of_zero_one (bit k l))).symm
  have units := w.units.map x val
  have graph : x w.split.graph = _ := spec_column (φ := x.toSpec) (val 0)
  refine ⟨_, graph, units.splits 0, units.preact_ball (fun k l => ?_) 0, fun s mem => eq_of_le_of_rk_le (fun y k => ?_) ?_⟩
  · rw [act_eq_relImage]; exact adic.integral (.of_zero_one (bit k l)) (.of_forall fun i u v => by obtain e | e := bit k l i u v <;> simp [e])
  · have := ((reduces_of (h.polys.oper (κ := Fin m) (κ' := Fin m) (.jet (c := 0) (by simp) _))).comp (reduces_of (φ := x.toSpec) graph)).mapsTo (Y := ⊥)
      (fun y k => Lin.Map.mem_preimage.1 (Lin.Map.mem_preimage.1 (w.polys_le mem k))) y k
    exact Lin.Map.mem_preimage.2 (Lin.Map.mem_preimage.2 (by simpa [Acts.cut, Acts.jet] using this))
  have rank := (V.polys.cut (Fin m) (m * s)).rk_ker_add_range
  rw [← Acts.polys, V.polys.rk_polys_eq_min (mul_nonneg m.cast_nonneg mem.1), min_eq_left (by simpa using mul_le_of_le_one_right m.cast_nonneg mem.2)] at rank
  rw [(units.splits 0).rk_preimage (On.compl (on_deep _) (h.sites ▸ Finset.disjoint_coe.2 w.disjoint)), eq_sub_of_add_eq rank]
  simp [C.rk_polys_eq_min (sub_nonneg.2 mem.2), mem.1, sub_div, NeZero.ne m]

end Through
end RankTwoForms.Integers.Jensen.Far
