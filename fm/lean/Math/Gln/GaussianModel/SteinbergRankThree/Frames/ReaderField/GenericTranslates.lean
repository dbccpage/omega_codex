import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Connected
import Gln.GaussianModel.SteinbergRankThree.Shimura.Action
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates.ScarceSets
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates.IndependentCells
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Grids

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology

variable [Datum]

structure Surface.AtGeneric {K : Lin} [Tensor K] [Complete K] [IsRich K] {P₀ : Type} [MulAction 𝔾 P₀] (S₀ : Surface K 𝔾 P₀) where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [rich : IsRich Ω]
  P : Type
  [action : MulAction 𝔾 P]
  S : Surface Ω 𝔾 P
  e : S₀.full.Ext S
  v : S.Var
  const_eq : v.const = e.emb.range
  frames_eq : v.frames = S.frames
  image_eq : S.frames = e.frame '' S₀.full.frames
  isCopy (T U : Frame K 𝔾 P₀) : (T.map e.emb).IsCopy (U.map e.emb) → T.IsCopy U
  connected : HasConnectedFamily S₀.frames → HasConnectedFamily v.frames

attribute [instance] Surface.AtGeneric.tensor Surface.AtGeneric.complete Surface.AtGeneric.rich Surface.AtGeneric.action

instance {K : Lin} [Tensor K] [Complete K] [IsRich K] {P₀ : Type} [MulAction 𝔾 P₀] (S₀ : Surface K 𝔾 P₀) : Nonempty S₀.AtGeneric :=
  let ⟨Ω, _, _, _, P, _, S, e, v, a, b, c, k, d⟩ := S₀.full.exists_var_connected; ⟨Ω, P, S, e, v, a, b, c, k, d _ S₀.subset_full⟩

def CMPoint.toLam : CMPoint →[𝔾] Lam.Point where
  toFun := Quotient.map (sa := CMPoint.setoid) (sb := Lam.Point.setoid) (fun a => (a.1, a.2.pt)) fun _ _ ⟨δ, a, b⟩ => ⟨δ, a, congrArg Special.pt b⟩
  map_smul' _ := Quotient.ind fun _ => rfl

@[simp] theorem CMPoint.toLam_point (x : Special) : toLam x.point = Lam.point x.pt := rfl

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S₀ : Surface K 𝔾 Lam.Point}

theorem CMPoint.toLam_injective : Function.Injective toLam := by
  rintro ⟨_⟩ ⟨_⟩ e
  obtain ⟨δ, a, b⟩ := Quotient.exact (s := Lam.Point.setoid) e
  exact Quotient.sound (s := CMPoint.setoid) ⟨δ, a, Special.ext b⟩

theorem Surface.Spreads.isGeneric {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {c : CMPoint →[𝔾] P} {H}
    (h : S.Spreads c H) : Weil.IsGeneric (S.generic.comap c) where
  smul g := tendsto_comap_iff.2 (((S.tendsto_smul_generic g).comp tendsto_comap).congr fun y => (map_smul c g y).symm)
  cover := fun _ ⟨_, m, l⟩ => (h.cover m).imp fun _ k y => (k.2 y).imp fun _ a => ⟨a.1, l (by simpa using a.2)⟩

theorem Lam.spreads_toLam (h : S₀.frames = Lam.frames K) : S₀.full.Spreads CMPoint.toLam (.range G.toGt) := ((spreads h).comp CMPoint.toLam).full

theorem Lam.isGeneric (h : S₀.frames = Lam.frames K) : Weil.IsGeneric (S₀.full.generic.comap CMPoint.toLam) := (spreads_toLam h).isGeneric

variable (K) in
theorem Lam.eventually_hasGrids : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ S₀ : Surface K 𝔾 Lam.Point, S₀.frames = Lam.frames K → S₀.nhd = V →
    S₀.HasGrids CMPoint.toLam := (eventually_grids K).mono fun V h S₀ f e ψ s => by
  obtain ⟨δ, p, w, h⟩ := h ψ (e ▸ s)
  refine ⟨δ, p, w, fun t q T m l => ?_⟩
  have y : CMPoint := Special.point Classical.ofNonempty
  obtain ⟨n, u, a, b⟩ := h t q _ l y.toLam
  exact ⟨n, (u · • y), a, by simpa using b T (f ▸ m) le_rfl⟩

namespace Surface.AtGeneric
variable (X : S₀.AtGeneric)

def cm : CMPoint →[𝔾] X.P := X.e.pt.comp CMPoint.toLam

theorem spreads (h : S₀.frames = Lam.frames K) : X.S.Spreads X.cm (.range G.toGt) := X.e.spreads X.image_eq (Lam.spreads_toLam h)

theorem isGeneric (h : S₀.frames = Lam.frames K) : Weil.IsGeneric (X.S.generic.comap X.cm) := (X.spreads h).isGeneric

theorem dense_G (h : S₀.frames = Lam.frames K) (y : CMPoint) : ∃ᶠ x in X.S.generic, ∃ g : G, x = (G.toGt g : 𝔾) • X.cm y :=
  ((X.spreads h).dense y).mono fun _ => Set.exists_range_iff.1

theorem grids (h : S₀.HasGrids CMPoint.toLam) : X.S.HasGrids X.cm := X.e.hasGrids X.image_eq h.full

theorem separates (h : S₀.frames = Lam.frames K) {y : CMPoint} {g : 𝔾} (n : g • y ≠ y) :
    ∀ T ∈ X.S.frames, ∀ᶠ α in thin 𝔾, T.K (X.cm y) α ⊔ T.K (X.cm (g • y)) α = T.space := by
  rw [X.image_eq]; rintro _ ⟨U, m, rfl⟩
  have ⟨T, t, c⟩ := m
  filter_upwards [Lam.thin_two_area_le_excess_inf (g := g) (x := y.toLam) (by simpa using CMPoint.toLam_injective.ne n) (h ▸ t)] with α l
  rw [← le_div_iff₀' T.unit_pos, ← c.excess_div_unit_eq_of_isCopy₂ (.inf (.K ⟨(), rfl, rfl⟩ _ α) (.K ⟨(), rfl, rfl⟩ _ α)), le_div_iff₀' U.unit_pos] at l
  have e : U.K y.toLam α ⊔ U.K (g • y.toLam) α = U.space := eq_of_le_of_rk_le (by simp) <| by
    have a := U.excess_space_le₂ y.toLam α; have b := U.excess_space_le₂ (g • y.toLam) α
    rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (by simp [inf_le_of_left_le])] at a b l
    linarith [rk_sup_add_inf (U.K y.toLam α) (U.K (g • y.toLam) α)]
  rw [cm, MulActionHom.comp_apply, MulActionHom.comp_apply, X.e.K_eq m, X.e.K_eq m, X.e.space_eq m, ← e]; simp

end Surface.AtGeneric
end SteinbergRankThree
