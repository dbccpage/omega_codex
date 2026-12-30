import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Multiplicities
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.FinitePrecisionModules

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology

variable {K : Lin} [Tensor K] {P α : Type} {X : Frame K P} {V : Space K P} {l Λ Λ' : ℝ}

def girth (V : Space K P) : ℝ := rk V.source / V.rank

theorem rank_le_source [Nonempty P] (v : V.Valid) : V.rank ≤ rk V.source := v.rank_eq (Classical.arbitrary P) ▸ excess_le_rk₂ ..

theorem one_le_girth [Nonempty P] (v : V.Valid) : 1 ≤ girth V := (one_le_div v.rank_pos).2 (rank_le_source v)

variable [ValuedField K] (𝓢 : Surface K P) {Y Y' J : K.Mod Unit}

structure Off (T : Set Site) (y : Frame K P × K.Mod Unit) : Prop where
  disjoint : Disjoint T y.1.sites
  lies : Lies y.1.sites y.2

theorem Off.mono {S T : Set Site} {y : Frame K P × K.Mod Unit} (h : Off T y) (l : S ⊆ T) : Off S y := ⟨h.1.mono_left l, h.2⟩

abbrev padHull (V : Space K P) (l Λ : ℝ) (y : Frame K P × K.Mod Unit) : ℝ := (V • y.1).hull 𝓢 l Λ (V.lat * y.2)

theorem padHull_one (X : Frame K P) (Y) : padHull 𝓢 1 l Λ (X, Y) = X.hull 𝓢 l Λ Y := by simp [padHull, Space.lat]

namespace Frame

def rel (X : Frame K P) (l Λ : ℝ) (Y : K.Mod Unit) : K.Mod Unit := 𝓢.g.lenMinimiser (Λ * X.κ) Y (X.vanish fun _ => l)

@[simps] def module (X : Frame K P) (V : α → Space K P) (l : ℝ) (Λ : Option α → ℝ) (Y : K.Mod Unit) : FinModule K (Option α) Unit :=
  ⟨Y, (·.elim (X.rel 𝓢 l (Λ none) Y) fun i => (V i • X).rel 𝓢 l (Λ (some i)) ((V i).lat * Y) ⊔ X.rel 𝓢 l (Λ none) Y), X.κ * X.rank⟩

theorem len_pad (v : V.Valid) (Y J) (w : Y ≲ J := by within) (y : Lies V.sitesᶜ Y := by sites) (j : Lies V.sitesᶜ J := by sites) :
    (V • X).len (V.lat * Y) (V.lat * J) = girth V * X.len Y J := by
  have := v.lies
  rw [Frame.len, len_mul_right .., fibreRank_lat, κ_smul, toSpace_smul, Space.mul_rank, mul_left_comm, mul_div_mul_comm]; rfl

namespace Valid
variable (x : X.Valid)
include x

theorem isLenMinimiser (l Λ : ℝ) (Y) (w : Y ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) :
    𝓢.g.IsLenMinimiser (Λ * X.κ) Y (X.vanish fun _ => l) (X.rel 𝓢 l Λ Y) := 𝓢.g.isLenMinimiser _ _ _ (.vanish (.const l) w) (mul_nonneg p x.κ_pos.le)

theorem hull_eq_rel (l Λ : ℝ) (Y) (w : Y ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) :
    X.hull 𝓢 l Λ Y = X.len Y (X.rel 𝓢 l Λ Y) + Λ * X.share 𝓢.g (fun _ => l) (X.rel 𝓢 l Λ Y) := by
  rw [hull, ← (x.isLenMinimiser 𝓢 l Λ Y).eq, x.cost_len_add_lenShare_eq_mul, mul_div_cancel_right₀ _ x.unit_pos.ne']

theorem hull_nonneg (l Λ : ℝ) (Y) (w : Y ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) : 0 ≤ X.hull 𝓢 l Λ Y :=
  div_nonneg (𝓢.g.lenHull_nonneg _ _ (.vanish (.const l) w) (mul_nonneg p x.κ_pos.le)) x.unit_pos.le

theorem lies_rel (l Λ : ℝ) (o : Lies X.sites Y) (w : Y ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) : Lies X.sites (X.rel 𝓢 l Λ Y) :=
  𝓢.g.lies_lenMinimiser _ x.countable o (fun z => Lies.vanish x.lies (x.kernel_on z)) (.vanish (.const l) w) (mul_nonneg p x.κ_pos.le)

theorem mul_share_rel_le (l Λ Λ' : ℝ) (Y) (w : Y ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) (q : 0 ≤ Λ' := by positivity) :
    (Λ - Λ') * X.share 𝓢.g (fun _ => l) (X.rel 𝓢 l Λ Y) ≤ X.hull 𝓢 l Λ Y - X.hull 𝓢 l Λ' Y := by
  have m := x.isLenMinimiser 𝓢 l Λ Y
  linarith [x.hull_eq_rel 𝓢 l Λ Y, x.hull_le 𝓢 l Λ' Y _ m.within (by within [m.le])]

theorem len_rel_le (l Λ : ℝ) (i : J ≤ Y) (w : Y ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) :
    X.len J (X.rel 𝓢 l Λ Y) ≤ Λ * X.share 𝓢.g (fun _ => l) J := by
  have := x.κ_pos; have : Y ≲ᵤ X.vanish fun _ => l := .vanish (.const l) w
  refine (div_le_iff₀ x.unit_pos).2 (((x.isLenMinimiser 𝓢 l Λ Y).len_le i).trans ?_)
  grw [𝓢.g.lenShare_quot_le (X.vanish fun _ => l) J _, x.lenShare_eq]; linarith

theorem hull_le_hull (l : ℝ) (o : Λ ≤ Λ') (Y Y') (v : Y ≲ Y' := by within) (w : Y' ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) :
    X.hull 𝓢 l Λ Y ≤ X.hull 𝓢 l Λ' Y' + X.len Y Y' := by
  have q := p.trans o; have ⟨_, _, _⟩ := x.isLenMinimiser 𝓢 l Λ' Y'
  linarith [x.hull_eq_rel 𝓢 l Λ' Y', x.hull_le 𝓢 l Λ Y (X.rel 𝓢 l Λ' Y'), x.len_triangle Y Y' (X.rel 𝓢 l Λ' Y'),
    mul_le_mul_of_nonneg_right o (x.share_nonneg 𝓢.g (fun _ => l) (X.rel 𝓢 l Λ' Y'))]

theorem hull_le_of_le (l : ℝ) (o : Λ ≤ Λ') (i : Y ≤ Y') (w : Y' ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) : X.hull 𝓢 l Λ Y ≤ X.hull 𝓢 l Λ' Y' := by
  simpa [Frame.len, len_of_le i] using x.hull_le_hull 𝓢 l o Y Y'

theorem padHull_le (v : V.Valid) (o : Off V.sites (X, Y)) (i : Y ≤ X.lat) (l Λ : ℝ) (p : 0 ≤ Λ := by positivity) :
    padHull 𝓢 V l Λ (X, Y) ≤ girth V * X.hull 𝓢 l Λ Y := by
  obtain ⟨d : Disjoint V.sites X.sites, y : Lies X.sites Y⟩ := o
  have ⟨j, w, _⟩ := x.isLenMinimiser 𝓢 l Λ Y; have o := x.lies_rel 𝓢 l Λ y; have := v.lies; have := 𝓢.g.nonempty
  refine ((x.smul v d).hull_le 𝓢 l Λ _ (V.lat * X.rel 𝓢 l Λ Y) (Within.mul (.refl _) w) (.of_le (Space.mul_le_lat v x.1 d le_rfl (j.trans i) v.lies o))).trans ?_
  rw [len_pad v .., x.hull_eq_rel 𝓢 l Λ Y, toSpace_smul, Space.share_mul_left v x.1 d _ _ (by sites), mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left (mul_nonneg p (x.share_nonneg ..)) (one_le_girth v))

end Valid
end Frame

namespace Frames
variable {𝓢} (𝓕 : Frames 𝓢)

def Below (τ τ' : Kind) : Prop := τ' = τ ∨ ∃ σ : Kind, σ.Valid ∧ 0 < 𝓕.vol σ ∧ τ' = σ + τ

def hull (τ : Kind) (θ : ℝ) (V : Space K P) (Λ : ℝ) : ℝ := limUnder (𝓕.complete τ ⊓ 𝓟 {y | Off V.sites y}) (padHull 𝓢 V (τ.k + θ) Λ)

structure Pads (T : Set Site) (V : α → Space K P) : Prop where
  countable : T.Countable
  valid (i) : (V i).Valid
  sites (i) : (V i).sites ⊆ T
  pad (i) : 𝓕.Pad (V i).toSample₂

end Frames
end RankTwoForms.Heights.Complete
