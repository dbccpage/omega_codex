import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Flatness
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Dimension

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {X : Frame K P} {Y J : K.Mod Unit} {c l θ Λ ε : ℝ} {τ : Kind}

namespace Frame.Valid
variable (x : X.Valid) (𝓢)
include x

theorem cost_len_add_lenShare_eq_mul (l Λ : ℝ) (Y J) :
    ValuedField.len Y J + Λ * X.κ * 𝓢.g.lenShare (X.vanish fun _ => l) J = (X.len Y J + Λ * X.share 𝓢.g (fun _ => l) J) * (X.κ * X.rank) := by
  rw [x.len_eq, x.lenShare_eq]; ring

theorem hull_le (l Λ : ℝ) (Y J) (w : Y ≲ J := by within) (v : J ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) :
    X.hull 𝓢 l Λ Y ≤ X.len Y J + Λ * X.share 𝓢.g (fun _ => l) J := by
  have := x.κ_pos
  have u : J ≲ᵤ X.vanish fun _ => l := .vanish (.const l) v
  rw [hull, div_le_iff₀ x.unit_pos, ← x.cost_len_add_lenShare_eq_mul]
  exact (𝓢.g.lenHull_le_inf _ Y _ J).trans (by gcongr; exact inf_le_right)

theorem le_hull (h : ∀ J ≤ Y, Y ≲ J → c ≤ X.len Y J + Λ * X.share 𝓢.g (fun _ => l) J) : c ≤ X.hull 𝓢 l Λ Y :=
  (le_div_iff₀ x.unit_pos).2 <| 𝓢.g.le_lenHull fun J i w => x.cost_len_add_lenShare_eq_mul .. ▸ mul_le_mul_of_nonneg_right (h J i w) x.unit_pos.le

theorem hull_le_share (l Λ : ℝ) (Y) (v : Y ≲ X.lat := by within) (p : 0 ≤ Λ := by positivity) : X.hull 𝓢 l Λ Y ≤ Λ * X.share 𝓢.g (fun _ => l) Y := by
  simpa [Frame.len] using x.hull_le 𝓢 l Λ Y Y

end Frame.Valid

namespace Frames
variable (𝓕 : Frames 𝓢)

theorem eventually_sublattice {p : Frame K P × K.Mod Unit → Prop} (h : ∀ᶠ y in 𝓕.deep τ, p y) : ∀ᶠ y in 𝓕.complete τ, ∀ J ≤ y.2, y.2 ≲ J → p (y.1, J) := by
  obtain ⟨η, e, h⟩ := 𝓕.eventually_deep.1 h
  filter_upwards [(𝓕.tendsto_frames τ).eventually h, 𝓕.eventually_holds τ e] with y h ⟨x, k⟩ J i w
  exact h J (i.trans k.le) (k.within.trans w) ((x.defect_mono 𝓢 i le_rfl le_rfl (by within [k.le])).trans k.defect)

variable (v : τ.Valid) (p : 0 ≤ θ)
include v p

theorem le_hull_of_le (pos : 0 < Λ) (h : ∀ t ∈ Set.Icc 0 θ, c ≤ t * 𝓕.dim τ t + Λ * (θ - t)) (e : 0 < ε) :
    ∀ᶠ y in 𝓕.complete τ, c - ε ≤ y.1.hull 𝓢 (τ.k + θ) Λ y.2 := by
  have := 𝓕.le_len_add v (le_add_of_nonneg_right p) (b := 𝓕.colength τ + c) pos (by simpa [colength_raise, add_assoc] using h) (half_pos e)
  filter_upwards [𝓕.eventually_sublattice this, 𝓕.eventually_holds τ (half_pos e)] with y h ⟨x, k⟩
  exact x.le_hull 𝓢 fun J i w => by linarith [h J i w, k.len, x.len_triangle _ _ _ k.within w]

theorem exists_len_le (e : 0 < ε) :
    ∀ᶠ y in 𝓕.complete τ, ∃ R, Lies y.1.sites R ∧ y.1.Holds 𝓢 τ.m (τ.k + θ) (𝓕.colength (τ.raise θ)) ε R ∧ y.1.len y.2 R ≤ θ * 𝓕.dim τ θ + ε := by
  obtain ⟨η, η0, h⟩ := 𝓕.colength_le v (half_pos e)
  have ex := 𝓕.eventually_exists (v.raise p) ((𝓕.eventually_holds _ (half_pos η0)).and (𝓕.eventually_holds _ (half_pos e)))
  filter_upwards [(𝓕.tendsto_frames τ).eventually (h.and ex), 𝓕.eventually_holds τ (half_pos η0)] with ⟨X, Y⟩ ⟨h, R, o, ⟨_, r⟩, _, r'⟩ ⟨x, y⟩
  have := y.le; have := r.le; have := r.within; have := r.defect; have := r'.len; have := y.defect
  simp only [Kind.raise_m, Kind.raise_k] at *
  refine ⟨R, o, r'.mono (by linarith), ?_⟩
  linarith [x.len_sup_add y.le r.le r.within, 𝓕.colength_raise τ θ, h (Y ⊔ R) (sup_le y.le r.le) (by within) <| by
    linarith [x.defect_sup_le 𝓢 τ.m τ.k Y R, x.defect_mono 𝓢 (le_refl R) (le_refl τ.m) (le_add_of_nonneg_right p : τ.k ≤ _)]]

theorem hull_le_dim (q : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ y in 𝓕.complete τ, y.1.hull 𝓢 (τ.k + θ) Λ y.2 ≤ θ * 𝓕.dim τ θ + ε := by
  obtain ⟨η, η0, h⟩ := exists_pos_mul_lt e (1 + Λ)
  filter_upwards [𝓕.exists_len_le v p η0, 𝓕.eventually_holds τ e] with y ⟨R, _, r, l⟩ ⟨x, k⟩
  have := k.le; have := r.le; have := r.within
  linarith [x.hull_le 𝓢 (τ.k + θ) Λ y.2 R, mul_le_mul_of_nonneg_left ((x.gauss_le 𝓢 τ.m (τ.k + θ) R).trans r.defect) q]

variable [Counted 𝓢]

theorem le_hull' (pos : 0 < Λ) (h : Λ ≤ 𝓕.vol τ) (e : 0 < ε) : ∀ᶠ y in 𝓕.complete τ, Λ * θ - ε ≤ y.1.hull 𝓢 (τ.k + θ) Λ y.2 :=
  𝓕.le_hull_of_le v p pos (fun t m => by
    rcases m.1.eq_or_lt with rfl | q
    exacts [by simp, by linarith [mul_le_mul_of_nonneg_left (h.trans (𝓕.vol_le v q)) m.1]]) e

theorem generates (pos : 0 < 𝓕.vol τ) (e : 0 < ε) : ∀ᶠ y in 𝓕.complete τ, θ - ε ≤ y.1.share 𝓢.g (fun _ => τ.k + θ) y.2 := by
  filter_upwards [𝓕.le_hull' v p pos le_rfl (mul_pos pos e), 𝓕.eventually_holds τ e] with y h ⟨x, k⟩
  exact le_of_mul_le_mul_left ((mul_sub ..).trans_le (h.trans (x.hull_le_share 𝓢 _ _ _ (by within [k.le]) pos.le))) pos

theorem tendsto_hull (pos : 0 < Λ) (h : 𝓕.vol (τ.raise θ) ≤ Λ) : Tendsto (fun y => y.1.hull 𝓢 (τ.k + θ) Λ y.2) (𝓕.complete τ) (𝓝 (θ * 𝓕.dim τ θ)) :=
  (nhds_basis_Icc_pos _).tendsto_right_iff.2 fun ε e => (𝓕.le_hull_of_le v p pos (fun t m =>
    (𝓕.slope_le_vol v m.1 m.2).trans (by gcongr; exact sub_nonneg.2 m.2)) e).and (𝓕.hull_le_dim v p pos.le e)

theorem len_le_share (pos : 0 < Λ) (h : 𝓕.vol (τ.raise θ) ≤ Λ) (e : 0 < ε) : ∃ η > 0, ∀ᶠ y in 𝓕.complete (τ.raise θ), ∀ J ≤ y.1.lat,
    y.1.defect 𝓢 τ.m τ.k J ≤ η → y.1.len J y.2 ≤ Λ * y.1.share 𝓢.g (fun _ => τ.k + θ) J + ε := by
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt e (2 + Λ)
  obtain ⟨η, η0, h⟩ := 𝓕.eventually_deep.1 <| 𝓕.le_len_add v (le_add_of_nonneg_right p) (b := 𝓕.colength (τ.raise θ)) pos (fun t m => by
    rw [add_sub_cancel_left] at m ⊢; simp only [colength_raise]
    linarith [𝓕.slope_le_vol v m.1 m.2, mul_le_mul_of_nonneg_right h (sub_nonneg.2 m.2)]) δ0
  refine ⟨η / 2, half_pos η0, ?_⟩
  filter_upwards [(𝓕.tendsto_frames (τ.raise θ)).eventually h, 𝓕.eventually_holds _ (half_pos η0), 𝓕.eventually_holds _ δ0] with ⟨X, R⟩ h ⟨x, r⟩ ⟨_, r'⟩ J j d
  have := r.le; have := r.within; have := r.defect; have := r'.len; have small := r'.defect
  simp only [Kind.raise_m, Kind.raise_k] at *
  have share := (x.share_sup_le 𝓢.g (fun _ => τ.k + θ) J R).trans (add_le_add le_rfl ((x.gauss_le 𝓢 τ.m _ R).trans small))
  linarith [x.len_sup_add j r.le r.within, mul_le_mul_of_nonneg_left share pos.le, h (J ⊔ R) (sup_le j r.le) (by within) <| by
    linarith [x.defect_sup_le 𝓢 τ.m τ.k J R, x.defect_mono 𝓢 (le_refl R) (le_refl τ.m) (le_add_of_nonneg_right p : τ.k ≤ _)]]

end Frames
end RankTwoForms.Heights.Complete
