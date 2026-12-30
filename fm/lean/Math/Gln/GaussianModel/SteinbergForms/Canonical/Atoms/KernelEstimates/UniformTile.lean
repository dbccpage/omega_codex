import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.KernelLelongNumber

noncomputable section
namespace SteinbergForms.Canonical.Steady
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub FilledFibreForms Cover Cover.Lengths SteinbergForms.Atom
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G J : Type} [Group G] [TopologicalSpace G] {H : DimGroup} {K : J → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
  {I O P : J → Type} {𝒰 : ∀ i, Ultrafilter (I i)} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ∀ i, ValuedPow (𝒰 i) 1 (K i)} {out : ∀ i, I i → O i}
  {b : ∀ i, O i → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : ∀ i, Filled Γ (V i) (out i) (b i)} [∀ i, MulAction H (P i)] {S : ∀ i, Variety (V i).K H (P i)}
  {pt : ∀ i, (Y i).Pt → P i} (F : ∀ i, Framed (Y i).toFibre (S i) (pt i)) {ε B : ℝ} {N : Set H}

variable (B N) in
structure Alike : Prop where
  nhd_mem : N ∈ 𝓝 1
  nhd (i) : (S i).nhd = N
  bound (i) : (S i).bound = B
  width (i j) : (F i).width = (F j).width
  slow (ψ : Cell H) : ∀ w > 0, ∀ ε > 0, ∃ κ > 0, ∀ i, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ T ∈ (S i).frames, T.width = (fun _ => t * w) ∧
    IsSlow (Y i) (t * κ) (ε * rk T.space) fun y => T.K (pt i y) (t • ψ)

namespace Alike
variable {F} (h : Alike F B N)
include h

theorem fits {t} {ψ : Cell H} (p : 0 < t) (l : ψ.supp ⊆ N) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, (F i).Fits (wt n t) (τ • ψ) := by
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty J; · simp
  exact (eventually_fits (F j) (Atom.ample_wt p) (h.nhd j ▸ l)).mono fun _ f i =>
    ⟨f.1, by simpa only [h.nhd] using f.2, by simpa only [h.bound, h.width i j] using f.3⟩

theorem controls {α : Cell H} {c} (z : (1, c) ∈ α) (e : 0 < ε) :
    ∃ κ > 0, ∀ t > 0, ∀ᶠ τ in 𝓝[>] 0, ∀ i, Controls (Y i) (τ * κ) ε t fun y => (F i).Z _ (pt i y) (τ • α) := by
  obtain ⟨δ, p, m⟩ := Cell.exists_add_mem z
  obtain ⟨ψ, pos, sub, a, a', margin⟩ := (Cell.thin_ne_zero.and ((Cell.thin_le_cell (ψ := α.lower δ) (a := c) ⟨Cell.pos z, by simpa [p.le] using m⟩).and
    ((Cell.thin_support h.nhd_mem).and (Cell.tendsto_star_thin.eventually ((Cell.thin_support h.nhd_mem).and (α.inside_lower p).margin_left))))).exists
  replace pos := Cell.area_pos.2 pos
  obtain ⟨w, w0, wide⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (B * ψ.peak i))).exists
  have vol : 0 < H.vol fun _ => w := H.vol_pos fun _ => w0
  obtain ⟨κ, k, slow⟩ := h.slow ψ w w0 (ε * ψ.area / (2 * H.vol fun _ => w)) (by positivity)
  refine ⟨κ, k, fun t t0 => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos, h.fits t0 a, h.fits t0 a'] with τ ⟨q, l⟩ f f' i
  obtain ⟨T, m, width, slow⟩ := slow i τ ⟨q, l⟩
  have star : τ • ψ.star = (τ • ψ).star := by ext; simp
  have c : (S i).Fits T (τ • ψ) := ⟨m, (f i).2, fun i => by simpa [Cell.peak_smul, width, q.le, q, h.bound, mul_left_comm B] using wide i⟩
  have := T.unit_pos
  have rank : rk T.space = T.unit * (τ ^ (2 * H.m) * H.vol fun _ => w) := by rw [T.rk_space, width, ← H.vol_smul]; rfl
  have area : (τ • ψ).area = τ ^ (2 * H.m) * ψ.area := by rw [Cell.area_smul, max_eq_left q.le]
  have jets : 0 < T.unit * (τ • ψ).area := by rw [area]; positivity
  refine controls_of_slow (F i) (f i) (star ▸ f' i) c (star ▸ (margin.mono le_rfl sub le_rfl).smul τ) (by rw [rank]; positivity) ((div_le_iff₀ jets).1 (Nat.le_ceil _)) ?_ slow
  have le := ((S i).exc_K c (pt i (Y i).gauss.mean.nonempty.some)).ge.trans ((excess_le_rk₂ ..).trans (rk_le_one _))
  grw [Nat.ceil_le_two_mul (two_inv_lt_one.le.trans ((one_le_div jets).2 le))]
  exacts [by rw [area, rank]; apply le_of_eq; field_simp, by rw [rank]; positivity]

theorem tiles (e : 0 < ε) : ∃ κ > 0, ∀ M ∈ 𝓝 (1 : H), ∀ t > 0, ∀ᶠ τ in 𝓝[>] 0, ∃ β : Cell H,
    (∀ p ∈ β, p.1 ∈ M ∧ ∀ k, p.2 k < τ) ∧ ∀ i, Controls (Y i) (τ * κ) ε t fun y => (F i).Z _ (pt i y) β := by
  obtain ⟨α, _, z, s, low⟩ := exists_centred h.nhd_mem
  obtain ⟨κ, k, con⟩ := h.controls z (half_pos e)
  refine ⟨κ, k, fun M m t p => ?_⟩
  obtain ⟨χ, _, z, sub, -⟩ := exists_centred (inter_mem h.nhd_mem m)
  obtain ⟨s', sub⟩ := Set.subset_inter_iff.1 sub
  obtain ⟨κ', k', con'⟩ := h.controls z (half_pos e)
  obtain ⟨ρ, con', f, (q : 0 < ρ)⟩ := ((con' t p).and ((h.fits p s').and self_mem_nhdsWithin)).exists
  filter_upwards [con t p, h.fits p s, Ioo_mem_nhdsGT (div_pos (mul_pos q k') k)] with τ con f' ⟨o, l⟩
  refine ⟨τ • α ⊓ ρ • χ, fun (u, a) m => ⟨sub (subset_closure ⟨_, (Cell.mem_smul.1 m.2).2⟩), fun i => (div_lt_one o).1 (low _ (Cell.mem_smul.1 m.1).2 i)⟩, fun i => ?_⟩
  exact add_halves ε ▸ ((con i).sup ((con' i).mono (mul_pos o k) ((le_div_iff₀ k).1 l.le) fun _ => le_rfl)).mono (mul_pos o k) le_rfl fun _ => Z_inf_le (F i) (f' i) (f i) _

end SteinbergForms.Canonical.Steady.Alike
