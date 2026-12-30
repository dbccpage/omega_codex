import Gln.GaussianModel.RankTwo.MainComponent.RaisingExponents.LatticeCost
import Gln.GaussianModel.RankTwo.MainComponent.Basic.SeparatingLattice
import Gln.GaussianModel.RankTwo.MainComponent.Basic.ConstantExponents

noncomputable section
namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N : Fam K P I} {S : I → Set Site}
  {Y : I → K.Mod Unit} {m : Level} {a b c k t x y φ δ : ℝ} {p : (I → Samp K P) → ℝ → ℝ → Prop}

theorem Stock.latticeBound_of_large_first_degree (s : 𝓢.Stock 𝒰 κ p) (hm : 0 ≤ m) (q : 0 < δ) : ∀ᶠ a in atTop, ∀ ⦃N S Y b φ⦄, p (Fam.familySample N) a b → N.IsSupportedOn S → (∀ i, (S i).Countable) →
    (∀ i, Lies (S i) (Y i)) → Y ≤ N.lat →
    (∀ᶠ i in 𝒰, ∃ᶠ C in 𝓢.grids.filter, ∃ r, (𝓢.grids.mean fun ω => C.rowLen (N.ker i) (Y i) (m (𝓢.base ω)) r ω) ≤ φ * 𝓢.w (N.familySample i).rank) →
    𝓢.ShareReducibleByLength 𝒰 κ N S Y m ((1 + δ) * ((1 + δ) * a) * φ) δ := by
  obtain ⟨C, H⟩ := s.exists_sublattice hm (ε := δ ^ 2 / (3 + 2 * δ)) (by positivity)
  filter_upwards [eventually_ge_atTop C, eventually_gt_atTop 0] with a ha _ N S Y b φ h o cS y l row
  obtain ⟨B, pB, hB, u⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (C - b)).and (eventually_ge_atTop (b / δ)))).exists
  obtain ⟨X, v, h'⟩ := s.mirror h pB
  obtain ⟨V, T, cT, d, o', -, rfl⟩ := Fam.exists_fresh X cS
  rw [← o.familySample_mul (o'.mono d)] at h'
  refine latticeBound_of_interpolating_cuts 𝓢.plane_pt (s.flat h).scaled v.toEven v.plain o o' cS cT d y l pB (by positivity) q row fun Z j z => ?_
  refine ShareReducibleByLength.mono (H h' ha (by linarith) ((o.mono le_sup_left).mul (o'.mono le_sup_right)) (fun i => Class.inf _ (Lies.inl (z i)) (Lies.inr (o'.lies i)))
    (Fam.inf_le_lat (j.trans l) V)) (s.flat h').scaled ?_ le_rfl
  have := (s.flat h).share_nonneg (𝒰 := 𝒰) (j.trans l) m
  rw [v.share_mul o (o'.mono d) z (j.trans l)]; gcongr ?_ * _
  linear_combination a * (div_le_iff₀ q).1 u

variable [Unbounded (𝒰 : Filter I)] [Rows 𝓢 𝒰]

theorem IsFrame.dim_le_mul_share (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (g : 𝓢.Has 𝒰 N Y 0 k) (hk : 0 ≤ k) (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u : ∀ Λ, 0 < m Λ → m Λ + a - k ≤ x ∧ m Λ + b - k ≤ y) : 𝓢.dim 𝒰 κ N Y m 0 ≤ x * y * 𝓢.share 𝒰 N Y m := by
  have n := h.flat
  obtain ⟨p, s, h⟩ := h
  obtain ⟨S, cS, o, l⟩ := N.exists_on Y
  refine (dim_le_of_latticeBound (S := S) n.scaled g.le (fun δ => (1 + δ) * ((1 + δ) ^ 3 * (y + δ)) * (x * 𝓢.share 𝒰 N Y m + δ)) fun δ q => ?_).trans_eq (by ring)
  set ε := δ ^ 2 / (3 + 2 * δ)
  obtain ⟨η, _, h₁, h₂, h₃⟩ := ((eventually_le_nhds q).and ((eventually_le_nhds (show 0 < ε by positivity)).and
    (eventually_le_nhds (show 0 < δ * ε by positivity)))).exists_gt
  obtain ⟨A, pA, hA, H⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop (a / δ)).and <|
    (tendsto_atTop_add_const_left _ a tendsto_id).eventually (s.latticeBound_of_large_first_degree hm ‹0 < η›)).exists
  obtain ⟨X, v, h'⟩ := s.block h pA
  obtain ⟨V, T, cT, d, o', -, rfl⟩ := Fam.exists_fresh X cS
  rw [← o.familySample_mul (o'.mono d)] at h'
  have n' := s.flat h'
  have hb : ∀ᶠ C in 𝓢.grids.swap.filter, ∀ ω r c, 𝓢.plane (C.pt ω r c) = 𝓢.base ω := eventually_map.2 (𝓢.plane_pt.mono fun _ h ω r c => h ω c r)
  refine latticeBound_of_interpolating_cuts hb n.scaled v.toEven v.plain.swap o o' cS cT d l g.le pA (by positivity) q
    (rowLen_le_share hb n.toEven g.le hx (fun Λ z => ⟨_, (u Λ z).1, Rows.columns n.toRect g hk z.le⟩) (by linarith)) fun Z j z => ?_
  have g' := (g.of_le n.toEven j).mul_lat v.toEven o (o'.mono d) z
  refine (H h' ((o.mono le_sup_left).mul (o'.mono le_sup_right)) (fun i => (cS i).union (cT i)) (fun i => Class.inf _ (Lies.inl (z i)) (Lies.inr (o'.lies i))) g'.le
    (rowLen_le_share 𝓢.plane_pt n'.toEven g'.le hy (fun Λ z => ⟨_, (u Λ z).2, Rows.rows n'.toRect g' hk z.le⟩) (lt_add_of_pos_right _ ‹0 < η›))).mono n'.scaled ?_ h₂
  have s := n.share_nonneg (𝒰 := 𝒰) (j.trans g.le) m
  have := n.fst_pos
  rw [← Pi.inf_def, v.share_mul o (o'.mono d) z (j.trans g.le), id]
  calc _ ≤ (1 + δ) * ((1 + δ) * (A * δ + A)) * ((y + δ) * (𝓢.share 𝒰 N Z m + ε)) := by
        gcongr (1 + ?_) * ((1 + ?_) * (?_ + _)) * ?_
        exacts [(div_le_iff₀ q).1 hA, by linarith [mul_nonneg q.le s, show 0 ≤ y * ε by positivity]]
    _ = _ := by ring

variable [Maximum 𝓢 𝒰]

theorem IsFrame.dim_le_row (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (l : Y ≤ N.lat) (hm : ∀ Λ, m Λ ∈ Set.Icc 0 t) (row : ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ᶠ C in 𝓢.grids.filter, ∃ r,
    (𝓢.grids.mean fun ω => C.rowLen (N.ker i) (Y i) (m (𝓢.base ω)) r ω) ≤ (c + ε) * 𝓢.w (N.familySample i).rank) : 𝓢.dim 𝒰 κ N Y m 0 ≤ (a + t) * c := by
  have n := h.flat
  obtain ⟨S, cS, o, y⟩ := N.exists_on Y
  have := n.fst_pos; have := n.snd_pos; have : 0 ≤ t := (hm default).1.trans (hm _).2
  refine (dim_le_of_latticeBound (S := S) n.scaled l (fun δ => (1 + δ) * ((1 + δ) * (a + t)) * (c + δ)) fun δ q => ?_).trans_eq (by ring)
  have pB : 0 < (b + t) / δ := by positivity
  obtain ⟨X, v, h'⟩ := h.exists_snd pB
  obtain ⟨V, T, cT, d, o', -, rfl⟩ := Fam.exists_fresh X cS
  rw [← o.familySample_mul (o'.mono d)] at h'
  refine latticeBound_of_interpolating_cuts 𝓢.plane_pt n.scaled v.toEven v.plain o o' cS cT d y l pB (by positivity) q (row δ q) fun Z j z => ?_
  have l' := Fam.inf_le_lat (j.trans l) V
  have w := (o.mono le_sup_left).mul (o'.mono le_sup_right)
  obtain ⟨J, k, g, u, -, -, s⟩ := h'.sized.exists_dim l' m 0
  refine ⟨J, k, fun i => s i _ (Class.inf _ (Lies.inl (z i)) (Lies.inr (o'.lies i))) (w.source i) (w.kernel i), g.points.trans_le (by positivity),
    u.weaken h'.flat.scaled ?_⟩
  grw [h'.dim_le_mul_share (x := a + t) (y := b + (b + t) / δ + t) (has_zero l') le_rfl (fun Λ => (hm Λ).1) (by positivity) (by positivity)
    fun Λ _ => by constructor <;> linarith [(hm Λ).2], v.share_mul o (o'.mono d) z (j.trans l), ← show 0 ≤ δ ^ 2 / (3 + 2 * δ) by positivity]
  apply le_of_eq; field_simp; ring

theorem IsFrame.dim_le_density (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (g : 𝓢.Has 𝒰 N Y 0 k) (hk : 0 ≤ k) (hm : 0 ≤ m) (u : m ≤ t) :
    𝓢.dim 𝒰 κ N Y m k ≤ density a b k t * 𝓢.share 𝒰 N Y m := by
  have := h.sized.dim_of_has g m 0
  rw [sup_of_le_left hm, max_eq_right hk] at this
  exact this.trans_le <| h.dim_le_mul_share g hk hm (posPart_nonneg _) (posPart_nonneg _) fun Λ _ => by
    constructor <;> exact le_trans (by linarith [show m Λ ≤ t from u Λ]) (le_posPart _)

end RankTwoForms.Component.Surface
