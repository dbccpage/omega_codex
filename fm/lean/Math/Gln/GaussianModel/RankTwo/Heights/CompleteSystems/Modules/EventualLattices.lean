import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.PresentationBasis
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.FrameUnitFactor
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.LatticeLimit
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.FarModuleAuxiliarySystems

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology MeasureTheory Set

variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  {𝓢 : Surface K Q.P} (𝓕 : Frames 𝓢) {τ : Kind}

theorem Frames.eventually_move {p : Frame K Q.P × K.Mod Unit → Prop} (h : ∀ᶠ y in 𝓕.complete τ, p y) : ∀ᶠ y in 𝓕.complete τ, y.1.Valid ∧
    ∀ g (U : Set Site), U.Countable → y.1.sites ⊆ U → p (⟨Space.move g { y.1.toSpace with sites := U }, y.1.κ⟩, move g y.2) := by
  obtain ⟨ε, e, h⟩ := 𝓕.eventually_complete.1 h
  filter_upwards [(𝓕.tendsto_frames τ).eventually (eventually_all h), 𝓕.eventually_holds τ e] with ⟨X, Y⟩ h ⟨x, y⟩
  refine ⟨x, fun g U c l => ?_⟩
  have v : Space.Valid { X.toSpace with sites := U } := ⟨c, On.mono x.source_on l, fun z => On.mono (x.kernel_on z) l, x.rank_eq, x.rank_pos⟩
  refine h ⟨Space.move g { X.toSpace with sites := U }, X.κ⟩ (Prod.ext (samp_move_eq_of_valid g v) rfl) ⟨valid_move g v, x.κ_pos⟩ _ ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Frame.defect, Frame.len, Space.share, vanish_move, lat_move, Weight.lenShare_move, len_move]
  exacts [(move g).mono y.le, y.within.move g, y.defect, y.len]

structure Boxes extends Pads S where
  (bound z ζ θ : ℕ → ℝ)
  {good : ℝ → ℝ → ℝ → ℕ → Prop}
  bounds : toPads.Bound Q 𝓕 bound good
  box : ℕ → Multiset Member
  index : ℕ → ℕ
  le_z (j : ℕ) : j + 1 ≤ z j
  ζ_mem (j : ℕ) : ζ j ∈ Ioc (0 : ℝ) (1 / (j + 1))
  isBox (j : ℕ) : letI ε : ℝ := 1 / (j + 1); letI i := index j
    Pads.IsBoxes S (z j) ε (box j) ∧ toPads.sys i = S.prod (box j) ∧ bound i ≤ (1 + ε) * z j ^ 2 ∧ bound i ≤ ε * price i ∧ z j ^ 2 ≤ ε * price i
  tendsto : Tendsto θ atTop (𝓝 0)
  θ_pos (k) : 0 < θ k
  le_θ : ∀ᶠ k : ℕ in atTop, 1 / (k + 1) ≤ θ k
  factor (j : ℕ) : ∀ᶠ k : ℕ in atTop, letI σ : ℝ := (k + 1) ^ 2; ∀ τ : Kind, τ.Valid → ∀ t ≥ θ k, ∀ e > 0, ∀ᶠ y in 𝓕.complete τ, Lies y.1.sites y.2 →
    HasFactor 𝓢 ((Q.near σ).plain (box j)) (θ k) (2 * (1 / (j + 1))) (z j ^ 2 * σ) (τ.k + t) ((j + 1) * σ) (t * 𝓕.dim (τ + ⟨ζ j * σ, ζ j, 0, ζ j⟩) t + e) y

variable {Q 𝓕} [Counted 𝓢]

theorem nonempty_boxes (w : Q.IsGeneric 𝓢.w) (g : Q.IsGeneric 𝓢.g) (c : 𝓕.CastelnuovoBound Q) (near : 𝓕.NearBoxes Q) : Nonempty (Boxes Q 𝓕) := by
  let flat (s : Multiset Member) (z ε c ζ θ σ : ℝ) := ∀ᶠ X in 𝓕.frames (ζ * σ) ζ, ∀ (V : Space K Q.P) C k, V.Valid → V.toSample₂ = (Q.near σ).plain s →
    Disjoint V.sites X.sites → C ≤ X.lat → Lies V.sitesᶜ C → X.share 𝓢.g (fun _ => k) C ≤ c * θ → (1 - c) * θ * (ζ ^ 2 * σ) ≤ X.hull 𝓢 (k + θ) (ζ ^ 2 * σ) C →
      (1 - ε) * θ * (z ^ 2 * σ) ≤ (V • X).hull 𝓢 (k + θ) (z ^ 2 * σ) (V.lat * C)
  obtain ⟨𝔭, bound, h⟩ := exists_pads w g c (good := fun z ε ρ n => ∃ c > 0, ∃ ζ ∈ Ioc 0 ε, ∀ θ > 0, ∀ᶠ σ in atTop, flat (box z ρ n) z ε c ζ θ σ) fun z l ε e => by
    obtain ⟨c, p, h⟩ := near ε e
    have : 0 < min ε (c * z) := by positivity
    exact (h z _ ⟨this, min_le_right ..⟩).mono fun _ h => h.mono fun _ h => ⟨c, p, _, ⟨this, min_le_left ..⟩, h⟩
  choose z le ρ n i good isBox using h.box
  choose c c0 ζ mem good using good
  have r : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨θ, pos, t, slow⟩ := exists_slow_pos fun θ p => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds p)).and <|
    (finite_Iic ⌊θ⁻¹⌋₊).eventually_all.2 fun j _ => r.eventually (good j θ p)
  refine ⟨⟨𝔭, bound, z, ζ, θ, h, _, i, le, mem, isBox, t, pos, slow.mono fun _ h => h.1, fun j => ?_⟩⟩
  filter_upwards [slow, (tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall pos⟩))).eventually_ge_atTop j]
    with k h l τ v t o e e0
  have := (mem j).1; have : 0 < z j := lt_of_lt_of_le (by positivity) (le j)
  exact 𝓕.hasFactor (r := (S.prod (box (z j) (ρ j) (n j))).rank) (by positivity) ‹_› v
    (rank_plain (Q.near _).on_value (Q.near _).rk_value _) (rank_prod_pos ..) (c0 j) (by positivity) (by positivity) e0 (pos k) o
    (by positivity) (by rw [mul_right_comm (ζ j), ← sq]; exact h.2 j l)

variable (𝔟 : Boxes Q 𝓕) {φ : Lattices.Lat → ℝ} {v : ℝ} {θ₀ : ℕ → ℝ} {cheap : ℕ → ℝ → ℝ → ℝ → (ℕ → K.Sub (Unit ⊕ Unit)) → Prop} (c : Choice 𝔟.toPads Q 𝓕 φ v θ₀ cheap)

namespace Choice
variable {𝔟}

theorem r_pos (k) : 0 < c.r k := one_pos.trans_le (c.one_le k)

structure Bounded (Θ : ℕ → ℝ) (k m : ℕ) (ε u ρ : ℝ) (A : Samp K Q.P) : Prop where
  pad : ∀ i < m, ((c.V k i).toSample₂ * A).hullAt 𝓢.g (Θ i) (2 * 𝔟.price i * (u / ρ)) ≤ (𝔟.bound i + ε * 𝔟.price i) * u * (𝔟.sys i).rank
  factor : ∀ j < m, ∃ C : Samp K Q.P, ∃ κ > 0, ∃ r > 0, (∀ x, C.rank x = r) ∧
    (C * (Q.near (c.r k ^ 2)).plain (𝔟.box j)).BalancedAt 𝓢.g (𝔟.θ k) (2 * (1 / (j + 1))) (𝔟.z j ^ 2 * κ) ∧
    (A * C).hullAt 𝓢.g (c.θ k) ((j + 1) * κ) ≤ (𝓕.dim (c.kind k + ⟨𝔟.ζ j * c.r k ^ 2, 𝔟.ζ j, 0, 𝔟.ζ j⟩) (c.θ k) / c.r k ^ 2 + ε * (j + 1)) * (κ * (ρ * r))

theorem exists_depths : ∃ Θ : ℕ → ℝ, ∀ i, 0 < Θ i ∧ ∀ᶠ k in atTop, ∀ᶠ y in 𝓕.complete (c.kind k), Off 𝔟.sites y →
    padHull 𝓢 (c.V k i) ((c.kind k).k + Θ i) (2 * 𝔟.price i * c.r k ^ 2) y ≤ Θ i * 𝔟.bound i * c.r k ^ 2 := by
  choose Θ mem y p h using 𝔟.bounds.hull
  refine ⟨Θ, fun i => ⟨(mem i).1, ?_⟩⟩
  filter_upwards [((tendsto_pow_atTop two_ne_zero).comp c.tendsto_r).eventually (h i), c.vol, c.thin _ (p i)] with k h vol thin
  have := c.n_mem k; have := sq_nonneg (c.r k)
  exact h _ vol.1 ⟨by simp; nlinarith [(c.n_mem k).1], by simp; nlinarith [(c.n_mem k).2]⟩ rfl thin.1 thin.2 _ (c.pads k i)

variable (pv : 0 < v) (slow : 𝔟.θ ≤ᶠ[atTop] θ₀)
include pv slow

theorem eventually_stage : ∃ Θ : ℕ → ℝ, (∀ i, 0 < Θ i) ∧ ∀ m, ∀ ε ∈ Ioc 0 1, ∀ᶠ k in atTop, ∀ᶠ y in 𝓕.complete (c.kind k), Off 𝔟.sites y → ∃ n M,
    Based 𝓢.g 𝔟.sites (c.V k) (c.Ψ k) (c.Λ k · * c.r k ^ 2) m (c.μ k * c.r k ^ 2) (c.θ k) (24 * ε) y.1 y.2 n M ∧
      c.Bounded Θ k m (24 * ε) (c.r k ^ 2 * y.1.κ * M.rank) M.rank M.toSample₂ := by
  obtain ⟨Θ, pad⟩ := c.exists_depths
  refine ⟨Θ, fun i => (pad i).1, fun m ε e => ?_⟩
  have e0 := e.1
  filter_upwards [c.vol, c.raise _ (half_pos (mul_pos e0 pv)), c.alike m _ (pow_pos e0 2), slow.trans c.deep, c.tendsto_r.eventually_ge_atTop (2 / ε),
    (finite_Iio m).eventually_all.2 fun i _ => (pad i).2.and ((c.tendsto.eventually (ge_mem_nhds (pad i).1)).and (𝔟.factor i))]
    with k ⟨valid, vol, μ₁, μ₂⟩ raise alike deep large all
  have r0 := c.r_pos k; have θ0 := (c.θ_mem k).1; have μ0 := pv.trans_le μ₁; have σ0 := pow_pos r0 2; have d0 := mul_pos μ0 σ0
  have et := mul_pos e0 θ0
  rw [← c.r_eq] at all
  filter_upwards [alike, 𝓕.eventually_holds _ et, 𝓕.le_hull' valid θ0.le d0 vol.ge (mul_pos et d0),
    𝓕.hull_le_dim (Λ := 4 * c.r k ^ 2) valid θ0.le (by positivity) (half_pos (mul_pos et d0)),
    (𝓕.tendsto_frames _).eventually ((𝓕.unit_le valid.a valid.b).and (((𝓕.tendsto_κ valid.a valid.b).const_mul_atTop d0).eventually_ge_atTop 2)),
    (finite_Iio m).eventually_all.2 fun i l => (all i l).1.and ((all i l).2.2 _ valid _ deep _ (mul_pos et σ0))]
    with ⟨X, Y⟩ alike ⟨x, y⟩ lo hi ⟨small, big⟩ each off
  have i := y.le; have d := y.defect; dsimp only at *
  have κ0 := x.κ_pos; have u0 := x.unit_pos
  obtain ⟨n, M, stage, -, hull⟩ := exists_based (V := c.V k) (Λ := (c.Λ k · * c.r k ^ 2)) (Ψ := c.Ψ k) (Λ₀ := 4 * c.r k ^ 2) x i off 𝔟.countable
    (fun i => ⟨(c.pads k i).1, (c.pads k i).sites, (c.pads k i).source, mul_nonneg ((𝔟.pos i).le.trans (c.price k i).1) σ0.le⟩) θ0 d0 e (by nlinarith)
    (le_of_mul_le_mul_left (le_trans (by
      have : c.μ k ≤ c.n k * c.C k := by nlinarith [(c.n_mem k).1, c.le_C k]
      simp only [Kind.far_a, Kind.far_b]; linarith [mul_le_mul_of_nonneg_left this (mul_pos u0 (mul_pos σ0 r0)).le]) (small.trans ((div_le_iff₀ e0).1 large))) r0)
    big ((x.gauss_le 𝓢 ..).trans d) (by linarith)
    (by linarith [mul_le_mul_of_nonneg_left ((𝓕.dim_le_vol valid θ0).trans raise) θ0.le, mul_le_mul_of_nonneg_left μ₁ (mul_pos et σ0).le]) (alike off.1 off.2)
  have ρ0 := stage.rank_pos
  refine ⟨n, M, stage, fun i l => ?_, fun j l => ?_⟩
  · have a := c.pads k i; have := 𝔟.pos i; have := a.rank_pos
    rw [mul_div_cancel_right₀ _ ρ0.ne', ← mul_assoc, ← a.rank]
    grw [hull _ a.1 (a.sites ▸ stage.disjoint) _ (all i l).2.1 _ (by positivity), (div_le_iff₀' (pad i).1).2 (((each i l).1 off).trans_eq (mul_assoc ..))]
    linarith [(by positivity : 0 ≤ ε * 𝔟.price i * c.r k ^ 2 * X.κ * M.rank * (c.V k i).rank)]
  obtain ⟨C, w, dC, flat, up⟩ := (each j l).2 off.2 _ stage.countable
  have := w.κ_pos; have := w.rank_pos; have := x.rank_pos
  refine ⟨C.toSample₂, c.r k ^ 2 * C.κ, by positivity, _, w.rank_pos, congrFun w.rank_toSample, by rwa [mul_comm C.toSample₂, ← mul_assoc], ?_⟩
  have h := hull _ w.1 dC.symm _ le_rfl ((j + 1) * c.r k ^ 2 * C.κ / X.κ) (by positivity)
  rw [Frame.hull, div_le_iff₀ (by simp only [κ_smul, toSpace_smul, Space.mul_rank]; positivity)] at up
  simp only [padHull, Frame.hull, κ_smul, toSpace_smul, div_mul_cancel₀ _ κ0.ne', mul_comm C.toSpace, mul_comm C.lat, Space.mul_rank] at h up
  rw [mul_comm M.toSample₂, ← mul_assoc]
  grw [h, up]
  refine le_of_sub_nonneg (le_of_le_of_eq (by positivity : 0 ≤ ε * (14 * j + 13) * (c.r k ^ 2 * C.κ * (M.rank * C.rank))) ?_)
  field_simp; ring

theorem exists_pads_off_sites : ∃ (Θ : ℕ → ℝ) (𝒴 : ℕ → Set _), (∀ i, 0 < Θ i) ∧ (∀ k, 𝒴 k ∈ 𝓕.complete (c.kind k)) ∧ ∀ y : ℕ → _, (∀ k, y k ∈ 𝒴 k) →
    ∃ (g : Equiv.Perm Site) (ε : ℕ → ℝ) (m n : ℕ → ℕ) (M : ℕ → Space K Q.P), Tendsto ε atTop (𝓝 0) ∧ Tendsto m atTop atTop ∧
      (∀ k, 0 ≤ ε k ∧ (M k).Valid ∧ (M k).source = ⊤ ∧ Disjoint (g '' 𝔟.sites) (M k).sites) ∧ ∀ᶠ k in atTop, (y k).1.Valid ∧
        Based 𝓢.g (g '' 𝔟.sites) (fun i => (c.V k i).move g) (fun i => perm g (c.Ψ k i)) (c.Λ k · * c.r k ^ 2) (m k) (c.μ k * c.r k ^ 2) (c.θ k) (ε k)
          (y k).1 (y k).2 (n k) (M k) ∧ c.Bounded Θ k (m k) (ε k) (c.r k ^ 2 * (y k).1.κ * (M k).rank) (M k).rank (M k).toSample₂ := by
  obtain ⟨Θ, pos, h⟩ := c.eventually_stage pv slow
  obtain ⟨m, t, h⟩ := exists_slow fun m => (h m (1 / (m + 1)) ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩).mono fun _ => 𝓕.eventually_move Q
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  refine ⟨Θ, _, pos, fun k => eventually_imp_distrib_left.2 (h k · _ le_rfl), fun y late => ?_⟩
  obtain ⟨U, cU, o⟩ := exists_lies_family fun k => (y k).2
  replace cU := cU.union (countable_iUnion fun k => countable_iUnion fun l : k ≥ N => (late k l).1.countable)
  obtain ⟨g, d⟩ := Site.exists_disjoint cU 𝔟.countable
  choose! n M stage bounded using have : Nonempty (Space K Q.P) := ⟨1⟩; fun k l =>
    (late k l).2 g _ cU (subset_union_of_subset_right (subset_iUnion₂ (s := fun k _ => (y k).1.sites) k l) _) ⟨d, Lies.image (Lies.inl (o k)) g⟩
  refine ⟨g⁻¹, _, m, n, fun k => (M (max k N)).move g⁻¹, by simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp t).const_mul (24 : ℝ), t, fun k => ?_,
    (eventually_ge_atTop N).mono fun k l => ⟨(late k l).1, ?_, ?_⟩⟩
  · have s := stage (max k N) (le_max_right ..)
    exact ⟨by simp; positivity, valid_move _ s.1, by simp [s.source], (disjoint_image_iff (Equiv.injective _)).2 s.disjoint⟩
  · simpa [l] using (stage k l).move (X' := (y k).1) g⁻¹ rfl rfl (by simp)
  · simpa only [max_eq_left l, samp_move_eq_of_valid _ (stage k l).1] using! bounded k l

end Choice
end RankTwoForms.Heights.Complete
