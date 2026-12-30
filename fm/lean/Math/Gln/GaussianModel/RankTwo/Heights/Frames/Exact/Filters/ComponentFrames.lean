import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.BlockProducts
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.BoundedLegs
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.LatticeBases
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Main

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField
open Exact (of_completes)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j}
  {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} {a b : Fin 2 → ℝ} {n n' : Fin 2 → ℝ → ℕ} {ε : ℝ}

def Gives (n : Fin 2 → ℝ → ℕ) (a : Fin 2 → ℝ) : Prop := ∀ i, Tendsto (fun δ => n i δ * δ) (𝓝[>] 0) (𝓝 (a i))

theorem gives_floor (p : ∀ i, 0 ≤ a i) : Gives (fun i δ => ⌊a i / δ⌋₊) a := fun i => by
  simpa [Function.comp_def, div_eq_mul_inv] using (tendsto_nat_floor_mul_div_atTop (p i)).comp tendsto_inv_nhdsGT_zero

theorem Gives.add (h : Gives n a) (k : Gives n' b) : Gives (n + n') (a + b) := fun i => by simpa [add_mul] using (h i).add (k i)

theorem Gives.nonneg (h : Gives n a) (i) : 0 ≤ a i := ge_of_tendsto (h i) (eventually_mem_nhdsWithin.mono fun δ (p : 0 < δ) => by positivity)

variable (ℋ) in
def block (n : Fin 2 → ℝ → ℕ) (p : ℝ × ℝ) : Samp ℋ.K ℋ.Q.P := ℋ.Q.plain (blocks p.1 p.2 (n 0 p.1) (n 1 p.1))

theorem block_eq (p) : block ℋ n p = ℋ.Q.member (skew p.1 p.2) ^ n 0 p.1 * ℋ.Q.member (skew p.1 p.2).mirror ^ n 1 p.1 := by
  rw [block, blocks, Sample.plain_add, Sample.plain_replicate, Sample.plain_replicate]

theorem block_add (p) : block ℋ (n + n') p = block ℋ n p * block ℋ n' p := by simp only [block_eq, Pi.add_apply, pow_add]; ac_rfl

theorem plain_zero (p : ℝ × ℝ) : ℋ.plain 0 (blocks p.1 p.2 (n 0 p.1) (n 1 p.1)) = block ℋ n p := by
  have : ratio 0 = 1 := by ext : 1 <;> simp [ratio, funext_iff, Prod.mk_zero_zero]
  simp [Huge.plain_eq, this, block]

variable (ℋ) in
structure Seed extends Stage Ω where
  M : Space ℋ.K ℋ.Q.P
  valid : toStage.Valid S
  seed : ℋ.IsSeed toStage 0 M

namespace Seed
abbrev pair (d : Seed ℋ) : ℝ × ℝ := (d.δ, d.r)
abbrev frame (n : Fin 2 → ℝ → ℕ) (d : Seed ℋ) : Samp ℋ.K ℋ.Q.P := d.M.toSample₂ * block ℋ n d.pair
end Seed

variable (ℋ) in
def seeds : Filter (Seed ℋ) := (stages S).comap Seed.toStage

theorem tendsto_stage : Tendsto Seed.toStage (seeds ℋ) (stages S) := tendsto_comap

theorem tendsto_pair : Tendsto Seed.pair (seeds ℋ) ((𝓝[>] 0).curry atTop) := fun s h =>
  (tendsto_stage (ℋ := ℋ)).eventually (p := fun x : Stage Ω => (x.δ, x.r) ∈ s) <| of_completes <| .of_forall fun _ =>
    ⟨1, one_pos, fun _ _ => (mem_curry_iff.1 h).mono fun _ h => h.mono fun _ h _ _ _ _ _ _ => h⟩

theorem Gives.tendsto (h : Gives n a) (i) : Tendsto (fun d : Seed ℋ => n i d.δ * d.δ) (seeds ℋ) (𝓝 (a i)) := (h i).comp (tendsto_δ.comp tendsto_stage)

theorem IsFlat.of_near {X γ m m' κ} (h : IsFlat 𝓢 γ (m * κ) X) (l : (1 - ε) * m' ≤ (1 - γ) * m - |m - m'|) (p : 0 ≤ m') (k : 0 ≤ κ) : IsFlat 𝓢 ε (m' * κ) X := by
  have : (X.map red).hull 𝓢.w (m * κ) ≤ (X.map red).hull 𝓢.w (m' * κ) + ((m' + |m - m'|) * κ - m' * κ) * 𝓢.w (X.map red).rank :=
    (Samp.hull_mono _ _ (by gcongr; linarith [le_abs_self (m - m')])).trans (𝓢.w.price_hull_le_hull_add_of_le _ _ (by gcongr; simp))
  have r := X.mean_rank_nonneg 𝓢.w
  rw [Samp.rank_map] at this
  rw [IsFlat] at h ⊢; linear_combination h + this + κ * 𝓢.w X.rank * l

theorem obeys_mono {X a b a' b' η} (h : 𝓢.Obeys X a b η) (l : |a - a'| ≤ η) (k : |b - b'| ≤ η) (e : 2 * η ≤ ε) : 𝓢.Obeys X a' b' ε := by
  obtain ⟨_, _⟩ := abs_le.1 l; obtain ⟨_, _⟩ := abs_le.1 k
  refine ⟨fun i => Frames.rowBound_mono (h.rows i) (by linarith), fun i => Frames.rowBound_mono (h.columns i) (by linarith),
    Eventually.mono h.fills fun C h s t p q => le_trans ?_ (h s t (p.imp_left (·.trans (by linarith))) (q.imp_left (·.trans (by linarith)))),
    Frames.sees_mono h.sees (by linarith)⟩
  have := C.pos; have := X.mean_rank_nonneg 𝓢.w
  gcongr; linarith

variable [Complete E] [IsRich E] (F : ℋ.Fits 𝓢)
include F

theorem tendsto_under_block (h : Gives n a) : Tendsto (block ℋ n) ((𝓝[>] 0).curry atTop) (under 𝓢 a) := by
  have t : Tendsto id ((𝓝[>] (0 : ℝ)).curry (atTop : Filter ℝ)) (𝓝[>] 0 ×ˢ atTop) := curry_le_prod
  have k (i) (m : ℝ × ℝ → Member) (e : ∀ p, 0 < p.1 → 0 < p.2 → (m p).scale i = p.1 ∧ (m p).scale i.rev = p.1 / p.2) :
      Tendsto (fun p => ℋ.Q.member (m p) ^ n i p.1) ((𝓝[>] 0).curry atTop) (under 𝓢 (Pi.single i (a i))) := by
    refine tendsto_under_pow F.fits (h.nonneg i) ((t.fst.mono_right nhdsWithin_le_nhds).congr' ?_) (t.snd.inv_tendsto_atTop.congr' ?_) (((h i).comp t.fst).congr' ?_)
    all_goals filter_upwards [t.fst.eventually_mem self_mem_nhdsWithin, t.snd.eventually_gt_atTop 0] with p (d : 0 < p.1) r; simp [e p d r, div_right_comm, d.ne']
  convert (tendsto_mul_under (by simp [h.nonneg])).comp ((k 0 (fun p => skew p.1 p.2) fun _ p q => by simp [p, q]).prodMk
    (k 1 (fun p => (skew p.1 p.2).mirror) fun _ p q => by simp [p, q])) using 2
  all_goals simp [funext_iff, block_eq]

theorem tendsto_under_frame (h : Gives n a) : Tendsto (Seed.frame n) (seeds ℋ) (under 𝓢 a) := zero_add a ▸ (tendsto_mul_under h.nonneg).comp
  (.prodMk (show Tendsto (fun d : Seed ℋ => d.M.toSample₂) (seeds ℋ) (under 𝓢 0) from fun _ m => (tendsto_stage.eventually (stages_under F 0 m)).mono fun d h => h 0 _ (by simp) d.seed.toHolds)
    ((tendsto_under_block F h).comp tendsto_pair))

theorem tendsto_frame (h : Gives n a) (p : ∀ i, 0 < a i) : Tendsto (fun d => (d.frame n, d.κ)) (seeds ℋ) (flats 𝓢 a) := by
  refine tendsto_flats.2 ⟨tendsto_pads.2 fun y ξ e t l => ?_, tendsto_under_frame F h, fun ε e => of_small ?_⟩
  · refine of_small ?_
    filter_upwards [eventually_all.2 fun i => small (· + a i) (y i) (by simp [l])] with c l z
    have k (q) : ∃ t', Adds 𝓢 (fun _ => c) y (ξ / 2) (block ℋ n q) → ∀ ⦃ζ T κ⦄, Absorbs 𝓢 (fun _ => c) ζ t' T κ → Absorbs 𝓢 y (ζ + ξ / 2) t (block ℋ n q * T) κ :=
      (em _).elim (fun h => (h t).imp fun _ h _ => h) fun h => ⟨∅, (absurd · h)⟩
    choose t' k using k
    have := (tendsto_stage (ℋ := ℋ)).eventually <| stages_absorbs F (c := 0) (u := fun _ _ => 0) (fun _ => z) (half_pos e) (fun δ r => t' (δ, r)) (by simp)
    filter_upwards [this, ((tendsto_under_block F h).comp tendsto_pair).eventually (eventually_adds (half_pos e) fun i => ⟨z, l i⟩)] with d m s
    rw [Seed.frame, mul_comm]
    exact add_halves ξ ▸ k d.pair s (by simpa using m _ d.seed.toHolds)
  have q := mul_pos (p 0) (p 1)
  have t := (h.tendsto (ℋ := ℋ) 1).mul (h.tendsto 0)
  filter_upwards [eventually_all.2 fun i => small id (a i) (p i)] with c l z
  have mem (i) := (h.tendsto (ℋ := ℋ) i).eventually (Icc_mem_nhds (l i) (show a i < a 0 + a 1 by fin_cases i <;> simp [p]))
  filter_upwards [tendsto_stage.eventually (F.eventually_flat 0 (a 0 + a 1) z (half_pos e)), mem 0, mem 1,
    ((t.const_mul (1 - ε / 2)).sub (t.sub_const (a 0 * a 1)).abs).eventually_const_lt (u := (1 - ε) * (a 0 * a 1)) (by simp [mul_comm (a 1), q, e])] with d k m m' near
  have k := k 0 _ (by simp) d.seed _ _ m m'
  have := d.valid.κ
  have pos : 0 < ℋ.Q.w (d.frame n).rank := by
    rw [Seed.frame, block, Frames.mean_rank_mul_plain]; simp [d.seed.valid.rank_toSample, d.seed.valid.rank_pos]
  rw [plain_zero d.pair, Balance.fibreHull, le_div_iff₀ (by positivity)] at k
  exact .of_near (by rw [IsFlat, F.w_eq]; linarith) near.le q.le this.le

theorem eventually_isTame (h : Gives n a) (e : 0 < ε) : ∀ᶠ d in seeds ℋ, IsTame 𝓢 a ε (d.frame n) := of_small <| by
  have piece : ∀ᶠ x in stages S, ∃ s, IsPieceOf S.const x.O (S.prod s) ∧
      Member.degree s 0 / (x.O.rank / (1 / 2) ^ s.card) + Member.degree (blocks x.δ x.r x.n x.n) 0 + n 1 x.δ * x.δ / x.r ≤ ε / 2 := of_completes <| by
    filter_upwards [Exact.small (c := ε / 8)] with w ⟨z, l⟩
    refine ⟨ε / 8, by positivity, fun σ s0 => eventually_mem_nhdsWithin.mono fun δ (d : 0 < δ) => ?_⟩
    filter_upwards [eventually_ge_atTop 1, (tendsto_id.const_div_atTop (n 1 δ * δ)).eventually_le_const (show 0 < ε / 8 by positivity)]
      with r r1 (le : _ / r ≤ _) ξ O κ _ _ ⟨_, _, ⟨s, p, share, deg⟩, _⟩
    refine ⟨s, p, ?_⟩
    rw [S.rank_prod, ← le_div_iff₀ (by positivity)] at share
    have hn := (Stage.n_le (x := ⟨w, ξ, δ, r, κ, O⟩) z d).trans l
    have := s0.trans_le share
    dsimp only at *
    grw [show Member.degree s 0 ≤ _ from deg 0, ← share, mul_div_cancel_left₀ _ s0.ne', Exact.degree_blocks d (by positivity), Matrix.cons_val_zero, hn, le, ← r1]
    linarith
  filter_upwards [Exact.small (half_pos e), eventually_all.2 fun i => tendsto_inv_nhdsGT_zero.eventually_gt_atTop (a i)] with η ⟨_, l⟩ big z
  filter_upwards [tendsto_stage.eventually (piece.and (F.eventually_slight 0 z)), eventually_all.2 fun i => (h.tendsto i).eventually_le_const (big i),
    eventually_all.2 fun i => (h.tendsto i).eventually (eventually_abs_sub_lt _ z)] with d ⟨⟨s, p, deg⟩, slight⟩ big near
  obtain ⟨Z, r, rank, iso⟩ := d.seed.iso
  have v := d.valid
  have o := (slight 0 _ (by simp) d.seed).obeys (j := n 0 d.δ) (k := n 1 d.δ) (by simpa [v.δ] using big 0) (by simpa [v.δ] using big 1) d.M.toSample₂ (by simp)
  rw [← Huge.plain_blocks, plain_zero d.pair, pairAt_fst v.δ, pairAt_snd v.δ, Prod.fst_zero, Real.exp_zero, mul_one] at o
  rw [plain_zero (n := fun _ _ => d.n) d.pair] at iso
  refine ⟨obeys_mono o (near 1).le (near 0).le (by linarith), _, _, Z, blocks d.δ d.r d.n d.n + blocks d.δ d.r (n 0 d.δ) (n 1 d.δ), F.piece r p v.over.pos rank, ?_, ?_⟩
  · rw [Sample.plain_add, ← mul_assoc]; exact iso.mul_right _
  · rw [Member.degree_add, Exact.degree_blocks v.δ v.r (n 0 d.δ), Member.degree_mul, show (ratio 0).scale 0 = 1 by simp [ratio], mul_one, Matrix.cons_val_zero]
    linarith [(abs_lt.1 (near 0)).2]

theorem exists_seed {P : Seed ℋ → Prop} (h : ∀ᶠ d in seeds ℋ, P d) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∃ d, P d ∧ d.pair = (δ, r) := by
  refine (frequently_bases j (eventually_valid.and (eventually_comap.1 h)) one_pos).mono fun δ b => b.mono fun r b => ?_
  obtain ⟨_, x, ⟨v, h⟩, rfl, rfl, -⟩ := b.exists
  obtain ⟨M, s, -⟩ := F.exists_isSeed v 0 Set.countable_empty
  exact ⟨⟨x, M, v, s⟩, h _ rfl, rfl⟩

theorem seeds_neBot : (seeds ℋ).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun _ h => (exists_seed F h).exists.elim fun _ h => h.exists.elim fun _ h => h.imp fun _ => And.left

theorem frequently_isTame (p : ∀ i, 0 < a i) (e : 0 < ε) : ∃ᶠ X in flats 𝓢 a, IsTame 𝓢 a ε X.1 :=
  have g := gives_floor (p · |>.le); have := seeds_neBot F
  (tendsto_frame F g p).frequently (eventually_isTame F g e).frequently

theorem frequently_obeys (p : ∀ i, 0 < a i) (e : 0 < ε) : ∃ᶠ X in late 𝓢 a, IsTame 𝓢 a ε X.1 := (frequently_isTame F p e).filter_mono (flats_le_frameFilter p)

theorem ready (B : ∀ i, (cuttingBlockFilter 𝓢 i).NeBot) : Ready 𝓢 :=
  ⟨F.fits, F.w_eq ▸ F.steady, fun h p l => h.mono_degree fun i => ⟨p i, l i⟩, B, frequently_isTame F⟩

theorem tendsto_block (B : ∀ i, (cuttingBlockFilter 𝓢 i).NeBot) (h : Gives n a) (q : ∀ i, 0 < b i) {𝒳} (m : 𝒳 ∈ late 𝓢 (a + b)) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∀ᶠ X in late 𝓢 b, (block ℋ n (δ, r) * X.1, X.2) ∈ 𝒳 := by
  refine (exists_seed F (eventually_curry_iff.1 (((ready F B).mul_block h.nonneg q ((tendsto_under_block F h).comp tendsto_pair) fun σ s => ?_).eventually_mem m))).mono
    fun δ h => h.mono fun r ⟨d, h, e⟩ => e ▸ h
  have g := gives_floor fun _ => s.le
  refine ⟨_, (·.κ), tendsto_under_frame F g, (tendsto_frame F (h.add g) fun i => add_pos_of_nonneg_of_pos (h.nonneg i) s).congr fun d => ?_⟩
  simp only [Seed.frame, block_add, mul_left_comm, Function.comp]

theorem exists_isFrame : ∃ (𝒰 : Ultrafilter (Seed ℋ)) (_ : Unbounded (𝒰 : Filter (Seed ℋ))), 𝒰 ≤ seeds ℋ ∧ ∀ {n a}, Gives n a →
    𝓢.Rect 𝒰 (block ℋ n ·.pair) (a 1) (a 0) ∧ (0 < a 1 → 0 < a 0 → 𝓢.IsFrame 𝒰 (Seed.frame n) (·.κ) (a 1) (a 0)) := by
  have := seeds_neBot F
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (seeds ℋ)
  have t := tendsto_stage.mono_left le
  have u : Unbounded (𝒰 : Filter (Seed ℋ)) := ⟨_, tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_δ.comp t))⟩
  refine ⟨𝒰, u, le, fun {n a} g => ?_⟩
  have b := F.bases (u := fun _ => 0) (c := 0) t (·.valid) (by simp) (·.seed)
  have d : Component.Degrees 𝒰 (a 1) (a 0) (fun d => pairAt d.δ d.r 0) (n 0 ·.δ) (n 1 ·.δ) :=
    ⟨((g.tendsto 1).mono_left le).congr fun d => by simp [d.valid.δ], ((g.tendsto 0).mono_left le).congr fun d => by simp [d.valid.δ]⟩
  have e (d : Seed ℋ) : ℋ.Q.plain (pair (pairAt d.δ d.r 0) (n 0 d.δ) (n 1 d.δ)) = block ℋ n d.pair := by rw [← Huge.plain_blocks, plain_zero d.pair]
  exact ⟨by simpa only [e] using b.rect_blocks d F.fits, fun p q => by simpa only [e, Prod.fst_zero, Real.exp_zero, div_one] using b.isFrame F.fits d p q⟩

end RankTwoForms.Heights.ExactFrameFilter
