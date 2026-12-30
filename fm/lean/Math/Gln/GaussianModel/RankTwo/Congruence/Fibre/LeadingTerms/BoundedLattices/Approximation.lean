import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.LatticeBases
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.FlatFibreLattices
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.BoundedLegs

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Bounded
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points Component Heights Filter Topology
open Heights.Exact (small of_completes degree_blocks)

variable {Ω E : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {a b : ℝ}

theorem tendsto_w : Tendsto Stage.w (stages S) (𝓝 0) := fun s m => eventually_stages (P := (·.w ∈ s)).2 <| by
  filter_upwards [nhdsWithin_le_nhds m] with w h; simp [h]

theorem tendsto_r : Tendsto Stage.r (stages S) atTop := fun s m => of_completes (P := (·.r ∈ s)) <| .of_forall fun _ => ⟨1, one_pos, fun _ _ =>
  .of_forall fun _ => Eventually.mono m fun _ h _ _ _ _ _ _ => h⟩

theorem of_base {P : Sys Ω → ℝ → Prop} (h : ∀ᶠ z in 𝓝[>] 0, ∀ {t y ε O κ}, S.variety.IsBaseAt t y z ε O κ → P O κ) : ∀ᶠ x in stages S, P x.O x.κ :=
  eventually_stages.2 <| .of_forall fun _ => .of_forall fun _ _ _ => h.mono fun _ h => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ b => h b.1

theorem tendsto_κ : Tendsto Stage.κ (stages S) atTop := tendsto_atTop.2 fun c => of_base (P := fun _ κ => c ≤ κ) <|
  (ExactFrameFilter.small (fun z => c * z ^ 2) 1).mono fun z h _ _ _ _ _ b => (lt_of_mul_lt_mul_right (h.trans_le b.one_le) (sq_nonneg z)).le

theorem tendsto_floor {c : Stage Ω → ℝ} (h : Tendsto c (stages S) (𝓝 a)) (p : ∀ᶠ x in stages S, 0 ≤ c x) :
    Tendsto (fun x => ⌊c x / x.δ⌋₊ * x.δ) (stages S) (𝓝 a) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h.sub (tendsto_δ.mono_right nhdsWithin_le_nhds)) h ?_ ?_ <;>
    filter_upwards [eventually_valid, p] with x ⟨_, _, d, _, _, _, _⟩ p
  · linarith [(div_le_iff₀ d).1 (Nat.lt_floor_add_one (c x / x.δ)).le]
  · exact (le_div_iff₀ d).1 (Nat.floor_le (by positivity))

abbrev box (a b δ r : ℝ) : Multiset Member := blocks δ r ⌊b / δ⌋₊ ⌊a / δ⌋₊

theorem tendsto_degree {m k : Stage Ω → ℕ} (p : Tendsto (fun x => k x * x.δ) (stages S) (𝓝 a)) (q : Tendsto (fun x => m x * x.δ) (stages S) (𝓝 b)) (i) :
    Tendsto (fun x => Member.degree (blocks x.δ x.r (m x) (k x)) i) (stages S) (𝓝 (![b, a] i)) := by
  refine .congr' (eventually_valid.mono fun x v => (congrFun (degree_blocks v.δ v.r ..) i).symm) ?_
  fin_cases i
  · simpa using q.add (p.div_atTop tendsto_r)
  · simpa using (q.div_atTop tendsto_r).add p

theorem tendsto_box (p : 0 ≤ a) (q : 0 ≤ b) (i) : Tendsto (fun x : Stage Ω => Member.degree (box a b x.δ x.r) i) (stages S) (𝓝 (![b, a] i)) :=
  tendsto_degree (tendsto_floor tendsto_const_nhds (by simp [p])) (tendsto_floor tendsto_const_nhds (by simp [q])) i

theorem eventually_tilt (p : 0 ≤ a) (q : 0 ≤ b) (i) {ε} (e : 0 < ε) :
    ∀ᶠ x in stages S, ∀ Λ ≥ 0, (S.height i).tilt (x.base S * S.prod (box a b x.δ x.r)) Λ ≤ ![b, a] i + ε := by
  have n := tendsto_floor tendsto_w ((eventually_valid (S := S)).mono fun _ v => v.w.le)
  filter_upwards [((tendsto_degree n n i).add (tendsto_box p q i)).eventually_le_const (show _ < ![b, a] i + ε / 2 by fin_cases i <;> simpa),
    of_base (P := fun O _ => Bases.Rat S.height O ∧ ∀ i, Bases.deg S.height O i ≤ ε / 2) ((small (half_pos e)).mono fun z l _ _ _ _ _ h =>
      Bases.rat_of_tilt h.over fun i Λ p => (h.tilt i Λ p).trans l.2)] with x l ⟨o, d⟩ Λ z
  have r (s) := Bases.rat_of_tilt (S.over_prod s) fun i _ l => S.tilt_prod s i l
  grw [Stage.base, ((o.mul (r _).1).mul (r _).1).tilt_le i z, (o.mul (r _).1).deg_mul (r _).1, o.deg_mul (r _).1, (r _).2, (r _).2, d, Stage.n]
  linarith

theorem eventually_le_hull {d : ℝ → ℝ} (h : ∀ᶠ w in 𝓝[>] 0, 0 < d w) :
    ∀ᶠ x in stages S, (1 - d x.w) * (x.w * x.w * x.κ) < (x.base S).hull S.const (x.w * x.w * x.κ) := by
  apply of_completes
  filter_upwards [h, small one_pos] with w p ⟨w0, w1⟩
  obtain ⟨η, ⟨e0, e1⟩, big⟩ := ((small (c := d w * (w * w) / 3)).and (tendsto_inv_nhdsGT_zero.eventually_ge_atTop 1)).exists
  refine ⟨η, e0, fun σ _ => (small (c := d w * w / 6)).mono fun δ ⟨d0, d1⟩ => .of_forall fun r ε O κ _ _ c => ?_⟩
  have n1 := Stage.n_le (x := ⟨w, ε, δ, r, κ, O⟩) w0 d0
  have n2 := Stage.le_n (x := ⟨w, ε, δ, r, κ, O⟩) d0
  rw [Stage.base]; generalize Stage.n (Ω := Ω) _ = n at n1 n2
  dsimp only at *
  have := (abs_le.1 (c.hull n n (by simp [d0]; linarith) (by simp [d0]; linarith) (w * w) ⟨by positivity, by nlinarith⟩)).1
  simp only [Member.mirror_of, Member.of_zero d0, Member.of_one d0] at this
  rw [min_eq_left (by gcongr)] at this
  rw [← mul_assoc, ← lt_div_iff₀ c.pos]
  simp only [blocks, Member.mirror_of]
  nlinarith only [this, d1, n1, n2, e1, w0, sq_nonneg (w - n * δ), mul_pos p (mul_pos w0 w0)]

theorem frequently_layer {d : ℝ → ℝ → ℝ} (p : ∀ w > 0, ∀ ε > 0, 0 < d w ε) : ∃ᶠ x in stages S,
    (1 - d x.w x.ε) * (x.w * x.w * x.κ) < (x.base S).hull S.const (x.w * x.w * x.κ) ∧
      ∃ s s' ν ν', 0 ≤ ν ∧ ν ≤ ν' ∧ layerOf S.const (S.prod s) ν ν' * S.prod s' = x.O := fun h => by
  obtain ⟨e, h⟩ := ((eventually_stages.1 h).mono fun _ h => (h.and self_mem_nhdsWithin).exists).choice
  replace h := h.and self_mem_nhdsWithin
  obtain ⟨w, ⟨⟨h, e0⟩, -⟩, k⟩ := (h.and (eventually_stages.1 (eventually_le_hull (S := S) (h.mono fun w h => p w h.2 _ h.1.2)))).exists
  obtain ⟨ε, k, q, l⟩ := (k.and (small e0)).exists
  obtain ⟨σ, s0, base⟩ := S.hasBases ε q
  obtain ⟨z, ⟨h, k⟩, z0⟩ := (((h σ s0).and (k σ s0)).and self_mem_nhdsWithin).exists
  iterate 2 obtain ⟨_, h, k⟩ := (h.and k).exists
  obtain ⟨t, h, k⟩ := (h.and k).exists
  obtain ⟨s, s', ν, ν', κ, wt, n, n', -, r, b⟩ := base z z0 t
  have b : IsPieceBase S t σ z ε _ κ := ⟨b, _, S.isPieceOf_layer s s' n n'.le, by
    rw [S.prod_add, Sys.rank_mul, Sys.rank_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right r (Sys.rank_nonneg _), (Member.total_le_weight _).trans wt⟩
  exact h _ _ ⟨b.1.mono le_rfl le_rfl le_rfl l, b.2⟩ ⟨k _ _ b, s, s', ν, ν', n.le, n'.le, rfl⟩

variable [Tensor E] {j : SitedFieldEmbedding S.const.lin E} {ℋ : Heights.Huge S j} {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} {I : Type} {𝒰 : Ultrafilter I} {x : I → Stage Ω}
  {M : I → Space ℋ.K ℋ.Q.P}

@[simp] theorem ratio_zero : ratio 0 = 1 := by ext : 1 <;> simp [ratio, funext_iff, Fin.forall_fin_two, Prod.mk_zero_zero]

theorem plain_zero (s) : ℋ.plain 0 s = ℋ.Q.plain s := by simp [Heights.Huge.plain_eq]

theorem bases (F : ℋ.Fits 𝓢) (t : Tendsto x 𝒰 (stages S)) (v : ∀ i, (x i).Valid S) (h : ∀ i, ∃ N R, ExactFrameFilter.Rebases (x i).w (M i) N R ∧ ℋ.IsSeed (x i) 0 N) :
    𝓢.Bases 𝒰 (fun i => pairAt (x i).δ (x i).r 0) (fun i => (M i).toSample₂) fun i => (x i).κ := by
  choose N R r h using h
  have B := F.bases (c := 0) t v (by simp) h
  simp only [Prod.fst_zero, Real.exp_zero, div_one] at B
  have rank (i Z) := ((r i).iso.mul_right Z).rank_eq
  have hull (i Z) {Λ} (l : 0 ≤ Λ) : ((M i).toSample₂ * Z).hull 𝓢.w Λ = _ := ((r i).iso.mul_right Z).hull_eq ..
  refine ⟨fun i => (B.piece i).imp fun _ => .imp fun _ => (·.iso (r i).iso.symm), B.pos, fun ε e => ?_, fun a p b q ε e => ?_, fun a p b q ε e => ?_, ?_⟩
  · obtain ⟨η, k, p, -⟩ := ((F.eventually_small 0 e).and (small one_pos)).exists
    suffices ∀ᶠ x in stages S, ∀ N M, ℋ.IsSeed x 0 N → N.toSample₂.Iso M → 𝓢.Slight (pairAt x.δ x.r 0) ε M from (t.eventually this).mono fun i k => k _ _ (h i) (r i).iso.symm
    refine of_completes <| (small p).mono fun w l => ⟨η, p, fun σ s => ?_⟩
    filter_upwards [k σ s, small one_pos] with δ k d
    filter_upwards [k] with r k ε O κ _ _ c N M ⟨_, ⟨Z, z, rank, iso⟩, _⟩ i
    exact k c (by simp) z rank _ _ ((Stage.n_le (x := ⟨w, ε, δ, r, κ, O⟩) l.1 d.1).trans l.2) (iso.trans i)
  · filter_upwards [B.le_hull a p b q _ (half_pos e), (tendsto_w.comp t).eventually_le_const (half_pos e),
      (((tendsto_w.comp t).const_add (ε / 2)).mul_const (a * b - ε)).eventually_le_const (show _ < ε / 2 * (a * b - ε / 2) by nlinarith)] with i ⟨m, k, l, l', H⟩ w1 w2
    have := (v i).w; have := (v i).κ
    dsimp only [Function.comp] at H w1 w2 ⊢
    refine ⟨m, k, l, l', le_of_mul_le_mul_left (a := ε / 2 + (x i).w) ?_ (by positivity)⟩
    have := 𝓢.w.nonneg ((N i).toSample₂ * ℋ.Q.plain (pair (pairAt (x i).δ (x i).r 0) m k)).rank_nonneg
    grw [rank, ← mul_assoc, w2, mul_assoc, H, (r i).hullAt_le (half_pos e) (v i).w.le (by positivity)]
    gcongr; linarith
  · filter_upwards [B.hull_le a p b q ε e] with i k
    simpa only [rank, hull i _ (mul_pos (inv_pos.2 e) (v i).κ).le] using k
  · refine B.absorbs.imp fun _ => .imp_right fun k s m ε e => (k s m ε e).elim fun C k => ⟨max C 0, fun a p b q => ?_⟩
    rw [ge_iff_le, max_le_iff] at p q
    filter_upwards [k a p.1 b q.1] with i k
    simpa only [rank, hull i _ (mul_nonneg (div_nonneg (mul_nonneg p.2 q.2) e.le) (v i).κ.le)] using k

open ExactFrameFilter in
theorem tendsto_sampledSystem_mul_plain [GaussianFoundations.Complete E] [IsRich E] (fits : ℋ.Fits 𝓢) (t : Tendsto x 𝒰 (stages S)) (h : ∀ i, ℋ.Holds 0 ((fn S j).sysMap ((x i).base S)) (M i))
    (F : 𝓢.Flat 𝒰 (fun i => (M i).toSample₂ * ℋ.Q.plain (box a b (x i).δ (x i).r)) (fun i => (x i).κ) a b) :
    Tendsto (fun i => ((M i).toSample₂ * ℋ.Q.plain (box a b (x i).δ (x i).r), (x i).κ)) 𝒰 (late 𝓢 ![b, a]) := by
  have p := F.fst_pos; have q := F.snd_pos
  have block (i : Fin 2) {m : Stage Ω → Member} {c : ℝ} (p : 0 ≤ c) (e : ∀ x : Stage Ω, x.Valid S → (m x).scale i = x.δ ∧ (m x).scale i.rev = x.δ * x.r⁻¹) :=
    tendsto_under_pow (m := m) (i := i) (k := fun x => ⌊c / x.δ⌋₊) fits.fits p
      ((tendsto_δ.mono_right nhdsWithin_le_nhds).congr' (eventually_valid.mono fun x v => (e x v).1.symm))
      (tendsto_r.inv_tendsto_atTop.congr' (eventually_valid.mono fun x v => by simp [e x v, v.δ.ne']))
      ((tendsto_floor tendsto_const_nhds (by simp [p])).congr' (eventually_valid.mono fun x v => by simp [e x v]))
  have V : Tendsto (fun x => ℋ.Q.plain (box a b x.δ x.r)) (stages S) (under 𝓢 ![b, a]) := by
    convert (tendsto_mul_under (by simp [Fin.forall_fin_two, p.le])).comp ((block 0 (m := fun x => skew x.δ x.r) q.le fun x v => by simp [v.δ, v.r, ← div_eq_mul_inv]).prodMk
      (block 1 (m := fun x => (skew x.δ x.r).mirror) p.le fun x v => by simp [v.δ, v.r, ← div_eq_mul_inv])) using 2
    · simp [blocks]
    · simp [funext_iff, Fin.forall_fin_two]
  replace V := V.comp t
  refine ExactFrameFilter.tendsto_limitFilter_iff.2 ⟨tendsto_pads.2 fun y ξ e s l => ?_, ?_, fun θ z ε e => ?_⟩
  · have y0 (i) := half_pos (sub_pos.2 (l i))
    choose! s' k using fun δ r (h : Adds 𝓢 (fun i => (y i - ![b, a] i) / 2) y (ξ / 2) (ℋ.Q.plain (box a b δ r))) => h s
    filter_upwards [V.eventually (eventually_adds (y' := y) (half_pos e) fun i => ⟨y0 i, by linarith [l i]⟩), 
      t.eventually (stages_absorbs (u := fun _ _ => 0) fits y0 (half_pos e) s' fun _ _ => le_rfl)] with i v m
    rw [mul_comm, ← add_halves ξ]; exact k _ _ v (by simpa using m _ (h i))
  · have : Tendsto (fun i => (M i).toSample₂) 𝒰 (under 𝓢 0) := fun s m =>
      (t.eventually (stages_under fits _ m)).mono fun i k => k _ _ le_rfl (h i)
    exact zero_add ![b, a] ▸ (tendsto_mul_under (by simp [Fin.forall_fin_two, p.le, q.le])).comp (this.prodMk V)
  · filter_upwards [F.le_hull θ z (ε * (a * b)) (by positivity)] with i k
    simp only [Samp.BalancedAt, Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm b a]; linarith

end RankTwoForms.Congruence.Fibre.Bounded
