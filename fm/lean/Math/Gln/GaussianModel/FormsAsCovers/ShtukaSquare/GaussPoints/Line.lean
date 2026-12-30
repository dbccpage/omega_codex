import Gln.GaussianModel.AllRanks.Heights.Pencil.MonomialModel

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Pencil GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} [Q.Linear] {α ι : Type} [Finite ι] {S : Finset α} {w θ : ℝ} {ψ : α → ℝ}

open Polynomial in
theorem model_le_of_kills {R : (τ → Qbar) → Prop} [PolyClosed R] {K : Lin} [Ranked K] (𝒜 : Acts Q R K) {s s' : α → Qbar} (p : ∀ t ∈ S, Powers R (s t))
    (p' : ∀ t ∈ S, Powers R (s' t)) (z : 0 ≤ θ) (k : ∀ t ∈ S, 𝒜.Kills fun i => (s t - s' t) ^ Q.len θ i) :
    𝒜.model w S s' (fun t => max (ψ t) 0 + θ) ≤ 𝒜.model w S s ψ := by
  rw [← 𝒜.model_max (ψ := ψ)]
  exact 𝒜.multiples_prod_le (fun t m => .root (p t m) (le_max_right ..)) (fun t m => .root (p' t m) (by positivity)) fun t m =>
    𝒜.divides_pow (q := 1) (sub_mem X_mem_powerRing (p t m).mem) (sub_mem X_mem_powerRing (p' t m).mem) (one_mem _) (by simp)
      (Q.short_len _) (Q.short_len _) (Q.short_len _) (.of_forall fun i => by simpa only [one_mul] using Q.len_add_le (le_max_right ..) z i) (k t m)

theorem le_iff_dist {K : Lin} [Ranked K] {X Y : K.Sub ι} : X ≤ Y ↔ dist Y X ≤ rk Y - rk X := by
  rw [← excess_eq_zero₂, dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂ Y, le_antisymm_iff, and_iff_left (exc_nonneg ..), excess_eq_rank_sub_rank_inf₂, inf_comm]; constructor <;> intro <;> linarith

variable {L : Lin} [World L] (W : AllFields τ L)

variable {W} in
theorem red_model_le {s u ξ V δ} (h : IsHuge W s δ u ξ V) (F : Frame W Q) (p : 0 < Q.scale) {a b : α → Qbar} (m : ∀ t ∈ S, a t ∈ s ∧ b t ∈ s) {c} (n : c ∈ s)
    (o : PosDiv (θ • V c)) (q : 0 < θ) :
    red (θ • V c) (F.model w S (fun t => a t + c * b t) fun t => max (ψ t) 0 + θ / Q.scale) ≤ red _ (F.model w S (fun t => a t + ξ * b t) ψ) := by
  have Z {z} (m : (θ • V c).1 z ≠ 0) := h.zeros (right_ne_zero_of_mul m)
  have : Fact (W.infty ⊓ θ • V c = 0) := ⟨inf_eq_zero W.infty_nonneg o.nonneg fun _ m => (Z m).1⟩
  have P {x} (n : x ∈ s) : Powers (W.Integral (θ • V c)) x := .of_size fun _ m => (Z m).2.2 x n
  have X : Powers (W.Integral (θ • V c)) (ξ - c) := .of_size fun z m => (Z m).2.1 ▸ neg_nonpos.2 (h.nonneg c z)
  have int {x} (p : Powers (W.Integral (θ • V c)) x) t (n : t ∈ S) := (P (m t n).1).add (p.mul (P (m t n).2))
  have i := int (sub_add_cancel ξ c ▸ X.add (P n))
  have z := (div_pos q p).le
  rw [F.red_model i, F.red_model (int (P n))]
  refine model_le_of_kills _ i (int (P n)) z fun t k => F.kills o ?_
  simp only [add_sub_add_left_eq_sub, ← sub_mul, mul_pow]
  refine .mul_right (.mono_on (.pow (Z := Function.support (θ • V c).1) _ (Q.ratio_N (Q.ratio_len z))) le_rfl fun z m => ?_) (P (m t k).2 (Q.short_len _))
  simp [p.ne', (Z m).2.1]

theorem exists_line : ∃ Λ : Pencil.Line L Qbar, ∀ {Q : Width τ} [Q.Linear] (F : Frame W Q), 0 < Q.scale → ∀ {α : Type} (w) (S : Finset α) (a b : α → Qbar) (ψ),
    ∃ Y, Λ.Member F.sites (Q.scale * ∑ t ∈ S, max (ψ t) 0) (2 * #S / Q.scale) (fun c => F.model w S (fun t => a t + c * b t) ψ) Y ∧
      ∀ c (θ : ℝ), 0 < θ → ∀ X, X = (F.model w S (fun t => a t + c * b t) fun t => max (ψ t) 0 + θ / Q.scale) →
        distAt (θ • Λ.div c) Y (Λ.emb X) ≤ max (min w 1 - ∑ t ∈ S, max (ψ t) 0) 0 - rk X := by
  obtain ⟨s, -, full⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Qbar)
  choose u ξ V big h using fun n : ℕ => exists_huge W (s n) (n.one_div_pos_of_nat (α := ℝ)) (n + 1)
  have pos (n) := (Nat.cast_add_one_pos n).trans_le (big n)
  obtain ⟨Ω, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) u Nat.hyperfilter_le_atTop pos
  have mem (c) : ∀ᶠ n in hyperfilter ℕ, c ∈ s n := by simpa using (full.mono_left Λ.le_atTop).eventually_ge_atTop {c}
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Λ.le_atTop
  obtain ⟨e, E⟩ := exists_constant Λ ((tendsto_atTop_mono (fun n => by linarith [big n]) tendsto_natCast_atTop_atTop).mono_left Λ.le_atTop)
  have one (c) : Tendsto (fun n => ddeg (V n c) / u n) (hyperfilter ℕ) (𝓝 1) := tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm' ((mem c).mono fun n m => by
    rw [div_sub_one (pos n).ne', norm_div, Real.norm_of_nonneg (pos n).le, div_le_iff₀ (pos n)]; exact (h n).degree c m) small
  choose D term z d using fun c => Λ.exists_div_of_tendsto (fun n => (h n).nonneg c) (one c)
  let Γ : Pencil.Line L Qbar := ⟨Ω, e, fun X => (E X).2, D, z, d, fun c c' ne => Λ.div_ext fun n => by simpa [term] using (h n).disjoint ne⟩
  refine ⟨Γ, fun {Q _} F p α w S a b ψ => ?_⟩
  have all := (eventually_all_finset S).2 fun t _ => (mem (a t)).and (mem (b t))
  let X (n) := F.model w S (fun t => a t + ξ n * b t) ψ
  have bound : ∀ᶠ n in hyperfilter ℕ, Bdl (X n) ∧ ht (X n) / u n ≤ (Q.scale * ∑ t ∈ S, max (ψ t) 0) * (1 + 1 / (n + 1)) := all.mono fun n m =>
    (F.bdl_model_and_ht_le_scale_mul ..).imp_right fun l => (div_le_iff₀ (pos n)).2 <| l.trans <| by
      rw [mul_assoc, mul_assoc, sum_mul]; gcongr with t k; exact (h n).height _ (m t k).1 _ (m t k).2
  have lim := (small.const_add 1).const_mul (Q.scale * ∑ t ∈ S, max (ψ t) 0)
  obtain ⟨Y, T⟩ := Λ.exists_lim (.of_ht_le ((bound.and (lim.eventually_le_const (lt_add_one _))).mono fun _ h => ⟨h.1.1, h.1.2.trans h.2⟩))
  have ⟨bdl, l⟩ := T.ht_le_of_tendsto bound lim
  have M : Γ.Member F.sites (Q.scale * ∑ t ∈ S, max (ψ t) 0) (2 * #S / Q.scale) (fun c => F.model w S (fun t => a t + c * b t) ψ) Y := by
    refine ⟨⟨_, le_rfl, F.chart.sites.countable_toSet, fun g f => (Λ.to_perm g T).unique (T.congr (.of_forall fun _ => (On.fixed F.on_model f).symm))⟩,
      fun _ => F.on_model, bdl, by simpa using l, by positivity, fun c θ q => le_of_tendsto (T.tendsto_distAt (E _).1 (by simp [Γ, d, q.ne'])) ?_⟩
    filter_upwards [all, mem c, (one c).eventually_const_lt one_pos] with n m k o
    simpa only [Γ, map_smul, term] using (h n).distAt_le F p w ψ m k ((div_pos_iff_of_pos_right (pos n)).1 o) q
  refine ⟨Y, M, fun c θ q Z hZ => ?_⟩
  refine le_of_tendsto (T.tendsto_distAt (E _).1 (by simp [Γ, d, q.ne'])) ?_
  filter_upwards [all, mem c, (one c).eventually_const_lt one_pos] with n m k o
  have o := PosDiv.smul ⟨(h n).nonneg c, (div_pos_iff_of_pos_right (pos n)).1 o⟩ q
  have := le_iff_dist.1 (red_model_le (w := w) (ψ := ψ) (h n) F p m k o q)
  rw [← distAt_eq o, Spec.rk_eq, Spec.rk_eq, ← hZ, F.rk_model_eq (by simp)] at this
  simpa only [Γ, map_smul, term] using this

def line : Pencil.Line L Qbar := (exists_line W).choose

variable {W} (F : Frame W Q) {κ : ℝ} {U : Finset Qbar} {c : Qbar}

theorem exists_member (p : 0 < Q.scale) (w) (S : Finset α) (a b : α → Qbar) (ψ) :
    ∃ Y, (line W).Member F.sites (Q.scale * ∑ t ∈ S, max (ψ t) 0) (2 * #S / Q.scale) (fun c => F.model w S (fun t => a t + c * b t) ψ) Y ∧
      ∀ c, ∀ θ > 0, red (θ • (line W).div c) ((line W).emb (F.model w S (fun t => a t + c * b t) fun t => max (ψ t) 0 + θ / Q.scale)) ≤ red _ Y :=
  ((exists_line W).choose_spec F p w S a b ψ).imp fun Y ⟨M, h⟩ => ⟨M, fun c θ q => by
    rw [le_iff_dist, ← distAt_eq ((line W).posDiv c q), Spec.rk_eq, Spec.rk_eq, Emb.rk_eq]
    exact (h c θ q _ rfl).trans_eq (congrArg (· - _) ((M.rk_eq c).trans (F.rk_model_eq (by simp) ..)).symm)⟩

def cells (κ : ℝ) (U : Finset Qbar) : L.Sub Unit := F.model 1 U id fun _ => κ

theorem on_cells : On F.sites (cells F κ U) := F.on_model
theorem rk_cells (z : 0 ≤ κ) : rk (cells F κ U) = max (1 - #U * κ) 0 := by rw [cells, F.rk_model_eq (by simp)]; simp [z]

theorem mem_cells {x} : x ∈ cells F κ U ↔ x ∈ F.polys Unit 1 ∧ ∀ c ∈ U, F.jet Unit c κ x = 0 := F.mem_model_iff (by simp) fun _ _ _ _ n => ⟨n, by simp⟩

theorem cells_anti : Antitone (cells F κ) := fun _ _ l x => by simp only [mem_cells]; exact .imp_right fun h c m => h c (l m)

theorem exists_cell (p : 0 < Q.scale) (z : 0 ≤ κ) : ∃ Y, (line W).Member F.sites (Q.scale * κ) (2 / Q.scale) (fun c => cells F κ {c}) Y ∧
    ∀ c, ∀ θ > 0, red (θ • (line W).div c) ((line W).emb (cells F (κ + θ / Q.scale) {c})) ≤ red _ Y := by
  have e c κ : F.model 1 {()} (fun _ => c) (fun _ => κ) = cells F κ {c} := F.model_eq_of_equation (by simp)
  simpa [z, e] using exists_member F p 1 {()} 0 1 fun _ => κ

end FormsAsCovers.Blur.Gauss
