import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.RiemannInequality

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand Grand.Pencil GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset FormsAsCovers.Blur.Gauss
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {δ : ℝ}

open Real RankTwoForms.Points.Line in
theorem exists_fraction (s : Finset Qbar) (p : 0 < δ) (A : ℝ) : ∃ (u : ℝ) (ξ : Qbar) (V : _), A ≤ u ∧ ξ ∉ s ∧ (∃ a d : ℕ, d ≠ 0 ∧ d * ξ = a ∧ a + d ≤ exp (2 * u)) ∧ IsHuge W s δ u ξ V := by
  classical
  have : Algebra.IsAlgebraic ℤ Qbar := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩
  obtain ⟨d, n, int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (s ∪ image₂ (fun c c' => (c - c')⁻¹) s s)
  obtain ⟨ζ, out, big, two, h⟩ := (((((add_left_injective (d ^ 2 : Qbar)⁻¹).comp Nat.cast_injective).tendsto_cofinite.eventually s.eventually_cofinite_notMem).filter_mono
    atTop_le_cofinite).and <| (eventually_le_log (A ⊔ log (3 * d ^ 2)) one_pos).and <| (eventually_le_log (log 2 + 1) one_pos).and <| (eventually_all_finset s).2 fun c _ =>
    ((abs_degree_meet_sub_log_le W (c - (d ^ 2 : Qbar)⁻¹)).choose_spec.and (eventually_le_log (abs_degree_meet_sub_log_le W (c - (d ^ 2 : Qbar)⁻¹)).choose p)).and <|
    (exists_poles W (c - (d ^ 2 : Qbar)⁻¹)).choose_spec.choose_spec.2.and <|
    (eventually_all_finset s).2 fun b _ => eventually_taylorSize W (c + (d ^ 2 : Qbar)⁻¹ * b) b p).exists
  let ξ : Qbar := ζ + (d ^ 2 : Qbar)⁻¹
  have e (c) : ζ - (c - (d ^ 2 : Qbar)⁻¹) = ξ - c := by ring
  let V (c) := if c ∈ s then meet W (c - (d ^ 2 : Qbar)⁻¹) ζ else 0
  have pos (c) : 0 ≤ V c := by simp only [V]; split_ifs; exacts [meet_nonneg W, le_rfl]
  have key {c z} (m : (V c).1 z ≠ 0) : c ∈ s ∧ W.infty.1 z = 0 ∧ (W.size (ξ - c)).1 z = -(V c).1 z ∧ ∀ a, IsIntegral ℤ (d • a) → (W.size a).1 z ≤ 0 := by
    have mem : c ∈ s := by_contra fun n => by simp [V, n] at m
    have v : (V c).1 z = max (-(W.size (ξ - c)).1 z) 0 := by simp only [V, mem, meet, e]; rfl
    have l : (log ζ - log 2) * W.infty.1 z ≤ max ((W.size (ξ - c)).1 z) 0 := e c ▸ (h c mem).2.1.2 z
    have neg : (W.size (ξ - c)).1 z ≤ 0 := by grind
    have f : W.infty.1 z = 0 := le_antisymm (by rw [max_eq_right neg] at l; nlinarith) (W.infty_nonneg z)
    have O {x} (i : IsIntegral ℤ x) := (mem_localRing W f).2 (W.size_nonpos z x i f)
    refine ⟨mem, f, by grind, fun a i => (mem_localRing W f).1 ?_⟩
    convert mul_mem (O i) (add_mem (mul_mem (intCast_mem _ d) (sub_mem ((mem_localRing W f).2 neg) (natCast_mem _ ζ))) (O (int c (by simp [mem]))))
    simp only [ξ, zsmul_eq_mul]; field_simp; ring
  simp only [one_mul, mul_one, max_le_iff] at big
  have frac : ∃ a d : ℕ, d ≠ 0 ∧ d * ξ = a ∧ a + d ≤ exp (2 * log ζ) := by
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (sq_nonneg d)
    have k0 : k ≠ 0 := by rintro rfl; simp [n] at e
    have z : (1 : ℝ) ≤ ζ := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun z => by simp [z] at two; linarith [log_pos one_lt_two])
    have k1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero k0)
    have l := (log_le_log_iff (by positivity) (by positivity)).1 big.2
    rw [show (d : ℝ) ^ 2 = k from mod_cast e] at l
    refine ⟨k * ζ + 1, k, k0, by simp [ξ, show (d : Qbar) ^ 2 = k from mod_cast e, mul_add, k0], ?_⟩
    rw [two_mul, exp_add, exp_log (by positivity)]; push_cast; nlinarith
  refine ⟨log ζ, ξ, V, big.1, out, frac, pos, fun c c' ne => inf_eq_zero (pos c) (pos c') fun z m' => by_contra fun m => ?_,
    fun c m => by simpa only [V, m, ite_true] using (h c m).1.1.trans (h c m).1.2, fun a m b m' => by convert (h a m).2.2 b m' using 3; ring,
    fun m => (key m).2.imp_right (.imp_right fun h a m => h a (int a (by simp [m])))⟩
  obtain ⟨i, f, a, u⟩ := key m
  obtain ⟨i', -, a', -⟩ := key m'
  have := AllFields.abs_mul_le_exp ((W.abs_le_exp z _).2 fun _ => u _ (int _ (mem_union_right _ (mem_image₂_of_mem i i'))))
    (abs_add_le_exp (x := ξ - c') (y := -(ξ - c)) (d := max (-(V c).1 z) (-(V c').1 z)) f ((W.abs_le_exp ..).2 fun _ => by simp [a'])
      ((W.abs_le_exp ..).2 fun _ => by rw [W.size_neg]; simp [a]))
  rw [show ξ - c' + -(ξ - c) = c - c' by ring, inv_mul_cancel₀ (sub_ne_zero.2 ne)] at this
  simp only [W.abs_one, zero_add, one_le_exp_iff, le_sup_iff, neg_nonneg] at this
  exact this.elim (fun l => m (l.antisymm (pos c z))) fun l => m' (l.antisymm (pos c' z))

structure Huge where
  line : Pencil.Line L Qbar
  ξ : ℕ → Qbar
  u : ℕ → ℝ
  limit : ModelUltralimit (hyperfilter ℕ) (fun _ => L) u line.Ω
  big (j : ℕ) : j + 1 ≤ u j
  tendsto : Tendsto ξ (hyperfilter ℕ) cofinite
  frac (j) : ∃ a d : ℕ, d ≠ 0 ∧ d * ξ j = a ∧ a + d ≤ Real.exp (2 * u j)
  to_emb {ι : Type} [Finite ι] (X : L.Sub ι) : limit.To (fun _ => X) (line.emb X)
  member {Q : Width τ} [Q.Linear] (F : Frame W Q) : 0 < Q.scale → ∀ {α : Type} (w) (S : Finset α) (a b : α → Qbar) (ψ), ∃ Y, limit.To (fun j => F.model w S (fun t => a t + ξ j * b t) ψ) Y ∧
    line.Member F.sites (Q.scale * ∑ t ∈ S, max (ψ t) 0) (2 * #S / Q.scale) (fun c => F.model w S (fun t => a t + c * b t) ψ) Y ∧
      ∀ c (θ : ℝ), 0 < θ → ∀ X, X = (F.model w S (fun t => a t + c * b t) fun t => max (ψ t) 0 + θ / Q.scale) →
        distAt (θ • line.div c) Y (line.emb X) ≤ max (min w 1 - ∑ t ∈ S, max (ψ t) 0) 0 - rk X

theorem nonempty_huge : Nonempty (Huge W) := by
  obtain ⟨s, -, full⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Qbar)
  choose u ξ V big out frac h using fun n : ℕ => exists_fraction W (s n) (n.one_div_pos_of_nat (α := ℝ)) (n + 1)
  have pos (n) := (Nat.cast_add_one_pos n).trans_le (big n)
  obtain ⟨Ω, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) u Nat.hyperfilter_le_atTop pos
  have mem (c) : ∀ᶠ n in hyperfilter ℕ, c ∈ s n := by simpa using (full.mono_left Λ.le_atTop).eventually_ge_atTop {c}
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Λ.le_atTop
  obtain ⟨e, E⟩ := exists_constant Λ ((tendsto_atTop_mono (fun n => by linarith [big n]) tendsto_natCast_atTop_atTop).mono_left Λ.le_atTop)
  have one (c) : Tendsto (fun n => ddeg (V n c) / u n) (hyperfilter ℕ) (𝓝 1) := tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm' ((mem c).mono fun n m => by
    rw [div_sub_one (pos n).ne', norm_div, Real.norm_of_nonneg (pos n).le, div_le_iff₀ (pos n)]; exact (h n).degree c m) small
  choose D term z d using fun c => Λ.exists_div_of_tendsto (fun n => (h n).nonneg c) (one c)
  let Γ : Pencil.Line L Qbar := ⟨Ω, e, fun X => (E X).2, D, z, d, fun c c' ne => Λ.div_ext fun n => by simpa [term] using (h n).disjoint ne⟩
  refine ⟨Γ, ξ, u, Λ, big, le_cofinite_iff_eventually_ne.2 fun c => (mem c).mono fun j m (e : ξ j = c) => out j (e ▸ m), frac, fun X => (E X).1, fun {Q _} F p α w S a b ψ => ?_⟩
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
  refine ⟨Y, T, M, fun c θ q Z hZ => ?_⟩
  refine le_of_tendsto (T.tendsto_distAt (E _).1 (by simp [Γ, d, q.ne'])) ?_
  filter_upwards [all, mem c, (one c).eventually_const_lt one_pos] with n m k o
  have o := PosDiv.smul ⟨(h n).nonneg c, (div_pos_iff_of_pos_right (pos n)).1 o⟩ q
  have := le_iff_dist.1 (red_model_le (w := w) (ψ := ψ) (h n) F p m k o q)
  rw [← distAt_eq o, Spec.rk_eq, Spec.rk_eq, ← hZ, F.rk_model_eq (by simp)] at this
  simpa only [Γ, map_smul, term] using this

def huge : Huge W := (nonempty_huge W).some

abbrev axis : Pencil.Line L Qbar := (huge W).line

variable {W} {Q : Width τ} [Q.Linear] (F : Frame W Q) {α ι : Type} [Finite ι] {κ θ ε : ℝ}

theorem axis_member (p : 0 < Q.scale) (w) (S : Finset α) (a b : α → Qbar) (ψ) :
    ∃ Y, (axis W).Member F.sites (Q.scale * ∑ t ∈ S, max (ψ t) 0) (2 * #S / Q.scale) (fun c => F.model w S (fun t => a t + c * b t) ψ) Y ∧
      ∀ c, ∀ θ > 0, red (θ • (axis W).div c) ((axis W).emb (F.model w S (fun t => a t + c * b t) fun t => max (ψ t) 0 + θ / Q.scale)) ≤ red _ Y :=
  ((huge W).member F p w S a b ψ).imp fun Y ⟨_, M, h⟩ => ⟨M, fun c θ q => by
    rw [le_iff_dist, ← distAt_eq ((axis W).posDiv c q), Spec.rk_eq, Spec.rk_eq, Emb.rk_eq]
    exact (h c θ q _ rfl).trans_eq (congrArg (· - _) ((M.rk_eq c).trans (F.rk_model_eq (by simp) ..)).symm)⟩

theorem axis_cell (p : 0 < Q.scale) (z : 0 ≤ κ) : ∃ Y, (axis W).Member F.sites (Q.scale * κ) (2 / Q.scale) (fun c => cells F κ {c}) Y ∧
    ∀ c, ∀ θ > 0, red (θ • (axis W).div c) ((axis W).emb (cells F (κ + θ / Q.scale) {c})) ≤ red _ Y := by
  have e c κ : F.model 1 {()} (fun _ => c) (fun _ => κ) = cells F κ {c} := F.model_eq_of_equation (by simp)
  simpa [z, e] using axis_member F p 1 {()} 0 1 fun _ => κ

open Lin.Sub in
theorem axis_roch (p : 0 < Q.scale) {Z : Qbar → L.Sub ι} {Y : (axis W).Ω.Sub ι} (z : ∀ c, On F.sitesᶜ (Z c)) (y : On F.sitesᶜ Y) (b : Bdl Y) {B : Finset Qbar}
    (t : 0 < θ) (near : ∀ c ∉ B, distAt (θ • (axis W).div c) Y ((axis W).emb (Z c)) ≤ ε) (k0 : 0 < κ) (k1 : 2 * κ < 1) {j : ℕ} (d0 : 0 < δ)
    (e : j * θ = (1 + δ) * Q.scale) :
    ∃ A, Gauss.corank₃ A ≤ (1 + δ + j * κ) * (Gauss.corank₃ Y + ε) ∧
      ∀ c ∉ B, exc A (Z c ⊔ (cells F κ {c}).pow ι) ≤ κ * ((ht Y / Q.scale + 2 * κ * Gauss.corank₃ Y + (1 + δ) * ε) / δ + ε) := by
  classical
  obtain ⟨C, m, thick⟩ := axis_cell F p k0.le
  generalize axis W = Λ at *
  have rC : rk C = 1 - κ := by rw [m.rk_eq 0, rk_cells F k0.le]; simp; linarith
  have oC := m.on
  have iY : Indep Y C := by sites
  have iZ c : Indep (Λ.emb (Z c)) C := by have := Λ.emb.on (z c); sites
  have close {c} (n : c ∉ B) {η} (q : 0 < η) (l : η ≤ θ) : dist (red (η • Λ.div c) (Y ⊔ C.pow ι)) (red _ (Λ.emb (Z c) ⊔ C.pow ι)) ≤ κ * ε := by
    have := loss_red_anti (U := Λ.div c) ⟨Λ.div_nonneg c, by simp⟩ q l Y (Λ.emb (Z c))
    rw [loss_red_eq (Λ.posDiv c q), loss_red_eq (Λ.posDiv c t)] at this
    grw [dist_red_sup_le (Λ.posDiv c q) iY (iZ c), rC, sub_sub_cancel]
    gcongr; linarith [near c n]
  have split (V) (X : L.Sub ι) (P : L.Sub Unit) : red V (Λ.emb (X ⊔ P.pow ι)) = red V (Λ.emb X) ⊔ (red V (Λ.emb P)).pow ι := by
    rw [Hom.map_sup, red_sup (Λ.neutral _) (Λ.neutral _), Lax.map_pow, Lax.map_pow]
  obtain ⟨U, out, rfl⟩ := B.finite_toSet.infinite_compl.exists_subset_card_eq j
  obtain ⟨A, hA⟩ : ∃ A, A = U.inf fun u => Z u ⊔ (cells F (κ + θ / Q.scale) {u}).pow ι := ⟨_, rfl⟩
  refine ⟨A, ?_, fun c n => ?_⟩
  · grw [corank_eq_exc_top, hA, excess_finsetInf_le₃, sum_le_card_nsmul _ _ ((κ + θ / Q.scale) * (Gauss.corank₃ Y + ε)) fun u k => ?_]
    · rw [nsmul_eq_mul, ← mul_assoc, mul_add _ κ, ← mul_div_assoc, e, mul_div_cancel_right₀ _ p.ne', add_comm]
    have a := (abs_rk_sub_le ..).trans (distAt_eq (Λ.posDiv u t) Y _ ▸ near u (out k))
    simp only [Spec.rk_eq, Emb.rk_eq, abs_le] at a
    rw [← corank_eq_exc_top, corank_sup_pow (by have := z u; have := on_cells F (κ := κ + θ / Q.scale) (U := {u}); sites), rk_cells F (by positivity)]
    exact mul_le_mul (by simp only [card_singleton, Nat.cast_one, one_mul]; grind) (by simp only [Gauss.corank₃]; linarith) (corank_nonneg₃ _) (by positivity)
  have bK : Bdl (Y ⊔ C.pow ι) := Class.sup _ b (Class.pow _ m.bdl)
  obtain ⟨x, hx⟩ : ∃ x, exc (Λ.emb A) (Y ⊔ C.pow ι) = κ * x := ⟨_, (mul_div_cancel₀ _ k0.ne').symm⟩
  have upper : #U * (θ * (κ * x - κ * ε)) ≤ ht (Y ⊔ C.pow ι) - ht (Λ.emb A ⊔ (Y ⊔ C.pow ι)) := by
    refine le_trans ?_ (sum_loss_le_sub (S := U) (fun c _ => (Λ.posDiv c t).nonneg) ((Λ.disjoint_smul t.le).set_pairwise _) (Λ.neutral A) bK)
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun u k => ?_
    rw [map_smul, Λ.divisorDegree_div, smul_eq_mul, mul_one, Spec.loss_eq_exc_sub_exc, hx]
    gcongr _ * (_ - ?_)
    refine le_trans (excess_mono₃ ?_ le_rfl) ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (close (out k) t le_rfl)))
    refine ((red _).mono (Λ.emb.mono (hA.trans_le (Finset.inf_le k)))).trans ?_
    rw [split, red_sup_pow (iZ u)]; gcongr _ ⊔ Lin.Sub.pow ι ?_; exact thick u θ t
  have lower : Q.scale * (1 - 2 * κ) * Gauss.corank₃ (Λ.emb A ⊔ (Y ⊔ C.pow ι)) ≤ ht (Λ.emb A ⊔ (Y ⊔ C.pow ι)) := by
    have q := mul_pos p (sub_pos.2 k1)
    have l := thick 0 _ q
    rw [mul_div_cancel_left₀ _ p.ne'] at l
    have top : Λ.emb (cells F (κ + (1 - 2 * κ)) {0}) ⊔ C = ⊤ := eq_of_le_of_rk_le le_top <| by
      have le : cells F κ {1} ⊓ cells F (κ + (1 - 2 * κ)) {0} ≤ F.model 1 {0, 1} id fun c : Qbar => if c = 0 then κ + (1 - 2 * κ) else κ := fun x h => by
        rw [F.mem_model_iff (s := id) (by simp) fun _ _ _ _ n => ⟨n, by simp⟩]
        simp only [Lin.Sub.mem_inf, mem_cells] at h; simp_all
      have := (m.count_le _ 1).trans (rk_mono le)
      rw [F.rk_model_eq (by simp), inf_comm] at this
      rw [rk_sup_eq, Emb.rk_eq, rk_cells F (by linarith), rC]
      simp at this ⊢; grind
    have := mul_loss_le (Λ.posDiv 0 q).nonneg (Λ.neutral ((cells F (κ + (1 - 2 * κ)) {0}).pow ι)).1 (Class.sup _ (Λ.neutral A).1 bK)
    have sub : C.pow ι ≤ Λ.emb A ⊔ (Y ⊔ C.pow ι) := by order
    rwa [(Λ.neutral _).2, zero_add, map_smul, Λ.divisorDegree_div, smul_eq_mul, mul_one, Spec.loss_eq_exc_sub_exc, Lax.map_pow,
      excess_eq_zero₂.2 (le_trans (by rw [Lax.map_pow, Lax.map_pow]; gcongr Lin.Sub.pow ι ?_) ((red _).mono sub)), sub_zero, exc,
      top_unique (le_trans (by rw [← Lin.Sub.pow_sup, top]; simp) (sup_le_sup_left sub _)), rk_top] at this
  have key : x ≤ (ht Y / Q.scale + 2 * κ * Gauss.corank₃ Y + (1 + δ) * ε) / δ := by
    have c : Gauss.corank₃ (Λ.emb A ⊔ (Y ⊔ C.pow ι)) = κ * Gauss.corank₃ Y - κ * x := by
      have := corank_sup_pow iY
      rw [rC] at this; rw [exc] at hx; simp only [Gauss.corank₃] at *; linarith
    have x0 : 0 ≤ κ * x := hx ▸ exc_nonneg ..
    rw [← mul_assoc, e, ht_sup_pow b m.bdl iY, rC, ← Gauss.corank₃] at upper
    rw [c] at lower
    rw [le_div_iff₀ d0]
    refine le_of_mul_le_mul_left ?_ (mul_pos p k0)
    linear_combination upper + lower + mul_le_mul_of_nonneg_left m.ht_le (corank_nonneg₃ Y) + 2 * (mul_nonneg (mul_pos p k0).le x0) - κ * mul_div_cancel₀ (ht Y) p.ne'
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun η => κ * x + κ * ε + Nat.card ι * (2 / Q.scale * η))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 (κ * (x + ε)) (by ring))) ?_ |>.trans (by gcongr)
  filter_upwards [Ioc_mem_nhdsGT t] with η ⟨q, l⟩
  have : exc A (Z c ⊔ (cells F κ {c}).pow ι) = exc (red (η • Λ.div c) (Λ.emb A)) (red _ (Λ.emb (Z c ⊔ (cells F κ {c}).pow ι))) := by
    rw [exc, exc, ← red_sup (Λ.neutral _) (Λ.neutral _), ← Hom.map_sup]; simp only [Spec.rk_eq, Emb.rk_eq]
  grw [this, excess_triangle₄ _ (red _ (Λ.emb (Z c) ⊔ C.pow ι)), excess_triangle₄ _ (red _ (Y ⊔ C.pow ι)), Spec.excess_spec_le, hx, excess_le_dist₂, close n q l, excess_le_dist₂,
    split, red_sup_pow (iZ c), dist_sup_sup, dist_self, zero_add, dist_pow, m.dist_le c q]

end FormsAsCovers.Blur.Thick.Lines
