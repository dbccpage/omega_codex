import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.IntegralSeries

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology ValuedField Square Planes Cells Taylor

variable {ι : Type} [Finite ι] {S : Set Site} {θ a b D E : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K]

theorem Cells.excess_fibMod_le (X Y : (K.Red D).Sub ι) (p : 0 < θ) (l : θ ≤ D) : exc (fibMod θ (raiseMod X)) (fibMod θ (raiseMod Y)) ≤ D / θ * exc X Y := by
  have d := p.trans_le l; have := raiseMod_le_ball X; have := ball_le_raiseMod Y
  rw [excess_fibMod _ _, excess_eq_len _ _, mul_comm, div_mul_div_cancel₀ d.ne']
  gcongr; exacts [inf_le_left, le_sup_left]

theorem Cells.range_redMod (G : K.Map ι ι) : (redMod D G.graph).map .snd = fibMod D (G.act (ball 0)) := by
  rw [← fibMod_lat, ← fibMod_map _ (lat_le_ball _), IsScalingEmbedding.lat_map_snd, ← act_eq_relImage, fibMod_inf_ball]

theorem Cells.corank_map_snd_sup_add_le {L : Lin} [Ranked L] (Y : L.Sub (Unit ⊕ Unit)) (N) :
    exc ⊤ (Y.map .snd ⊔ N) + exc ⊤ ((Y ⊔ N.pow _).comap .inl) ≤ exc ⊤ (Y.map .fst) + (1 - rk N) := by
  rw [show 1 - rk N = exc ⊤ N by simp [exc]]
  refine le_trans (add_le_add (excess_mono₃ le_rfl ?_) le_rfl) (((corank_eq_map_snd_add_comap_inl (Y ⊔ N.pow _)).symm.trans (corank_eq_map_fst_add_comap_inr _)).trans_le (add_le_add ?_ ?_))
  · grw [Lin.Sub.map_sup, pow_map_le, pow_unit]
  · exact excess_mono₃ le_rfl (by gcongr; exact le_sup_left)
  · exact excess_mono₃ le_rfl (map_le_iff.1 (le_sup_of_le_right (by simpa using pow_map_le (.inr : Mat Unit (Unit ⊕ Unit)) N)))

theorem Cells.len_step {M : K.Mod Unit} {C : K.Sub Unit} (h : sub C ⊓ ball a ≤ M) (l : a ≤ b) :
    len (ball 0) (M ⊔ ball b) ≤ len (ball 0) (M ⊔ ball a) + (b - a) * (1 - rk C) := by
  have k := len_sup_eq (ball a) (twist a (lat C)) (ball b)
  rw [sup_of_le_left (by simp [twist_lat]), len_ball_ball l, show len (twist a (lat C)) (ball b) = (b - a) * rk C by
    rw [← len_lat_ball C (sub_nonneg.2 l), ← len_twist a (lat C) _]; simp, twist_lat] at k
  have : len (M ⊔ ball a) (M ⊔ ball b) ≤ len (ball a) (sub C ⊓ ball a ⊔ ball b) := by
    rw [← len_sup, ← sup_sup_distrib_left, sup_left_comm, len_sup]; gcongr
  simp at k; linarith [len_triangle (ball 0) (M ⊔ ball a) (M ⊔ ball b)]

end

namespace HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {Φ : HugePrime Q W} {p : RayPrime}

theorem corank_deep_sup_across (n : 0 ≤ a) (d : 0 ≤ D) (big : 2 * (a + D) < θ) :
    (Φ.gauge S p).CorankTendsto (fun s => s.2.red θ (Φ.deep s.1.2.1 a s.1.2.2) ⊔ s.2.red θ (Φ.across p.frob s.1.2.1 D s.1.2.2)) (D / θ * a) := by
  have := Φ.unit_pos; have t : 0 < θ := by linarith
  refine tendsto_const_nhds.congr' (eventually_gauge.2 (.of_forall fun _ u => ?_))
  filter_upwards [eventually_short (volOf_pos (a := 1 / 8) (by simp)), eventually_width fun ℓ => (a / Φ.unit + D / Φ.unit) * mass (cell u ℓ 1)] with s h w x
  have := mass_cell_pos (u := u) h.1
  simp only [gauge, weight, deep, across]
  rw [mul_assoc, x.corank_cell_sup_shift_cell t s.2 ((sideOf_le_iff (by simp)).2 h.2.1) (by positivity) (by positivity) (by rw [← add_div, ← mul_div_assoc]; gcongr) w]; field_simp

theorem above_staircase {C : ℝ → L.Sub Unit} {M : Φ.Star.Mod Unit} {Z} (o : ∀ t, On S (C t)) (z : Φ.Germ S (fibMod E M) Z)
    (h : ∀ t, sub (Φ.diag (Φ.old (C t))) ⊓ ball t ≤ M ∧ M ≤ sub (Φ.diag (Φ.old (C t))) ⊔ ball t) (top : ball a ≤ M) (pos : 0 < a) (le : a ≤ E) (d : 0 < D)
    (big : 2 * (a + D) < θ) : (Φ.gauge S p).Above (fun s => reduced θ Z s ⊔ s.2.red θ (Φ.across p.frob s.1.2.1 D s.1.2.2)) (D / θ * len (ball 0) M) := by
  have t : 0 < θ := by linarith
  have e := pos.trans_le le
  let N (a) (s : Stage Q × Local Φ p) := s.2.red θ (Φ.deep s.1.2.1 a s.1.2.2) ⊔ s.2.red θ (Φ.across p.frob s.1.2.1 D s.1.2.2)
  have step {δ} (q : 0 < δ) (k : ℕ) (l : k * δ ≤ a) :
      (Φ.gauge S p).Above (fun s => reduced θ Z s ⊔ N (k * δ) s) (D / θ * (len (ball 0) (M ⊔ ball (k * δ)) - δ * rk (C (k * δ)))) := by
    induction k with
    | zero => exact fun ε e => .of_forall fun s => le_trans (by simp [len_of_le]; exact (neg_nonpos.2 (by have := rk_nonneg (C 0); positivity)).trans e.le) <|
        mul_nonneg ((Φ.gauge S p).nonneg s) (exc_nonneg ..)
    | succ k ih => ?_
    rw [Nat.cast_succ, add_one_mul] at l ⊢
    have n : 0 ≤ k * δ := by positivity
    generalize k * δ = b at *
    have c := z.le (p := p) (θ := θ) e ((germ_redMod_diag_baseSubspace (o (b + δ))).sup (germ_ball (by positivity) (l.trans le))) (by
      grw [sup_comm, ← fibMod_sub, ← fibMod_sup (ball_le_ball (by positivity)), sup_comm, ← (h _).2])
    have r := (Tendsto.sub (corank_deep_sup_across (Φ := Φ) (S := S) (p := p) (a := b + δ) (θ := θ) (by positivity) d.le (by linarith))
      (corank_deep_sup_across (θ := θ) n d.le (by linarith))).mul_const (1 - rk (C (b + δ)))
    have far := mul_le_mul_of_nonneg_left (len_step (h b).1 (le_add_of_nonneg_right q.le)) (div_pos d t).le
    rw [Φ.diag.rk_eq, rk_baseSubspace] at far
    intro ε (e : 0 < ε)
    have e : 0 < ε / 3 := by positivity
    filter_upwards [ih (by linarith) _ e, Tendsto.eventually_le_const e c, r.eventually_const_le (sub_lt_self _ e),
      (eventually_gauge (P := fun s => S ⊆ s.1.2.2.2.sitesᶜ)).2 (.of_forall fun _ _ => (Cells.eventually_short one_pos).mono fun _ h _ => h.2.2)] with s ih c r off
    have K φ := On.mono (s.1.2.2.2.on_K φ) (Set.subset_compl_comm.1 off)
    have mul a := corank_sup_redMod (J := N a s) t (s.2.point.on (o (b + δ))) ((On Sᶜ).sup ((s.2.red θ).on (K _)) ((s.2.red θ).on (K _)))
    simp only [← s.2.red_apply, pow_unit, Spec.rk_eq] at mul
    rw [reduced, reduced, sup_assoc, ← pow_sup, sup_eq_right.2 (Φ.deep_anti (by positivity) (l.trans le) _), s.2.red_sup_pow (A := C (b + δ)) (E := Φ.deep _ _ _) t (by simpa using o _) (K _), pow_unit] at c
    have anti : N (b + δ) s ≤ N b s := sup_le_sup_right ((s.2.red θ).mono (Φ.deep_anti n (by linarith) _)) _
    suffices k : exc ⊤ (reduced θ Z s ⊔ N b s) + exc ⊤ (N (b + δ) s ⊔ s.2.red θ (C (b + δ))) ≤ exc ⊤ (reduced θ Z s ⊔ N (b + δ) s) +
        exc ⊤ (N b s ⊔ s.2.red θ (C (b + δ))) + exc (reduced θ Z s) (s.2.red θ (C (b + δ)) ⊔ s.2.red θ (Φ.deep s.1.2.1 (b + δ) s.1.2.2)) by
      rw [mul, mul] at k
      linear_combination mul_le_mul_of_nonneg_left k ((Φ.gauge S p).nonneg s) + ih + c + r + far
    grw [← excess_mono₃ (a := reduced θ Z s) (b := N (b + δ) s ⊔ s.2.red θ (C (b + δ))) le_rfl (sup_le le_sup_right (le_sup_of_le_left le_sup_left))]
    generalize N (b + δ) s = B, N b s = A, reduced θ Z s = Y, s.2.red θ (C (b + δ)) = X at anti
    have k := excess_mono₃ (a := A) (b := Y ⊔ (B ⊔ X)) (d := Y ⊔ B) le_rfl (by order)
    simp only [exc, top_sup_eq] at k ⊢
    linarith [rk_mono (show A ⊔ X ≤ A ⊔ (Y ⊔ (B ⊔ X)) by order), rk_mono (show A ⊔ (Y ⊔ B) ≤ Y ⊔ A by order)]
  intro ε (q : 0 < ε)
  obtain ⟨k, large⟩ := exists_nat_gt (D / θ * a / (ε / 2))
  have k₀ : (0 : ℝ) < k := lt_trans (by positivity) large
  filter_upwards [step (div_pos pos k₀) k (mul_div_cancel₀ _ k₀.ne').le _ (half_pos q)] with s h
  have := (Φ.gauge S p).nonneg s
  grw [mul_div_cancel₀ _ k₀.ne', sup_eq_left.2 top, rk_le_one, excess_mono₃ le_rfl (sup_le_sup_left (le_sup_right : _ ≤ N a s) _)] at h
  linear_combination h + (div_lt_comm₀ (half_pos q) k₀).1 large

theorem weight_mul_corank_le (d : 0 ≤ D) (t u s) : Φ.weight u s * (1 - rk (Φ.across t u D s)) ≤ D := by
  have := Φ.unit_pos
  obtain z | z := (profile_cell (u := u) (ℓ := s.1) zero_le_one).mass_nonneg.eq_or_lt; simp [weight, ← z, d]
  grw [weight, across, mul_assoc, s.2.width_mul_corank_kernel_le ((Φ.profile_deep d).shift _), mass_shift, mass_cell (_ / _)]; field_simp; rfl

variable [Q.Saturated] [Q.Interpolation] [HasCopies L] {G : Φ.Star.Map Unit Unit} (T : Φ.Terms S p G.graph) (g : Φ.IntegralOn S p G)
  {C : ℝ → L.Sub Unit} (o : ∀ t, On S (C t)) (top : ball a ≤ G.act (ball 0)) (pos : 0 < a)
  (h : ∀ t, sub (Φ.diag (Φ.old (C t))) ⊓ ball t ≤ G.act (ball 0) ∧ G.act (ball 0) ≤ sub (Φ.diag (Φ.old (C t))) ⊔ ball t)
  (cross : ∀ θ > 0, T.AtLeast p.frob θ .inl (1 - len (ball 0) (G.act (ball 0)) / θ))
include g o top pos h cross

theorem Terms.onto_across {Z R} (z : Φ.Germ S (redMod (D + θ) G.graph) Z) (r : Φ.Germ S (fibMod (D + θ) (G.act (ball 0))) R) (d : 0 < D)
    (big : 2 * (a + D) < θ) : (Φ.gauge S p).LeUpToNegligibleRank (reduced θ R) fun s => (reduced θ Z s).map .snd ⊔ s.2.red θ (Φ.across p.frob s.1.2.1 D s.1.2.2) := by
  have l : 0 < θ := by linarith
  have e := add_pos d l
  refine (((z.map_le e r (range_redMod G).le).sup .rfl).symm_of_le fun ε q => ?_).mono (fun _ => le_sup_left) fun _ => le_rfl
  have q : 0 < ε / 3 := by positivity
  filter_upwards [above_staircase (p := p) o r h top pos (by linarith) d big _ q,
    T.above (cross θ l) z e d l (fun x u s => (x.red_cell_le l s.2 (div_pos d Φ.unit_pos).le (add_div ..).ge).1) _ q,
    Tendsto.eventually_le_const q ((g.keeps e).top_le e z (by obtain ⟨_, v⟩ := exists_redMod g.act e; rw [v]; simp) l)] with s stair value total
  have k := corank_map_snd_sup_add_le (reduced θ Z s) (s.2.red θ (Φ.across p.frob s.1.2.1 D s.1.2.2))
  have size : (Φ.gauge S p).w s * _ ≤ _ := weight_mul_corank_le d.le p.frob s.1.2.1 s.1.2.2
  rw [Spec.rk_eq] at k
  linear_combination mul_le_mul_of_nonneg_left k ((Φ.gauge S p).nonneg s) + stair + value + total + size

theorem Terms.onto {Y} (y : Φ.Germ S (redMod D G.graph) Y) (le : a ≤ D) (t : 0 < θ) :
    ∃ E ≥ D, ∃ R, Φ.Germ S (fibMod E (G.act (ball 0))) R ∧ (Φ.gauge S p).LeUpToNegligibleRank (reduced θ R) fun s => (reduced θ Y s).map .snd := by
  have d := pos.trans_le le
  obtain ⟨Λ, big⟩ := exists_gt (2 * (a + (D + θ)))
  have k : θ ≤ Λ := by linarith
  have l : D ≤ D + θ + Λ := by linarith
  obtain ⟨Z, z, -⟩ := T.exists_germ (D + θ + Λ)
  obtain ⟨R, r⟩ : ∃ R, Φ.Germ S _ R := ⟨_, z.map .snd⟩
  have z' := z.shallower (d.trans_le l) d l
  rw [range_redMod] at r; rw [fibMod_raiseMod_redMod _ d l] at z'
  refine ⟨_, l, R, r, Gauge.LeUpToNegligibleRank.trans (squeeze_zero (fun s => mul_nonneg ((Φ.gauge S p).nonneg s) (exc_nonneg ..)) (fun s => ?_)
    (mul_zero (Λ / θ) ▸ Tendsto.const_mul _ (T.onto_across g o top pos h cross z r (add_pos d t) big))) ((z'.le d y le_rfl).map _)⟩
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (excess_fibMod_le _ _ t k)) ((Φ.gauge S p).nonneg s)
  simp only [raiseMod_sup, fibMod_sup (raiseMod_le_ball _), fibMod_raiseMod_map _ _ t k, reduced, s.2.red_apply, fibMod_raiseMod_redMod _ t k]
  simp only [← s.2.red_apply]
  refine excess_mono₃ le_rfl (sup_le (by gcongr; exact le_sup_left) ?_)
  refine (s.2.red_cell_le t _ (div_pos d Φ.unit_pos).le (add_div ..).ge).2.trans fun x m => mem_map_snd.2 ⟨0, (s.2.red θ).mono le_sup_right ?_⟩
  rw [Lax.map_pow]; exact mem_pow.2 (Sum.forall.2 ⟨fun _ => zero_mem _, fun _ => m⟩)

theorem Terms.divisor : Φ.Divisor S p G := by
  have i : Function.Injective G := (G.injective_iff_surjective rfl).2 (G.surjective_iff.2 (by simpa using span.mono top))
  refine .of_keeps (c := a) g (by grw [top, preact_act, G.injective_iff.1 i]; simp) ((eventually_ge_atTop a).mono fun D le => ?_)
  have d := pos.trans_le le
  have raise {D} (l : a ≤ D) : raiseMod (fibMod D (G.act (ball 0))) = G.act (ball 0) := by
    rw [raiseMod_fibMod _ (pos.trans_le l), inf_eq_left.2 g.act, sup_eq_left.2 ((ball_le_ball l).trans top)]
  have cork {D θ R} (l : a ≤ D) (r : Φ.Germ S (fibMod D (G.act (ball 0))) R) : (Φ.gauge S p).CorankTendsto (reduced θ R) (len (ball 0) (G.act (ball 0))) := by
    have d := pos.trans_le l
    convert r.corankTendsto_of_germ d
    rw [excess_eq_len _ _, raiseMod_top, raise l, mul_div_cancel₀ _ d.ne']
  obtain ⟨Y, y, -⟩ := T.exists_germ D
  obtain ⟨X, x⟩ : ∃ R, Φ.Germ S _ R := ⟨_, y.map .snd⟩
  refine ⟨Y, X, y, x, fun θ t => ?_⟩
  obtain ⟨E, l, R, r, onto⟩ := T.onto g o top pos h cross y le t
  rw [range_redMod] at x
  have k : (Φ.gauge S p).LeUpToNegligibleRank (reduced θ R) (reduced θ X) :=
    ((r.shallower (d.trans_le l) d l).le d x (by rw [raise (le.trans l)])).mono (fun s => (s.2.red θ).mono le_sup_left) fun _ => le_rfl
  exact (k.symm (cork (le.trans l) r) (cork le x)).trans onto

end HugePrime
end RankTwoForms.Integers
