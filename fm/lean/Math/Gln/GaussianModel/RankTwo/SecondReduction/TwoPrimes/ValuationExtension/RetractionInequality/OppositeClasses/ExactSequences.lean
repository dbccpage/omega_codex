import Gln.GaussianModel.RankTwo.Descent.Classes.Order
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.QuotientClass

noncomputable section
namespace RankTwoForms.Falls
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent Surf

theorem lt_poles {k : Lin} [Tensor k] [Complete k] {T : Surf k} {N A B : ℕ → (Fun k).Sub Unit} {u : ℕ → ℝ} {d : ℕ → Fin 2 → ℝ} {w a} (l : B ≤ N) (w0 : 0 < w)
    (share : Tendsto (fun n => exc (N n) (A n) / u n) (hyperfilter ℕ) (𝓝 w)) (move : Tendsto (fun n => dist (B n) (N n ⊓ A n) / u n) (hyperfilter ℕ) (𝓝 0))
    (t : Tendsto d (hyperfilter ℕ) (𝓝 a))
    (h : ∀ᶠ n in hyperfilter ℕ, 0 < u n ∧ T.V.const (N n) ∧ T.V.field (A n) ∧ T.V.Subsheaf (B n) ∧ (T.poles (B n)).1 ≤ u n • d n) :
    (T.V.family.Rational fun n => sys (N n) (A n)) ∧ ∀ Z, T.Fixed Z → ∀ v < w * dot (T.cls Z) (T.proj (T.V.family.cls fun n => sys (N n) (A n))),
      ∀ᶠ n in hyperfilter ℕ, v * u n < dot (T.cls Z) (T.poles (B n)) := by
  have pos := (h.and (share.eventually_const_lt w0)).mono fun n h => (div_pos_iff_of_pos_right h.1.1).1 h.2
  have o : T.V.family.Over fun n => sys (N n) (A n) := (h.and pos).mono fun n h => Sys.over_sys.2 ⟨h.1.2.1, h.1.2.2.1, h.2⟩
  replace move : Tendsto (fun n => dist (B n) (N n ⊓ A n) / exc (N n) (A n)) (hyperfilter ℕ) (𝓝 0) :=
    zero_div w ▸ (move.div share w0.ne').congr' (h.mono fun n h => div_div_div_cancel_right₀ h.1.ne' ..)
  have m : Moves (fun n => sys (N n) (A n)) fun n => sys (N n) (B n) := ⟨_, _, _, l, rfl, rfl, move⟩
  replace share : Tendsto (fun n => exc (N n) (B n) / u n) (hyperfilter ℕ) (𝓝 w) :=
    one_mul w ▸ ((Varieties.Limit.tendsto_share o (.of_forall l) move).1.mul share).congr' (pos.mono fun n p => div_mul_div_cancel₀ p.ne')
  have eq : ∀ᶠ n in hyperfilter ℕ, 0 < exc (N n) (B n) ∧ T.poles (B n) = exc (N n) (B n) • T.cls (sys (N n) (B n)) := by
    filter_upwards [h, share.eventually_const_lt w0] with n ⟨u, c, _, b, _⟩ p
    exact ⟨(div_pos_iff_of_pos_right u).1 p, by rw [← poles_kernel c b.1, inf_eq_right.2 (l n)]⟩
  have terms : ∀ᶠ n in hyperfilter ℕ, T.Fixed (sys (N n) (B n)) ∧ (T.cls (sys (N n) (B n))).1 ≤ (exc (N n) (B n) / u n)⁻¹ • d n := by
    filter_upwards [h, eq] with n ⟨u, c, _, b, le⟩ ⟨p, e⟩
    refine ⟨fixed_sys.2 ⟨c, b.1, p, by rwa [inf_eq_right.2 (l n)]⟩, fun i => ?_⟩
    simpa [e, div_mul_eq_mul_div, le_div_iff₀' p] using le i
  replace t := (share.inv₀ w0.ne').smul t
  have r := (rational_of_fixed t terms).1
  refine ⟨m.rational o r, fun Z z v lt => Ultrafilter.frequently_iff_eventually.1 fun bad => ?_⟩
  obtain ⟨c, lo, hi⟩ := exists_between ((div_lt_iff₀' w0).2 (m.cls_eq o r ▸ lt))
  refine hi.not_ge (dot_proj_le_of_fixed t terms z ?_)
  filter_upwards [h, eq, bad, (share.const_mul c).eventually_const_le ((div_lt_iff₀ w0).1 lo)] with n h ⟨p, e⟩ bad big
  rw [e, dot_smul_right] at bad
  rw [← mul_div_assoc, le_div_iff₀ h.1] at big
  exact le_of_mul_le_mul_left (by linarith) p

variable {C A : Ground} {e : C.Hom A} {R : Set Site} (s : Retraction e.emb R)

theorem field_ultrapower {Y : (Fun A.k).Sub Unit} (o : On Rᶜ Y) (y : A.S.V.field Y) : C.S.V.field (s.upow _ Y : (Fun C.k).Sub Unit) := by
  obtain ⟨Y, _, r, rfl⟩ := exists_ultralimit_on o
  rw [s.retractionUltrapower_ultralimit _ r, ← fieldOver_id]
  exact C.S.fieldOver_spec s.toPSpec s.countable s.on s.fixes r (e.change.field_eq ▸ y)

def kernel (J : (Fun A.k).Sub Unit) (B : (Fun C.k).Sub Unit) : (Fun C.k).Sub Unit := s.upow _ (J ⊔ Fun.map e.emb B)

theorem kernel_mem {J N B} (j : On Rᶜ J) (n : On Rᶜ N) (b : On Rᶜ B) (l : J ≤ Fun.map e.emb N) (l' : B ≤ N) : kernel s J B ∈ Set.Icc B N :=
  have o := Class.sup _ j ((Fun.map e.emb).on b)
  ⟨((s.upow _).fixes b).ge.trans ((s.upow _).mono ((Fun.map e.emb).on b) o le_sup_right),
    ((s.upow _).mono o ((Fun.map e.emb).on n) (sup_le l (Lax.mono _ l'))).trans ((s.upow _).fixes n).le⟩

theorem sequence_le {N B : ℕ → (Fun C.k).Sub Unit} {J : ℕ → (Fun A.k).Sub Unit} {σ : ℝ} (oN : ∀ n, On Rᶜ (N n)) (oB : ∀ n, On Rᶜ (B n))
    (oJ : ∀ n, On Rᶜ (J n)) (c : ∀ n, A.S.V.const (J n)) (l : ∀ n, J n ≤ Fun.map e.emb (N n)) (p : C.S.V.family.Rational fun n => sys (N n) (B n)) (s0 : 0 < σ)
    (s1 : σ < 1) (share : Tendsto (fun n => exc (J n) (Fun.map e.emb (B n)) / exc (N n) (B n)) (hyperfilter ℕ) (𝓝 σ)) :
    letI Q n := sys (N n) (kernel s (J n) (N n ⊓ B n) ⊔ B n)
    Tendsto (fun n => (Q n).rank / exc (N n) (B n)) (hyperfilter ℕ) (𝓝 (1 - σ)) ∧ C.S.V.family.Rational Q ∧ ∀ α, Nef α →
      (1 - σ) * dot α (C.S.proj (C.S.V.family.cls Q)) + σ * dot (e.cl α) (A.S.proj (A.S.V.family.cls fun n => sys (J n) (Fun.map e.emb (B n)))) ≤
        dot α (C.S.proj (C.S.V.family.cls fun n => sys (N n) (B n))) := by
  obtain ⟨D, oD, le, move, conv⟩ : ∃ D : ℕ → _, (∀ n, On Rᶜ (D n)) ∧ D ≤ N ∧ Tendsto (fun n => dist (D n) (N n ⊓ B n) / exc (N n) (B n)) (hyperfilter ℕ) (𝓝 0) ∧
      C.S.V.family.Converges fun n => sys (N n) (D n) := by
    obtain ⟨D, le, move, conv⟩ := p.exists_converges
    choose g fix o using fun n => exists_perm_off_family s.countable (X := ![N n, B n]) (Fin.forall_fin_two.2 ⟨oN n, oB n⟩) fun _ : Unit => D n
    have a n : perm (g n) (N n) = N n := fix n 0
    have b n : perm (g n) (B n) = B n := fix n 1
    exact ⟨_, (o · ()), fun n => a n ▸ Lax.mono _ (le n), move.congr fun n => by rw [← (perm (g n)).dist_eq, Hom.map_inf, a, b],
      by convert conv using 2 with n; exact (sys_eq_iff.2 ⟨g n, a n, rfl⟩).symm⟩
  have field {B : (Fun C.k).Sub Unit} (b : C.S.V.field B) : A.S.V.field (Fun.map e.emb B) := by simpa [IsChange.toChange_apply] using e.change.toChange.field b
  have o n := Class.inf _ (oN n) (oB n)
  have off {B n} (b : On Rᶜ B) := Class.sup _ (oJ n) ((Fun.map e.emb).on b)
  have mem n := kernel_mem s (oJ n) (oN n) (o n) (l n) inf_le_left
  have inf n : N n ⊓ (kernel s (J n) (N n ⊓ B n) ⊔ B n) = kernel s (J n) (N n ⊓ B n) := by
    rw [inf_comm, sup_inf_assoc_of_le _ (mem n).2, inf_comm (B n), sup_eq_left.2 (mem n).1]
  have same n : J n ⊓ Fun.map e.emb (N n ⊓ B n) = J n ⊓ Fun.map e.emb (B n) := by rw [Hom.map_inf, ← inf_assoc, inf_eq_left.2 (l n)]
  have whole := Eventually.mono p.over fun _ => Sys.over_sys.1
  have rank : Tendsto (fun n => exc (N n) (kernel s (J n) (N n ⊓ B n) ⊔ B n) / exc (N n) (B n)) (hyperfilter ℕ) (𝓝 (1 - σ)) :=
    (share.const_sub 1).congr' <| whole.mono fun n h => by
      dsimp only
      rw [one_sub_div h.2.2.ne', excess_eq_rank_sub_rank_inf₂ _ (_ ⊔ _), inf, kernel, (s.upow _).rk_eq (off (o n)), excess_eq_rank_sub_rank_inf₂ (J n), ← same]
      congr 1; linarith [rk_sup_add_inf (J n) (Fun.map e.emb (N n ⊓ B n)), (Fun.map e.emb).rk_eq (N n ⊓ B n), excess_eq_rank_sub_rank_inf₂ (N n) (B n)]
  have key : ∀ᶠ n in hyperfilter ℕ, C.S.V.Subsheaf (D n) ∧ ∀ α, Nef α → dot α (C.S.poles (kernel s (J n) (D n))) +
      dot (e.cl α) (A.S.poles (J n ⊓ Fun.map e.emb (D n))) ≤ exc (N n) (D n) * dot α (C.S.cls (sys (N n) (D n))) := conv.term.mono fun n h => by
    obtain ⟨k, f, -, d⟩ := fixed_sys.1 h
    simp only [← dot_smul_right, ← poles_kernel k f, inf_eq_right.2 (le n)] at d ⊢
    exact ⟨d, fun _ => Exact.le e s (oD n) (oJ n) d (c n)⟩
  have deg : ∀ᶠ n in hyperfilter ℕ, (C.S.poles (kernel s (J n) (D n))).1 + (A.S.poles (J n ⊓ Fun.map e.emb (D n))).1 ≤
      exc (N n) (B n) • (exc (N n) (D n) / exc (N n) (B n)) • (C.S.cls (sys (N n) (D n))).1 := by
    filter_upwards [key, whole] with n h w i
    have := h.2 _ (C.S.nef_rulings (a := Pi.single (i + 1) 1) (by simp))
    rw [show ∀ a, e.cl (a, 0) = (a, 0) by simp [IsChange.cl]] at this
    rw [smul_smul, mul_div_cancel₀ _ w.2.2.ne']
    fin_cases i <;> simpa using this
  have one := (Varieties.Limit.tendsto_share p.over (.of_forall le) move).1
  have small {f : ℕ → ℝ} (p : ∀ n, 0 ≤ f n) (h : ∀ n, f n ≤ dist (D n) (N n ⊓ B n)) : Tendsto (fun n => f n / exc (N n) (B n)) (hyperfilter ℕ) (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (p n) (exc_nonneg ..)) (fun n => div_le_div_of_nonneg_right (h n) (exc_nonneg ..)) move
  obtain ⟨r, quot⟩ := lt_poles (T := C.S) (B := fun n => kernel s (J n) (D n)) (fun n => (kernel_mem s (oJ n) (oN n) (oD n) (l n) (le n)).2) (sub_pos.2 s1) rank
    (small (fun _ => dist_nonneg) fun n => by
      rw [inf]; exact ((s.upow _).dist_le (off (oD n)) (off (o n))).trans ((dist_sup_sup ..).trans (by rw [dist_self, zero_add, Emb.dist_eq])))
    (one.smul (tendsto_fst_proj conv)) (by
      filter_upwards [key, whole, deg] with n k w d
      have y := Exact.subsheaf e s (off (oD n)) (Class.sup _ (subsheaf_const (c n)) (e.change.subsheaf k.1))
      exact ⟨w.2.2, w.1, Class.sup _ (field_ultrapower s (off (o n)) (Class.sup _ (A.S.V.le (c n)) (field (Class.inf _ (C.S.V.le w.1) w.2.1)))) w.2.1, y,
        (le_add_of_nonneg_right (nef_poles _).fst_nonneg).trans d⟩)
  obtain ⟨-, sub⟩ := lt_poles (T := A.S) (B := fun n => J n ⊓ Fun.map e.emb (D n)) (fun _ => inf_le_left) s0 share
    (small (fun _ => dist_nonneg) fun n => by rw [← same]; exact (dist_inf_inf ..).trans (by rw [dist_self, zero_add, Emb.dist_eq]))
    (one.smul (tendsto_fst_proj conv)) (by
      filter_upwards [key, whole, deg] with n k w d
      exact ⟨w.2.2, c n, field w.2.1, Class.inf _ (subsheaf_const (c n)) (e.change.subsheaf k.1), (le_add_of_nonneg_left (nef_poles _).fst_nonneg).trans d⟩)
  refine ⟨by simpa only [Sys.rank_sys], r, fun α a => a.induction (isClosed_le (by fun_prop) (by fun_prop)) fun Z z => add_le_of_forall_lt fun u a v b => ?_⟩
  rw [e.change.cl_cls z] at b
  rw [Moves.cls_eq ⟨_, _, _, le, rfl, rfl, move⟩ p.over conv.rational, ← one_mul (dot ..)]
  refine ge_of_tendsto (one.mul (tendsto_dot_proj conv _)) ?_
  filter_upwards [key, whole, quot Z z u a, sub _ (e.change.fixed z) v b] with n k w a b
  rw [← e.change.cl_cls z] at b
  rw [div_mul_eq_mul_div, le_div_iff₀ w.2.2]; linarith [k.2 _ (nef_cls Z)]

end RankTwoForms.Falls
