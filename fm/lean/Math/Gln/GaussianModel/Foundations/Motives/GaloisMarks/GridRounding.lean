import Gln.GaussianModel.Foundations.Motives.GaloisMarks.LatticeExpressions

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set GaussianFoundations.Flag
variable {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α} {a b : ℕ → α} {δ c c' e e' x : ℝ} {n : ℕ}

def below (δ c : ℝ) (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ .range n, (Ici (c + k * δ)).indicator (fun _ => δ) x

theorem below_mem (hδ : 0 ≤ δ) (n : ℕ) (h : c ≤ x) : min (x - c) (n * δ) ≤ below δ c n x ∧ below δ c n x ≤ min (x - c + δ) (n * δ) := by
  induction n with
  | zero => simp [below]; linarith
  | succ n ih => rw [below, Finset.sum_range_succ, ← below, indicator_apply]; push_cast; simp only [mem_Ici]; grind

theorem sum_rk (y : Flag α) (δ c : ℝ) (n : ℕ) :
    Integrable (below δ c n) y.law ∧ δ * ∑ k ∈ .range n, rk (y (c + k * δ)) = ∫ x, below δ c n x ∂y.law := by
  have i (k : ℕ) (_ : k ∈ Finset.range n) := (integrable_const (μ := y.law) δ).indicator (measurableSet_Ici (a := c + k * δ))
  refine ⟨integrable_finsetSum _ i, ?_⟩
  simp only [below, integral_finsetSum _ i]; simp [Finset.mul_sum, mul_comm]

theorem sum_rk_inf (y z : Flag α) (δ c c' : ℝ) (n : ℕ) : Integrable (fun p => below δ c n p.1 * below δ c' n p.2) (joint y z) ∧
    δ ^ 2 * ∑ k ∈ .range n ×ˢ .range n, rk (y (c + k.1 * δ) ⊓ z (c' + k.2 * δ)) = ∫ p, below δ c n p.1 * below δ c' n p.2 ∂joint y z := by
  have m (k : ℕ × ℕ) := (measurableSet_Ici (a := c + k.1 * δ)).prod (measurableSet_Ici (a := c' + k.2 * δ))
  have i (k) (_ : k ∈ Finset.range n ×ˢ Finset.range n) := (integrable_const (μ := joint y z) (δ ^ 2)).indicator (m k)
  have e (p : ℝ × ℝ) : below δ c n p.1 * below δ c' n p.2 =
      ∑ k ∈ .range n ×ˢ .range n, (Ici (c + k.1 * δ) ×ˢ Ici (c' + k.2 * δ)).indicator (fun _ => δ ^ 2) p := by
    simp only [below, Finset.sum_mul_sum, Finset.sum_product, indicator_apply, mem_prod, ite_zero_mul_ite_zero, sq]
  simp only [e]
  refine ⟨integrable_finsetSum _ i, ?_⟩
  rw [integral_finsetSum _ i, Finset.mul_sum]; congr! 1 with k
  rw [integral_indicator_const _ (m k), (isJoint y z).quadrant, smul_eq_mul, mul_comm]

def Rounds (δ c e : ℝ) (y : Flag α) (a : ℕ → α) : Prop := ∀ k : ℕ, y (c + k * δ) ≤ a k ∧ a k ≤ y (c - e + k * δ)

theorem rounds_of_mem {τ : ℕ → ℝ} (h : ∀ k : ℕ, τ k ∈ Icc (c - e + k * δ) (c + k * δ)) (y : Flag α) : Rounds δ c e y fun k => y (τ k) :=
  fun k => ⟨y.step_le (h k).2, y.step_le (h k).1⟩

namespace Rounds

theorem mean (h1 : rk (⊤ : α) = 1) (h : Rounds δ c e y a) (hδ : 0 ≤ δ) (he : 0 ≤ e) (s : y.LawSupportedIn (Icc c (c + n * δ))) :
    δ * ∑ k ∈ .range n, rk (a k) ∈ Icc (y.mean - c) (y.mean - c + e + δ) := by
  have i (d : ℝ) : ∫ x, x + d ∂y.law = y.mean + d := by rw [integral_add y.integrable (by fun_prop)]; simp [h1, Flag.mean]
  constructor
  · calc _ = _ := (i (-c)).symm
      _ ≤ _ := integral_mono_ae (by fun_prop) (sum_rk y δ c n).1 <| Filter.Eventually.mono s fun x hx =>
        le_trans (le_min le_rfl (by linarith [hx.2])) (below_mem hδ n hx.1).1
      _ ≤ _ := by rw [← (sum_rk ..).2]; gcongr with k; exact (h k).1
  · calc _ ≤ δ * ∑ k ∈ .range n, rk (y (c - e + k * δ)) := by gcongr with k; exact (h k).2
      _ = _ := (sum_rk ..).2
      _ ≤ ∫ x, x + (e + δ - c) ∂y.law := integral_mono_ae (sum_rk ..).1 (by fun_prop) <| Filter.Eventually.mono s fun x hx =>
        (below_mem hδ n (by linarith [hx.1])).2.trans (min_le_of_left_le (by linarith))
      _ = _ := by rw [i]; ring

theorem dist (h1 : rk (⊤ : α) = 1) (h : Rounds δ c δ y a) (h' : Rounds δ c δ z b) (hδ : 0 ≤ δ) (s : y.LawSupportedIn (Icc c (c + n * δ)))
    (s' : z.LawSupportedIn (Icc c (c + n * δ))) (m : y.mean = z.mean) : |dist y z - 2 * (δ * ∑ k ∈ .range n, exc (a k) (b k))| ≤ 4 * δ := by
  have r : Rounds δ c δ (y ⊓ z) fun k => a k ⊓ b k := fun k => ⟨inf_le_inf (h k).1 (h' k).1, inf_le_inf (h k).2 (h' k).2⟩
  obtain ⟨u, v⟩ := h.mean h1 hδ hδ s
  obtain ⟨u', v'⟩ := r.mean (n := n) h1 hδ hδ (by rw [lawSupportedIn_Icc_iff] at *; simp +contextual [s.1, s'.1, s.2])
  simp only [excess_eq_rank_sub_rank_inf₂, Finset.sum_sub_distrib, dist_eq_inf, abs_le]; constructor <;> linarith

theorem pair (h1 : rk (⊤ : α) = 1) (h : Rounds δ c e y a) (h' : Rounds δ c' e' z b) (hδ : 0 ≤ δ) (he : 0 ≤ e) (he' : 0 ≤ e')
    (s : y.LawSupportedIn (Icc c (c + n * δ))) (s' : z.LawSupportedIn (Icc c' (c' + n * δ))) (m : y.mean = 0) (m' : z.mean = 0) :
    δ ^ 2 * ∑ k ∈ .range n ×ˢ .range n, rk (a k.1 ⊓ b k.2) ∈ Icc (pair y z + c * c') (pair y z + (e + δ - c) * (e' + δ - c')) := by
  have i (d d' : ℝ) : ∫ p, (p.1 + d) * (p.2 + d') ∂joint y z = y.pair z + d * d' := by
    rw [← integral_joint_comp y z (.add d) (.add d') fun p => p.1 * p.2]
    change (y.shift d).pair (z.shift d') = _
    simp [pair_shift_left, pair_shift_right, m, m', h1, mul_comm]
  have j (d d' : ℝ) : Integrable (fun p => (p.1 + d) * (p.2 + d')) (joint y z) :=
    ((memLp_fst y z).add (memLp_const d)).integrable_mul ((memLp_snd y z).add (memLp_const d'))
  have k : ∀ᵐ p ∂joint y z, p.1 ∈ Icc c (c + n * δ) ∧ p.2 ∈ Icc c' (c' + n * δ) :=
    (ae_of_ae_map measurable_fst.aemeasurable (joint_fst y z ▸ s)).and (ae_of_ae_map measurable_snd.aemeasurable (joint_snd y z ▸ s'))
  have lo {c x} (hx : x ∈ Icc c (c + n * δ)) : x + -c ≤ below δ c n x := le_trans (le_min le_rfl (by linarith [hx.2])) (below_mem hδ n hx.1).1
  have hi {c e x} (hx : c ≤ x) (he : 0 ≤ e) : below δ (c - e) n x ≤ x + (e + δ - c) :=
    (below_mem hδ n (by linarith)).2.trans (min_le_of_left_le (by linarith))
  have pos {c x} : 0 ≤ below δ c n x := Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => hδ) _
  constructor
  · calc _ = ∫ p, (p.1 + -c) * (p.2 + -c') ∂joint y z := by rw [i]; ring
      _ ≤ _ := integral_mono_ae (j ..) (sum_rk_inf y z δ c c' n).1 <| k.mono fun p hp =>
        mul_le_mul (lo hp.1) (lo hp.2) (by linarith [hp.2.1]) pos
      _ ≤ _ := by rw [← (sum_rk_inf ..).2]; gcongr with k; exacts [(h _).1, (h' _).1]
  · calc _ ≤ δ ^ 2 * ∑ k ∈ .range n ×ˢ .range n, rk (y (c - e + k.1 * δ) ⊓ z (c' - e' + k.2 * δ)) := by gcongr with k; exacts [(h _).2, (h' _).2]
      _ = _ := (sum_rk_inf ..).2
      _ ≤ _ := integral_mono_ae (sum_rk_inf ..).1 (j ..) <| k.mono fun p hp =>
        mul_le_mul (hi hp.1.1 he) (hi hp.2.1 he') pos (by linarith [hp.1.1])
      _ = _ := i ..

theorem plus [CompleteSpace α] {x : I → α} {a b : ℕ → Term I} (h : Rounds δ c e y fun k => (a k).eval x)
    (h' : Rounds δ c' e' z fun k => (b k).eval x) (hδ : 0 ≤ δ) (s : y c = ⊤) (s' : z c' = ⊤) :
    Rounds δ (c + c' + δ) (e + e' + δ) (y + z) fun k => (Term.plus a b k).eval x := fun k => by
  simp only [Term.plus, Term.eval_sups, Term.eval]
  refine ⟨?_, Finset.sup_le fun i hi => (inf_le_inf (h i).2 (h' _).2).trans (inf_le_add _ _ ?_)⟩
  · have := RankLattice.isModular (α := α)
    set f := fun i : ℕ => y (c + i * δ) ⊓ z (c' + (k - i : ℕ) * δ)
    have key (m) (hm : m ≤ k) : (y + z) (c + c' + δ + k * δ) ≤ (Finset.range m).sup f ⊔ y (c + m * δ) := by
      induction m with
      | zero => simp [s]
      | succ m ih =>
        have l := add_le_sup y z (a := c + (m + 1 : ℕ) * δ) (b := c' + (k - m : ℕ) * δ) (c := c + c' + δ + k * δ)
          (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
        refine (le_inf (ih (by omega)) l).trans_eq ?_
        rw [sup_inf_assoc_of_le, inf_comm, sup_inf_assoc_of_le _ (by gcongr; omega), Finset.range_add_one, Finset.sup_insert]
        · simp only [f]; ac_rfl
        · exact le_sup_of_le_right (Finset.sup_le fun i hi => inf_le_of_right_le (by have := Finset.mem_range.1 hi; gcongr))
    refine (key k le_rfl).trans (le_trans ?_ (Finset.sup_mono_fun (f := f) fun i _ => inf_le_inf (h i).1 (h' _).1))
    simp [Finset.range_add_one, f, s']
  · rw [Nat.cast_sub (Finset.mem_range_succ_iff.1 hi)]; linarith

end Rounds

theorem lawSupportedIn_add₂ [CompleteSpace α] {b b' : ℝ} (h : y.LawSupportedIn (Icc (-b) b)) (h' : z.LawSupportedIn (Icc (-b') b')) :
    (y + z).LawSupportedIn (Icc (-(b + b')) (b + b')) := by
  rw [lawSupportedIn_Icc_iff] at *
  refine ⟨top_unique (by simpa [h.1, h'.1] using inf_le_add y z (a := -b) (b := -b') (c := -(b + b')) (by linarith)), fun t ht => bot_unique ?_⟩
  refine (add_le_sup y z (a := b + (t - b - b') / 2) (b := b' + (t - b - b') / 2) (by linarith)).trans ?_
  rw [h.2, h'.2] <;> first | linarith | simp

inductive Kind | lower | upper | test | twist

def midTerm (k : ℕ × ℕ) : Term (Kind × ℕ) :=
  let l (i : Kind) (k : ℕ) := Term.leaf (i, k)
  .inf (.plus (.plus (l .lower) (l .twist)) (.plus (l .upper) (l .twist)) k.1) (l .test k.2)

theorem size_midTerm {k : ℕ × ℕ} (h : k.1 < n) : (midTerm k).size ≤ 5 * n ^ 2 := by
  have l (i j : Kind) := Term.size_plus (n := n) (a := fun k => .leaf (i, k)) (b := fun k => .leaf (j, k)) (c := 1) (by simp) (by simp)
  have := Term.size_plus (l .lower .twist) (l .upper .twist) _ h
  have h : (1 : ℝ) ≤ n := by norm_cast; omega
  simp only [midTerm, Term.size]; nlinarith

theorem pair_mid_le [CompleteSpace α] (h1 : rk (⊤ : α) = 1) {N : ℝ} {f : Kind → Flag α} {x : Kind × ℕ → α} (hδ : 0 ≤ δ) (hN : δ ≤ N)
    (hn : 12 * N ≤ n * δ) (s : ∀ i, (f i).LawSupportedIn (Icc (-N) N)) (m : ∀ i, (f i).mean = 0) (r : ∀ i, Rounds δ (-2 * N) δ (f i) fun k => x (i, k)) :
    |pair ((f .lower + f .twist) + (f .upper + f .twist)) (f .test) -
      (δ ^ 2 * ∑ k ∈ .range n ×ˢ .range n, rk ((midTerm k).eval x) - 2 * N * (8 * N - 3 * δ))| ≤ 42 * N * δ := by
  have top {y : Flag α} {b c} (h : y.LawSupportedIn (Icc (-b) b)) (l : c ≤ -b) : y c = ⊤ := top_unique ((lawSupportedIn_Icc_iff.1 h).1 ▸ y.step_le l)
  have s₂ i := lawSupportedIn_add₂ (s i) (s .twist)
  have r₂ i := Rounds.plus (x := x) (a := fun k => .leaf (i, k)) (b := fun k => .leaf (.twist, k)) (r i) (r .twist) hδ
    (top (s _) (by linarith)) (top (s _) (by linarith))
  have r₄ := (r₂ .lower).plus (r₂ .upper) hδ (top (s₂ _) (by linarith)) (top (s₂ _) (by linarith))
  obtain ⟨u, v⟩ := r₄.pair (n := n) h1 (r .test) hδ (by linarith) hδ ((lawSupportedIn_add₂ (s₂ _) (s₂ _)).mono (Icc_subset_Icc (by linarith) (by linarith)))
    ((s _).mono (Icc_subset_Icc (by linarith) (by linarith))) (by simp [m]) (m _)
  simp only [midTerm, Term.eval, abs_le]; constructor <;> nlinarith

theorem exists_flat (h1 : rk (⊤ : α) = 1) (y : Flag α) (c : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hn : 0 < n) :
    ∃ τ ∈ Icc c (c + 2 * n * θ), rk (y (τ - θ)) - rk (y (τ + θ)) ≤ (n : ℝ)⁻¹ := by
  obtain ⟨k, hk, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hn.ne') (g := fun _ => (n : ℝ)⁻¹)
    (f := fun k : ℕ => rk (y (c + 2 * k * θ)) - rk (y (c + 2 * (k + 1 : ℕ) * θ))) <| by
      rw [Finset.sum_range_sub' fun k : ℕ => rk (y (c + 2 * k * θ))]
      simpa [hn.ne'] using le_add_of_le_of_nonneg (h1 ▸ rk_le_top (y c)) (rk_nonneg _)
  have : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
  refine ⟨c + (2 * k + 1) * θ, ⟨le_add_of_nonneg_right (by positivity), by nlinarith⟩, ?_⟩
  convert h using 4 <;> push_cast <;> ring

theorem exists_truncation (h1 : rk (⊤ : α) = 1) {M : ℝ} (hM : 4 ≤ M) (m : y.mean = 0) (h : ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal M) :
    ∃ φ hφ, (range φ).Finite ∧ (∀ x, φ x ∈ Icc (-M ^ 3) (M ^ 3)) ∧ (y.comp φ hφ).mean = 0 ∧ d2 (y.comp φ hφ) y ≤ M⁻¹ := by
  have h0 : 0 < M := by linarith
  have hδ : 0 < M⁻¹ / 2 := by positivity
  have hs := score_round_of_nonneg hδ.le (M ^ 2)
  set y' := y.comp _ hs
  have i : Integrable (fun x => x ^ 4) y.law :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun x => by dsimp; positivity)).1 (ne_top_of_le_ne_top (by simp) h)
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => by dsimp; positivity), ENNReal.ofReal_le_ofReal_iff h0.le] at h
  have d : d2 y' y ^ 2 ≤ M⁻¹ ^ 2 := by
    rw [d2_comp_sq]
    refine (integral_mono_of_nonneg (g := fun x => 2 * (x ^ 4 / M ^ 4) + M⁻¹ ^ 2 / 2) (.of_forall fun _ => sq_nonneg _) (by fun_prop)
      (.of_forall fun x => ?_)).trans ?_
    · obtain ⟨u, v⟩ := round_mem hδ (M ^ 2) x
      have : (max (min x (M ^ 2)) (-M ^ 2) - x) ^ 2 ≤ x ^ 4 / M ^ 4 := by
        rw [show x ^ 4 / M ^ 4 = (x ^ 2 / M ^ 2) ^ 2 by ring, sq_le_sq, abs_of_nonneg (a := _ / _) (by positivity), le_div_iff₀ (by positivity)]
        have := sq_pos_of_pos h0
        obtain e | e := le_total |x| (M ^ 2)
        · simp [(abs_le.1 e).1, (abs_le.1 e).2, sq_nonneg]
        · rw [← sq_abs x, sq |x|]; exact mul_le_mul (by grind) e this.le (abs_nonneg _)
      dsimp only
      generalize max (min x (M ^ 2)) (-M ^ 2) = c at *
      generalize round (M⁻¹ / 2) (M ^ 2) x = r at *
      nlinarith [sq_nonneg (r - c - (c - x))]
    · rw [integral_add (by fun_prop) (by fun_prop), integral_const_mul, integral_div]
      simp only [integral_const, law_univ, h1, one_smul]; field_simp; nlinarith
  have m' : |y'.mean| ≤ M⁻¹ := by
    simpa [m] using (abs_mean_sub_le y' y).trans (abs_le_of_sq_le_sq' ((dist_sq_le y' y).trans (by rwa [h1, one_mul])) (by positivity)).2
  have l : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨_, (Score.add (-y'.mean)).comp hs, ?_, fun x => ?_, ?_⟩
  · exact ((finite_round hδ.le (M ^ 2)).image (· + -y'.mean)).subset (by rintro _ ⟨x, rfl⟩; simp)
  · obtain ⟨u, v⟩ := round_mem hδ (M ^ 2) x
    have : M ^ 2 + 2 ≤ M ^ 3 := by nlinarith
    have := sq_nonneg M
    grind
  · rw [← comp_comp y (.add (-y'.mean)) hs]
    change (y'.shift _).mean = 0 ∧ d2 (y'.shift _) y ≤ _
    refine ⟨by simp [h1], (abs_le_of_sq_le_sq' (le_trans ?_ d) (by positivity)).2⟩
    rw [d2_sq, d2_sq, norm_shift_sq, pair_shift_left, m, h1]; nlinarith

end GaussianFoundations.Motives.Marks
