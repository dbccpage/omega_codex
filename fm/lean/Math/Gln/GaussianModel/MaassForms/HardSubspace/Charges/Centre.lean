import Gln.GaussianModel.MaassForms.HardSubspace.Charges.FaceEmbedding
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.GradingAlongMesh

noncomputable section
namespace Maass.HardSubspace₂.Charges
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Split Lin.Sub Equiv MeasureTheory Finset
open scoped symmDiff
variable {L : Lin} [World L] {H s : Type} [Group H] [Fintype s] [DecidableEq s] {B ε η : ℝ}

theorem smul_mono (τ : Aut L) {y z : L.SubspaceFlag} (h : y ≤ z) : τ • y ≤ τ • z := fun t => (Aut.smul_le_smul τ).2 (h t)

theorem exists_view (swaps : (Neutral : Class L).HasSwaps) {M : L.SubspaceFlag} {c n} (h : Mesh M c η n) (m : ∀ t, Neutral (M t)) (g : H →* Aut L) (fix : ∀ γ, g γ • M ≤ M) :
    ∃ (τ : H →* Aut L) (V : _), IsView M c η n V ∧ (∀ y, y.In (Neutral ·) → (V y).In (Neutral ·)) ∧ ∀ γ y, τ γ • V y = V (g γ • y) := by
  have keep γ (t : Fin n → ℝ) : ∀ x ∈ Lin.Sub.pi fun k => M (t k), (g γ).1.1.right _ x ∈ Lin.Sub.pi fun k => M (t k) :=
    fun x a => Lin.Sub.mem_pi.2 fun k => by simpa using smul_le.1 (fix γ _) _ (Lin.Sub.mem_pi.1 a k)
  have le (k : ℕ) : M (c - η * k) ≤ M (c - η * ↑(k + 1)) := h.mono k.le_succ
  have sum := sum_range_sub (fun k : ℕ => rk (M (c - η * k))) n
  rw [Finset.sum_range, sum_sub_distrib, ← rk_pi, ← rk_pi, h.top] at sum
  obtain ⟨G, e⟩ : ∃ G : H →* L.Map (Fin n × Unit) (Fin n × Unit), ∀ γ, (g γ).1.1.right _ = G γ :=
    ⟨⟨⟨fun γ => (g γ).1.1.right _, by rw [g.map_one]; ext; simp⟩, fun _ _ => by dsimp only; rw [g.map_mul]; ext; simp⟩, fun _ => rfl⟩
  simp only [e] at keep
  obtain ⟨τ, R, r, i, k⟩ := exists_down swaps (Neutral.pi fun _ => m _) (Neutral.pi fun _ => m _) (pi_mono fun k : Fin n => le k.1)
    (sum.trans (by simp [h.bot])) G (fun γ => e γ ▸ Class.HasMap.right (g γ).2.1) (keep · _) (keep · _)
  simp only [← e] at k
  let Y (y : L.SubspaceFlag) a := R.relImage (.pi fun k : Fin n => y (a + (c - η * k.1)))
  have e y z a b : rk (Y y a ⊓ Y z b) = ∑ k ∈ range n, rk (piece M c η k (y (a + (c - η * k))) ⊓ piece M c η k (z (b + (c - η * k)))) := by
    have := i.symm.rk_relImage (Y y a ⊓ Y z b)
    have p X : R.relSymm.relImage (R.relImage X) = _ := Eq.trans (by simp) (i.relPreimage_relImage X)
    rw [i.symm.relImage_inf bot_le, p, p] at this
    simp only [← pi_inf, ← pi_sup, rk_pi, inf_top_eq, excess_bot₂] at this
    simp only [Finset.sum_range, Between.rk_def, Between.val_inf, val_induce, inf_eq_left.2 (le _), sum_sub_distrib]; linarith
  let V (y : L.SubspaceFlag) : L.SubspaceFlag := ofVar (Y y) (fun _ _ l => relImage_mono le_rfl (pi_mono fun _ => by gcongr)) (h.memLp y) (by simp)
    fun t => (h.tail y t).trans (by simpa only [inf_idem] using (e y y t t).symm)
  have step y t : V y t = Y y t := rfl
  clear_value V
  have l γ y : τ γ • V y ≤ V (g γ • y) := Flag.le_def.2 fun t => by
    rw [Aut.smul_apply, step, step]; refine (k γ _).trans_eq ?_
    simp only [Y, Lin.Map.right, Lin.Map.image_pi, Aut.smul_apply, Aut.smul_def]
  exact ⟨τ, V, ⟨h, fun y z a b => by rw [step, step, e]⟩, fun y a t => step y t ▸ Neutral.relImage r (Neutral.pi fun _ => a _),
    fun γ y => (l γ y).antisymm (by simpa using smul_mono (τ γ) (l γ⁻¹ (g γ • y)))⟩

variable (s) in
def across (B : ℝ) : ℝ := ⨆ D : Finset s, (fun x => 16 * (x + B))^[D.card] 1

structure Centred (B B' δ : ℝ) (gate : Perm (s → Bool) →* Aut L) (z : Finset s → L.SubspaceFlag) : Prop where
  edge {I J} : (I ∆ J).card = 1 → Under B (z I) (z J)
  fourth (I) : Integrable (· ^ 4) (z I).law ∧ ∫ x, x ^ 4 ∂(z I).law ≤ B'
  pair (I J) : Fintype.card s / 4 - (I ∆ J).card / 2 - (z I).pair (z J) ≤ δ
  mean (I) : -((z I).mean + (z Iᶜ).mean) ≤ δ
  meet (I a b) : (a + b) * rk (z I a ⊓ z Iᶜ b) ≤ δ
  gate {g I J} : Conjugates g I J → d2 (gate g • z I) (z J) ≤ δ

namespace Rough
variable (R : Rough L s B ε)

theorem under (I J) : Under (across s B) (R.y I) (R.y J) := by
  have (D : Finset s) : Under ((fun x => 16 * (x + B))^[D.card] 1) (R.y I) (R.y (I ∆ D)) := by
    induction D using Finset.induction with
    | empty => exact .of_shift (ε := 0) (by simp) (by simp [← bot_eq_empty]) zero_le_one
    | insert a D n ih =>
      rw [card_insert_of_notMem n, Function.iterate_succ_apply']
      exact ih.trans (R.edge (card_eq_one.2 ⟨a, by ext; simp only [mem_symmDiff]; grind⟩))
  simpa using (this (I ∆ J)).mono (C := across s B) (Finite.le_ciSup_of_le _ le_rfl)

theorem exists_centre : ∃ M : L.SubspaceFlag, M.In (Neutral ·) ∧ (∀ g, R.gate g • M ≤ M) ∧ mid (R.y ∅) (R.y univ) ≤ M ∧ M ≤ (mid (R.y ∅) (R.y univ)).shift ε := by
  let f g := R.gate g • mid (R.y ∅) (R.y univ)
  have l g := le_sup' f (mem_univ g)
  refine ⟨univ.sup' univ_nonempty f, sup'_induction (p := fun y : L.SubspaceFlag => y.In (Neutral ·)) _ _ (fun _ a _ b => a.sup b (isLat_class _)) fun g _ t =>
    (R.gate g).2.1.image (((R.neutral _).add (R.neutral _) (isLat_class _) (closed_neutral _)).smul (isLat_class _) _ t), fun g => ?_,
    le_of_eq_of_le (by simp [f]) (l 1), sup'_le _ _ fun g _ => ?_⟩
  · exact (smul_mono _ (sup'_le _ _ fun h _ => le_of_eq_of_le (by simp [f, mul_smul]) (smul_mono (R.gate g)⁻¹ (l (g * h))))).trans_eq (smul_inv_smul ..)
  calc _ = mid (R.gate g • R.y ∅) (R.gate g • R.y univ) := by simp only [f, mid, Aut.smul_flag, Flag.map_smul, (isEmb_aut _).map_add]
    _ ≤ mid ((R.y ∅).shift ε) ((R.y univ).shift ε) := comp_mono (.mul (le_max_right ..)) (add_le_add (R.gate_smul_le_shift (by simp [Conjugates])) (R.gate_smul_le_shift (by simp [Conjugates])))
    _ = _ := by rw [mid, shift_add, add_shift, shift_shift, smul_shift _ (by simp)]; congr 1; ring

theorem exists_centred (swaps : (Neutral : Class L).HasSwaps) (R : Rough L s B (η ^ 2)) (p : 0 < η) (l : η ≤ 1 / 2) :
    ∃ (τ : _) (z : Finset s → L.SubspaceFlag), (∀ I, (z I).In (Neutral ·)) ∧ Centred B (16 + 1024 * max (across s B + across s B) (16 * (1 + (across s B + across s B))))
      ((2 ^ Fintype.card s + 4) * (Fintype.card s + 6) * η) τ z := by
  obtain ⟨M, m, fix, lo, hi⟩ := R.exists_centre
  have one : rk (⊤ : L.Sub Unit) = 1 := by simp
  set n := (Fintype.card s : ℝ)
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have sq : η ^ 2 ≤ η := by nlinarith
  have diag I : n - η ^ 2 ≤ d2 (R.y I) (R.y Iᶜ) ^ 2 := by simpa [add_comm] using (abs_le.1 (R.side I Iᶜ)).1
  have near I : d2 (R.y I) M ^ 2 ≤ n / 4 + (n + 5) * η ^ 2 := by
    have a := (abs_le.1 (R.side ⊥ I)).2; have b := (abs_le.1 (R.side ⊤ I)).2; have c := diag ∅; have d := d2_mid (R.y ∅) (R.y univ) (R.y I)
    have t := (d2_triangle (R.y I) _ M).trans (add_le_add_right (d2_le_of_shift one (sq_nonneg η) (lo.trans (le_shift _ (sq_nonneg η))) hi) _)
    rw [bot_symmDiff, bot_eq_empty] at a; rw [top_symmDiff, hnot_eq_compl, card_compl, Nat.cast_sub (card_le_univ _), top_eq_univ] at b
    rw [compl_empty] at c; rw [gap, d2_comm] at d
    generalize d2 (R.y I) (mid _ _) = x at *
    have x2 : x ^ 2 ≤ n / 4 + 2 * η ^ 2 := by linarith [sq_nonneg η]
    have : 2 * x + η ^ 2 ≤ n + 3 := by linarith [sq_nonneg (x - 1)]
    linarith [pow_le_pow_left₀ (d2_nonneg ..) t 2, mul_le_mul_of_nonneg_right this (sq_nonneg η)]
  have small I : gap (R.y I) (R.y Iᶜ) M ≤ (n + 6) * η ^ 2 := by unfold gap; linarith [near I, near Iᶜ, diag I, sq_nonneg η]
  replace lo := (inf_le_mid _ _).trans lo
  replace hi : M ≤ (R.y ∅ ⊔ R.y univ).shift (η ^ 2) := hi.trans (comp_mono (.add _) (mid_le_sup _ _))
  obtain ⟨b, b₁, b₂⟩ := (Filter.eventually_all.2 fun I => let ⟨b, u, v⟩ := R.bounded I; (Filter.eventually_ge_atTop b).mono fun t l =>
    And.intro (top_unique (u ▸ (R.y I).antitone (neg_le_neg l))) (bot_unique (v ▸ (R.y I).antitone l))).exists.imp fun _ => forall_and.1
  obtain ⟨N, k⟩ := exists_nat_ge ((2 * b + 2) / η); rw [div_le_iff₀' p] at k
  obtain ⟨c, ⟨c₁, c₂⟩, sum⟩ := exists_shift (.sum univ fun I => integrates_defect (R.y I) (R.y Iᶜ) M) (fun _ => sum_nonneg fun _ _ => defect_nonneg ..) p (b + 1) N
  obtain ⟨τ, V, h, nV, gate⟩ := exists_view swaps (c := c) (n := N)
    ⟨p, bot_unique ((M.antitone (by linarith)).trans ((hi (b + η ^ 2)).trans (by simp [b₂]))),
      top_unique (le_trans (by simp [b₁]) ((lo (-b)).trans (M.antitone (by linarith))))⟩ m R.gate fix
  have nη := mul_nonneg n0 p.le
  have big : 0 ≤ 2 ^ Fintype.card s * (n + 6) * η := by positivity
  have norm I : n / 4 - (2 * n + 7) * η ≤ ‖V (R.y I)‖ ^ 2 := by
    have a := gap_nonneg (R.y I) (R.y Iᶜ) M; have b := h.le_norm (R.y I); rw [gap] at a; rw [one] at b
    have : n / 4 - (n + 6) * η ≤ d2 (R.y I) M ^ 2 := by linarith [near Iᶜ, diag I, mul_le_mul_of_nonneg_left sq n0]
    linarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - η), mul_nonneg nη p.le, sq_nonneg η]
  refine ⟨τ, fun I => V (R.y I), fun I => nV _ (R.neutral I), fun e a p => (h.beyond_le ..).trans (R.edge e a p), fun I => ?_, fun I J => ?_, fun I => ?_, fun I a b => ?_,
    fun {g I J} t => ?_⟩
  · have := Under.of_shift one ((comp_mono (.add η) hi).trans_eq (shift_shift ..)) (by linarith)
    simpa only [one, mul_one] using ((h.under (((R.under I _).inf (R.under I _)).le le_rfl lo)).mono (le_max_left ..)).fourth
      ((h.above (this.trans ((R.under _ I).sup (R.under _ I)))).mono (le_max_right ..))
  · linarith [norm I, norm J, d2_sq (V (R.y I)) (V (R.y J)), h.d2_sq_le (R.y I) (R.y J), (abs_le.1 (R.side I J)).2]
  · have a := h.le_mean (R.y I); have b := h.le_mean (R.y Iᶜ); have c := mean_le_gap (R.y I) (R.y Iᶜ) M (η := η); rw [one] at a b c
    linarith [le_of_mul_le_mul_left (c.trans (c := η * ((n + 7) * η)) (by linarith [small I])) p]
  · have := ((h.meet _ _ a b).trans (sum_le_sum fun k _ => single_le_sum (fun I _ => defect_nonneg (R.y I) (R.y Iᶜ) M _) (mem_univ I))).trans sum
    refine this.trans ((div_le_iff₀ p).2 ((sum_le_sum fun I _ => small I).trans ?_))
    simp only [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; linarith [mul_nonneg nη p.le, sq_nonneg η]
  · rw [gate]
    refine (le_of_sq_le_sq (h.d2_sq_le ..) (d2_nonneg ..)).trans ((d2_le_of_shift one (sq_nonneg η) (R.gate_smul_le_shift t) ?_).trans (by linarith))
    exact le_of_eq_of_le (by simp) ((smul_mono (R.gate g) (R.gate_smul_le_shift t.inv)).trans_eq (map_shift ..))

end Rough
end Maass.HardSubspace₂.Charges
