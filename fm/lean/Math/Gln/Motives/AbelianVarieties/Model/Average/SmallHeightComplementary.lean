import Gln.GaussianModel.Foundations.Motives.Averages.Main

noncomputable section
namespace ShtukaTheory.Upper
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws GaussianFoundations.Motives.Averages MeasureTheory Set Filter Topology
open GaussianFoundations.Integers (PrimePlace placesOver)

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α]

theorem ind_add_ind (A B : α) : ind (A ⊔ B) + ind (A ⊓ B) = ind A + ind B := by
  have two : A ⊓ B ≤ (ind A + ind B) 2 := by
    simpa [ind_apply, one_pos.not_ge] using inf_le_add (ind A) (ind B) (a := 1) (b := 1) (c := 2) (by norm_num)
  have one : A ⊔ B ≤ (ind A + ind B) 1 := sup_le
    (by simpa [ind_apply, one_pos.not_ge] using inf_le_add (ind A) (ind B) (a := 1) (b := 0) (c := 1) (by norm_num))
    (by simpa [ind_apply, one_pos.not_ge] using inf_le_add (ind A) (ind B) (a := 0) (b := 1) (c := 1) (by norm_num))
  have zero : ⊤ ≤ (ind A + ind B) 0 := by
    simpa [ind_apply] using inf_le_add (ind A) (ind B) (a := 0) (b := 0) (c := 0) (by norm_num)
  refine add_eq (fun a b => ?_) (by simp only [mean_add, mean_ind]; linarith [rk_sup_add_inf A B])
  rw [ind_apply, ind_apply]
  split_ifs
  · exact le_top.trans (zero.trans (Flag.step_le _ (by linarith)))
  · exact inf_le_right.trans (two.trans (Flag.step_le _ (by linarith)))
  · exact inf_le_right.trans bot_le
  · exact inf_le_left.trans (one.trans (Flag.step_le _ (by linarith)))
  · exact inf_le_right.trans (two.trans (Flag.step_le _ (by linarith)))
  · exact inf_le_right.trans bot_le
  all_goals exact inf_le_left.trans bot_le

theorem meanOn_add_sub (y z : GaussianFoundations.Flag α) (θ c : ℝ) {K V : α} (l : y θ ⊔ K ≤ V) :
    (y + z).meanOn V - (y + z).meanOn (y θ ⊔ K) ≤ (θ + c) * (rk V - rk (y θ ⊔ K)) + (excess z 0 c + c * rk K - z.meanOn K) := by
  have := ((integrates_meanOn ((y + z).shift (-(θ + c))) V).sub (integrates_meanOn ((y + z).shift (-(θ + c))) (y θ ⊔ K))).le
    ((integrates_excess z 0 c).sub (integrates_meanOn (z.shift (-c)) K)) fun t => by
      simp only [shift_apply, sub_neg_eq_add, Flag.zero_apply]
      split_ifs with h
      · have := rectangle l (le_top (a := (y + z) (t + (θ + c))))
        simp only [top_inf_eq, inf_comm V, inf_comm (y θ ⊔ K)] at this
        linarith [exc_nonneg (z (t + c)) ⊤, rk_mono (inf_le_right : z (t + c) ⊓ K ≤ K)]
      · have a := (excess_mono₃ (add_le_sup y z (a := θ) (b := t + c) (c := t + (θ + c)) (by linarith)) (le_refl (y θ ⊔ K))).trans (excess_sup_sup ..)
        rw [excess_self₃, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at a
        rw [excess_bot₂]
        linarith [rk_mono (inf_le_left : (y + z) (t + (θ + c)) ⊓ V ≤ _)]
  simp only [meanOn_shift] at this; linarith

omit [CompleteSpace α] in
theorem excess_ind (A : α) : excess (ind A) 0 0 = rk A ∧ excess (ind A) 0 1 = 0 := by
  have a := meanOn_apply_eq_mul_rk_add_excess (ind A) 0
  have b := meanOn_apply_eq_mul_rk_add_excess (ind A) 1
  simp [ind_apply, one_pos.not_ge] at a b
  exact ⟨a.symm, b⟩

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {a b N : ℝ} {X Y : L.Sub Unit} {y : L.SubspaceFlag}

theorem inf_twist_le (p : 0 < N) (q : 0 < b) (h : redAt v b X ≤ redAt v b Y) (s : ℝ) :
    redAt v N X ⊓ twistAt v N s ≤ redAt v N Y ⊔ twistAt v N (s + b) := by
  obtain k | k := le_or_gt (s + b) 0
  · simp [twistAt_eq_top p k]
  obtain l | l := le_or_gt N s
  · simp [twistAt_eq_bot p l]
  have i : IsLayer N (max 0 s) (min N (s + b) - max 0 s) := ⟨le_max_left .., by grind, by grind⟩
  have j := (layerAt v (IsLayer.lower i.pos (show _ ≤ b by grind))).mono h
  rw [layerAt_redAt, layerAt_redAt, ← layerAt_redAt v i, ← layerAt_redAt v i, layerAt_le_iff] at j
  simpa [← twistAt_inf, ← twistAt_sup, twistAt_eq_top p le_rfl, twistAt_eq_bot p le_rfl] using j

theorem response_ind_le_response_ind (q : 0 < a) (h : ∀ r : ℚ, r < 0 → redAt v (-r * a) Y ≤ redAt v (-r * a) (y r)) (l : X ≤ Y) :
    response v a y (ind X) ≤ response v a y (ind Y) := by
  refine le_of_limits (tendsto_meanOn_ramp_response_ind ..) (tendsto_meanOn_ramp_response_ind ..) fun N p => ?_
  rw [unit_eq q]
  have k (t) : base v N a t ⊓ redAt v N Y ≤ rampFlag v N a y t := by
    rw [rampFlag, add_comm]
    refine le_glb fun r : ℚ => ?_
    obtain n | n := le_or_gt 0 r
    · exact le_sup_of_le_right (inf_le_left.trans (Flag.step_le _ (by simpa using n)))
    · have := inf_twist_le p (mul_pos (neg_pos.2 (by exact_mod_cast n)) q) (h r n) (a * t + N / 2)
      rw [base_apply p q, base_apply p q, inf_comm]
      exact this.trans_eq (by simp only [map_apply, redMap_apply]; congr 2; ring)
  have i (u : (Loc v N).SubspaceFlag) := (integrates_meanOn u (redAt v N Y)).sub (integrates_meanOn u (redAt v N X))
  have l := (redAt v N).mono l
  have := (i (base v N a)).le (i (rampFlag v N a y)) fun t => by
    have := rectangle l (k t)
    rw [show redAt v N Y ⊓ (base v N a t ⊓ redAt v N Y) = base v N a t ⊓ redAt v N Y by order,
      show redAt v N X ⊓ (base v N a t ⊓ redAt v N Y) = base v N a t ⊓ redAt v N X by order, inf_comm (redAt v N Y), inf_comm (redAt v N X)] at this
    linarith
  simp only [meanOn_base p q] at this; linarith

variable {D : PrimeDivisors L Nat.Primes} {w : Nat.Primes →₀ ℝ} {m : PrimePlace L → L.SubspaceFlag} {S : Set Site} {K T R : L.Sub Unit} {τ B : ℝ}

theorem upper (h : Avg D w 1 m) (q : 0 < w.degree) (o : ∀ ω, (m ω).In (On S ·)) (top : ∀ ω, m ω (-B) = ⊤) (oK : On Sᶜ K) (oT : On Sᶜ T)
    (k : Bdl K) (bT : Bdl T) (n : Bdl R) (le : K ≤ T) (nT : R ≤ T)
    (g : ∀ X, Bdl X → K ≤ X → X ≤ T → ht K - ht X ≤ a * (rk X - rk K) + τ)
    (obeys : ∀ᵐ ω ∂loads D w, ∀ r : ℚ, r < 0 → redAt ω.2 (-r * markOrder D w 1 ω) R ≤ redAt ω.2 (-r * markOrder D w 1 ω) (K ⊔ m ω r)) (θ : ℝ) :
    ht (R ⊓ (K ⊔ average D w 1 m θ)) - ht R ≤ (a + θ) * (rk R - rk (R ⊓ (K ⊔ average D w 1 m θ))) + τ := by
  rw [sup_comm K]
  have t₀ := (tendsto_h0 (isSubbundlePair_top bT)).comp (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ a (tendsto_id.const_mul_atTop q)))
  have t₁ := (tendsto_h1 (isSubbundlePair_bot k)).comp (tendsto_atTop_add_const_right _ (-a) (tendsto_id.const_mul_atTop q))
  refine (ge_of_tendsto ((t₀.add t₁).const_add _) (((eventually_gt_atTop 0).and (eventually_ge_atTop B)).mono fun M ⟨p, l⟩ => ?_)).trans (by simp; rfl)
  simp only [Function.comp, id]
  set j : L.SubspaceFlag := M • (ind K + ind T) with hj
  have h' := h.of_marks (.const j)
  have lat := isLat_class (L := L) (ι := Unit) (On Sᶜ)
  have o' : j.In (On Sᶜ ·) := ((lat.ind oK).add (lat.ind oT) lat (On.closed _ _)).smul lat M
  have H := h.map (· + j)
  have z := isBundle_average h θ
  have oY := on_average h o
  have oY' := on_average h' fun _ => o'
  have c := Bdl.sup z k
  have jK : K ≤ j (2 * M) := by
    rw [hj, Flag.smul_apply _ p, mul_div_cancel_right₀ _ p.ne']
    simpa [ind_apply, one_pos.not_ge, le] using inf_le_add (ind K) (ind T) (a := 1) (b := 1) (c := 2) (by norm_num)
  have jT : T ≤ j M := by
    rw [hj, Flag.smul_apply _ p, div_self p.ne']
    simpa [ind_apply, one_pos.not_ge] using inf_le_add (ind K) (ind T) (a := 0) (b := 1) (c := 1) (by norm_num)
  have A {X} (l' : X ≤ R) : gain D w 1 (fun ω => m ω + j) (ind X) + w.degree * (M * (rk R - rk X)) ≤ gain D w 1 (fun ω => m ω + j) (ind R) := by
    have := integral_mono_ae ((H.integrable (ind X)).fun_add (integrable_const (M * (rk R - rk X)))) (H.integrable (ind R)) (by
      filter_upwards [obeys, ae_markOrder_pos one_pos] with ω e r
      have := response_ind_le_response_ind (y := (m ω + j).shift (-M)) (v := ω.2) r (fun u x => ?_) l'
      · simp only [rampPairing_shift_left, mean_ind] at this; linarith
      have x' : (u : ℝ) < 0 := by exact_mod_cast x
      refine (le_inf (e u x) ((redAt _ _).mono nT)).trans ?_
      rw [sup_comm K, redAt_sup_indep ⟨S, o ω u, oK⟩, sup_comm, sup_inf_assoc_of_le _ ((redAt _ _).mono le), ← redAt_inf_indep ⟨S, o ω u, oT⟩,
        shift_apply]
      refine sup_le ((redAt _ _).mono ?_) ((redAt _ _).mono ?_)
      · exact (le_inf (top ω ▸ le_top) jK).trans (inf_le_add (m ω) j (by linarith))
      · exact (inf_le_inf_left _ jT).trans (inf_le_add (m ω) j (by linarith)))
    rwa [integral_add (H.integrable _) (integrable_const _), integral_const, loads_real_univ h.nonneg] at this
  have eK : gain D w 1 (fun ω => m ω + j) (ind K) = gain D w 1 (fun _ => j) (ind K) + (average D w 1 m).mean * rk K := by
    rw [mean_average h, ← integral_mul_const, gain, gain, ← integral_add (h'.integrable _) ((h.marks.integrable Flag.mean).mul_const _)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    rw [add_comm (m ω), rampPairing_add_disjoint_left _ _ o' (lat.ind oK) (by simpa using o ω), mean_ind]
  have eZ : gain D w 1 (fun ω => m ω + j) (ind (average D w 1 m θ)) =
      gain D w 1 m (ind (average D w 1 m θ)) + (average D w 1 fun _ => j).mean * rk (average D w 1 m θ) := by
    rw [mean_average h', ← integral_mul_const, gain, gain, ← integral_add (h.integrable _) (integrable_const _)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    rw [rampPairing_add_disjoint_left _ _ (o ω) ((isLat_class _).ind (oY θ)) o', mean_ind]
  have up {X} (x : Bdl X) := (isGain H).le_meanOn x
  rw [← average_eq H, average_add_apart h h'.marks o fun _ => o'] at up
  have P := le_pair_add_right (average D w 1 m + average D w 1 fun _ => j) (ind (average D w 1 m θ ⊔ K)) (ind (average D w 1 m θ ⊓ K))
  rw [ind_add_ind, (factors_on disjoint_compl_right).pair_add oY oY' ((isLat_class _).ind (oY θ)) (lat.ind oK)] at P
  simp only [pair_ind, mean_ind] at P
  have Q := meanOn_add_sub (average D w 1 m) (average D w 1 fun _ => j) θ (w.degree * M + a) (le_sup_right (a := R) (b := _ ⊔ K))
  have s₁ := (isGain H).supermodular n c
  have s₂ := (isGain H).supermodular z k
  have u₁ := up (Bdl.sup n c)
  have u₂ := up (Bdl.inf z k)
  have a₁ := A (inf_le_left (b := average D w 1 m θ ⊔ K))
  have sZ := gain_step h θ
  have hi (X t) : gain D w 1 (fun _ => j) (ind X) ≤ w.degree * (M * (t * rk X + excess (ind K + ind T) 0 t)) :=
    (integral_mono (h'.integrable _) (integrable_const _) fun _ => response_ind_le_mul_rk_add_excess _ _ (M * t) ..).trans_eq (by
      rw [hj, ← Flag.smul_zero M, excess_smul _ _ _ p.le, integral_const, loads_real_univ h.nonneg, smul_eq_mul, Flag.smul_zero]; ring)
  have hi' (X s t) : gain D w 1 (fun _ => j) (ind X) ≤ w.degree * M * ((s + t) * rk X + (excess (ind K) 0 s + excess (ind T) 0 t)) := by
    have := excess_add_le (ind K) (ind T) 0 0 s t
    rw [add_zero] at this
    grw [hi X (s + t), this, mul_assoc]
  have lo (X) : w.degree * M * (rk (K ⊓ X) + rk (T ⊓ X)) ≤ gain D w 1 (fun _ => j) (ind X) := by
    refine le_trans ?_ (integral_mono (integrable_const (pair j (ind X))) (h'.integrable _) fun _ => pair_le_rampPairing ..)
    rw [hj, pair_smul_left _ _ p.le, integral_const, loads_real_univ h.nonneg, smul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using le_pair_add_left (ind K) (ind T) (ind X)
  have sX := gain_step h' (w.degree * M + a)
  have x := isBundle_average h' (w.degree * M + a)
  rw [meanOn_apply_eq_mul_rk_add_excess] at sX
  generalize (average D w 1 fun _ => j) (w.degree * M + a) = X at sX x
  have s₃ := (isGain h').supermodular x bT
  have s₄ := (isGain h').supermodular (Bdl.inf x bT) k
  have g₀ := hi' (X ⊔ T) 0 0
  have g₁ := hi' (X ⊓ T ⊔ K) 0 1
  have g₂ := hi' (X ⊓ T ⊓ K) 1 1
  have l₁ := lo K
  have l₂ := lo T
  simp only [excess_ind, inf_idem, inf_of_le_left le, inf_of_le_right le, div_one] at g₀ g₁ g₂ l₁ l₂ s₁ s₂ s₃ s₄ u₁ u₂ sZ sX
  have b₀ := le_h0 (isSubbundlePair_top bT) (Bdl.sup x bT) le_sup_right le_top (-(w.degree * M + a))
  have b₁ := g _ (Bdl.sup (Bdl.inf x bT) k) le_sup_right (sup_le inf_le_right le)
  have b₂ := le_h1 (isSubbundlePair_bot k) (Bdl.inf (Bdl.inf x bT) k) bot_le inf_le_right (w.degree * M + -a)
  have r₁ := congrArg ((θ + (w.degree * M + a)) * ·) (rk_sup_add_inf R (average D w 1 m θ ⊔ K))
  have r₂ := congrArg ((w.degree * M + a) * ·) (rk_sup_add_inf X T)
  have r₃ := congrArg ((w.degree * M + a) * ·) (rk_sup_add_inf (X ⊓ T) K)
  beta_reduce at r₁ r₂ r₃
  linarith

end ShtukaTheory.Upper
