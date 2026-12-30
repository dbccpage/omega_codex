import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.ExponentDistribution
import Mathlib.MeasureTheory.Group.IntegralConvolution

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {M Y Z : K.Mod ι} {G H : K.Mod κ} {I J N N' : K.Mod Unit}

theorem lead_product_le (s t : ℝ) (h : Apart G Y := by sites) : lead (s + t) (G ⊡ Y) ≤ (lead s G).left ι ⊔ (lead t Y).right κ := by
  suffices ∀ (G : K.Mod κ) (Y : K.Mod ι), Apart G Y → fib (G ⊡ Y) ≤ (fib G).left ι ⊔ (fib Y).right κ by
    simpa [lead] using this (twist (-s) G) (twist (-t) Y) (by sites)
  intro G Y h
  have : G ⊡ Y ⊓ ball 0 ⊡ ball 0 ≤ (G ⊓ ball 0) ⊡ ball 0 ⊔ ball 0 ⊡ Y := calc
    _ ≤ (G ⊓ ball 0) ⊡ (ball 0 ⊔ Y) := by rw [inf_product]; exact inf_le_inf (product_mono_right le_sup_right) (product_mono_right le_sup_left)
    _ ≤ _ := by grw [product_sup, product_mono_left (Z := Y) inf_le_right]
  have := fib.mono this
  simp only [product_ball, ball_product, twist_zero, ball_left, fib_inf_ball] at this
  rw [fib_sup (by grw [inf_le_right, ball_left])] at this
  simpa using this

theorem lead_smul_le (s t : ℝ) (h : Apart I Y := by sites) : lead (s + t) (I • Y) ≤ lead t Y ⊔ (lead s I).pow ι := by
  grw [smul_eq_product, lead_reindex, lead_product_le s t, reindex_sup, sup_comm, ← tens_top, ← top_tens, reindex_unit_tens, reindex_unit_tens]; simp

theorem lead_mul_le (s t : ℝ) (h : Apart I J := by sites) : lead (s + t) (I * J) ≤ lead s I ⊔ lead t J := by simpa [sup_comm] using lead_smul_le s t h

theorem Apart.lead_sup (h : Apart I J) (t : ℝ) : lead t (I ⊔ J) = lead t I ⊔ lead t J := by
  refine (lead_sup_le ..).antisymm' (ge_of_tendsto (tendsto_const_nhds.sup_nhds (tendsto_lead J t)) (eventually_nhdsWithin_of_forall fun u (l : t < u) => ?_))
  refine ge_of_tendsto ((tendsto_lead I t).sup_nhds tendsto_const_nhds) (eventually_nhdsWithin_of_forall fun v (k : t < v) => ?_)
  obtain ⟨d, p, _, _⟩ : ∃ d, 0 < d ∧ t + d ≤ u ∧ t + d ≤ v := ⟨min u v - t, by grind⟩
  have : twist (t + 2 * d) (I ⊔ J) ≤ (I ⊔ ball (t + 2 * d)) * (J ⊔ ball (t + 2 * d)) := by
    rw [Hom.map_sup, ← mul_ball_eq, ← ball_mul_eq]
    exact sup_le (mul_le_mul_of_apart le_sup_left le_sup_right) (mul_le_mul_of_apart le_sup_right le_sup_left)
  have := (lead_mono le_rfl this).trans (lead_mul_le (t + d) (t + d))
  rw [lead_twist, lead_sup_ball _ (by linarith), lead_sup_ball _ (by linarith)] at this
  exact (lead_mono (by linarith) le_rfl).trans (this.trans (by gcongr))

theorem Apart.lead_inf_pow (h : Apart I Y) (t : ℝ) : lead t (Y ⊓ I.pow ι) = lead t Y ⊓ (lead t I).pow ι := by
  refine le_antisymm (by simpa using lead_inf_le t Y (I.pow ι)) ?_
  have := inf_le_lead_smul (I := I ⊓ ball t) (Y := Y ⊓ ball t) t t
  grw [le_inf (smul_le_smul_of_apart (I := I ⊓ ball t) (Y := Y ⊓ ball t) inf_le_right inf_le_left) (smul_le_smul_of_apart inf_le_left inf_le_right),
    ball_smul, smul_ball_eq, ← Lax.map_pow, ← Hom.map_inf, lead_twist] at this
  simpa using this

theorem Apart.lead_inf (h : Apart I J) (t : ℝ) : lead t (I ⊓ J) = lead t I ⊓ lead t J := by simpa using h.symm.lead_inf_pow t

private theorem increment {k : Lin} [Tensor k] {A A' : k.Sub κ} (B : k.Sub ι) (L : k.Sub (κ × ι)) (l : A ≤ A') (h : Indep A B) (h' : Indep A' B) :
    (A'.tens B ≤ L → (rk A' - rk A) * rk B ≤ rk (L ⊓ A'.left ι) - rk (L ⊓ A.left ι)) ∧
    (L ≤ A.left ι ⊔ B.right κ → rk (L ⊓ A'.left ι) - rk (L ⊓ A.left ι) ≤ (rk A' - rk A) * rk B) := by
  have e (L) : rk (L ⊓ A'.left ι) - rk (L ⊓ A.left ι) = exc (L ⊓ A'.left ι) (A.left ι) := by rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (left_mono (κ := ι) l)]
  rw [sub_mul, ← rk_tens h, ← rk_tens h', tens, tens, inf_comm (A.left ι), inf_comm (A'.left ι), e, e]
  refine ⟨fun m => excess_mono₃ (le_inf m inf_le_right) le_rfl, fun m => ?_⟩
  grw [m, sup_inf_assoc_of_le _ (left_mono l), excess_sup_le₂]; simp

private theorem plain {μ : Measure ℝ} [IsFiniteMeasure μ] {D : K.Sub κ} (e : ∀ s, rk (lead s G) = rk D * μ.real (.Iic s)) (g : G ≲ lat D) (y : Y ≲ ball 0)
    (h : Apart (G.prod (sub D)) (Y.prod Z)) (t : ℝ) :
    rk (lead t (G ⊡ Y ⊔ lat D ⊡ Z)) = rk D * (rk (lead t Z) + ∫ s, (rk (lead t (twist s Y ⊔ Z)) - rk (lead t Z)) ∂μ) := by
  set V := G ⊡ Y ⊔ lat D ⊡ Z
  let c t := rk D * (rk (lead t Z) + ∫ s, (rk (lead t (twist s Y ⊔ Z)) - rk (lead t Z)) ∂μ)
  have := rk_nonneg D
  have d : G ≤ sub D := by simpa [span_le_iff] using g.span_le
  have d' s : lead s G ≤ red D := by simpa using lead_mono le_rfl d
  have top t : lead t V ≤ (red D).left ι := by
    simpa using lead_mono (t := t) le_rfl (show V ≤ sub (D.left ι) from span_le_iff.1 (by simp [V, tens, inf_le_of_left_le (left_mono (κ := ι) (span_le_iff.2 d))]))
  have anti t : Antitone fun s => rk (lead t (twist s Y ⊔ Z)) := fun _ _ _ => by beta_reduce; gcongr
  have lo s t : (lead s G).tens (lead t (twist s Y ⊔ Z)) ≤ lead t V := by
    obtain ⟨X, _, l, e⟩ := Apart.exists_lat_le (Y := twist (-s) G) (Z := Y.prod Z) (by sites)
    rw [lead, ← e, ← lead_lat_product t, product_sup]
    exact lead_mono le_rfl (sup_le_sup (by simpa using product_mono_left (Z := twist s Y) l)
      (product_mono_left (le_inf (l.trans (by simpa)) inf_le_right)))
  have hi s t δ (p : 0 < δ) : lead t V ≤ (lead s G).left ι ⊔ (lead (t + δ) (twist s Y ⊔ Z)).right κ := by
    have l : V ≤ (twist (-s) G ⊔ ball 0) ⊡ (twist s Y ⊔ Z) :=
      sup_le (le_trans (by simp) (product_mono le_sup_left le_sup_left)) (product_mono (le_sup_of_le_right (lat_le_ball D)) le_sup_right)
    grw [lead_mono (neg_add_cancel_comm_assoc δ t).ge l, lead_product_le _ _, lead_sup_ball _ (by simpa), lead_twist]
    gcongr; linarith
  have key t δ (p : 0 < δ) : c t ≤ rk (lead (t + δ) V) ∧ rk (lead (t - δ - δ) V) ≤ c t := by
    obtain ⟨a, ha⟩ : ∃ a, lead a G = ⊥ := let ⟨s, l⟩ := within_ball_iff.1 (g.trans_le (lat_le_ball D)); ⟨_, lead_eq_bot l (sub_one_lt s)⟩
    obtain ⟨b, hb⟩ := within_ball_iff.1 y
    obtain ⟨n, hn⟩ := exists_lt_nsmul p (t - b - a)
    have shift t s s' (l : s' ≤ δ + s) : rk (lead (t - δ) (twist s Y ⊔ Z)) ≤ rk (lead t (twist s' Y ⊔ Z)) := by
      grw [← lead_twist, Hom.map_sup, twist_twist, twist_le Z p.le, ← l]
    have step (n : ℕ) : rk D * ∫ s in a..a + n • δ, rk (lead t (twist s Y ⊔ Z)) ∂μ ∈
        Set.Icc (rk (lead (t - δ - δ) V ⊓ (lead (a + n • δ) G).left ι)) (rk (lead (t + δ) V ⊓ (lead (a + n • δ) G).left ι)) := by
      induction n with
      | zero => simp [ha, rk_bot]
      | succ n ih =>
        rw [succ_nsmul, ← add_assoc]; generalize a + n • δ = s at ih
        have l : s ≤ s + δ := by linarith
        have k (x : ℝ) : (rk (lead (s + δ) G) - rk (lead s G)) * x = rk D * ∫ _ in s..s + δ, x ∂μ := by
          rw [← intervalIntegral.integral_Iic_sub_Iic (by simp) (by simp)]; simp [e]; ring
        have i := (increment _ _ (monotone_lead G l) (by sites) (by sites)).1 (lo (s + δ) (t + δ))
        have j := (increment _ _ (monotone_lead G l) (by sites) (by sites)).2 (hi s (t - δ - δ) δ p)
        rw [k] at i j
        grw [← intervalIntegral.integral_mono_on l (anti t).intervalIntegrable intervalIntegrable_const
          fun x m => by simpa using shift (t + δ) x (s + δ) (by linarith [m.1])] at i
        grw [sub_add_cancel, intervalIntegral.integral_mono_on l intervalIntegrable_const (anti t).intervalIntegrable
          fun x m => shift t s x (by linarith [m.2])] at j
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (anti t).intervalIntegrable (anti t).intervalIntegrable]
        constructor <;> linarith [ih.1, ih.2]
    obtain ⟨i, j⟩ := step n
    have l : a ≤ a + n • δ := by simp [p]
    replace hn : t - b < a + n • δ := by linarith
    generalize a + n • δ = s at i j hn l
    have i' := (increment (lead t Z) (lead (t + δ) V) (d' s) (by sites) (by sites)).1 (by rw [← lead_lat_product t]; exact lead_mono (by linarith) le_sup_right)
    have far u x (_ : u ≤ t) (_ : s ≤ x) : lead u (twist x Y ⊔ Z) ≤ lead t Z := by
      grw [hb, twist_ball, sup_comm, lead_sup_ball _ (by linarith)]; gcongr
    have j' := (increment (lead t Z) (lead (t - δ - δ) V) (d' s) (by sites) (by sites)).2 (by grw [hi s _ δ p, far _ s (by linarith) le_rfl])
    rw [inf_of_le_left (top _), red.rk_eq, e] at i' j'
    obtain z | z := eq_or_ne (rk D) 0
    · simp only [c, z] at i j i' j' ⊢; constructor <;> linarith
    have o : μ.real (.Iic a) = 0 := by simpa only [ha, rk_bot, zero_eq_mul, z, false_or] using e a
    have : c t = rk D * (rk (lead t Z) + ∫ x in a..s, (rk (lead t (twist x Y ⊔ Z)) - rk (lead t Z)) ∂μ) := by
      rw [intervalIntegral.integral_of_le l, setIntegral_eq_integral_of_ae_compl_eq_zero]
      filter_upwards [compl_mem_ae_iff.2 ((measureReal_eq_zero_iff).1 o)] with x m n
      rw [(far t x le_rfl (by grind)).antisymm (lead_mono le_rfl le_sup_right), sub_self]
    rw [intervalIntegral.integral_sub (anti t).intervalIntegrable intervalIntegrable_const,
      ← intervalIntegral.integral_Iic_sub_Iic (f := fun _ => rk (lead t Z)) (by simp) (by simp)] at this
    simp only [setIntegral_const, o, smul_eq_mul] at this
    constructor <;> linarith
  refine le_antisymm (ge_of_tendsto (x := 𝓝[>] t) (f := c) ?_ (eventually_nhdsWithin_of_forall fun u (l : t < u) => ?_))
    (ge_of_tendsto (tendsto_rk_lead V t) (eventually_nhdsWithin_of_forall fun u l => by simpa using (key t (u - t) (sub_pos.2 l)).1))
  · refine ((tendsto_rk_lead Z t).add (tendsto_integral_filter_of_norm_le_const (.of_forall fun u => ?_) ⟨Nat.card ι, .of_forall fun u => .of_forall fun s => ?_⟩
      (.of_forall fun s => (tendsto_rk_lead _ t).sub (tendsto_rk_lead Z t)))).const_mul _
    · exact ((anti u).measurable.sub_const _).aestronglyMeasurable
    · exact abs_sub_le_of_nonneg_of_le (rk_nonneg _) (rk_le_card _) (rk_nonneg _) (rk_le_card _)
  · convert (key u ((u - t) / 2) (by linarith)).2; ring

theorem expProb_product_sup (n : frk H ≠ 0) (t : ℝ) (g : G ≲ H := by within) (y : Y ≲ M := by within) (z : Z ≲ M := by within)
    (h : Apart (H.prod G) (M.prod (Y.prod Z)) := by sites) :
    expProb (H ⊡ M) (G ⊡ Y ⊔ H ⊡ Z) t = expProb M Z t + ∫ s, (expProb M (twist s Y ⊔ Z) t - expProb M Z t) ∂expLaw H G := by
  obtain m | m := eq_or_ne (frk M) 0
  · simp [expProb_of_frk_eq_zero, m, fibreRank_product H M]
  obtain ⟨S, a, b⟩ := id h
  obtain ⟨T, _, c, a⟩ := Lies.exists_countable a
  obtain ⟨R, r⟩ := exists_preservesProductLengths M c
  set Y' := (sub R).relPreimage Y
  set Z' := (sub R).relPreimage Z
  obtain ⟨U, _, c, b⟩ := Lies.exists_countable (S := Tᶜ) (X := Y'.prod Z') (by unfold Y' Z'; sites [r.on])
  obtain ⟨P, p⟩ := exists_preservesProductLengths H c
  have := p.on
  have y' : Y' ≲ ball 0 := by unfold Y'; within [r.preimage]
  have z' : Z' ≲ ball 0 := by unfold Z'; within [r.preimage]
  have g' : (sub P).relPreimage G ≲ lat (P.map .fst) := by within [p.preimage]
  have swap {G G' H : K.Mod κ} (m) (g : G ≲ H) (g' : G' ≲ H) (_ : Lies Uᶜ (H.prod (G.prod G'))) :
      len (Y' ⊡ G ⊔ Z' ⊡ G') (ball m ⊡ H) = len (G ⊡ Y' ⊔ G' ⊡ Z') (twist m H ⊡ ball 0) := by
    rw [product_comm Y', product_comm Z', product_comm (ball m), ← reindex_sup, len_reindex _ _ _ (.sup (g.product (by within)) (g'.product (by within)))]; simp
  have e := expProb_eq_of_len (Y := G ⊡ Y ⊔ H ⊡ Z) (M := H ⊡ M) (G := (sub P).relPreimage G ⊡ Y' ⊔ lat (P.map .fst) ⊡ Z') (H := ball 0) (fun m => by
    rw [← twist_product, r.len_sup (by within) (by within) y z (by sites) (by sites), ← swap m g .rfl (by sites),
      p.len_sup (by within) (by within) g .rfl (by sites) (by sites), p.preimage, swap m (by within) (by within) (by sites)]; simp) t
    (.sup (g.product y) (.product .rfl z))
    (by simpa using Within.sup ((g'.trans_le (lat_le_ball _)).product y') ((lat_within_ball (P.map .fst) 0).product z'))
  have k (V : K.Mod (κ × ι)) : frk (ball 0 : K.Mod (κ × ι)) * expProb (ball 0) V t = rk (lead t V) := by
    have := gens_twist_eq (ball 0) V t
    simp only [twist_ball, add_zero, gens_ball, fibreRank_ball] at this ⊢; linarith
  have u s : twist s Y' ⊔ Z' = (sub R).relPreimage (twist s Y ⊔ Z) := by
    rw [← relImage_relSymm, GraphIso.relImage_sup (.symm ⟨rfl, rfl, rfl, rfl⟩)]
    · simp [Y', Z']
    · rw [← Hom.map_map, ← span_le_iff]; simpa [← r.image, relImage_top] using y.span_le
  rw [k, plain (μ := expLaw H G) (fun s => by rw [p.rk_lead, p.frk, expLaw_Iic H G s]) g' y' (by sites), ← p.frk, fibreRank_product H M] at e
  simp only [u] at e
  simp only [Z', r.rk_lead, ← mul_sub, integral_const_mul, ← mul_add, ← mul_assoc] at e
  exact mul_left_cancel₀ (mul_ne_zero n m) e

theorem expProb_product (t : ℝ) (g : G ≲ H := by within) (y : Y ≲ M := by within) (h : Apart (H.prod G) (M.prod Y) := by sites) :
    expProb (H ⊡ M) (G ⊡ Y) t = ∫ s, expProb M Y (t - s) ∂expLaw H G := by
  obtain n | n := eq_or_ne (frk H) 0
  · simp [expLaw_of_frk_eq_zero n g, expProb_of_frk_eq_zero, n, fibreRank_product H M]
  · simpa using expProb_product_sup (Z := ⊥) n t g y (by simp)

theorem expLaw_product (g : G ≲ H := by within) (y : Y ≲ M := by within) (h : Apart (H.prod G) (M.prod Y) := by sites) :
    expLaw (H ⊡ M) (G ⊡ Y) = expLaw H G ∗ expLaw M Y := expLaw_eq (w := g.product y) fun t => by
  rw [expProb_product t, ← integral_indicator_one measurableSet_Iic, integral_conv (.indicator (integrable_const 1) measurableSet_Iic)]
  congr! 2 with s
  rw [← expLaw_Iic M Y _, ← integral_indicator_one measurableSet_Iic]; simp [Set.indicator, le_sub_iff_add_le']

theorem expProb_smul_sup (n : frk N ≠ 0) (t : ℝ) (g : I ≲ N := by within) (y : Y ≲ M := by within) (z : Z ≲ M := by within)
    (h : Apart (N.prod I) (M.prod (Y.prod Z)) := by sites) :
    expProb (N • M) (I • Y ⊔ N • Z) t = expProb M Z t + ∫ s, (expProb M (twist s Y ⊔ Z) t - expProb M Z t) ∂expLaw N I := by
  simp only [smul_eq_product, ← reindex_sup, expProb_reindex, expProb_product_sup n t g y z h]

theorem expProb_smul (t : ℝ) (g : I ≲ N := by within) (y : Y ≲ M := by within) (h : Apart (N.prod I) (M.prod Y) := by sites) :
    expProb (N • M) (I • Y) t = ∫ s, expProb M Y (t - s) ∂expLaw N I := by simp only [smul_eq_product, expProb_reindex, expProb_product t g y h]

theorem expLaw_smul (g : I ≲ N := by within) (y : Y ≲ M := by within) (h : Apart (N.prod I) (M.prod Y) := by sites) :
    expLaw (N • M) (I • Y) = expLaw N I ∗ expLaw M Y := by simp only [smul_eq_product, expLaw_reindex, expLaw_product g y h]

theorem expLaw_mul (g : I ≲ N := by within) (y : J ≲ N' := by within) (h : Apart (N.prod I) (N'.prod J) := by sites) :
    expLaw (N * N') (I * J) = expLaw N I ∗ expLaw N' J := expLaw_smul

theorem expProb_min (n : frk N ≠ 0) (m : frk M ≠ 0) (t : ℝ) (g : I ≲ N := by within) (y : Y ≲ M := by within) (h : Apart (N.prod I) (M.prod Y) := by sites) :
    expProb (N • M) (I • M ⊔ N • Y) t = 1 - (1 - expProb N I t) * (1 - expProb M Y t) := by
  have (s : ℝ) : expProb M (twist s M ⊔ Y) t - expProb M Y t = (Set.Iic t).indicator (fun _ => 1 - expProb M Y t) s := by
    obtain l | l := lt_or_ge t s
    · simp [l, sup_comm _ Y, expProb_sup_twist]
    · simp [l, expProb_eq_one (le_sup_of_le_left (antitone_twist M l)) m]
  simp only [expProb_smul_sup n t g .rfl y, this, integral_indicator_const _ measurableSet_Iic, expLaw_Iic N I t, smul_eq_mul]; ring

theorem gens_smul_sup_smul (g : I ≲ N := by within) (y : Y ≲ M := by within) (h : Apart (N.prod I) (M.prod Y) := by sites) :
    gens (N • M) (I • M ⊔ N • Y) = gens N I * gens M Y := by
  have e {ι} [Finite ι] (M Y : K.Mod ι) := gens_twist_eq M Y 0
  simp only [twist_zero] at e
  rw [e, e, e, fibreRank_smul N M]
  by_cases! z : frk N = 0 ∨ frk M = 0
  · obtain z | z := z <;> simp [z]
  · rw [expProb_min z.1 z.2 0]; ring

end RankTwoForms.ValuedField
