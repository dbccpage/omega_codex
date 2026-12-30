import Gln.GaussianModel.Ramanujan.Gaussian.Defs
import Gln.GaussianModel.Foundations.Galois.Label.JointLabel
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois MeasureTheory ProbabilityTheory Filter Topology Set

variable {L : Lin} [Ranked L] {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {u : Label L T} {y z : GaussianFoundations.Flag (L.Sub Unit)} {f g : T → ℝ}

theorem event_le_iff {V W : Set T} (a : MeasurableSet V) (b : MeasurableSet W) : u V ≤ u W ↔ ∀ᵐ x ∂u.law, x ∈ V → x ∈ W := by
  rw [← excess_eq_zero₂, excess_eq_rank_sub_rank_inf₂, ← u.inter a b, u.rk_eq a, u.rk_eq (a.inter b), ← measureReal_sdiff_add_inter (s := V) b, add_sub_cancel_right,
    measureReal_eq_zero_iff, ae_iff]
  simp only [Classical.not_imp]; rfl

namespace HasWeight

theorem set (h : HasWeight u y f) (t : ℝ) : MeasurableSet {x | t ≤ f x} := h.1 measurableSet_Ici

theorem joint (h : HasWeight u y f) (k : HasWeight u z g) : y.joint z = u.law.map fun x => (f x, g x) :=
  joint_eq_map y z (h.1.prodMk k.1) fun s t => by rw [h.step, k.step, ← u.inter (h.set _) (k.set _), u.rk_eq ((h.set _).inter (k.set _))]; rfl

theorem law (h : HasWeight u y f) : y.law = u.law.map f :=
  y.law_eq fun t => by rw [map_measureReal_apply h.1 measurableSet_Ici, h.step, u.rk_eq (h.set _)]; rfl

theorem zero : HasWeight u 0 fun _ => 0 := ⟨measurable_const, fun t => by by_cases h : t ≤ 0 <;> simp [h, Flag.zero_apply]⟩

theorem add [Complete L] (h : HasWeight u y f) (k : HasWeight u z g) : HasWeight u (y + z) fun x => f x + g x := by
  refine ⟨h.1.add k.1, fun t => (eq_of_le_of_rk_le (le_glb fun a => ?_) ?_).symm⟩
  · rw [h.step, k.step, ← u.union (h.set _) (k.set _)]
    exact u.mono ((h.set _).union (k.set _)) fun x (l : t ≤ _) => (le_or_gt (a : ℝ) (f x)).imp id fun _ => show _ ≤ g x by linarith
  · rw [← joint_real_le_add_eq_rk_glb, h.joint k, map_measureReal_apply (h.1.prodMk k.1) (measurableSet_le measurable_const (by fun_prop))]
    exact (u.rk_eq (h.1.add k.1 measurableSet_Ici)).ge

theorem smul (h : HasWeight u y f) {c : ℝ} (p : 0 ≤ c) : HasWeight u (c • y) fun x => c * f x := by
  obtain rfl | p := p.eq_or_lt
  · simpa using zero
  · exact ⟨h.1.const_mul c, fun t => by simp only [y.smul_apply p, h.step, div_le_iff₀' p]⟩

theorem congr (h : HasWeight u y f) (m : Measurable g) (e : ∀ᵐ x ∂u.law, f x = g x) : HasWeight u y g :=
  ⟨m, fun t => (h.step t).trans <| le_antisymm ((event_le_iff (h.set t) (m measurableSet_Ici)).2 (e.mono fun _ e => by simp [e]))
    ((event_le_iff (m measurableSet_Ici) (h.set t)).2 (e.mono fun _ e => by simp [e]))⟩

theorem map {p : T → U} {m} {f : U → ℝ} (k : Measurable f) (h : HasWeight u y fun x => f (p x)) : HasWeight (u.map p m) y f :=
  ⟨k, fun t => (h.step t).trans (u.map_apply (k measurableSet_Ici)).symm⟩

theorem neg [Complete L] (h : HasWeight u y f) (k : HasWeight u z g) (e : y + z = 0) : HasWeight u z fun x => -f x := by
  rw [add_eq_zero_iff_ae, h.joint k] at e
  exact k.congr h.1.neg ((ae_of_ae_map (h.1.prodMk k.1).aemeasurable e).mono fun _ => eq_neg_of_add_eq_zero_right)

end HasWeight

theorem exists_weight {V : ℚ → Set T} (m : ∀ r, MeasurableSet (V r)) (h : ∀ r : ℚ, y r = u (V r)) : ∃ f, HasWeight u y f := by
  classical
  have r (r : ℚ) : u.law.real (V r) = rk (y r) := by rw [h, u.rk_eq (m r)]
  have a : ∀ᵐ x ∂u.law, ∀ r s, r ≤ s → x ∈ V s → x ∈ V r := by
    simp only [ae_all_iff (ι := ℚ), eventually_imp_distrib_left]
    exact fun r s l => (event_le_iff (m s) (m r)).1 (by rw [← h, ← h]; gcongr)
  have b : ∀ᵐ x ∂u.law, ∃ r, x ∉ V r := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ((ge_of_tendsto' (tendsto_rk (y.tendsto_atTop.comp (tendsto_ratCast_atTop_iff.2 tendsto_id))) fun s => ?_).trans_eq rk_bot) (by simp)
    exact (measureReal_mono fun x k => by simp_all only [not_exists, not_not, mem_ofPred_eq]).trans_eq (r s)
  have c : ∀ᵐ x ∂u.law, ∃ r, x ∈ V r := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ((ge_of_tendsto' ((tendsto_rk (y.tendsto_atBot.comp (tendsto_ratCast_atBot_iff.2 tendsto_id))).const_sub 1) fun s => ?_).trans_eq
      (by simp)) (by simp)
    exact (measureReal_mono (s₁ := {x | ¬∃ r, x ∈ V r}) (s₂ := (V s)ᶜ) fun x k n => k ⟨s, n⟩).trans_eq (by simp [measureReal_compl (m s), r])
  let G x : EReal := ⨆ r : ℚ, if x ∈ V r then ((r : ℝ) : EReal) else ⊥
  have mG : Measurable fun x => (G x).toReal := (Measurable.iSup fun r => .ite (m r) measurable_const measurable_const).ereal_toReal
  have key : ∀ᵐ x ∂u.law, ∀ r : ℚ, (x ∈ V r → r ≤ (G x).toReal) ∧ (x ∉ V r → (G x).toReal ≤ r) := by
    filter_upwards [a, b, c] with x a ⟨s, b⟩ ⟨t, c⟩
    have lo {r : ℚ} (k : x ∈ V r) : (r : ℝ) ≤ G x := le_iSup_of_le r (by rw [ite_eq_left k])
    have hi {r : ℚ} (k : x ∉ V r) : G x ≤ (r : ℝ) := iSup_le fun s => by
      split; exacts [EReal.coe_le_coe (Rat.cast_le.2 (le_of_not_ge fun l => k (a r s l ‹_›))), bot_le]
    have e := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hi b)) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (lo c))
    simp only [← EReal.coe_le_coe_iff, e]; exact fun r => ⟨lo, hi⟩
  have ms t : MeasurableSet {x | t ≤ (G x).toReal} := mG measurableSet_Ici
  have near : Near y fun t => u {x | t ≤ (G x).toReal} := fun s t l => by
    obtain ⟨r, l, l'⟩ := exists_rat_btwn l
    exact ⟨(y.step_le l'.le).trans ((h r).trans_le ((event_le_iff (m r) (ms s)).2 (key.mono fun x k n => l.le.trans ((k r).1 n)))),
      le_trans (((event_le_iff (ms t) (m r)).2 (key.mono fun x k n => by_contra fun c => (l'.trans_le n).not_ge ((k r).2 c))).trans_eq (h r).symm) (y.step_le l.le)⟩
  refine ⟨_, mG, fun t => le_antisymm ?_ (near.le t)⟩
  obtain ⟨s, -, l, k⟩ := exists_seq_strictMono_tendsto t
  refine ge_of_tendsto' (u.tendsto (fun n => ms (s n)) (ms t) fun x => ?_) fun n => (near (l n)).1
  obtain e | e := le_or_gt t (G x).toReal
  · exact .of_forall fun n => iff_of_true ((l n).le.trans e) e
  · exact (k.eventually_const_lt e).mono fun n k => iff_of_false k.not_ge e.not_ge

variable [Complete L]

theorem exists_bits {I : Type} [Countable I] [Nonempty I] {v : I → Label L Bool} (c : ∀ i j, (v i).Commute (v j)) :
    ∃ u : Label L (I → Bool), ∀ i V, u ((· i) ⁻¹' V) = v i V := by
  classical
  have k (s : Finset I) : ∃ u : Label L (I → Bool), (∀ j, (v j).Commute u) ∧ ∀ i ∈ s, u.map (· i) = v i := by
    induction s using Finset.induction with
    | empty => exact ⟨(v (Classical.arbitrary _)).map fun b _ => b, fun j => (c _ _).map_right, by simp⟩
    | insert i s n ih =>
      obtain ⟨u, k, h⟩ := ih
      obtain ⟨w, a, b⟩ := (k i).exists_joint
      refine ⟨w.map fun p => Function.update p.2 i p.1, fun j => (Label.Commute.joint (a ▸ c _ _) (b ▸ k j)).map_right, fun j m => ?_⟩
      obtain rfl | e := eq_or_ne j i
      · simpa using a
      · simpa [e, ← b] using h j (by simpa [e] using m)
  choose u _ h using k
  let Ev V := ∀ᶠ s in atTop, u s V = limUnder atTop (u · V)
  have ev {V a} (h : ∀ᶠ s in atTop, u s V = a) : Ev V ∧ limUnder atTop (u · V) = a := by
    have := (tendsto_nhds_of_eventually_eq h).limUnder_eq; simp only [Ev, this, and_true, h]
  have un {V W} (a : MeasurableSet V) (b : MeasurableSet W) (h : Ev V) (k : Ev W) :=
    ev ((h.and k).mono fun s e => ((u s).union a b).trans (congrArg₂ _ e.1 e.2))
  have int {V W} (a : MeasurableSet V) (b : MeasurableSet W) (h : Ev V) (k : Ev W) :=
    ev ((h.and k).mono fun s e => ((u s).inter a b).trans (congrArg₂ _ e.1 e.2))
  have bot := ev (V := ∅) (a := ⊥) (by simp)
  have top := ev (V := univ) (a := ⊤) (by simp)
  have co i V := ev (V := (· i) ⁻¹' V) (a := v i V) ((eventually_ge_atTop {i}).mono fun s l => by
    rw [← h s i (by simpa using l), Label.map_apply _ .of_discrete])
  let 𝒜 : Set (Set (I → Bool)) := {V | IsClopen V ∧ Ev V ∧ Ev Vᶜ}
  have m {V} (h : V ∈ 𝒜) : MeasurableSet V := h.1.1.measurableSet
  have mem i V : (· i) ⁻¹' V ∈ 𝒜 := ⟨(isClopen_discrete V).preimage (continuous_apply i), (co i V).1, (co i Vᶜ).1⟩
  obtain ⟨w, e⟩ := Label.exists_of_compact (𝒜 := 𝒜) ⟨⟨isClopen_empty, bot.1, by simpa using top.1⟩, fun V h => ⟨h.1.compl, h.2.2, by simpa using h.2.1⟩,
      fun V W h k => ⟨h.1.union k.1, (un (m h) (m k) h.2.1 k.2.1).1, by simpa using (int (m h).compl (m k).compl h.2.2 k.2.2).1⟩⟩
    (le_antisymm (iSup_le fun i => by rintro _ ⟨V, -, rfl⟩; exact .basic _ (mem i V)) (MeasurableSpace.generateFrom_le fun _ => m))
    (fun V => limUnder atTop (u · V)) (fun V h W k => (un (m h) (m k) h.2.1 k.2.1).2) (fun V h W k => (int (m h) (m k) h.2.1 k.2.1).2)
    bot.2 top.2 fun V h ε p => ⟨V, h, h.1.1, le_rfl, by simpa using p.le⟩
  exact ⟨w, fun i V => (e _ (mem i V)).trans (co i V).2⟩

variable {E : Type} [Fintype E] {q : (E → ℝ) → GaussianFoundations.Flag (L.Sub Unit)}

theorem exists_grading (h : Flag.Additive q) (s : ∀ c ≥ (0 : ℝ), ∀ ξ, q (c • ξ) = c • q ξ) :
    ∃ u : Label L (E → ℝ), ∀ ξ, HasWeight u (q ξ) (ξ ⬝ᵥ ·) := by
  classical
  have cases (V : Set Bool) : V = ∅ ∨ V = univ ∨ V = {true} ∨ V = {false} := by simp only [Set.ext_iff]; simp; tauto
  have bit ξ t : ∃ v : Label L Bool, ∀ b, v {b} = bif b then q ξ t else (q (-ξ)).above (-t) := by
    have c := isCompl_above (h.add_neg ξ) t
    exact Label.exists_of_finite _ (by simpa using c.sup_eq_top) (by simp [← rk_sup_add_inf, c.sup_eq_top, c.inf_eq_bot])
  choose v e using bit
  have inv ξ t η : (q η).In ((v ξ t).Inv ·) := fun r => Label.inv_iff.2 fun V _ => by
    have := (split_of_pair (h.add_neg ξ) (z := q η) (by rw [Flag.pair_comm (q (-ξ)), h.pair_neg, Flag.pair_comm]; simp) t r).le
    obtain rfl | rfl | rfl | rfl := cases V
    · simp [-Bool.univ_eq]
    · simp [-Bool.univ_eq]
    · simpa [e] using this
    · simpa [e, sup_comm] using this
  obtain ⟨w, k⟩ := exists_bits (v := fun i : (E → ℤ) × ℚ => v (i.1 ·) i.2) fun i j V => by
    obtain rfl | rfl | rfl | rfl := cases V
    · simp
    · simp [-Bool.univ_eq]
    · rw [e]; exact inv _ _ _ _
    · rw [e]; exact (inv _ _ _).above (Label.closed_inv _ _) _
  have (n : E → ℤ) : ∃ f, HasWeight w (q (n ·)) f :=
    exists_weight (V := fun r => (· (n, r)) ⁻¹' {true}) (fun r => measurable_pi_apply _ .of_discrete) fun r => by rw [k, e]; rfl
  choose f k using this
  refine ⟨w.map (fun x i => f (Pi.single i 1) x) (measurable_pi_iff.2 fun _ => (k _).1), fun ξ => .map (by unfold dotProduct; fun_prop) ?_⟩
  induction ξ using Pi.single_induction with
  | zero => simpa [h.zero] using HasWeight.zero
  | add ξ η a b => simpa [h ξ η] using a.add b
  | single i c =>
    obtain p | p := le_total 0 c
    · convert (k (Pi.single i 1)).smul p using 1
      · rw [← s c p]; congr; ext; simp [Pi.single_apply]
      · simp
    · convert ((k (Pi.single i 1)).neg (k (-Pi.single i 1)) (by simpa [Pi.neg_def] using h.add_neg _)).smul (neg_nonneg.2 p) using 1
      · rw [← s _ (neg_nonneg.2 p)]; congr; ext; simp [Pi.single_apply, neg_ite]
      · simp

theorem law_eq_normal {u : Label L (E → ℝ)} (h : ∀ ξ, HasWeight u (q ξ) (ξ ⬝ᵥ ·)) {v : E → ℝ} (p : ∀ e, 0 ≤ v e)
    (law : ∀ ξ, (q ξ).law = gaussianReal 0 (∑ e, v e * ξ e ^ 2).toNNReal) : u.law = normal v := by
  classical
  refine Measure.ext_of_charFunDual (funext fun l => ?_)
  have e : ⇑l = ((fun i => l (Pi.single i 1)) ⬝ᵥ ·) := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [dotProduct, mul_comm]
  rw [normal, charFunDual_pi, charFunDual_eq_charFun_map_one]
  conv_lhs => rw [e, ← (h _).law, law]
  have k i : ⇑(l.comp (.single ℝ (fun _ : E => ℝ) i)) = (l (Pi.single i 1) * ·) := funext fun x => by
    simpa using congrFun e (Pi.single i x)
  simp only [charFunDual_eq_charFun_map_one, k, charFun_map_mul, charFun_gaussianReal, ← Complex.exp_sum, Real.coe_toNNReal _ (p _)]
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun e _ => mul_nonneg (p e) (sq_nonneg _))]; simp [Finset.sum_div]

end RamanujanBound.Gauss
