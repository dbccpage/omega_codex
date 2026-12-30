import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Complements
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FrameAbsorption

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub HodgeMetricFramesVote FilledFibreForms Cover.Lengths
open SteinbergRankThree (Bop)
open Tame (wt)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a : Y.Pt → Bop K} {A A' : Y.Pt → K.Sub Unit} {V V' : K.Sub Unit}
  {D E : Filling.Divisor n} {ι J I : Type} [Finite ι] [Fintype J] [Countable I]

structure Plain (A : Y.Pt → K.Sub Unit) : Prop where
  approx : Approx Y {Y.gauss.mean} A
  sites : ∃ U : Set Site, U.Countable ∧ Disjoint Y.sites U ∧ ∀ y, On U (A y)

theorem Plain.top : Plain fun _ : Y.Pt => ⊤ := ⟨.const _, ∅, by simp, by simp, fun _ => Class.top _⟩

theorem Plain.reads : Plain A → Reads Y A (value Y A) | ⟨h, _, u, d, o⟩ => h.reads u d o

theorem Plain.exists_off (h : Plain A) (m : a ∈ Y.ring) : ∃ g : Equiv.Perm Site, (∀ y, perm g (A y) = A y) ∧ Off Y.sites (g • a) := by
  obtain ⟨⟨U, u, d, o⟩, B, b, k⟩ := And.intro h.2 (Y.exists_on m.choose_spec)
  obtain ⟨g, f, e⟩ := exists_copy u (b.mono (Set.sdiff_subset (t := U))) Y.countable Set.disjoint_sdiff_right
  refine ⟨g, fun y => On.fixed (o y) f, fun y => ((k y).perm g).mono ?_⟩
  rintro _ ⟨s, m, rfl⟩
  by_cases x : s ∈ U
  exacts [(f s x).symm ▸ d.notMem_of_mem_right x, Set.disjoint_right.1 e ⟨s, ⟨m, x⟩, rfl⟩]

theorem operatorRange_perm_smul (g : Equiv.Perm Site) (a : Bop K) : rg (g • a) = perm g (rg a) := by simp only [rg, ← Bop.span_lattice, Bop.lattice_perm, span_move]

theorem reads_image (h : Reads Y A V) (m : a ∈ Y.ring) (o : Off Y.sites a) : Reads Y (fun y => (Bop.val (a y)).image (A y)) ((Bop.val (Y.gauss.value a)).image V) := by
  convert h.image (g := .of fun (_ _ : Unit) => a) (fun _ _ => ⟨m, o⟩) using 2
  · rw [ev_unit]
  · ext; simp [gaussValueMap_apply]

omit [SteinbergRankThree.Datum] [Tensor K] [ValuedField K] in
theorem diag_image_le (f : K.Map Unit Unit) (V : K.Sub Unit) : (diag ι f).image (V.pow ι) ≤ (f.image V).pow ι :=
  Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_pow.2 fun i => Lin.Map.mem_image.2 ⟨_, mem_pow.1 m i, by ext; simp [diag_apply]⟩)

theorem image_le_self {a : Bop K} {U} (h : a.On Uᶜ) (o : On U V) : (Bop.val a).image V ≤ V := by
  simpa using Twigs.image_pow_le (On.indep h o disjoint_compl_left)

def Lands (V : K.Sub Unit) (D) (B : K.Mod (Fin (Y.dim D))) : Prop := ∀ F, (Y.gauss.jet D F).act B ≤ sub (V.pow _)

theorem Lands.act {B} (h : Lands (Y := Y) V D B) (r : Reads Y A V) (s : Reads Y A' V') (k : Y.Acts D E a) (l : ∀ y, (Bop.val (a y)).image (A y) ≤ A' y) :
    Lands V' E ((Y.act D E a).act B) := fun F => by
  grw [Y.gauss.act_jet k, h F, act_sub, diag_image_le, (reads_image r ⟨_, k.1⟩ k.2).mono s l]

theorem Plain.rk_jets_le (h : Plain A) (E) : rk (Y.gauss.jets E ⊓ (value Y A).pow _) ≤ rk (Y.frame E) * Y.gauss.mean fun y => rk (A y) := by
  refine _root_.le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt e (2 * rk (Y.frame E) + 4 * Y.dim E)
  obtain ⟨_, -, a, i, near⟩ := exists_spanning h.1 rfl p
  obtain ⟨b, r, d, m, mean, le, big⟩ := exists_complement ⟨_, i.1⟩ p
  obtain ⟨g, fix, off⟩ := h.exists_off r
  have mem := Y.perm_mem g r.choose_spec
  have := (bdd_and_nonneg_of_mem_defects m).1
  have x := Y.gauss.mean.mono (f := fun y => rk (rg (a y) ⊔ rg (b y))) (g := fun y => rk (A y) + (b y).rank + dist (rg (a y)) (A y)) fun y => by
    grw [rk_sup_le, rk_le_rk_add_excess (rg (a y)) (A y), excess_le_dist₂, add_right_comm]; rfl
  have z := Y.gauss.mean.mono_ae (f := fun y => rk (A y ⊓ rg ((g • b) y)) + rk (rg (a y) ⊔ rg (b y))) (g := fun y => 1 + d y + 2 * dist (rg (a y)) (A y)) <|
    Y.gauss.ae_le <| le.mono fun y l => by
      have u := rk_sup_add_inf (rg (a y)) (rg (b y))
      have v := (rk_le_rk_add_excess (A y ⊓ rg (b y)) (rg (a y) ⊓ rg (b y))).trans (add_le_add le_rfl ((excess_inf_inf ..).trans (add_le_add (excess_le_dist₂ ..) (excess_self₃ _).le)))
      nth_rw 1 [← fix y]; rw [Pi.smul_apply, operatorRange_perm_smul, ← Hom.map_inf, Emb.rk_eq]
      rw [dist_comm] at v; simp only [Bop.rank] at l; linarith [dist_nonneg (x := rg (a y)) (y := A y)]
  simp only [Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq] at x z
  have meet := (h.reads.inf (reads_image .top ⟨_, mem⟩ off)).rk_eq
  have sum := rk_sup_add_inf (Y.gauss.jets E ⊓ (value Y A).pow _) ((Y.gauss.onJets E (g • b)).image (Y.gauss.jets E))
  have u := rk_mono (sup_le (inf_le_left (b := (value Y A).pow _)) ((Rep.jets Y.gauss E).stable ⟨g • b, ⟨_, mem⟩, off⟩))
  have v := rk_mono (inf_le_inf (inf_le_right (a := Y.gauss.jets E) (b := (value Y A).pow _))
    (((Y.gauss.onJets E (g • b)).image_mono (show Y.gauss.jets E ≤ _ by simp)).trans (diag_image_le _ ⊤)))
  rw [← Lin.Sub.pow_inf, rk_pow, meet, Nat.card_fin] at v; rw [Y.gauss.rk_onJets mem off, Y.gauss.rank_perm] at sum
  replace u : rk (Y.gauss.jets E ⊓ _ ⊔ (Y.gauss.onJets E (g • b)).image (Y.gauss.jets E)) ≤ _ := u.trans (Y.gauss.rk_jets E).le
  grw [show (Y.gauss.mean fun y => rk (A y ⊓ (Bop.val ((g • b) y)).image ⊤)) ≤ 4 * δ by simp only [rg, Lin.Map.range] at z big near; linarith] at v
  have : 1 - 2 * δ - (Y.gauss.mean fun y => rk (A y)) ≤ Y.gauss.rank b := by unfold Frames.List.rank; linarith
  nlinarith [rk_nonneg (Y.frame E)]

theorem Plain.exists_multiples (h : Plain A) : ∃ S : Set Site, S.Countable ∧ ∀ D E, ∀ B ≤ Y.gauss.lattice D, Lands (value Y A) D B → ∃ M ≤ Y.gauss.lattice (D + E),
    (∀ r, Y.gauss.Integral E r → Off (Y.sites ∪ S) r → (Y.act D (D + E) r).act B ≤ M) ∧
      ∀ θ ≥ 0, len M (twist θ (Y.gauss.lattice (D + E))) ≤ θ * (rk (Y.frame (D + E)) * Y.gauss.mean fun y => rk (A y)) := by
  obtain ⟨U, u, -, o⟩ := h.2
  refine ⟨U, u, fun D E B l k => ⟨Y.gauss.lattice _ ⊓ (Y.gauss.jet _ (D + E)).submodulePreimage (sub ((value Y A).pow _)), inf_le_left, fun r i off => le_inf ?_ ?_, fun θ p => ?_⟩⟩
  · exact (act_mono _ l).trans (Y.gauss.act_le_lattice (by simpa using i) off.left)
  · exact act_le_iff.1 (k.act h.reads h.reads (.of_mem i.1 off.left) (fun y => image_le_self (off.right y) (o y)) _)
  grw [len_le_mul_rk p (twist_le_twist le_rfl inf_le_left), ← h.rk_jets_le, ← Y.gauss.rk_jet (span_le_iff.2 (inf_le_of_left_le (Y.gauss.lattice_le_sub _)))]
  gcongr; exact le_inf (Lin.Map.image_mono _ le_top) (by rw [← span_act, span_le_iff, act_le_iff]; exact inf_le_right)

open Frames (rowImage) in
theorem exists_bounded {D : J → Filling.Divisor n} {F : I → Filling.Divisor n} (X : ∀ j, K.Map ι (Fin (Y.dim (D j)))) {c : I → J → Y.Pt → Bop K}
    (x : ∀ j, (X j).act (ball 0) ≤ Y.gauss.lattice (D j)) (h : ∀ i j, Y.gauss.Integral (F i - D j) (c i j) ∧ Off Y.sites (c i j)) {A : I → _}
    (plain : ∀ i, Plain (Y := Y) (A i)) (t : ℝ) : ∃ s : J → Y.Pt → Bop K, (∀ j, Y.gauss.Integral (D j) (s j)) ∧ ∀ i,
      let B := rowImage (F i) (c i) X; let a := ∑ j, c i j * s j
      (∀ θ : ℚ, B ≤ twist θ (Y.gauss.lattice (F i)) → Y.gauss.Vanishes (F i) θ a) ∧
        (0 < t → len B (twist t (Y.gauss.lattice (F i))) ≤ rk (Y.frame (F i)) * Y.gauss.depth (F i) t a) ∧ rk (span B) ≤ rk (Y.frame (F i)) * Y.gauss.rank a ∧
          (Lands (value Y (A i)) (F i) B → Y.gauss.rank a ≤ Y.gauss.mean fun y => rk (A i y)) := by
  classical
  let v := Y.gauss
  have le (i) : rowImage (F i) (c i) X ≤ v.lattice (F i) :=
    Finset.sum_induction _ (fun f : K.Map _ _ => f.act (ball 0) ≤ _) (fun f g a b => (act_add_le f g _).trans (sup_le a b)) (by simp)
      fun j _ => by grw [act_comp, x, v.act_le_lattice (h i j).1 (h i j).2]
  choose S cS mult using fun i => (plain i).exists_multiples
  let Θ := insert t (Set.range Rat.cast) ∩ Set.Ioi 0
  have : Countable Θ := (((Set.countable_range _).insert t).mono Set.inter_subset_left).to_subtype
  obtain ⟨s, hs, k⟩ := v.exists_of_near (A := I × Θ × ℕ) (D := D) 0 (c := (c ·.1)) (f := fun _ => 0) (fun i => -v.height (F i.1))
    (fun i => i.2.1 - v.height (F i.1)) (fun (i, θ, E) d => let B := rowImage (F i) (c i) X
      max (len B (twist θ (v.lattice _)) - rk (Y.frame (F i)) * d) <| max ((if B ≤ twist θ (v.lattice _) then 1 else 0) * (rk (Y.frame (wt n E)) * d)) <|
        (if Lands (value Y (A i)) (F i) B then 1 else 0) * (rk (Y.frame (wt n E)) * d - θ * (rk (Y.frame (F i + wt n E)) * v.mean fun y => rk (A i y)))) Y.countable
    (fun i j => ⟨_, (h _ j).1.1⟩) (fun _ => zero_mem _) (fun _ => by dsimp only; fun_prop) fun u δ d => by
      obtain ⟨s, hs, k⟩ := Y.sections (A := u) (F := (F ·.1.1)) (E := fun a => wt n a.1.2.2) (c := (c ·.1.1)) (θ := (·.1.2.1)) d
        (·.1.2.1.2.2) (Set.countable_iUnion cS) x fun a => h _
      refine ⟨0, 1, s, by simpa using d.le, by simp [Frames.List.Integral.one], by simpa using hs, by simp [v.depth_one, d.le], fun i m => ?_⟩
      simp only [zero_mul, sub_zero]
      refine max_le (sub_le_iff_le_add'.2 (k ⟨i, m⟩).1) (max_le ?_ ?_) <;> split_ifs with l <;> simp only [zero_mul, d.le, one_mul]
      · refine ((k ⟨i, m⟩).2 _ (twist_le _ i.2.1.2.2.le) fun r p o => (act_mono _ l).trans ?_).trans (by simp)
        simpa using v.act_le_lattice (by simpa using p) o.left
      obtain ⟨M, a, b, e⟩ := mult _ _ (wt n i.2.2) _ (le _) l
      exact sub_le_iff_le_add'.2 (((k ⟨i, m⟩).2 M a fun r p o => b r p (o.left.union (o.right.mono (Set.subset_iUnion ..)))).trans (add_le_add (e _ i.2.1.2.2.le) le_rfl))
  simp only [sub_zero, max_le_iff, sub_nonpos] at k
  refine ⟨s, (hs · |>.1), fun i => ?_⟩
  have m : v.Integral (F i) (∑ j, c i j * s j) := .sum fun j _ => (h i j).1.mul (hs j).1
  have nat : ∃ᶠ θ in atTop, θ ∈ Θ := tendsto_natCast_atTop_atTop.frequently ((eventually_gt_atTop 0).mono fun k p => ⟨.inr ⟨k, by simp⟩, by simpa⟩).frequently
  have lim : Tendsto (fun θ => v.depth (F i) θ (∑ j, c i j * s j) / θ) atTop (𝓝 (v.rank (∑ j, c i j * s j))) := by
    simpa only [v.length_power_mul, v.rank_power_mul₂, zero_sub] using! v.tendsto_length (m.vanishes.vanishes_power_mul (v.height (F i))).1 0
  refine ⟨fun θ l => ?_, fun p => (k (i, ⟨t, .inl rfl, p⟩, 0)).1, ?_, fun l => ?_⟩
  · obtain p | p := le_or_gt (θ : ℝ) 0; · exact m.vanishes.mono p
    have := (k (i, ⟨θ, .inr ⟨θ, rfl⟩, p⟩, 1)).2.1
    rw [ite_eq_left l, one_mul] at this
    exact v.vanishes_of_depth m (nonpos_of_mul_nonpos_right this (Y.rk_frame_pos (ample_wt (by simp))))
  · exact le_of_tendsto_of_tendsto_of_frequently (v.tendsto_len_div (.of_le (le i))) (lim.const_mul _)
      (nat.mono fun θ p => by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (k (i, ⟨θ, p⟩, 0)).1 p.2.le)
  refine le_of_tendsto_of_frequently lim (nat.mono fun θ p => ?_)
  have := (((Divisor.ample_std (n := n)).tendsto_volume (F i)).comp tendsto_natCast_atTop_atTop).mul_const (v.mean fun y => rk (A i y))
  rw [one_mul] at this
  refine ge_of_tendsto this ((eventually_gt_atTop 0).mono fun E e => ?_)
  have a := ample_wt (n := n) (Nat.cast_pos.2 e)
  have := (k (i, ⟨θ, p⟩, E)).2.2
  rw [ite_eq_left l, one_mul, Y.rk_frame_eq a (_ + _), sub_nonpos, mul_assoc, mul_left_comm] at this
  exact (div_le_iff₀' p.2).2 (le_of_mul_le_mul_left this (Y.rk_frame_pos a))

end SteinbergForms.Atom
