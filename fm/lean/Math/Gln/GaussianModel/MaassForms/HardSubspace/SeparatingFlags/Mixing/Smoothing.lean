import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set
variable {A B : Type*} [Lattice A] [BoundedOrder A] [RankLattice A] [Lattice B] [BoundedOrder B] [RankLattice B]

structure Gentle (T : GaussianFoundations.Flag A → GaussianFoundations.Flag A) : Prop where
  mono : Monotone T
  mean (F) : (T F).mean = F.mean
  shift (F : GaussianFoundations.Flag A) (a) : T (F.shift a) = (T F).shift a

namespace Gentle
variable {T : GaussianFoundations.Flag A → GaussianFoundations.Flag A} (h : Gentle T) (F G : GaussianFoundations.Flag A)
include h

theorem posPart_le (a : ℝ) : ∫ p, max (p.1 - p.2 - a) 0 ∂joint (T F) (T G) ≤ ∫ p, max (p.1 - p.2 - a) 0 ∂joint F G := by
  have e (F G : GaussianFoundations.Flag A) : ∫ p, max (p.1 - p.2 - a) 0 ∂joint F G = (F.shift (-a) ⊔ G).mean - G.mean :=
    (integrates_excess_shift F G a).unique (integrates_rk_sub ..) (by simp [exc])
  rw [e, e, ← h.shift, h.mean, ← h.mean (F.shift _ ⊔ G)]; gcongr; exact h.mono.le_map_sup _ _

theorem dist_le : dist (T F) (T G) ≤ dist F G := by
  rw [dist_eq_inf, dist_eq_inf, h.mean, h.mean, ← h.mean (F ⊓ G)]; gcongr; exact h.mono.map_inf_le _ _

theorem d2_le : d2 (T F) (T G) ≤ d2 F G := by
  have a := integral_sq_eq (by fun_prop) (memLp_sub (T F) (T G))
  have b := integral_sq_eq (by fun_prop) (memLp_sub F G)
  rw [d2, d2, a.2, b.2]; gcongr √(2 * ?_)
  refine integral_mono a.1 b.1 fun a => add_le_add (h.posPart_le F G a) ?_
  simpa [integral_swap F G, integral_swap (T F) (T G)] using h.posPart_le G F a

end Gentle

structure Embeds (f : Map A B) : Prop where
  scales : ∃ c, f.Scales c
  inf (a b) : f (a ⊓ b) = f a ⊓ f b

theorem law_sup_shift_inf_shift (F M : GaussianFoundations.Flag A) {a : ℝ} (h : 0 ≤ a) :
    ((F ⊔ M.shift (-a)) ⊓ M.shift a).law = (joint F M).map fun p => min (max p.1 (p.2 - a)) (p.2 + a) := law_eq _ fun t => by
  have u := measureReal_union_add_inter (μ := joint F M) (s := {p | t ≤ p.1 ∨ t + a ≤ p.2}) (t := {p | t - a ≤ p.2}) (by measurability)
  have v := rk_sup_add_inf (F t ⊔ M (t + a)) (M (t - a))
  rw [show _ ∪ _ = {p : ℝ × ℝ | t ≤ p.1 ∨ t - a ≤ p.2} by ext; simp only [mem_union, mem_ofPred_eq]; clear u v; grind, joint_or, joint_or, joint_right] at u
  rw [sup_assoc, sup_of_le_right (M.step_le (by linarith))] at v
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, show _ ⁻¹' Ici t = {p : ℝ × ℝ | t ≤ p.1 ∨ t + a ≤ p.2} ∩ {p | t - a ≤ p.2} by ext; simp [le_sub_iff_add_le]]
  simp only [Flag.inf_apply, Flag.sup_apply, shift_apply, sub_neg_eq_add]; linarith

theorem moments {F : GaussianFoundations.Flag A} {J : Measure (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (h : F.law = J.map φ) (m : Measurable φ := by fun_prop) :
    (Integrable φ J ∧ F.mean = ∫ p, φ p ∂J) ∧ Integrable (φ · ^ 2) J ∧ ‖F‖ ^ 2 = ∫ p, φ p ^ 2 ∂J :=
  ⟨⟨(h ▸ F.integrable).comp_measurable m, by rw [mean, h, integral_map m.aemeasurable (by fun_prop)]⟩,
    (h ▸ F.integrable_sq).comp_measurable m, by rw [norm_sq, h, integral_map m.aemeasurable (by fun_prop)]⟩

structure Reflects (g : Map A A) : Prop extends g.IsEmb where
  twice (a) : g (g a) = a

variable {g : Map A A} {g' : Map B B} {f : Map A B} {w : ℝ}

theorem Reflects.embeds (h : Reflects g) : Embeds g := ⟨⟨_, h.scales⟩, h.inf⟩
theorem Reflects.map_map (h : Reflects g) (F : GaussianFoundations.Flag A) : (F.map g).map g = F := by ext; apply h.twice

theorem Reflects.integral_le (h : Reflects g) {F : GaussianFoundations.Flag A} {φ ψ : ℝ × ℝ → ℝ} (i : Integrable φ (joint F (F.map g)))
    (j : Integrable ψ (joint F (F.map g))) (l : ∀ s t, φ (s, t) + φ (t, s) ≤ ψ (s, t) + ψ (t, s)) :
    ∫ p, φ p ∂joint F (F.map g) ≤ ∫ p, ψ p ∂joint F (F.map g) := by
  have e : MeasurePreserving Prod.swap (joint F (F.map g)) (joint F (F.map g)) := ⟨by fun_prop, by rw [← joint_swap, ← h.joint, h.map_map]⟩
  have i' := e.integrable_comp_of_integrable i
  have j' := e.integrable_comp_of_integrable j
  have := integral_mono (i.add i') (j.add j') fun p => l p.1 p.2
  rw [integral_add' i i', integral_add' j j'] at this
  simp only [Function.comp_apply, e.integral_comp MeasurableEquiv.prodComm.measurableEmbedding] at this; linarith

variable [CompleteSpace A] [CompleteSpace B] (F G : GaussianFoundations.Flag A)

theorem joint_add : joint F (F + G) = (joint F G).map fun p => (p.1, p.1 + p.2) := joint_eq_map _ _ (by fun_prop) fun s t => by
  have a := (isQuot_induce (bot_le (a := F s))).map_add (y := F) (z := G) (by simp) (meanOn_add_of_pair (by simp [pair_add_self, Flag.pair_comm G]) s)
  have b : joint (F.map (induce ⊥ (F s))) (G.map (induce ⊥ (F s))) = (joint F G).restrict {p | s ≤ p.1} := joint_eq _ _ fun u v => by
    rw [map_apply, map_apply, ← induce_bot_inf, rk_induce bot_le, inf_right_comm, ← F.antitone.map_sup, ← joint_and, measureReal_restrict_apply (by measurability)]
    simp only [inf_bot_eq, rk_bot, sub_zero]; congr 1; ext; simp [-Ici_prod_Ici, and_right_comm]
  have := congrArg (fun H => rk (H t)) a
  rw [rk_add, b, map_apply, rk_induce bot_le, measureReal_restrict_apply' (by measurability), inter_comm, inf_comm] at this
  exact this.symm.trans (by simp)

variable (g w) in
def T : GaussianFoundations.Flag A := (F ⊔ ((2⁻¹ : ℝ) • (F + F.map g)).shift (-(w / 2))) ⊓ ((2⁻¹ : ℝ) • (F + F.map g)).shift (w / 2)

theorem joint_mid (a : ℝ) : joint F (((2⁻¹ : ℝ) • (F + G)).shift a) = (joint F G).map fun p => (p.1, 2⁻¹ * (p.1 + p.2) + a) := by
  have := joint_comp F (F + G) .id ((Score.add a).comp (.mul (c := 2⁻¹) (by simp)))
  rw [comp_id, joint_add, Measure.map_map (by fun_prop) (by fun_prop)] at this
  rwa [smul_eq _ (by simp), Flag.shift, comp_comp]

theorem law_T (p : 0 ≤ w) : (T g w F).law = (joint F (F.map g)).map fun p => min (max p.1 (2⁻¹ * (p.1 + p.2) - w / 2)) (2⁻¹ * (p.1 + p.2) + w / 2) := by
  have := joint_mid F (F.map g) 0
  simp only [shift_zero, add_zero] at this
  rw [T, law_sup_shift_inf_shift _ _ (by positivity), this, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

theorem map_T (e : Embeds f) (c : ∀ a, f (g a) = g' (f a)) : (T g w F).map f = T g' w (F.map f) := by
  obtain ⟨⟨_, s⟩, i⟩ := e
  rw [T, T, show (F.map f).map g' = (F.map g).map f by ext; simp [c], ← s.map_add fun _ _ => i .., ← Flag.map_smul]
  ext; simp only [map_apply, Flag.inf_apply, Flag.sup_apply, shift_apply, i, s.sup (i ..)]

variable {F} in
theorem T_eq (p : 0 ≤ w) (e : F.map g = F) : T g w F = F := by
  rw [T, e, add_self, Flag.smul_smul _ (by simp) (by simp), inv_mul_cancel₀ two_ne_zero, Flag.one_smul, sup_of_le_left, inf_of_le_left (F.le_shift (by positivity))]
  intro t; simp only [shift_apply]; exact F.step_le (by linarith)

theorem squares (p : 0 ≤ w) (s t : ℝ) : 2 * w * (s - min s (2⁻¹ * (s + t) + w / 2)) + 2 * w * (t - min t (2⁻¹ * (t + s) + w / 2)) ≤
    s ^ 2 - min (max s (2⁻¹ * (s + t) - w / 2)) (2⁻¹ * (s + t) + w / 2) ^ 2 + (t ^ 2 - min (max t (2⁻¹ * (t + s) - w / 2)) (2⁻¹ * (t + s) + w / 2) ^ 2) := by
  wlog l : t ≤ s; · linarith [this p t s (le_of_not_ge l)]
  obtain h | h := le_total s (t + w)
  · rw [max_eq_left, max_eq_left, min_eq_left, min_eq_left] <;> linarith
  · rw [max_eq_left, max_eq_right, min_eq_right, min_eq_left, min_eq_left] <;> linarith [sq_nonneg (s - t - w)]

namespace Reflects
variable (h : Reflects g) (p : 0 ≤ w)
include h p

theorem gentle : Gentle (T g w) where
  mono F G l := by
    have : (2⁻¹ : ℝ) • (F + F.map g) ≤ (2⁻¹ : ℝ) • (G + G.map g) := comp_mono _ (add_le_add l (map_mono g l))
    exact inf_le_inf (sup_le_sup l (comp_mono _ this)) (comp_mono _ this)
  mean F := by
    have ⟨⟨i, e⟩, _⟩ := moments (law_T (g := g) F p)
    rw [e, ← mean_fst F (F.map g)]
    exact (h.integral_le i (integrable_fst ..) (by grind)).antisymm (h.integral_le (integrable_fst ..) i (by grind))
  shift F a := by
    rw [T, T, map_shift, shift_add, add_shift, shift_shift, smul_shift _ (by simp)]
    ext; simp only [Flag.inf_apply, Flag.sup_apply, shift_apply]; ring_nf

theorem map_T_le : (T g w F).map g ≤ (T g w F).shift w := by
  refine (map_mono g inf_le_right).trans ?_
  rw [map_shift, Flag.map_smul, h.map_add, h.map_map, add_comm]
  intro t; simp only [T, Flag.inf_apply, Flag.sup_apply, shift_apply]
  exact le_inf (le_sup_of_le_right (step_le _ (by linarith))) (step_le _ (by linarith))

theorem dist_T_le : w * dist F (T g w F) ≤ ‖F‖ ^ 2 - ‖T g w F‖ ^ 2 := by
  have ⟨_, i, e⟩ := moments (law_T (g := g) F p)
  have ⟨⟨j, a⟩, k, b⟩ := moments (joint_fst F (F.map g)).symm
  have : (F ⊓ T g w F).law = (joint F (F.map g)).map fun p => min p.1 (2⁻¹ * (p.1 + p.2) + w / 2) := by
    rw [T, ← inf_assoc, inf_sup_self, law_inf, joint_mid, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have ⟨⟨l, c⟩, _⟩ := moments this
  have := h.integral_le ((j.sub l).const_mul (2 * w)) (k.sub i) fun s t => by
    simpa only [Pi.sub_apply] using squares p s t
  rw [integral_const_mul, integral_sub' j l, integral_sub' k i] at this
  rw [dist_eq_inf, (h.gentle p).mean, a, b, c, e]; linarith

end Reflects

variable {σ ι : Type*} {g : σ → Map A A} {g' : σ → Map B B} (l : List σ)

def smooth (g : σ → Map A A) (w : ℝ) (l : List σ) (F : GaussianFoundations.Flag A) : GaussianFoundations.Flag A := l.foldr (fun s => T (g s) w) F

@[simp] theorem smooth_nil : smooth g w [] F = F := rfl
@[simp] theorem smooth_cons (s) : smooth g w (s :: l) F = T (g s) w (smooth g w l F) := rfl

theorem map_smooth (e : Embeds f) (c : ∀ s a, f (g s a) = g' s (f a)) : (smooth g w l F).map f = smooth g' w l (F.map f) := by
  induction l <;> simp [map_T _ e (c _), *]

variable {F l} in
theorem smooth_eq (p : 0 ≤ w) (e : ∀ s ∈ l, F.map (g s) = F) : smooth g w l F = F := by
  induction l <;> simp_all [T_eq]

variable {F} in
theorem smooth_in {P : A → Prop} (h : IsLat P) (c : IsClosed {a | P a}) (k : ∀ s a, P a → P (g s a)) (m : F.In P) : (smooth g w l F).In P := by
  induction l with
  | nil => exact m
  | cons s l m =>
    have := (m.add (z := (smooth g w l F).map (g s)) (fun t => k s _ (m t)) h c).smul h 2⁻¹
    exact (m.sup (this.shift _) h).inf (this.shift _) h

variable (h : ∀ s, Reflects (g s)) (p : 0 ≤ w)
include h p

theorem gentle_smooth : Gentle (smooth g w l) := by
  induction l with
  | nil => exact ⟨monotone_id, by simp, by simp⟩
  | cons s l a => have b := (h s).gentle p; exact ⟨b.mono.comp a.mono, by simp [a.mean, b.mean], by simp [a.shift, b.shift]⟩

variable {F} in
theorem lawSupportedIn_smooth {a b : ℝ} (s : F.LawSupportedIn (Icc a b)) : (smooth g w l F).LawSupportedIn (Icc a b) := by
  have e (F : GaussianFoundations.Flag A) : F.LawSupportedIn (Icc a b) ↔ const a ≤ F ∧ F ≤ const b := by
    simp only [lawSupportedIn_Icc_iff, Flag.le_def, const_apply]
    refine and_congr ⟨fun e t => ?_, fun h => by simpa using h a⟩ (forall_congr' fun t => by split_ifs with l <;> simp [l, ← not_le])
    split_ifs with l; exacts [e ▸ F.step_le l, bot_le]
  rw [e] at s ⊢
  rw [← smooth_eq (g := g) (l := l) (F := const a) p (by simp), ← smooth_eq (g := g) (l := l) (F := const b) p (by simp)]
  exact s.imp ((gentle_smooth l h p).mono ·) ((gentle_smooth l h p).mono ·)

variable {l} in
theorem map_smooth_le (c : ∀ s t a, g s (g t a) = g t (g s a)) {s} (m : s ∈ l) : (smooth g w l F).map (g s) ≤ (smooth g w l F).shift w := by
  induction m with
  | head => exact (h s).map_T_le _ p
  | tail t _ ih => rw [smooth_cons, map_T _ (h s).embeds (c s t), ← ((h t).gentle p).shift]; exact ((h t).gentle p).mono ih

theorem sum_dist_le [Fintype ι] [DecidableEq ι] (slot : σ → ι) :
    w * ∑ i, dist (smooth g w l F) (smooth g w (l.filter (slot · ≠ i)) F) ≤ ‖F‖ ^ 2 - ‖smooth g w l F‖ ^ 2 := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have (i : ι) : dist (smooth g w (s :: l) F) (smooth g w ((s :: l).filter (slot · ≠ i)) F) ≤
        (if slot s = i then dist (smooth g w l F) (smooth g w (s :: l) F) else 0) + dist (smooth g w l F) (smooth g w (l.filter (slot · ≠ i)) F) := by
      split_ifs with e
      · simpa [e] using dist_triangle_left ..
      · simpa [e] using ((h s).gentle p).dist_le ..
    grw [Finset.sum_le_sum fun i _ => this i, Finset.sum_add_distrib, Fintype.sum_ite_eq, smooth_cons]
    linarith [(h s).dist_T_le (smooth g w l F) p]

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
