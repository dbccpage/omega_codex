import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.BigFibreRegularity

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Filter Topology Finset Stage Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W}
  {g o t w : Point} {N N' : ℕ → W.Sub} {I J : Point → W.Part} {Y Z V : W.Sub} {q : ℕ} {e A : ℝ} {τ : ι → Transport.Test H}

theorem Under.bound {f u v : ℕ → ℝ} {c x y : ℝ} (h : Under f c) (a : Tendsto u (hyperfilter ℕ) (𝓝 x)) (b : Tendsto v (hyperfilter ℕ) (𝓝 y)) (l : ∀ k, u k ≤ v k + f k) :
    x ≤ y + c := sub_le_iff_le_add'.1 ((h.mono (fun k => sub_le_iff_le_add'.2 (l k)) le_rfl).le (a.sub b))

theorem Under.bound_mul {f u v : ℕ → ℝ} {c x y C : ℝ} (h : Under f c) (z : 0 ≤ C) (a : Tendsto u (hyperfilter ℕ) (𝓝 x)) (b : Tendsto v (hyperfilter ℕ) (𝓝 y))
    (l : ∀ k, u k ≤ C * (v k + f k)) : x ≤ C * (y + c) := mul_add C y c ▸ (h.mul z).bound a (b.const_mul C) fun k => (l k).trans_eq (mul_add ..)

namespace Product

theorem fault_mod (x : F.Axis) (θ g) (Y Z : W.Sub) : letI f N := fault (W.vertex x θ) g N ⊤; f Y + f Z ≤ f (Y ⊓ Z) + f (Y ⊔ Z) := by
  refine le_of_tendsto_of_tendsto' ((tendsto_fault ..).add (tendsto_fault ..)) ((tendsto_fault ..).add (tendsto_fault ..)) fun n => ?_
  simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (W.pos n).le
  let S (N : W.Sub) := Submodule.pi .univ fun T : Finset (Fin (x.r + 1)) => (N n).1 (F.deg (g + T.card • x.i.by θ) n)
  have inf : S (Y ⊓ Z) = S Y ⊓ S Z := le_antisymm (fun _ m => ⟨fun T k => (m T k).1, fun T k => (m T k).2⟩) fun _ m T k => ⟨m.1 T k, m.2 T k⟩
  have sup : S (Y ⊔ Z) = S Y ⊔ S Z := le_antisymm (fun v m => by
    choose a q b r e using fun T => Submodule.mem_sup.1 (m T trivial)
    exact Submodule.mem_sup.2 ⟨a, fun T _ => q T, b, fun T _ => r T, funext e⟩)
    (sup_le (Submodule.pi_mono fun _ _ => le_sup_left) (Submodule.pi_mono fun _ _ => le_sup_right))
  generalize W.koszul x θ n _ = D
  have a := (excess_eq_sup_bot_sub_bot ..).symm.trans (relLength_eq_sub_inf (S Y) (S Z))
  have b := (excess_eq_sup_bot_sub_bot ..).symm.trans (relLength_eq_sub_inf ((S Y).map D) ((S Z).map D))
  have c := relLength_mono₂ (Submodule.map_inf_le D (p := S Y) (q := S Z)) (le_refl ⊥)
  rw [← inf, ← sup] at a; rw [← Submodule.map_sup, ← sup] at b; rw [← inf] at c
  linarith

structure ConvergesAtTwists (g : Point) (N : ℕ → W.Sub) (I : Point → W.Part) : Prop where
  pos : g.Pos
  tame (k : ℕ) (o : Point) : (N k).IsTame (g + o)
  isDef {o : Point} : o .slow = 0 → W.plain.Def (g + o) (I o)
  tends {o : Point} : o .slow = 0 → ∀ s, Tends (g + (o + Dir.slow.by s)) N (I o)

theorem trend {I} (h : 𝒟.Def g I) (fine : 𝒟.IsFine) : ConvergesAtTwists g (approx g I) (𝒟.span · I) :=
  have a := approx_spec (fine.plain h)
  ⟨h.has.pos, a.tame, fun z => fine.plain (h.span fine z), fun {o} _ s => by rw [add_comm o, ← add_assoc]; exact a.tends_span h fine s o⟩

namespace ConvergesAtTwists

theorem part (h : ConvergesAtTwists g N I) (z : o .slow = 0) (s) : (I o).IsTame (g + (o + Dir.slow.by s)) := add_assoc g o _ ▸ ((h.isDef z).add _).tame

theorem sup (h : ConvergesAtTwists g N I) (k : ConvergesAtTwists g N' J) : ConvergesAtTwists g (fun j => N j ⊔ N' j) fun o => I o ⊔ J o :=
  ⟨h.pos, fun j o => (h.tame j o).sup (k.tame j o) (h.pos.add o), fun z => (h.isDef z).sup (k.isDef z), fun z s => (h.tends z s).sup (k.tends z s)⟩

theorem inf (h : ConvergesAtTwists g N I) (k : ConvergesAtTwists g N' J) : ConvergesAtTwists g (fun j => N j ⊓ N' j) fun o => I o ⊓ J o :=
  ⟨h.pos, fun j o => (h.tame j o).inf (k.tame j o) (h.pos.add o), fun z => (h.isDef z).inf (k.isDef z), fun z s => (h.tends z s).inf (k.tends z s)⟩

theorem push (h : ConvergesAtTwists g N I) (u : W.Endo t) (flat : t .slow = 0) : ConvergesAtTwists (g + t) (fun j => u.push (N j)) fun o => u.map (I o) := by
  refine ⟨h.pos.add t, fun j o => ?_, fun z => ?_, fun z s => ?_⟩ <;> rw [add_right_comm]
  exacts [(h.tame j o).push u (h.pos.add o), (h.isDef z).plain_map u flat, (h.tends z s).map (h.tame · _) (h.part z s) (h.pos.add _) u]

theorem pull (h : ConvergesAtTwists (g + t) N I) (pos : g.Pos) (u : W.Endo t) (flat : t .slow = 0) : ConvergesAtTwists g (fun j => u.pull (N j)) fun o => u.comap (I o) :=
  have tame j o : (N j).IsTame (g + o + t) := add_right_comm g t o ▸ h.tame j o
  ⟨pos, fun j o => (tame j o).pull u (pos.add o), fun {o} z => plain_comap (add_right_comm g t o ▸ h.isDef z) (pos.add o) u flat, fun {o} z s =>
    have r := add_right_comm g t (o + Dir.slow.by s)
    Tends.comap (r ▸ h.tends z s) (tame · _) (r ▸ h.part z s) (pos.add _) u⟩

end ConvergesAtTwists

variable [NeZero d]

def far (w g : Point) (Y Z : W.Sub) : ℝ := (F.cost w + 1) * apart w g Y Z

theorem apart_le_far (w g) (Y Z : W.Sub) : apart w g Y Z ≤ far w g Y Z := le_mul_of_one_le_left apart_nonneg (by simp)

theorem far_comm (w g) (Y Z : W.Sub) : far w g Y Z = far w g Z Y := by rw [far, apart_comm, far]

theorem defect_le_add_far (h : ∀ o, Z.IsTame (g + o)) (w Y) : quotientIrregularity w g Z ≤ quotientIrregularity w g Y + far w g Y Z := by
  have := quotientIrregularity_le_add_apart_add_jump w g Y Z
  simp only [fun o => (h o).jump, sum_const_zero] at this
  rw [far]; linarith [apart_nonneg (w := w) (g := g) (Z := Y) (Z' := Z)]

theorem defect_eq_sum_fault_of_isTame (h : ∀ o, Z.IsTame (g + o)) (w) : quotientIrregularity w g Z = ∑ o ∈ F.box w, ∑ j with w (F.axis j).i ≠ 0, fault (W.vertex (F.axis j) (w (F.axis j).i)) (g + o) Z ⊤ := by
  simp only [quotientIrregularity, fun o => (h o).jump, sum_const_zero, zero_add]

theorem far_le (w g) (Y Z : W.Sub) : far w g Y Z ≤ (F.cost w + 1) * ∑ o ∈ F.wideBox w, 2 * exc (g + o) (⊤ : W.Part) ⊥ :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => (add_le_add (excess_mono₂ le_top bot_le _) (excess_mono₂ le_top bot_le _)).trans_eq (two_mul _).symm) (by positivity)

theorem cost_errorConstant_mul_nonneg (b : F.Bounds w τ A) : 0 ≤ F.cost w * A := mul_nonneg (F.cost w).cast_nonneg b.nonneg

namespace ConvergesAtTwists

variable (h : ConvergesAtTwists g N I)
include h

theorem flaws (w) : Tendsto (fun k => quotientIrregularity w g (N k)) (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) fun k => quotientIrregularity w g (N k))) :=
  tendsto_limUnder_of_abs (.of_forall fun k => (abs_of_nonneg quotientIrregularity_nonneg).trans_le ((defect_le_add_far (h.tame k) w ⊥).trans (add_le_add le_rfl (far_le ..))))

theorem tendsto_test_limUnder (b : F.Bounds w τ A) : Tendsto (fun k => test τ w g (N k)) (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) fun k => test τ w g (N k))) :=
  tendsto_limUnder_of_abs (((h.flaws w).eventually_le_const (lt_add_one _)).mono fun k l => le_of_eq_of_le (by rw [b.test_bot, sub_zero])
    ((b.near g (N k) ⊥).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add l le_rfl) ((apart_le_far ..).trans (far_le ..))) (cost_errorConstant_mul_nonneg b))))

theorem under (k : ConvergesAtTwists g N' J) (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) (one : 1 ≤ g .slow) (near : OnGrid q fun o => gap (g + o) (I o) (J o) ≤ e) :
    Under (fun j => far (grid q 1 1 1) g (N j) (N' j)) (F.gridErrorConstant q * e) := by
  refine ((Under.sum (s := F.wideBox (grid q 1 1 1)) (f := fun o j => gap (g + o) ↓(N j) ↓(N' j)) (c := fun _ => 2 * e) fun o m => ?_).mul (c' := F.cost (grid q 1 1 1) + 1)
    (by positivity)).mono (fun _ => le_rfl) (le_of_eq (by rw [sum_const, nsmul_eq_mul, Frame.gridErrorConstant]; ring))
  obtain ⟨a, la, b, lb, s, ls, rfl⟩ := mem_box m
  have z := grid_flat q a b
  rw [show grid q a (b * 1) s = grid q a b 0 + Dir.slow.by (s / q) by simp [grid]]
  refine ((h.tends z _).under (k.tends z _)).mono (fun _ => le_rfl) ?_
  rw [← add_assoc, Steps.gap_slow (h.isDef z) (k.isDef z)]
  exact (Steps.ratio_le (le_add_right ((tick_le (by omega)).trans one)) (gap_nonneg ..)).trans (by linarith [near a (by omega) b (by omega)])

theorem irregularity_supermodular (k : ConvergesAtTwists g N' J) (w j) : quotientIrregularity w g (N j) + quotientIrregularity w g (N' j) ≤ quotientIrregularity w g (N j ⊓ N' j) + quotientIrregularity w g (N j ⊔ N' j) := by
  simp only [defect_eq_sum_fault_of_isTame (h.tame j), defect_eq_sum_fault_of_isTame (k.tame j), defect_eq_sum_fault_of_isTame ((h.inf k).tame j), defect_eq_sum_fault_of_isTame ((h.sup k).tame j), ← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => fault_mod ..

theorem irregularity_push_sup_le {u : W.Endo t} (k : ConvergesAtTwists (g + t) N' J) (sharp : u.shift = F.deg t) (flat : t .slow = 0) (w j) :
    quotientIrregularity w (g + t) (u.push (N j) ⊔ N' j) ≤ quotientIrregularity w (g + t) (N' j) + quotientIrregularity w g (N j) + quotientIrregularity w g (N j ⊓ u.pull (N' j)) := by
  simp only [defect_eq_sum_fault_of_isTame (h.tame j), defect_eq_sum_fault_of_isTame (k.tame j), defect_eq_sum_fault_of_isTame ((h.inf (k.pull h.pos u flat)).tame j), defect_eq_sum_fault_of_isTame (((h.push u flat).sup k).tame j), ← sum_add_distrib]
  exact sum_le_sum fun o _ => sum_le_sum fun _ _ => by rw [add_right_comm g]; exact fault_sup sharp ..

end ConvergesAtTwists

end Product

end FormsAsCovers.Summit.Products.Lat
