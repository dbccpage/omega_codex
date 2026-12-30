import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.AdditivityLimits

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E' : Stage F} {w g e : Point}
  {τ : ι → Transport.Test H} {A : ℝ} {U Z U' Z' : E.Sub}

open Stage

theorem Stage.fault_sup {u : E.Endo e} (sharp : u.shift = F.deg e) (x : F.Axis) (t g) (Z V : E.Sub) : fault (E.vertex x t) (g + e) (u.push Z ⊔ V) ⊤ ≤
    fault (E.vertex x t) (g + e) V ⊤ + fault (E.vertex x t) g Z ⊤ + fault (E.vertex x t) g (Z ⊓ u.pull V) ⊤ := by
  refine le_of_tendsto_of_tendsto' (tendsto_fault ..) (((tendsto_fault ..).add (tendsto_fault ..)).add (tendsto_fault ..)) fun n => ?_
  simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (E.pos n).le
  let a g (T : Finset (Fin (x.r + 1))) := F.deg (g + T.card • x.i.by t) n
  let S g (N : E.Sub) := Submodule.pi .univ fun T => (N n).1 (a g T)
  let D g := E.koszul x t n (a g)
  let f := LinearMap.piMap fun T => (u.u n).app (a g T) (a (g + e) T)
  have row T : a g T + u.shift n = a (g + e) T := by simp only [a, sharp, F.deg_add]; abel
  have inv g N : (S g N).map (D g) ≤ S g N := Submodule.map_le_iff_le_comap.2 fun v m U _ => by
    rw [Model.block_apply]; exact sum_mem fun T _ => GradedSubmodules.act_mem _ (m T trivial) _ _
  have comm : D (g + e) ∘ₗ f = f ∘ₗ D g := LinearMap.ext fun v => funext fun U => by
    simp only [D, f, LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply, Model.block_apply, map_sum]
    exact Finset.sum_congr rfl fun T _ => ((u.u n).comm (row T) (row U) _ _).symm
  have inf : S g (Z ⊓ u.pull V) = S g Z ⊓ (S _ V).comap f := Submodule.ext fun v =>
    (forall₂_congr fun T _ => and_congr_right' (SetLike.ext_iff.1 ((u.u n).comap_apply (row T) (V n)) (v T))).trans forall₂_and
  have sup : S (g + e) (u.push Z ⊔ V) = (S g Z).map f ⊔ S _ V := le_antisymm (fun v m => by
    choose y p z q e using fun T => Submodule.mem_sup.1 (m T trivial)
    choose w p k using fun T => ((u.u n).map_apply (row T) _).le (p T)
    exact Submodule.mem_sup.2 ⟨y, ⟨w, fun T _ => p T, funext k⟩, z, fun T _ => q T, funext e⟩)
    (sup_le (Submodule.map_le_iff_le_comap.2 fun v m T k => Submodule.mem_sup_left (((u.u n).map_apply (row T) _).ge ⟨_, m T k, rfl⟩)) (Submodule.pi_mono fun _ _ => le_sup_right))
  have l := relLength_mono₂ (le_inf (inf_le_inf_right ((S _ V).comap f) (inv g Z)) (inf_le_left.trans (LinearMap.map_le_range.trans (ker_koszul x t g n).ge))) (le_refl ⊥)
  have r := relLength_mono₂ (le_refl (((S g Z).map (D g)).map f)) (inv (g + e) V)
  rw [relLength_map_left, relLength_eq_sub_inf, excess_eq_sup_bot_sub_bot (.map f _), ← Submodule.map_comp, ← comm, Submodule.map_comp, ← Submodule.map_sup, ← sup] at r
  have s := relLength_map_left f (S g Z) (S _ V)
  rw [excess_eq_sup_bot_sub_bot, relLength_eq_sub_inf _ (.comap _ _), ← sup, ← inf] at s
  rw [← inf] at l
  linarith [(relLength_map_left (D g) (S g (Z ⊓ u.pull V)) ⊥).trans (relLength_eq_sub_inf _ (D g).ker)]

variable [NeZero d]

def Frame.cost (F : Frame ι X H) (w : Point) : ℕ := (F.ruleNearThresholdCost w + 1) * ((F.irregularityLipschitzConstantCost w + 2) * (4 * F.irregularityLipschitzConstantCost w + 13))

theorem Stage.quotientIrregularity_le_add_apart_add_jump (w g) (Z Z' : E.Sub) : quotientIrregularity w g Z' ≤ quotientIrregularity w g Z + F.cost w * apart w g Z Z' + ∑ o ∈ F.wideBox w, jump (g + o) Z' :=
  (irregularity_le_add_apart w g Z Z').trans (by gcongr; exacts [apart_nonneg, le_mul_of_one_le_of_le (by omega) (by nlinarith)])

namespace Frame.Bounds

theorem test_sum {κ : Type} {s : Finset κ} {τ : κ → ι → Transport.Test H} {A : κ → ℝ} (h : ∀ j ∈ s, F.Bounds w (τ j) (A j)) (c : κ → ℝ) (g) (Z : E.Sub) :
    test (∑ j ∈ s, c j • τ j) w g Z = ∑ j ∈ s, c j * test (τ j) w g Z :=
  ((tendsto_finsetSum s fun j m => ((h j m).tendsto g Z).const_mul (c j)).congr (by simp)).limUnder_eq

variable (h : F.Bounds w τ A)
include h

theorem cost_ruleNearThreshold_mul_le {c s : ℝ} (l : c ≤ (F.irregularityLipschitzConstantCost w + 2) * (4 * F.irregularityLipschitzConstantCost w + 13)) (z : 0 ≤ s) : F.ruleNearThresholdCost w * A * (c * s) ≤ F.cost w * A * s := by
  have := h.nonneg
  calc _ ≤ (F.ruleNearThresholdCost w : ℝ) * A * ((F.irregularityLipschitzConstantCost w + 2) * (4 * F.irregularityLipschitzConstantCost w + 13) * s) := by gcongr
    _ ≤ (F.ruleNearThresholdCost w + 1) * A * ((F.irregularityLipschitzConstantCost w + 2) * (4 * F.irregularityLipschitzConstantCost w + 13) * s) := by gcongr; simp
    _ = _ := by rw [cost]; push_cast; ring

theorem near_le (g) (Z Z' : E.Sub) : |test τ w g Z - test τ w g Z'| ≤ F.ruleNearThresholdCost w * A * ((2 * F.irregularityLipschitzConstantCost w + 5) * (quotientIrregularity w g Z + quotientIrregularity w g Z' + apart w g Z Z')) := by
  have key (Z Z' : E.Sub) : |test τ w g (Z ⊔ Z') - test τ w g Z| ≤ F.ruleNearThresholdCost w * A * (3 * quotientIrregularity w g Z + 2 * quotientIrregularity w g Z' + (F.irregularityLipschitzConstantCost w + 5 / 2) * apart w g Z Z') := by
    refine (h.pair g le_sup_left).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) h.nonneg))
    have a : apart w g Z (Z ⊔ Z') ≤ apart w g Z Z' := Finset.sum_le_sum fun o _ => by
      rw [principal_sup, sup_comm]; exact add_le_add (excess_mono₂ le_rfl le_sup_left _) (excess_sup_self₂ ..).le
    have b := (Finset.sum_le_sum fun o _ => jump_sup (g + o) Z Z').trans (Finset.sum_add_distrib.trans_le (add_le_add (sum_jump_le_defect (w := w)) sum_jump_le_defect))
    linarith [irregularity_le_add_apart w g Z (Z ⊔ Z'), mul_le_mul_of_nonneg_left a (F.irregularityLipschitzConstantCost w).cast_nonneg, apart_nonneg.trans a, quotientIrregularity_nonneg (w := w) (g := g) (Z := Z')]
  have a := abs_le.1 (key Z Z')
  have b := abs_le.1 (key Z' Z)
  rw [sup_comm, Stage.apart_comm] at b
  have := mul_nonneg (mul_nonneg (mul_nonneg (F.ruleNearThresholdCost w).cast_nonneg h.nonneg) (F.irregularityLipschitzConstantCost w).cast_nonneg)
    (add_nonneg (quotientIrregularity_nonneg (w := w) (g := g) (Z := Z)) (quotientIrregularity_nonneg (w := w) (g := g) (Z := Z')))
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem near (g) (Z Z' : E.Sub) : |test τ w g Z - test τ w g Z'| ≤ F.cost w * A * (quotientIrregularity w g Z + quotientIrregularity w g Z' + apart w g Z Z') :=
  (h.near_le g Z Z').trans (h.cost_ruleNearThreshold_mul_le (by nlinarith [(F.irregularityLipschitzConstantCost w).cast_nonneg (α := ℝ)]) (add_nonneg (add_nonneg quotientIrregularity_nonneg quotientIrregularity_nonneg) apart_nonneg))

theorem long (R : ℕ) {V U Z : ℕ → E.Sub} {c e : ℕ → Point} {u : ∀ j, E.Endo (e j)} (mono : Monotone V)
    (maps : ∀ j < R, c j + e j = g ∧ (u j).shift = F.deg (e j) ∧ U j ≤ Z j ∧ (u j).push (U j) ≤ V j ∧ (u j).push (Z j) ⊔ V j = V (j + 1)) :
    |test τ w g (V R) - test τ w g (V 0) - ∑ j ∈ .range R, (test τ w (c j) (Z j) - test τ w (c j) (U j))| ≤ F.cost w * A * (quotientIrregularity w g (V 0) +
      ∑ j ∈ .range R, (quotientIrregularity w (c j) (U j) + quotientIrregularity w (c j) (Z j) + apart w (c j) (U j) (Z j ⊓ (u j).pull (V j)) + ∑ o ∈ F.wideBox w, jump (g + o) (V (j + 1)))) := by
  let r j := quotientIrregularity w (c j) (U j) + quotientIrregularity w (c j) (Z j) + apart w (c j) (U j) (Z j ⊓ (u j).pull (V j))
  let J j := ∑ o ∈ F.wideBox w, jump (g + o) (V j)
  have z g (Z : E.Sub) : 0 ≤ ∑ o ∈ F.wideBox w, jump (g + o) Z := Finset.sum_nonneg fun _ _ => jump_nonneg ..
  have L := (F.irregularityLipschitzConstantCost w).cast_nonneg (α := ℝ)
  have key m (l : m ≤ R) : quotientIrregularity w g (V m) + ∑ j ∈ .range m, (r j + J j) ≤ quotientIrregularity w g (V 0) + (F.irregularityLipschitzConstantCost w + 2) * ∑ j ∈ .range m, (r j + J (j + 1)) := by
    induction m with
    | zero => simp
    | succ j ih =>
      obtain ⟨sum, sharp, -, -, top⟩ := maps j l
      have a := Finset.sum_le_sum fun o (_ : o ∈ F.box w) => Finset.sum_le_sum (s := {j | w (F.axis j).i ≠ 0}) fun i _ =>
        fault_sup sharp (F.axis i) (w (F.axis i).i) (c j + o) (Z j) (V j)
      simp only [add_right_comm (c j) _ (e j), sum, top, Finset.sum_add_distrib] at a
      have b := irregularity_le_add_apart w (c j) (U j) (Z j ⊓ (u j).pull (V j))
      have p := mul_nonneg L (add_nonneg (add_nonneg (quotientIrregularity_nonneg (w := w) (g := c j) (Z := U j)) (quotientIrregularity_nonneg (w := w) (g := c j) (Z := Z j))) (z g (V (j + 1))))
      replace ih := ih (by omega)
      simp only [Finset.sum_range_succ, quotientIrregularity, r, J] at b p ih ⊢
      linarith [z (c j) (Z j), z g (V (j + 1)), apart_nonneg (w := w) (g := c j) (Z := U j) (Z' := Z j ⊓ (u j).pull (V j))]
  refine (h.chain R mono maps).trans (le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) h.nonneg)) (h.cost_ruleNearThreshold_mul_le (c := F.irregularityLipschitzConstantCost w + 2) (by nlinarith)
    (add_nonneg quotientIrregularity_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg quotientIrregularity_nonneg quotientIrregularity_nonneg) apart_nonneg) (z ..)))))
  linarith [key R le_rfl, mul_nonneg L (quotientIrregularity_nonneg (w := w) (g := g) (Z := V 0))]

set_option maxHeartbeats 400000 in
theorem map (u : E.Endo e) (pos : ∀ i, 0 < g i) (tame : ∀ o ∈ F.wideBox w, U.IsTame (g + o) ∧ Z.IsTame (g + o) ∧ U'.IsTame (g + e + o) ∧ Z'.IsTame (g + e + o)) :
    |test τ w (g + e) Z' - test τ w (g + e) U' - (test τ w g Z - test τ w g U)| ≤ F.cost w * A * (quotientIrregularity w g U + quotientIrregularity w g Z + quotientIrregularity w (g + e) U' + quotientIrregularity w (g + e) Z' +
      apart w g U (Z ⊓ u.pull U') + apart w (g + e) Z' (u.push Z ⊔ U')) := by
  have p := Point.Pos.add pos
  have a := irregularity_le_add_apart w g U (Z ⊓ u.pull U')
  have b := irregularity_le_add_apart w (g + e) Z' (u.push Z ⊔ U')
  simp only [add_right_comm g e] at tame b
  rw [Finset.sum_eq_zero fun o m => ((tame o m).2.1.inf ((tame o m).2.2.1.pull u (p o)) (p o)).jump] at a
  rw [Finset.sum_eq_zero fun o m => (((tame o m).2.1.push u (p o)).sup (tame o m).2.2.1 ((p o).add e)).jump] at b
  have z : 0 ≤ quotientIrregularity w g U ∧ 0 ≤ quotientIrregularity w g Z ∧ 0 ≤ quotientIrregularity w (g + e) U' ∧ 0 ≤ quotientIrregularity w (g + e) Z' ∧ 0 ≤ apart w g U (Z ⊓ u.pull U') ∧ 0 ≤ apart w (g + e) Z' (u.push Z ⊔ U') := by
    simp only [quotientIrregularity_nonneg, apart_nonneg, and_self]
  have L := (F.irregularityLipschitzConstantCost w).cast_nonneg (α := ℝ)
  have c := mul_nonneg (F.ruleNearThresholdCost w).cast_nonneg h.nonneg
  obtain ⟨z₁, z₂, z₃, z₄, z₅, z₆⟩ := z
  refine le_trans ?_ (h.cost_ruleNearThreshold_mul_le le_rfl (by linarith))
  have := mul_nonneg L z₁; have := mul_nonneg L z₂; have := mul_nonneg L z₃; have := mul_nonneg L z₄; have := mul_nonneg L z₅; have := mul_nonneg L z₆
  let s := (F.irregularityLipschitzConstantCost w + 2) * (quotientIrregularity w g U + quotientIrregularity w g Z + quotientIrregularity w (g + e) U' + quotientIrregularity w (g + e) Z' + apart w g U (Z ⊓ u.pull U') + apart w (g + e) Z' (u.push Z ⊔ U'))
  have i := abs_le.1 ((h.iso u g Z U').trans (mul_le_mul_of_nonneg_left (c := s) (by simp only [s]; linarith) (by linarith)))
  have j := abs_le.1 ((h.near_le g U (Z ⊓ u.pull U')).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (c := s) (by simp only [s]; linarith) (by positivity)) c))
  have k := abs_le.1 ((h.near_le (g + e) Z' (u.push Z ⊔ U')).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (c := s) (by simp only [s]; linarith) (by positivity)) c))
  simp only [s] at i j k
  exact abs_le.2 ⟨by linarith only [i.1, j.1, k.1], by linarith only [i.2, j.2, k.2]⟩

end Frame.Bounds

end FormsAsCovers.Summit.Products.Lat
