import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.NarrowInterval.SumInPower

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Narrow
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage Products.Lat.Product
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {w g o : Point} {τ : ι → Transport.Test H} {A δ η : ℝ}
  {V : W.Sub}

section
variable {κ : Type} [Fintype κ] [Nonempty κ] [DecidableEq κ] {Y : X.Over} (M : Y.Mod H) (a : ℕ → Deg H) (ρ : κ → ℕ)

def pick (i : ℕ) : (∀ T, M.obj (a (ρ T))) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj (a i) :=
  .pi fun T => (M.act _ _ (if ρ T = i then 1 else 0)).hom ∘ₗ .proj (φ := fun T => M.obj (a (ρ T))) T

theorem pick_apply (i v T) : pick M a ρ i v T = M.act _ (a i) (if ρ T = i then 1 else 0) (v T) := rfl

variable {M a ρ} {Z : GradedSubmodules M}

theorem eq_zero_of_pick {v} (h : ∀ i, pick M a ρ i v = 0) : v = 0 := funext fun T => by simpa [pick_apply] using congrFun (h (ρ T)) T

theorem pick_mem {v} (h : v ∈ Submodule.pi .univ fun T => Z.1 (a (ρ T))) (i) : pick M a ρ i v ∈ (part Z {T | ρ T = i}).1 (a i) :=
  mem_part.2 fun T => ⟨GradedSubmodules.act_mem Z (h T trivial) .., by simp +contextual [pick_apply]⟩

theorem exists_pick {i} {v : κ → M.obj (a i)} (h : v ∈ (part Z {T | ρ T = i}).1 (a i)) :
    ∃ u ∈ Submodule.pi .univ fun T => Z.1 (a (ρ T)), pick M a ρ i u = v ∧ ∀ j ≠ i, pick M a ρ j u = 0 := by
  have k T (n : ρ T ≠ i) : v T = 0 := (mem_part.1 h T).2 (by simpa)
  refine ⟨fun T => M.act _ _ 1 (v T), fun T _ => GradedSubmodules.act_mem Z (mem_part.1 h T).1 .., ?_, fun j n => ?_⟩ <;> ext T <;> rw [pick_apply] <;> specialize k T <;>
    generalize ρ T = l at k <;> obtain rfl | e := eq_or_ne l i
  exacts [by simp, by simp [k e], by simp [n.symm], by simp [k e]]

theorem map_pick (i) : (Submodule.pi .univ fun T => Z.1 (a (ρ T))).map (pick M a ρ i) = (part Z {T | ρ T = i}).1 (a i) :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m => pick_mem m i) fun _ m => (exists_pick m).imp fun _ h => ⟨h.1, h.2.1⟩

variable {x : κ → κ → Y.all.Alg H} (h : ∀ U T, ρ U ≠ ρ T + 1 → x U T = 0)
include h

theorem pick_zero (v) : pick M a ρ 0 (Model.block M (a <| ρ ·) (a <| ρ ·) x v) = 0 := funext fun U => by
  rw [pick_apply]; split_ifs with e
  exacts [by simp [Model.block_apply, fun T => h U T (by omega)], by simp]

theorem pick_succ (i v) : pick M a ρ (i + 1) (Model.block M (a <| ρ ·) (a <| ρ ·) x v) = Model.block M (fun _ => a i) (fun _ => a (i + 1)) x (pick M a ρ i v) := by
  ext U; simp only [pick_apply, Model.block_apply, map_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases e : ρ U = ρ T + 1; swap; simp [h U T e]
  generalize v T = u; revert u; rw [e]; generalize ρ T = j
  obtain rfl | n := eq_or_ne j i; exacts [by simp, by simp [n]]

theorem gap_pick [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (i) : letI D := Model.block M (a <| ρ ·) (a <| ρ ·) x; letI S := Submodule.pi .univ fun T => Z.1 (a (ρ T))
    letI B := (S.map D).map (pick M a ρ i); letI C := (part Z {T | ρ T = i}).1 (a i) ⊓ (Model.block M (fun _ => a i) (fun _ => a (i + 1)) x).ker
    D.ker = D.range → xs B C + xs C B ≤ xs S ⊥ - 2 * xs (S.map D) ⊥ := fun e => by
  have zero := pick_zero (M := M) (a := a) h; have succ := pick_succ (M := M) (a := a) h
  set S := Submodule.pi .univ fun T => Z.1 (a (ρ T))
  have l : S.map (Model.block M (a <| ρ ·) (a <| ρ ·) x) ≤ S := Submodule.map_le_iff_le_comap.2 fun v m U _ => by
    rw [Model.block_apply]; exact sum_mem fun T _ => GradedSubmodules.act_mem _ (m T trivial) _ _
  generalize Model.block M (a <| ρ ·) (a <| ρ ·) x = D at *
  replace l := le_inf l (e ▸ LinearMap.map_le_range : _ ≤ D.ker)
  have : (part Z {T | ρ T = i}).1 (a i) ⊓ (Model.block M (fun _ => a i) (fun _ => a (i + 1)) x).ker = (S ⊓ D.ker).map (pick M a ρ i) := by
    refine le_antisymm (fun v ⟨m, k⟩ => ?_) (Submodule.map_le_iff_le_comap.2 fun v m => ⟨pick_mem m.1 i, (succ i v).symm.trans ((congrArg _ m.2).trans (map_zero _))⟩)
    obtain ⟨u, mem, rfl, rest⟩ := exists_pick m
    refine ⟨u, ⟨mem, eq_zero_of_pick fun | 0 => zero _ | j + 1 => (succ ..).trans ?_⟩, rfl⟩
    obtain rfl | n := eq_or_ne j i; exacts [k, by rw [rest j n, map_zero]]
  rw [this]
  linarith [relLength_eq_zero_of_le (Submodule.map_mono (f := pick M a ρ i) l), (relLength_map_le₂ (pick M a ρ i) ..).trans (relLength_of_le₂ l).le, (relLength_map_left D S ⊥).trans (relLength_eq_sub_inf S D.ker)]

end

variable (y : F.Axis) (θ : ℚ≥0)

variable (W) in
def diff : (cube W (Finset (Fin (y.r + 1)))).Endo (y.i.by θ) :=
  ⟨_, F.near_deg _, fun n => .matrix fun U T => .central _ _ (Koszul.coef (fun j => (W.Y n).all.cen (F.deg (y.i.by θ) n) ((W.vertex y θ j).1 n)) U T)⟩

abbrev chains (V : W.Sub) (i : ℕ) := slots V {T : Finset (Fin (y.r + 1)) | #T = i}

abbrev cycles (V : W.Sub) (i : ℕ) := chains y V i ⊓ (diff W y θ).pull ⊥

def images (V : W.Sub) : ℕ → (cube W (Finset (Fin (y.r + 1)))).Sub
  | 0 => ⊥
  | i + 1 => (diff W y θ).push (chains y V i)

theorem gap_images (g) (V : W.Sub) (i : ℕ) : gap (g + i • y.i.by θ) (principal (images y θ V i)) (principal (cycles y θ V i)) ≤ fault (W.vertex y θ) g V ⊤ := by
  refine le_of_tendsto_of_tendsto' ((tendsto_excess₂ ..).add (tendsto_excess₂ ..)) (tendsto_fault ..) fun n => ?_
  simp only [exactnessDefectAt_eq, term_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (W.pos n).le
  let a (i : ℕ) := F.deg (g + i • y.i.by θ) n
  have row i : a i + F.deg (y.i.by θ) n = a (i + 1) := by simp only [a, ← F.deg_add, succ_nsmul, add_assoc]
  have h U T (e : #U ≠ #T + 1) : (Koszul.coef (fun j => (W.Y n).all.cen (F.deg (y.i.by θ) n) ((W.vertex y θ j).1 n)) U T).1 = 0 :=
    congrArg Subtype.val (a₂ := (0 : Subring.center _)) (sum_eq_zero fun j m => ite_eq_right fun k : U.erase j = T => e (k ▸ (card_erase_add_one m).symm))
  refine le_of_eq_of_le (congrArg₂ (fun B C => xs B C + xs C B) ?_ ?_) (gap_pick (a := a) (Z := V n) h i (ker_koszul y θ g n))
  · cases i with
    | zero => exact (eq_bot_iff.2 (by rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩; exact pick_zero h v)).symm
    | succ i =>
      refine (((diff W y θ).u n).map_apply (row i) _).trans ((congrArg _ (map_pick (a := a) (Z := V n) i).symm).trans ?_)
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      exact congrArg (Submodule.map · _) (LinearMap.ext fun v => (pick_succ (a := a) h i v).symm)
  · exact congrArg ((chains y V i n).1 (a i) ⊓ ·) (((diff W y θ).u n).comap_apply (row i) ⊥)

structure IsExact (w g : Point) (V : W.Sub) (δ : ℝ) : Prop where
  pos : g.Pos
  tame (o : Point) : V.IsTame (g + o)
  exactnessDefectLe : ∀ i ≤ y.r + 1, quotientIrregularity w (g + i • y.i.by θ) V ≤ δ
  fault : ∑ o ∈ F.wideBox w, fault (W.vertex y θ) (g + o) V ⊤ ≤ δ

theorem card_chains (k i : ℕ) : #{T : Finset (Fin k) | #T = i} = k.choose i := by simp

theorem abs_test_push_add_sub_le {e} {u : W.Endo e} {B Z : W.Sub} {C n : ℝ} (sharp : u.shift = F.deg e) (pos : g.Pos) (tame : ∀ o, Z.IsTame (g + o)) (b : quotientIrregularity w g B ≤ C * δ) (k : quotientIrregularity w g Z ≤ n * δ)
    (ap : apart w g B (Z ⊓ u.pull ⊥) ≤ δ) : quotientIrregularity w (g + e) (u.push Z) ≤ (C + F.cost w + n) * δ ∧ ∀ ⦃τ A⦄, F.Bounds w τ A →
      |test τ w (g + e) (u.push Z) + test τ w g B - test τ w g Z| ≤ (F.ruleNearThresholdCost w * (6 * (C + F.cost w + n)) + F.cost w * (2 * C + F.cost w + 1)) * (A * δ) := by
  have z := quotientIrregularity_le_add_apart_add_jump w g B (Z ⊓ u.pull ⊥)
  rw [sum_eq_zero fun o _ => ((tame o).inf (.pull (.bot ((pos.add o).add _)) u (pos.add o)) (pos.add o)).jump, add_zero] at z
  replace z := z.trans (add_le_add b (mul_le_mul_of_nonneg_left ap (Nat.cast_nonneg _)))
  have next : quotientIrregularity w (g + e) (u.push Z) ≤ quotientIrregularity w (g + e) (⊥ : W.Sub) + quotientIrregularity w g Z + quotientIrregularity w g (Z ⊓ u.pull ⊥) := by
    have le g (Z : W.Sub) : _ ≤ quotientIrregularity w g Z := le_add_of_nonneg_left (sum_nonneg fun _ _ => jump_nonneg ..)
    refine (defect_eq_sum_fault_of_isTame (fun o => add_right_comm g o e ▸ (tame o).push u (pos.add o)) w).trans_le (le_trans ?_ (add_le_add_three (le ..) (le ..) (le ..)))
    simp only [← sum_add_distrib]
    refine sum_le_sum fun o _ => sum_le_sum fun j _ => ?_
    rw [add_right_comm g, ← sup_bot_eq (u.push Z)]; exact fault_sup sharp ..
  have zero := irregularity_bot_eq_zero (W := W) (pos.add e) w
  refine ⟨by linarith only [next, zero, k, z], fun τ A t => ?_⟩
  have := t.nonneg
  have s₁ := (t.iso u g Z ⊥).trans (mul_le_mul_of_nonneg_left (show _ ≤ 2 * (C + F.cost w + n) * δ by rw [sup_bot_eq]; linarith only [next, zero, k, z]) (by positivity))
  have s₂ := (t.near g B (Z ⊓ u.pull ⊥)).trans (mul_le_mul_of_nonneg_left (add_le_add_three b z ap) (by positivity))
  simp only [sup_bot_eq, t.test_bot] at s₁
  rw [abs_le] at s₁ s₂ ⊢; constructor <;> linarith only [s₁, s₂]

variable {y θ} in
theorem IsExact.step (h : IsExact y θ w g V δ) (i : ℕ) {C : ℝ} : letI r (i : ℕ) := g + i • y.i.by θ; letI n : ℝ := (y.r + 1).choose i; letI C' := C + F.cost w + n
    Stage.quotientIrregularity w (r i) (images y θ V i) ≤ C * δ → Stage.quotientIrregularity w (r (i + 1)) (images y θ V (i + 1)) ≤ C' * δ ∧ ∀ ⦃τ A⦄, F.Bounds w τ A →
      |test τ w (r (i + 1)) (images y θ V (i + 1)) + test τ w (r i) (images y θ V i) - n * test τ w (r i) V| ≤
        (F.ruleNearThresholdCost w * (6 * C' + n ^ 2) + F.cost w * (2 * C + F.cost w + 1)) * (A * δ) := fun b => by
  beta_reduce at b ⊢; rw [succ_nsmul, ← add_assoc]
  have pos := h.pos.add (i • y.i.by θ)
  have tame (i : ℕ) o : V.IsTame (g + i • y.i.by θ + o) := add_assoc g .. ▸ h.tame _
  have v : (y.r + 1).choose i * Stage.quotientIrregularity w (g + i • y.i.by θ) V ≤ (y.r + 1).choose i * δ := by
    obtain l | l := le_or_gt i (y.r + 1); exacts [by grw [h.exactnessDefectLe i l], by simp [Nat.choose_eq_zero_of_lt l]]
  have k : Stage.quotientIrregularity w (g + i • y.i.by θ) (chains y V i) ≤ (y.r + 1).choose i * δ := (defect_slots_le_card_mul (tame i) w _).trans (by rw [card_chains]; exact v)
  have ap : apart w (g + i • y.i.by θ) (images y θ V i) (cycles y θ V i) ≤ δ := h.fault.trans' (sum_le_sum fun o _ => by rw [add_right_comm]; exact gap_images ..)
  refine (abs_test_push_add_sub_le (u := diff W y θ) rfl pos (fun o => tame_slots (tame i o) _) b k ap).imp_right fun s τ A t => ?_
  replace s := s t
  have := t.nonneg
  have sum := test_slots t pos (tame i) {T : Finset (Fin (y.r + 1)) | #T = i}
  grw [card_chains, v] at sum
  rw [images.eq_2]; rw [abs_le] at s sum ⊢; constructor <;> linarith only [s, sum]

theorem exists_images (w) (i : ℕ) : ∃ C C' : ℝ, ∀ {W : Stage F} {g} {V : W.Sub} {δ}, IsExact y θ w g V δ → quotientIrregularity w (g + i • y.i.by θ) (images y θ V i) ≤ C * δ ∧ ∀ ⦃τ A⦄, F.Bounds w τ A →
    |(-1) ^ i * test τ w (g + i • y.i.by θ) (images y θ V i) + ∑ j ∈ range i, (-1) ^ j * (y.r + 1).choose j * test τ w (g + j • y.i.by θ) V| ≤ C' * (A * δ) := by
  induction i with
  | zero => exact ⟨0, 0, fun h => ⟨(irregularity_bot_eq_zero (h.pos.add _) w).trans_le (by simp), fun _ _ t => by simp [images, t.test_bot]⟩⟩
  | succ i ih =>
    obtain ⟨C, C', ih⟩ := ih
    let n : ℝ := (y.r + 1).choose i
    refine ⟨C + F.cost w + n, C' + (F.ruleNearThresholdCost w * (6 * (C + F.cost w + n) + n ^ 2) + F.cost w * (2 * C + F.cost w + 1)), fun h => (h.step i (ih h).1).imp_right fun k τ A t => ?_⟩
    have a := (ih h).2 t; have b := k t
    rw [sum_range_succ, pow_succ]; rw [abs_le] at a b ⊢
    obtain e | e := neg_one_pow_eq_or ℝ i <;> rw [e] at a ⊢ <;> constructor <;> linarith only [a, b]

theorem exists_recurrence (w) : ∃ C : ℝ, ∀ {W : Stage F} {g} {V : W.Sub} {δ τ A} {j : ℕ}, IsExact y θ w (g + j • y.i.by θ) V δ → F.Bounds w τ A →
    |(fwdDiff 1)^[y.r + 1] (fun j : ℕ => test τ w (g + j • y.i.by θ) V) j| ≤ C * (A * δ) := by
  obtain ⟨_, C, k⟩ := exists_images y θ w (y.r + 1 + 1 + 1)
  refine ⟨C, fun {W g V δ τ A j} h t => le_of_eq_of_le ?_ ((k h).2 t)⟩
  rw [images, chains, card_eq_zero.1 ((card_chains ..).trans (Nat.choose_succ_self _)), slots_empty, (diff W y θ).gc_push.l_bot, t.test_bot, sum_range_succ,
    Nat.choose_succ_self, fwdDiff_iter_eq_sum_shift, ← one_mul |Finset.sum ..|, ← abs_neg_one_pow (α := ℝ) (y.r + 1), ← abs_mul, abs_neg_one_pow, mul_sum]
  simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero, zero_add]
  refine congrArg _ (sum_congr rfl fun i m => ?_)
  rw [smul_eq_mul, mul_one, add_smul, ← add_assoc g, zsmul_eq_mul, ← pow_mul_pow_sub (-1 : ℝ) (mem_range_succ_iff.1 m)]; push_cast
  obtain e | e := neg_one_pow_eq_or ℝ (y.r + 1 - i) <;> rw [e] <;> ring

end FormsAsCovers.Summit.Products.Narrow
