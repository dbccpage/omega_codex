import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.TensorPowers
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.MatrixLimits
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Lengths
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Bop Filter Topology Matrix SteinbergForms.Filling.Chow SteinbergForms.Sheets
open Fintype (card)

variable {K : Lin} [Tensor K] [ValuedField K] {α J : Type} [Fintype α] [Fintype J] {a b : α → ℝ} {t d : ℝ}

theorem len_preact (f : K.Map α J) {X : K.Mod α} {Z : K.Mod J} (w : X ≲ f.submodulePreimage Z) : len X (f.submodulePreimage Z) = len (f.act X) Z := by
  have e : f.submodulePreimage Z ⊔ sub f.ker = f.submodulePreimage Z := (preact_act ..).symm.trans (le_antisymm (preact_mono _ (act_le_iff.2 le_rfl)) (act_le_iff.1 le_rfl))
  rw [← e, ← len_act_act _ _ _ (e.symm ▸ w), ← top_inf_eq (f.submodulePreimage Z), act_inf_preact, inf_comm, len_inf_of_le (by gcongr; simp)]

def box (a : α → ℝ) : K.Mod α := Lin.Sub.inter fun i => (ball (a i) : K.Mod Unit).comap (.pull fun _ => i)

theorem mem_box {x} : x ∈ (box a : K.Mod α) ↔ ∀ i, (fun _ => x i) ∈ (ball (a i) : K.Mod Unit) := by simp [box, Function.comp_def]
@[simp] theorem box_const : (box fun _ => t : K.Mod α) = ball t := by ext; rw [mem_box, mem_ball_iff]
theorem box_anti (l : ∀ i, b i ≤ a i) : (box a : K.Mod α) ≤ box b := fun _ m => mem_box.2 fun i => ball_le_ball (l i) (mem_box.1 m i)
theorem twist_box : twist t (box a : K.Mod α) = box (t + a ·) := by simp [box]

theorem box_within (a b : α → ℝ) : (box a : K.Mod α) ≲ box b :=
  (Finite.exists_le (b - a)).imp fun _ h => twist_box.trans_le (box_anti fun i => sub_le_iff_le_add.1 (h i))

def scalarBop (t : ℝ) : Bop K := .mk (scalarMap t) ⟨t, by simp [Divisible]⟩
@[simp] theorem lattice_scalarBop : (scalarBop t : Bop K).lattice = ball t := by simp [scalarBop, Bop.lattice]

variable [SteinbergRankThree.Datum]

theorem act_diagonal [DecidableEq α] {π : α → Bop K} (h : ∀ i, (π i).lattice = ball (a i)) : (toMap (diagonal π)).act (ball 0) = box a := by
  have e (x i) : sub.onMap (toMap (diagonal π)) x i = sub.onMap (π i).val (fun _ => x i) () := by
    rw [onMap_toMap_apply, Fintype.sum_eq_single i fun j n => by simp [n.symm], diagonal_apply_eq]
  ext y
  simp only [mem_box, ← h, Bop.lattice, mem_act]
  refine ⟨fun ⟨x, m, k⟩ i => ⟨_, mem_ball_iff.1 m i, funext fun _ => k ▸ (e ..).symm⟩, fun k => ?_⟩
  choose x m k using k
  exact ⟨(x · ()), mem_ball_iff.2 m, funext fun i => (e ..).trans (congrFun (k i) ())⟩

theorem len_box (l : ∀ i, a i ≤ b i) : len (box a : K.Mod α) (box b) = ∑ i, (b i - a i) := by
  classical
  rw [← act_diagonal (a := a) fun _ => lattice_scalarBop, ← act_diagonal (a := b) fun _ => lattice_scalarBop, len_toMap_diagonal fun _ => by simp only [lattice_scalarBop]; within]
  simp [len_ball_ball (l _)]

variable (A : Matrix J α (Bop K))

def cokernelSize (a : α → ℝ) : ℝ := len (box (-a ·) ⊓ (toMap A).submodulePreimage (ball 0)) (ball 0)

theorem box_inf_within_ball (a : α → ℝ) (H : K.Mod α) (t) : box a ⊓ H ≲ ball t := box_const (K := K) (α := α) ▸ (Within.of_le inf_le_left).trans (box_within ..)

theorem solutionLength_eq_len_box_inf_preact (a t) : cokernelSize A a = len (box (t - a ·) ⊓ (toMap A).submodulePreimage (ball t)) (ball t) := by
  rw [cokernelSize, ← len_twist t _ _ (box_inf_within_ball ..), Hom.map_inf, twist_box, ← preact_twist]; simp [sub_eq_add_neg]

theorem solutionLength_nonneg (a) : 0 ≤ cokernelSize A a := len_nonneg ..
@[simp] theorem cokernelSize_zero : cokernelSize A (fun _ => 0) = 0 := len_of_le (by simp)

theorem cokernelSize_le_add_card_mul (p : 0 ≤ d) (l : ∀ i, a i ≤ b i + d) : cokernelSize A a ≤ cokernelSize A b + card α * d := by
  have w := box_within (K := K) (fun i => -(b i + d)) (-b ·)
  grw [cokernelSize, len_mono_left (inf_le_inf_right _ (box_anti fun i => neg_le_neg (l i))) _ (box_inf_within_ball ..),
    len_triangle _ (box (-b ·) ⊓ _) _ (w.inf_inf .rfl) (box_inf_within_ball ..), len_inf_right _ _ _ w, len_box (by simp [p])]
  simp [cokernelSize, add_comm]

variable {A}

theorem ball_le_preact (h : ∀ j i, ‖A j i‖ ≤ 1) (t) : ball t ≤ (toMap A).submodulePreimage (ball t) := by
  grw [← act_le_iff, act_ball, twist_le_twist le_rfl (act_toMap_le (t := 0) (a := A) (by simpa))]; simp

theorem solutionLength_eq_sum_sub_matLen [DecidableEq α] {π : α → Bop K} (h : ∀ j i, ‖A j i‖ ≤ 1) (p : ∀ i, 0 ≤ a i) (e : ∀ i, (π i).lattice = ball (t - a i)) :
    cokernelSize A a = ∑ i, a i - matLen (A * diagonal π) t := by
  have w := box_within (K := K) (t - a ·) fun _ => t
  have k := len_box (K := K) (a := (t - a ·)) (b := fun _ => t) (by simpa)
  rw [box_const] at w k
  rw [len_eq_of_le_right _ (ball_le_preact h t) w, len_preact _ (w.trans_le (ball_le_preact h t))] at k
  rw [solutionLength_eq_len_box_inf_preact _ _ t, matLen, toMap_mul, act_comp, act_diagonal e, eq_sub_iff_add_eq', k]; simp

theorem tendsto_solutionLength_div_rk_ker (h : ∀ j i, ‖A j i‖ ≤ 1) : Tendsto (fun t => cokernelSize A (fun _ => t) / t) atTop (𝓝 (rk (toMap A).ker)) := by
  classical
  have e : rk (toMap A).ker = card α - rk (toMap A).range := by have := (toMap A).rk_ker_add_range; simp at this; linarith
  refine e ▸ ((Zeros.tendsto_matLen A).const_sub _).congr' ((eventually_gt_atTop 0).mono fun t p => ?_)
  simp [solutionLength_eq_sum_sub_matLen (π := fun _ => 1) (t := t) h (fun _ => p.le) (by simp [Bop.lattice]), sub_div, p.ne']

theorem tendsto_cokernelSize {I : Type} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) (A : Matrix J α (terms I K)) (p : ∀ i, 0 ≤ a i) :
    Tendsto (fun m => cokernelSize (A.map (·.1 m)) a) 𝒰 (𝓝 (cokernelSize (A.map (limOp V)) a)) := by
  classical
  obtain ⟨t, q, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (a i))).exists
  let π (i) : terms I K := ⟨fun _ => scalarBop (t - a i), fun _ => lattice_scalarBop.trans_le (ball_le_ball (sub_nonneg.2 (l i))),
    (Bop.exists_on _).imp fun _ h => ⟨h.1, fun _ => h.2⟩⟩
  have e (i) : (limOp V (π i)).lattice = ball (t - a i) := by
    have := (V.isScalingEmbedding₂ one_pos).mod_relImage (Bop.val (scalarBop (t - a i))).graph
    rw [← act_eq_relImage, ← Bop.lattice, lattice_scalarBop, IsScalingEmbedding.mod_ball, div_one] at this
    rw [Bop.lattice, act_eq_relImage, graph_limOp, this]; rfl
  convert ((tendsto_matLen_limOp V (A * diagonal π) q).mul_const t).const_sub (∑ i, a i) using 2 with m <;> rw [div_mul_cancel₀ _ q.ne']
  · rw [solutionLength_eq_sum_sub_matLen (A := A.map (·.1 m)) (t := t) (fun _ _ => norm_term_le ..) p fun _ => lattice_scalarBop]; congr 2; ext1; simp [π]
  · rw [solutionLength_eq_sum_sub_matLen (A := A.map (limOp V)) (fun _ _ => norm_limOp_le ..) p e]; congr 2; ext1; simp

theorem hasMap_toMap {S} (h : ∀ j i, (A j i).On S) : (On S).HasMap (toMap A) :=
  toMap_induction (Ω := fun _ : Unit => K) (fun f => (On S).HasMap (f ())) (fun _ => Class.HasMap.ofMat _) (fun a b => a.comp b) (fun a b => a.prod b) (fun _ => A) h

variable (K α) in
theorem exists_packed [Nonempty α] {S : Set Site} (c : S.Countable) : ∃ w : α → Bop K, (∀ i, ‖w i‖ ≤ 1) ∧ ∀ {J : Type} [Fintype J] (A : Matrix J α (Bop K)) a t,
    (∀ j i, ‖A j i‖ ≤ 1 ∧ (A j i).On S) → (∀ i, a i ∈ Set.Icc 0 t) →
      -cokernelSize A a = card α * len (ball 0) (sol (Sum.elim w fun j => ∑ i, A j i * w i) (Sum.elim (t - a ·) fun _ => t)) + -(card α * t) := by
  classical
  have n : (1 : ℝ) ≤ card α := mod_cast Fintype.card_pos
  obtain ⟨U, o, u, r⟩ := exists_proj_rank (K := K) (r := (card α)⁻¹) c (by positivity) (inv_le_one_of_one_le₀ n)
  obtain ⟨C⟩ := Bop.Copies.nonempty (k := card α) (e := 1) u ⟨by simp [Deep], mul_one _⟩ (by simp [r])
  obtain ⟨v, w, nv, nw, vw, wv, uw⟩ : ∃ v w : α → Bop K, (∀ i, ‖v i‖ ≤ 1) ∧ (∀ i, ‖w i‖ ≤ 1) ∧ ∑ i, v i * w i = 1 ∧
      (∀ i j, w i * v j = if i = j then U else 0) ∧ ∀ i, U * w i = w i :=
    let e := Fintype.equivFin α
    ⟨(C.v <| e ·), (C.w <| e ·), fun i => by simpa [Deep] using C.deep_v (e i), fun i => by simpa [Deep] using C.deep_w (e i),
      (e.sum_comp fun j => C.v j * C.w j).trans C.sum, by simp [C.w_mul_v], fun _ => C.mul_w _⟩
  refine ⟨w, nw, fun {J _} A a t h l => ?_⟩
  let W := toMap (.of fun i (_ : Unit) => w i)
  let V := toMap (.of fun (_ : Unit) => v)
  have app (x i) : (fun _ => sub.onMap W x i) = sub.onMap (w i).val x := by ext; simp [W, onMap_toMap_apply]
  have inv : V.comp W = 1 := by rw [← toMap_mul, toMap_unit, Matrix.mul_apply]; simp [vw]
  have iso (t) : W.submodulePreimage (ball t) = ball t := le_antisymm (fun x m => by
    simpa [mem_preact, show sub.onMap V (sub.onMap W x) = x by simpa using congr(sub.onMap $inv x)] using
      show _ ∈ V.submodulePreimage _ from ball_le_preact (fun _ => nv) t ((mem_preact _).1 m)) (ball_le_preact (fun i _ => nw i) t)
  have range : W.act ⊤ = (sub U.val.range).pow α := by
    ext y
    rw [show sub U.val.range = U.val.act ⊤ by simp [Lin.Map.act]]
    simp only [mem_act, Lin.Sub.mem_pow, Lin.Sub.mem_top, true_and]
    refine ⟨fun ⟨x, e⟩ i => ⟨sub.onMap (w i).val x, by simpa [← e, app] using congr(sub.onMap (Bop.val $(uw i)) x)⟩, fun k => ?_⟩
    choose x e using k
    refine ⟨∑ j, sub.onMap (v j).val (x j), funext fun i => congrFun ((app _ i).trans (Eq.trans ?_ (e i))) ()⟩
    have this (j) : sub.onMap (w i).val (sub.onMap (v j).val (x j)) = if i = j then sub.onMap U.val (x j) else 0 := by
      have := congr(sub.onMap (Bop.val $(wv i j)) (x j))
      split_ifs at this ⊢ <;> simpa using this
    simp [this]
  have t0 := (l (Classical.arbitrary α)).1.trans (l _).2
  obtain ⟨N, eN⟩ : ∃ N, box (t - a ·) ⊓ (toMap A).submodulePreimage (ball t) = N := ⟨_, rfl⟩
  have e : sol (Sum.elim w fun j => ∑ i, A j i * w i) (Sum.elim (t - a ·) fun _ => t) = W.submodulePreimage N := by
    ext x
    have k (j) : (fun _ => sub.onMap (toMap A) (sub.onMap W x) j) = sub.onMap (Bop.val (∑ i, A j i * w i)) x := by
      ext; rw [onMap_toMap_apply]; simp [app]
    simp only [sol, Lin.Sub.mem_inter, Sum.forall, ← eN, mem_preact, Lin.Sub.mem_inf, mem_box, app, mem_ball_iff (ι := J), k, Sum.elim_inl, Sum.elim_inr]
  have lies : Lies S N := eN ▸ Class.inf _ (Class.inter _ fun _ => Class.comap _ (by sites)) (Lies.lies_submodulePreimage (S := S) (by sites) (hasMap_toMap fun j i => (h j i).2))
  have lo : ball t ≤ N := eN ▸ le_inf (box_const.ge.trans (box_anti fun i => by simp [(l i).1])) (ball_le_preact (fun j i => (h j i).1) t)
  have hi : N ≤ ball 0 := eN ▸ inf_le_left.trans ((box_anti fun i => sub_nonneg.2 (l i).2).trans box_const.le)
  have oU : On Sᶜ U.val.range := Class.HasMap.image (P := On _) o (Class.top _)
  have key := len_smul_right (lat U.val.range) (ball 0) N
  rw [lat_smul, lat_smul, len_inf_of_le inf_le_right, inf_comm, ← range, ← act_inf_preact, iso, top_inf_eq,
    ← len_preact _ (Within.trans_le (by rw [iso]; within) (preact_mono _ lo))] at key
  have sum := len_add lo hi (by within)
  rw [len_ball_ball t0, Nat.card_eq_fintype_card] at sum
  rw [e, key, solutionLength_eq_len_box_inf_preact _ _ t, eN, show frk (lat U.val.range) = U.rank by simp [Bop.rank], r, mul_inv_cancel_left₀ (by positivity)]
  linarith

end SteinbergForms.Canonical.Types
