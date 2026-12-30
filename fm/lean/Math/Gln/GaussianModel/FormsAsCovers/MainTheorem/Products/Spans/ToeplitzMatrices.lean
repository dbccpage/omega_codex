import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.JetRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RealLengths

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound Finset TensorProduct MvPolynomial
open GaussianFoundations.Laurent (OpField)
open Summit.Model (block block_apply)
variable {m N r n e : ℕ} {q : Type}

def exps (α : Fin m → Fin (N + 1)) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (α ·)

theorem sum_box {A : Type} [CommRing A] {p : MvPolynomial (Fin m) A} (h : ∀ j, p.degreeOf j ≤ N) : ∑ α : _ → Fin (N + 1), monomial (exps α) (p.coeff (exps α)) = p :=
  .trans (.trans (sum_image (g := exps (m := m) (N := N)) (f := fun s => monomial s (p.coeff s)) fun _ _ _ _ e => _root_.funext fun j => Fin.ext congr($e j)).symm (sum_subset (fun s k =>
    mem_image.2 ⟨fun j => ⟨s j, Nat.lt_succ_of_le (degreeOf_le_iff.1 (h j) s k)⟩, mem_univ _, Finsupp.ext fun _ => rfl⟩) (by simp +contextual)).symm) p.as_sum.symm

variable (n) in
def general : Pol r →ₐ[ℤ] MvPolynomial (Fin ((r + 1) * (n + 1))) (Pol n) := aeval fun i => ∑ j, C (X j) * X (finProdFinEquiv (i, j))

theorem general_forms {f : Pol r} (h : f.IsHomogeneous e) : (general n f).totalDegree ≤ e ∧ ∀ s, ((general n f).coeff s).IsHomogeneous e := by
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X] at h
  have add {e} {f g : Pol r} (h : (general n f).totalDegree ≤ e ∧ ∀ s, ((general n f).coeff s).IsHomogeneous e)
      (k : (general n g).totalDegree ≤ e ∧ ∀ s, ((general n g).coeff s).IsHomogeneous e) : (general n (f + g)).totalDegree ≤ e ∧ ∀ s, ((general n (f + g)).coeff s).IsHomogeneous e := by
    rw [map_add]; exact ⟨(totalDegree_add ..).trans (max_le h.1 k.1), fun s => by simpa using (h.2 s).add (k.2 s)⟩
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap c =>
    rw [AlgHom.commutes, MvPolynomial.algebraMap_apply]
    exact ⟨(totalDegree_C _).le, fun s => by rw [coeff_C]; split; exacts [isHomogeneous_C .., isHomogeneous_zero ..]⟩
  | add _ _ _ _ _ a b => exact add a b
  | mem_mul g m e f _ ih =>
    have : (general n g).totalDegree ≤ 1 ∧ ∀ s, ((general n g).coeff s).IsHomogeneous 1 := by
      induction m using Submodule.span_induction with
      | zero => simp [isHomogeneous_zero]
      | add _ _ _ _ a b => exact add a b
      | smul c _ _ a => rw [map_smul]; exact ⟨(totalDegree_smul_le ..).trans a.1, fun s => (homogeneousSubmodule ..).smul_mem c (a.2 s)⟩
      | mem _ m =>
        obtain ⟨i, rfl⟩ := m
        simp only [general, aeval_X, C_mul_X_eq_monomial, coeff_sum, coeff_monomial]
        exact ⟨totalDegree_finsetSum_le fun _ _ => (totalDegree_monomial_le ..).trans (by simp), fun s => .sum _ _ _ fun _ _ => by split; exacts [isHomogeneous_X .., isHomogeneous_zero ..]⟩
    rw [map_mul, Nat.succ_eq_one_add]
    exact ⟨(totalDegree_mul ..).trans (add_le_add this.1 ih.1), fun s => by rw [coeff_mul]; exact .sum _ _ _ fun _ _ => (this.2 _).mul (ih.2 _)⟩

abbrev Inner (e : ℕ) (α : Fin m → Fin (N + 1)) : Prop := ∀ j, α j + e ≤ N

theorem exists_inner (m e) {ε : ℝ} (p : 0 < ε) : ∃ N, #{α : Fin m → Fin (N + 1) | ¬ Inner e α} ≤ ε * (N + 1) ^ m := by
  obtain ⟨N, l, pos⟩ := ((((tendsto_natCast_div_add_atTop (e : ℝ)).pow m).eventually_const_le (sub_lt_self _ p)).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 pos
  have a := card_le_card_of_injOn (s := univ) (t := {α : Fin m → Fin (N + e + 1) | Inner e α}) (fun (α : _ → Fin (N + 1)) j => (α j).castLE (by omega))
    (fun α _ => by simpa [Inner] using fun j => (α j).is_le) (Fin.castLE_injective (by omega)).comp_left.injOn
  have b := card_filter_add_card_filter_not (s := univ) (Inner (m := m) (N := N + e) e)
  rw [card_univ, Fintype.card_pi_const, Fintype.card_fin] at a b
  rw [div_pow, le_div_iff₀ (by positivity), one_pow, Nat.cast_add_one, add_right_comm] at l
  exact ⟨N + e, by rify at a b ⊢; linarith⟩

def toeplitz (n N e : ℕ) (k : Matrix q q (Pol r)) : Matrix (q × (Fin ((r + 1) * (n + 1)) → Fin (N + 1))) (q × (Fin ((r + 1) * (n + 1)) → Fin (N + 1))) (Pol n) :=
  .of fun β α => if Inner e α.2 then (general n (k β.1 α.1) * monomial (exps α.2) 1).coeff (exps β.2) else 0

theorem Forms.toeplitz {k : Matrix q q (Pol r)} (h : Forms e k) : Forms e (toeplitz n N e k) := fun _ _ => by
  rw [Spans.toeplitz, Matrix.of_apply, coeff_mul_monomial', mul_one]; split_ifs; exacts [(general_forms (h _ _)).2 _, isHomogeneous_zero .., isHomogeneous_zero ..]

namespace Jets
variable {G B K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] {𝒜 : G → AddSubgroup B} [GradedRing 𝒜] [OpField K] {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {a b s : G}

section
variable (J : Jets m N) (T : Fin m → Subring.center B)

def eval : MvPolynomial (Fin m) (Subring.center B) →+* Subring.center (J.Λ ⊗[ℤ] B) := eval₂Hom J.cen fun j => J.cen (T j) + J.const (J.t j)

def entry (β α : Fin m → Fin (N + 1)) : Subring.center B := ⟨J.coord β (J.eval T (monomial (exps α) 1)).1, Subring.mem_center_iff.2 fun x => by
  rw [← coord_mul, ← Subring.mem_center_iff.1 (J.eval T _).2]; induction (J.eval T (monomial (exps α) 1)).1 <;> simp [*, mul_add, -zsmul_eq_mul]⟩

variable (M) in
def taylor (a : G) := block M (fun _ => a) (fun _ => a) (J.entry T · · |>.1)

theorem taylor_apply (v) : J.taylor M T a v = ∑ α, (J.mod M).act a a (J.eval T (monomial (exps α) 1)) (Pi.single 0 (v α)) :=
  _root_.funext fun β => (block_apply ..).trans (.trans (Fintype.sum_congr _ _ fun _ => (J.act_single ..).symm) (Finset.sum_apply ..).symm)
theorem taylor_act (x v β) : J.taylor M T b (M.act a b x <| v ·) β = M.act a b x (J.taylor M T a v β) := by
  simpa [taylor] using Fintype.sum_congr _ _ fun α => (Shifted.central M 0 (J.entry T β α)).comm (add_zero a) (add_zero b) x (v α)
theorem taylor_shifted (u : Shifted M s) (h : a + s = b) (v β) : J.taylor M T b (u.app a b <| v ·) β = u.app a b (J.taylor M T a v β) := by simp [taylor, u.comm h h]

variable {T} (hT : ∀ j, (T j).1 ∈ 𝒜 0)
include hT

theorem eval_mem (s) : (J.eval T (monomial s 1)).1 ∈ J.grade 𝒜 0 := by
  rw [eval, eval₂Hom_monomial, map_one, one_mul]
  exact prod_mem (S := (SetLike.GradeZero.subring (J.grade 𝒜)).comap (Subring.center _).subtype) fun j _ =>
    Subring.pow_mem _ (by exact (J.grade 𝒜 0).add_mem (J.tmul_mem 1 (hT j)) (J.tmul_mem (J.t j) (SetLike.one_mem_graded 𝒜))) _

theorem taylor_coeff {p : MvPolynomial _ _} (h : ∀ j, p.degreeOf j ≤ N) (v) :
    J.taylor M T b (fun α => M.act a b (p.coeff (exps α) : Subring.center B) v) = (J.mod M).act a b (J.eval T p) (Pi.single 0 v) := _root_.funext fun β => by
  rw [act_single, taylor, block_apply]; conv_rhs => rw [← sum_box h]
  simp only [map_sum, AddSubmonoidClass.coe_finsetSum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Fintype.sum_congr _ _ fun α => congr($(M.act_comp' (y := (J.entry T β α).1) (b := b) (c := b) ((sub_self b).symm ▸ J.coord_mem (J.eval_mem hT _) β) _ _) v).trans ?_
  conv_rhs => rw [← mul_one (p.coeff _), ← C_mul_monomial, mul_comm, map_mul]
  rw [Subring.coe_mul, show J.eval T (C _) = _ from eval₂Hom_C .., coe_cen, coord_mul]; rfl

theorem taylor_onto (A : GradedSubmodules M) : Submodule.pi .univ (fun _ => A.1 a) ≤ .map (J.taylor M T a) (.pi .univ fun _ => A.1 a) :=
  Submodule.iSup_map_single.ge.trans <| iSup_le fun β _ ⟨v, m, e⟩ => ⟨fun α => M.act a a ((∏ j, (X j - C (T j)) ^ (β j).1).coeff (exps α)).1 v, fun _ _ => GradedSubmodules.act_mem A m _ _, by
    rw [J.taylor_coeff hT fun j => ?_, show J.eval T _ = J.const (J.basis β) by simp [eval, J.eq], ← e]
    · refine _root_.funext fun α => (J.act_single ..).trans (congr(M.act a a $(J.coord_tmul α (J.basis β) (1 : B)) v).trans ?_)
      obtain rfl | ne := eq_or_ne α β; simp; simp [ne]
    obtain _ | _ := subsingleton_or_nontrivial (Subring.center B); exact (congrArg _ (Subsingleton.eq_zero _)).trans_le (by simp)
    grw [degreeOf_prod_le, sum_le_sum fun i _ => (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (degreeOf_sub_le ..))]
    simpa [degreeOf_X] using (β j).is_le⟩
end

variable (J : Jets ((r + 1) * (n + 1)) N) (T : Fin ((r + 1) * (n + 1)) → Subring.center B) {C : AddSubmonoid G} (y : Coords 𝒜 C n) [Fintype q]

variable (M q) in
def spread (a : G) : (q × (Fin ((r + 1) * (n + 1)) → Fin (N + 1)) → M.obj a) →ₗ[Kᵐᵒᵖ] q → (J.mod M).obj a := (J.taylor M T a).compLeft q ∘ₗ (LinearEquiv.curry Kᵐᵒᵖ (M.obj a) q _).1

variable {T} (hT : ∀ j, (T j).1 ∈ 𝒜 0)

abbrev axes : Coords (J.grade 𝒜) C r := ⟨y.h, fun i => ∑ j, J.cen (y.x j) * J.eval T (X (finProdFinEquiv (i, j))), y.pos, fun i => by
  rw [AddSubmonoidClass.coe_finsetSum]; exact sum_mem fun j _ => add_zero y.h ▸ SetLike.mul_mem_graded (J.tmul_mem 1 (y.mem j)) (J.eval_mem hT _)⟩

theorem spread_mat {k : Matrix q q (Pol r)} (h : Forms e k) (v) : J.spread q M T b ((y.mat M (toeplitz n N e k) s).app a b v) =
    ((J.axes y hT).mat (J.mod M) k s).app a b (J.spread q M T a fun α => if Inner e α.2 then v α else 0) := _root_.funext fun i => by
  refine (congrArg (J.taylor M T b) (_root_.funext fun β => (y.mat_apply (s := s) _ v (i, β)).trans (Finset.sum_apply β univ fun α β => M.act a b (y.eval (toeplitz n N e k (i, β) α)) (v α)).symm)).trans ?_
  rw [Coords.mat_apply, map_sum, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun j => .trans ?_ (congrArg _ (J.taylor_apply T _).symm)
  rw [map_sum]; refine Fintype.sum_congr _ _ fun α => ?_
  rw [act_act (J.eval_mem hT _) (add_zero a)]
  change _ = (J.mod M).act a b _ (Pi.single 0 (if Inner e α then v (j, α) else 0))
  simp only [toeplitz, Matrix.of_apply]
  split; swap; simp only [Coords.eval, map_zero, ZeroMemClass.coe_zero, Pi.single_zero]; exact map_zero _
  have := J.taylor_coeff (M := M) (a := a) (b := b) hT (p := (general n (k i j) * monomial (exps α) 1).map (aeval y.x).toRingHom) (fun l => degreeOf_le_iff.2 fun s m => by
    obtain ⟨le, ne⟩ := ite_ne_right_iff.1 (coeff_mul_monomial' (R := Pol n) .. ▸ mem_support_iff.1 (support_map_subset _ _ m))
    have : s l - α l ≤ e := degreeOf_le_iff.1 ((degreeOf_le_totalDegree _ l).trans (general_forms (n := n) (h i j)).1) (s - exps α) (by simpa using ne)
    have := ‹Inner e α› l; omega) (v (j, α))
  simp only [coeff_map] at this
  have e (f) : J.eval T ((general n f).map (aeval y.x).toRingHom) = aeval (J.axes y hT).x f := by
    induction f using MvPolynomial.induction_on with
    | C => simp
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ _ a => simp only [map_mul, a]; simp [general, eval]
  rw [map_mul, map_mul, e, map_monomial, RingHom.map_one] at this; exact this

theorem spread_near [∀ a, Module.Finite Kᵐᵒᵖ (M.obj a)] {k : Fin (r + 1) → Matrix q q (Pol r)} (h : ∀ l, Forms e (k l)) (A : GradedSubmodules M) :
    xs (.comap (J.spread q M T b) (⨆ l, .map (((J.axes y hT).mat (J.mod M) (k l) s).app a b) (.pi .univ fun _ => .pi .univ fun _ => A.1 a)))
      (⨆ l, .map ((y.mat M (toeplitz n N e (k l)) s).app a b) (.pi .univ fun _ => A.1 a)) ≤
        (r + 1) * (Fintype.card q * (#{α : Fin ((r + 1) * (n + 1)) → Fin (N + 1) | ¬ Inner e α} * xs (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ⊥)) := by
  have onto (A : GradedSubmodules M) {a} {v : q → (J.mod M).obj a} (m : ∀ i β, v i β ∈ A.1 a) : ∃ w, (∀ α, w α ∈ A.1 a) ∧ J.spread q M T a w = v := by
    choose w m e using fun i => J.taylor_onto hT A (a := a) (x := v i) fun β _ => m i β
    exact ⟨fun α => w α.1 α.2, fun α => m α.1 α.2 trivial, _root_.funext e⟩
  have null := relLength_index (J.spread q M T b); have same := relLength_index (LinearEquiv.curry Kᵐᵒᵖ (M.obj b) q (Fin ((r + 1) * (n + 1)) → Fin (N + 1))).1
  rw [LinearMap.range_eq_top.2 fun v => (onto ⊤ (v := v) fun _ _ => trivial).imp fun _ => And.right, relLength_eq_zero_of_le le_rfl] at null
  rw [LinearEquiv.ker, LinearEquiv.range, relLength_eq_zero_of_le le_rfl, relLength_eq_zero_of_le le_rfl] at same
  have via (X Y) : xs (.comap (J.spread q M T b) X) Y ≤ xs X (Y.map (J.spread q M T b)) := by
    grw [relLength_triangle₂ _ (.comap (J.spread q M T b) (Y.map (J.spread q M T b))), relLength_comap_le₂, Submodule.comap_map_eq, sup_comm, relLength_sup_self, relLength_mono₂ le_rfl (bot_le (a := Y))]; linarith
  grw [via, relLength_iSup_le_sum]
  refine (sum_le_card_nsmul _ _ _ fun l _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul, Nat.cast_add_one])
  let f := ((J.axes y hT).mat (J.mod M) (k l) s).app a b ∘ₗ J.spread q M T a
  refine (relLength_mono₂ (A' := .map f (.pi .univ fun _ => A.1 a)) (B' := .map f (.pi .univ fun α => if Inner e α.2 then A.1 a else ⊥)) ?_ ?_).trans ((relLength_map_le₂ ..).trans ?_)
  · rintro _ ⟨v, m, rfl⟩
    obtain ⟨w, mem, rfl⟩ := onto A (v := v) fun i β => m i trivial β trivial
    exact ⟨w, fun α _ => mem α, rfl⟩
  · rintro _ ⟨v, m, rfl⟩
    replace m (α) : v α ∈ A.1 a ∧ (if Inner e α.2 then v α else 0) = v α := by have := m α trivial; dsimp only at this; split_ifs at this ⊢ <;> simp_all only [SetLike.mem_coe, Submodule.mem_bot, zero_mem, and_self]
    exact ⟨_, Submodule.mem_iSup_of_mem l ⟨v, fun α _ => (m α).1, rfl⟩, (J.spread_mat y hT (h l) v).trans (congrArg f (_root_.funext fun α => (m α).2))⟩
  grw [relLength_pi₂, sum_le_sum (g := fun α : q × _ => if Inner e α.2 then 0 else xs (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ⊥) fun _ _ => by split; exacts [(relLength_eq_zero_of_le le_rfl).le, relLength_mono₂ le_top le_rfl]]
  rw [Fintype.sum_prod_type]; simp [sum_ite]

end Jets
end FormsAsCovers.Summit.Products.Spans
