import Gln.GaussianModel.Varieties.Relation.Transport
import Gln.GaussianModel.Varieties.Relation.ToricResolution
import Gln.GaussianModel.Varieties.Heart.Statement

noncomputable section
namespace GaussianVarieties.Omega
open GaussianCohomology GaussianFoundations.Laurent Marked TensorProduct MulOpposite
open Heart (Bundle)
open RamanujanBound (copyAlong)
open Fintype (card)
variable {S : Blocks} {R K α β κ : Type} [OpField R] [Algebra Qbar R] [Fintype K] [Fintype α] [Fintype β] [Fintype κ] {n N : ℕ} {P : Problem S R α} {B : Bundle R S.width} {a : ℤ}

variable (n B a) in
abbrev on := B.on (stage S R n) n a

variable (n P B a) in
abbrev boxed := sheaf n P (B.tw 1 + a) (B.cx.d 0)

def flat : (β → κ → R ⊗[Qbar] S.Ring) ≃ₗ[R] β × κ → R ⊗[Qbar] S.Ring := (LinearEquiv.curry ..).symm

def flat₂ : (β → Unit → κ → R ⊗[Qbar] S.Ring) ≃ₗ[R] β × κ → R ⊗[Qbar] S.Ring := (LinearEquiv.piCongrRight fun _ => .funUnique ..).trans flat

instance : FinDim R (on n B a).top := inferInstanceAs (FinDim R ↥(rows S R _ _ ⊓ _))

theorem on_act (c v) : (on n B a).act c v = (v · * odds c.unop ⊗ₜ 1) := funext fun k => congrArg (v k * · ⊗ₜ 1) (stage_ρ (S := S) (n := n) _)

theorem over_act (c r k) : (boxed n P B a).act c r k = (on n B a).act c (r k) := (on_act ..).symm

theorem over_cond {j r} : r ∈ (boxed n P B a).cond j ↔ ∀ k, r k ∈ (on n B a).cond j := by cases j; exacts [funext_iff, Set.mem_univ_pi]

theorem over_top {r} : r ∈ (boxed n P B a).top ↔ (∀ k, r k ∈ (on n B a).top) ∧ ∀ k, (r · k) ∈ solutions n spare P :=
  (and_congr mem_cross funext_iff).trans (and_right_comm.trans (and_congr_left' forall_and.symm))

theorem dim_over (Q : Conds S.Spot R β) : (boxed n P B a).dim Q = rdim R (cross (((on n B a).sol Q).map flat.toLinearMap) (solutions n spare P)) := by
  let σ : (β → α → B.Space (stage S R n)) ≃ₗ[R] α → β × _ → R ⊗[Qbar] S.Ring :=
    { toFun r k p := r p.1 k p.2, invFun r b k l := r k (b, l), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  refine .trans (congrArg (fun A : Submodule R _ => rdim R A) (Submodule.ext fun r => ?_)) (realModuleDim_congr (σ.ofSubmodule' _))
  simp only [Submodule.mem_comap, mem_cross, Submodule.mem_map_equiv, mem_sol, over_top, over_cond, form_apply, Finset.sum_apply, over_act]
  exact ⟨fun h => ⟨fun k => ⟨fun b => (h.1 b).1 k, fun c m => h.2 c m k⟩, fun p => (h.1 p.1).2 p.2⟩, fun h => ⟨fun b => ⟨fun k => (h.1 k).1 b, fun l => h.2 (b, l)⟩, fun c m k => (h.1 k).2 c m⟩⟩

theorem rdim_cross_solutions_empty (A : Submodule R (κ → R ⊗[Qbar] S.Ring)) [FinDim R A] (h : P = ∅) : rdim R (cross A (solutions n spare P)) = card α * rdim R A := by
  rw [show cross A (solutions n spare P) = .pi .univ fun _ => A by ext; simp [mem_cross, mem_solutions, h], Marked.rdim_submodule_pi_eq_sum]; simp

def share [DecidableEq α] (P : Problem S R α) (e : R) : Problem S R α := P.map odds ∪ .ker (.diagonal fun _ => evens (1 - e))

theorem rdim_cross_solutions_share [DecidableEq α] {A : Submodule R (κ → R ⊗[Qbar] S.Ring)} [FinDim R A] (h : ∀ c, ∀ v ∈ A, (v · * spare c ⊗ₜ 1) ∈ A) {e : R} (i : e * e = e)
    (pos : 0 < n) : rdim R (cross A (solutions n spare (share P e))) = ‖e‖ * rdim R (cross A (solutions n (copyAlong far) P)) := by
  let x := ((((S.marked R 1).along (spare.comp evens)).pi κ).pi α).restrict (cross A (solutions n spare (P.map odds))) fun c v m => mem_cross.2 ⟨fun a => h _ _ ((mem_cross.1 m).1 a),
    fun k => mul_mem_solutions (Set.forall_mem_image.2 fun w _ a => by exact ((commute_halves (w.2 a) c.unop).map spare).symm) 1 ((mem_cross.1 m).2 k)⟩
  have : FinDim R x.top := finDim_inf
  rw [← solutions_oddPart, show cross A (solutions n spare (share P e)) = x.top ⊓ (x.act (op (1 - e))).ker from Submodule.ext fun r => ?_, eq_sub_of_add_eq (realModuleDim_inf_ker_add_map ..),
    rdim_map_act_eq_mul_norm, rank_one_sub i]
  · show _ = _ * rdim R x.top; ring
  refine .trans ?_ (and_congr mem_cross (funext_iff.trans (forall_congr' fun _ => funext_iff))).symm
  simp only [mem_cross, mem_solutions, share, Set.mem_union, or_imp, forall_and, and_assoc, Problem.ker, Set.forall_mem_range]
  exact and_congr_right' (and_congr_right' (forall_comm.trans (forall₂_congr fun a k => by
    simp [x, Matrix.diagonal_apply, apply_ite (spare (R := R)), ite_tmul, Blocks.Mark.map_zero (S.units_pos pos), -map_sub, -op_sub]; rfl)))

theorem on_mark {p r} : r ∈ (on n B a).cond (some p) ↔ ∀ k, r k ∈ (S.marked R (S.units n)).mark p.mark := Set.mem_univ_pi

theorem form_spare {b} (o : β → R) (r : β → _ → _) (c f) : (on n B b).form o (r · · * spare c ⊗ₜ f) = ((on n B a).form o r · * spare c ⊗ₜ[Qbar] f) := funext fun k => by
  simp [on_act, Finset.sum_mul, mul_assoc, spare_eq, (commute_halves (F := R) ..).eq]

variable (n B) in
abbrev solved (Q : Conds S.Spot R β) (a : ℤ) := ((on n B a).sol Q).map flat.toLinearMap

theorem graded_solved (Q : Conds S.Spot R β) : Graded n (B.tw 1) (solved n B Q) := by
  refine ⟨by rintro a _ ⟨r, m, rfl⟩ k t; exact (((mem_sol _).1 m).1 k.1).1 k.2 t, ?_⟩
  rintro a b f _ c d ⟨r, m, rfl⟩
  obtain ⟨top, h⟩ := (mem_sol _).1 m
  refine ⟨(r · · * spare c ⊗ₜ f), (mem_sol _).2 ⟨fun p => ⟨fun k t => Blocks.mul_mem_values _ ((top p).1 k t) d fun _ => by ring,
    (pulled_mul n (fun _ => by rw [stage_κ, spare_eq]; exact ((commute_halves ..).map evens).symm) f _ (r p)).trans
      (funext fun k => mul_eq_zero_of_left (congrFun (top p).2 k) _)⟩, fun ⟨j, o⟩ m => ?_⟩, rfl⟩
  replace h := h _ m
  rw [form_spare (a := a)]; cases j
  · rw [cond_none, Submodule.mem_bot] at h ⊢; rw [h]; exact funext fun _ => zero_mul _
  · exact on_mark.2 fun k => mul_mem_mark (on_mark.1 h k) _

theorem fg_solved {Q : Conds S.Spot R β} (fin : Q.Finite) : ((on n B a).sol Q).FG := by
  induction Q, fin using Set.Finite.induction_on with
  | empty => simpa [sol] using Submodule.fg_pi fun _ : β => show (on n B a).top.FG from
      closed_ker (pulled _ n (B.cx.d 0)) (rows S R _ _) (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 inferInstance)
  | @insert w Q _ _ ih =>
    rw [show (on n B a).sol (insert w Q) = (on n B a).sol Q ⊓ ((on n B a).cond w.1).comap ((on n B a).form w.2) by
      ext; simp only [Submodule.mem_inf, mem_sol, Set.forall_mem_insert, Submodule.mem_comap]; tauto]
    rcases w with ⟨_ | p, o⟩; exacts [closed_ker _ _ ih, closed_marks _ p.mark (.proj · ∘ₗ (on n B a).form o) (fun _ => Set.mem_univ_pi) _ ih]

abbrev formula (s : Finset S.Spot) (v : Option S.Spot → R) {Q : Conds S.Spot R β} (fin : Q.Finite) (o : β → R) : Marked.Formula S.Spot R Unit :=
  { β, conds := Q ∪ .ofTuple s v o, out := .of fun b _ => o b, finite := fin.union (Conds.uses_ofTuple ..).1 }

omit [Algebra Qbar R] in
theorem val_formula {V : Type} [AddCommGroup V] [Module R V] (x : Marked R R S.Spot V) [FinDim R x.top] (s v) {Q : Conds S.Spot R β} (fin : Q.Finite) (o) :
    rdim R (x.val (formula s v fin o)) = x.sub s v Q o ∧ exc (x.sol (.ofTuple s v fun _ => 1)) (x.val (formula s v fin o)) = rdim R (x.solve s v) - x.sub s v Q o := by
  rw [show x.val (formula s v fin o) = .pi .univ fun _ => (x.sol (Q ∪ .ofTuple s v o)).map (x.form o) from Submodule.ext fun r =>
    ⟨fun ⟨u, m, e⟩ k _ => ⟨u, m, congrFun e k⟩, fun h => (h () trivial).imp fun _ => And.imp_right fun e => funext fun _ => e⟩, map_sol_tuple, sol_tuple, excess_pi₂,
    excess_of_ge₃ inf_le_right, Marked.rdim_submodule_pi_eq_sum]; simp [sub]

variable (n B) in
def output (T : Marked.Formula S.Spot R Unit) := flat.toLinearMap ∘ₗ (on n B 0).mat T.out ∘ₗ flat.symm.toLinearMap

theorem output_mul (T c f) (v : _ → _) : output n B T (v · * spare c ⊗ₜ f) = (output n B T v · * spare c ⊗ₜ[Qbar] f) :=
  funext fun k => congrFun (form_spare (a := 0) (b := 0) (T.out · k.1) (flat.symm v) c f) k.2

theorem map_output (T : Marked.Formula S.Spot R Unit) : (solved n B T.conds a).map (output n B T) = ((on n B a).val T).map flat.toLinearMap := by
  rw [val, ← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (Submodule.map · _) (LinearMap.ext fun r => by simp [output, funext_iff (α := Unit), on_act])

theorem solved_insert (s v) {Q : Conds S.Spot R β} (fin : Q.Finite) (o) :
    solved n B (insert (none, o) (Q ∪ .ofTuple s v o)) a = solved n B (Q ∪ .ofTuple s v o) a ⊓ (output n B (formula s v fin o)).ker := Submodule.ext fun r => by
  simp only [Submodule.mem_inf, Submodule.mem_map_equiv, mem_sol, Set.forall_mem_insert, and_assoc]
  exact and_congr_right' (and_comm.trans (and_congr_right' ⟨fun h => funext fun k => congrFun h k.2, fun h => funext fun k => congrFun h ((), k)⟩))

section
variable {V : Type} [AddCommGroup V] [Module R V] [Module (R ⊗[Qbar] S.Ring)ᵐᵒᵖ V] [SMulCommClass R (R ⊗[Qbar] S.Ring)ᵐᵒᵖ V] (σ : V ≃ₗ[R] κ → R ⊗[Qbar] S.Ring)
  (h : ∀ f v, σ (Heart.times f v) = (σ v · * f))
include h

theorem defect_eq (A : ℤ → Submodule R V) [∀ a, FinDim R (A a)] : Heart.defect S n A ⊥ a = hom (mul R κ <| axis S n ·) fun T => (A (a + T.card)).map σ.toLinearMap := by
  rw [hom_map (x := fun j => Heart.times (1 ⊗ₜ axis S n j)) σ.injective fun _ _ => (h ..).symm, hom, homology, Marked.rdim_submodule_pi_eq_sum]
  simp [Heart.defect, excess_of_ge₃]

omit [Fintype κ] in
theorem rdim_killed_eq_rdim_cross {ν : Type} (m : Matrix β ν (R ⊗[Qbar] S.Ring)) (A : Submodule R V) :
    rdim R (Heart.killed m A) = rdim R (cross (A.map σ.toLinearMap) (m.vecMulLinear.ker.restrictScalars R)) := by
  refine .trans (congrArg (fun A : Submodule R _ => rdim R A) (Submodule.ext fun r => .trans (and_congr (by simp) ?_) mem_cross.symm))
    (realModuleDim_congr ((LinearEquiv.piCongrRight fun _ : β => σ).ofSubmodule' _))
  simpa [← σ.map_eq_zero_iff, -EmbeddingLike.map_eq_zero_iff, funext_iff, Matrix.vecMul, dotProduct, show ∀ f v, σ (op f • v) = (σ v · * f) from h] using forall_comm

theorem window {A : ℤ → Submodule R V} {t L} {η m : ℝ} (g : Graded n t (A · |>.map σ.toLinearMap)) (fg : ∀ a, (A a).FG) (pos : 0 ≤ η) (le : κ → m ≤ card κ)
    (small : ∀ a : ℕ, a ≤ L → Heart.defect S n A ⊥ a ≤ η * (m * S.volume n)) : Window n t L (η * (card κ * S.volume n)) (A · |>.map σ.toLinearMap) :=
  ⟨g, fun a => (fg a).map _, fun a l => by
    have (a : _) := Module.Finite.of_fg (fg a)
    obtain e | e := isEmpty_or_nonempty κ; exacts [by simp [hom, homology], by grw [← defect_eq σ h, small a l, le e.some]]⟩

end

theorem le_rdim_kernel_add [DecidableEq K] {α : K → Type} [∀ k, Fintype (α k)] {P : ∀ k, Problem S R (α k)} {P₀ : Problem S R (Fin 2)} (empty : P₀ = ∅) {D : K → Bundle R S.width}
    {b : K → ℤ} {G s t v η ε} (lin : (boxed n P₀ B 0).Linear (Marked.sum fun k => boxed n (P k) (D k) (b k)) G)
    (loss : (boxed n P₀ B 0).loss (Marked.sum fun k => boxed n (P k) (D k) (b k)) s G ≤ η) {A} (le : A ≤ Submodule.pi .univ fun _ : Fin N => (on n B 0).sol (.ofTuple t v fun _ : Unit => 1))
    (Y : ∀ k, Submodule R (Fin N → Unit → (D k).Space (stage S R n))) (_ : ∀ k, FinDim R (Y k))
    (keep : ∀ k g, Heart.Local (on n B 0) (on n (D k) (b k)) s η g → exc (A.map ((g.compLeft Unit).compLeft _)) (Y k) ≤ ε) :
    2 * rdim R A ≤ N * (rdim R ↥((boxed n P₀ B 0).solve t v ⊓ G.ker) + η) +
      ∑ k, (rdim R (cross ((Y k).map flat₂.toLinearMap) (solutions n spare (P k))) + card (α k) * (2 * ε)) := by
  have := finDim_of_le le
  let x := boxed n P₀ B 0
  let y := Marked.sum fun k => boxed n (P k) (D k) (b k)
  have top {r} : r ∈ x.top ↔ ∀ l, r l ∈ (on n B 0).top := over_top.trans (and_iff_left (by simp [mem_solutions, empty]))
  let g (k) (a : α k) (l : Fin 2) := LinearMap.proj a ∘ₗ LinearMap.proj k ∘ₗ G ∘ₗ LinearMap.single R (fun _ => B.Space (stage S R n)) l
  have near (k a l) := keep k (g k a l) ⟨fun c r => .trans (congrArg (G · k a) (funext fun m => by
      rw [over_act (P := P₀)]; exact (Pi.apply_single (fun _ => (on n B 0).act c) (fun _ => map_zero _) l r m).symm)) ((congrFun₂ (lin c (Pi.single l r)) k a).trans (over_act (P := P k) ..)),
    loss.trans' (Finset.sum_le_sum fun j _ => by
      simp only [g, Submodule.map_comp]; rw [excess_map_eq_excess_comap, excess_map_eq_excess_comap]
      have single {C : Submodule R (B.Space (stage S R n))} {r} (m : r ∈ C) (p) : (Pi.single l r : Fin 2 → _) p ∈ C := by rw [Pi.single_apply]; split_ifs; exacts [m, zero_mem _]
      refine excess_mono₄ (Submodule.map_mono (Submodule.map_le_iff_le_comap.2 fun r m => ?_)) fun r m => ?_ <;> cases j
      exacts [top.2 (single m), ⟨top.2 (single m.1), fun p _ => single m.2 p⟩, (over_top.1 (m k trivial)).1 a, ⟨(over_top.1 (m.1 k trivial)).1 a, m.2 k trivial a trivial⟩])⟩
  let σ : (Fin 2 → Fin N → Unit → B.Space (stage S R n)) ≃ₗ[R] Fin N → Fin 2 → B.Space (stage S R n) :=
    { toFun u m l := u l m (), invFun u l m _ := u m l, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let U := (Submodule.pi .univ fun _ => A).map σ.toLinearMap
  have sol : U ≤ .pi .univ fun _ => x.solve t v := by
    rintro _ ⟨u, m, rfl⟩ p _
    have (l : _) := (mem_solve _).1 ((sol_tuple ..).le (le (m l trivial) p trivial) () trivial)
    exact x.mem_solve.2 ⟨top.2 (this · |>.1), fun j m => over_cond.2 fun l => over_act (P := P₀) .. ▸ (this l).2 j m⟩
  let π (k) (a : α k) : (Fin N → ∀ k, α k → (D k).Space (stage S R n)) →ₗ[R] Fin N → Unit → (D k).Space (stage S R n) := ⟨⟨fun r m _ => r m k a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Z := Submodule.pi .univ (fun _ => y.top) ⊓ ⨅ k ∈ Finset.univ, ⨅ a ∈ Finset.univ, (Y k).comap (π k a)
  have one := realModuleDim_mono (A := U ⊓ (G.compLeft _).ker) (B := .pi .univ fun _ => x.solve t v ⊓ G.ker) fun r m p t => ⟨sol m.1 p t, congrFun m.2 p⟩
  have two : exc (U.map (G.compLeft _)) Z ≤ N * η + ∑ k, card (α k) * (2 * ε) := by
    refine excess_inf_le₃.trans (add_le_add ?_ ((excess_iInf_le₂ ..).trans (Finset.sum_le_sum fun k _ => (excess_iInf_le₂ ..).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * ε) fun a _ => ?_).trans (by simp)))))
    · grw [excess_mono₄ (A := .pi .univ fun _ : Fin N => x.top.map G) (by rintro _ ⟨r, m, rfl⟩ p t; exact ⟨_, (sol m p t).1, rfl⟩) le_rfl, excess_pi₂, ← loss,
        ← le_loss (j := none) (by simp), Fintype.card_fin]; rfl
    rw [excess_map_eq_excess_comap, excess_map_eq_excess_comap]
    refine .trans (b := exc (.pi .univ fun _ => A) (⨅ l ∈ Finset.univ, ((Y k).comap (((g k a l).compLeft Unit).compLeft _)).comap (.proj l)))
      (sub_le_sub_left (realModuleDim_mono (le_inf inf_le_left fun u m => ?_)) _) ((excess_iInf_le₂ ..).trans ((Finset.sum_le_card_nsmul _ _ ε fun l _ =>
        excess_map_eq_excess_comap.ge.trans ((excess_mono₄ (A := A) (by rintro _ ⟨u, m, rfl⟩; exact m l trivial) le_rfl).trans (excess_map_eq_excess_comap.ge.trans (near k a l)))).trans (by simp)))
    show π k a _ ∈ Y k
    convert sum_mem fun l h => Submodule.mem_comap.1 (Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m.2 l) h))
    exact funext₂ fun p _ => (congrArg (G · k a) (Finset.univ_sum_single (σ u p)).symm).trans (by simp only [map_sum, Finset.sum_apply]; rfl)
  have three : rdim R Z ≤ rdim R (∀ k, cross ((Y k).map flat₂.toLinearMap) (solutions n spare (P k))) := realDim_le_of_injective
    ⟨⟨fun r k => ⟨fun a => flat₂ (π k a r), mem_cross.2 ⟨fun a => ⟨_, by have := r.2.2; simp at this; exact this k a, rfl⟩, fun p => (over_top.1 (r.2.1 p.1 trivial k trivial)).2 p.2⟩⟩,
      fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun _ _ e => Subtype.ext (funext₃ fun m k a => funext fun l => congr(($e k).1 a (m, l)))
  have four : rdim R U = _ := (realModuleDim_congr (σ.submoduleMap _)).symm
  rw [realModuleDim_pi] at three; rw [Marked.rdim_submodule_pi_eq_sum, Fin.sum_const, nsmul_eq_mul] at one four
  rw [Finset.sum_add_distrib]; push_cast at four; linarith [le_kernel (g := G.compLeft _) (B := Z) (le_refl U)]

end GaussianVarieties.Omega
