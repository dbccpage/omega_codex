import Gln.GaussianModel.Varieties.Descent.ModelProduct
import Gln.GaussianModel.Varieties.Jets.Main
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent TensorProduct Function
open GaussianFoundations (Site)
variable {α : Type*} {R N β ι : Type} [OpField R] [Ring N] {S : Blocks} {n : ℕ → ℕ} {T : Set Site} {o : R}

def path (t : α → α → Submodule N N) : α → List α → Submodule N N
  | _, [] => ⊤
  | a, b :: l => t a b ⊓ path t b l

instance (t : α → α → Submodule R R) [∀ a b, Module.Finite R (t a b)] (a l) : Module.Finite R (path t a l) := by
  induction l generalizing a <;> rw [path] <;> infer_instance

theorem lim_path (𝒰) (t : ℕ → α → α → Submodule R R) [∀ i a b, Module.Finite R (t i a b)] (a l) :
    lim 𝒰 (fun i => path (t i) a l) = path (fun a b => lim 𝒰 (t · a b)) a l := by induction l generalizing a <;> simp only [path, lim_top, lim_inf, *]

theorem Copies.card_le [Fintype β] [DecidableEq β] {σ τ : β → R} (h : Copies T o σ τ) : Fintype.card β * ‖o‖ ≤ 1 := by
  have : Matrix.replicateCol Unit σ * Matrix.replicateRow Unit τ = .diagonal fun _ => o := by ext; simp [Matrix.mul_apply, h.mul, Matrix.diagonal_apply]
  simpa [this] using (mrank_mul_le_left (Matrix.replicateCol Unit σ) (.replicateRow Unit τ)).trans (mrank_le_width ..)

theorem exists_groups [Fintype ι] [DecidableEq ι] {C : ℕ} (i : o * o = o) (h : Fintype.card ι * ‖o‖ ≤ C) (l : Lies T o) (c : T.Countable) {a : Frame} (d : Disjoint (.range a) T) :
    ∃ σ τ : Fin C → ι → R, (∀ k p, Lies (T ∪ .range a) (σ k p) ∧ Lies (T ∪ .range a) (τ k p) ∧ τ k p * o = τ k p) ∧ ∀ p q, ∑ k, σ k p * τ k q = if p = q then o else 0 := by
  obtain ⟨P, Q, e⟩ := exists_factor_of_mrank_le (A := .diagonal fun _ : ι => o) (D := (1 : Matrix (Fin C) (Fin C) R)) (by simpa)
  obtain ⟨g, f, m⟩ := exists_move_into (Nominal.lies fun k p => (P p k, Q k p)) c (Set.infinite_range_of_injective a.injective) (by grind)
  replace m k p := lies_prod.1 ((m.apply k).apply p)
  refine ⟨fun k p => g • P p k, fun k p => g • Q k p * o, fun k p => ⟨(m k p).1.mono (by grind), (lying R _).mul_mem ((m k p).2.mono (by grind)) (l.mono (by grind)),
    by rw [mul_assoc, i]⟩, fun p q => ?_⟩
  simpa [Matrix.mul_apply, Finset.smul_sum, Finset.sum_mul, Matrix.diagonal_apply, l.fixed f, i, mul_assoc, eq_comm] using congr(g • $e p q * o)

variable [Algebra Qbar R]

theorem Real.unit_eq {A : Type} [AddCommGroup A] [Module Qbar A] {Γ : Submodule Qbar A} {N} (r : Real R T Γ N) : r.o * r.o = r.o ∧ Lies T r.o := by
  obtain ⟨k⟩ : Nonempty r.ν := not_isEmpty_iff.1 fun _ => by simpa using r.sum
  have e : r.u k * r.v k = r.o := by simp [r.units.mul]
  exact ⟨by nth_rw 1 [← e]; rw [mul_assoc, r.units.absorb, e], e ▸ (lying R T).mul_mem (r.units.1 k) (r.units.2 k)⟩

theorem keeps_path {p : Model R S n} {L} (l : Lies T o) (h : ∀ M ∈ p :: L, Disjoint T M.sites) (i) : o ∈ keeping (path (Model.thickAt · · i) p L) := by
  induction L generalizing p with
  | nil => exact fun _ => id
  | cons q L ih =>
    refine keeping_inf ?_ (ih (by grind))
    beta_reduce; unfold Model.thickAt; split
    · exact Real.keeps_cond _ (l.mono ((h p (by simp)).union_right (h q (by simp))).subset_compl_right)
    · exact fun _ => id

theorem exists_chain (M : Model R S n) (i) {a} (b : (M.real i).β → (S.var Qbar).deg (a + a)) (hb : ∀ p, (b p).1 = (M.real i).b p) {l} (g : Fin l → Sym)
    (h : Pairwise fun j k => Disjoint (g j '' M.sites) (g k '' M.sites)) : ∃ (o : R) (σ τ : (Fin l → (M.real i).β) → R), Copies (⋃ k, g k '' M.sites) o σ τ ∧
    Lies (⋃ k, g k '' M.sites) o ∧ o * o = o ∧ ‖o‖ = ‖(M.real i).o‖ ^ l ∧ Projects (∑ w, τ w * σ w) (⨅ k, R ∙ ((M.copy (g k)).real i).top) ∧
    ∀ (p q : Model R S n) (d : Disjoint p.sites q.sites), Disjoint p.sites (⋃ k, g k '' M.sites) → Disjoint q.sites (⋃ k, g k '' M.sites) →
      ∀ x ∈ R ∙ (p.real i).top, x ∈ R ∙ (q.real i).top → (∀ k, x ∈ R ∙ ((M.copy (g k)).real i).top) →
        ((∀ φ, Jets.IsChain (fun _ => (S.embedded Qbar).thick fun k => ⌈(1 : ℝ) * (S.units (n i) k : ℕ)⌉₊) b l fun w => ((p.real i).prod (q.real i) d).slice φ (x * τ w)) ↔
          x ∈ path (Model.thickAt · · i) p (List.ofFn (M.copy <| g ·) ++ [q])) := by
  induction l with
  | zero =>
    exact ⟨1, 1, 1, ⟨fun _ => (lying R _).one_mem, fun _ => (lying R _).one_mem, by simp, by simp⟩, (lying R _).one_mem, by simp, by simp, ⟨by simp, by simp⟩,
      fun p q d _ _ x _ _ _ => by simp [Jets.IsChain, path, Model.thickAt, d, Real.mem_cond]⟩
  | succ l ih =>
    obtain ⟨o, σ, τ, c, lo, idem, norm, top, ih⟩ := ih (g ·.succ) (h.comp_of_injective (Fin.succ_injective _))
    have d₀ : Disjoint (g 0 '' M.sites) (⋃ k : Fin l, g k.succ '' M.sites) := Set.disjoint_iUnion_right.2 fun k => h k.succ_ne_zero.symm
    have sub (k : Fin l) := Set.subset_iUnion (fun k : Fin l => g k.succ '' M.sites) k
    rw [show ⋃ k, g k '' M.sites = g 0 '' M.sites ∪ ⋃ k : Fin l, g k.succ '' M.sites by ext; simp only [Set.mem_iUnion, Fin.exists_fin_succ, Set.mem_union]]
    generalize ⋃ k : Fin l, g k.succ '' M.sites = T at *
    let r := (M.copy (g 0)).real i
    have k := r.copies.prod c d₀
    refine ⟨r.o * o, fun w => r.σ (w 0) * σ (Fin.tail w), fun w => r.τ (w 0) * τ (Fin.tail w), ⟨fun w => k.1 (_, _), fun w => k.2 (_, _),
      fun v w => (k.3 (_, _) (_, _)).trans (if_congr (Fin.consEquiv _).symm.injective.eq_iff rfl rfl), fun w => k.4 (_, _)⟩,
      (lying R _).mul_mem (r.unit_eq.2.mono Set.subset_union_left) (lo.mono Set.subset_union_right),
      IsIdempotentElem.mul_of_commute (commute_lies r.unit_eq.2 lo d₀) r.unit_eq.1 idem, by rw [(r.unit_eq.2.apart lo d₀).rank_mul, norm, pow_succ']; simp [r], ?_,
      fun p q d dp dq x tp tq tm => ?_⟩
    · convert (projects_span r.top_idem).inf top (commute_lies r.lies_top ((lying R T).sum_mem fun w _ => mul_mem (c.2 w) (c.1 w)) d₀)
      · rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, Real.top, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => (commute_lies (c.2 w) (r.copies.1 p) d₀.symm).mul_mul_mul_comm ..
      · ext; simp only [Submodule.mem_iInf, Submodule.mem_inf, Fin.forall_fin_succ, r]
    rw [Set.disjoint_union_right] at dp dq
    have tops {p : Model R S n} {T y} (m : x ∈ R ∙ (p.real i).top) (l : Lies T y) (d : Disjoint p.sites T) : x * y ∈ R ∙ (p.real i).top :=
      keeps_apart (span_apart ((Real.lies_top _).apart l d)) x m
    have one φ ψ w : ∑ j, ((S.var Qbar).fst (S.var Qbar)).ring (Jets.evalSnd (X := S.var Qbar) (Y := S.var Qbar) ψ (((p.real i).prod (q.real i) d).slice φ (x * (r.τ j * τ w)))) * ((S.var Qbar).snd (S.var Qbar)).ring (b j) =
        ((p.real i).prod r dp.1).slice φ (x * τ w * (q.real i).test ψ) := by
      rw [Real.slice_prod_left _ r]
      refine Finset.sum_congr rfl fun j _ => (Algebra.TensorProduct.tmul_mul_tmul ..).trans (congrArg₂ _ ((mul_one _).trans ((Real.eval_right ..).trans (congrArg _ ?_))) ((one_mul _).trans (hb j)))
      rw [(commute_lies (r.copies.2 j) (c.2 w) d₀).eq, ← mul_assoc, (commute_lies (r.copies.2 j) (Real.lies_test _) dq.1.symm).right_comm]
    have two φ ψ w : ∑ j, ((S.var Qbar).fst (S.var Qbar)).ring (b j) * ((S.var Qbar).snd (S.var Qbar)).ring (Jets.evalFst (X := S.var Qbar) (Y := S.var Qbar) ψ (((p.real i).prod (q.real i) d).slice φ (x * (r.τ j * τ w)))) =
        (r.prod (q.real i) dq.1.symm).slice φ (x * (p.real i).test ψ * τ w) := by
      rw [Real.slice_prod_right r]
      refine Finset.sum_congr rfl fun j _ => (Algebra.TensorProduct.tmul_mul_tmul ..).trans (congrArg₂ _ ((mul_one _).trans (hb j)) ((one_mul _).trans ((Real.eval_left ..).trans (congrArg _ ?_))))
      rw [(commute_lies (k.2 (j, w)) (Real.lies_test _) (dp.1.union_right dp.2).symm).right_comm, (commute_lies (r.copies.2 j) (c.2 w) d₀).eq, ← mul_assoc]
    replace ih ψ := ih (M.copy (g 0)) q dq.1.symm d₀ dq.2 (x * (p.real i).test ψ) (tops (tm 0) (Real.lies_test _) dp.1.symm) (tops tq (Real.lies_test _) d.symm)
      fun k => tops (tm k.succ) (Real.lies_test _) (dp.2.mono_right (sub k)).symm
    have kp y (l : Lies p.sites y) := keeps_path (p := M.copy (g 0)) (L := List.ofFn (M.copy <| g ·.succ) ++ [q]) l
      (List.forall_mem_cons.2 ⟨dp.1, List.forall_mem_append.2 ⟨List.forall_mem_ofFn_iff.2 fun k => dp.2.mono_right (sub k), by simpa⟩⟩) i
    have kq {T y} (l : Lies T y) (a : Disjoint p.sites T) (b : Disjoint (g 0 '' M.sites) T) {I} :=
      ((p.real i).prod r dp.1).keeps_cond (I := I) (l.mono (a.union_left b).subset_compl_left)
    rw [List.ofFn_succ, List.cons_append, path, Model.thickAt, dite_eq_left dp.1]
    simp only [Jets.IsChain, Fin.cons_zero, Fin.tail_cons, one, two]
    refine ⟨fun H => ⟨?_, (p.real i).mem_of_test kp tp fun ψ => (ih ψ).1 fun φ => (H φ ψ).2⟩,
      fun H φ ψ => ⟨fun w => Set.mem_of_eq_of_mem (one φ ψ w) ((Real.mem_cond _).1 (kq (Real.lies_test _) d dq.1.symm _ (kq (c.2 w) dp.2 d₀ _ H.1)) φ),
        (ih ψ).2 (kp _ (Real.lies_test _) x H.2) φ⟩⟩
    rw [← top.mul ((Submodule.mem_iInf _).2 (tm ·.succ)), Finset.mul_sum]
    exact sum_mem fun w _ => mul_assoc x .. ▸ kq (c.1 w) dp.2 d₀ _ ((q.real i).mem_of_test (fun _ l => kq l d dq.1.symm) (tops tq (c.2 w) dq.2)
      fun ψ => (Real.mem_cond _).2 fun φ => Set.mem_of_eq_of_mem (one φ ψ w).symm ((H φ ψ).1 w))
end GaussianVarieties.Descent
