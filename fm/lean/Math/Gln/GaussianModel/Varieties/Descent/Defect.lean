import Gln.GaussianModel.Varieties.Descent.SmoothingKernel
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter TensorProduct
open GaussianFoundations (Site)
variable {F F' R : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {γ' : Germs F' R}

variable (γ γ') in
structure Extension where
  ι : UltraPower R γ.filter →ₒ UltraPower R γ'.filter
  out : ∃ p : ℕ → ℕ, γ'.n = γ.n ∘ p ∧ ∀ x, ι (.mk _ x) = .mk _ (x ∘ p)

namespace Extension
variable (E : Extension γ γ') (g : Sym)

def copy : UltraPower R γ.filter →+* UltraPower R γ'.filter := (MulSemiringAction.toRingHom _ _ g).comp E.ι.toRingHom

theorem copy_apply (x) : E.copy g x = g • E.ι x := rfl
theorem along_copy (X) : along (E.copy g) X = g • along E.ι.toRingHom X := (along_along ..).symm
theorem lies_copy {T x} (l : Lies T x) : Lies (g '' T) (E.copy g x) := (E.ι.lies_iff.2 l).image g
theorem lies_along {T} {X : Submodule _ _} (l : Lies T X) : Lies (g '' T) (along (E.copy g) X) := E.along_copy g X ▸ .image (l.of (by simp +contextual)) g

theorem exists_window [Nonempty S.ι] (w : Window R S γ.n) : ∃ w' : Window R S γ'.n, w'.sites = g '' w.sites ∧ w'.a = w.a ∧ w'.L = w.L ∧ w'.C = w.C ∧
    w'.var _ = (w.var _).map (E.copy g) ∧ ∀ m, w'.mark _ m = along (E.copy g) (w.mark _ m) := by
  obtain ⟨p, n, e⟩ := E.out
  rw [n]
  let v : Window R S (γ.n ∘ p) := ⟨⟨w.sites, w.countable, w.Γ ∘ p, w.C, fun i => w.real (p i)⟩, w.a, w.L, fun _ => w.n_pos _, fun _ => w.eq _⟩
  refine ⟨v.copy g, rfl, rfl, rfl, rfl, ?_, fun m => ?_⟩
  · rw [← Window.copy_var]; ext j; exacts [congrArg (g • ·) (e fun i => (w.varAt i).x j).symm, congrArg (g • ·) (e fun i => (w.varAt i).e j).symm]
  choose q h using fun i => exists_projects ((w.real i).cond (markSpace m (γ.n i)))
  rw [along_copy, ← Model.copy_mark, ← ((projects_lim h).along _).span, OpHom.coe_toRingHom, e]
  exact congrArg _ (projects_lim fun i => h (p i)).span.symm
end Extension

variable [Nonempty S.ι] (w w' : Window R S γ.n) {s t : ℤ}

theorem Window.defect_iff {N : Problem S F Unit} (l : N.LiesOn w.sitesᶜ) (lo : 0 ≤ s) (hi : s + S.width < w.L) :
    γ.defect N (w.a · + s) = 0 ↔ (w.var γ.filter).Exact (w.sol γ.emb N) s := by
  have shift (k : ℕ) : (fun x => w.a x + s + (k : ℤ)) = (w.a · + (s + k : ℤ)) := by simp [add_assoc]
  rw [Var.Exact, acyclic_iff_homology (w.var γ.filter).x (D := fun k => w.sol γ.emb N ⊓ (w.var γ.filter).deg (s + k))
    (fun i j => (w.valid.2 j).2 i) fun j k x m => ⟨w.mem_sol.2 fun c k => ?_, by simpa [add_assoc] using (w.valid.2 j).mem m.2⟩,
    ← γ.defect_nonneg.ge_iff_eq', w.defect_eq l (y := fun j i => (w.varAt i).x j) (fun k _ => shift k ▸ w.has (by grind)) (fun _ _ => Ideal.mem_span_singleton'.2 ⟨_, w.op_top⟩) ?_,
    mul_nonpos_iff_pos_imp_nonpos, homology_congr fun k l => ⟨by rw [shift, ← w.deg_eq (by simp at l; grind), inf_comm], rfl⟩]
  · simp [w.pos, w.pos.ne']; rfl
  · intro j i k l x m φ
    have := (Real.mem_cond _).1 m.2 φ
    rw [shift, rounded_add] at this
    exact w.slice_op.trans ((w.cut_apply (w.mul_mem this (axis_mem ..))).trans (ite_eq_left (by grind)))
  · rw [(commute_lies (w.lies_ops _ (.inl ⟨j, rfl⟩)) (γ.emb.lies_iff.2 (l c k ())) disjoint_compl_right).right_comm]
    exact w.ops_keep _ (.inl ⟨j, rfl⟩) _ (w.mem_sol.1 m.1 c k)

theorem Window.defect_pair (d : Disjoint w.sites w'.sites) {N : Problem (S.prod S) F Unit} (l : N.LiesOn (w.sites ∪ w'.sites)ᶜ) (lo : 0 ≤ s ∧ 0 ≤ t)
    (hi : s + (S.prod S).width < w.L ∧ t + (S.prod S).width < w'.L) : γ.defect N (Sum.elim (w.a · + s) (w'.a · + t)) = 0 ↔
    Acyclic (fun j => act ((w.var γ.filter).x (segre S j).1 * (w'.var γ.filter).x (segre S j).2))
      fun k => (w.prod w'.1 d).sol γ.emb N ⊓ ((w.var γ.filter).deg (s + k) ⊓ (w'.var γ.filter).deg (t + k)) := by
  have shift (k : ℕ) : (fun x => Sum.elim (w.a · + s) (w'.a · + t) x + (k : ℤ)) = Sum.elim (w.a · + (s + k : ℤ)) (w'.a · + (t + k : ℤ)) := by ext (_ | _) <;> simp [add_assoc]
  have apart {w w' : Window R S γ.n} (d : Disjoint w.sites w'.sites) j : (w.var γ.filter).HasDeg 0 ((w'.var γ.filter).x j) :=
    Var.hasDeg_lim fun i => w.hasDeg_apart i w'.lies_op d
  have a i j := (w.valid.2 i).mul (apart d j)
  have b i j := (apart d.symm i).mul (w'.valid.2 j)
  have eq := (w.prod w'.1 d).defect_eq l (a := Sum.elim (w.a · + s) (w'.a · + t)) (y := fun j i => (w.varAt i).x (segre S j).1 * (w'.varAt i).x (segre S j).2)
    (fun k _ => shift k ▸ Model.has_prod _ _ d (w.has (by grind)) (w'.has (by grind)))
    (fun j i => Ideal.mem_span_singleton'.2 ⟨_, (congrArg _ (Real.top_prod _ _ d)).trans
      (((commute_lies w'.lies_op (Real.lies_top _) d.symm).mul_mul_mul_comm ..).trans (congrArg₂ _ w.op_top w'.op_top))⟩) fun j i k l x m φ => by
      rw [shift, Model.degAt_prod] at m
      have := Window.slice_within d (i := i) (l := φ) (x := x) (s := s + k) (t := t + k)
        (Submodule.apply_mem_map₂ (TensorProduct.mk ..) (axis_mem _ (segre S j).1) (axis_mem _ (segre S j).2)) (by grind) (by grind)
      rw [← mul_assoc x, (w.validAt.projects _).mul ((w.span_eq (by grind)).ge m.1), (w'.validAt.projects _).mul ((w'.span_eq (by grind)).ge m.2)] at this
      have e x : ((w.prod w'.1 d).real i).slice φ x = join S S (((w.real i).prod (w'.real i) d).slice φ x) := Real.slice_transport _ (e := (join S S).toLinearEquiv) (h := rfl)
      rw [e, e, (exists_segre S).choose_spec.1, ← map_mul]; exact congrArg _ this
  rw [acyclic_iff_homology (fun j => (w.var γ.filter).x (segre S j).1 * (w'.var γ.filter).x (segre S j).2)
    (D := fun k => (w.prod w'.1 d).sol γ.emb N ⊓ ((w.var γ.filter).deg (s + k) ⊓ (w'.var γ.filter).deg (t + k)))
    (fun i j => ((a ..).2 _).mul_left ((b ..).2 _)) fun j k x m => ⟨(Model.mem_sol _).2 fun c k => ?_,
      by simpa [add_assoc] using (a ..).mem m.2.1, by simpa [add_assoc] using (b ..).mem m.2.2⟩, ← γ.defect_nonneg.ge_iff_eq', eq, mul_nonpos_iff_pos_imp_nonpos,
    homology_congr fun k l => ⟨by rw [shift, Model.deg_prod, Sum.elim_comp_inl, Sum.elim_comp_inr, ← w.deg_eq (by simp at l; grind), ← w'.deg_eq (by simp at l; grind), inf_comm], rfl⟩]
  · simp [w.pos, w'.pos, Window.var, Var.lim, ← map_mul, mul_nonneg]; rfl
  replace l := γ.emb.lies_iff.2 (l c k ())
  have o (w : Window R S γ.n) j := w.lies_ops (𝒰 := γ.filter) _ (.inl ⟨j, rfl⟩)
  replace m := (Model.mem_sol _).1 m.1 c k
  rw [Model.mark_prod] at m ⊢
  rw [((commute_lies (o w _) l).mul_left (commute_lies (o w' _) l)).right_comm]
  exact MulMemClass.mul_mem (keeping_sup (w.ops_keep _ (.inl ⟨_, rfl⟩)) (keeps_apart (((w'.lies_mark _).apply _).apart (o w _) d.symm)))
    (keeping_sup (keeps_apart (((w.lies_mark _).apply _).apart (o w' _) d)) (w'.ops_keep _ (.inl ⟨_, rfl⟩))) _ m
end GaussianVarieties.Descent
