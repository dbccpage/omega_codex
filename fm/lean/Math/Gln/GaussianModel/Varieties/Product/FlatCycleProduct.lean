import Gln.GaussianModel.Varieties.Product.SmoothCycleSpan
import Gln.GaussianModel.Varieties.Descent.Defs
import Gln.GaussianModel.Varieties.CycleClasses.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Function Marked MulOpposite
open GaussianFoundations (Site)

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} [IsHard (lin R)] [AlgClosed R]
  {X Y : Variety Qbar} [e : Embedded X S] [e' : Embedded Y T] {B : Problem S F Unit} {b : ℕ}

theorem lim_cast {x a} (h : γ.LimCl (X := X) x a) : γ.all.LimCl x (Λ.cast γ γ.all a) := h

theorem cast_pull (f : Map Y X) [f.Linear] [f.Moderate] (x : Λ X γ) : Λ.cast γ γ.all (Λ.pull f x) = Λ.pull f (Λ.cast γ γ.all x) :=
  (lim_cast (x.lim.pull f)).unique ((lim_cast x.lim).pull f) fun _ => rfl

theorem cast_push (f : Map X Y) [f.Linear] [f.Moderate] (x : Λ X γ) : Λ.cast γ γ.all (Λ.push f x) = Λ.push f (Λ.cast γ γ.all x) :=
  (lim_cast (x.lim.push f)).unique ((lim_cast x.lim).push f) fun _ => rfl

theorem cast_one : Λ.cast γ γ.all (1 : Λ X γ) = 1 := (lim_cast .one).unique .one fun _ => rfl

variable (X γ) in
theorem lim_ray (t : ℤ) : γ.LimCl (fun i => ClassSpace.twist (t • e.unit (γ.un S i)) 1) (ray X γ t) := mul_one (ray X γ t) ▸ limCl_ray .one t

theorem cast_ray (t) : Λ.cast γ γ.all (ray X γ t) = ray X γ.all t := (lim_cast (lim_ray γ X t)).unique (lim_ray γ.all X t) fun _ => rfl

theorem box_ray (a b : ℤ) : Λ.box (ray X γ a) (ray Y γ b) = Λ.line (X.prod Y) γ (Sum.elim (fun _ => (a : ℝ)) fun _ => (b : ℝ)) :=
  ((lim_ray γ X a).box (lim_ray γ Y b)).unique (γ.limCl_twist (X := X.prod Y) (g := fun i => Sum.elim (a • fun k => (γ.un S i k : ℤ)) (b • fun k => (γ.un T i k : ℤ))) (by
    rintro (k | k) <;> refine tendsto_const_nhds.congr fun i => eq_div_of_mul_eq (Blocks.units_pos _ (Nat.cast_pos.2 (γ.pos i)) _).ne' ?_ <;> simp [Blocks.units] <;> rfl))
    fun i => by rw [← ClassSpace.twist_box, ClassSpace.cross_eq_mul, ClassSpace.pull_one, ClassSpace.pull_one, mul_one]; exact congrArg (ClassSpace.twist · 1) (Prod.ext (map_zsmul ..).symm (map_zsmul ..).symm)

theorem moderate {σ : S.Iso T} {f : Map X Y} [f.Linear] (m : σ.IsMap f) : f.Moderate := ⟨1, fun n _ => by rw [deg_unit m, one_smul, sub_self]; exact .zero⟩

theorem Flat.reindex (h : Flat γ B) (σ : T.Iso S) (τ : S.Iso T) (inv : ∀ m, σ.mark (τ.mark m) = m) : Flat γ (B.reindex σ) := by
  obtain ⟨a, rB⟩ := h.regular
  obtain ⟨m, h⟩ := h
  refine ⟨T.width + 1 + m + (S.width + 1), fun Y _ e b N A r l k => ?_⟩
  obtain ⟨f, _, map⟩ := Germs.exists_isMap (X := Y) (Y := S.var Qbar) σ
  have := moderate map
  have back : (N.reindex τ).reindex σ = N := by simp [Problem.reindex, Set.image_image, Prod.map, inv]
  obtain ⟨s, q⟩ := h (S.var Qbar) (e := e) (A := A) (r.reindex τ) (Set.forall_mem_image.2 l) (Set.forall_mem_image.2 fun w m => k _ ⟨_, ⟨w, m, rfl⟩, rfl⟩)
  rw [show N ∪ (B.reindex σ).map (copyAlong e) = Problem.reindex σ (N.reindex τ ∪ B.map (copyAlong e)) from
    ((Set.image_union ..).trans (congrArg₂ _ back (by simp only [Problem.map, Problem.reindex, Set.image_image]; rfl))).symm]
  exact ⟨(s.reindex σ).mono (by omega), by rw [(isCycle s).cl_reindex map, q, map_mul, ← (isCycle rB).cl_reindex map, ← (isCycle (r.reindex τ)).cl_reindex map, back]⟩

variable (S T) in
def swapIso : (S.prod T).Iso (T.prod S) := ⟨.sumComm .., Sum.rec (fun _ => rfl) fun _ => rfl, Sum.rec (fun _ => rfl) fun _ => rfl⟩

theorem Flat.inr (h : Flat γ (B.inl T)) : Flat γ (B.inr T) := by
  convert h.reindex (swapIso T S) (swapIso S T) fun _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  rw [Problem.reindex, Problem.inl, Set.image_image]
  exact Set.image_congr fun _ _ => Prod.ext (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) rfl

theorem iso_relabel [DecidableEq α] (ε : β ≃ α) (W : Problem S F α) : Omega.Iso W (.of fun a b => if a = ε b then 1 else 0) (Prod.map id (· ∘ ε) '' W) := fun y z => by
  have this (r) : y.mat (.of fun a b => if a = ε b then 1 else 0) r = r ∘ ε := by ext; simp [apply_ite op, apply_ite y.act, DFunLike.ite_apply]
  have k (r : α → F) : r ∘ ε ∈ y.sol (Problem.conds (Prod.map id (· ∘ ε) '' W)) ↔ r ∈ y.sol W.conds := by
    simp only [mem_conds, Set.forall_mem_image, form_apply, ← ε.sum_comp, ε.surjective.forall]; rfl
  exact ⟨fun r m => this r ▸ ⟨(k r).2 m, (ε.surjective.injective_comp_right ·)⟩, (realModuleDim_congr ((LinearEquiv.funCongrLeft F F ε.symm).submoduleMap _)).trans_le
    (realModuleDim_mono (by rintro _ ⟨r, m, rfl⟩; exact (k _).1 (by simpa [comp_def])))⟩

variable [IsHard (lin F)] [γ.HasSections]

variable (X Y) in
theorem cl_inl (r : γ.RegularFrom b B) : γ.IsCycle (B.inl T) ∧ γ.cl (X.prod Y) (B.inl T) = Λ.pull (X.fst Y) (γ.cl X B) := by
  have E := γ.cl_empty Y
  obtain ⟨a, s⟩ := exists_regular ((isCycle r).outer E.1 (Set.disjoint_empty _) (liesOn_univ _) nofun) ((r.1.image2 Set.countable_univ _).union (by simp))
  have := cl_iso (X.prod Y) (iso_relabel (Equiv.prodPUnit Unit).symm _) (s.1.image _) s
  rw [(isCycle r).cl_outer X Y E.1 (Set.disjoint_empty _) (liesOn_univ _) nofun, E.2, Λ.box_def, map_one, mul_one,
    show Prod.map id _ '' _ = B.inl T by simp only [Problem.outer, Set.univ_unique, Set.image2_singleton_right, Set.image_empty, Set.union_empty, Set.image_image]; rfl] at this
  exact this.imp_left isCycle

variable (X Y) in
theorem cl_inr (r : γ.RegularFrom b B) : γ.IsCycle (B.inr T) ∧ γ.cl (Y.prod X) (B.inr T) = Λ.pull (Y.snd X) (γ.cl X B) := by
  have E := γ.cl_empty Y
  obtain ⟨a, s⟩ := exists_regular (E.1.outer (isCycle r) (Set.empty_disjoint _) nofun (liesOn_univ _)) (.union (by simp) (r.1.image2 Set.countable_univ _))
  have := cl_iso (Y.prod X) (iso_relabel (Equiv.prodPUnit Unit).symm _) (s.1.image _) s
  rw [E.1.cl_outer Y X (isCycle r) (Set.empty_disjoint _) nofun (liesOn_univ _), E.2, Λ.box_def, map_one, one_mul,
    show Prod.map id _ '' _ = B.inr T by simp only [Problem.outer, Set.univ_unique, Set.image2_singleton_right, Set.image_empty, Set.empty_union, Set.image_image]; rfl] at this
  exact this.imp_left isCycle

theorem tendsto_test [DecidableEq α] {I : Type} {l : Filter I} {μ} [NeZero b] (t : γ.Test (S := S) b μ) {W : Problem S F α} (r : γ.RegularFrom b W) {V : I → Problem S F α} (sub : ∀ s, V s ⊆ W)
    (lim : ∀ a, Tendsto (fun s => γ.dim (V s) a) l (𝓝 (γ.dim W a))) : Tendsto (fun s => μ (V s)) l (𝓝 (μ W)) := by
  have z {a : S.ι → ℝ} (l : ∀ k, (b : ℝ) ≤ a k) := ((Omega.Iso.of_eq (W := W) fun _ _ => rfl).gap γ r.1 r.1 (Germs.pos_of_high l)).1
  refine tendsto_const_nhds.congr_dist (by simpa using! ((Asymptotics.isLittleO_one_iff ℝ).1 ((t.near (l := l) (ρ := 1) (W := fun _ => W) (W' := V) (g := fun _ => 1)
    (fun a l ε p => .of_forall (by simp [z l, p.le])) fun a l ε p => ((lim a).eventually_le_const (lt_add_of_pos_right _ p)).mono fun s h => by
      beta_reduce
      rw [Germs.gap, z l, show Problem.comap 1 (V s) = V s from Set.EqOn.image_eq_self fun _ _ => Prod.ext rfl (Matrix.one_mulVec _), Set.union_eq_left.2 (sub s)]
      simp; linarith).2 fun a l ε p => .of_forall (by simp [r.2 a l, p.le]))).abs)

theorem multiplies_empty (p : Projection S T) : p.Multiplies γ (∅ : Problem S F Unit) 1 := ⟨1, fun {α} _ _ _ _ ε b N r => by
  have s : γ.RegularFrom (b + 1) (N.map odds) := (regular_copy _ r.1).2 (r.mono le_self_add)
  simp only [Projection.cross, show Problem.map _ (∅ : Problem S F Unit) = ∅ from Set.image_empty _, Set.image2_empty_left, Set.empty_union, Set.univ_unique, Set.image2_singleton_right, ite_true, one_mul]
  exact (cl_iso _ (iso_relabel (ε.symm.trans (.punitProd α)) _) (s.1.image _) s).imp_right (·.trans ((isCycle r).cl_copy _ _).2)⟩

omit [IsHard (lin F)] [γ.HasSections] in
theorem smooth_empty : SmoothOn T γ (∅ : Problem S F Unit) := by
  refine ⟨Set.countable_empty, nofun, ⟨1, ?_⟩, 1, ?_⟩ <;> rw [Problem.map, Set.image_empty] <;> exact multiplies_empty _

namespace SmoothOn
variable (h : SmoothOn T γ B)
include h

theorem flat : Flat γ B := Set.image_id B ▸ h.self.choose_spec.flat h.countable

theorem inl : Flat γ (B.inl T) := h.fst.choose_spec.flat h.countable

theorem all : SmoothOn T γ.all (B.map γ.emb) := by
  refine ⟨h.countable.image _, Set.forall_mem_image.2 h.spots, ?_, ?_⟩ <;> rw [show Problem.map γ.all.emb _ = _ from Set.image_id _]
  exacts [h.self, h.fst]

end SmoothOn

theorem cl_mem {W : Problem S F α} (r : γ.RegularFrom b W) : γ.cl X W ∈ γ.rational X := Submodule.subset_span ⟨_, _, W, r.1, isCycle r, rfl⟩

variable (T X) in
theorem span_stays {F' : Type} [OpField F'] [Algebra Qbar F'] {γ' : Germs F' R} (φ : γ.Hom γ') : Submodule.span ℝ (γ.cl X '' {B | Stays T φ B}) = γ.rational X := by
  refine le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 fun B h => cl_mem (SmoothOn.flat h.1).regular.choose_spec)) (Submodule.span_le.2 ?_)
  rintro _ ⟨α, _, W, c, h, rfl⟩
  obtain ⟨V, c, r, q⟩ := exists_unit X (exists_regular h c).choose_spec
  refine q ▸ Submodule.smul_mem _ _ ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun ℓ m => ?_)
  replace m (B) (h : Stays T φ B) := (Submodule.mem_dualAnnihilator _).1 m _ (Submodule.subset_span ⟨B, h, rfl⟩)
  exact eq_zero_of_smooth m ((γ.cl_empty X).2 ▸ m _ ⟨smooth_empty, by rw [Problem.map, Set.image_empty]; exact smooth_empty⟩) r

variable (T γ X) in
theorem span_smoothOn : Submodule.span ℝ (γ.cl X '' {B | SmoothOn T γ B}) = γ.rational X :=
  (Submodule.span_le.2 (Set.image_subset_iff.2 fun _ h => cl_mem (SmoothOn.flat h).regular.choose_spec)).antisymm
    ((span_stays T X γ.toAll).ge.trans (Submodule.span_mono (Set.image_mono fun _ => And.left)))

theorem map_mem (T : Blocks) {V : Type} [AddCommGroup V] [Module ℝ V] {A : Submodule ℝ V} (f : Λ X γ →ₗ[ℝ] V) (h : ∀ B, SmoothOn T γ B → f (γ.cl X B) ∈ A) {x} (m : x ∈ γ.rational X) : f x ∈ A :=
  (Submodule.span_le (p := A.comap f)).2 (Set.image_subset_iff.2 h) ((span_smoothOn T γ X).ge m)

theorem liesOn_copy (W : Problem S F α) {e : Site ↪ Site} {A} (h : ∀ s, e s ∈ A) : (W.map (copyAlong e)).LiesOn A :=
  Set.forall_mem_image.2 fun _ _ _ => (lies_copyAlong ..).mono (Set.range_subset_iff.2 h)

end GaussianVarieties.Product
