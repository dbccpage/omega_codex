import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Rough Submodule

section

variable {R U V W α β γ : Type} [Ring R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Fintype α] [Fintype β]

def mat (u : γ → α → U →ₗ[R] V) : (α → U) →ₗ[R] γ → V := .pi fun j => ∑ i, u j i ∘ₗ .proj (φ := fun _ => U) i

@[simp] theorem mat_apply (u : γ → α → U →ₗ[R] V) (v j) : mat u v j = ∑ i, u j i (v i) := by simp [mat]

open Classical in
def entries (f : (α → U) →ₗ[R] γ → V) (j : γ) (i : α) : U →ₗ[R] V := .proj (φ := fun _ => V) j ∘ₗ f ∘ₗ .single R (fun _ => U) i

@[simp] theorem entries_mat (u : γ → α → U →ₗ[R] V) : entries (mat u) = u := by
  classical
  ext j i v; simp [entries, Pi.single_apply, apply_ite]

@[simp] theorem mat_entries (f : (α → U) →ₗ[R] γ → V) : mat (entries f) = f := by
  classical
  refine LinearMap.ext fun v => funext fun j => ?_
  conv_rhs => rw [← univ_sum_single v]
  simp [entries]

theorem mat_comp (v : γ → β → V →ₗ[R] W) (u : β → α → U →ₗ[R] V) : mat v ∘ₗ mat u = mat fun k i => ∑ j, v k j ∘ₗ u j i :=
  LinearMap.ext fun _ => funext fun _ => by simpa using sum_comm

theorem range_mat (u : γ → α → U →ₗ[R] V) : (mat u).range = ⨆ i, (LinearMap.pi (u · i)).range := by
  classical
  refine le_antisymm ?_ (iSup_le fun i => ?_) <;> rintro _ ⟨v, rfl⟩
  · convert sum_mem_iSup (p := fun i => (LinearMap.pi (u · i)).range) fun i => ⟨v i, rfl⟩; ext; simp
  · exact ⟨Pi.single i v, funext fun _ => by simp [Pi.single_apply, apply_ite]⟩

theorem range_mat_sum (u : γ → α → U →ₗ[R] V) (v : γ → β → U →ₗ[R] V) : (mat fun j => Sum.elim (u j) (v j)).range = (mat u).range ⊔ (mat v).range := by
  simp only [range_mat, iSup_sum]; rfl

end

section

variable {K U V W : Type} [OpField K] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [IsLat K U] [IsLat K V] [IsLat K W]

theorem exists_hull (A : Submodule Kᵐᵒᵖ U) : ∃ p : U →ₗ[Kᵐᵒᵖ] U, A ≤ p.range ∧ ex p.range A = 0 := by
  have s : Saturated (Rk.closure A) := Rk.closed_closure A
  obtain ⟨p, k⟩ : ∃ p : U →ₗ[Kᵐᵒᵖ] U, LinearMap.IsProj (Rk.closure A) p := by
    have h := s.fg; generalize Rk.closure A = A at h ⊢
    have := IsLat.of_fg h
    obtain ⟨p, e⟩ := Free.exists_extension A.injective_subtype id (fun _ _ => rfl) fun _ _ => rfl
    exact ⟨A.subtype ∘ₗ p, fun x => (p x).2, fun x m => congr($(e ⟨x, m⟩).1)⟩
  exact ⟨p, by rw [k.range]; exact ⟨Rk.le_closure A, by simp [ex, Gauge.real]⟩⟩

theorem exists_through {f : U →ₗ[Kᵐᵒᵖ] W} {g : V →ₗ[Kᵐᵒᵖ] W} (z : ex f.range g.range = 0) : ∃ t, g ∘ₗ t = f :=
  (Module.projective_lifting_property g.rangeRestrict (f.codRestrict _ fun x => saturated_iff_fg.2 (fg_range g) (Rk.real_eq_zero_iff.1 z) ⟨x, rfl⟩)
    g.surjective_rangeRestrict).imp fun _ e => LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun e x)

theorem null_trans {A B C : Submodule Kᵐᵒᵖ U} (x : ex A B = 0) (y : ex B C = 0) : ex A C = 0 := ((ex_triangle A B C).trans (by simp [x, y])).antisymm (ex_nonneg ..)

end

variable {P κ α β : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {w w' w'' : ℝ}
  {a b c : Deg H} (f : Rough.Copy w M M') [Fintype κ] [Fintype α] [Fintype β]

def limAll (u : (α → M.obj a) →ₗ[Y.Cᵐᵒᵖ] β → M.obj b) : (α → M'.obj a) →ₗ[Y'.Cᵐᵒᵖ] β → M'.obj b := mat fun j i => f.lim a b (entries u j i)

theorem limAll_mat (u : β → α → M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b) : limAll f (mat u) = mat fun j i => f.lim a b (u j i) := by rw [limAll, entries_mat]

theorem limAll_comp (p : IsConvex a.1) (q : IsConvex b.1) (u : (α → M.obj a) →ₗ[Y.Cᵐᵒᵖ] β → M.obj b) (v : _ →ₗ[Y.Cᵐᵒᵖ] κ → M.obj c) :
    limAll f (v ∘ₗ u) = limAll f v ∘ₗ limAll f u := by
  rw [← mat_entries u, ← mat_entries v]; simp only [mat_comp, limAll_mat, map_sum, f.comp p q]

variable [∀ a, IsLat Y.C (M.obj a)] {U V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)}

theorem subspaceCopy_le_of_excess_eq_zero (z : ex U V = 0) : copied f U ≤ copied f V := iSup₂_le fun u x => le_iSup₂_of_le u (null_trans x z) le_rfl

theorem subspaceCopy_mono (l : U ≤ V) : copied f U ≤ copied f V := subspaceCopy_le_of_excess_eq_zero f (Rk.real_eq_zero l)

theorem subspaceCopy_range (p : IsConvex a.1) (q : IsConvex b.1) (u : (α → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj b) : copied f u.range = (limAll f u).range := by
  have le {a} (p : IsConvex a.1) {a'} (q : IsConvex a'.1) {α β} [Fintype α] [Fintype β] {u : (α → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj b} {v : (β → M.obj a') →ₗ[Y.Cᵐᵒᵖ] _}
      (z : ex u.range v.range = 0) : (limAll f u).range ≤ (limAll f v).range := by
    obtain ⟨t, rfl⟩ := exists_through z
    rw [limAll_comp f p q]; exact LinearMap.range_comp_le_range ..
  refine le_antisymm (iSup₂_le fun v z => ?_) ?_
  · simpa only [limAll_mat, range_mat, iSup_const] using le q p (u := mat fun j (_ : Unit) => v j) (v := u) (by rwa [range_mat, iSup_const])
  obtain ⟨v, l, z⟩ := exists_hull u.range
  refine (le p q (Rk.real_eq_zero l)).trans ((range_mat _).trans_le (iSup_le fun i => le_iSup₂_of_le (entries v · i) (null_trans (Rk.real_eq_zero ?_) z) le_rfl))
  conv_rhs => rw [← mat_entries v, range_mat]
  exact le_iSup_of_le i le_rfl

theorem exists_le_range_excess_eq_zero (p : IsConvex a.1) (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) :
    ∃ u : (κ → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj a, V ≤ u.range ∧ ex u.range V = 0 ∧ copied f V = (limAll f u).range :=
  (exists_hull V).imp fun u h => ⟨h.1, h.2, ((subspaceCopy_mono f h.1).antisymm (subspaceCopy_le_of_excess_eq_zero f h.2)).trans (subspaceCopy_range f p p u)⟩

theorem subspaceCopy_map (p : IsConvex a.1) (q : IsConvex b.1) (u : (κ → M.obj a) →ₗ[Y.Cᵐᵒᵖ] β → M.obj b) (V) : copied f (map u V) = (copied f V).map (limAll f u) := by
  obtain ⟨v, l, z, e⟩ := exists_le_range_excess_eq_zero f p V
  rw [e, ← LinearMap.range_comp, ← limAll_comp f p p, ← subspaceCopy_range f p q, LinearMap.range_comp]
  exact (subspaceCopy_mono f (map_mono l)).antisymm (subspaceCopy_le_of_excess_eq_zero f (((ex_map_le ..).trans z.le).antisymm (ex_nonneg ..)))

theorem subspaceCopy_bot (p : IsConvex a.1) : copied f (⊥ : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) = ⊥ := by
  simpa only [limAll_mat, range_mat, iSup_of_empty] using subspaceCopy_range f p p (mat fun (_ : κ) (_ : Empty) => 0)

theorem subspaceCopy_sup (p : IsConvex a.1) (U V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) : copied f (U ⊔ V) = copied f U ⊔ copied f V := by
  refine le_antisymm ?_ (sup_le (subspaceCopy_mono f le_sup_left) (subspaceCopy_mono f le_sup_right))
  obtain ⟨u, x, -, e⟩ := exists_le_range_excess_eq_zero f p U; obtain ⟨v, y, -, k⟩ := exists_le_range_excess_eq_zero f p V
  refine (subspaceCopy_mono f (V := (mat fun j => Sum.elim (entries u j) (entries v j)).range) ?_).trans ?_
  · rw [range_mat_sum, mat_entries, mat_entries]; exact sup_le_sup x y
  · rw [subspaceCopy_range f p p, limAll_mat, e, k]; simp only [limAll, range_mat, iSup_sum]; rfl

theorem subspaceCopy_iSup {I : Type} [Finite I] (p : IsConvex a.1) (V : I → Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) : copied f (⨆ i, V i) = ⨆ i, copied f (V i) := by
  have := Fintype.ofFinite I
  simpa only [sup_univ_eq_iSup] using! apply_sup_eq_sup_comp (s := univ) (f := V) (copied f) (subspaceCopy_sup f p) (subspaceCopy_bot f p)

variable [∀ a, IsLat Y'.C (M'.obj a)]

theorem length_subspaceCopy (p : IsConvex a.1) (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) : dm (copied f V) = w * dm V := by
  obtain ⟨u, l, z, e⟩ := exists_le_range_excess_eq_zero f p V
  rw [ex_of_le l, sub_eq_zero, ← mat_entries u] at z
  rw [e, ← z]; exact f.rank (fun j i => ModuleCat.ofHom (entries u j i)) (fun _ => p) fun _ => p

theorem excess_subspaceCopy (p : IsConvex a.1) (U V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) : ex (copied f U) (copied f V) = w * ex U V := by
  rw [ex_eq', ex_eq' U, ← subspaceCopy_sup f p, length_subspaceCopy f p, length_subspaceCopy f p, mul_sub]

theorem subspaceCopy_subspaceCopy (p : IsConvex a.1) (g : Rough.Copy w' M' M₁) (k : Rough.Copy w'' M M₁) (e : ∀ u, k.lim a a u = g.lim a a (f.lim a a u))
    (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) : copied g (copied f V) = copied k V := by
  obtain ⟨u, l, z, h⟩ := exists_le_range_excess_eq_zero f p V
  rw [h, (subspaceCopy_mono k l).antisymm (subspaceCopy_le_of_excess_eq_zero k z), subspaceCopy_range g p p, subspaceCopy_range k p p, limAll.eq_1 f, limAll_mat, limAll]; simp only [e]

end FormsAsCovers.Summit.Products.First
