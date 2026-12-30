import Gln.GaussianModel.Varieties.MarkedSpace.Defs

noncomputable section
namespace GaussianVarieties.Marked
open GaussianCohomology MulOpposite Submodule
variable {Λ C C' J J' V V' V'' α β κ : Type} [Ring Λ] [Ring C] [Ring C'] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [AddCommGroup V''] [Module Λ V'']
  [Fintype α] [Fintype β]

namespace Conds

def map (ρ : C' → C) (W : Conds J C' α) : Conds J C α := Prod.map id (ρ ∘ ·) '' W

def ofTuple (s : Finset J) (w : Option J → C) (o : α → C) : Conds J C α := (fun j => (j, (o · * w j))) '' s.insertNone

omit [Ring C] [Ring C'] [Fintype α]
variable {W W' : Conds J C α} {s t : Finset J}

theorem uses_iff : W.Uses s ↔ W.Finite ∧ ∀ c ∈ W, c.1 ∈ s.insertNone :=
  ⟨fun h => ⟨h.1, fun | (none, _), _ => by simp | (some _, _), m => by simpa using h.2 m⟩, fun h => ⟨h.1, fun m => by simpa using h.2 _ m⟩⟩

theorem Uses.mono (h : W.Uses s) (l : s ⊆ t) : W.Uses t := ⟨h.1, fun m => l (h.2 m)⟩
theorem Uses.union (h : W.Uses s) (k : W'.Uses s) : Uses (W ∪ W') s := ⟨h.1.union k.1, Or.rec h.2 k.2⟩
theorem Uses.insert (h : W.Uses s) (f) : Uses (insert (none, f) W) s := ⟨h.1.insert _, Or.rec (by simp) h.2⟩
theorem Uses.map (h : W.Uses s) (ρ : C → C') : (W.map ρ).Uses s := uses_iff.2 ⟨h.1.image _, Set.forall_mem_image.2 (uses_iff.1 h).2⟩
theorem uses_ofTuple [Ring C] (w) (o : α → C) : (ofTuple s w o).Uses s := uses_iff.2 ⟨(Finset.finite_toSet _).image _, Set.forall_mem_image.2 fun _ => id⟩

theorem exists_uses (h : W.Finite) : ∃ s, W.Uses s := ⟨(h.image Prod.fst).toFinset.eraseNone, h, fun m => by simpa using ⟨_, m⟩⟩

end Conds

variable (x : Marked Λ C J V) (y : Marked Λ C J V') (z : Marked Λ C J V'') {W W' : Conds J C α} {s t : Finset J} {w : Option J → C} {v : V} {r : α → V}

@[simp] theorem form_apply (f : α → C) : x.form f r = ∑ a, x.act (op (f a)) (r a) := by simp [form]
@[simp] theorem mat_apply (g : Matrix α κ C) (b) : x.mat g r b = x.form (g · b) r := rfl
@[simp] theorem cond_none : x.cond none = ⊥ := rfl
@[simp] theorem cond_some (j : J) : x.cond j = x.mark j := rfl
@[simp] theorem part_none : x.part none = x.top := rfl
@[simp] theorem part_some (j : J) : x.part j = x.top ⊓ x.mark j := rfl
@[simp] theorem pi_act (c) (r : κ → V) (k) : (x.pi κ).act c r k = x.act c (r k) := rfl

theorem part_le (j) : x.part j ≤ x.top := by cases j <;> simp
theorem act_cond (c) : ∀ {j}, v ∈ x.cond j → x.act c v ∈ x.cond j | none => by simp +contextual | some _ => x.act_mark c
theorem act_part (c) : ∀ {j}, v ∈ x.part j → x.act c v ∈ x.part j | none => x.act_top c | some _ => And.imp (x.act_top c) (x.act_mark c)

theorem mem_sol : r ∈ x.sol W ↔ (∀ a, r a ∈ x.top) ∧ ∀ c ∈ W, x.form c.2 r ∈ x.cond c.1 := by simp [sol]
theorem mem_solve : v ∈ x.solve s w ↔ v ∈ x.top ∧ ∀ j ∈ s.insertNone, x.act (op (w j)) v ∈ x.cond j := by simp [solve]
theorem form_mem (f : α → C) (h : ∀ a, r a ∈ x.top) : x.form f r ∈ x.top := by rw [form_apply]; exact sum_mem fun a _ => x.act_top _ (h a)
theorem form_mul (f : α → C) (c) : x.form (f · * c) r = x.act (op c) (x.form f r) := by simp

theorem form_mat (g : Matrix α β C) (f) : x.form f (x.mat g r) = x.form (g.mulVec f) r := by
  simpa [Matrix.mulVec, dotProduct] using Finset.sum_comm

theorem mat_mul (g : Matrix α β C) (h : Matrix β κ C) : x.mat (g * h) = x.mat h ∘ₗ x.mat g := LinearMap.ext fun _ => funext fun _ => (x.form_mat ..).symm

@[simp] theorem mat_diagonal [DecidableEq α] (d : α → C) : x.mat (.diagonal d) r = fun a => x.act (op (d a)) (r a) := funext fun a => by
  rw [mat_apply, form_apply, Finset.sum_eq_single a] <;> simp +contextual

@[simp] theorem mat_one [DecidableEq α] : x.mat (1 : Matrix α α C) = .id := LinearMap.ext fun _ => (x.mat_diagonal _).trans (by simp)

theorem sol_union : x.sol (W ∪ W') = x.sol W ⊓ x.sol W' := by ext; simp only [mem_inf, mem_sol, Set.mem_union, or_imp, forall_and]; tauto
@[gcongr] theorem sol_anti (h : W ⊆ W') : x.sol W' ≤ x.sol W := inf_le_inf_left _ (iInf_le_iInf_of_subset h)
@[gcongr] theorem solve_anti (h : s ⊆ t) : x.solve t w ≤ x.solve s w := inf_le_inf_left _ (biInf_mono (Finset.insertNone.monotone h))
theorem sol_insert (f) : x.sol (insert (none, f) W) = x.sol W ⊓ (x.form f).ker := by ext; simp [mem_sol, -form_apply]; grind

theorem sol_along (ρ : C' →+* C) (W : Conds J C' α) : (x.along ρ).sol W = x.sol (W.map ρ) := by
  ext; simp only [mem_sol, Conds.map, Set.forall_mem_image]; rfl

theorem map_sol_tuple (o : α → C) : (x.sol (W ∪ .ofTuple s w o)).map (x.form o) = (x.sol W).map (x.form o) ⊓ x.solve s w := by
  ext; simp only [sol_union, mem_map, mem_inf, mem_sol, mem_solve, Conds.ofTuple, Set.forall_mem_image, form_mul]
  exact ⟨fun ⟨r, h, e⟩ => ⟨⟨r, h.1, e⟩, e ▸ ⟨x.form_mem o h.1.1, h.2.2⟩⟩, fun ⟨⟨r, h, e⟩, k⟩ => ⟨r, ⟨h, h.1, e ▸ k.2⟩, e⟩⟩

theorem sol_tuple : x.sol (.ofTuple s w fun _ : Unit => 1) = .pi .univ fun _ => x.solve s w := by
  ext; simp only [mem_sol, mem_pi, mem_solve, Conds.ofTuple, Set.forall_mem_image]; simp [Unique.forall_iff]

theorem ofKernels_act (c : C →+* Λ) (f : Option J → Λ) (h a v) : (ofKernels c f h).act a v = v * c a.unop := rfl
theorem mem_ofKernels_top (c : C →+* Λ) (f : Option J → Λ) (h v) : v ∈ (ofKernels c f h).top ↔ v * f none = 0 := .rfl
theorem mem_ofKernels_mark (c : C →+* Λ) (f : Option J → Λ) (h v j) : v ∈ (ofKernels c f h).mark j ↔ v * f j = 0 := .rfl
attribute [simp] ofKernels_act mem_ofKernels_top mem_ofKernels_mark

variable {x y z} {g : V →ₗ[Λ] V'} {g' : V' →ₗ[Λ] V''}

theorem Linear.comp (k : y.Linear z g') (h : x.Linear y g) : x.Linear z (g' ∘ₗ g) := fun c v => by simp [h c, k c]
theorem Linear.form (h : x.Linear y g) (f : α → C) : y.form f (g ∘ r) = g (x.form f r) := by simp [h _]

variable [Norm Λ] [Neumann Λ] {A A' B B' D : Submodule Λ V}

theorem finDim_of_le [FinDim Λ B] (h : A ≤ B) : FinDim Λ A := .of_injective _ (inclusion_injective h)

instance finDim_inf [FinDim Λ A] : FinDim Λ ↥(A ⊓ B) := finDim_of_le inf_le_left

def piEquiv (A : κ → Submodule Λ V) : Submodule.pi .univ A ≃ₗ[Λ] ∀ k, A k :=
  { toFun r k := ⟨_, r.2 k trivial⟩, invFun r := ⟨(r ·), fun k _ => (r k).2⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }

instance finDim_pi (A : α → Submodule Λ V) [∀ a, FinDim Λ (A a)] : FinDim Λ (Submodule.pi .univ A) := .of_injective _ (piEquiv A).injective

theorem rdim_submodule_pi_eq_sum (A : α → Submodule Λ V) [∀ a, FinDim Λ (A a)] : rdim Λ (Submodule.pi .univ A) = ∑ a, rdim Λ (A a) := by rw [realModuleDim_congr (piEquiv A), realModuleDim_pi]

theorem realDim_map_le₂ [FinDim Λ A] : rdim Λ (A.map g) ≤ rdim Λ A := by simp [← realModuleDim_inf_ker_add_map g A]

theorem realDim_map_eq₂ (h : ∀ v ∈ A, g v = 0 → v = 0) : rdim Λ (A.map g) = rdim Λ A := by
  rw [← LinearMap.range_domRestrict]; exact linearMapRealRank_of_injective ((injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (h v v.2 e))

theorem excess_eq_zero_of_le₂ (h : A ≤ B) : exc A B = 0 := by rw [exc, inf_of_le_left h, sub_self]
theorem excess_of_ge₃ (h : B ≤ A) : exc A B = rdim Λ A - rdim Λ B := by rw [exc, inf_of_le_right h]
theorem excess_le_rdim₂ : exc A B ≤ rdim Λ A := by simp [exc]
theorem excess_inf₃ : exc A (B ⊓ B') = exc A B + exc (A ⊓ B) B' := by rw [exc, exc, exc, inf_assoc]; ring

section
variable [FinDim Λ A]

theorem exc_ker_eq_rdim_map : exc A g.ker = rdim Λ (A.map g) := by simp [exc, ← realModuleDim_inf_ker_add_map g A]
theorem excess_eq_realDim_map_mkQ : exc A B = rdim Λ (A.map B.mkQ) := by rw [← exc_ker_eq_rdim_map, ker_mkQ]
@[simp] theorem excess_nonneg₅ : 0 ≤ exc A B := by simp [excess_eq_realDim_map_mkQ]
theorem excess_map_eq_excess_comap {B} : exc (A.map g) B = exc A (B.comap g) := by rw [excess_eq_realDim_map_mkQ, ← map_comp, ← exc_ker_eq_rdim_map, LinearMap.ker_comp, ker_mkQ]

@[gcongr] theorem excess_mono₄ (a : A' ≤ A) (b : B ≤ B') : exc A' B' ≤ exc A B :=
  have := finDim_of_le a
  le_trans (by rw [excess_eq_realDim_map_mkQ, excess_eq_realDim_map_mkQ]; exact realModuleDim_mono (map_mono a)) (show exc A B' ≤ _ from sub_le_sub_left (realModuleDim_mono (inf_le_inf_left _ b)) _)

theorem excess_inf_le₃ : exc A (B ⊓ B') ≤ exc A B + exc A B' := by grw [excess_inf₃, excess_mono₄ (inf_le_left : A ⊓ B ≤ A) le_rfl]

theorem excess_triangle₅ (B : Submodule Λ V) [FinDim Λ B] : exc A D ≤ exc A B + exc B D := by
  grw [excess_mono₄ le_rfl (inf_le_right : B ⊓ D ≤ D), excess_inf₃, excess_mono₄ (inf_le_right : A ⊓ B ≤ B) le_rfl]

theorem excess_map_le₄ : exc (A.map g) (B.map g) ≤ exc A B := excess_map_eq_excess_comap.trans_le (excess_mono₄ le_rfl (le_comap_map ..))
theorem rdim_le_add_excess₂ (B : Submodule Λ V) [FinDim Λ B] : rdim Λ A ≤ rdim Λ B + exc A B := by have := realModuleDim_mono (inf_le_right : A ⊓ B ≤ B); unfold exc; linarith

theorem excess_iInf_le₂ (s : Finset κ) (B : κ → Submodule Λ V) : exc A (⨅ k ∈ s, B k) ≤ ∑ k ∈ s, exc A (B k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [excess_eq_zero_of_le₂]
  | insert k s n h => grw [Finset.iInf_insert, Finset.sum_insert n, excess_inf_le₃, h]

theorem excess_pi₂ : exc (Submodule.pi .univ fun _ : α => A) (.pi .univ fun _ => B) = Fintype.card α * exc A B := by
  rw [exc, show (Submodule.pi .univ fun _ : α => A) ⊓ .pi .univ (fun _ => B) = .pi .univ fun _ => A ⊓ B by ext; simp [forall_and]]
  simp [rdim_submodule_pi_eq_sum, exc, mul_sub]

end

variable [FinDim Λ x.top] {ε η : ℝ}

instance : FinDim Λ (x.sol W) := finDim_inf
instance : FinDim Λ (x.solve s w) := finDim_inf
instance (j) : FinDim Λ (x.part j) := finDim_of_le (x.part_le j)
instance : FinDim Λ (x.pi α).top := finDim_pi _
instance (ρ : C' →+* C) : FinDim Λ (x.along ρ).top := ‹_›
instance (m : J' → J) : FinDim Λ (x.reindex m).top := ‹_›

theorem rdim_solve_eq_dim : rdim Λ (x.solve s w) = x.dim (.ofTuple s w fun _ : Unit => 1) := by rw [dim, sol_tuple, rdim_submodule_pi_eq_sum]; simp

theorem rdim_map_form_eq_dim_sub (o : α → C) : rdim Λ ((x.sol W).map (x.form o)) = x.dim W - x.dim (insert (none, o) W) := by rw [dim, dim, sol_insert, ← exc_ker_eq_rdim_map, exc]

theorem loss_nonneg : 0 ≤ x.loss y s g := Finset.sum_nonneg fun _ _ => excess_nonneg₅
theorem le_loss {j} (h : j ∈ s.insertNone) : exc ((x.part j).map g) (y.part j) ≤ x.loss y s g :=
  Finset.single_le_sum (f := fun j => exc ((x.part j).map g) (y.part j)) (fun _ _ => excess_nonneg₅) h
theorem loss_mono (h : s ⊆ t) : x.loss y s g ≤ x.loss y t g := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insertNone.monotone h) fun _ _ _ => excess_nonneg₅

theorem loss_comp [FinDim Λ y.top] : x.loss z s (g' ∘ₗ g) ≤ x.loss y s g + y.loss z s g' := by
  rw [loss, loss, loss, ← Finset.sum_add_distrib]; gcongr with j
  grw [map_comp, excess_triangle₅ ((y.part j).map g'), excess_map_le₄]

theorem Linear.exc_sol_le_card_mul_loss (h : x.Linear y g) (u : W.Uses s) : exc ((x.sol W).map (g.compLeft α)) (y.sol W) ≤ (Fintype.card α + W.ncard) * x.loss y s g := by
  have e : y.sol W = .pi .univ (fun _ => y.top) ⊓ ⨅ c ∈ u.1.toFinset, (y.cond c.1).comap (y.form c.2) := by simp only [Set.Finite.mem_toFinset, sol]
  grw [e, excess_inf_le₃, excess_iInf_le₂, add_mul]
  gcongr ?_ + ?_
  · grw [← le_loss (j := none) (by simp), ← excess_pi₂]
    exact excess_mono₄ (map_le_iff_le_comap.2 fun r m a _ => mem_map_of_mem (m.1 a trivial)) le_rfl
  · rw [Set.ncard_eq_toFinset_card _ u.1, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun ⟨j, f⟩ m => ?_
    rw [Set.Finite.mem_toFinset] at m
    rw [← excess_map_eq_excess_comap]
    have l : ((x.sol W).map (g.compLeft α)).map (y.form f) ≤ (x.top ⊓ x.cond j).map g := by
      rintro _ ⟨_, ⟨r, k, rfl⟩, rfl⟩
      exact ⟨_, ⟨x.form_mem f (x.mem_sol.1 k).1, (x.mem_sol.1 k).2 _ m⟩, (h.form f).symm⟩
    cases j with
    | none => exact (excess_eq_zero_of_le₂ (l.trans (by simp))).trans_le loss_nonneg
    | some j => exact (excess_mono₄ l inf_le_right).trans (le_loss (j := some j) (by simpa using u.2 m))

theorem Linear.excess_map_form_le (h : x.Linear y g) (u : W.Uses s) (o : α → C) :
    exc (((x.sol W).map (x.form o)).map g) ((y.sol W).map (y.form o)) ≤ (Fintype.card α + W.ncard) * x.loss y s g := by
  rw [← map_comp, show g ∘ₗ x.form o = y.form o ∘ₗ g.compLeft α from LinearMap.ext fun _ => (h.form o).symm, map_comp]
  exact excess_map_le₄.trans (h.exc_sol_le_card_mul_loss u)

theorem le_kernel {B : Submodule Λ V'} [FinDim Λ B] [FinDim Λ D] (h : A ≤ D) : rdim Λ A - rdim Λ B ≤ rdim Λ ↥(D ⊓ g.ker) + exc (A.map g) B := by
  have := finDim_of_le h
  linarith [realModuleDim_inf_ker_add_map g A, realModuleDim_mono (inf_le_inf_right g.ker h), rdim_le_add_excess₂ (A := A.map g) B]

theorem rdim_map_mat_eq_mul_mrank [Norm C] [Neumann C] (g : Matrix α β C) : rdim Λ ((x.pi α).top.map (x.mat g)) = rdim Λ x.top * mrank g := by
  rw [IsMatrixRank.eq (r := fun α _ _ _ g => rdim Λ ((x.pi α).top.map (x.mat g))) ⟨fun a b c => ?_, fun {ι κ μ ν} _ _ _ _ a b => ?_⟩ g, mat_one, map_id, pi_top, rdim_submodule_pi_eq_sum]
  · simp
  · rw [mat_mul, mat_mul, map_comp, map_comp]
    exact realDim_map_le₂.trans (realModuleDim_mono (map_mono (map_le_iff_le_comap.2 fun r m _ _ => x.form_mem _ (m · trivial))))
  · rw [← realModuleDim_prod, ← linearMapRealRank_of_injective (f := (LinearEquiv.sumArrowLequivProdArrow κ ν Λ V).symm.toLinearMap ∘ₗ
      .prodMap ((x.pi ι).top.map (x.mat a)).subtype ((x.pi μ).top.map (x.mat b)).subtype) (by simp [LinearMap.coe_prodMap]), linearMapRealRank]
    refine congrArg (fun A : Submodule Λ _ => rdim Λ A) (le_antisymm ?_ ?_)
    · rintro _ ⟨r, m, rfl⟩; exact ⟨(⟨_, r ∘ .inl, fun _ _ => m _ trivial, rfl⟩, ⟨_, r ∘ .inr, fun _ _ => m _ trivial, rfl⟩), by ext (k | k) <;> simp⟩
    · rintro _ ⟨⟨⟨_, r, m, rfl⟩, _, r', m', rfl⟩, rfl⟩; exact ⟨Sum.elim r r', Sum.rec m m', by ext (k | k) <;> simp⟩

theorem rdim_map_act_eq_mul_norm [Norm C] [Neumann C] (c : C) : rdim Λ (x.top.map (x.act (op c))) = rdim Λ x.top * ‖c‖ := by
  have := rdim_map_mat_eq_mul_mrank (x := x) (.diagonal fun _ : Unit => c)
  rw [show Submodule.map _ _ = .pi .univ fun _ => x.top.map (x.act (op c)) from le_antisymm ?_ fun r m => ?_, rdim_submodule_pi_eq_sum] at this
  · simpa using this
  · rintro _ ⟨r, m, rfl⟩ a _; exact ⟨r a, m a trivial, by rw [mat_diagonal]⟩
  · obtain ⟨v, m, e⟩ := m () trivial; exact ⟨fun _ => v, fun _ _ => m, by rw [mat_diagonal, e]⟩

end GaussianVarieties.Marked
