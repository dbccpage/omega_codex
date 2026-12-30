import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Columns

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms MulOpposite Filter Topology
open scoped ENNReal

variable {K : Lin} [Tensor K] [ValuedField K] {M N : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup N] [Module (Bop K)ᵐᵒᵖ N]
  {α : Type*} {A B C : Submodule (Bop K)ᵐᵒᵖ M}

theorem le_dim {n : ℕ} {x : Fin n → M} (h : ∀ i, x i ∈ A) : .ofReal (n - rk (colSpan (LinearMap.ker (combine K x)))) ≤ dim A := by
  rw [dim]; exact le_iSup_of_le n (le_iSup₂_of_le x h le_rfl)

theorem dim_le_iff {d : ℝ≥0∞} : dim A ≤ d ↔ ∀ (n : ℕ) (x : Fin n → M), (∀ i, x i ∈ A) → .ofReal (n - rk (colSpan (LinearMap.ker (combine K x)))) ≤ d := by
  simp only [dim, iSup_le_iff]

@[gcongr] theorem dim_mono (h : A ≤ B) : dim A ≤ dim B := dim_le_iff.2 fun _ _ m => le_dim fun i => h (m i)

theorem range_combine {ι : Type} [Fintype ι] (x : ι → M) : LinearMap.range (combine K x) = .span _ (.range x) := by
  ext y; rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨a, e⟩ => ⟨_, e⟩, fun ⟨a, e⟩ => ⟨fun i => (a i).unop, e⟩⟩

theorem dim_map_free {ι : Type} [Finite ι] (π : (ι → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] M) (U) :
    dim (Submodule.map π U) = .ofReal (exc (colSpan U) (colSpan (LinearMap.ker π))) := by
  have key {n} (v : Fin n → ι → Bop K) :
      n - rk (colSpan (LinearMap.ker (combine K fun i => π (v i)))) = exc (colSpan (.span _ (.range v))) (colSpan (LinearMap.ker π)) := by
    obtain ⟨F, h⟩ := exists_column_map (combine K v)
    rw [show (combine K fun i => π (v i)) = π ∘ₗ combine K v from LinearMap.ext (by simp), LinearMap.ker_comp, colSpan_comap h, ← range_combine,
      ← Submodule.map_top, colSpan_map h, F.rk_preimage]
    simp
  refine le_antisymm (dim_le_iff.2 fun n x m => ?_) ?_
  · choose v m e using m
    rw [← funext e, key]; gcongr; exact Submodule.span_le.2 (Set.range_subset_iff.2 m)
  classical
  have e : U = ⨆ s : Finset U, Submodule.span _ (Subtype.val '' (s : Set U)) :=
    le_antisymm (fun v m => Submodule.mem_iSup_of_mem {⟨v, m⟩} (by simp)) (iSup_le fun _ => Submodule.span_le.2 (Subtype.coe_image_subset ..))
  rw [e, colSpan_iSup, ← e]
  refine iSup_of_directed (p := fun X => ENNReal.ofReal (exc X _) ≤ _) (Monotone.directed_le fun s t l => by gcongr)
    (isClosed_le (ENNReal.continuous_ofReal.comp (by fun_prop)) continuous_const) fun s => ?_
  obtain ⟨n, v, r⟩ := (s.finite_toSet.image Subtype.val).fin_embedding
  rw [← r, ← key]
  exact le_dim fun i => ⟨_, Subtype.coe_image_subset _ _ (r.le ⟨i, rfl⟩), rfl⟩

@[simp] theorem dim_bot : dim (⊥ : Submodule (Bop K)ᵐᵒᵖ M) = 0 := by
  simpa [excess_eq_zero₂.2] using dim_map_free (0 : (Unit → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] M) ⊥

theorem dim_eq_rk_colSpan {ι : Type} [Finite ι] (A : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)) : dim A = .ofReal (rk (colSpan A)) := by
  simpa using dim_map_free .id A

theorem dim_le_of_fg {d : ℝ≥0∞} (h : ∀ B ≤ A, B.FG → dim B ≤ d) : dim A ≤ d := dim_le_iff.2 fun _ x m =>
  (le_dim fun i => Submodule.subset_span (Set.mem_range_self i)).trans
    (h _ (Submodule.span_le.2 (Set.range_subset_iff.2 m)) (Submodule.fg_span (Set.finite_range x)))

theorem dim_iSup_of_directed {A : α → Submodule (Bop K)ᵐᵒᵖ M} (h : Directed (· ≤ ·) A) : dim (⨆ a, A a) = ⨆ a, dim (A a) := by
  cases isEmpty_or_nonempty α
  · simp [iSup_of_empty]
  refine le_antisymm (dim_le_iff.2 fun n x m => ?_) (iSup_le fun a => dim_mono (le_iSup A a))
  choose a m using fun i => (Submodule.mem_iSup_of_directed A h).1 (m i)
  obtain ⟨b, l⟩ := h.finite_le a
  exact le_iSup_of_le b (le_dim fun i => l i (m i))

theorem dim_iSup_map {A : α → Submodule (Bop K)ᵐᵒᵖ M} (h : Directed (· ≤ ·) A) (f : M →ₗ[(Bop K)ᵐᵒᵖ] N) : dim (⨆ a, (A a).map f) = ⨆ a, dim ((A a).map f) :=
  dim_iSup_of_directed fun a b => (h a b).imp fun _ => .imp Submodule.map_mono Submodule.map_mono

@[elab_as_elim] theorem free_induction.{u} {M : Type u} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] {p : Submodule (Bop K)ᵐᵒᵖ M → Prop} (A)
    (free : ∀ (n : ℕ) (π : (Fin n → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] M), p (.map π ⊤))
    (sup : ∀ (α : Type u) [Nonempty α] (B : α → Submodule (Bop K)ᵐᵒᵖ M), Directed (· ≤ ·) B → (∀ a, p (B a)) → p (⨆ a, B a)) : p A := by
  classical
  have e : A = ⨆ s : Finset A, Submodule.span _ (Subtype.val '' (s : Set A)) :=
    le_antisymm (fun v m => Submodule.mem_iSup_of_mem {⟨v, m⟩} (by simp)) (iSup_le fun _ => Submodule.span_le.2 (Subtype.coe_image_subset ..))
  rw [e]
  refine sup _ _ (Monotone.directed_le fun s t l => by gcongr) fun s => ?_
  obtain ⟨n, v, r⟩ := (s.finite_toSet.image Subtype.val).fin_embedding
  rw [← r, ← range_combine, ← Submodule.map_top]; exact free ..

theorem dim_map_add (f : M →ₗ[(Bop K)ᵐᵒᵖ] N) (A) : dim (Submodule.map f A) + dim (A ⊓ LinearMap.ker f) = dim A := by
  induction A using free_induction with
  | free n π =>
    have l : colSpan (LinearMap.ker π) ≤ colSpan (LinearMap.ker (f ∘ₗ π)) := colSpan_mono (LinearMap.ker_le_ker_comp ..)
    rw [← Submodule.map_comp, Submodule.map_inf_eq_map_inf_comap, ← LinearMap.ker_comp, top_inf_eq]
    simp only [dim_map_free]
    rw [← ENNReal.ofReal_add (by simp) (by simp), colSpan_top, excess_of_ge₂ l, excess_of_ge₂ le_top, excess_of_ge₂ le_top, sub_add_sub_cancel]
  | sup α B d h =>
    rw [Submodule.map_iSup, d.iSup_inf_eq, dim_iSup_of_directed d, dim_iSup_map d,
      dim_iSup_of_directed (A := (B · ⊓ LinearMap.ker f)) fun a b => (d a b).imp fun _ => .imp (inf_le_inf_right _) (inf_le_inf_right _),
      ENNReal.iSup_add_iSup, iSup_congr h]
    exact fun a b => (d a b).imp fun c l => by gcongr; exacts [l.1, l.2]

theorem dim_map_le (f : M →ₗ[(Bop K)ᵐᵒᵖ] N) (A) : dim (Submodule.map f A) ≤ dim A := dim_map_add f A ▸ le_self_add

theorem dim_map_eq {f : M →ₗ[(Bop K)ᵐᵒᵖ] N} (h : ∀ x ∈ A, f x = 0 → x = 0) : dim (A.map f) = dim A := by
  rw [← dim_map_add f A, (Submodule.eq_bot_iff (A ⊓ _)).2 fun x m => h x m.1 m.2, dim_bot, add_zero]

theorem dim_map_ker (f : M →ₗ[(Bop K)ᵐᵒᵖ] N) (A) : dim (Submodule.map (LinearMap.ker f).mkQ A) = dim (A.map f) := by
  rw [← dim_map_eq (f := (LinearMap.ker f).liftQ f le_rfl) (by simp), ← Submodule.map_comp]; rfl

theorem dim_map_le_dim_map {N' : Type*} [AddCommGroup N'] [Module (Bop K)ᵐᵒᵖ N'] {f : M →ₗ[(Bop K)ᵐᵒᵖ] N} {g : M →ₗ[(Bop K)ᵐᵒᵖ] N'}
    (h : ∀ x ∈ A, g x = 0 → f x = 0) : dim (A.map f) ≤ dim (A.map g) := by
  have := (dim_map_le (.fst _ _ _) (A.map (f.prod g))).trans (dim_map_eq (f := .snd _ _ _) (by rintro _ ⟨x, m, rfl⟩ e; exact Prod.ext (h x m e) e)).ge
  rwa [← Submodule.map_comp, ← Submodule.map_comp] at this

@[simp] theorem dim_top (A : Submodule (Bop K)ᵐᵒᵖ M) : dim (⊤ : Submodule (Bop K)ᵐᵒᵖ A) = dim A := by
  rw [← dim_map_eq (f := A.subtype) (by simp), Submodule.map_subtype_top]

theorem dim_quot_add (A B : Submodule (Bop K)ᵐᵒᵖ M) : dim (A.map B.mkQ) + dim (A ⊓ B) = dim A := by simpa using dim_map_add B.mkQ A

theorem dim_quot_add_eq_sup (A B : Submodule (Bop K)ᵐᵒᵖ M) : dim (A.map B.mkQ) + dim B = dim (A ⊔ B) := by simpa using dim_quot_add (A ⊔ B) B

theorem dim_sup_add_inf (A B : Submodule (Bop K)ᵐᵒᵖ M) : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  rw [← dim_quot_add_eq_sup, add_right_comm, dim_quot_add]

theorem dim_sup_le (A B : Submodule (Bop K)ᵐᵒᵖ M) : dim (A ⊔ B) ≤ dim A + dim B := dim_sup_add_inf A B ▸ le_self_add

theorem dim_sup_of_disjoint (h : Disjoint A B) : dim (A ⊔ B) = dim A + dim B := by simp [← dim_sup_add_inf A B, h.eq_bot]

theorem dim_finsetSup_le (s : Finset α) (A : α → Submodule (Bop K)ᵐᵒᵖ M) : dim (s.sup A) ≤ ∑ a ∈ s, dim (A a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n h => grw [Finset.sup_cons, Finset.sum_cons, dim_sup_le, h]

theorem dim_iSup_le [Fintype α] (A : α → Submodule (Bop K)ᵐᵒᵖ M) : dim (⨆ a, A a) ≤ ∑ a, dim (A a) :=
  Finset.sup_univ_eq_iSup A ▸ dim_finsetSup_le _ A

theorem dim_iSup_of_indep [Fintype α] {A : α → Submodule (Bop K)ᵐᵒᵖ M} (h : iSupIndep A) : dim (⨆ a, A a) = ∑ a, dim (A a) := by
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s n e => rw [Finset.sup_cons, Finset.sum_cons, dim_sup_of_disjoint (h.supIndep' .univ s.subset_univ (Finset.mem_univ a) n), e]

theorem dim_prod (A : Submodule (Bop K)ᵐᵒᵖ M) (B : Submodule (Bop K)ᵐᵒᵖ N) : dim (A.prod B) = dim A + dim B := by
  rw [LinearMap.prod_eq_sup_map, dim_sup_of_disjoint (LinearMap.disjoint_inl_inr.mono LinearMap.map_le_range LinearMap.map_le_range),
    dim_map_eq (by simp), dim_map_eq (by simp)]

theorem dim_pi [Fintype α] {M : α → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module (Bop K)ᵐᵒᵖ (M a)] (A : ∀ a, Submodule (Bop K)ᵐᵒᵖ (M a)) :
    dim (Submodule.pi .univ A) = ∑ a, dim (A a) := by
  classical
  rw [← Submodule.iSup_map_single, dim_iSup_of_indep]
  · exact Finset.sum_congr rfl fun a _ => dim_map_eq (by simp)
  refine iSupIndep.mono (fun a => ?_) fun a => LinearMap.map_le_range
  simpa using LinearMap.disjoint_single_single (Bop K)ᵐᵒᵖ M {a} {a}ᶜ disjoint_compl_right

theorem dim_ne_top_of_fg (h : A.FG) : dim A ≠ ⊤ := by
  obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h
  rw [← range_combine, ← Submodule.map_top, dim_map_free]; simp

theorem dim_ne_top_of_le (h : dim B ≠ ⊤) (l : A ≤ B) : dim A ≠ ⊤ := ne_top_of_le_ne_top h (dim_mono l)

theorem dim_map_ne_top (h : dim A ≠ ⊤) (f : M →ₗ[(Bop K)ᵐᵒᵖ] N) : dim (A.map f) ≠ ⊤ := ne_top_of_le_ne_top h (dim_map_le f A)

theorem dim_sup_ne_top (a : dim A ≠ ⊤) (b : dim B ≠ ⊤) : dim (A ⊔ B) ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (dim_sup_le A B)

theorem realModuleDim_nonneg₂ (A : Submodule (Bop K)ᵐᵒᵖ M) : 0 ≤ realModuleDim₂ A := ENNReal.toReal_nonneg

@[simp] theorem realModuleDim_bot : realModuleDim₂ (⊥ : Submodule (Bop K)ᵐᵒᵖ M) = 0 := by simp [realModuleDim₂]

theorem ofReal_realModuleDim (h : dim A ≠ ⊤) : ENNReal.ofReal (realModuleDim₂ A) = dim A := ENNReal.ofReal_toReal h

theorem realModuleDim_mono₂ (h : dim B ≠ ⊤) (l : A ≤ B) : realModuleDim₂ A ≤ realModuleDim₂ B := ENNReal.toReal_mono h (dim_mono l)

theorem realModuleDim_map_add_ker (h : dim A ≠ ⊤) (f : M →ₗ[(Bop K)ᵐᵒᵖ] N) : realModuleDim₂ (A.map f) + realModuleDim₂ (A ⊓ LinearMap.ker f) = realModuleDim₂ A := by
  rw [realModuleDim₂, realModuleDim₂, ← ENNReal.toReal_add (dim_map_ne_top h f) (dim_ne_top_of_le h inf_le_left), dim_map_add, realModuleDim₂]

theorem rdim_map_mkQ_add_rdim_inf (h : dim A ≠ ⊤) (B : Submodule (Bop K)ᵐᵒᵖ M) : realModuleDim₂ (A.map B.mkQ) + realModuleDim₂ (A ⊓ B) = realModuleDim₂ A := by
  simpa using realModuleDim_map_add_ker h B.mkQ

theorem realModuleDim_sup_add_inf₂ (a : dim A ≠ ⊤) (b : dim B ≠ ⊤) : realModuleDim₂ (A ⊔ B) + realModuleDim₂ (A ⊓ B) = realModuleDim₂ A + realModuleDim₂ B := by
  rw [realModuleDim₂, realModuleDim₂, ← ENNReal.toReal_add (dim_sup_ne_top a b) (dim_ne_top_of_le a inf_le_left), dim_sup_add_inf, ENNReal.toReal_add a b]; rfl

end SteinbergRankThree.Lam
