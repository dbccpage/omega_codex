import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Defs
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Lattice
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Linarith
noncomputable section
namespace SteinbergRankThree.Isogeny
open scoped ENNReal
open LinearMap (ker range)

variable {R M N P : Type} [Ring R] [HasDim R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {α : Type*} {ι : Type} {A B C D : Submodule R M}

@[simp] theorem dim_bot : dim (⊥ : Submodule R M) = 0 :=
  (ENNReal.add_right_inj (dim_ne_top_of_fg (Submodule.fg_bot (R := R) (M := M)))).1 (by simpa using dim_map_add .id (⊥ : Submodule R M))

theorem dim_quot_add (A B : Submodule R M) : dim (A.map B.mkQ) + dim (A ⊓ B) = dim A := by simpa using dim_map_add B.mkQ A

@[gcongr] theorem dim_mono (h : A ≤ B) : dim A ≤ dim B := by rw [← dim_quot_add B A, inf_of_le_right h]; exact le_add_self

theorem dim_map_le (f : M →ₗ[R] N) (A : Submodule R M) : dim (A.map f) ≤ dim A := dim_map_add f A ▸ le_self_add

theorem dim_map_eq {f : M →ₗ[R] N} (h : ∀ x ∈ A, f x = 0 → x = 0) : dim (A.map f) = dim A := by
  rw [← dim_map_add f A, (Submodule.eq_bot_iff (A ⊓ _)).2 fun x m => h x m.1 m.2, dim_bot, add_zero]

theorem dim_map_le_dim_map {f : M →ₗ[R] N} {g : M →ₗ[R] P} (h : ∀ x ∈ A, g x = 0 → f x = 0) : dim (A.map f) ≤ dim (A.map g) := by
  have := (dim_map_le (.fst _ _ _) (A.map (f.prod g))).trans (dim_map_eq (f := .snd _ _ _) (by rintro _ ⟨x, m, rfl⟩ e; exact Prod.ext (h x m e) e)).ge
  rwa [← Submodule.map_comp, ← Submodule.map_comp] at this

@[simp] theorem dim_top (A : Submodule R M) : dim (⊤ : Submodule R A) = dim A := by
  rw [← dim_map_eq (f := A.subtype) (by simp), Submodule.map_subtype_top]

theorem dim_sup_add_inf (A B : Submodule R M) : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  rw [← dim_quot_add (A ⊔ B) B, ← dim_quot_add A B, add_right_comm]; simp

theorem dim_sup_le (A B : Submodule R M) : dim (A ⊔ B) ≤ dim A + dim B := dim_sup_add_inf A B ▸ le_self_add

theorem dim_sup_of_disjoint (h : Disjoint A B) : dim (A ⊔ B) = dim A + dim B := by simp [← dim_sup_add_inf A B, h.eq_bot]

theorem dim_finsetSup_le (s : Finset α) (A : α → Submodule R M) : dim (s.sup A) ≤ ∑ a ∈ s, dim (A a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n h => grw [Finset.sup_cons, Finset.sum_cons, dim_sup_le, h]

theorem dim_iSup_of_indep [Fintype α] {A : α → Submodule R M} (h : iSupIndep A) : dim (⨆ a, A a) = ∑ a, dim (A a) := by
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s n e => rw [Finset.sup_cons, Finset.sum_cons, dim_sup_of_disjoint (h.supIndep' .univ s.subset_univ (Finset.mem_univ a) n), e]

theorem dim_iSup_of_directed {A : α → Submodule R M} (h : Directed (· ≤ ·) A) : dim (⨆ a, A a) = ⨆ a, dim (A a) := by
  cases isEmpty_or_nonempty α
  · simp [iSup_of_empty]
  refine le_antisymm (dim_le_of_fg ?_) (iSup_le fun a => dim_mono (le_iSup A a))
  rintro _ l ⟨s, rfl⟩
  choose a m using fun x : s => (Submodule.mem_iSup_of_directed A h).1 (Submodule.span_le.1 l x.2)
  obtain ⟨b, l⟩ := h.finite_le a
  exact le_iSup_of_le b (dim_mono (Submodule.span_le.2 fun x k => l ⟨x, k⟩ (m ⟨x, k⟩)))

theorem dim_prod (A : Submodule R M) (B : Submodule R N) : dim (A.prod B) = dim A + dim B := by
  rw [LinearMap.prod_eq_sup_map, dim_sup_of_disjoint (LinearMap.disjoint_inl_inr.mono LinearMap.map_le_range LinearMap.map_le_range),
    dim_map_eq (by simp), dim_map_eq (by simp)]

theorem dim_pi [Fintype ι] {M : ι → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] (A : ∀ a, Submodule R (M a)) :
    dim (Submodule.pi .univ A) = ∑ a, dim (A a) := by
  classical
  rw [← Submodule.iSup_map_single, dim_iSup_of_indep]
  · exact Finset.sum_congr rfl fun a _ => dim_map_eq (by simp)
  refine iSupIndep.mono (fun a => ?_) fun a => LinearMap.map_le_range
  simpa using LinearMap.disjoint_single_single R M {a} {a}ᶜ disjoint_compl_right

class FinDim (A : Submodule R M) : Prop where
  ne_top : dim A ≠ ⊤

variable (R M) in
class FinMod : Prop where
  top : FinDim (⊤ : Submodule R M)

@[simp] theorem dim_ne_top (A : Submodule R M) [FinDim A] : dim A ≠ ⊤ := FinDim.ne_top
theorem FinDim.of_dim_le {d} (l : dim A ≤ d) (h : d ≠ ⊤ := by simp) : FinDim A := ⟨ne_top_of_le_ne_top h l⟩
theorem FinDim.of_le [FinDim B] (l : A ≤ B) : FinDim A := .of_dim_le (dim_mono l)
theorem FinDim.of_fg (h : A.FG) : FinDim A := ⟨dim_ne_top_of_fg h⟩
theorem FinDim.of_map (f : M →ₗ[R] N) [FinDim (A.map f)] (h : ∀ x ∈ A, f x = 0 → x = 0) : FinDim A := .of_dim_le (dim_map_eq h).ge

instance (priority := 1100) FinMod.finDim [h : FinMod R M] : FinDim A := have := h.top; .of_le le_top
instance : FinDim (⊥ : Submodule R M) := ⟨by simp⟩
instance FinDim.inf_left [FinDim A] : FinDim (A ⊓ B) := .of_le inf_le_left
instance FinDim.inf_right [FinDim B] : FinDim (A ⊓ B) := .of_le inf_le_right
instance [FinDim A] [FinDim B] : FinDim (A ⊔ B) := .of_dim_le (dim_sup_le A B)
instance [FinDim A] (f : M →ₗ[R] N) : FinDim (A.map f) := .of_dim_le (dim_map_le f A)
instance [FinMod R M] (f : M →ₗ[R] N) : FinDim (range f) := Submodule.map_top f ▸ inferInstance
instance (s : Finset α) (A : α → Submodule R M) [∀ a, FinDim (A a)] : FinDim (s.sup A) := .of_dim_le (dim_finsetSup_le s A)
instance [Fintype α] (A : α → Submodule R M) [∀ a, FinDim (A a)] : FinDim (⨆ a, A a) := Finset.sup_univ_eq_iSup A ▸ inferInstance
instance [h : Nonempty α] (A : α → Submodule R M) [∀ a, FinDim (A a)] : FinDim (⨅ a, A a) := .of_le (iInf_le A h.some)
instance (B : Submodule R N) [FinDim A] [FinDim B] : FinDim (A.prod B) := .of_dim_le (dim_prod A B).le
instance [Finite ι] {M : ι → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] (A : ∀ a, Submodule R (M a)) [∀ a, FinDim (A a)] :
    FinDim (Submodule.pi .univ A) := have := Fintype.ofFinite ι; .of_dim_le (dim_pi A).le

instance (priority := 100) FinMod.of_finite [h : Module.Finite R M] : FinMod R M := ⟨.of_fg h.1⟩
instance [FinDim A] : FinMod R A := ⟨⟨by rw [dim_top]; simp⟩⟩
instance [FinMod R M] : FinMod R (M ⧸ A) := ⟨A.range_mkQ ▸ inferInstance⟩
instance [FinMod R M] [FinMod R N] : FinMod R (M × N) := ⟨by rw [← Submodule.prod_top]; infer_instance⟩
instance FinMod.pi [Finite ι] {M : ι → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] [∀ a, FinMod R (M a)] : FinMod R (∀ a, M a) :=
  ⟨by rw [← Submodule.pi_top .univ]; infer_instance⟩
instance [Finite ι] [FinMod R M] : FinMod R (ι → M) := .pi

@[simp] theorem realDim_nonneg (A : Submodule R M) : 0 ≤ realDim A := ENNReal.toReal_nonneg
@[simp] theorem realDim_bot : realDim (⊥ : Submodule R M) = 0 := by simp [realDim]
@[simp] theorem realDim_top (A : Submodule R M) : realDim (⊤ : Submodule R A) = realDim A := by simp [realDim]
@[simp] theorem ofReal_realDim (A : Submodule R M) [FinDim A] : ENNReal.ofReal (realDim A) = dim A := ENNReal.ofReal_toReal (by simp)
@[gcongr] theorem realDim_mono [FinDim B] (l : A ≤ B) : realDim A ≤ realDim B := ENNReal.toReal_mono (by simp) (dim_mono l)

theorem realDim_le_iff [FinDim A] {d : ℝ} (h : 0 ≤ d) : realDim A ≤ d ↔ dim A ≤ .ofReal d := (ENNReal.le_ofReal_iff_toReal_le (by simp) h).symm

theorem realDim_map_add_realDim_inf_ker (f : M →ₗ[R] N) (A : Submodule R M) [FinDim A] : realDim (A.map f) + realDim (A ⊓ ker f) = realDim A := by
  rw [realDim, realDim, ← ENNReal.toReal_add (by simp) (by simp), dim_map_add, realDim]

theorem realDim_range_add_ker [FinMod R M] (f : M →ₗ[R] N) : realDim (range f) + realDim (ker f) = realDim (⊤ : Submodule R M) := by simpa using realDim_map_add_realDim_inf_ker f ⊤

theorem realDim_map_le (f : M →ₗ[R] N) (A : Submodule R M) [FinDim A] : realDim (A.map f) ≤ realDim A := ENNReal.toReal_mono (by simp) (dim_map_le f A)
theorem realDim_map_eq {f : M →ₗ[R] N} (h : ∀ x ∈ A, f x = 0 → x = 0) : realDim (A.map f) = realDim A := congrArg _ (dim_map_eq h)
theorem realDim_map_of_injective {f : M →ₗ[R] N} (h : Function.Injective f) (A : Submodule R M) : realDim (A.map f) = realDim A :=
  realDim_map_eq fun _ _ => (map_eq_zero_iff f h).1

theorem realDim_comap_of_injective {f : N →ₗ[R] M} (h : Function.Injective f) (A : Submodule R M) : realDim (A.comap f) = realDim (range f ⊓ A) := by
  rw [← realDim_map_of_injective h, Submodule.map_comap_eq]

theorem realDim_congr (e : M ≃ₗ[R] N) : realDim (⊤ : Submodule R M) = realDim (⊤ : Submodule R N) := by
  simp [← realDim_map_of_injective (f := e.toLinearMap) e.injective]

theorem realDim_map_le_realDim_map {f : M →ₗ[R] N} {g : M →ₗ[R] P} [FinDim (A.map g)] (h : ∀ x ∈ A, g x = 0 → f x = 0) : realDim (A.map f) ≤ realDim (A.map g) :=
  ENNReal.toReal_mono (by simp) (dim_map_le_dim_map h)

theorem realDim_map_eq_realDim_map {f : M →ₗ[R] N} {g : M →ₗ[R] P} (h : ∀ x ∈ A, f x = 0 ↔ g x = 0) : realDim (A.map f) = realDim (A.map g) :=
  congrArg _ ((dim_map_le_dim_map fun x m => (h x m).2).antisymm (dim_map_le_dim_map fun x m => (h x m).1))

theorem realDim_sup_add_realDim_inf (A B : Submodule R M) [FinDim A] [FinDim B] : realDim (A ⊔ B) + realDim (A ⊓ B) = realDim A + realDim B := by
  simpa [realDim, ENNReal.toReal_add] using congrArg ENNReal.toReal (dim_sup_add_inf A B)

theorem realDim_sup_le (A B : Submodule R M) : realDim (A ⊔ B) ≤ realDim A + realDim B :=
  ENNReal.toReal_le_add' (dim_sup_le A B) (eq_top_mono (dim_mono le_sup_left)) (eq_top_mono (dim_mono le_sup_right))

theorem realDim_sup_of_disjoint [FinDim A] [FinDim B] (h : Disjoint A B) : realDim (A ⊔ B) = realDim A + realDim B := by simp [← realDim_sup_add_realDim_inf A B, h.eq_bot]

theorem realDim_finsetSup_le (s : Finset α) (A : α → Submodule R M) : realDim (s.sup A) ≤ ∑ a ∈ s, realDim (A a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n h => grw [Finset.sup_cons, Finset.sum_cons, realDim_sup_le, h]

theorem realDim_iSup_le [Fintype α] (A : α → Submodule R M) : realDim (⨆ a, A a) ≤ ∑ a, realDim (A a) := Finset.sup_univ_eq_iSup A ▸ realDim_finsetSup_le _ A

theorem realDim_iSup_of_indep [Fintype α] {A : α → Submodule R M} [∀ a, FinDim (A a)] (h : iSupIndep A) : realDim (⨆ a, A a) = ∑ a, realDim (A a) := by
  simp [realDim, dim_iSup_of_indep h, ENNReal.toReal_sum]

theorem realDim_prod (A : Submodule R M) (B : Submodule R N) [FinDim A] [FinDim B] : realDim (A.prod B) = realDim A + realDim B := by
  simp [realDim, dim_prod, ENNReal.toReal_add]

theorem realDim_pi [Fintype ι] {M : ι → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] (A : ∀ a, Submodule R (M a)) [∀ a, FinDim (A a)] :
    realDim (Submodule.pi .univ A) = ∑ a, realDim (A a) := by simp [realDim, dim_pi, ENNReal.toReal_sum]

theorem realDim_top_fun [Finite ι] [FinMod R M] : realDim (⊤ : Submodule R (ι → M)) = Nat.card ι * realDim (⊤ : Submodule R M) := by
  have := Fintype.ofFinite ι
  rw [← Submodule.pi_top .univ, realDim_pi]; simp

theorem FinDim.of_directed {A : α → Submodule R M} [∀ a, FinDim (A a)] (h : Directed (· ≤ ·) A) {d : ℝ} (l : ∀ a, realDim (A a) ≤ d) : FinDim (⨆ a, A a) :=
  .of_dim_le ((dim_iSup_of_directed h).trans_le (iSup_le fun a => (ofReal_realDim _).ge.trans (ENNReal.ofReal_le_ofReal (l a))))

theorem realDim_iSup_of_directed {A : α → Submodule R M} [∀ a, FinDim (A a)] (h : Directed (· ≤ ·) A) : realDim (⨆ a, A a) = ⨆ a, realDim (A a) := by
  simp [realDim, dim_iSup_of_directed h, ENNReal.toReal_iSup]

theorem realDim_iSup_le_of_directed [Nonempty α] {A : α → Submodule R M} [∀ a, FinDim (A a)] (h : Directed (· ≤ ·) A) {d : ℝ} (l : ∀ a, realDim (A a) ≤ d) :
    realDim (⨆ a, A a) ≤ d := (realDim_iSup_of_directed h).trans_le (ciSup_le l)

theorem exists_lt_realDim_of_directed [Nonempty α] {A : α → Submodule R M} [∀ a, FinDim (A a)] (h : Directed (· ≤ ·) A) {d : ℝ} (l : d < realDim (⨆ a, A a)) :
    ∃ a, d < realDim (A a) := by contrapose! l; exact realDim_iSup_le_of_directed h l

theorem exists_fg_lt_realDim {d : ℝ} (l : d < realDim A) : ∃ B ≤ A, B.FG ∧ d < realDim B := by
  contrapose! l
  have p : 0 ≤ d := by simpa using l ⊥ bot_le Submodule.fg_bot
  exact ENNReal.toReal_le_of_le_ofReal p (dim_le_of_fg fun B k g => have := FinDim.of_fg g; (realDim_le_iff p).1 (l B k g))

@[simp] theorem excess_nonneg (A B : Submodule R M) : 0 ≤ excess A B := realDim_nonneg _
theorem excess_of_le (l : A ≤ B) : excess A B = 0 := by rw [excess, LinearMap.le_ker_iff_map.1 (by simpa), realDim_bot]
@[simp] theorem excess_self (A : Submodule R M) : excess A A = 0 := excess_of_le le_rfl
@[simp] theorem excess_top (A : Submodule R M) : excess A ⊤ = 0 := excess_of_le le_top
@[simp] theorem bot_excess (A : Submodule R M) : excess ⊥ A = 0 := excess_of_le bot_le

theorem excess_eq_realDim_map {f : M →ₗ[R] N} (h : ∀ x ∈ A, x ∈ B ↔ f x = 0) : excess A B = realDim (A.map f) := realDim_map_eq_realDim_map (by simpa using h)
theorem excess_ker (f : M →ₗ[R] N) (A : Submodule R M) : excess A (ker f) = realDim (A.map f) := excess_eq_realDim_map (by simp)
@[simp] theorem excess_bot (A : Submodule R M) : excess A ⊥ = realDim A := by simpa using excess_ker .id A
theorem excess_congr (h : ∀ x ∈ A, x ∈ B ↔ x ∈ C) : excess A B = excess A C := excess_eq_realDim_map (by simpa using h)
@[simp] theorem excess_inf_left (A B : Submodule R M) : excess A (A ⊓ B) = excess A B := excess_congr (by simp +contextual)
@[simp] theorem excess_inf_right (A B : Submodule R M) : excess A (B ⊓ A) = excess A B := excess_congr (by simp +contextual)
@[simp] theorem excess_sup_left (A B : Submodule R M) : excess (B ⊔ A) B = excess A B := by simp [excess]
@[simp] theorem excess_sup_right (A B : Submodule R M) : excess (A ⊔ B) B = excess A B := by simp [excess]

theorem excess_comap (f : M →ₗ[R] N) (A : Submodule R M) (B : Submodule R N) : excess A (B.comap f) = excess (A.map f) B := by
  rw [excess_eq_realDim_map (f := B.mkQ ∘ₗ f) (by simp), Submodule.map_comp]; rfl

theorem excess_map_of_injective {f : M →ₗ[R] N} (h : Function.Injective f) (A B : Submodule R M) : excess (A.map f) (B.map f) = excess A B := by
  rw [← excess_comap, Submodule.comap_map_eq_of_injective h]

theorem excess_eq (A B : Submodule R M) [FinDim A] : excess A B = realDim A - realDim (A ⊓ B) := eq_sub_of_add_eq (by simpa [excess] using realDim_map_add_realDim_inf_ker B.mkQ A)
theorem excess_of_ge [FinDim A] (l : B ≤ A) : excess A B = realDim A - realDim B := by rw [excess_eq, inf_of_le_right l]
theorem excess_eq_sup (A B : Submodule R M) [FinDim A] [FinDim B] : excess A B = realDim (A ⊔ B) - realDim B := by rw [← excess_of_ge le_sup_right, excess_sup_right]
theorem excess_le_realDim (A B : Submodule R M) [FinDim A] : excess A B ≤ realDim A := realDim_map_le _ _

theorem realDim_le_add_excess (A B : Submodule R M) [FinDim A] [FinDim B] : realDim A ≤ realDim B + excess A B := by
  linarith [excess_eq A B, realDim_mono (inf_le_right : A ⊓ B ≤ B)]

@[gcongr] theorem excess_mono [FinDim (B.map D.mkQ)] (l : A ≤ B) (k : D ≤ C) : excess A C ≤ excess B D :=
  ENNReal.toReal_mono (dim_ne_top _) ((dim_mono (Submodule.map_mono l)).trans (dim_map_le_dim_map fun x _ => by simpa using @k x))

theorem excess_map_le (f : M →ₗ[R] N) (A B : Submodule R M) [FinDim (A.map B.mkQ)] : excess (A.map f) (B.map f) ≤ excess A B := by
  rw [← excess_comap]; exact excess_mono le_rfl (Submodule.le_comap_map ..)

theorem excess_comap_le (f : N →ₗ[R] M) (A B : Submodule R M) [FinDim (A.map B.mkQ)] : excess (A.comap f) (B.comap f) ≤ excess A B := by
  rw [excess_comap]; exact excess_mono (Submodule.map_comap_le ..) le_rfl

theorem excess_inf (A B C : Submodule R M) [FinDim A] : excess A (B ⊓ C) = excess A B + excess (A ⊓ B) C := by
  simp only [excess_eq, inf_assoc, sub_add_sub_cancel]

theorem excess_inf_le (A B C : Submodule R M) [FinDim A] : excess A (B ⊓ C) ≤ excess A B + excess A C := by
  rw [excess_inf]; gcongr; exact inf_le_left

theorem excess_sup_le (A B C : Submodule R M) : excess (A ⊔ B) C ≤ excess A C + excess B C := by
  rw [excess, Submodule.map_sup]; exact realDim_sup_le ..

theorem excess_inf_inf_le (A B C D : Submodule R M) [FinDim A] [FinDim B] : excess (A ⊓ B) (C ⊓ D) ≤ excess A C + excess B D := by
  grw [excess_inf_le]; gcongr <;> simp

theorem excess_sup_sup_le (A B C D : Submodule R M) [FinDim A] [FinDim B] : excess (A ⊔ B) (C ⊔ D) ≤ excess A C + excess B D := by
  grw [excess_sup_le]; gcongr <;> simp

theorem excess_inf_same_le (A B C : Submodule R M) [FinDim (A.map B.mkQ)] : excess (A ⊓ C) (B ⊓ C) ≤ excess A B :=
  (excess_congr (by simp +contextual)).trans_le (excess_mono inf_le_left le_rfl)

theorem excess_sup_same_le (A B C : Submodule R M) [FinDim (A.map B.mkQ)] : excess (A ⊔ C) (B ⊔ C) ≤ excess A B := by
  grw [excess_sup_le, excess_of_le le_sup_right, add_zero]; exact excess_mono le_rfl le_sup_left

theorem excess_triangle (A B C : Submodule R M) [FinDim A] [FinDim (B.map C.mkQ)] : excess A C ≤ excess A B + excess B C := by
  grw [excess_mono le_rfl (inf_le_right : B ⊓ C ≤ C), excess_inf]; gcongr; exact inf_le_right

theorem excess_add [FinDim A] (l : B ≤ A) (k : C ≤ B) : excess A B + excess B C = excess A C := by
  simpa [l, k] using (excess_inf A B C).symm

theorem excess_finsetInf_le (A : Submodule R M) [FinDim A] (s : Finset α) (B : α → Submodule R M) : excess A (s.inf B) ≤ ∑ a ∈ s, excess A (B a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n h => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le, h]

theorem excess_iInf_le [Fintype α] (A : Submodule R M) [FinDim A] (B : α → Submodule R M) : excess A (⨅ a, B a) ≤ ∑ a, excess A (B a) :=
  Finset.inf_univ_eq_iInf B ▸ excess_finsetInf_le A _ B

theorem excess_iSup_le [Fintype α] (A : α → Submodule R M) (B : Submodule R M) : excess (⨆ a, A a) B ≤ ∑ a, excess (A a) B := by
  rw [excess, Submodule.map_iSup]; exact realDim_iSup_le _

theorem sum_excess_of_antitone {A : ℕ → Submodule R M} [FinDim (A 0)] (h : Antitone A) (n : ℕ) :
    ∑ i ∈ .range n, excess (A i) (A (i + 1)) = excess (A 0) (A n) := by
  induction n with
  | zero => simp
  | succ n e => rw [Finset.sum_range_succ, e, excess_add (h n.zero_le) (h n.le_succ)]

theorem sum_excess_of_monotone {A : ℕ → Submodule R M} (h : Monotone A) (n : ℕ) [i : FinDim (A n)] :
    ∑ i ∈ .range n, excess (A (i + 1)) (A i) = excess (A n) (A 0) := by
  induction n generalizing i with
  | zero => simp
  | succ n e => have := i; have := FinDim.of_le (h (n.le_add_right 1)); rw [Finset.sum_range_succ, e, add_comm, excess_add (h (n.le_add_right 1)) (h n.zero_le)]

theorem exists_excess_lt [Nonempty α] [FinDim A] {B : α → Submodule R M} (h : Directed (· ≤ ·) B) (l : A ≤ ⨆ a, B a) {ε : ℝ} (p : 0 < ε) :
    ∃ a, excess A (B a) < ε := by
  refine (exists_lt_realDim_of_directed (A := (A ⊓ B ·)) (d := realDim A - ε) (h.mono_comp _ fun _ _ => inf_le_inf_left A) ?_).imp fun a k => ?_
  · rw [← h.inf_iSup_eq, inf_of_le_left l]; linarith
  · linarith [excess_eq A (B a)]
