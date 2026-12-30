import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.MatrixAction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
set_option linter.unusedSectionVars false
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub
variable {K : Lin} [Scalars K] {Q Q' ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]

variable (K Q ι) in
abbrev FunctionSpace := Submodule ℂ (Q → ι → K.M)

def IsSpace (S : FunctionSpace K Q ι) : Prop :=
  ∃ (n : ℕ) (X : K.Sub (Fin n)) (A : Q → Matrix ι (Fin n) ℂ), ∀ φ, φ ∈ S ↔ ∃ v ∈ X, (fun q => matAct (A q) v) = φ

def IsLocal (T : (Q → ι → K.M) →ₗ[ℂ] Q' → κ → K.M) : Prop := ∀ q k, ∃ a : Q × ι →₀ ℂ, ∀ φ, T φ q k = a.sum fun p c => c • φ p.1 p.2

variable {S S' : FunctionSpace K Q ι} {T : (Q → ι → K.M) →ₗ[ℂ] Q' → κ → K.M}

def through (q : Q) (X : K.Sub ι) : FunctionSpace K Q ι where
  carrier := {φ | φ q ∈ X}
  zero_mem' := zero_mem X
  add_mem' := add_mem (s := X)
  smul_mem' c _ := SMulMemClass.smul_mem (s := X) c

@[simp] theorem mem_through {q : Q} {X : K.Sub ι} {φ} : φ ∈ through q X ↔ φ q ∈ X := .rfl

def values (S : FunctionSpace K Q ι) (y : α → Q) : K.Sub (α × ι) :=
  Classical.epsilon fun X : K.Sub (α × ι) => ∀ w, w ∈ X ↔ ∃ φ ∈ S, (fun p => φ (y p.1) p.2) = w

def value (S : FunctionSpace K Q ι) (q : Q) : K.Sub ι := Classical.epsilon fun X : K.Sub ι => ∀ w, w ∈ X ↔ ∃ φ ∈ S, φ q = w

def dim [Ranked K] (S : FunctionSpace K Q ι) : ℝ := ⨆ s : Finset Q, rk (values S ((↑) : s → Q))

def spanned (A : Q → Matrix ι κ ℂ) (X : K.Sub κ) : FunctionSpace K Q ι where
  carrier := {φ | ∃ v ∈ X, (fun q => matAct (A q) v) = φ}
  zero_mem' := ⟨0, zero_mem X, funext fun _ => map_zero _⟩
  add_mem' := by rintro _ _ ⟨v, a, rfl⟩ ⟨w, b, rfl⟩; exact ⟨v + w, add_mem a b, funext fun _ => map_add ..⟩
  smul_mem' := by rintro c _ ⟨v, a, rfl⟩; exact ⟨c • v, SMulMemClass.smul_mem c a, funext fun _ => map_smul ..⟩

theorem mem_spanned {A : Q → Matrix ι κ ℂ} {X : K.Sub κ} {φ} : φ ∈ spanned A X ↔ ∃ v ∈ X, (fun q => matAct (A q) v) = φ := .rfl

theorem IsSpace.eq_spanned (h : IsSpace S) : ∃ (n : ℕ) (X : K.Sub (Fin n)) (A : Q → Matrix ι (Fin n) ℂ), S = spanned A X :=
  let ⟨n, X, A, e⟩ := h; ⟨n, X, A, SetLike.ext e⟩

theorem IsSpace.bot : IsSpace (⊥ : FunctionSpace K Q ι) := ⟨0, ⊥, 0, by simp [funext_iff, eq_comm]⟩

def stackRows (A : Q → Matrix ι κ ℂ) (y : α → Q) : Matrix (α × ι) κ ℂ := fun p => A (y p.1) p.2

@[simp] theorem matAct_stackRows (A : Q → Matrix ι κ ℂ) (y : α → Q) (v : κ → K.M) :
    matAct (stackRows A y) v = fun p => matAct (A (y p.1)) v p.2 := rfl

theorem epsilon_mem_eq {p : (ι → K.M) → Prop} {X : K.Sub ι} (h : ∀ w, w ∈ X ↔ p w) :
    (Classical.epsilon fun X : K.Sub ι => ∀ w, w ∈ X ↔ p w) = X :=
  SetLike.ext fun w => (Classical.epsilon_spec (p := fun X : K.Sub ι => ∀ w, w ∈ X ↔ p w) ⟨X, h⟩ w).trans (h w).symm

theorem values_spanned (A : Q → Matrix ι κ ℂ) (X : K.Sub κ) (y : α → Q) : values (spanned A X) y = mapC (stackRows A y) X :=
  epsilon_mem_eq fun w => by simp [mem_spanned]

theorem value_spanned (A : Q → Matrix ι κ ℂ) (X : K.Sub κ) (q : Q) : value (spanned A X) q = mapC (A q) X :=
  epsilon_mem_eq fun w => by simp [mem_spanned]

theorem exists_rows_mem (A : Q → Matrix ι κ ℂ) (X : K.Sub ι) : ∃ s : Finset Q, ∀ v, (∀ q ∈ s, matAct (A q) v ∈ X) → ∀ q, matAct (A q) v ∈ X := by
  classical
  obtain ⟨B, m, e, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (.range A)
  choose y m using m
  refine ⟨Finset.univ.image y, fun v h q => ?_⟩
  refine Submodule.span_induction (p := fun B _ => matAct B v ∈ X) ?_ (by simp) (fun _ _ _ _ => ?_) (fun c _ _ => ?_)
    (e.ge (Submodule.subset_span ⟨q, rfl⟩))
  · simpa [m] using h
  · rw [matAct_add]; exact add_mem
  · rw [matAct_smul]; exact SMulMemClass.smul_mem c

theorem exists_rows (A : Q → Matrix ι κ ℂ) : ∃ s : Finset Q, ∀ v : κ → K.M, (∀ q ∈ s, matAct (A q) v = 0) → ∀ q, matAct (A q) v = 0 :=
  exists_rows_mem A ⊥

theorem IsSpace.exists_preimage (h : IsSpace S) (A : Q → Matrix ι κ ℂ) : ∃ Y : K.Sub κ, ∀ v, v ∈ Y ↔ (fun q => matAct (A q) v) ∈ S := by
  obtain ⟨n, X, B, rfl⟩ := h.eq_spanned
  obtain ⟨s, k⟩ := exists_rows (K := K) fun q => (B q).fromCols (A q)
  refine ⟨comapC (stackRows A ((↑) : s → Q)) (mapC (stackRows B (↑)) X), fun v => ?_⟩
  rw [mem_comapC, mem_mapC]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  have := k (Sum.elim w (-v))
  simp [funext_iff, add_neg_eq_zero] at this ⊢
  exact ⟨this, fun h q _ => h q⟩

theorem spanned_inf {A : Q → Matrix ι κ ℂ} {X Y : K.Sub κ} (h : ∀ v, v ∈ Y ↔ (fun q => matAct (A q) v) ∈ S) :
    spanned A X ⊓ S = spanned A (X ⊓ Y) := by
  ext; simp only [Submodule.mem_inf, mem_spanned, mem_inf, h]; grind

theorem dim_spanned_eq [Ranked K] {A : Q → Matrix ι κ ℂ} {Z : K.Sub κ} (h : ∀ v, v ∈ Z ↔ (fun q => matAct (A q) v) = 0) (X : K.Sub κ) :
    dim (spanned A X) = exc X Z := by
  simp only [dim, values_spanned, ← excess_bot₂, excess_mapC_eq_excess_comapC]
  have l (s : Finset Q) : Z ≤ comapC (stackRows A ((↑) : s → Q)) ⊥ := fun v m => by simp_all [funext_iff]
  obtain ⟨s, k⟩ := exists_rows (K := K) A
  refine IsGreatest.csSup_eq ⟨⟨s, congrArg (exc X) (le_antisymm (fun v m => ?_) (l s))⟩, Set.forall_mem_range.2 fun s => excess_mono₃ le_rfl (l s)⟩
  exact (h v).2 (funext (k v (by simpa [funext_iff] using m)))

theorem dim_spanned_inf [Ranked K] {A : Q → Matrix ι κ ℂ} {Y : K.Sub κ} (h : ∀ v, v ∈ Y ↔ (fun q => matAct (A q) v) ∈ S) (X : K.Sub κ) :
    dim (spanned A X ⊓ S) + exc X Y = dim (spanned A X) := by
  obtain ⟨Z, z⟩ := IsSpace.bot.exists_preimage (K := K) A
  have l : Z ≤ Y := fun v m => (h v).2 (bot_le (a := S) ((z v).1 m))
  simp only [spanned_inf h, dim_spanned_eq z, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]; ring

theorem isSpace_spanned (A : Q → Matrix ι κ ℂ) (X : K.Sub κ) : IsSpace (spanned A X) := by
  let e := Fintype.equivFin κ
  refine ⟨_, X.reindex e, fun q => (A q).submatrix id e.symm, fun φ => (e.arrowCongr (.refl K.M)).exists_congr fun v => ?_⟩
  simp [funext_iff, ← e.sum_comp]

theorem dim_spanned_le [Ranked K] (A : Q → Matrix ι κ ℂ) (X : K.Sub κ) : dim (spanned A X) ≤ rk X :=
  let ⟨_, z⟩ := IsSpace.bot.exists_preimage (K := K) A; (dim_spanned_eq z X).trans_le (excess_le_rk₂ ..)

theorem dim_spanned [Ranked K] {A : Q → Matrix ι κ ℂ} {X : K.Sub κ} (i : ∀ v ∈ X, (∀ q, matAct (A q) v = 0) → v = 0) :
    dim (spanned A X) = rk X := by
  obtain ⟨Z, z⟩ := IsSpace.bot.exists_preimage (K := K) A
  rw [dim_spanned_eq z, excess_eq_rank_sub_rank_inf₂, show X ⊓ Z = ⊥ from le_bot_iff.1 fun v m => i v m.1 (congrFun ((z v).1 m.2)), rk_bot, sub_zero]

theorem dim_nonneg [Ranked K] (S : FunctionSpace K Q ι) : 0 ≤ dim S := Real.iSup_nonneg fun _ => rk_nonneg _

@[simp] theorem dim_bot [Ranked K] : dim (⊥ : FunctionSpace K Q ι) = 0 := by
  have e : spanned (0 : Q → Matrix ι Unit ℂ) (⊥ : K.Sub Unit) = ⊥ := by ext; simp [mem_spanned, eq_comm, ← Pi.zero_def]
  exact le_antisymm (e ▸ (dim_spanned_le ..).trans_eq rk_bot) (dim_nonneg _)

@[simp] theorem through_top (q : Q) : through q (⊤ : K.Sub ι) = ⊤ := rfl

theorem through_inf (q : Q) (X Y : K.Sub ι) : through q (X ⊓ Y) = through q X ⊓ through q Y := rfl

@[gcongr] theorem through_mono (q : Q) {X Y : K.Sub ι} (l : X ≤ Y) : through q X ≤ through q Y := fun _ h => l h

def mulFun (g : Q → ℂ) : (Q → ι → K.M) →ₗ[ℂ] Q → ι → K.M := .pi fun q => g q • .proj q

def mulMat (A : Q → Matrix κ ι ℂ) : (Q → ι → K.M) →ₗ[ℂ] Q → κ → K.M := .pi fun q => matAct (A q) ∘ₗ .proj q

def pullFun (e : Q' → Q) : (Q → ι → K.M) →ₗ[ℂ] Q' → ι → K.M := .funLeft ℂ _ e

@[simp] theorem mulFun_apply (g : Q → ℂ) (φ : Q → ι → K.M) : mulFun g φ = fun q => g q • φ q := rfl

@[simp] theorem mulMat_apply (A : Q → Matrix κ ι ℂ) (φ : Q → ι → K.M) : mulMat A φ = fun q => matAct (A q) (φ q) := rfl

@[simp] theorem pullFun_apply (e : Q' → Q) (φ : Q → ι → K.M) : pullFun e φ = fun q => φ (e q) := rfl

def directSumFunctions (S : α → FunctionSpace K Q ι) : FunctionSpace K Q (α × ι) where
  carrier := {φ | ∀ a, (fun q i => φ q (a, i)) ∈ S a}
  zero_mem' a := zero_mem (S a)
  add_mem' h k a := add_mem (h a) (k a)
  smul_mem' c _ h a := (S a).smul_mem c (h a)

@[simp] theorem mem_directSumFunctions {S : α → FunctionSpace K Q ι} {φ} : φ ∈ directSumFunctions S ↔ ∀ a, (fun q i => φ q (a, i)) ∈ S a := .rfl

namespace IsLocal
variable {T' : (Q → ι → K.M) →ₗ[ℂ] Q' → κ → K.M}

theorem iff_span : IsLocal T ↔ ∀ q k, (T · q k) ∈ Submodule.span ℂ (.range fun (p : Q × ι) (φ : Q → ι → K.M) => φ p.1 p.2) := by
  simp [IsLocal, Finsupp.mem_span_range_iff_exists_finsupp, funext_iff, Finsupp.sum, eq_comm]

theorem eval_mem (q : Q) (i : ι) : (· q i) ∈ Submodule.span ℂ (.range fun (p : Q × ι) (φ : Q → ι → K.M) => φ p.1 p.2) :=
  Submodule.subset_span ⟨(q, i), rfl⟩

theorem exists_matrix (t : IsLocal T) (A : Q → Matrix ι α ℂ) :
    ∃ B : Q' → Matrix κ α ℂ, ∀ v, T (fun q => matAct (A q) v) = fun q => matAct (B q) v := by
  choose a e using t
  refine ⟨fun q => .of fun k j => (a q k).sum fun p c => c * A p.1 p.2 j, fun v => ?_⟩
  ext; simpa [e, Finsupp.sum, Finset.smul_sum, Finset.sum_smul, mul_smul] using Finset.sum_comm

theorem of_sum (c : Q' → κ → α → ℂ) (y : Q' → κ → α → Q) (i : Q' → κ → α → ι)
    (h : ∀ φ q k, T φ q k = ∑ a, c q k a • φ (y q k a) (i q k a)) : IsLocal T :=
  iff_span.2 fun q k => by
    convert Submodule.sum_smul_mem _ (t := .univ) (c q k) fun a _ => eval_mem (K := K) (y q k a) (i q k a); simp [h]

protected theorem id : IsLocal (.id : (Q → ι → K.M) →ₗ[ℂ] _) := iff_span.2 eval_mem

protected theorem mulFun (g : Q → ℂ) : IsLocal (mulFun (K := K) (ι := ι) g) := iff_span.2 fun q i => Submodule.smul_mem _ (g q) (eval_mem q i)

protected theorem mulMat (A : Q → Matrix κ ι ℂ) : IsLocal (mulMat (K := K) A) := of_sum (fun q k i => A q k i) (fun q _ _ => q) (fun _ _ i => i) (by simp)

protected theorem pullFun (e : Q' → Q) : IsLocal (pullFun (K := K) (ι := ι) e) := iff_span.2 fun q => eval_mem (e q)

theorem comp {Q'' : Type} {R : (Q' → κ → K.M) →ₗ[ℂ] Q'' → α → K.M} (r : IsLocal R) (t : IsLocal T) : IsLocal (R ∘ₗ T) :=
  iff_span.2 fun q k => by
    obtain ⟨a, e⟩ := r q k
    convert Submodule.sum_smul_mem _ (t := a.support) a fun p _ => iff_span.1 t p.1 p.2; simp [e, Finsupp.sum]

protected theorem zero : IsLocal (0 : (Q → ι → K.M) →ₗ[ℂ] Q' → κ → K.M) := iff_span.2 fun _ _ => Submodule.zero_mem _

protected theorem add (t : IsLocal T) (t' : IsLocal T') : IsLocal (T + T') := iff_span.2 fun q k => add_mem (iff_span.1 t q k) (iff_span.1 t' q k)

protected theorem smul (t : IsLocal T) (c : ℂ) : IsLocal (c • T) := iff_span.2 fun q k => Submodule.smul_mem _ c (iff_span.1 t q k)

protected theorem sub (t : IsLocal T) (t' : IsLocal T') : IsLocal (T - T') := iff_span.2 fun q k => sub_mem (iff_span.1 t q k) (iff_span.1 t' q k)

protected theorem sum {β : Type} (s : Finset β) {T : β → (Q → ι → K.M) →ₗ[ℂ] Q' → κ → K.M} (t : ∀ b ∈ s, IsLocal (T b)) :
    IsLocal (∑ b ∈ s, T b) := Finset.sum_induction _ _ (fun _ _ => IsLocal.add) .zero t

end IsLocal
