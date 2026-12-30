import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.ColumnModules
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Maass MulOpposite
open scoped ENNReal
variable {K : Lin} [∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)] [Ranked K] [Complete K] {M N ι α : Type} [Finite ι]
  [AddCommGroup M] [Module (Op K)ᵐᵒᵖ M] [AddCommGroup N] [Module (Op K)ᵐᵒᵖ N] {A B : Submodule (Op K)ᵐᵒᵖ M}

namespace OpDim

section
variable {R : Type} [Ring R] [Module Rᵐᵒᵖ M] {n : ℕ}

variable (R) in
@[simps] def combine (x : Fin n → M) : (Fin n → R) →ₗ[Rᵐᵒᵖ] M where
  toFun a := ∑ i, op (a i) • x i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

theorem map_combine (x : Fin n → M) : Submodule.map (combine R x) ⊤ = .span _ (.range x) := by
  ext y; rw [Submodule.map_top, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨a, e⟩ => ⟨_, e⟩, fun ⟨a, e⟩ => ⟨fun i => (a i).unop, e⟩⟩

@[elab_as_elim] theorem induction {p : Submodule Rᵐᵒᵖ M → Prop} (A) (span : ∀ (n : ℕ) (x : Fin n → M), p (.span _ (.range x)))
    (sup : ∀ (α : Type) [Nonempty α] (B : α → Submodule Rᵐᵒᵖ M), Directed (· ≤ ·) B → (∀ a, p (B a)) → p (⨆ a, B a)) : p A := by
  classical
  have e : A = ⨆ s : Finset A, Submodule.span _ (Subtype.val '' (s : Set A)) :=
    le_antisymm (fun v m => Submodule.mem_iSup_of_mem {⟨v, m⟩} (by simp)) (iSup_le fun _ => Submodule.span_le.2 (Subtype.coe_image_subset ..))
  rw [e]
  refine sup _ _ (Monotone.directed_le fun s t l => by gcongr) fun s => ?_
  obtain ⟨n, v, r⟩ := (s.finite_toSet.image Subtype.val).fin_embedding
  exact r ▸ span ..

end

def size (A : Submodule (Op K)ᵐᵒᵖ M) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → M) (_ : ∀ i, x i ∈ A), .ofReal (n - rk (colSpan (LinearMap.ker (combine (Op K) x))))

section
omit [∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)]

theorem le_iff {d} : size A ≤ d ↔ ∀ (n : ℕ) (x : Fin n → M), (∀ i, x i ∈ A) → .ofReal (n - rk (colSpan (LinearMap.ker (combine (Op K) x)))) ≤ d := by
  simp only [size, iSup_le_iff]

theorem le_size {n : ℕ} {x : Fin n → M} (h : ∀ i, x i ∈ A) : .ofReal (n - rk (colSpan (LinearMap.ker (combine (Op K) x)))) ≤ size A := le_iff.1 le_rfl n x h

theorem mono (h : A ≤ B) : size A ≤ size B := le_iff.2 fun _ _ m => le_size fun i => h (m i)

theorem directed [Nonempty α] {A : α → Submodule (Op K)ᵐᵒᵖ M} (h : Directed (· ≤ ·) A) : size (⨆ a, A a) = ⨆ a, size (A a) := by
  refine le_antisymm (le_iff.2 fun n x m => ?_) (iSup_le fun a => mono (le_iSup A a))
  choose a m using fun i => (Submodule.mem_iSup_of_directed A h).1 (m i)
  obtain ⟨b, l⟩ := h.finite_le a
  exact le_iSup_of_le b (le_size fun i => l i (m i))

end

theorem map_free (π : (ι → Op K) →ₗ[(Op K)ᵐᵒᵖ] M) (U) : size (Submodule.map π U) = .ofReal (exc (colSpan U) (colSpan (LinearMap.ker π))) := by
  have key {n} (v : Fin n → ι → Op K) :
      n - rk (colSpan (LinearMap.ker (combine (Op K) fun i => π (v i)))) = exc (colSpan (.span _ (.range v))) (colSpan (LinearMap.ker π)) := by
    obtain ⟨F, h⟩ := colMap_surjective (combine (Op K) v)
    rw [show (combine _ fun i => π (v i)) = π ∘ₗ combine _ v from LinearMap.ext (by simp), LinearMap.ker_comp, ← map_combine, ← h, colSpan_comap,
      colSpan_map, F.rk_preimage]
    simp
  refine le_antisymm (le_iff.2 fun n x m => ?_) ?_
  · choose v m e using m
    rw [← funext e, key]; gcongr; exact Submodule.span_le.2 (Set.range_subset_iff.2 m)
  induction U using induction with
  | span n v => rw [← key]; exact le_size fun i => ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  | sup α B d h =>
    rw [(gc_colSpan (K := K) (ι := ι)).l_iSup]
    exact iSup_of_directed (p := fun X => ENNReal.ofReal (exc X _) ≤ _) (fun a b => (d a b).imp fun _ => .imp colSpan_mono colSpan_mono)
      (isClosed_le (ENNReal.continuous_ofReal.comp (by fun_prop)) continuous_const) fun a => (h a).trans (mono (Submodule.map_mono (le_iSup B a)))

theorem additive (f : M →ₗ[(Op K)ᵐᵒᵖ] N) (A) : size (Submodule.map f A) + size (A ⊓ LinearMap.ker f) = size A := by
  induction A using induction with
  | span n x =>
    rw [← map_combine, ← Submodule.map_comp, Submodule.map_inf_eq_map_inf_comap, ← LinearMap.ker_comp, top_inf_eq]
    simp only [map_free]
    rw [← ENNReal.ofReal_add (by simp) (by simp), colSpan_top, excess_of_ge₂ le_top, excess_of_ge₂ le_top,
      excess_of_ge₂ (colSpan_mono (LinearMap.ker_le_ker_comp ..)), sub_add_sub_cancel]
  | sup α B d h =>
    rw [Submodule.map_iSup, d.iSup_inf_eq, directed d, directed (A := fun a => (B a).map f) fun a b => (d a b).imp fun _ => .imp Submodule.map_mono Submodule.map_mono,
      directed (A := (B · ⊓ LinearMap.ker f)) fun a b => (d a b).imp fun _ => .imp (inf_le_inf_right _) (inf_le_inf_right _),
      ENNReal.iSup_add_iSup, iSup_congr h]
    exact fun a b => (d a b).imp fun c l => add_le_add (mono (Submodule.map_mono l.1)) (mono (inf_le_inf_right _ l.2))

@[irreducible] def hasDim : HasDim (Op K)ᵐᵒᵖ where
  dim := size
  dim_ne_top_of_fg h := by
    obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h
    rw [← map_combine, map_free]; simp
  dim_map_add := additive
  dim_le_of_fg h := le_iff.2 fun _ x m => (le_size fun i => Submodule.subset_span (Set.mem_range_self i)).trans
    (h _ (Submodule.span_le.2 (Set.range_subset_iff.2 m)) (Submodule.fg_span (Set.finite_range x)))

end OpDim

instance : HasDim (Op K)ᵐᵒᵖ := OpDim.hasDim

unseal OpDim.hasDim in
theorem dim_eq_rk_colSpan (A : Submodule (Op K)ᵐᵒᵖ (ι → Op K)) : dim A = .ofReal (rk (colSpan A)) :=
  show OpDim.size A = _ by simpa using OpDim.map_free .id A

theorem rk_colSpan (A : Submodule (Op K)ᵐᵒᵖ (ι → Op K)) : rk (colSpan A) = realDim A := by simp [realDim, dim_eq_rk_colSpan]

@[simp] theorem dim_columnsOf (X : K.Sub ι) : dim (columnsOf X) = .ofReal (rk X) := by simp [dim_eq_rk_colSpan]
@[simp] theorem realDim_columnsOf (X : K.Sub ι) : realDim (columnsOf X) = rk X := by simp [realDim]
@[simp] theorem excess_columnsOf (X Y : K.Sub ι) : excess (columnsOf X) (columnsOf Y) = exc X Y := by
  rw [excess_eq, ← columnsOf_inf, realDim_columnsOf, realDim_columnsOf, excess_eq_rank_sub_rank_inf₂]

@[simp] theorem dim_op : dim (⊤ : Submodule (Op K)ᵐᵒᵖ (Op K)) = 1 := by
  simpa [dim_eq_rk_colSpan] using (dim_pi fun _ : Unit => (⊤ : Submodule (Op K)ᵐᵒᵖ (Op K))).symm

@[simp] theorem realDim_top_op : realDim (⊤ : Submodule (Op K)ᵐᵒᵖ (Op K)) = 1 := by simp [realDim]
