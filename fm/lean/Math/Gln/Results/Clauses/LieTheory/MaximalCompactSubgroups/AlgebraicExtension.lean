import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Steps

set_option autoImplicit false

noncomputable section

open Matrix
open FontaineMazurTheory.Character (IsSummand IsTrace)

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Extend

theorem isTrace_of {G m : Type} [Group G] [Fintype m] [DecidableEq m] (ρ : G →* Matrix m m ℂ) :
    IsTrace (⊤ : Subgroup G) fun g => (ρ g).trace := by
  refine ⟨fun g hg => absurd (Subgroup.mem_top g) hg, Fintype.card m,
    ((Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin m)).toMulEquiv.toMonoidHom.comp ρ).comp (⊤ : Subgroup G).subtype, fun h => ?_⟩
  exact ((Fintype.equivFin m).symm.sum_comp fun x => ρ h x x).symm

theorem isTrace_sum {G ι : Type} [Group G] [Fintype ι] {d : ι → ℕ} (T : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    IsTrace (⊤ : Subgroup G) fun g => ∑ i, (T i g).trace := by
  classical
  have h := isTrace_of (G := G) ((Matrix.blockDiagonal'RingHom (fun i => Fin (d i)) ℂ).toMonoidHom.comp (MonoidHom.pi T))
  convert h using 2 with g
  exact (Matrix.trace_blockDiagonal' fun i => T i g).symm

theorem isSummand_of {G ι : Type} [Group G] [Fintype ι] {d : ι → ℕ} (T : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ) (τ : G → ℂ)
    (h : ∀ g, τ g = ∑ i, (T i g).trace) (i : ι) : IsSummand (⊤ : Subgroup G) (fun g => (T i g).trace) τ := by
  classical
  refine ⟨isTrace_of (T i), ?_⟩
  have h' := isTrace_sum (ι := {j // j ≠ i}) (d := fun j => d j.1) fun j => T j.1
  convert h' using 1
  funext g
  rw [Pi.sub_apply, h g, Fintype.sum_eq_add_sum_subtype_ne (fun j => (T j g).trace) i, add_sub_cancel_left]

variable {n : Type} [Fintype n] [DecidableEq n]

theorem lin_mem (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) : (fun g : GL n ℂ => φ g.val) ∈ regularFunctionsGL n := by
  have e : (fun g : GL n ℂ => φ g.val) = ∑ i, ∑ j, φ (Matrix.single i j 1) • fun g : GL n ℂ => g.val i j := by
    funext g
    conv_lhs => rw [Matrix.matrix_eq_sum_single g.val]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  refine (regularFunctionsGL n).sum_mem fun i _ => (regularFunctionsGL n).sum_mem fun j _ => (regularFunctionsGL n).smul_mem ?_ _
  exact Algebra.subset_adjoin (Or.inl ⟨i, j, rfl⟩)

theorem pull (Z : St_Zar) {H : Subgroup (GL n ℂ)} (l : H →* GL n ℂ) (σ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hl : ∀ h : H, (l h).val = σ h.val.val) (f : GL n ℂ → ℂ) (hf : f ∈ regularFunctionsGL n) : ∃ f' ∈ regularFunctionsGL n, ∀ h : H, f (l h) = f' h := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    · exact ⟨_, lin_mem (Matrix.entryLinearMap ℂ ℂ i j ∘ₗ σ), fun h => congrFun (congrFun (hl h) i) j⟩
    · refine ⟨_, Z.inv _ (lin_mem (Matrix.entryLinearMap ℂ ℂ i j ∘ₗ σ)), fun h => ?_⟩
      have := hl h⁻¹
      rw [map_inv] at this
      exact congrFun (congrFun this i) j
  | algebraMap r => exact ⟨_, (regularFunctionsGL n).algebraMap_mem r, fun _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', m, e⟩ := hf
    obtain ⟨g', m', e'⟩ := hg
    exact ⟨_, add_mem m m', fun h => by rw [Pi.add_apply, Pi.add_apply, e, e']⟩
  | mul f g _ _ hf hg =>
    obtain ⟨f', m, e⟩ := hf
    obtain ⟨g', m', e'⟩ := hg
    exact ⟨_, mul_mem m m', fun h => by rw [Pi.mul_apply, Pi.mul_apply, e, e']⟩

theorem block_mem {m p : Type} [Fintype m] (S : GL n ℂ → Matrix m m ℂ) (hS : ∀ i j, (fun g => S g i j) ∈ regularFunctionsGL n)
    (Q : Matrix p m ℂ) (J : Matrix m p ℂ) (i j : p) : (fun g => (Q * S g * J) i j) ∈ regularFunctionsGL n := by
  have e : (fun g => (Q * S g * J) i j) = ∑ b, ∑ a, (Q i a * J b j) • fun g => S g a b := by
    funext g
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  exact Subalgebra.sum_mem _ fun b _ => Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (hS a b) _

def tensHom (X : St_Tens) (a b : ℕ) : GL n ℂ →* Matrix ((Fin a → n) × (Fin b → n)) ((Fin a → n) × (Fin b → n)) ℂ where
  toFun := tens a b
  map_one' := X.one a b
  map_mul' := X.mul a b

def blockHom {G m p : Type} [Group G] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] (S : G →* Matrix m m ℂ)
    (Q : Matrix p m ℂ) (J : Matrix m p ℂ) (same : Q * J = 1) (comm : ∀ g, J * Q * S g = S g * (J * Q)) : G →* Matrix p p ℂ where
  toFun g := Q * S g * J
  map_one' := by rw [map_one, Matrix.mul_one, same]
  map_mul' g h := by
    have e : Q * S g * J * (Q * S h * J) = Q * S g * (J * Q * S h) * J := by simp only [Matrix.mul_assoc]
    rw [e, comm, map_mul]
    simp only [Matrix.mul_assoc, same, Matrix.mul_one]

theorem comm_of_span {m : Type} [Fintype m] (D : Set (Matrix m m ℂ)) (e : Matrix m m ℂ) (h : ∀ x ∈ D, e * x = x * e)
    (x : Matrix m m ℂ) (hx : x ∈ Submodule.span ℂ D) : e * x = x * e := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]

theorem exists_levi {H K : Subgroup (GL n ℂ)} (h : IsGood H K) : ∃ (l : H →* GL n ℂ) (σ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ),
    (∀ g : H, (l g).val = σ g.val.val) ∧ (∀ g, l g ∈ zariskiClosureGL (K : Set (GL n ℂ))) ∧ (∀ g : H, g.val ∈ K → l g = g.val) ∧
      ∀ g : H, (l g).val.trace = g.val.val.trace := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h.levi
  choose l hz hl using h1
  refine ⟨MonoidHom.mk' (fun g : H => l g.1 g.2) fun g g' => Units.ext ?_, σ, fun g => (hl g.1 g.2).symm, fun g => hz g.1 g.2,
    fun g hg => Units.ext ((hl g.1 g.2).symm.trans (h3 _ hg)), fun g => (congrArg Matrix.trace (hl g.1 g.2)).symm.trans (h4 _ g.2)⟩
  rw [Units.val_mul, ← hl, ← hl, ← hl, ← h2 _ g.2 _ g'.2]
  rfl

end Extend

open Extend in
theorem st_extend : St_Zar → St_Tens → St_Compact → St_Blocks → St_Extend := by
  intro Z X C B n _ _ H K hK a b
  obtain ⟨l, σ, hl, hz, hk, ht⟩ := exists_levi hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.compact
  have hc : Continuous ((tensHom X a b).comp K.subtype) :=
    continuous_pi fun i => continuous_pi fun j => (Z.continuous _ (X.mem a b i j)).comp continuous_subtype_val
  obtain ⟨ι, _, d, Q, J, hB⟩ := B K _ ((tensHom X a b).comp K.subtype) (C.semisimple _ hc)
  have e : Set.range ((tensHom X a b).comp K.subtype) = tens a b '' (K : Set (GL n ℂ)) := by
    ext x
    exact ⟨fun ⟨k, hk⟩ => ⟨k.1, k.2, hk⟩, fun ⟨k, hk, e⟩ => ⟨⟨k, hk⟩, e⟩⟩
  rw [e] at hB
  have comm : ∀ i (g : H), J i * Q i * ((tensHom X a b).comp l) g = ((tensHom X a b).comp l) g * (J i * Q i) := fun i g =>
    comm_of_span _ _ (hB.comm i) _ (Z.span _ (tens a b) (X.mem a b) _ (hz g))
  refine ⟨ι, inferInstance, d, Q, J, fun i => blockHom _ (Q i) (J i) (hB.same i) (comm i), hB, fun i => ⟨fun p q => ?_, fun k hk' => ?_, ?_⟩⟩
  · exact pull Z l σ hl _ (block_mem (tens a b) (X.mem a b) (Q i) (J i) p q)
  · show Q i * tens a b (l k) * J i = _
    rw [hk k hk']
  · refine isSummand_of (d := fun i => d i + 1) (fun i => blockHom _ (Q i) (J i) (hB.same i) (comm i)) _ (fun g => ?_) i
    show _ = ∑ i, (Q i * tens a b (l g) * J i).trace
    have e' : ∀ i, (Q i * tens a b (l g) * J i).trace = (J i * Q i * tens a b (l g)).trace := fun i => by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [e']
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hB.total, Matrix.one_mul, X.trace, ← map_inv, ht, ht]

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
