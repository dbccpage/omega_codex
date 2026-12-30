import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.Defs
import Gln.GaussianModel.RationalPoints.Elliptic.Subbundles
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Forms

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Matrix Module
variable {k : Type} [Field k] {X ι κ α D : Type} [Variety k X] [AddCommGroup D] [Module (X → k) D] [Fintype α] {a b : Idx X →₀ ℕ}
  {A A' : X → Matrix ι α k} {B : X → Matrix κ ι k}

def Deg (A : X → Matrix ι α k) (a : Idx X →₀ ℕ) : Prop := ∀ i j, IsForm a (A · i j)

structure Steady (A : X → Matrix ι α k) (a : Idx X →₀ ℕ) : Prop where
  deg : Deg A a
  rank (p q) : (A p).rank = (A q).rank

theorem Deg.mul [Fintype ι] {α} {A : X → Matrix ι α k} (h : Deg B b) (h' : Deg A a) : Deg (fun p => B p * A p) (b + a) :=
  fun i j => .sum fun l _ => (h i l).mul (h' l j)

theorem Deg.scalar [DecidableEq ι] {g : X → k} (h : IsForm a g) : Deg (fun p => g p • (1 : Matrix ι ι k)) a := fun _ _ => h.mul_const _
theorem Deg.cast (h : Deg B a) (e : a = b := by module) : Deg B b := e ▸ h

def matrixAction₂ (A : X → Matrix ι α k) : (α → D) →ₗ[X → k] ι → D := .pi fun i => ∑ j, (A · i j) • .proj j

section
omit [Variety k X]

theorem matrixAction_apply (v : α → D) (i) : matrixAction₂ A v i = ∑ j, (A · i j) • v j := by simp [matrixAction₂]

theorem matrixAction_matrixAction [Fintype ι] (v : α → D) : matrixAction₂ B (matrixAction₂ A v) = matrixAction₂ (fun p => B p * A p) v := by
  ext; simp only [matrixAction_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; congr! 1; rw [← Finset.sum_smul]; congr; ext; simp [mul_apply]

theorem matrixAction_add (v : α → D) : matrixAction₂ (fun p => A p + A' p) v = matrixAction₂ A v + matrixAction₂ A' v := by
  ext; simp [matrixAction_apply, ← Finset.sum_add_distrib, ← add_smul, Pi.add_def]

@[simp] theorem matrixAction_zero (v : α → D) : matrixAction₂ (fun _ : X => (0 : Matrix ι α k)) v = 0 := by ext; simp [matrixAction_apply, ← Pi.zero_def]

theorem matrixAction_scalar [DecidableEq α] (g : X → k) (v : α → D) : matrixAction₂ (fun p => g p • (1 : Matrix α α k)) v = g • v := by
  ext i; rw [matrixAction_apply, Finset.sum_eq_single i (fun j _ h => by simp [h.symm, ← Pi.zero_def])] <;> simp

end

theorem Deg.maps (h : Deg A a) (F : Mod X D) : (F.pi α).Maps (F.pi ι) (matrixAction₂ A) a := by
  constructor <;> simp only [Mod.mem_pi_N_iff, Mod.mem_pi_Z_iff, matrixAction_apply]
  exacts [fun _ _ m i => sum_mem fun j _ => F.smulN (h i j) (m j), fun _ _ m i => sum_mem fun j _ => F.smulZ (h i j) (m j)]

variable [Ground k] [Fintype ι]

theorem Steady.range (h : Steady A a) : Subbundle fun p => (A p).mulVecLin.range :=
  .of_span (u := fun j p => (A p).col j) (fun j => ⟨a, (h.deg · j)⟩) (fun _ => range_mulVecLin _) h.rank

omit [Fintype ι] in
theorem Steady.ker (h : Steady A a) : Subbundle fun p => (A p).mulVecLin.ker :=
  .of_cut (u := fun i p => A p i) (fun i => ⟨a, h.deg i⟩) (by simp [funext_iff, finsum_eq_sum_of_fintype, mulVec, dotProduct, mul_comm]) fun p q => by
    have := h.rank p q
    have := (A p).mulVecLin.finrank_range_add_finrank_ker
    have := (A q).mulVecLin.finrank_range_add_finrank_ker
    unfold Matrix.rank at *; omega

theorem _root_.GaussianFoundations.Points.Subbundle.exists_steady {E : X → Submodule k (ι → k)} (h : Subbundle E) :
    ∀ᶠ N in Filter.atTop, ∃ (n : ℕ) (A : X → Matrix ι (Fin n) k), Steady A (uniform X N) ∧ ∀ p, (A p).mulVecLin.range = E p :=
  h.exists_span.mono fun N ⟨n, u, d, e⟩ =>
    have e p : (of fun i b => u b p i).mulVecLin.range = E p := (range_mulVecLin _).trans (e p).symm
    ⟨n, fun p => of fun i b => u b p i, ⟨fun i b => d b i, fun p q => by unfold Matrix.rank; rw [e, e, h.rank_eq]⟩, e⟩

theorem Steady.split (h : Steady A a) (c) : ∀ᶠ N in Filter.atTop, ∃ (b : _) (H : X → Matrix α ι k), a + b = uniform X N ∧ Deg H b ∧
    ∀ p {κ : Type} [Fintype κ] (U : Matrix ι κ k), U.mulVecLin.range ≤ (A p).mulVecLin.range → A p * H p * U = chart c p ^ N • U :=
  (h.range.exists_split (u := fun j p => (A p).col j) (fun j i => h.deg i j) (fun _ => range_mulVecLin _) c).mono fun N ⟨b, H, e, d, s⟩ =>
    ⟨b, H, e, d, fun p κ _ U l => by
      classical
      refine ext_iff_mulVec.2 fun v => ?_
      rw [smul_mulVec, ← s p (U *ᵥ v) (l ⟨v, rfl⟩), ← mulVec_mulVec, ← mulVec_mulVec, finsum_eq_sum_of_fintype, act_eq_mulVec]
      generalize H p *ᵥ _ = w
      ext; simp [mulVec, dotProduct, mul_comm]⟩

end GaussianFoundations.Points.Pencils
