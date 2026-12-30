import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength

noncomputable section
namespace GaussianVarieties.Jets
open Finset RamanujanBound

structure Scale (A σ : Type) [Ring A] where
  deg : ℤ → AddSubgroup A
  one_mem : 1 ∈ deg 0
  mul_mem {a b : ℤ} {f g : A} : f ∈ deg a → g ∈ deg b → f * g ∈ deg (a + b)
  axis : σ → A
  axis_mem (j) : axis j ∈ deg 1
  central (j f) : Commute (axis j) f

structure Idx where of ::
  carrier : Type
  [fintype : Fintype carrier]
  [dec : DecidableEq carrier]

attribute [instance] Idx.fintype Idx.dec
instance : CoeSort Idx Type := ⟨Idx.carrier⟩

variable {A σ I ι κ μ : Type} [Ring A]

namespace Scale
variable (s : Scale A σ)

def Maps (a b : ℤ) (f : Matrix ι κ A) : Prop := ∀ i j, f i j ∈ s.deg (b - a)

variable {s} {a b c a' b' : ℤ} {f f' : Matrix ι κ A} {g : Matrix κ μ A}

theorem Maps.cast (h : s.Maps a b f) (e : b - a = b' - a' := by first | omega | ring) : s.Maps a' b' f := fun i j => e ▸ h i j

theorem Maps.add (h : s.Maps a b f) (h' : s.Maps a b f') : s.Maps a b (f + f') := fun i j => add_mem (h i j) (h' i j)

theorem Maps.sub (h : s.Maps a b f) (h' : s.Maps a b f') : s.Maps a b (f - f') := fun i j => sub_mem (h i j) (h' i j)

theorem Maps.mul [Fintype κ] (h : s.Maps a b f) (h' : s.Maps b c g) : s.Maps a c (f * g) := fun i j =>
  sum_mem fun k _ => sub_add_sub_cancel' b a c ▸ s.mul_mem (h i k) (h' k j)

theorem maps_zero : s.Maps a b (0 : Matrix ι κ A) := fun _ _ => zero_mem _

theorem maps_diagonal [DecidableEq ι] {z : A} (h : z ∈ s.deg (b - a)) : s.Maps a b (.diagonal fun _ : ι => z) := fun i j => by
  rw [Matrix.diagonal_apply]; split <;> simp [h]

theorem maps_one [DecidableEq ι] : s.Maps a a (1 : Matrix ι ι A) := maps_diagonal (by simpa using s.one_mem)

variable (s)

theorem pow_mem (j) (c : ℕ) : s.axis j ^ c ∈ s.deg c := by
  induction c with
  | zero => simpa using s.one_mem
  | succ c h => simpa [pow_succ] using s.mul_mem h (s.axis_mem j)

def pow (ι : Type) [DecidableEq ι] (j : σ) (c : ℕ) : Matrix ι ι A := .diagonal fun _ => s.axis j ^ c

theorem maps_pow [DecidableEq ι] (j) {c : ℕ} (e : a + c = b) : s.Maps a b (s.pow ι j c) :=
  maps_diagonal (by simpa [← e] using s.pow_mem j c)

theorem pow_comm [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (j c) (f : Matrix ι κ A) : s.pow ι j c * f = f * s.pow κ j c := by
  ext; rw [pow, pow, Matrix.diagonal_mul, Matrix.mul_diagonal, ((s.central j _).pow_left c).eq]

theorem pow_add [Fintype ι] [DecidableEq ι] (j c m) : s.pow ι j (c + m) = s.pow ι j c * s.pow ι j m := by simp [pow, _root_.pow_add]

structure Splits [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ] (c : ℕ) (a₂ a₁ a₀ : ℤ) (f : Matrix ι κ A) (g : Matrix κ μ A) : Prop where
  left : s.Maps a₂ a₁ f
  right : s.Maps a₁ a₀ g
  zero : f * g = 0
  out (j) : ∃ h h', s.Maps a₀ (a₁ + c) h ∧ s.Maps a₁ (a₂ + c) h' ∧ g * (h : Matrix μ κ A) + (h' : Matrix κ ι A) * f = s.pow κ j c

end Scale

structure Cx (s : Scale A σ) (tw : ℕ → ℤ) where
  V : ℕ → Idx
  d (p : ℕ) : Matrix (V (p + 1)) (V p) A
  maps (p) : s.Maps (tw (p + 1)) (tw p) (d p)
  d_d (p) : d (p + 1) * d p = 0

namespace Cx
variable {s : Scale A σ} {tw : ℕ → ℤ} (L : Cx s tw) {c n m : ℕ}

abbrev tail : Cx s fun p => tw (p + 1) := ⟨fun p => L.V (p + 1), fun p => L.d (p + 1), fun p => L.maps (p + 1), fun p => L.d_d (p + 1)⟩

abbrev drop (r : ℕ) : Cx s fun p => tw (r + p) := ⟨fun p => L.V (r + p), fun p => L.d (r + p), fun p => L.maps (r + p), fun p => L.d_d (r + p)⟩

def Split (c n : ℕ) : Prop := ∀ j, ∃ h : ∀ p, Matrix (L.V p) (L.V (p + 1)) A, (∀ p, s.Maps (tw p) (tw (p + 1) + c) (h p)) ∧
  ∀ p < n, L.d p * h p + h (p + 1) * L.d (p + 1) = s.pow (L.V (p + 1)) j c

variable {L}

theorem Split.of_le (h : L.Split c n) (l : m ≤ n) : L.Split c m := fun j => (h j).imp fun _ h => ⟨h.1, fun p k => h.2 p (k.trans_le l)⟩

theorem Split.tail (h : L.Split c (n + 1)) : L.tail.Split c n := fun j =>
  have ⟨h, a, b⟩ := h j; ⟨fun p => h (p + 1), fun _ => a _, fun p _ => b (p + 1) (by omega)⟩

theorem Split.drop {r} (h : L.Split c (r + n)) : (L.drop r).Split c n := fun j =>
  have ⟨h, a, b⟩ := h j; ⟨fun p => h (r + p), fun _ => a _, fun p _ => b (r + p) (by omega)⟩

theorem Split.mono (h : L.Split c n) (l : c ≤ m) : L.Split m n := fun j => by
  obtain ⟨h, a, b⟩ := h j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨fun p => h p * s.pow (L.V (p + 1)) j m, fun p => (a p).mul (s.maps_pow j (by omega)), fun p l => ?_⟩
  dsimp only
  rw [Matrix.mul_assoc, s.pow_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, b p l, s.pow_add]

end Cx

def rlen (Λ : Type) [Ring Λ] [BigLength Λ] (M : Type) [AddCommGroup M] [Module Λ M] : ℝ := (moduleLength Λ M).toReal

def Bounded (N : I → ℝ) : Set (I → Idx) := {V | ∃ C, ∀ i, (Fintype.card (V i) : ℝ) ≤ C * N i}

structure AdditiveFunctorModule (s : I → Scale A σ) (P : Set (I → Idx)) (Λ : Type) [Ring Λ] [BigLength Λ] where
  obj : P → ℤ → ModuleCat.{0} Λ
  finite (V a) : moduleLength Λ (obj V a) ≠ ⊤
  map (V W : P) (a b : ℤ) : (∀ i, Matrix (V.1 i) (W.1 i) A) → obj V a →ₗ[Λ] obj W b
  map_one (V a) : map V V a a (fun _ => 1) = .id
  map_add {V W a b f g} : (∀ i, (s i).Maps a b (f i)) → (∀ i, (s i).Maps a b (g i)) →
    map V W a b (fun i => f i + g i) = map V W a b f + map V W a b g
  map_mul {U V W a b c f g} : (∀ i, (s i).Maps a b (f i)) → (∀ i, (s i).Maps b c (g i)) →
    map V W b c g ∘ₗ map U V a b f = map U W a c fun i => f i * g i

namespace AdditiveFunctorModule
variable {s : I → Scale A σ} {P : Set (I → Idx)} {Λ : Type} [Ring Λ] [BigLength Λ] (M : AdditiveFunctorModule s P Λ) {tw : ℕ → ℤ}

def dim (V : P) (a : ℤ) : ℝ := rlen Λ (M.obj V a)

def rank (V W : P) (a b : ℤ) (f : ∀ i, Matrix (V.1 i) (W.1 i) A) : ℝ := rlen Λ (M.map V W a b f).range

variable (L : ∀ i, Cx (s i) tw) (hP : ∀ p, (fun i => (L i).V p) ∈ P)

abbrev value (p : ℕ) (g : ℤ) : ℝ := M.rank ⟨_, hP (p + 1)⟩ ⟨_, hP p⟩ (tw (p + 1) + g) (tw p + g) fun i => (L i).d p

def homology (p : ℕ) (g : ℤ) : ℝ := M.dim ⟨_, hP (p + 1)⟩ (tw (p + 1) + g) - M.value L hP p g - M.value L hP (p + 1) g

variable [LinearOrder σ]

def koszul (V : P) (a : ℤ) : Module.End Λ (∀ T : Finset σ, M.obj V (a + #T)) :=
  .pi fun T => ∑ j ∈ T, Koszul.sign j T • M.map V V _ _ (fun i => (s i).pow _ j 1) ∘ₗ .proj (T.erase j)

def defect (V : P) (a : ℤ) : ℝ := rlen Λ (∀ T : Finset σ, M.obj V (a + #T)) - 2 * rlen Λ (M.koszul V a).range

def Small (n m : ℕ) (g : ℤ) (ε : ℝ) : Prop := ∀ p ≤ n, ∀ q ≤ m, M.defect ⟨_, hP p⟩ (tw p + g + q) ≤ ε

end AdditiveFunctorModule

variable {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M]

def kos [LinearOrder σ] (x : σ → Module.End Λ M) : Module.End Λ (Finset σ → M) :=
  .pi fun T => ∑ j ∈ T, Koszul.sign j T • x j ∘ₗ .proj (T.erase j)

theorem kos_apply [LinearOrder σ] (x : σ → Module.End Λ M) (c T) : kos x c T = ∑ j ∈ T, Koszul.sign j T • x j (c (T.erase j)) := by
  simp [kos]

variable (Λ σ) in
structure Axial (M : Type) [AddCommGroup M] [Module Λ M] where
  deg : ℤ → Submodule Λ M
  axis : σ → Module.End Λ M
  axis_mem (j) {g m} : m ∈ deg g → axis j m ∈ deg (g + 1)
  comm (i j) : Commute (axis i) (axis j)

namespace Axial
variable {N : Type} [AddCommGroup N] [Module Λ N] (P : Axial σ Λ M) (Q : Axial σ Λ N)

structure Hom (e : ℤ) (f : M →ₗ[Λ] N) : Prop where
  mem {g m} : m ∈ P.deg g → f m ∈ Q.deg (g + e)
  comm (j m) : f (P.axis j m) = Q.axis j (f m)

def chains (g : ℤ) : Submodule Λ (Finset σ → M) := .pi .univ fun T => P.deg (g + #T)

variable [BigLength Λ]

protected def Finite : Prop := ∀ g, moduleLength Λ (P.deg g) ≠ ⊤

def defect [LinearOrder σ] (g : ℤ) : ℝ := rlen Λ (P.chains g) - 2 * rlen Λ ((P.chains g).map (kos P.axis))

end Axial
end GaussianVarieties.Jets
