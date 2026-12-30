import Gln.GaussianModel.Ramanujan.Variety.Cohomology
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex

namespace RamanujanBound.Variety
open Finset

variable {k : Type} [CommRing k] {X : Variety k} {σ : Type}

variable (X) in
abbrev NoZero (s : σ → X.Form) : Prop := X.irr ≤ (Ideal.span (.range fun i => (s i).val)).radical

namespace Mod
variable (M : X.Mod)

structure Cochain (s : σ → X.Form) (p : ℕ) (g : X.G) (c : Finset σ → M) : Prop where
  mem (T) : c T ∈ M.deg (g + ∑ i ∈ T, (s i).deg)
  zero (T) : #T ≠ p → c T = 0

def KoszulExact [LinearOrder σ] (s : σ → X.Form) (p : ℕ) (g : X.G) : Prop :=
  ∀ c, M.Cochain s p g c → Koszul.d (fun i => (s i).val) c = 0 → ∃ b, Koszul.d (fun i => (s i).val) b = c

def Regular (h g : X.G) : Prop := ∀ n : ℕ, M.Good (g + n • h)

def Deep (D : ℕ) (h g : X.G) : Prop := ∀ i < D, ∀ n : ℕ, (M.H i).deg (g - n • h) = ⊥

def spanDeg (B : Set X.G) : Submodule X.A M := .span X.A {m | ∃ b ∈ B, m ∈ M.deg b}

instance (B : Set X.G) : M.Homog (M.spanDeg B) := M.homog_span fun _ ⟨b, _, h⟩ => ⟨b, h⟩

variable {M} {h g : X.G} {D : ℕ}

theorem mem_spanDeg {B : Set X.G} {m : M} (hm : m ∈ M.deg g) (hg : g ∈ B) : m ∈ M.spanDeg B := Submodule.subset_span ⟨g, hg, hm⟩

theorem spanDeg_le {B : Set X.G} {S : Submodule X.A M} : M.spanDeg B ≤ S ↔ ∀ b ∈ B, ∀ m ∈ M.deg b, m ∈ S :=
  ⟨fun h _ hb _ hm => h (mem_spanDeg hm hb), fun h => Submodule.span_le.2 fun m ⟨b, hb, hm⟩ => h b hb m hm⟩

@[gcongr] theorem spanDeg_mono {B C : Set X.G} (h : B ⊆ C) : M.spanDeg B ≤ M.spanDeg C := spanDeg_le.2 fun _ hb _ hm => mem_spanDeg hm (h hb)

theorem Regular.good (r : M.Regular h g) : M.Good g := by simpa using r 0

theorem Regular.add (r : M.Regular h g) (n : ℕ) : M.Regular h (g + n • h) := fun m => by simpa [add_smul, add_assoc] using r (n + m)

theorem Regular.mono {m n : ℕ} (r : M.Regular h (g + m • h)) (l : m ≤ n) : M.Regular h (g + n • h) := by
  obtain ⟨j, rfl⟩ := exists_add_of_le l
  simpa [add_smul, add_assoc] using r.add j

theorem Regular.nsmul (r : M.Regular h g) (n : ℕ) : M.Regular (n • h) g := fun m => by simpa [mul_smul] using r (m * n)

theorem Deep.sub (r : M.Deep D h g) (n : ℕ) : M.Deep D h (g - n • h) := fun i hi m => by simpa only [add_smul, sub_sub] using r i hi (n + m)

theorem Deep.mono {m n : ℕ} (r : M.Deep D h (g - m • h)) (l : m ≤ n) : M.Deep D h (g - n • h) := by
  obtain ⟨j, rfl⟩ := exists_add_of_le l
  simpa only [add_smul, sub_sub] using r.sub j

theorem Deep.nsmul (r : M.Deep D h g) (n : ℕ) : M.Deep D (n • h) g := fun i hi m => by simpa only [mul_smul] using r i hi (m * n)

theorem Deep.of_le {E : ℕ} (r : M.Deep D h g) (l : E ≤ D) : M.Deep E h g := fun i hi => r i (hi.trans_le l)

end Mod
end RamanujanBound.Variety
