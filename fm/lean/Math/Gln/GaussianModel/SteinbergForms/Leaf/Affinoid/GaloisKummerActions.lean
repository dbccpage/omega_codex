import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.LogarithmExponential

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology

variable [SteinbergRankThree.Datum] {n : ℕ} {𝕜 : Coef} (τ : Cl ≃ₐ[𝕜.field] Cl)

@[simp] theorem Rigid.norm_gal (x : Cl) : ‖τ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv (τ.restrictScalars ℚ_[ℓ]) x).symm

@[simp] theorem Rigid.nnnorm_gal (x : Cl) : ‖τ x‖₊ = ‖x‖₊ := NNReal.eq (norm_gal τ x)

theorem Rigid.continuous_gal : Continuous τ := (AddMonoidHomClass.isometry_of_norm τ (norm_gal τ)).continuous

def Roots.conj (x : Roots Cl) : Roots Cl := ⟨(τ : Cl →* Cl).compAddChar x.char, (Rigid.continuous_gal τ).comp x.cont⟩

@[simp] theorem Roots.conj_apply (x : Roots Cl) (a) : x.conj τ a = τ (x a) := rfl

@[simp] theorem Roots.log_conj (x : Roots Cl) : log (x.conj τ) = τ (log x) :=
  tendsto_nhds_unique (tendsto_log _) ((((Rigid.continuous_gal τ).tendsto _).comp x.tendsto_log).congr (by simp))

namespace Shtuka

variable (z : Pt n) (b : Matrix (Fin n) (Fin n) ℚ_[ℓ])

def conj : Pt n := ⟨fun i j => (z.entry i j).conj τ, fun i i' j j' => by simpa using congr(τ $(z.minor i i' j j'))⟩

@[simp] theorem entry_conj (i j) : (z.conj τ).entry i j = (z.entry i j).conj τ := rfl

def shift : Pt n := ⟨fun i j => z.entry i j + b i j • .unity, fun i i' j j' => by simpa using z.minor i i' j j'⟩

@[simp] theorem entry_shift (i j) : (z.shift b).entry i j = z.entry i j + b i j • .unity := rfl

end Shtuka

namespace Stage

variable {s t : Stage} {τ σ : Cl ≃ₐ[s.1.field] Cl} {x y z : Pt n}

variable (s τ z) in
theorem conj_conj : s.Conj τ z (z.conj τ) := fun _ => rfl

theorem conj_shift (z : Pt n) {b : Matrix _ _ ℚ_[ℓ]} (h : ∀ i j, ‖b i j‖ * ℓ ^ s.2 ≤ 1) : s.Conj 1 z (z.shift b) := fun p => by
  simpa [zeta, Roots.unity_eq_one] using h _ _

namespace Conj

theorem refl (z : Pt n) : s.Conj 1 z z := fun _ => rfl

theorem symm (h : s.Conj τ y z) : s.Conj τ⁻¹ z y := fun p => by simp [h p]

theorem trans (h : s.Conj σ x y) (k : s.Conj τ y z) : s.Conj (τ * σ) x z := fun p => by simp [k p, h p]

theorem entry (h : s.Conj τ y z) (i j) {a} (l : ‖a‖ ≤ (ℓ : ℝ) ^ s.2) : z.entry i j a = τ (y.entry i j a) :=
  Rigid.apply_eq (y := (y.entry i j).conj τ) (h (i, j)) (by simpa)

theorem log (h : s.Conj τ y z) (i j) : z.log i j = τ (y.log i j) := by
  simpa [sub_eq_zero, Shtuka.log] using Roots.log_of_eq_one (x := z.entry i j - (y.entry i j).conj τ)
    (by simp [h.entry i j (a := 1) (by simpa using one_le_pow₀ ell_gt.le)])

theorem anti (h : s.Conj τ y z) (l : t ≤ s) : ∃ σ, t.Conj σ y z ∧ ∀ c, σ c = τ c :=
  ⟨.ofRingEquiv (f := τ.toRingEquiv) fun c => τ.commutes ⟨c, l.1 c.2⟩, fun _ => h.entry _ _ (by simpa using pow_le_pow_right₀ ell_gt.le l.2), fun _ => rfl⟩

end Conj

end Stage

end SteinbergForms.Leaf
