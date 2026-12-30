import Gln.GaussianModel.RationalPoints.Construction.Fourier.ExtensionOfSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Herm Filter
open Pic (Mor quad pair form)
variable {Q N : Herm (Fin 2)}

def herm (a b : ℤ) (θ : GaussianInt) : Herm (Fin 2) := ⟨![![a, θ], ![star θ, b]], by simp⟩

@[simp] theorem herm_entry (a b θ) : (herm a b θ).entry = ![![(a : GaussianInt), θ], ![star θ, b]] := rfl

theorem exists_herm (Q : Herm (Fin 2)) : ∃ a b θ, Q = herm a b θ := by
  have (i : Fin 2) : ((Q i i).re : GaussianInt) = Q i i := by
    have : -(Q i i).im = _ := congrArg Zsqrtd.im (Q.star_eq i i)
    ext <;> simp; omega
  exact ⟨(Q 0 0).re, (Q 1 1).re, Q 0 1, ext' (by simp [this])⟩

def det (Q : Herm (Fin 2)) : ℤ := (Q 0 0).re * (Q 1 1).re - (Q 0 1).norm
def trace (Q : Herm (Fin 2)) : ℤ := (Q 0 0).re + (Q 1 1).re
def adj : Herm (Fin 2) →+ Herm (Fin 2) := .mk' (fun Q => trace Q • 1 - Q) fun _ _ => by simp [trace]; module

theorem adj_eq (Q) : adj Q = trace Q • 1 - Q := rfl
@[simp] theorem adj_herm (a b θ) : adj (herm a b θ) = herm b a (-θ) := ext' (by simp [adj_eq, trace])
@[simp] theorem det_herm (a b θ) : det (herm a b θ) = a * b - θ.norm := by simp [det]

theorem effective_adj (e : Effective Q) : Effective (adj Q) := by
  induction e with
  | zero => simpa using .zero
  | add_sq a _ h =>
    rw [map_add]; convert h.add_sq ![star (a 1), -star (a 0)] using 2
    refine ext' fun j l => ?_
    fin_cases j <;> fin_cases l <;> ext <;> simp [adj_eq, trace] <;> ring

theorem smul_adj {V : Type} [AddCommGroup V] [Module GaussianInt V] (Q : Herm (Fin 2)) (u : Fin 2 → V) (j) : ∑ l, Q j l • ∑ i, adj Q l i • u i = det Q • u j := by
  obtain ⟨a, b, θ, rfl⟩ := exists_herm Q
  rw [← Int.cast_smul_eq_zsmul GaussianInt, det_herm, Int.cast_sub, Zsqrtd.norm_eq_mul_conj]
  fin_cases j <;> simp <;> module

theorem pull_adj (Q : Herm (Fin 2)) : Herm.pull (adj Q).entry Q = det Q • adj Q := by
  obtain ⟨a, b, θ, rfl⟩ := exists_herm Q
  refine ext' fun j l => ?_
  fin_cases j <;> fin_cases l <;> simp [pull_apply, Zsqrtd.norm_eq_mul_conj] <;> ring

theorem Ample.of_effective {m n : ℕ} (pos : 0 < n) (e : Effective (m • Q - n • 1)) : Ample Q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  exact ⟨m, by convert e.add (Effective.one.nsmul n) using 1; module⟩

theorem ample_of_det (pos : 0 < (Q 0 0).re) (d : 0 < det Q) : Ample Q := by
  obtain ⟨a, b, θ, rfl⟩ := exists_herm Q
  simp only [herm_entry, Matrix.cons_val_zero, Zsqrtd.re_intCast] at pos
  lift a to ℕ using pos.le
  obtain ⟨n, e⟩ := Int.eq_succ_of_zero_lt d
  replace e : (n : GaussianInt) = a * b - θ * star θ - 1 := by rw [← Zsqrtd.norm_eq_mul_conj]; exact_mod_cast eq_sub_of_add_eq (e.symm.trans (det_herm ..))
  obtain ⟨c, h⟩ := (eventually_effective (-Herm.pull ![![1, -θ], ![0, (a : GaussianInt)]] 1)).exists
  refine .of_effective (m := c * a) (pow_pos (Int.natCast_pos.1 pos) 2) ?_
  convert (h.pull ![![(a : GaussianInt), θ], ![0, 1]]).add ((Effective.square ![0, 1]).nsmul (c * n)) using 1
  refine ext' fun j l => ?_
  simp only [add_apply, sub_apply, neg_apply, nsmul_apply, pull_apply]
  fin_cases j <;> fin_cases l <;> simp [e] <;> ring

theorem Ample.effective (h : Ample Q) (R) : ∀ᶠ n : ℕ in atTop, Effective (n • Q + R) := by
  obtain ⟨m, e⟩ := h
  refine Eventually.atTop_of_arithmetic (n := m) (by rintro rfl; simpa using diag_nonneg e 0) fun r _ => ?_
  filter_upwards [eventually_effective (r • Q + R)] with n h
  convert h.add (e.nsmul n) using 1; module

variable {k : Type} [Field k] [Ground k] {σ X : Type} [Fintype σ] [Variety k X]

def along (φ : σ → Mor X) : Pic (σ → M k) →+ Pic X := Pic.pull (fun p j => (φ j).1 p) (.pi fun j => (φ j).2)

theorem along_L (φ : σ → Mor X) (N) : along φ (Pic.L k N) = form φ N := rfl

theorem along_ofPoint (φ : σ → Mor X) (c) : along φ (Pic.ofPoint c) = ∑ j, pair (φ j) (Mor.const (c j)) := by
  simp only [along, Pic.ofPoint, AddMonoidHom.mk'_apply, map_sum, Pic.pull_pair]; rfl

theorem pull_eq_along {f : X → σ → M k} (m : Morphism f) (φ : σ → Mor X) (e : ∀ p j, f p j = (φ j).1 p) (x) : Pic.pull f m x = along φ x :=
  Pic.pull_congr _ _ fun p => funext (e p)

theorem along_add {ξ : LineBundle (σ → M k)} {N} (h : ξ.HasMatrix N) (φ ψ : σ → Mor X) :
    along (φ + ψ) ξ.cls = along φ ξ.cls + along ψ ξ.cls + ∑ j, pair (φ j) (∑ l, N j l • ψ l) := by
  obtain ⟨c, e⟩ := HasMatrix.iff_mem.1 h
  simp only [eq_add_of_sub_eq' e.symm, map_add, along_L, along_ofPoint, Pic.form_add, Pi.add_apply, AddMonoidHom.add_apply, Finset.sum_add_distrib]; abel

end GaussianFoundations.Points.Construction.Fourier
