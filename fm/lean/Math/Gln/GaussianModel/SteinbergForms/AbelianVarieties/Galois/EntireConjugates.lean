import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Poincare
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.AlgebraicSections

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {H H' : Matrix ι ι ℂ} {f g f' g' : (ι → ℂ) → ℂ}

namespace Galois

variable (σ : ℂ ≃+* ℂ)

def Conj (f g : (ι → ℂ) → ℂ) : Prop := ∃ F, HasTaylor f F ∧ HasTaylor g (F.map σ.toRingHom)

def twist (f : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ := ∑' d : ι →₀ ℕ, σ (coeff d (taylor f)) * ∏ i, z i ^ d i

variable {σ}

namespace Conj

theorem eq (h : Conj σ f g) : twist σ f = g := let ⟨_, a, b⟩ := h; funext fun z => by rw [twist, a.taylor_eq]; exact (b z).tsum_eq
theorem symm (h : Conj σ f g) : Conj σ.symm g f := let ⟨_, a, b⟩ := h; ⟨_, b, by convert a; ext; simp⟩
theorem left (h : Conj σ f g) : Differentiable ℂ f := let ⟨_, a, _⟩ := h; a.differentiable
theorem right (h : Conj σ f g) : Differentiable ℂ g := h.symm.left
theorem zero : Conj σ (0 : (ι → ℂ) → ℂ) 0 := ⟨0, .zero, by simpa using .zero⟩
theorem add : Conj σ f f' → Conj σ g g' → Conj σ (f + g) (f' + g') := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, by simpa using b.add d⟩
theorem mul : Conj σ f f' → Conj σ g g' → Conj σ (f * g) (f' * g') := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, by simpa using b.mul d⟩
theorem pow (h : Conj σ f g) (k : ℕ) : Conj σ (f ^ k) (g ^ k) := let ⟨_, a, b⟩ := h; ⟨_, a.pow k, by simpa using b.pow k⟩
theorem smul (h : Conj σ f g) (c : ℂ) : Conj σ (c • f) (σ c • g) := let ⟨_, a, b⟩ := h; ⟨_, a.smul c, by simpa [series_map_smul] using b.smul (σ c)⟩

theorem linear (h : Conj σ f g) (P : Matrix ι κ ℂ) : Conj σ (fun z => f (P *ᵥ z)) fun z => g (P.map σ *ᵥ z) :=
  let ⟨_, a, b⟩ := h; ⟨_, a.linear P, by rw [map_linear_pull]; exact b.linear _⟩

theorem zsmul (h : Conj σ f g) (k : ℤ) : Conj σ (fun z => f (k • z)) fun z => g (k • z) := by
  classical
  convert h.linear (diagonal fun _ => k) using 3 <;> ext <;> simp

theorem value (h : Conj σ f g) : g 0 = σ (f 0) := let ⟨_, a, b⟩ := h; by rw [← a.constantCoeff_eq, ← b.constantCoeff_eq]; rfl
theorem taylor_eq (h : Conj σ f g) : taylor g = (taylor f).map σ.toRingHom := let ⟨_, a, b⟩ := h; by rw [a.taylor_eq, b.taylor_eq]
theorem inj (a : Conj σ f f') (b : Conj σ g g') : f' = g' ↔ f = g := ⟨fun e => a.symm.eq ▸ e ▸ b.symm.eq, fun e => a.eq ▸ e ▸ b.eq⟩
theorem ne_zero (h : Conj σ f g) (n : f ≠ 0) : g ≠ 0 := mt (h.inj zero).1 n

theorem sum {α : Type*} (s : Finset α) {f g : α → (ι → ℂ) → ℂ} (h : ∀ a, Conj σ (f a) (g a)) : Conj σ (∑ a ∈ s, f a) (∑ a ∈ s, g a) :=
  Finset.sum_hom_rel zero fun a _ _ => (h a).add

end Conj

open Torus

variable {A : Torus V ι} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ]

theorem fg_theta (a : A.Ample Λ H) : (A.theta Λ H).FG := Module.Finite.iff_fg.1 (finite_theta a.1 a.even)

theorem double_mem (m : f ∈ A.theta Λ H) : (fun z => f (2 • z)) ∈ A.theta Λ (2 • 2 • H) := by
  have := smul_mem_theta (Λ' := Λ) 2 (fun a m => by rw [two_smul]; exact add_mem m m) m
  simpa only [Rat.cast_ofNat, sq, mul_smul, two_smul] using this

variable (σ)

theorem conj_theta (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) : Conj σ f (twist σ f) := by
  classical
  obtain ⟨s, e, n⟩ : ∃ s : Finset _, .span ℂ s = A.theta Λ H ∧ f ∈ s :=
    let ⟨s, e⟩ := fg_theta a; ⟨insert f s, by rw [Finset.coe_insert, Submodule.span_insert_eq_span (e ▸ m), e], by simp⟩
  have t (g : s) : g.1 ∈ A.theta Λ H := e.le (Submodule.subset_span g.2)
  refine ⟨_, hasTaylor_taylor m.1, fun z => (Majorant.summable (F := fun g : s => (taylor g.1).map σ.toRingHom) (fun g => ?_) ⟨f, n⟩ z).hasSum⟩
  let R := Algebra.adjoin ℂ (Set.range fun g : s => (taylor g.1).map σ.toRingHom)
  let S : Submodule ℂ ((ι → ℂ) → ℂ) :=
    { carrier := {f | ∃ F, HasTaylor f F ∧ F.map σ.toRingHom ∈ R}
      zero_mem' := ⟨0, .zero, by simp⟩
      add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, by rw [map_add]; exact add_mem b d⟩
      smul_mem' := fun c _ ⟨_, a, b⟩ => ⟨_, a.smul c, by rw [series_map_smul]; exact R.smul_mem b _⟩ }
  have k {H} (a : A.Ample Λ H) (l : A.theta Λ H ≤ S) : A.theta Λ (2 • H) ≤ S := a.theta_sq ▸ Submodule.mul_le.2 fun _ m _ n =>
    let ⟨_, a, b⟩ := l m; let ⟨_, c, d⟩ := l n; ⟨_, a.mul c, by rw [map_mul]; exact mul_mem b d⟩
  obtain ⟨G, u, v⟩ := k (a.nsmul two_pos) (k a (e ▸ Submodule.span_le.2 fun g m => ⟨_, hasTaylor_taylor (t ⟨g, m⟩).1, Algebra.subset_adjoin ⟨⟨g, m⟩, rfl⟩⟩))
    (double_mem (t g))
  exact ⟨_, v, fun d => by simp [(hasTaylor_taylor (t g).1).coeff_double u, map_ofNat]⟩

theorem exists_level (r : A.Rational H) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (b) :
    ∃ L ≤ Λ, L.IsLattice ℚ ∧ ∀ f ∈ A.theta Λ H, shift H (A.emb b) f ∈ A.theta L H :=
  let ⟨L, l, i, h⟩ := r.exists_even Λ b
  ⟨L, l, i, fun _ m => shift_mem_theta r.1 (theta_mono l m) fun a m => let ⟨k, e⟩ := h a m; ⟨2 * k, by simp [e]⟩⟩

variable (A H) in
def ev (f : (ι → ℂ) → ℂ) (P : V × (ι → ℂ)) : ℂ := twist σ (shift H (A.emb P.1) f) P.2

variable {σ}

theorem ev_origin (z) : ev H σ A f (0, z) = twist σ f z := by simp [ev]

theorem conj_ev (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (b) : Conj σ (shift H (A.emb b) f) fun z => ev H σ A f (b, z) :=
  let ⟨_, l, _, h⟩ := exists_level a.rational Λ b; conj_theta σ (a.mono l) (h f m)

@[simp] theorem ev_zero (P) : ev H σ A 0 P = 0 := by simp [ev, Conj.zero.eq]

theorem ev_add (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (n : g ∈ A.theta Λ H) (P) : ev H σ A (f + g) P = ev H σ A f P + ev H σ A g P := by
  rw [ev, map_add, ((conj_ev a m _).add (conj_ev a n _)).eq]; rfl

theorem ev_smul (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (c : ℂ) (P) : ev H σ A (c • f) P = σ c * ev H σ A f P := by
  rw [ev, map_smul, ((conj_ev a m _).smul c).eq]; rfl

theorem ev_mul (a : A.Ample Λ H) (b : A.Ample Λ H') (m : f ∈ A.theta Λ H) (n : g ∈ A.theta Λ H') (P) : ev (H + H') σ A (f * g) P = ev H σ A f P * ev H' σ A g P := by
  rw [ev, shift_mul, ((conj_ev a m _).mul (conj_ev b n _)).eq]; rfl

theorem ev_two (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (n : g ∈ A.theta Λ H) (P) : ev (2 • H) σ A (f * g) P = ev H σ A f P * ev H σ A g P := by
  rw [two_nsmul, ev_mul a a m n]

theorem ev_double (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (P) : ev (2 • 2 • H) σ A (fun z => f (2 • z)) P = ev H σ A f (2 • P) := by
  have e := shift_real (H := H) 2 (A.emb P.1) f
  have c := ((conj_ev (σ := σ) a m (2 • P.1)).zsmul 2).eq
  simp only [sq, mul_smul, two_smul, map_add] at e c ⊢
  rw [ev, e, c]; rfl

theorem ev_pull_mul {B : Torus W κ} {L : Submodule ℤ W} [L.IsLattice ℚ] {K h} {u : V → W} {M : Matrix κ ι ℂ} (e : ∀ a, B.emb (u a) = M *ᵥ A.emb a)
    (a : A.Ample Λ H) (b : B.Ample L K) (m : f ∈ A.theta Λ H) (n : h ∈ B.theta L K) (P) :
    ev (H + Mᴴ * K * M) σ A (f * fun z => h (M *ᵥ z)) P = ev H σ A f P * ev K σ B h (u P.1, M.map σ *ᵥ P.2) := by
  rw [ev, shift_mul, shift_linear, ← e, ((conj_ev a m _).mul ((conj_ev b n _).linear M)).eq]; rfl

theorem ev_addition (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (n : g ∈ A.theta Λ H) : ∃ (r : ℕ) (u v : Fin r → A.theta Λ (2 • H)),
    ∀ P Q, ev H σ A f (P + Q) * ev H σ A g (P - Q) = ∑ i, ev (2 • H) σ A (u i) P * ev (2 • H) σ A (v i) Q := by
  classical
  obtain ⟨r, u, v, h⟩ := exists_addition a.1 a.even m n
  refine ⟨r, u, v, fun ⟨b, x⟩ ⟨c, y⟩ => ?_⟩
  have s := ((conj_ev (σ := σ) a m (b + c)).linear (κ := ι ⊕ ι) (fromCols 1 1)).mul ((conj_ev a n (b - c)).linear (fromCols 1 (-1)))
  have t := Conj.sum .univ fun i =>
    ((conj_ev (σ := σ) (a.nsmul two_pos) (u i).2 b).linear (κ := ι ⊕ ι) (fromCols 1 0)).mul ((conj_ev (a.nsmul two_pos) (v i).2 c).linear (fromCols 0 1))
  have := (s.inj t).2 (by ext z; simp [-shift_apply, -nsmul_eq_mul, ← addition_shift h, fromCols_mulVec, neg_mulVec, sub_eq_add_neg])
  simpa [-nsmul_eq_mul, fromCols_map, Matrix.map_neg, neg_mulVec, sub_eq_add_neg] using congrFun this (Sum.elim x y)

theorem _root_.SteinbergForms.Abelian.Torus.Ample.add_pull {B : Torus W κ} {L : Submodule ℤ W} {K} {u : V → W} {M : Matrix κ ι ℂ} (a : A.Ample Λ H) (b : B.Ample L K)
    (e : ∀ a, B.emb (u a) = M *ᵥ A.emb a) (l : ∀ a ∈ Λ, u a ∈ L) : A.Ample Λ (H + Mᴴ * K * M) :=
  ⟨a.1.add_posSemidef (b.1.posSemidef.conjTranspose_mul_mul_same M), a.2.add fun x m y n => by simpa only [form, herm_conj_mul, e] using b.2 _ (l x m) _ (l y n)⟩

end Galois
end SteinbergForms.Abelian
