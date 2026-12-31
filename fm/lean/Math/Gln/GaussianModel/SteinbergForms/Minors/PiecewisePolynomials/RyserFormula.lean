import Gln.GaussianModel.SteinbergForms.Minors.PiecewisePolynomials.Triangulation
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
namespace SteinbergForms.Minors
open Finset Equiv
open scoped Pointwise

variable {J T κ X E F D : Type} [Fintype T] [Fintype κ] [DecidableEq κ] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup D] [Module ℝ D]

def symm (a : κ → κ → ℝ) : ℝ := (Fintype.card (Perm κ) : ℝ)⁻¹ * ∑ σ : Perm κ, ∏ i, a i (σ i)

theorem sum_symm {A : Type} [CommRing A] [Algebra ℝ A] [Fintype X] (t : X → A) (a : κ → X → ℝ) :
    ∑ x : κ → X, symm (fun i j => a i (x j)) • ∏ i, t (x i) = ∏ i, ∑ x, a i x • t x := by
  have e (σ : Perm κ) : ∑ x : κ → X, (∏ i, a i (x (σ i))) • ∏ i, t (x i) = ∏ i, ∑ x, a i x • t x := by
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv (σ.symm.arrowCongr (.refl _)) _ _ fun x => by simp [prod_smul, Equiv.prod_comp σ (t <| x ·)]
  simp only [symm, mul_smul, sum_smul, ← smul_sum]
  rw [sum_comm]; simp [e, ← Nat.cast_smul_eq_nsmul ℝ, -nsmul_eq_mul]

variable [Nonempty κ]

variable (κ) in
theorem exists_ryserPolarForm : ∃ (w : Finset κ → ℝ) (c : Finset κ → Simplex κ), ∀ a : κ → κ → ℝ, ∑ S, w S * ∏ i, ∑ j, c S j * a i j = symm a := by
  choose n c e using fun S : Finset κ => show ∃ (n : ℝ) (c : Simplex κ), ∀ j, n * c j = if j ∈ Sᶜ then 1 else 0 by
    obtain e | n := Sᶜ.eq_empty_or_nonempty
    · exact ⟨0, .vertex (Classical.arbitrary κ), by simp [e]⟩
    generalize Sᶜ = S at n
    exact ⟨#S, ⟨fun j => if j ∈ S then (#S : ℚ)⁻¹ else 0, fun _ => by positivity, by simp [n.ne_empty]⟩, fun j => by dsimp; split <;> simp [n.ne_empty]⟩
  refine ⟨fun S => (Fintype.card (Perm κ) : ℝ)⁻¹ * ((-1) ^ #S * ∏ _ : κ, n S), c, fun a => ?_⟩
  have k (S) : (∏ _ : κ, n S) * ∏ i, ∑ j, c S j * a i j = ∑ τ : κ → κ, if S ∈ (univ.image τ)ᶜ.powerset then ∏ i, a i (τ i) else 0 := by
    simp only [← prod_mul_distrib, mul_sum, ← mul_assoc, e, boole_mul]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun τ _ => Fintype.prod_ite_zero.trans (if_congr (by simp [subset_iff]; grind) rfl rfl)
  have s (S : Finset κ) : ∑ t ∈ S.powerset, (-1 : ℝ) ^ #t = if S = ∅ then 1 else 0 := mod_cast sum_powerset_neg_one_pow_card
  simp only [mul_assoc, k]; rw [← mul_sum, symm]; congr 1
  simp only [mul_sum, mul_ite, mul_zero]; rw [sum_comm]
  simp only [Fintype.sum_ite_mem, ← sum_mul, s, boole_mul]
  refine (Fintype.sum_of_injective _ DFunLike.coe_injective _ _ (fun τ h => ite_eq_right_iff.2 fun e => ?_) (by simp)).symm
  exact (h ⟨.ofBijective τ (Finite.surjective_iff_bijective.1 (by simpa [eq_univ_iff_forall] using! e)), rfl⟩).elim

def ryserPolarForm (q : κ → Pos J T) : (Pos J T → E) →ₗ[ℝ] E :=
  ∑ S, (exists_ryserPolarForm κ).choose S • .proj (.mix ((exists_ryserPolarForm κ).choose_spec.choose S) q)

theorem ryserPolarForm_apply (q : κ → Pos J T) (f : Pos J T → E) :
    ryserPolarForm q f = ∑ S, (exists_ryserPolarForm κ).choose S • f (.mix ((exists_ryserPolarForm κ).choose_spec.choose S) q) := by simp [ryserPolarForm]

theorem map_ryserPolarForm (L : E →ₗ[ℝ] F) (q : κ → Pos J T) (f) : L (ryserPolarForm q f) = ryserPolarForm q fun p => L (f p) := by simp [ryserPolarForm_apply]

theorem ryserPolarForm_mem {q : κ → Pos J T} {f : Pos J T → E} {V : Submodule ℝ E} (h : ∀ p : Pos J T, p.face ⊆ ⋃ i, (q i).face → f p ∈ V) : ryserPolarForm q f ∈ V :=
  ryserPolarForm_apply q f ▸ sum_mem fun _ _ => V.smul_mem _ (h _ (Pos.face_mix _ _))

namespace Mesh
variable {M : Mesh J T} {a b : ℤ} {k : ℕ} {f g : Pos J T → E} {p : Pos J T}

theorem ryserPolarForm_prod {f : κ → Pos J T → ℝ} (l : ∀ i, f i ∈ M.linear) {q : κ → Pos J T} (h : ∀ i, M.Near p (q i)) :
    ryserPolarForm q (∏ i, f i) = symm fun i j => f i (q j) := by
  simp [ryserPolarForm_apply, ← (exists_ryserPolarForm κ).choose_spec.choose_spec, linear_mix (l _) h]

@[elab_as_elim] theorem _root_.SteinbergForms.Minors.pow_induction {A : Type} [CommRing A] [Algebra ℝ A] {V : Submodule ℝ A} {P : A → Prop} {x : A} (h : x ∈ V ^ k)
    (prod : ∀ f : Fin k → A, (∀ i, f i ∈ V) → P (∏ i, f i)) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℝ) x, P x → P (c • x)) : P x := by
  rw [Submodule.pow_eq_span_pow_set] at h
  refine Submodule.span_induction (fun x m => ?_) zero (fun x y _ _ => add x y) (fun c x _ => smul c x) h
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 m
  exact List.prod_ofFn (M := A) ▸ prod _ fun i => (f i).2

theorem _root_.SteinbergForms.Minors.prod_mem_pow {A α : Type} [CommRing A] [Algebra ℝ A] {V : Submodule ℝ A} {f : α → A} {s : Finset α}
    (h : ∀ i ∈ s, f i ∈ V) : ∏ i ∈ s, f i ∈ V ^ #s := by
  induction s using Finset.cons_induction with
  | empty => exact Submodule.one_le.1 le_rfl
  | cons i s _ k => rw [prod_cons, card_cons, pow_succ']; exact Submodule.mul_mem_mul (h i (by simp)) (k (by simp +contextual [h]))

variable (M E) in
def poly (a : ℤ) : Submodule ℝ (Pos J T → E) := .span ℝ {g | ∃ k : ℕ, k ≤ a ∧ ∃ f ∈ M.linear ^ k, ∃ e, (fun p => f p • e) = g}

theorem poly_mono (h : f ∈ M.poly E a) (l : a ≤ b := by omega) : f ∈ M.poly E b := Submodule.span_mono (by exact fun _ ⟨k, h, e⟩ => ⟨k, h.trans l, e⟩) h

theorem const_mem (e : E) : (fun _ => e) ∈ M.poly E 0 :=
  Submodule.subset_span ⟨0, le_rfl, 1, Submodule.one_le.1 le_rfl, e, by simp⟩

theorem linear_mem {f} (h : f ∈ M.linear) : f ∈ M.poly ℝ 1 := Submodule.subset_span ⟨1, le_rfl, f, by simpa, 1, by simp⟩

theorem eq_zero (h : f ∈ M.poly E a) (l : a < 0 := by omega) : f = 0 := (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, h, _⟩; omega) h

theorem eq_const (h : f ∈ M.poly E a) (l : a ≤ 0) (p q) : f p = f q := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k, _, f, h, e, rfl⟩ := h
    obtain rfl : k = 0 := by omega
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 h; rfl
  | _ => simp [*]

theorem map₂_mem (B : E →ₗ[ℝ] F →ₗ[ℝ] D) {g} (h : f ∈ M.poly E a) (k : g ∈ M.poly F b) : (fun p => B (f p) (g p)) ∈ M.poly D (a + b) := by
  induction h, k using Submodule.span_induction₂ with
  | mem_mem _ _ h k =>
    obtain ⟨i, _, f, h, e, rfl⟩ := h; obtain ⟨j, _, g, k, d, rfl⟩ := k
    exact Submodule.subset_span ⟨j + i, by omega, g * f, pow_add M.linear .. ▸ Submodule.mul_mem_mul k h, B e d, by simp [mul_smul]⟩
  | zero_left | zero_right => simp [← Pi.zero_def]
  | add_left _ _ _ _ _ _ a b | add_right _ _ _ _ _ _ a b => simpa using! add_mem a b
  | smul_left c _ _ _ _ a | smul_right c _ _ _ _ a => simpa using! Submodule.smul_mem _ c a

theorem map_mem (L : E →ₗ[ℝ] F) (h : f ∈ M.poly E a) : (fun p => L (f p)) ∈ M.poly F a := by simpa using map₂_mem .id (const_mem L) h

theorem smul_mem {c} (h : c ∈ M.poly ℝ a) (k : f ∈ M.poly E b) : (fun p => c p • f p) ∈ M.poly E (a + b) := map₂_mem (.lsmul ℝ E) h k

theorem mul_mem {A : Type} [Ring A] [Algebra ℝ A] {f g} (h : f ∈ M.poly A a) (k : g ∈ M.poly A b) : f * g ∈ M.poly A (a + b) := map₂_mem (.mul ℝ A) h k

variable (M) in
def monomial (x : Fin k → M.V) (p : Pos J T) : ℝ := ∏ i, (M.hat p (x i) : ℝ)

theorem monomial_ne_zero {x : Fin k → M.V} : M.monomial x p ≠ 0 ↔ ∀ i, M.hat p (x i) ≠ 0 := by simp [monomial, prod_eq_zero_iff]

theorem sum_monomial_mem (c : (Fin k → M.V) → E) : (fun p => ∑ x, M.monomial x p • c x) ∈ M.poly E k := by
  rw [← sum_fn]
  exact sum_mem fun x _ => Submodule.subset_span ⟨_, by simp, _, prod_mem_pow (s := univ) fun i _ => hat_mem (x i), c x, by simp [monomial]⟩

theorem sum_ryserPolarForm (h : f ∈ M.poly E (k + 1)) (p) : ∑ x : Fin (k + 1) → M.V, M.monomial x p • ryserPolarForm (M.pt ∘ x) f = f p := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, _, f, h, e, rfl⟩ := h
    suffices ∑ x : Fin (k + 1) → M.V, M.monomial x p * ryserPolarForm (M.pt ∘ x) f = f p by simp [← this, ryserPolarForm_apply, sum_smul, mul_smul]
    replace h : f ∈ M.linear ^ (k + 1) := pow_le_pow_right' (Submodule.one_le.2 M.one_mem) (by omega) h
    refine pow_induction h (fun f l => ?_) (by simp) (by simp +contextual [mul_add, sum_add_distrib]) fun c f e => by simp [mul_left_comm _ c, ← mul_sum, e]
    refine .trans (sum_congr rfl fun x _ => ?_) ((sum_symm (fun v => (M.hat p v : ℝ)) fun i v => f i (M.pt v)).trans ?_)
    · rw [smul_eq_mul, mul_comm]
      exact mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun n => ryserPolarForm_prod l fun i => near_pt (monomial_ne_zero.1 n i))
    · simp [mul_comm, l _ p]
  | zero => simp
  | add _ _ _ _ a b => simp [sum_add_distrib, a, b]
  | smul c _ _ a => simp [smul_comm _ c, ← smul_sum, a]

theorem poly_pi {f : Pos J T → X → E} (h : ∀ x, (f · x) ∈ M.poly E a) : f ∈ M.poly _ a := by
  obtain l | rfl | l := lt_trichotomy a 0
  · convert zero_mem (M.poly (X → E) a); ext p x; exact congrFun (eq_zero (h x)) p
  · obtain _ | ⟨⟨p⟩⟩ := isEmpty_or_nonempty (Pos J T)
    · exact Subsingleton.elim 0 f ▸ zero_mem _
    · convert const_mem (f p) using 2; exact funext fun x => eq_const (h x) le_rfl ..
  obtain ⟨k, rfl⟩ := Int.eq_succ_of_zero_lt l
  convert! sum_monomial_mem (k := k + 1) fun x => ryserPolarForm (M.pt ∘ x) f using 1
  ext p x; simpa [ryserPolarForm_apply] using (sum_ryserPolarForm (h x) p).symm

theorem sum_ryserPolarForm_congr (h : ∀ q, M.Near p q → f q = g q) :
    ∑ x : Fin (k + 1) → M.V, M.monomial x p • ryserPolarForm (M.pt ∘ x) f = ∑ x : Fin (k + 1) → M.V, M.monomial x p • ryserPolarForm (M.pt ∘ x) g :=
  sum_congr rfl fun x _ => by
    by_cases n : M.monomial x p = 0
    · simp [n]
    · simp only [ryserPolarForm_apply, fun c => h _ (near_mix (q := M.pt ∘ x) (fun i => near_pt (monomial_ne_zero.1 n i)) c)]

end Mesh
end SteinbergForms.Minors
