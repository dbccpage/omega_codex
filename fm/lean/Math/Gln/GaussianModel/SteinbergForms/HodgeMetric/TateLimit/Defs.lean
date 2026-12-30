import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.FunctionRings
import Gln.GaussianModel.SteinbergForms.Variety.Cell.Defs

noncomputable section

namespace SteinbergForms.Cover

open GaussianFoundations GaussianFoundations.Laurent Filter Submodule

variable {R : Type} [MeanField R] {α : Type*} [MulAction Laurent.Sym α] {z : α}

abbrev both (s : ℝ) : Width := fun _ => s

variable (R) in
structure Data where
  S : Width → Submodule ℤ R
  one_mem : 1 ∈ S 0
  mul_mem' {Ψ Φ Θ a b} : a ∈ S Ψ → b ∈ S Φ → (∀ i, Ψ i + Φ i ≤ Θ i) → a * b ∈ S Θ
  smul_mem {Ψ a} (g : Laurent.Sym) : a ∈ S Ψ → g • a ∈ S Ψ
  nonneg {Ψ a} : a ∈ S Ψ → a ≠ 0 → ∀ i, 0 ≤ Ψ i
  Line : Type
  [monoid : CommMonoid Line]
  [action : MulDistribMulAction Laurent.Sym Line]
  [nominal : Nominal Line]
  IsLine : Line → Prop
  width : Line → Width
  Hom : Line → Line → Submodule ℤ R
  apart_pi {L : Line} {y : ℕ → Laurent.Frame} : (∀ k, L ⫫ y k) → L ⫫ y
  isLine_one : IsLine 1
  isLine_mul {L E} : IsLine L → IsLine E → L ⫫ E → IsLine (L * E)
  isLine_smul {L} (g : Laurent.Sym) : IsLine L → IsLine (g • L)
  width_mul (L E) : width (L * E) = width L + width E
  width_smul (g : Laurent.Sym) (L) : width (g • L) = width L
  comp {L L' L'' f g} : g ∈ Hom L' L'' → f ∈ Hom L L' → g * f ∈ Hom L L''
  smul_hom {L L' f} (g : Laurent.Sym) : f ∈ Hom L L' → g • f ∈ Hom (g • L) (g • L')
  twist' {L L' E f} : f ∈ Hom L L' → IsLine E → (f, L, L') ⫫ E → f ∈ Hom (L * E) (L' * E)
  exists_line' (w) : ∃ L, IsLine L ∧ width L = w
  exists_unit' {L L'} : IsLine L → IsLine L' → width L ≤ width L' → ∃ f ∈ Hom L L', IsUnit f
  inv_hom {L L' f} : f ∈ Hom L L' → IsUnit f → width L = width L' → f⁻¹ ∈ Hom L' L

namespace Data

attribute [instance] monoid action nominal
attribute [simp] width_mul width_smul

variable (H : Data R) {L L' E M M' : H.Line} {f a b : R} {Ψ Φ Θ : Width}

@[simp] theorem width_one : H.width 1 = 0 := by simpa only [mul_one, left_eq_add] using H.width_mul 1 1

macro "weights" : tactic => `(tactic| (intro i; (try simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply, both]); linarith))

theorem mul_mem (h : a ∈ H.S Ψ) (k : b ∈ H.S Φ) (l : ∀ i, Ψ i + Φ i ≤ Θ i := by weights) : a * b ∈ H.S Θ := H.mul_mem' h k l

theorem mono (h : a ∈ H.S Ψ) (l : ∀ i, Ψ i ≤ Φ i := by weights) : a ∈ H.S Φ := by simpa using H.mul_mem' h H.one_mem (by simpa using l)

theorem twist (h : f ∈ H.Hom L L') (e : H.IsLine E) (a : (f, L, L') ⫫ E := by apart) (m : M = L * E := by simp only [one_mul] <;> ac_rfl)
    (m' : M' = L' * E := by first | ac_rfl | simp only [one_mul]) : f ∈ H.Hom M M' := m ▸ m' ▸ H.twist' h e a

theorem exists_line [Nominal α] (w : Width) (z : α) : ∃ L, H.IsLine L ∧ H.width L = w ∧ L ⫫ z :=
  have ⟨L, l, e⟩ := H.exists_line' w
  have ⟨g, a⟩ := exists_apart_copy L z
  ⟨g • L, H.isLine_smul g l, by simpa, a⟩

theorem exists_unit (l : H.IsLine L) (l' : H.IsLine L') (w : H.width L ≤ H.width L') (z : α) (a : (L, L') ⫫ z := by apart) :
    ∃ f ∈ H.Hom L L', IsUnit f ∧ f ⫫ z := by
  obtain ⟨f, h, u⟩ := H.exists_unit' l l' w
  obtain ⟨g, e, a⟩ := a.exists_copy f
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  exact ⟨g • f, by simpa only [e] using H.smul_hom g h, u.map (MulSemiringAction.toRingHom _ _ g), a⟩

theorem one_hom (l : H.IsLine L) : 1 ∈ H.Hom L L :=
  have ⟨_, m, u⟩ := H.exists_unit' l l le_rfl
  inv_mul u ▸ H.comp (H.inv_hom m u rfl) m

structure Move where
  perm : Laurent.Sym
  ring : R →+* R
  line : H.Line →* H.Line
  injective : Function.Injective ring
  ring_smul (g : Laurent.Sym) (x) : ring (g • x) = (perm * g * perm⁻¹) • ring x
  line_smul (g : Laurent.Sym) (L) : line (g • L) = (perm * g * perm⁻¹) • line L
  form {Ψ : Width} {a : R} : a ∈ H.S Ψ → ring a ∈ H.S Ψ
  isLine {L : H.Line} : H.IsLine L → H.IsLine (line L)
  width (L : H.Line) : H.width (line L) = H.width L
  hom_iff {L L' : H.Line} {f : R} : f ∈ H.Hom (line L) (line L') ↔ ∃ h ∈ H.Hom L L', ring h = f

attribute [simp] Move.width

variable {H}

theorem Move.hom (u : H.Move) (h : f ∈ H.Hom L L') : u.ring f ∈ H.Hom (u.line L) (u.line L') := u.hom_iff.2 ⟨f, h, rfl⟩

def Move.after (u : H.Move) (g : Laurent.Sym) : H.Move where
  perm := g * u.perm
  ring := (MulSemiringAction.toRingHom _ _ g).comp u.ring
  line := (MulDistribMulAction.toMonoidHom _ g).comp u.line
  injective := (MulAction.injective g).comp u.injective
  ring_smul := by simp [u.ring_smul, mul_smul]
  line_smul := by simp [u.line_smul, mul_smul]
  form h := H.smul_mem g (u.form h)
  isLine h := H.isLine_smul g (u.isLine h)
  width := by simp
  hom_iff {L L' f} := by
    refine ⟨fun h => ?_, fun ⟨h, m, e⟩ => e ▸ H.smul_hom g (u.hom m)⟩
    simpa [u.hom_iff, eq_inv_smul_iff] using H.smul_hom g⁻¹ h

@[simp] theorem Move.after_ring (u : H.Move) (g a) : (u.after g).ring a = g • u.ring a := rfl
@[simp] theorem Move.after_line (u : H.Move) (g L) : (u.after g).line L = g • u.line L := rfl

end Data

variable (R) in
structure Host extends Data R where
  d : ℕ
  shifts : Set toData.Move
  countable : shifts.Countable
  spread (a b : R) : ∀ ε > 0, ∃ u ∈ shifts, ∀ g : Laurent.Sym, g • u.ring b ⫫ a → ∀ θ, IsUnit θ →
    ∃ c ∈ S 0, ∃ c' ∈ S 0, 1 - (1 - ‖a‖) * (1 - ‖b‖) - ε ≤ ‖a * c' + g • u.ring b * θ * c‖
  closed {Ψ a} : (∀ ε > 0, ∃ c ∈ S (both ε), 1 - ε ≤ ‖c‖ ∧ a * c ∈ S (Ψ + both ε)) → a ∈ S Ψ
  saturated {Ψ} {Z : Set R} : Z.Countable → (∀ s : Finset R, ↑s ⊆ Z → ∀ ε > 0, ∃ x : R, 1 - ε ≤ ‖x‖ ∧ ∀ f ∈ s, f * x ∈ S (Ψ + both ε)) →
    ∃ x, IsUnit x ∧ ∀ f ∈ Z, f * x ∈ S Ψ
  fraction (K : ℝ) : ∀ ε > 0, ∃ κ > 0, ∀ η > 0, η ≤ 1 → ∀ L, IsLine L → width L ≤ both (κ * η) → ∀ t ∈ Hom 1 L, IsUnit t →
    ∀ Ψ ≤ both (K * η), ∀ a, t * a ∈ Hom 1 L * S Ψ → ∃ c ∈ S (both η), 1 - ε ≤ ‖c‖ ∧ a * c ∈ S (Ψ + both η)
  gen_right {L E M} : IsLine L → IsLine E → IsLine M → L ⫫ E → (width L).Pos → (width E - width M).Pos → ∀ y : Laurent.Frame, L ⫫ y →
    ∃ t : Finset R, (∀ x ∈ t, x ∈ Hom 1 L ∧ x ⫫ y) ∧ Hom M (L * E) ≤ span ℤ t * Hom M E
  koszul : ∃ (n : ℕ) (C : ℝ), ∀ s Λ, IsLine Λ → (-width Λ).Pos → both (-s) ≤ width Λ → ∀ z : Laurent.Frame, Λ ⫫ z →
    ∃ (e : Fin n → R) (p : R) (y : Laurent.Frame), IsUnit p ∧ (Λ, z) ⫫ y ∧ (∀ i, e i ∈ Hom Λ 1 ∧ e i ⫫ z) ∧
      (∀ i, ∃ N, IsLine N ∧ width N ≤ both s ∧ ∃ t ∈ Hom 1 N, IsUnit t ∧ t * (e i * p) ∈ Hom 1 N) ∧
      ∀ E M, IsLine E → IsLine M → Lies (Set.range z) E → width E + both (C * s) ≤ width M → ∀ h ∈ Hom (Λ * E) M, (h, M) ⫫ y →
        ∃ c : Fin n → R, (∀ i, c i ∈ Hom E M) ∧ h = ∑ i, c i * e i

structure Host.Limit (H : Host R) extends H.Move where
  perm_eq : perm = 1
  ring_comm {u} : u ∈ H.shifts → ∀ L, u.line (line L) = line (u.line L)
  fixed : Set R
  integers : Subring R
  V : Fin 2 → ℝ → Set R
  mul_mem {i s t a b} : a ∈ V i s → b ∈ V i t → a * b ∈ V i (s + t)
  smul_integers {a} (g : Laurent.Sym) : a ∈ integers → g • a ∈ integers
  shift_integers {u a} : u ∈ H.shifts → a ∈ integers → u.ring a ∈ integers
  fixed_mem {a} : a ∈ fixed → a ∈ integers ∧ ring a ∈ integers ∧ ∀ i, ring a ∈ V i 0
  form_mem {Ψ a} : a ∈ H.S Ψ → a ∈ integers → ∀ i, a ∈ V i (-Ψ i)
  prime {i s t a b} : a ∉ V i s → b ∉ V i t → ∃ u ∈ H.shifts, ∀ g h : Laurent.Sym, g • a ⫫ h • u.ring b → g • a * h • u.ring b ∉ V i (s + t)
  smith {κ : Type} [Finite κ] (k : κ) {a : R} {t : Finset R} {f : κ → R} {Φ : Width} {o : κ → Width} {δ η : ℝ} : ↑t ⊆ fixed → (∀ k, f k ∈ fixed) →
    f k = 1 → IsUnit a → a ∈ span ℤ t * H.S Φ → (∀ k, ∃ B, f k * a ∈ H.S B) →
    (∀ k, ∀ c ∈ H.S (both δ), a * c ∈ integers → ∀ i, f k * a * c ∈ V i (-(o k i + δ))) → 0 < δ → 0 < η → (∀ i, o k i < η) →
      ∃ x ∈ span ℤ t * H.S (Φ + both (2 * δ)), (δ / (δ + η)) ^ H.d ≤ ‖x‖ ∧ ∀ k, f k * x ∈ H.S (o k + both (2 * δ))

def Host.HasLimits (H : Host R) : Prop := ∀ Z : Set R, Z.Countable → ∃ T : H.Limit, Z ⊆ T.fixed

end SteinbergForms.Cover
