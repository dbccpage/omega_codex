import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.FlatLine
namespace SteinbergRankThree.Isogeny.Layers.IsFlat
open scoped UpperHalfPlane
variable {S M : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] {τ : ℍ} {Γ : Line S M} {d : ℤ} {c : ℂ}
  {φ : ℂ → M} {g : ℂ → ℂ} (h : IsFlat τ Γ)
include h

theorem of_forall_mul (m : ∀ a, ∃ e b, ∃ g ∈ Sec τ e b, g a ≠ 0 ∧ (fun x => g x • φ x) ∈ Γ (d + e) (c + b)) : φ ∈ Γ d c := by
  suffices ∀ (n : ℕ) e b, ∀ g ∈ Sec τ e b, e < n → g 0 ≠ 0 → (fun x => g x • φ x) ∈ Γ (d + e) (c + b) → φ ∈ Γ d c from
    let ⟨e, b, g, s, z, k⟩ := m 0; this (e.toNat + 1) e b g s (by omega) z k
  intro n
  induction n with
  | zero => intro e b g s l z; simp_all [sec_eq_bot l]
  | succ n ih =>
    intro e b g s l z k
    by_cases! v : ∀ a, g a ≠ 0
    · simpa [smul_smul, v] using h.mul (g := fun x => (g x)⁻¹) ⟨s.1.inv v, s.2.inv⟩ k
    obtain ⟨a, v⟩ := v
    obtain ⟨f, t, p⟩ := Sec.exists_factor s v
    obtain ⟨ψ, r, q⟩ := h.exists_factor (a := a) k (by simp [v])
    suffices (fun x => f x • φ x) = ψ from ih _ _ f t (by omega) (right_ne_zero_of_mul (p 0 ▸ z)) (this ▸ Line.cast r (by ring) (by ring))
    ext x
    obtain ⟨e', b', g', s', z', k'⟩ := m x
    have := h.eq_of_countable (h.mul t k') (Line.cast (h.mul s' r) (by ring) (by ring)) ((countable_periods τ).preimage (sub_left_injective (b := a)))
      fun y n => by rw [smul_comm, smul_right_injective M (sigma_ne_zero n) (show _ • f y • φ y = _ • ψ y by rw [← q, p, mul_smul])]
    exact smul_right_injective M z' ((smul_comm ..).trans (congrFun this x))

theorem of_pencil {g' : ℂ → ℂ} {e e' : ℤ} {b b' : ℂ} (p : g ∈ Sec τ e b) (p' : g' ∈ Sec τ e' b') (z : ∀ x, g x ≠ 0 ∨ g' x ≠ 0)
    (m : (fun x => g x • φ x) ∈ Γ (d + e) (c + b)) (m' : (fun x => g' x • φ x) ∈ Γ (d + e') (c + b')) : φ ∈ Γ d c :=
  h.of_forall_mul fun a => (z a).elim (⟨e, b, g, p, ·, m⟩) (⟨e', b', g', p', ·, m'⟩)
