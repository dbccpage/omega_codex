import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.TorusStatements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame chg)
open CanonicalThetaHeight (CanonicalThetaHeightLE shift val)
open scoped Real

namespace Torus
variable {p x y : ℝ} {a b : ℕ}

theorem add_le (hp : 2 ≤ p) (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) : x + y ≤ p ^ (a + b + 1) := by
  have one : 1 ≤ p := by linarith
  have h₁ : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ one (by omega)
  have h₂ : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ one (by omega)
  have h₃ : 0 ≤ p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem pow_le (h : 0 ≤ x) (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) := by
  rw [pow_mul]; exact pow_le_pow_left₀ h hx c

theorem mul_le (hp : 2 ≤ p) (hx : x ≤ p ^ a) (h : 0 ≤ y) (hy : y ≤ p) : x * y ≤ p ^ (a + 1) := by
  rw [pow_succ]; exact mul_le_mul hx hy h (by positivity)

theorem nat_le (hp : 2 ≤ p) (c : ℕ) : (c : ℝ) ≤ p ^ c :=
  le_trans (by exact_mod_cast c.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp c)

theorem bound (c₁ c₂ c₃ c₄ c₅ : ℕ) : ∃ e : ℕ, ∀ p D h X D' η : ℝ, 2 ≤ p → 0 ≤ D → 0 ≤ h → 0 ≤ X → 0 ≤ D' → 0 ≤ η → D ≤ p → h ≤ p →
    X + 2 ≤ p → D' ≤ c₃ * D → η ≤ D' * h → ((D' + η + ((X + 2) ^ c₁ + 2) ^ c₂ + 2) ^ c₄ + 2) ^ c₅ ≤ p ^ e :=
  ⟨_, fun p D h X D' η hp hD hh hX hD' hη l₁ l₂ l₃ l₄ l₅ =>
    have two : (2 : ℝ) ≤ p ^ 1 := hp.trans_eq (pow_one p).symm
    have k := l₄.trans (mul_le hp (nat_le hp c₃) hD l₁)
    pow_le (by positivity) (add_le hp (pow_le (by positivity) (add_le hp (add_le hp (add_le hp k (l₅.trans (mul_le hp k hh l₂)))
      (pow_le (by positivity) (add_le hp (pow_le_pow_left₀ (by positivity) l₃ c₁) two) c₂)) two) c₄) two) c₅⟩

end Torus

theorem Over.mono {g n d : ℕ} {k k' : Fld} {F : Frame g n d} (h : Over k F) (le : k ≤ k') : Over k' F :=
  ⟨h.two, h.card, h.hilb, fun f => h.ex fun a m => f a (le m), fun f => h.add fun a m => f a (le m),
    fun f => h.nor fun a m => f a (le m)⟩

theorem torus : JTorus := by
  intro hS hR hM hA hE hF hH hC hD g d
  obtain ⟨c₁, h₁⟩ := hS g
  obtain ⟨c₂, h₂⟩ := hR g
  obtain ⟨c₃, h₃⟩ := hF g
  obtain ⟨c₄, h₄⟩ := hC g
  obtain ⟨c₅, h₅⟩ := hD (HomologyBasisIndex g)
  obtain ⟨e, he⟩ := Torus.bound c₁ c₂ c₃ c₄ c₅
  refine ⟨c₃ + e, fun n k F X fin ov long => ?_⟩
  have X0 := long.1
  obtain ⟨N, det, hN⟩ := (h₁ F.Ω).2 X F.principal long
  obtain ⟨T, ⟨T, rfl⟩, std, hT⟩ := h₂ F.Ω N _ F.principal (by positivity) det hN
  obtain ⟨F₁, ov₁, eq, th, mv⟩ := hM g n d k F ov T.val T⁻¹.val T.inv_mul
  have std₁ : SiegelFamily.Std F₁.Ω := by rwa [show ⇑F₁.Ω = chg F.Ω T.val from funext eq]
  obtain ⟨τ, χ, φ, sym, pos, ev, ser⟩ := hE g F₁.Ω std₁
  obtain ⟨k', le, fin', deg, hI, four, rat⟩ := h₃ n d k F₁ χ φ fin ov₁ ev
  obtain ⟨s, η, s0, η0, hη, house⟩ := hH g F₁.Ω χ φ k' F₁.principal fin' ev rat
  obtain ⟨c, small, core, cen⟩ := h₄ n d k' F₁ τ χ φ s η (((X + 2) ^ c₁ + 2) ^ c₂) fin' (ov₁.mono le) std₁ sym pos ev ser hI four s0 η0
    house (by positivity) fun j => by
      refine le_of_eq_of_le (congrArg norm ?_) (hT j)
      refine (eq _).trans (congrArg F.Ω (funext fun i => ?_))
      simp [mulVec, dotProduct, Pi.single_apply]
  obtain ⟨-, ex, -, -, dvd, -⟩ := hA g n d k' F₁ (ov₁.mono le)
  obtain ⟨b, b0, hb, three⟩ := h₅ {σ // Fix k' σ} (fun σ => Acts F₁ σ.1) c _ (by positivity) small core
    (fun σ N => ex σ.1 N σ.2) fun σ => dvd σ.1
  refine ⟨k', b, le, fin', deg.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), b0, fun h hh => ?_, fun ℓ _ r lim => ?_⟩
  · have l := hη h (th h hh)
    have pos' : (0 : ℝ) < Module.finrank ℚ k' := by exact_mod_cast Module.finrank_pos
    have h0 : 0 ≤ h := nonneg_of_mul_nonneg_right (η0.trans l) pos'
    have D0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
    refine (hb.trans (he _ _ h X _ η (by linarith) D0 h0 X0 pos'.le η0 (by linarith) (by linarith) (by linarith)
      (by exact_mod_cast deg) l)).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
  · exact (mv ℓ).2 _ r b (cen ▸ three ℓ _ fun σ => (mv ℓ).1 σ.1 _ (lim σ))

end AbelianMotives.ClassicalResults₂.PeriodTheorem
