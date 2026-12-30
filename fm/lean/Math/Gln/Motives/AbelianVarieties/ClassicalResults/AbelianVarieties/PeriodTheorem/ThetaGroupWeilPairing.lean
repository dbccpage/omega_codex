import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.HeisenbergStoneVonNeumann
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame)
open CanonicalThetaHeight (shift)
open CanonicalThetaHeight.LatticeAveraging
open scoped Real

namespace Grp
variable {g n d : ℕ}

theorem same_trans {P Q R : Fin (n + 1) → ℂ} (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨hp, c, hc⟩ := h
  obtain ⟨-, e, he⟩ := h'
  exact ⟨hp, c * e, by rw [hc, he, smul_smul]⟩

theorem same_symm {P Q : Fin (n + 1) → ℂ} (h : Same P Q) : Same Q P := by
  obtain ⟨hp, c, hc⟩ := h
  rw [hc, smul_ne_zero_iff] at hp
  exact ⟨hp.2, c⁻¹, by rw [hc, inv_smul_smul₀ hp.1]⟩

theorem same_map (σ : Aut) {P Q : Fin (n + 1) → ℂ} (h : Same P Q) : Same (σ ∘ P) (σ ∘ Q) := by
  obtain ⟨h, c, rfl⟩ := h
  refine ⟨fun z => h (funext fun i => σ.injective ?_), σ c, funext fun i => by simp⟩
  simpa using congrFun z i

theorem entire {f h : E g → ℂ} (hf : Differentiable ℂ f) (hh : Differentiable ℂ h) (e : ∀ w, f w * h w = 0) (h0 : h ≠ 0) :
    f = 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 h0
  funext a
  have hl : Differentiable ℂ fun τ : ℂ => a + τ • (b - a) := (differentiable_id.smul_const _).const_add _
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) (fun z _ => (hf.comp hl).analyticAt z)
    (fun z _ => (hh.comp hl).analyticAt z) (fun z _ => e _) isPreconnected_univ with h1 | h1
  · simpa using h1 0 trivial
  · exact absurd (by simpa using h1 1 trivial) hb

theorem scalar (V : Submodule ℂ (E g → ℂ)) [Module.Finite ℂ V] (hV : ∀ s : V, Differentiable ℂ s.1) (T : V → V)
    (h : ∀ w, ∃ γ, ∀ s, (T s).1 w = γ * s.1 w) : ∃ l : ℂ, ∀ s, T s = l • s := by
  choose γ hγ using h
  rcases subsingleton_or_nontrivial V with h0 | h0
  · exact ⟨0, fun s => Subsingleton.elim _ _⟩
  let L : Module.End ℂ V :=
    { toFun := T
      map_add' := fun s s' => Subtype.ext (funext fun w => by simp [hγ, mul_add])
      map_smul' := fun c s => Subtype.ext (funext fun w => by simp [hγ, mul_left_comm]) }
  obtain ⟨l, hl⟩ := L.exists_eigenvalue
  obtain ⟨s₀, hs⟩ := hl.exists_hasEigenvector
  have h1 : T s₀ = l • s₀ := hs.apply_eq_smul
  refine ⟨l, fun s => sub_eq_zero.1 (Subtype.ext (entire (hV _) (hV s₀) (fun w => ?_) fun z => hs.2 (Subtype.ext z)))⟩
  have h2 := hγ w s₀
  rw [h1] at h2
  change l * s₀.1 w = _ at h2
  change ((T s).1 w - l * s.1 w) * s₀.1 w = 0
  rw [hγ]
  linear_combination -s.1 w * h2

abbrev Sp (Ω : Period g) (m : ℕ) := space Ω m 1

theorem fr_eq (Ω : Period g) (m : ℕ) (a : HomologyBasisIndex g → ℤ) : fr Ω m a = (m : ℝ)⁻¹ • lat Ω a := by
  rw [fr, lat, ← map_smul]; congr 1; funext i; simp [div_eq_inv_mul]

theorem lat_neg (Ω : Period g) (a : HomologyBasisIndex g → ℤ) : lat Ω (-a) = -lat Ω a :=
  eq_neg_of_add_eq_zero_left (by rw [← lat_add, neg_add_cancel, lat_zero])

theorem fr_add (Ω : Period g) (m : ℕ) (a b : HomologyBasisIndex g → ℤ) : fr Ω m (a + b) = fr Ω m a + fr Ω m b := by
  rw [fr_eq, fr_eq, fr_eq, lat_add, smul_add]

theorem fr_neg (Ω : Period g) (m : ℕ) (a : HomologyBasisIndex g → ℤ) : fr Ω m (-a) = -fr Ω m a := by
  rw [fr_eq, fr_eq, lat_neg, smul_neg]

theorem fr_zero (Ω : Period g) (m : ℕ) : fr Ω m 0 = 0 := by
  rw [fr_eq, lat_zero, smul_zero]

theorem B_self (v : E g) : B v v = 0 := by
  have := B_swap v v
  linarith

theorem sh_neg (m : ℕ) (w : E g) (φ : E g → ℂ) : (fun z => sh m w φ (-z)) = sh m (-w) fun z => φ (-z) := by
  funext z
  simp only [sh_apply, inner_neg_left, inner_neg_right, neg_neg, neg_add]

theorem ev {Ω : Period g} (m : ℕ) {v w : E g} (h : ∃ a, v = w + lat Ω a) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ s : Sp Ω m, s.1 v = κ * s.1 w := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, mul_ne_zero one_ne_zero (exp_ne_zero _), fun s => s.2.shift a w⟩

def inv (Ω : Period g) (m : ℕ) (s : Sp Ω m) : Sp Ω m := ⟨fun z => s.1 (-z), theta_iff.2 ⟨s.2.diff.comp differentiable_id.neg, fun a => by
  have h := sh_neg m (lat Ω (-a)) s.1
  rw [(theta_iff.1 s.2).2, lat_neg, neg_neg] at h
  exact h.symm⟩⟩

theorem inv_inv (Ω : Period g) (m : ℕ) (s : Sp Ω m) : inv Ω m (inv Ω m s) = s :=
  Subtype.ext (funext fun z => congrArg s.1 (neg_neg z))

theorem inv_smul (Ω : Period g) (m : ℕ) (x : ℂ) (s : Sp Ω m) : inv Ω m (x • s) = x • inv Ω m s := rfl

section
variable {Ω : Period g} {m : ℕ} (hΩ : Principal Ω) (hm : 0 < m)

def U (a : HomologyBasisIndex g → ℤ) (s : Sp Ω m) : Sp Ω m := ⟨sh m (fr Ω m a) s.1, by
  obtain ⟨ψ, -, -, -, hψ⟩ := form hΩ
  have h2 := theta_sh s.2 (fr Ω m a)
  have h3 : (fun b => (1 : (HomologyBasisIndex g → ℤ) → ℂ) b * ee (2 * m * B (lat Ω b) (fr Ω m a))) = 1 := by
    funext b
    rw [fr_eq, B_smul, hψ, mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hm.ne'), ee_two_mul_eq_one, mul_one]
  rwa [h3] at h2⟩

theorem U_smul (a) (x : ℂ) (s) : U hΩ hm a (x • s) = x • U hΩ hm a s := Subtype.ext (map_smul (sh m _) x s.1)

theorem U_U (a b) (s) : U hΩ hm a (U hΩ hm b s) = ee (m * B (fr Ω m a) (fr Ω m b)) • U hΩ hm (a + b) s :=
  Subtype.ext ((sh_sh m _ _ s.1).trans (by rw [← fr_add]; rfl))

theorem U_two (a) (s) : U hΩ hm (2 • a) s = U hΩ hm a (U hΩ hm a s) := by
  rw [U_U, B_self, mul_zero, realExpChar_zero, one_smul, two_smul]

theorem U_neg (a) (s) : U hΩ hm (-a) (U hΩ hm a s) = s := by
  have h : B (fr Ω m (-a)) (fr Ω m a) = 0 := by rw [fr_neg, ← neg_one_smul ℝ, smul_B, B_self, mul_zero]
  rw [U_U, h, mul_zero, realExpChar_zero, one_smul, neg_add_cancel]
  refine Subtype.ext ?_
  change sh m (fr Ω m 0) s.1 = s.1
  rw [fr_zero, sh_zero]

theorem U_ne (a) {s} (h : s ≠ 0) : U hΩ hm a s ≠ 0 := fun z =>
  sh_ne m _ (fun y => h (Subtype.ext y)) (congrArg Subtype.val z)

theorem inv_U (a) (s) : inv Ω m (U hΩ hm a s) = U hΩ hm (-a) (inv Ω m s) :=
  Subtype.ext ((sh_neg m (fr Ω m a) s.1).trans (by rw [← fr_neg]; rfl))

include hm in
theorem ee_two_smul_two_smul_eq_exp (a b : HomologyBasisIndex g → ℤ) : ee (m * B (fr Ω m (2 • a)) (fr Ω m (2 • b))) =
    exp (4 * π * I * (inner ℂ (lat Ω a) (lat Ω b)).im / m) := by
  have h : ∀ a : HomologyBasisIndex g → ℤ, fr Ω m (2 • a) = ((m : ℝ)⁻¹ * 2) • lat Ω a := fun a => by
    rw [fr_eq, two_smul, lat_add, mul_smul, two_smul]
  have h0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [h, h, smul_B, B_smul, ee, B]
  congr 1
  push_cast
  field_simp
  ring

end

end Grp
open Grp

theorem group : LConj → TorsionTateModuleGaloisAction → CanonicalThetaHeight.LShift → AppellHumbert₂.StCount → LGroup := by
  intro hC hA _ _ g n d k F hF σ hσ
  obtain ⟨m₀, h0, hC⟩ := hC g n d k F hF σ hσ
  refine ⟨m₀, h0, fun m hm hd u hu f hf hf0 => ?_⟩
  obtain ⟨t, c, ht, h1, h2⟩ := hC m hm hd
  have hΩ := F.principal
  have hsame := (hA g n d k F hF).1
  have huniq : ∀ {v w w'}, IsGaloisConjugatePoint F σ v w → IsGaloisConjugatePoint F σ v w' → ∃ a, w = w' + lat F.Ω a := fun h h' =>
    (hsame _ _).1 (same_trans (same_symm h) h')
  have h00 : IsGaloisConjugatePoint F σ 0 0 := by simpa only [mulVec_zero, fr_zero] using hu 0
  have honto : ∀ w, ∃ v a, w = t v + lat F.Ω a := fun w => by
    obtain ⟨v, hv⟩ := hF.ex (σ := σ.symm) (fun a ha => σ.symm_apply_eq.2 (hσ a ha).symm) w
    have h := same_map σ hv
    have e : σ ∘ σ.symm ∘ F.θ w = F.θ w := funext fun i => σ.apply_symm_apply _
    rw [e] at h
    exact ⟨v, (hsame _ _).1 (same_trans h (ht v).1)⟩
  have : Module.Finite ℂ (Sp F.Ω m) :=
    Module.rank_lt_aleph0_iff.1 ((rank_space hΩ hm fun _ => one_ne_zero).trans_lt Cardinal.natCast_lt_aleph0)
  have h1' : ∀ s : Sp F.Ω m, ∃ s' : Sp F.Ω m, ∀ w, σ (s.1 w) = c w * s'.1 (t w) := fun s =>
    let ⟨f', h, e⟩ := h1 s.1 s.2; ⟨⟨f', h⟩, e⟩
  have h2' : ∀ s' : Sp F.Ω m, ∃ s : Sp F.Ω m, ∀ w, σ (s.1 w) = c w * s'.1 (t w) := fun s =>
    let ⟨f', h, e⟩ := h2 s.1 s.2; ⟨⟨f', h⟩, e⟩
  choose S hS using h1'
  choose S' hS' using h2'
  have hSS : ∀ s, S' (S s) = s := fun s => Subtype.ext (funext fun w => σ.injective (by rw [hS', hS]))
  have hsm : ∀ (x : ℂ) s, S (x • s) = σ x • S s := fun x s => Subtype.ext (funext fun w => by
    obtain ⟨v, hv⟩ := honto w
    obtain ⟨κ, -, hκ⟩ := ev m hv
    rw [hκ, hκ]
    congr 1
    refine mul_left_cancel₀ (ht v).2 ?_
    rw [← hS]
    change σ (x * s.1 v) = c v * (σ x * (S s).1 (t v))
    rw [map_mul, hS, mul_left_comm])
  have key : ∀ (A A' B' : Sp F.Ω m → Sp F.Ω m) (p q : E g → E g), (∀ v, ∃ α, ∀ s, (A s).1 v = α * s.1 (p v)) →
      (∀ v, ∃ β, ∀ s, (B' s).1 v = β * s.1 (q v)) → (∀ s, B' (A' s) = s) → (∀ v, ∃ a, q (t (p v)) = t v + lat F.Ω a) →
      ∃ γ : ℂ, ∀ s, S (A s) = γ • A' (S s) := by
    intro A A' B' p q hp hq hB hpq
    obtain ⟨γ, hγ⟩ := scalar (Sp F.Ω m) (fun s => s.2.diff) (fun s => S (A (S' (B' s)))) fun w => by
      obtain ⟨v, hv⟩ := honto w
      obtain ⟨κ, -, hκ⟩ := ev m hv
      obtain ⟨μ, -, hμ⟩ := ev m (hpq v)
      obtain ⟨α, hα⟩ := hp v
      obtain ⟨β, hβ⟩ := hq (t (p v))
      refine ⟨(c v)⁻¹ * (σ α * (c (p v) * (β * μ))), fun s => ?_⟩
      have e := hS (A (S' (B' s))) v
      rw [hα, map_mul, hS', hβ, hμ, ← inv_mul_eq_iff_eq_mul₀ (ht v).2] at e
      rw [hκ, hκ, ← e]
      ring
    refine ⟨γ, fun s => ?_⟩
    have e := hγ (A' (S s))
    rwa [hB, hSS] at e
  obtain ⟨δ, hδ⟩ := key (inv _ m) (inv _ m) (inv _ m) Neg.neg Neg.neg (fun v => ⟨1, fun s => (one_mul _).symm⟩)
    (fun v => ⟨1, fun s => (one_mul _).symm⟩) (Grp.inv_inv _ m) fun v => by
      have e := hF.add hσ (ht v).1 (ht (-v)).1
      rw [add_neg_cancel] at e
      obtain ⟨a, ha⟩ := huniq h00 e
      refine ⟨a, ?_⟩
      change -t (-v) = _
      rw [neg_eq_iff_add_eq_zero]
      exact Eq.trans (by abel) ha.symm
  choose γ hγ using fun a => key (U hΩ hm a) (U hΩ hm (u *ᵥ a)) (U hΩ hm (-(u *ᵥ a))) (· + fr F.Ω m a)
    (· + fr F.Ω m (-(u *ᵥ a))) (fun v => ⟨_, fun s => sh_apply m _ s.1 v⟩) (fun v => ⟨_, fun s => sh_apply m _ s.1 v⟩)
    (U_neg hΩ hm _) fun v => by
      obtain ⟨b, hb⟩ := huniq (ht (v + fr F.Ω m a)).1 (hF.add hσ (ht v).1 (hu a))
      refine ⟨b, ?_⟩
      simp only [hb, fr_neg]
      abel
  let s₀ : Sp F.Ω m := ⟨f, hf⟩
  have hs₀ : S s₀ ≠ 0 := fun z => hf0 (funext fun w => σ.injective (by
    have e := hS s₀ w
    rw [z] at e
    simpa using e))
  have hδ1 : δ * δ = 1 := by
    have e := hδ (inv _ m s₀)
    rw [Grp.inv_inv, hδ, Grp.inv_smul, Grp.inv_inv, smul_smul] at e
    exact smul_left_injective ℂ hs₀ (e.symm.trans (one_smul ℂ _).symm)
  have hγ1 : ∀ a, γ (-a) = γ a := fun a => by
    have e := hδ (U hΩ hm (-a) s₀)
    rw [inv_U, neg_neg, hγ, hγ, hδ, U_smul, Grp.inv_smul, smul_smul, smul_smul, inv_U, mulVec_neg, neg_neg] at e
    have hne : inv _ m (S s₀) ≠ 0 := fun z => hs₀ (by rw [← Grp.inv_inv _ m (S s₀), z]; rfl)
    have e' : γ a * δ = δ * γ (-a) := smul_left_injective ℂ (U_ne hΩ hm _ hne) e
    linear_combination (γ a - γ (-a)) * hδ1 - δ * e'
  have hγ2 : ∀ a, γ a * γ a = 1 := fun a => by
    have e := hγ (-a) (U hΩ hm a s₀)
    rw [U_neg, hγ, U_smul, mulVec_neg, U_neg, smul_smul, hγ1] at e
    exact smul_left_injective ℂ hs₀ (e.symm.trans (one_smul ℂ _).symm)
  have hU : ∀ a s, S (U hΩ hm (2 • a) s) = U hΩ hm (2 • u *ᵥ a) (S s) := fun a s => by
    rw [U_two, U_two, hγ, hγ, U_smul, smul_smul, hγ2, one_smul]
  obtain ⟨κ, hκ0, hκ⟩ := ev m (huniq (ht 0).1 h00)
  refine ⟨((c 0 * κ) • S s₀).1, ((c 0 * κ) • S s₀).2,
    fun z => smul_ne_zero (mul_ne_zero (ht 0).2 hκ0) hs₀ (Subtype.ext z), fun a ε h => ?_, fun a => ?_, fun a b => ?_⟩
  · have e : U hΩ hm (2 • a) s₀ = ε • s₀ := Subtype.ext h
    have e' : U hΩ hm (2 • u *ᵥ a) ((c 0 * κ) • S s₀) = σ ε • (c 0 * κ) • S s₀ := by
      rw [U_smul, ← hU, e, hsm, smul_comm]
    exact congrArg Subtype.val e'
  · change σ ((U hΩ hm (2 • a) s₀).1 0) = (U hΩ hm (2 • u *ᵥ a) ((c 0 * κ) • S s₀)).1 0
    rw [U_smul, ← hU, hS, hκ, ← mul_assoc]
    rfl
  · have e := hU a (U hΩ hm (2 • b) s₀)
    rw [hU b, U_U, U_U, hsm, ← smul_add, ← smul_add, hU, mulVec_add, ee_two_smul_two_smul_eq_exp hm, ee_two_smul_two_smul_eq_exp hm] at e
    exact smul_left_injective ℂ (U_ne hΩ hm _ hs₀) e

end AbelianMotives.ClassicalResults₂.PeriodTheorem
