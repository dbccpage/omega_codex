import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.CanonicalLiftFrobenius
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.TorusTorsion

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix Polynomial
open ComplexMultiplication (Mx Sep Tor cls act Carries IsCM Induces)
open ComplexMultiplication.OrdinaryFrobeniusFactorisation ComplexMultiplication.HConjTor
open SiegelFamily (sym siegel pos HasPeriod chg)

namespace Fixed
variable {g ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} {z z' : Fin X.m → ℂ} {T T' c γ : Mx g ℤ} {τ τ' : sym g}

theorem intMat_J (R : Type) [CommRing R] : intMat R (J (Fin g) ℤ) = J (Fin g) R := by
  ext i k
  rcases i with i | i <;> rcases k with k | k <;> simp [J, one_apply]

theorem chg_induces {L} (h : Induces X z z' c L) (hγ : c * T = T' * γ) (a) :
    L (chg (X.period z) T a) = chg (X.period z') T' (intMat ℝ γ *ᵥ a) := by
  rw [chg, chg, h, mulVec_mulVec, mulVec_mulVec, ← intMat_mul, ← intMat_mul, hγ]

theorem form_of {L} {r : ℕ} (s : Per X z T τ) (s' : Per X z' T' τ') (h : Induces X z z' c L) (n : ∀ w, ‖L w‖ ^ 2 = r * ‖w‖ ^ 2)
    (hγ : c * T = T' * γ) : γᵀ * J (Fin g) ℤ * γ = r • J (Fin g) ℤ := by
  refine intMat_inj ℝ (ext_form fun a b => ?_)
  rw [intMat_mul, intMat_mul, intMat_nsmul, intMat_J, smul_mulVec, dotProduct_smul, nsmul_eq_mul, ← s.2.1, ← im_inner L n,
    chg_induces h hγ, chg_induces h hγ, s'.2.1, form_mulVec]
  rfl

theorem rel_of {L} (s : Per X z T τ) (s' : Per X z' T' τ') (h : Induces X z z' c L) (n : ∀ w, ‖L w‖ ^ 2 = 1 * ‖w‖ ^ 2)
    (hγ : c * T = T' * γ) : Rel τ τ' γ := by
  refine ⟨(form_of (r := 1) s s' h (by simpa using n) hγ).trans (one_smul _ _), ?_⟩
  obtain ⟨A, hA⟩ := s.2.2
  obtain ⟨A', hA'⟩ := s'.2.2
  refine ⟨A'.symm.toLinearEquiv.toLinearMap ∘ₗ L ∘ₗ A.toLinearEquiv.toLinearMap, fun a => ?_⟩
  change A'.symm (L (A (pos τ a))) = _
  rw [← hA, chg_induces h hγ, hA', A'.symm_apply_apply]

theorem per_of {L} (s : Per X z T τ) (h : Induces X z z' c L) (n : ∀ w, ‖L w‖ ^ 2 = 1 * ‖w‖ ^ 2) (hc : IsUnit c) :
    Per X z' (c * T) τ := by
  have k (a) : chg (X.period z') (c * T) a = L (chg (X.period z) T a) := by
    rw [chg_induces h (mul_one _).symm, intMat_one, one_mulVec]
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
    have := n w
    rw [hw] at this
    simpa using this.symm
  obtain ⟨A, hA⟩ := s.2.2
  refine ⟨hc.mul s.1, fun a b => ?_, A.trans (LinearEquiv.ofInjectiveEndo L inj).toContinuousLinearEquiv, fun a => ?_⟩
  · rw [k, k, im_inner L n, one_mul, s.2.1]
  · rw [k, hA]
    rfl

theorem exists_iso {p : ℕ} {P j} {D : DeligneModule g p P j} {e x y f f'} (h : IsCM X D e x f) (h' : IsCM X D e y f') :
    ∃ c L, IsUnit c ∧ c * f = f' ∧ Induces X (e ∘ x) (e ∘ y) c L ∧ ∀ w, ‖L w‖ ^ 2 = 1 * ‖w‖ ^ 2 := by
  obtain ⟨u, rfl⟩ := h.unit
  have k : f' * (u⁻¹ : (Mx g ℤ)ˣ) * u = f' := Units.inv_mul_cancel_right _ _
  obtain ⟨L, hL⟩ := induces_of_similar h (c := f' * (u⁻¹ : (Mx g ℤ)ˣ)) (y := y) (r := 1) (by rw [k]; exact h'.similar)
  exact ⟨_, L, h'.unit.mul (Units.isUnit _), k, hL⟩

theorem exists_quot (h : IsUnit T) (A : Mx g ℤ) : ∃ B, A = T * B := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨_, (Units.mul_inv_cancel_left u A).symm⟩

theorem torsion_act {N : ℕ} {t : Tor g} (h : N • t = 0) (c : Mx g ℤ) : N • act c t = 0 := by
  rw [← act_nsmul, h, act_zero]

theorem cong_of {N : ℕ} (hN : 0 < N) {A B : Mx g ℤ} (h : IsUnit T) (k : ∀ t : Tor g, N • t = 0 → act (T * A) t = act (T * B) t) :
    Cong N A B := by
  obtain ⟨S, hS⟩ := h.exists_left_inv
  refine congr_of_fr hN fun a => ?_
  have := congrArg (act S) (k _ (nsmul_fr hN a))
  rwa [← act_mul, ← act_mul, ← mul_assoc, ← mul_assoc, hS, one_mul, one_mul, act_fr, act_fr] at this

theorem ex_pow {M : ℕ} (hM : 0 < M) : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [ex, ← Complex.exp_nat_mul]
  refine (congrArg Complex.exp ?_).trans Complex.exp_two_pi_mul_I
  push_cast
  field_simp

end Fixed
open Fixed

theorem fUnramified (tr : IgusaTransformationFormula) (ro : InertiaFixesRootsOfUnity₂) : FUnramified := by
  intro g M X hM two mk cj ti go ine p Q j D e x₀ f₀ Δ T₀ τ q σ G cm₀ hτ s₀ nd hσ
  obtain ⟨w, ρ, hw, hρ, ext⟩ := id hσ
  have h30 : ¬ q ∣ 30 := fun h => nd ((h.mul_right _).mul_right _)
  have h7 : 7 ≤ q := by
    by_contra h
    have := hw.prime
    have : q < 7 := by omega
    interval_cases q <;> first | omega | exact absurd hw.prime (by decide)
  have hN : ¬ q ∣ 2 * M ^ 2 := fun h => by
    rcases (Nat.Prime.dvd_mul hw.prime).1 h with h | h
    · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
    · exact nd (((hw.prime.dvd_of_dvd_pow h).mul_left _).mul_right _)
  obtain ⟨x, f, cm, int⟩ := go p Q j D e x₀ f₀ q w G.sep cm₀ hw h7
  obtain ⟨c₀, L₀, u₀, -, i₀, n₀⟩ := exists_iso cm₀ cm
  have s := per_of s₀ i₀ n₀ u₀
  generalize c₀ * T₀ = T at s
  obtain ⟨τ', u, m, one, d', d0', hd'⟩ := mk σ (ro e q _ σ _ hσ hN (ex_pow hM)) τ hτ
  obtain ⟨κ, hκ, -⟩ := cj (e ∘ x) σ (cm.on.map e)
  obtain ⟨T', s', t⟩ := ti _ σ κ T τ τ' u (cm.on.map e) hκ s m
  obtain ⟨f', cm', k⟩ := ine p Q j D e x f Δ q w ρ σ κ G cm hw (by omega) (fun h => nd (h.mul_left _)) int hρ ext hκ
  rw [show σ ∘ e ∘ x = e ∘ ρ ∘ x from funext fun _ => ext _] at s'
  obtain ⟨c, L, -, rfl, i, n⟩ := exists_iso cm cm'
  obtain ⟨γ, hγ⟩ := exists_quot s'.1 (c * T)
  obtain ⟨B, hB⟩ := exists_quot cm.unit T
  have pos : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨v, hv⟩ : Cong (2 * M ^ 2) γ (u (2 * M ^ 2)) := cong_of pos s'.1 fun a ha => by
    rw [← t _ a pos ha, ← hγ, hB, ← mul_assoc, act_mul, act_mul f, k _ _ hN (torsion_act ha B)]
  obtain ⟨v', hv'⟩ := one
  obtain ⟨d, d0, hd⟩ := tr g M τ τ' γ hM two hτ m.tgt (rel_of s s' i n hγ) ⟨v + v', by rw [smul_add, ← hv, ← hv', sub_add_sub_cancel]⟩
  refine ⟨d' / d, div_ne_zero d0' d0, hd'.trans ?_⟩
  rw [hd, smul_smul, div_mul_cancel₀ _ d0]

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
