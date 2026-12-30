import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.TorsionPoints
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.CanonicalLiftFrobenius
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.TorusTorsion

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix
open ShtukaTheory.Abelian (Same HomologyBasisIndex Qbar GalQ intMat Family)
open ComplexMultiplication (Mx Tor cls act Carries)
open ComplexMultiplication.HConjTor (fr act_fr nsmul_fr exists_fr)
open SiegelFamily (Pts Frames)
open CalcAux

namespace StepAux
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

theorem fr_two (a : HomologyBasisIndex g → ℤ) : fr g 2 a = cls fun i => a i / 2 := congrArg cls (funext fun i => by rw [Nat.cast_ofNat])

theorem semi_conj (C : Calc X) (hH : SymmetricBundleHeisenbergGroup) (Φ : Frames X 3) {z z' : Pts X} {τ : ℂ →+* ℂ} {κ : Tor g ≃+ Tor g} {ι T}
    (hz : z'.1 = τ ∘ z.1) (hκ : Carries X τ z κ) (H : Heis X z ι T) {a a' : HomologyBasisIndex g → ℤ} (h : κ (fr g 2 a) = fr g 2 a') :
    (Φ.fr z').χ a' = (Φ.fr z).χ a := by
  obtain ⟨Q, hQ⟩ := C.ex z (fr g 2 a) z.2
  have hQ' := C.conj hκ hQ
  have H' := C.heis_conj z.2 hκ H
  rw [← hz] at hQ' H'
  rw [h, fr_two] at hQ'
  rw [fr_two] at hQ
  obtain ⟨sq, -, k, -⟩ := (hH ℓ g X Φ z).2 _ _ H
  have k' := ((hH ℓ g X Φ z').2 _ _ H').2.2.1 a' _ hQ'
  rw [map_mulVec, k a Q hQ] at k'
  have fix : τ ((Φ.fr z).χ a) = (Φ.fr z).χ a := by
    rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans (sq a)) with s | s <;> simp [s]
  refine smul_left_injective ℂ (C.ne hQ') (k'.symm.trans (funext fun i => ?_))
  simp [fix]

theorem semi_congr (C : Calc X) (hH : SymmetricBundleHeisenbergGroup) (Φ : Frames X 3) {z : Pts X} {ι T} (H : Heis X z ι T) {a a' : HomologyBasisIndex g → ℤ}
    (h : fr g 2 a = fr g 2 a') : (Φ.fr z).χ a = (Φ.fr z).χ a' := by
  obtain ⟨Q, hQ⟩ := C.ex z (fr g 2 a) z.2
  have hQ' := h ▸ hQ
  rw [fr_two] at hQ hQ'
  have k := ((hH ℓ g X Φ z).2 _ _ H).2.2.1
  exact smul_left_injective ℂ (C.ne hQ) ((k a Q hQ).symm.trans (k a' Q hQ'))

end StepAux
open StepAux

theorem fStep (hC : TorsionPointCalculus) (hH : SymmetricBundleHeisenbergGroup) (hV : FConverse) (hP : DeligneModuleMemberExistence) : DescentDatumMatrix := by
  intro ℓ _ g X Φ p Pol j D v e hv h3 ne o ty x f F₁ ι T P σ τ κ fl pre int hF H pt hσ hτ hκ
  have C := hC ℓ g X Φ
  have cm := (hP ℓ g X Φ p Pol j D v e hv h3 ne o ty).2.2 x f pre
  obtain ⟨f', cm', -, tor⟩ := fl p Pol j D v e x f σ τ κ hv ne o ty.2 cm int hσ hτ hκ
  obtain ⟨-, ⟨z, on⟩, rfl, pre⟩ := pre
  have on' := on_map τ on
  have comp : e ∘ σ ∘ x = τ ∘ e ∘ x := funext fun i => (hτ _).symm
  have uf : f * f'⁻¹ * f' = f := by rw [Matrix.mul_assoc, inv_mul cm'.unit, Matrix.mul_one]
  have uu : IsUnit (f * f'⁻¹) := cm.unit.mul (inv_unit cm'.unit)
  generalize f * f'⁻¹ = u at uf uu
  have key (t) (m : ℕ) (hm : ¬ p ∣ m) (ht : m • t = 0) : act u (κ t) = act F₁ t := by
    have := tor (act f⁻¹ t) m hm (by rw [← act_nsmul, ht, act_zero])
    rw [← act_mul, mul_inv cm.unit, act_one] at this
    rw [this, ← act_mul, ← act_mul, ← Matrix.mul_assoc, uf, ← hF, Matrix.mul_assoc, mul_inv cm.unit, Matrix.mul_one]
  obtain ⟨L, hL, len⟩ := ComplexMultiplication.OrdinaryFrobeniusFactorisation.induces_of_similar (c := u) (y := x) (r := 1) cm' (by rw [uf]; exact cm.similar)
  rw [comp] at hL
  have small {m : ℕ} (h : 0 < m) (h' : m ≤ 3) : ¬ p ∣ m := fun d => by have := Nat.le_of_dvd h d; omega
  obtain ⟨γ, mv⟩ := hV ℓ g X Φ ⟨_, on'⟩ ⟨_, on⟩ u L uu hL
    (fun w => by simpa using (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((len w).trans (one_mul _))) fun a' => by
      obtain ⟨a, ha⟩ := exists_fr (M := 2) two_pos (t := κ.symm (fr g 2 a')) (by rw [← map_nsmul, nsmul_fr two_pos, map_zero])
      have ha' : κ (fr g 2 a) = fr g 2 a' := by rw [ha, κ.apply_symm_apply]
      have k := key _ 2 (small two_pos (by norm_num)) (nsmul_fr two_pos a)
      rw [ha', act_fr, act_fr] at k
      rw [semi_conj C hH Φ (z := ⟨_, on⟩) (z' := ⟨_, on'⟩) rfl hκ H ha', semi_congr C hH Φ (z := ⟨_, on⟩) H k]
      have := pre.fixed (f⁻¹ *ᵥ a)
      rwa [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← hF, Matrix.mul_assoc, mul_inv cm.unit, Matrix.mul_one, one_mulVec] at this
  have pt' := isPt_act_of_moves_zero mv (C.conj hκ pt)
  rw [map_zero, act_zero] at pt'
  obtain ⟨c, hc, hc'⟩ := coef ((C.same on pt pt').2 rfl)
  have mv' := C.scale mv hc
  refine ⟨c • γ, u, mv', by rw [smul_mulVec, ← hc'], fun t ht => ?_, key⟩
  generalize c • γ = δ at mv'
  have un := (((hH ℓ g X Φ ⟨_, on⟩).2 _ _ H).2.2.2 _ _ (C.heis_move on' on mv' (C.heis_conj on hκ H))).2 (act F₁ t)
    (by rw [← act_nsmul, ht, act_zero])
  rw [← un, ← key t 3 (small three_pos le_rfl) ht,
    ← act_mul, inv_mul uu, act_one, κ.symm_apply_apply, Matrix.mul_assoc, inv_mul mv'.frame, Matrix.mul_one]

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
