import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian Matrix
open scoped ComplexConjugate

namespace Basic'
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}
variable (B : Basic' X) {x : Fin X.m → Qbar} {p : ℕ} {v : AbsoluteValue Qbar ℝ}
include B

theorem torsion_ne (hx : X.IsPointOfBase x) (a) : X.torsion x a ≠ 0 := (B.gal_torsion 1 a hx).1

theorem red_self (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (hx : X.IsPointOfBase x) (h : ∀ i, v (x i) ≤ 1) : X.red v x x = 1 :=
  ext_torsion fun a j => by
    rw [coe_one, one_mulVec]
    exact (B.red_torsion _ _ hv hp hx hx (.refl h)).1 (.refl (B.torsion_ne hx _))

theorem same_torsion (hx : X.IsPointOfBase x) {a b} : Same (X.torsion x a) (X.torsion x b) ↔ ‖a - b‖ ≤ 1 := by
  have key {p v} (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (h : ∀ i, v (x i) ≤ 1) :
      HaveSameReduction v (X.torsion x a) (X.torsion x b) ↔ ‖a - b‖ ≤ 1 := by
    rw [B.red_torsion a b hv hp hx hx (.refl h), B.red_self hv hp hx h, coe_one, one_mulVec]
  refine ⟨fun h => ?_, fun h => same_iff.2 ⟨B.torsion_ne hx _, B.torsion_ne hx _, fun i j => ?_⟩⟩
  · obtain ⟨p, v, hv, hp, k⟩ := exists_integral x X.p₀
    exact (key hv hp k).1 h.meet
  · obtain ⟨p, v, hv, hp, k⟩ := exists_integral (Sum.elim (Sum.elim x fun _ : Unit =>
      (X.torsion x a i * X.torsion x b j - X.torsion x a j * X.torsion x b i)⁻¹)
      (Sum.elim (X.torsion x a) (X.torsion x b))) X.p₀
    have l := ((key hv hp fun i => k (.inl (.inl i))).2 h).minor_lt (fun i => k (.inr (.inl i)))
      (fun i => k (.inr (.inr i))) i j
    by_contra n
    have := k (.inl (.inr ()))
    rw [Sum.elim_inl, Sum.elim_inr, map_inv₀, inv_le_one₀ (v.pos (sub_ne_zero.2 n))] at this
    exact l.not_ge this

theorem gal_one (hx : X.IsPointOfBase x) : X.gal 1 x = 1 := ext_torsion fun a j => by
  rw [coe_one, one_mulVec]
  exact (B.same_torsion hx).1 (B.gal_torsion 1 _ hx).symm

theorem gal_mul (hx : X.IsPointOfBase x) (σ τ : GalQ) : X.gal (σ * τ) x = X.gal σ (τ ∘ x) * X.gal τ x := ext_torsion fun a j => by
  rw [coe_mul, ← mulVec_mulVec]
  exact (B.same_torsion (hx.gal (σ * τ))).1 <| (B.gal_torsion (σ * τ) _ hx).symm.trans <|
    ((B.gal_torsion τ _ hx).map (σ : Qbar →+* Qbar)).trans (B.gal_torsion σ _ (hx.gal τ))

theorem gal_inv_mul (hx : X.IsPointOfBase x) (σ : GalQ) : X.gal σ⁻¹ (σ ∘ x) * X.gal σ x = 1 := by
  rw [← B.gal_mul hx, inv_mul_cancel, B.gal_one hx]

theorem gal_mul_inv (hx : X.IsPointOfBase x) (σ : GalQ) : X.gal σ x * X.gal σ⁻¹ (σ ∘ x) = 1 :=
  mul_eq_one_comm.1 (B.gal_inv_mul hx σ)

theorem isUnit_gal (hx : X.IsPointOfBase x) (σ : GalQ) : IsUnit (X.gal σ x) := ⟨⟨_, _, B.gal_mul_inv hx σ, B.gal_inv_mul hx σ⟩, rfl⟩

theorem betti_gal (hx : X.IsPointOfBase x) (e : Qbar →+* ℂ) (σ : GalQ) :
    X.betti (σ ∘ x) e = X.gal σ x * X.betti x (e.comp σ) := ext_torsion fun a j => by
  rw [coe_mul, ← mulVec_mulVec]
  exact (B.same_torsion (hx.gal σ)).1 <| .of_map e <| (B.betti_torsion e a j (hx.gal σ)).trans <|
    (B.betti_torsion (e.comp σ) a j hx).symm.trans ((B.gal_torsion σ _ hx).map e)

theorem betti_conj (hx : X.IsPointOfBase x) (e : Qbar →+* ℂ) : ∃ S : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ,
    (∀ a, ‖X.period (conj ∘ e ∘ x) (intMat ℝ S *ᵥ a)‖ = ‖X.period (e ∘ x) a‖) ∧
    X.betti x ((starRingEnd ℂ).comp e) * intMat ℤ_[ℓ] S = X.betti x e := by
  obtain ⟨S, h⟩ := B.theta_conj (hx.map e)
  refine ⟨S, fun a => (h a).1, ext_torsion fun a j => ?_⟩
  have k := (h fun i => a i / ℓ ^ j).2
  rw [intMat_mulVec_div] at k
  rw [coe_mul, ← mulVec_mulVec, show (intMat ℤ_[ℓ] S).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = intMat ℚ_[ℓ] S from rfl,
    intMat_mulVec_div]
  exact (B.same_torsion hx).1 <| .of_map ((starRingEnd ℂ).comp e) <| (B.betti_torsion _ _ j hx).trans <|
    k.symm.trans ((B.betti_torsion e a j hx).map (starRingEnd ℂ)).symm

theorem isUnit_betti (hx : X.IsPointOfBase x) (e : Qbar →+* ℂ) : IsUnit (X.betti x e) := by
  have zero (a : ℤ_[ℓ]) : PadicInt.toZMod a = 0 ↔ ¬ IsUnit a := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; rfl
  rw [isUnit_iff_isUnit_det]
  by_contra n
  rw [← zero, RingHom.map_det] at n
  obtain ⟨a, ha, h⟩ := exists_mulVec_eq_zero_iff.2 n
  obtain ⟨a, rfl⟩ := (ZMod.intCast_surjective (n := ℓ)).comp_left a
  have pos : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have s := (B.same_torsion hx (a := (X.betti x e).map (↑) *ᵥ fun i => a i / ℓ ^ 1)
    (b := (X.betti x e).map (↑) *ᵥ fun i => ((0 : HomologyBasisIndex g → ℤ) i : ℤ) / ℓ ^ 1)).2 <| by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 <| PadicInt.not_isUnit_iff.1 <|
      (zero (∑ k, X.betti x e i k * a k)).1 (by simpa [mulVec, dotProduct] using congrFun h i)
    have hc := congrArg PadicInt.Coe.ringHom hc
    simp only [map_sum, map_mul, map_intCast, map_natCast] at hc
    simp only [Pi.sub_apply, mulVec, dotProduct, coe_eq, map_apply, ← mul_div_assoc, ← Finset.sum_div, hc]
    simpa [(Fact.out : ℓ.Prime).ne_zero] using show ‖PadicInt.Coe.ringHom c‖ ≤ 1 from c.norm_le_one
  have := (B.theta_same _ _ (hx.map e)).1 <|
    (B.betti_torsion e a 1 hx).symm.trans ((s.map e).trans (B.betti_torsion e 0 1 hx))
  refine ha (funext fun i => ?_)
  obtain ⟨k, hk⟩ := this i
  have : a i = k * ℓ := by
    simp only [pow_one, Pi.zero_apply, Int.cast_zero, zero_div, sub_zero, div_eq_iff pos.ne'] at hk
    exact_mod_cast hk
  simp [this]

end Basic'
end AbelianMotives.ClassicalResults₂
