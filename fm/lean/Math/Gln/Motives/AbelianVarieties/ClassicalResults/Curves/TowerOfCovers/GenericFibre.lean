import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.TowerTranslations

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Pre MvPolynomial
open scoped PowerSeries Polynomial

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n} {ℓ : ℕ} [Fact ℓ.Prime]

namespace Lim
variable {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (D : Derivation K S S) (φ : R →+* K) (p : V n S)

theorem der_eval₂ (G : MvPolynomial (Fin (n + 1)) R) : D (eval₂ ((algebraMap K S).comp φ) p G) =
    ∑ i, eval₂ ((algebraMap K S).comp φ) p (pderiv i G) * D (p i) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [hG, hH, add_mul, Finset.sum_add_distrib]
  | mul_X G k hG =>
    have this (i) : eval₂ ((algebraMap K S).comp φ) p (pderiv i (G * X k)) * D (p i) =
        (if k = i then eval₂ ((algebraMap K S).comp φ) p G * D (p i) else 0) +
          p k * (eval₂ ((algebraMap K S).comp φ) p (pderiv i G) * D (p i)) := by
      rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]
      split_ifs with h
      · subst h; rw [pderiv_X_self, eval₂_one]; ring
      · rw [pderiv_X_of_ne h, eval₂_zero]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, ← hG]
    rw [eval₂_mul, eval₂_X, D.leibniz, smul_eq_mul, smul_eq_mul]

theorem der_lin (l : V n R) : D (lin ((algebraMap K S).comp φ) l p) = lin ((algebraMap K S).comp φ) l (D ∘ p) := by
  simp [lin]

end Lim

open Lim in
theorem realGeneric_of (hM : M.IsModel g) (hB : RepBasic M) (hD : CurveDomain M g) (hR : CurveRank M g)
    (hL : RealLevel M g ℓ) : RealGeneric M g ℓ := by
  intro s φ tor C c d δ hd hδ
  have B (j : ℕ) : M.Rep φ s.σ s.υ (ℓ ^ j) := (hB.nonempty φ s.σ s.υ _ (isUnit_pow ℓ j)).some
  choose α hα using fun j => exists_hom c.lim j (B j)
  have hl (j) : (α j).range = C.level j := hL s φ tor C c j (B j) (α j) (hα j)
  have fits := c.lim.fits
  have ht : C.t = lin ((algebraMap Qbar C.A).comp φ) s.τ c.p := c.y 0
  have hy (k) : C.y (Fin.succ k) = c.p k - algebraMap Qbar C.A (φ (s.o k)) := by
    rw [c.y]; simp [Setup.Y, fits.2.1]
  obtain ⟨B₀, α₀, hα₀, hl₀⟩ : ∃ (B₀ : M.Rep φ s.σ s.υ 1) (α₀ : B₀.B →ₐ[Qbar] C.A),
      M.Maps α₀.toRingHom B₀.Q (c.Q 0) ∧ α₀.range = C.level 0 := ⟨B 0, α 0, hα 0, hl 0⟩
  have has : M.Has (1 • c.Q 0) c.p := by rw [one_nsmul]; exact fits.1
  have hp (k) : α₀ (B₀.p k) = c.p k := congr($(hM.rep_p B₀ hα₀ has fits.2.1) k)
  have hτ : α₀ (B₀.fn s.τ) = C.t := ht ▸ hM.rep_fn B₀ hα₀ has fits.2.1 s.τ
  have ev (F : MvPolynomial (Fin (n + 1)) Qbar) : α₀ (aeval B₀.p F) = aeval c.p F := by
    rw [← AlgHom.comp_apply, comp_aeval]; simp only [hp]
  refine ⟨?_, c.taylor_t, fun i => ?_, fun a b => ?_, fun f => ?_, ?_, fun i => ?_, fun u => ?_⟩
  · have : Nontrivial C.A := C.taylor.toRingHom.domain_nontrivial
    have : NoZeroDivisors C.A := ⟨fun {x y} e => by
      obtain ⟨i, hi⟩ := c.lim.exhaust x
      obtain ⟨j, hj⟩ := c.lim.exhaust y
      obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 (hi (max i j) (le_max_left i j) _ _ (hα _))
      obtain ⟨y, rfl⟩ := (AlgHom.mem_range _).1 (hj (max i j) (le_max_right i j) _ _ (hα _))
      have := hD s Qbar φ _ (isUnit_pow ℓ _) (B (max i j))
      rw [← map_mul, map_eq_zero_iff _ (c.lim.inj _ _ _ (hα _))] at e
      exact (mul_eq_zero.1 e).imp (fun h => by rw [h, map_zero]) fun h => by rw [h, map_zero]⟩
    exact NoZeroDivisors.to_isDomain _
  · refine Fin.cases ?_ (fun k => ?_) i
    · rw [show C.y 0 = C.t from rfl, c.taylor_t, PowerSeries.constantCoeff_X]
    · have h1 := hM.fits_map (c.taylor_zero 0) fits
      have h2 := (hM.origin_fits s φ).1
      have h3 : PowerSeries.constantCoeff (C.taylor (c.p k)) = φ (s.o k) :=
        congr($(hM.coords_unique h1.1 h2.1 h1.2.1 h2.2.1) k)
      simp [hy, h3]
  · have : (C.deck (a + b)).toAlgHom.toRingHom = (C.deck a).toAlgHom.toRingHom.comp (C.deck b).toAlgHom.toRingHom := by
      refine Lim.ext hM c.lim (RingHom.ext fun c => by simp) (c.deck (a + b)) fun j => ?_
      rw [Lim.div_add, map_add tor]
      exact maps_comp (c.deck a j) (c.deck b j)
    exact AlgEquiv.ext fun x => congr($this x)
  · obtain ⟨j, hj⟩ := c.lim.exhaust f
    exact ⟨j, hl j ▸ hj j le_rfl _ _ (hα j)⟩
  · rw [← hl₀]
    refine le_antisymm (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hx
      obtain ⟨F, rfl⟩ := (hB.one B₀).1 x
      have : Algebra.adjoin Qbar (Set.range c.p) ≤ Algebra.adjoin Qbar (Set.range C.y) := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨k, rfl⟩
        rw [eq_add_of_sub_eq (hy k).symm]
        exact add_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ _)
      rw [ev]
      refine this ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    · rintro _ ⟨i, rfl⟩
      refine Fin.cases ⟨_, hτ⟩ (fun k => ?_) i
      rw [hy]
      exact sub_mem (⟨_, hp k⟩ : c.p k ∈ α₀.range) (Subalgebra.algebraMap_mem _ _)
  · rw [← hl₀]
    have hC : algebraMap Qbar Qbar⟦X⟧ = PowerSeries.C := RingHom.ext fun c => by simp
    refine Fin.cases ?_ (fun k => ?_) i
    · refine ⟨α₀ (Polynomial.aeval (B₀.fn s.τ) (δ.map φ)), ⟨_, rfl⟩, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, hτ, show C.y 0 = C.t from rfl, c.taylor_t,
        PowerSeries.derivative_X, mul_one, Polynomial.aeval_def, hC, Polynomial.eval₂_C_X_eq_coe]
    · obtain ⟨F, hF⟩ := hδ.2.2 k
      have e : C.taylor.toRingHom.comp ((algebraMap Qbar C.A).comp φ) = (algebraMap Qbar Qbar⟦X⟧).comp φ :=
        RingHom.ext fun r => C.taylor.commutes _
      have h1 := hM.fits_map (maps_map e (c.Q 0)) fits
      have h2 := (hM.has_on h1.1).2
      have h3 : lin ((algebraMap Qbar Qbar⟦X⟧).comp φ) s.τ (C.taylor.toRingHom ∘ c.p) = .X := by
        rw [← map_lin e, ← ht]; exact c.taylor_t
      have := hF Qbar⟦X⟧ _ _ (PowerSeries.derivative ∘ C.taylor.toRingHom ∘ c.p) ⟨h2, h1.2⟩
        (mem_tangent.2 fun a => (der_eval₂ _ φ _ _).symm.trans (by rw [h2 a, map_zero]))
        (by rw [← der_lin, h1.2.1, Derivation.map_one_eq_zero]) fun k => by rw [← der_lin, h1.2.2, map_zero]
      rw [← der_lin, h3, PowerSeries.derivative_X, mul_one, ← Polynomial.eval₂_map, ← e, ← eval₂_comp_left, hC,
        Polynomial.eval₂_C_X_eq_coe] at this
      refine ⟨α₀ (aeval B₀.p (MvPolynomial.map φ F)), ⟨_, rfl⟩, ?_⟩
      rw [ev, aeval_def, eval₂_map, hy, map_sub, map_sub, C.taylor.commutes, Derivation.map_algebraMap, sub_zero]
      exact this.symm
  · choose w hw using fun i => (AlgHom.mem_range α₀).1 (hl₀.ge (u i).2)
    obtain ⟨P, hP, e⟩ := (hR s φ d hd).2 B₀ w
    refine ⟨P, hP, ?_⟩
    simpa [← Polynomial.aeval_algHom_apply, hτ, hw] using congrArg α₀ e

end AbelianMotives.ClassicalResults₂.Cv
