import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Notation
import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter TensorProduct

variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]

section
variable (V : GalRep R O) (M) (n : ℕ) {σ τ : GalQ}

theorem resConj_resConj (hσ : σ ∈ V.G) (hτ : τ ∈ V.G) (x : Res R (O ⊗[R] M) n) :
    Res.map n ((V.conj σ).rTensor M) (Res.map n ((V.conj τ).rTensor M) x) = Res.map n ((V.conj (σ * τ)).rTensor M) x := by
  have e : (V.conj σ).rTensor M ∘ₗ (V.conj τ).rTensor M = (V.conj (σ * τ)).rTensor M := by
    ext z y
    simp [V.map_mul σ hσ τ hτ, V.map_mul _ (inv_mem hτ) _ (inv_mem hσ), mul_assoc]
  obtain ⟨x⟩ := x
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun e x)

theorem resConj_one (x : Res R (O ⊗[R] M) n) : Res.map n ((V.conj 1).rTensor M) x = x := by
  have e : (V.conj 1).rTensor M = .id := by
    ext z y
    simp [V.map_one]
  obtain ⟨x⟩ := x
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun e x)

open Classical in
def twist (σ : GalQ) : Res R (O ⊗[R] M) n ≃+ Res R (O ⊗[R] M) n :=
  if h : σ ∈ V.G then
    { Res.map n ((V.conj σ).rTensor M) with
      invFun := Res.map n ((V.conj σ⁻¹).rTensor M)
      left_inv := fun x => (resConj_resConj M V n (inv_mem h) h x).trans (by rw [inv_mul_cancel, resConj_one])
      right_inv := fun x => (resConj_resConj M V n h (inv_mem h) x).trans (by rw [mul_inv_cancel, resConj_one]) }
  else .refl _

theorem twist_apply (h : σ ∈ V.G) (x : Res R (O ⊗[R] M) n) : twist M V n σ x = Res.map n ((V.conj σ).rTensor M) x := by
  unfold twist; split_ifs; rfl

theorem twist_symm_apply (h : σ ∈ V.G) (x : Res R (O ⊗[R] M) n) :
    (twist M V n σ).symm x = Res.map n ((V.conj σ⁻¹).rTensor M) x := by
  unfold twist; split_ifs; rfl

end

def hmarks (W : HeightedPlaceSystem) (V : GalRep R O) (g : AlgebraicPrime → GalQ) {n : ℕ} (y : W.Flag (Res R M n)) (v : AlgebraicPrime) :
    W.Flag (Res R (O ⊗[R] M) n) := ((Module.finrank R O : ℝ) • GalRep.mark W (V.ρ (g v)) y)

structure Horizon (W : HeightedPlaceSystem) (V : I → GalRep R O) (p n : I → ℕ) where
  K : I → Scaling.Level
  w : I → Weight
  g : I → AlgebraicPrime → GalQ
  C : I → ℝ
  size : I.HasSize C 0
  mem (i v) : g i v ∈ (V i).G
  sees (i) : (K i).Sees (g i)
  ker (i) : ∀ h ∈ (K i).H, h ∈ (V i).G ∧ (V i).ρ h - 1 ∈ mults R O (n i)
  marks : ∀ᶠ i in I.𝒰, ∀ {Ω : Type} {D : AlgebraicPrime → W.Flag Ω} {C' H : ℝ}, C i ≤ C' → (K i).Sees D →
    (∀ v, (D v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) → (∀ v, W.height (D v) ≤ .ofReal H) → Scaling.Marks W (K i) (p i) C' H (w i) D
  same {M : Type} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {s : I → ℝ} {Y : I → W.Boxes R M}
      {t : I → ℕ} {σ : I → GalQ} : (∀ i, 0 < s i) → W.LowLattice Y s → t ≤ n → (∀ᶠ i in I.𝒰, σ i ∈ (V i).G) →
    (W.generic I).Same
      (fun i => W.move (twist M (V i) (n i) (σ i)).toEquiv
        (Scaling.horizontal W (w i) (hmarks W (V i) (g i) (Y i (n i) (t i))) (s i) (σ i)))
      fun i => tensor W V s Y i (n i) (t i)

class HasHorizon (W : HeightedPlaceSystem) : Prop where
  horizon {I : Index} {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] {V : I → GalRep R O} {tr} {p n : I → ℕ} :
    Small V tr → Good V p → I.Modulus n → Nonempty (Horizon W V p n)
  continuous {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr} {s : I → ℝ} {Y : I → W.Boxes R M} {n t : I → ℕ} :
    Small V tr → (∀ i, 0 < s i) → W.LowLattice Y s → I.Modulus n → t ≤ n → ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in I.𝒰, ∀ u : ℝ,
      |u - Real.log (s i)| ≤ δ * I.U i →
      dist ((V i).tensor W (Real.exp u) (Y i) (n i) (t i)) (tensor W V s Y i (n i) (t i)) ≤ ε * √(I.U i)
  z_continuous {I : Index} {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] {V : I → GalRep R O} {tr}
      {n t : I → ℕ} : Small V tr → I.Modulus n → t ≤ n → ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in I.𝒰, ∀ u u' : ℝ, |u - u'| ≤ δ * I.U i →
    dist ((V i).shtuka W (Real.exp u) (n i) (t i)) ((V i).shtuka W (Real.exp u') (n i) (t i)) ≤ ε * √(I.U i)
  shifts {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr} {s Δ : I → ℝ} {Y : I → W.Boxes R M} {p : I → ℕ}
      (j : I → ℕ) : Small V tr → (∀ i, 0 < s i) → W.LowLattice Y s → Good V p → I.Negligible (Δ / s) →
    HoldsAtPlacesOverPrimeSequence W V p fun ω => Shifts W V s Y ω j Δ
  frob {I : Index} {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] {V : I → GalRep R O} {tr} {s Δ : I → ℝ}
      {ω : I → W.Place} (j : I → ℕ) : Small V tr → (∀ i, 0 < s i) → GoodPlace W V ω → I.Negligible (Δ / s) →
    let s' i := (W.char (ω i) : ℝ) ^ j i * s i
    (W.fibre I ω Δ).Bdd (Z W V s') (Z W V s) (fun i => (V i).conj (W.frob (ω i) ^ j i)) 0 ∧
    (W.fibre I ω Δ).Bdd (Z W V s) (Z W V s') (fun i => (V i).conj (W.frob (ω i) ^ j i)⁻¹) 0

end ShtukaTheory.Shtuka
