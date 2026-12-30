import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex Filter Topology
open SiegelFamily (sym siegel pos)
open scoped Real

namespace HtSys
variable {g : ℕ}

theorem intMat_mul (a b : Mx g ℤ) : intMat ℝ (a * b) = intMat ℝ a * intMat ℝ b := Matrix.map_mul (f := Int.castRingHom ℝ)

theorem intMat_mem (s : Sp g ℤ) : intMat ℝ s.1 ∈ Sp g ℝ := SymplecticGroup.map_mem s.2 (Int.castRingHom ℝ)

theorem commute_real {s : Mx g ℤ} {f : Mx g ℚ} (h : Commute (intMat ℚ s) f) : Commute (intMat ℝ s) (rat ℝ f) := by
  convert h.map (Rat.castHom ℝ).mapMatrix using 1
  · ext i j
    simp
  · rfl

theorem rel_unique (hC : SiegelSpaceComplexStructures) {s : Mx g ℝ} (hs : s ∈ Sp g ℝ) {τ τ' τ'' : sym g} (h' : τ' ∈ siegel g) (h'' : τ'' ∈ siegel g)
    (r' : Rel s τ τ') (r'' : Rel s τ τ'') : τ' = τ'' := by
  have hu : IsUnit s := (isUnit_iff_isUnit_det s).2 (SymplecticGroup.symplectic_det hs)
  exact ((hC g).2.1 _ ((hC g).1 _ h'').2).unique ⟨h', hu.mul_right_cancel (r'.trans r''.symm)⟩ ⟨h'', rfl⟩

theorem th_half (hQ : StQuasi) {s w : Mx g ℤ} (hs : s = 1 + 8 • w) {τ : sym g} (hτ : τ ∈ siegel g) (η : HomologyBasisIndex g → Fin 2) :
    th τ (intMat ℝ s *ᵥ half η) = th τ (half η) := by
  obtain ⟨m, hm⟩ : ∃ m : HomologyBasisIndex g → ℤ, m = w *ᵥ fun i => ((η i : ℕ) : ℤ) := ⟨_, rfl⟩
  have e : intMat ℝ s *ᵥ half η = half η + fun i => ((4 * m i : ℤ) : ℝ) := by
    have e1 : intMat ℝ s = 1 + (8 : ℝ) • intMat ℝ w := by
      ext i j
      simp only [hs, map_apply, Matrix.add_apply, Matrix.smul_apply]
      simp [one_apply]
    rw [e1, add_mulVec, one_mulVec, smul_mulVec]
    congr 1
    ext i
    simp only [hm, mulVec, dotProduct, half, Pi.smul_apply, smul_eq_mul, map_apply]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, (hQ g _).2 τ hτ fun i => 4 * m i]
  convert one_mul _
  rw [← exp_int_mul_two_pi_mul_I
    (∑ i, (8 * m (.inl i) * m (.inr i) + (η (.inl i) : ℕ) * m (.inr i) - m (.inl i) * (η (.inr i) : ℕ)))]
  congr 1
  simp only [half]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end HtSys
open HtSys

theorem stSys (hC : SiegelSpaceComplexStructures) (hS : StStable) (hCh : StChart) (hK : StCocompact) (hM : StMove) (hP : StComb) (hQ : StQuasi)
    (hD : StDegree) (hI : ThetaNullImmersion) : StSys := by
  intro g D
  obtain ⟨C⟩ := hCh g D
  choose f hf hf' using fun γ : D.Γ => (hC g).2.2.2 _ (intMat_mem γ.1)
  have sg : Set.MapsTo C.κ C.B (siegel g) := fun x hx => (C.bij.mapsTo hx).1
  have back {τ} (h : τ ∈ D.X) : C.κ' τ ∈ C.B ∧ C.κ (C.κ' τ) = τ := by
    obtain ⟨y, hy, rfl⟩ := C.bij.surjOn h
    rw [C.left hy]
    exact ⟨hy, rfl⟩
  obtain ⟨act, hact⟩ : ∃ act : D.Γ → (Fin C.n → ℂ) → Fin C.n → ℂ, act = fun γ => C.κ' ∘ f γ ∘ C.κ := ⟨_, rfl⟩
  have key (γ : D.Γ) {x} (hx : x ∈ C.B) : act γ x ∈ C.B ∧ Rel (intMat ℝ γ.1.1) (C.κ x) (C.κ (act γ x)) := by
    have h := hf' γ _ (sg hx)
    have h' := back ((hS g D).2.1 _ (intMat_mem γ.1) (fun a ha => commute_real (γ.2.2 a ha)) _ (C.bij.mapsTo hx) _ h.1 h.2)
    rw [hact]
    exact ⟨h'.1, by simpa only [Function.comp_apply, h'.2] using h.2⟩
  have uniq (γ : D.Γ) {x y} (hx : x ∈ C.B) (hy : y ∈ C.B) (r : Rel (intMat ℝ γ.1.1) (C.κ x) (C.κ y)) : act γ x = y :=
    C.bij.injOn (key γ hx).1 hy (rel_unique hC (intMat_mem γ.1) (sg (key γ hx).1) (sg hy) (key γ hx).2 r)
  have ex (γ : D.Γ) (x) : ∃ c : ℂ, x ∈ C.B → c ≠ 0 ∧ ∀ a, th (C.κ (act γ x)) (intMat ℝ γ.1.1 *ᵥ a) = c * th (C.κ x) a := by
    by_cases hx : x ∈ C.B
    · obtain ⟨c, hc⟩ := hM g _ γ.1.2 γ.2.1 _ (sg hx) _ (sg (key γ hx).1) (key γ hx).2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose c hc hc' using ex
  have null (γ : D.Γ) (η) (x) (hx : x ∈ C.B) : th (C.κ (act γ x)) (half η) = c γ x * th (C.κ x) (half η) := by
    obtain ⟨w, hw⟩ := γ.2.1
    rw [← hc' γ x hx, th_half hQ hw (sg (key γ hx).1)]
  obtain ⟨K, hK1, hK2, hK3⟩ := hK g D
  obtain ⟨N, hN⟩ := hD C.n C.B (C.κ' '' K) (HomologyBasisIndex g → Fin 2) (fun η x => th (C.κ x) (half η))
    (fun x x' k => x' ∈ C.B ∧ ∃ γ, x = act γ x' ∧ k = c γ x') C.isOpen
    (hK1.image_of_continuousOn (C.analytic'.continuousOn.mono fun τ h => (hK2 h).1))
    (by rintro _ ⟨τ, h, rfl⟩; exact (back (hK2 h)).1)
    (fun η => (hQ g (half η)).1.comp C.analytic sg) (fun x hx => (hI g D C).1 _ (sg hx)) (hI g D C).2
    (fun x hx => by
      obtain ⟨γ, hγ, τ, hτ, r⟩ := hK3 _ (C.bij.mapsTo hx)
      have h := back (hK2 hτ)
      exact ⟨_, ⟨τ, hτ, rfl⟩, _, h.1, ⟨γ, hγ⟩, (uniq ⟨γ, hγ⟩ h.1 hx (by rwa [h.2])).symm, rfl⟩)
    (by rintro _ x _ ⟨hx, γ, rfl, rfl⟩ η; exact null γ η x hx)
  refine ⟨{ toChart := C, act := act, c := c, maps := fun γ x hx => (key γ hx).1, an := fun γ => ?_, one := fun x hx => ?_,
            mul := fun γ γ' x hx => ?_, ne := hc, move := fun γ a x hx => hc' γ x hx a,
            moveP := fun γ a x hx => (hP g).2 _ γ.1.2 γ.2.1 _ (sg hx) _ (sg (key γ hx).1) _ (hc' γ x hx) a,
            null := null, degree := ⟨N, fun e G H hG hH h => hN e G H hG hH ?_⟩ }⟩
  · rw [hact]
    exact C.analytic'.comp ((hf γ).comp C.analytic sg) fun x hx => (hf' γ _ (sg hx)).1
  · refine uniq 1 hx hx ?_
    rw [show intMat ℝ (1 : D.Γ).1.1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, Rel, mul_one, one_mul]
  · refine uniq _ hx (key γ (key γ' hx).1).1 ?_
    have r : _ = _ := (key γ (key γ' hx).1).2
    have r' : _ = _ := (key γ' hx).2
    rw [show intMat ℝ (γ * γ').1.1 = intMat ℝ γ.1.1 * intMat ℝ γ'.1.1 from intMat_mul _ _, Rel, ← mul_assoc, r, mul_assoc, r',
      mul_assoc]
  · rintro _ x _ ⟨hx, γ, rfl, rfl⟩
    exact h γ x hx

end AbelianMotives.ClassicalResults₂.HalfTwist₂
