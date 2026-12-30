import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.Statement
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Main
import Gln.PadicHodgeTheory.DeRham.PeriodRings.WeightsNontrivial
import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.DeRhamEndomorphisms
import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.ThinElements

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem IsDeRhamRepresentation.isAdmissible {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}
    (h : IsDeRhamRepresentation ρ) : IsAdmissible ρ := LocMainAux.isAdmissible h

theorem exists_lift_galoisAinf_deRhamPeriodRing (g : PadicAbsoluteGaloisGroup₃ p) : ∃ φ : BdR p →+* BdR p,
    (∀ a, φ (algebraMap _ _ (iota p a)) = algebraMap _ _ (iota p (galoisAinf g a))) ∧
    ∀ x ∈ filOne p, ∃ y ∈ filOne p, φ (algebraMap _ _ x) = algebraMap _ _ y := LocMainAux.exists_lift g

open LocMainAux Finset

variable (p) in
theorem loc : Loc p := by
  intro d _ _ ρ cont hρ C m₀
  obtain ⟨P, Δ, ε₁, hΔP, hΔ, hε₁, H⟩ := localIdentity p d ρ cont (fun h => hρ h.isAdmissible) (C + 2)
  have hQ : (0 : ℝ) < ((P + (C + 2) : ℕ) : ℝ) := by positivity
  have hε : 0 < min ε₁ (1 / ((P + (C + 2) : ℕ) : ℝ) / 2) := lt_min hε₁ (by positivity)
  replace H := H _ hε (min_le_left _ _)
  obtain ⟨K₀, H⟩ := H
  obtain ⟨K₁, big⟩ := exists_large hε (P * m₀) (4 + 2 * P) P
  refine ⟨P, P + (C + 2), _, max K₀ K₁, by omega, hε,
    (min_le_right _ _).trans_lt (half_lt_self (by positivity)), fun K i κ hK hi hκ => ?_⟩
  obtain ⟨n, v, k, R, Ψ, s, h, R', hn, hPK, -, hR, hv, sm, inv, main⟩ := H K i (le_of_max_le_left hK) hi _ rfl
  obtain ⟨big₁, big₂⟩ := big K i κ (le_of_max_le_right hK) hi hκ
  clear H big hi hκ
  generalize hσ : WittVector.teichmuller p (rt (3 * i / 2) (epsF p) - 1) = σ at main
  have hP : 0 < P := by omega
  have hniK : n + i ≤ K := (Nat.le_mul_of_pos_left _ hP).trans hPK
  have hκ : 4 * κ + (P * m₀ + P * (2 * κ)) ≤ i := by linarith
  refine ⟨n, Ψ, s, h, R', hn, hniK, sm, inv, fun g hg A A' hA hA' => ?_⟩
  obtain ⟨top, last⟩ := main g hg A A' hA hA'
  clear main hA hA' inv sm
  have thin : ∀ T : Finset ℕ, (∀ l ∈ T, i + κ + κ ≤ l) → T.card ≤ K →
      IsThin K (i + κ) (σ * galoisAinf g σ * ∏ l ∈ T, xi p l ^ P) := fun T hT card =>
    isThin_prod g hσ.symm (by omega) T hT
      (((Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ card) _)).trans_lt big₂).trans_le
        (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le κ))
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hPK
  rw [Nat.add_sub_cancel_left] at last
  rw [norm_cyclotomicCharSubOne_le_iff] at hg
  refine ⟨⟨σ * galoisAinf g σ, by simpa using thin ∅ (by simp) (by simp), fun e e' => ?_⟩, fun hg' e => ?_, fun e => ?_,
    fun hg' => ?_⟩
  · simpa only [mul_assoc] using top e e'
  · obtain ⟨y, hy⟩ := (norm_cyclotomicCharSubOne_le_iff g _).1 hg'
    have := add_mem (last e) (pow_mul_mem _ (zW p y ^ P * σ * galoisAinf g σ * XiProduct p P Δ i * R e))
    rw [hy, map_mul, map_pow, map_natCast] at this
    convert this using 1
    ring
  · obtain ⟨y, hy⟩ := hg
    have := add_mem (Ideal.mul_mem_left _ ((p : Ainf p) ^ ((P + (C + 2)) * i)) (last e))
      (pow_mul_mem _ ((p : Ainf p) ^ ((C + 2) * i) * zW p y ^ P * σ * galoisAinf g σ * XiProduct p P Δ i * R e))
    rw [hy, map_mul, map_pow, map_natCast] at this
    convert this using 1
    ring
  · rw [norm_cyclotomicCharSubOne_le_iff] at hg'
    obtain ⟨r, w, c, hr, hw⟩ := exists_unit_part hg hg' P (P * (n + i) + L)
    have hw' := congrArg (zW p) hw
    simp only [map_mul, map_add, map_pow, map_natCast] at hw'
    have split : XiProduct p P Δ i = (∏ j ∈ Icc 1 i, xi p j ^ (P - Δ)) *
        ((∏ j ∈ Ioc i (i + 2 * κ), xi p j ^ P) * ∏ j ∈ Ioc (i + 2 * κ) (2 * i), xi p j ^ P) := by
      rw [prod_Ioc_consecutive _ (by omega) (by omega), XiProduct, Icc_add_one_left_eq_Ioc]
    refine ⟨Pi.single k (w : ℤ), _, (p : Ainf p) ^ (L + P * (n + r)) * (∏ j ∈ Icc 1 i, xi p j ^ (P - Δ)) *
      (∏ j ∈ Ioc i (i + 2 * κ), xi p j ^ P) * R k, L + P * (n + r) + (P - Δ) * i + P * (2 * κ) + v,
      thin (Ioc (i + 2 * κ) (2 * i)) (fun l hl => by have := (mem_Ioc.1 hl).1; omega)
        (by rw [Nat.card_Ioc]; omega), ?_, ?_, ?_⟩
    · have hR' : Ideal.Quotient.mk (small p) (R k) = Ideal.Quotient.mk (small p) ((p : Ainf p) ^ v) :=
        Ideal.Quotient.eq.2 hR
      refine (Ideal.Quotient.eq (I := small p)).1 ?_
      simp only [map_mul, map_prod, map_pow, mk_xi, hR', prod_const, Nat.card_Icc, Nat.card_Ioc,
        Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      ring
    · have card : 0 < Fintype.card d := Fintype.card_pos_iff.2 ⟨k⟩
      have a₁ : Fintype.card d * (C + 2) * i ≤ Δ * i := Nat.mul_le_mul_right _ hΔ.le
      have a₂ : v + (C + 2) * i ≤ Δ * i := Nat.le_of_mul_le_mul_left (by linarith) card
      have a₃ : P * r ≤ P * m₀ := Nat.mul_le_mul_left _ hr
      have a₄ : (P - Δ) * i + Δ * i = P * i := by rw [← add_mul, Nat.sub_add_cancel hΔP]
      linarith [Nat.zero_le κ]
    · rw [sum_eq_single k (fun e _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp), Pi.single_eq_same,
        Int.cast_natCast]
      have := add_mem (Ideal.mul_mem_right (w : Ainf p) _ (last k))
        (pow_mul_mem _ ((p : Ainf p) ^ L * zW p c * σ * galoisAinf g σ * XiProduct p P Δ i * R k))
      convert this using 1
      rw [split]
      linear_combination ((p : Ainf p) ^ L * σ * galoisAinf g σ * ((∏ j ∈ Icc 1 i, xi p j ^ (P - Δ)) *
        ((∏ j ∈ Ioc i (i + 2 * κ), xi p j ^ P) * ∏ j ∈ Ioc (i + 2 * κ) (2 * i), xi p j ^ P)) * R k) * hw'

end DeRhamLocal
