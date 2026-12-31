import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.IdempotentComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion

namespace SemistableCompatibility
namespace FrobeniusProductMonodromy
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isUnit_partialProduct {R : Type} [Ring R] {F : ℕ} (a : ZMod F → R) (ha : ∀ ψ, IsUnit (a ψ)) (t : ℕ) :
    IsUnit (pa a t) := by
  induction t with
  | zero => exact isUnit_one
  | succ t ih => exact (ha _).mul ih

theorem monodromy_mul_partialProduct {R : Type} [CommRing R] {m F : ℕ} (a n : ZMod F → Matrix (Fin m) (Fin m) R) (c : R)
    (h : ∀ ψ, n ψ * a ψ = c • (a ψ * n (ψ - 1))) (t : ℕ) :
    n (t : ZMod F) * pa a t = c ^ t • (pa a t * n 0) := by
  induction t with
  | zero => simp [pa]
  | succ t ih =>
    have e : ((t + 1 : ℕ) : ZMod F) - 1 = (t : ZMod F) := by push_cast; ring
    rw [pa, ← mul_assoc, h, e, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, ← mul_assoc,
      pow_succ, mul_comm (c ^ t) c]

theorem mul_pa_eq_pow_smul_pa_mul {R : Type} [CommRing R] {m F : ℕ} (a n : ZMod F → Matrix (Fin m) (Fin m) R) (c : R)
    (h : ∀ ψ, n ψ * a ψ = c • (a ψ * n (ψ - 1))) :
    n 0 * pa a F = c ^ F • (pa a F * n 0) := by
  have := monodromy_mul_partialProduct a n c h F
  rwa [ZMod.natCast_self] at this

theorem exists_normal_form_endpoint {E₁ : PadicCoeffField p} {m F : ℕ} (J N₀ : Matrix (Fin m) (Fin m) ℤ) (blk lev : Fin m → ℕ)
    (hnf : ∀ (Φ : GL (Fin m) (Qp p)) (N : Matrix (Fin m) (Fin m) (Qp p)), (∀ i, (N ^ i).rank = rkJ J i) →
      N * Φ.val = (p : Qp p) ^ F • (Φ.val * N) →
      ∃ (Y : GL (Fin m) (Qp p)) (β : ℕ → (Qp p)ˣ) (c : (Qp p)ˣ) (η : Matrix (Fin m) (Fin m) (Qp p)),
        (∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖) ∧ η * N₀.map (Int.castRingHom _) = N₀.map (Int.castRingHom _) * η ∧
        Φ.val * Y.val = Y.val * (Matrix.diagonal (fun i => (β (blk i) : Qp p) * ((p : Qp p) ^ F) ^ lev i) * (1 + η)) ∧
        N * Y.val = Y.val * ((c : Qp p) • N₀.map (Int.castRingHom _)))
    (ao : ZMod F → GL (Fin m) E₁) (no : ZMod F → Matrix (Fin m) (Fin m) E₁)
    (hr : ∀ ψ, no ψ * (ao ψ).val = (p : E₁) • ((ao ψ).val * no (ψ - 1))) (hk : ∀ χ i, (no χ ^ i).rank = rkJ J i) :
    ∃ (Y : GL (Fin m) (Qp p)) (β : ℕ → (Qp p)ˣ) (c : (Qp p)ˣ) (η : Matrix (Fin m) (Fin m) (Qp p)),
      (∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖) ∧ η * N₀.map (Int.castRingHom _) = N₀.map (Int.castRingHom _) * η ∧
      (pa (fun ψ => (ao ψ).val) F).map (algebraMap E₁ (Qp p)) * Y.val =
        Y.val * (Matrix.diagonal (fun i => (β (blk i) : Qp p) * ((p : Qp p) ^ F) ^ lev i) * (1 + η)) ∧
      (no 0).map (algebraMap E₁ (Qp p)) * Y.val = Y.val * ((c : Qp p) • N₀.map (Int.castRingHom _)) := by
  set f := algebraMap E₁ (Qp p)
  have hu : IsUnit ((pa (fun ψ => (ao ψ).val) F).map f) :=
    (isUnit_partialProduct _ (fun ψ => (ao ψ).isUnit) F).map f.mapMatrix
  obtain ⟨Y, β, c, η, h1, h2, h3, h4⟩ := hnf hu.unit ((no 0).map f) (fun i => by
    rw [← Matrix.map_pow, AutomorphyLifting.MonodromyCompatibility.JordanTypePartSums.rank_map_eq, hk]) (by
    have e := congrArg (fun M => M.map f) (mul_pa_eq_pow_smul_pa_mul (fun ψ => (ao ψ).val) no (p : E₁) hr)
    simp only [Matrix.map_mul] at e
    rw [IsUnit.unit_spec, e]
    ext i j; simp [Matrix.mul_apply, Matrix.map_apply, f, Finset.mul_sum])
  exact ⟨Y, β, c, η, h1, h2, h3, h4⟩

end
end FrobeniusProductMonodromy
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
namespace SwissCheeseParameters
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mkPar (E₁ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E₁] {m F : ℕ} (hm : 2 ≤ m) (hF : 0 < F)
    (N₀ : Matrix (Fin m) (Fin m) ℤ) (blk lev : Fin m → ℕ)
    (hst : ∀ i j, N₀ i j ≠ 0 → blk i = blk j ∧ lev j = lev i + 1) (β β' : ℕ → (Qp p)ˣ) (c c' : (Qp p)ˣ)
    (η η' : Matrix (Fin m) (Fin m) (Qp p)) (nη : ∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖)
    (nη' : ∀ i j, ‖η' i j‖ ≤ ‖(p : Qp p)‖)
    (cη : η * N₀.map (Int.castRingHom (Qp p)) = N₀.map (Int.castRingHom (Qp p)) * η)
    (cη' : η' * N₀.map (Int.castRingHom (Qp p)) = N₀.map (Int.castRingHom (Qp p)) * η')
    (Y Y' : GL (Fin m) (Qp p)) :
    ∃ (E₂ : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E₂) (_ : E₁ ≤ E₂) (d : ParameterCommutingUnits.Par E₂ m F N₀) (w0 w1 : Qp p),
      w0 ∈ E₂ ∧ w1 ∈ E₂ ∧ w0 ≠ 0 ∧ w1 ≠ 0 ∧ w0 ^ F = d.u ∧ w1 ^ F = d.u * ∏ i, d.y i ∧
      (∀ i j, Y.val i j ∈ E₂) ∧ (∀ i j, (Y⁻¹).val i j ∈ E₂) ∧ (∀ i j, Y'.val i j ∈ E₂) ∧
      (∀ i j, (Y'⁻¹).val i j ∈ E₂) ∧
      d.x = (fun i => (β (blk i) : Qp p) * ((p : Qp p) ^ F) ^ lev i) ∧ d.η = η ∧ d.c = c ∧
      (fun i => d.x i * d.y i ^ m) = (fun i => (β' (blk i) : Qp p) * ((p : Qp p) ^ F) ^ lev i) ∧
      d.η' = η' ∧ d.c * d.v ^ m = c' := by
  classical
  have pne := ParameterCommutingUnits.p_ne (p := p)
  have hm0 : 0 < m := by omega
  choose yb hyb hyb1 using fun b : ℕ => RootsScalingFieldAdjunction.root_ne_one (p := p) ((β' b : Qp p) / β b) hm
  obtain ⟨v, hv, hv1⟩ := RootsScalingFieldAdjunction.root_ne_one (p := p) ((c' : Qp p) / c) hm
  set x : Fin m → Qp p := fun i => (β (blk i) : Qp p) * ((p : Qp p) ^ F) ^ lev i with hxd
  set y : Fin m → Qp p := fun i => yb (blk i) with hyd
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, x i) hm0
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_pow_nat_eq u hF
  obtain ⟨w1, hw1⟩ := IsAlgClosed.exists_pow_nat_eq (u * ∏ i, y i) hF
  have x0 : ∀ i, x i ≠ 0 := fun i => mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ (pow_ne_zero _ pne))
  have y0 : ∀ i, y i ≠ 0 := fun i h => by
    have := hyb (blk i)
    rw [show yb (blk i) = y i from rfl, h, zero_pow (by omega)] at this
    exact div_ne_zero (Units.ne_zero _) (Units.ne_zero _) this.symm
  have v0 : v ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hv
    exact div_ne_zero (Units.ne_zero _) (Units.ne_zero _) hv.symm
  have u0 : u ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hu
    exact Finset.prod_ne_zero_iff.2 (fun i _ => x0 i) hu.symm
  have w00 : w0 ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hw0; exact u0 hw0.symm
  have w10 : w1 ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hw1
    exact mul_ne_zero u0 (Finset.prod_ne_zero_iff.2 (fun i _ => y0 i)) hw1.symm
  let g : Fin 13 × Fin m × Fin m → Qp p := fun q => ![x q.2.1, y q.2.1, v, (c : Qp p), u, w0, w1,
    η q.2.1 q.2.2, η' q.2.1 q.2.2, Y.val q.2.1 q.2.2, (Y⁻¹).val q.2.1 q.2.2, Y'.val q.2.1 q.2.2,
    (Y'⁻¹).val q.2.1 q.2.2] q.1
  let T : Finset (Qp p) := Finset.univ.image g
  have mg : ∀ k i j, g (k, i, j) ∈ RootsScalingFieldAdjunction.adjF E₁ T := fun k i j =>
    RootsScalingFieldAdjunction.mem_adjoinFinset E₁ (Finset.mem_image_of_mem g (Finset.mem_univ _))
  have := RootsScalingFieldAdjunction.finiteDimensional_adjoinFinset E₁ T
  let i0 : Fin m := ⟨0, hm0⟩
  refine ⟨RootsScalingFieldAdjunction.adjF E₁ T, inferInstance, RootsScalingFieldAdjunction.le_adjoinFinset E₁ T,
    { x := x, y := y, v := v, c := c, u := u, η := η, η' := η'
      ix := fun i => mg 0 i i
      iy := fun i => mg 1 i i
      iv := mg 2 i0 i0
      ic := mg 3 i0 i0
      iu := mg 4 i0 i0
      iη := fun i j => mg 7 i j
      iη' := fun i j => mg 8 i j
      y1 := fun i => hyb1 (blk i)
      y0 := y0
      v1 := hv1
      v0 := v0
      x0 := x0
      c0 := Units.ne_zero c
      u0 := u0
      hu := hu.symm
      step := fun i j hij => by
        obtain ⟨hb, hl⟩ := hst i j hij
        refine ⟨?_, ?_⟩
        · simp only [x]; rw [← hb, hl, pow_succ]; ring
        · simp only [y]; rw [hb]
      nη := nη
      nη' := nη'
      cη := cη
      cη' := cη' }, w0, w1, mg 5 i0 i0, mg 6 i0 i0, w00, w10, hw0, hw1,
    fun i j => mg 9 i j, fun i j => mg 10 i j, fun i j => mg 11 i j,
    fun i j => mg 12 i j, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · funext i
    show x i * yb (blk i) ^ m = _
    rw [hyb]
    simp only [x]
    field_simp
  · show (c : Qp p) * v ^ m = c'
    rw [hv]
    field_simp

theorem exists_swissCheese_curveData {E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₂] {m F : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ}
    (d : ParameterCommutingUnits.Par E₂ m F N₀) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (S₂ : Dom E₂ A) (Nc : ℕ), Nonempty (ComponentDataExistence.SwissCheeseData d S₂ Nc) := by
  classical
  let Z : Finset (Qp p) := insert (1 / (1 - d.v)) (Finset.univ.image fun i => 1 / (1 - d.y i))
  have key : ∀ t : Qp p, t ≠ 1 → t ≠ 0 → 1 / (1 - t) ≠ 0 ∧ 1 - 1 / (1 - t) ≠ 0 := fun t h1 h0 =>
    ⟨one_div_ne_zero (sub_ne_zero.2 (Ne.symm h1)), fun h => by
      rw [sub_eq_zero, eq_comm, one_div, inv_eq_one, sub_eq_self] at h; exact h0 h⟩
  have memZ : ∀ z : Qp p, (z = 1 / (1 - d.v) ∨ ∃ i, z = 1 / (1 - d.y i)) ↔ z ∈ Z := fun z => by
    simp only [Z, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, h.symm⟩
    · rintro (h | ⟨i, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, h.symm⟩
  have hZ : ∀ z ∈ Z, z ≠ 0 ∧ 1 - z ≠ 0 := fun z hz => by
    rcases (memZ z).2 hz with rfl | ⟨i, rfl⟩
    · exact key _ d.v1 d.v0
    · exact key _ (d.y1 i) (d.y0 i)
  have mZ : ∀ z ∈ Z, z ∈ E₂ := fun z hz => by
    rcases (memZ z).2 hz with rfl | ⟨i, rfl⟩
    · exact div_mem (one_mem _) (sub_mem (one_mem _) d.iv)
    · exact div_mem (one_mem _) (sub_mem (one_mem _) (d.iy i))
  obtain ⟨Nc, hN⟩ := RootsScalingFieldAdjunction.ex_low_fin Z hZ
  obtain ⟨A, iA, aA, S, hS⟩ := PadicHodge.exists_swissCheese_domain E₂ Z Nc (fun z hz => ⟨mZ z hz, (hN z hz).1, (hN z hz).2⟩)
  exact ⟨A, iA, aA, S, Nc, ComponentDataExistence.nonempty_Cd d S Nc (fun z hz M z' e => hS z ((memZ z).1 hz) M z' e)⟩

end
end SwissCheeseParameters
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem tri (hC : T.SmoothElementsInWittProduct p) (hNF : T.PhiNPairNormalForm p) (hOne : T.TriOne p) (hCore : T.TriCore p) : T.Tri p := by
  intro E _ m J A₀ A₁ N N' hm hJ sA0 sA1 sN sN' r0 r1 ty0 ty1
  by_cases h1m : m = 1
  · exact hOne E m J A₀ A₁ N N' h1m hm hJ sA0 sA1 sN sN' r0 r1 ty0 ty1
  have hm2 : 2 ≤ m := by omega
  classical
  let im : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)) → Finset (BmaxPlusWithCoefficients p (OE E)) := fun M =>
    Finset.univ.image (fun q : Fin m × Fin m => M q.1 q.2)
  have mim : ∀ M i j, M i j ∈ im M := fun M i j => Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))
  let Ss : Finset (BmaxPlusWithCoefficients p (OE E)) := im A₀.val ∪ im N ∪ im A₁.val ∪ im N'
  have hsm : ∀ s ∈ Ss, Smooth (fun g => (mσ _ g).B) s := by
    intro s hs
    simp only [Ss, Finset.mem_union] at hs
    rcases hs with ((hs | hs) | hs) | hs <;>
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hs
    · exact sA0 q.1 q.2
    · exact sN q.1 q.2
    · exact sA1 q.1 q.2
    · exact sN' q.1 q.2
  obtain ⟨E₁, h, F, hF0, hfd, hdvd, hall⟩ := hC E Ss (2 * m) (by omega) hsm
  obtain ⟨ε, hε, hdec⟩ := hall E₁ (le_refl E₁)
  obtain ⟨ao, no, hA0, hN0, hr0, hk0⟩ := FrobeniusComponents.comps h hε J A₀ N
    (fun i j => hdec _ (by simp only [Ss, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (mim _ i j)))))
    (fun i j => hdec _ (by simp only [Ss, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr (mim _ i j))))) r0 ty0
  obtain ⟨ao', no', hA1, hN1, hr1, hk1⟩ := FrobeniusComponents.comps h hε J A₁ N'
    (fun i j => hdec _ (by simp only [Ss, Finset.mem_union]; exact Or.inl (Or.inr (mim _ i j))))
    (fun i j => hdec _ (by simp only [Ss, Finset.mem_union]; exact Or.inr (mim _ i j))) r1 ty1
  obtain ⟨N₀, blk, lev, -, hst, hnf⟩ := hNF m F J hJ
  obtain ⟨Y, β, c, η, nη, cη, eΦ, eN⟩ := FrobeniusProductMonodromy.exists_normal_form_endpoint J N₀ blk lev hnf ao no hr0 hk0
  obtain ⟨Y', β', c', η', nη', cη', eΦ', eN'⟩ := FrobeniusProductMonodromy.exists_normal_form_endpoint J N₀ blk lev hnf ao' no' hr1 hk1
  have hFpos : 0 < F := Nat.pos_of_ne_zero (NeZero.ne F)
  obtain ⟨E₂, fd2, h₁₂, d, w0, w1, mw0, mw1, w00, w10, hw0, hw1, mY, mYi, mY', mYi', dx, dη, dc, dx', dη', dc'⟩ :=
    SwissCheeseParameters.mkPar E₁ hm2 hFpos N₀ blk lev hst β β' c c' η η' nη nη' cη cη' Y Y'
  obtain ⟨A, iA, aA, S₂, Nc, ⟨q⟩⟩ := SwissCheeseParameters.exists_swissCheese_curveData d
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact absurd (by rw [hk, h0, mul_zero]) (NeZero.ne F)
    · exact h0
  have hmF : m ≤ m * k + 1 := by nlinarith
  have hFe : F = 2 * (m * k) := by rw [hk]; ring
  obtain ⟨G₀, hG⟩ := hCore E E₁ E₂ h h₁₂ F (m * k) hFe m hmF hm2 ε hε A S₂ J hJ N₀ lev
    (fun i j hij => (hst i j hij).2) d Nc q w0 w1 mw0 mw1 w00 w10 hw0 hw1 A₀ A₁ N N' ao ao' no no'
    hA0 hN0 hA1 hN1 hr0 hr1 ty0 Y Y' mY mYi mY' mYi' (by rw [dx, dη]; exact eΦ) (by rw [dc]; exact eN)
    (by rw [dx', dη']; exact eΦ') (by rw [dc']; exact eN')
  exact ⟨E₁, hfd, h, A, iA, aA, RootsScalingFieldAdjunction.resDom h₁₂ S₂, G₀, hG⟩

end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace ZeroMonodromyIsomorphism

theorem sum_embeddingIdempotent_eq_one (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∑ σ, eS E σ = 1 :=
  ((bas p).C.idem E).1.complete

theorem del_zero {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) : Del (fun _ _ => 0 : Sg E → Fin n → ℕ) o = 1 := by
  unfold Del
  simp only [pow_zero, mul_one]
  rw [← Matrix.diagonal_one]
  congr 1
  funext l
  rw [← map_sum, sum_embeddingIdempotent_eq_one, map_one]

theorem isSmoothMatrix_one {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A] :
    IsSmoothMatrix (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) := fun i j =>
  ⟨⊤, by simp, fun g _ => by rw [Matrix.one_apply]; split_ifs <;> simp⟩

theorem smooth_zero {A : Type} [CommRing A] [Algebra ℤ_[p] A] :
    Smooth (fun g => (mσ A g).B) (0 : BmaxPlusWithCoefficients p A) := ⟨⊤, by simp, fun g _ => map_zero _⟩

theorem iota_one {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) :
    (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)).map (iota p A) = 1 := by
  have h := ex_iota (p := p) hA
  have e : iota p A = h.choose := by unfold iota; rw [dif_pos h]
  rw [e]
  exact Matrix.map_one _ (map_zero _) (map_one _)

def triv {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (hA : Coef p A) (o : OE E →ₐ[ℤ_[p]] A) : Dat (fun _ _ => 0 : Sg E → Fin n → ℕ) o where
  P := 1
  Q := 1
  c := 0
  PQ := by rw [pow_zero, one_smul, Matrix.mul_one]
  A0 := 1
  phi := by rw [Units.val_one, Matrix.mul_one, Matrix.map_one _ (map_zero _) (map_one _)]
  sm := fun i j => by rw [Units.val_one]; exact isSmoothMatrix_one i j
  γ := 1
  M := 1
  lat := by
    rw [del_zero, Units.val_one, Matrix.mul_one, Matrix.mul_one, iota_one hA]

theorem j_zero {J : Matrix (Fin 1) (Fin 1) ℤ} (h : IsNilpotent J) : J = 0 := by
  have h3 := (h.map (Matrix.uniqueRingEquiv (m := Fin 1) (A := ℤ)).toRingHom).eq_zero
  ext i j
  fin_cases i; fin_cases j
  exact h3

theorem n_zero {A : Type} [CommRing A] [Algebra ℤ_[p] A] {J : Matrix (Fin 1) (Fin 1) ℤ}
    {N : Matrix (Fin 1) (Fin 1) (BmaxPlusWithCoefficients p A)} (hJ : IsNilpotent J) (h : TyN J N) : N = 0 := by
  obtain ⟨u, hu⟩ := h
  rw [j_zero hJ, Matrix.map_zero _ (map_zero _), Matrix.mul_zero] at hu
  have := congrArg (· * (u⁻¹ : GL _ _).val) hu
  simp only [Matrix.zero_mul, Matrix.mul_assoc] at this
  rwa [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at this

theorem iso_one {B R : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing R] (f : R →+* BmaxPlusWithCoefficients p B)
    (A₀ : GL (Fin 1) R) :
    IsSmoothlyIsomorphicPhiN (1 : Matrix (Fin 1) (Fin 1) (BmaxPlusWithCoefficients p B)) 0 (f ((A₀⁻¹ : GL _ _).val 0 0) • A₀.val.map f) 0 := by
  have e : f ((A₀⁻¹ : GL _ _).val 0 0) • A₀.val.map f = 1 := by
    have h1 : ((A₀⁻¹ : GL _ _).val * A₀.val) 0 0 = (1 : Matrix (Fin 1) (Fin 1) R) 0 0 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h1
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_mul]
    exact (congrArg f h1).trans (map_one f)
  refine ⟨1, by rw [Units.val_one]; exact isSmoothMatrix_one, ?_, ?_⟩
  · rw [e, Units.val_one, Matrix.one_mul, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

end ZeroMonodromyIsomorphism
open ZeroMonodromyIsomorphism

theorem triOne : T.TriOne p := by
  intro E _ m J A₀ A₁ N N' hm _ hJ _ _ _ _ _ _ hN hN'
  subst hm
  obtain ⟨A, _, _, S, -⟩ := exists_swissCheese_domain (p := p) E ∅ 0 (by simp)
  refine ⟨E, inferInstance, le_refl E, A, inferInstance, inferInstance, S, 0, fun G _ _ => ?_⟩
  have eA : ∀ x, ((triv (n := 1) S.coef S.o).A0.val.map (mx (S.pt x)).B) = 1 := fun x => by
    show ((1 : GL (Fin 1) (BmaxPlusWithCoefficients p A)).val.map _) = 1
    rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨fun _ _ => 0, triv S.coef S.o, 0,
    (mx (inc ((le_refl E).trans (S.le S.x0)))).B ((A₀⁻¹ : GL _ _).val 0 0),
    (mx (inc ((le_refl E).trans (S.le S.x1)))).B ((A₁⁻¹ : GL _ _).val 0 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact Multiset.map_congr rfl fun i _ => by fin_cases i; simp
  · refine ⟨IsNilpotent.zero, fun i j => smooth_zero, ?_⟩
    rw [Matrix.zero_mul, Matrix.map_zero _ (map_zero _), Matrix.mul_zero, smul_zero]
  · refine ⟨1, ?_⟩
    rw [j_zero hJ, Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.mul_zero]
  · rw [n_zero hJ hN, eA, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
    exact iso_one _ A₀
  · rw [n_zero hJ hN', eA, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
    exact iso_one _ A₁

end
end SemistableCompatibility
end
