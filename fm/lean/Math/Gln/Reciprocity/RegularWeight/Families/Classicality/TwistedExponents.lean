import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDivisibility
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriCoordinates
section

noncomputable section
namespace PhiModuleTheory.O.UniformizerExponentSign
open ChangeOfWeight ChangeOfWeight.LoFn

section
variable {F : Type} [Field F] {O : Subring F}

theorem uniformizerExponent_eq {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) (u : Oˣ) (k : ℕ) :
    uniformizerExponent ϖ (((u : O) : F) * (ϖ : F) ^ k) = k := by
  have h : UpForm ϖ (((u : O) : F) * (ϖ : F) ^ k) := ⟨u, k, rfl⟩
  rw [uniformizerExponent, dif_pos h]
  exact ((upForm_uniq hϖ hu h.choose_spec.choose_spec).2).symm

theorem uniformizerExponent_mul {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) {x y : F}
    (hx : UpForm ϖ x) (hy : UpForm ϖ y) : uniformizerExponent ϖ (x * y) = uniformizerExponent ϖ x + uniformizerExponent ϖ y := by
  obtain ⟨u, k, rfl⟩ := hx
  obtain ⟨u', k', rfl⟩ := hy
  have : ((u : O) : F) * (ϖ : F) ^ k * (((u' : O) : F) * (ϖ : F) ^ k') =
      (((u * u' : Oˣ) : O) : F) * (ϖ : F) ^ (k + k') := by push_cast; ring
  rw [this, uniformizerExponent_eq hϖ hu, uniformizerExponent_eq hϖ hu, uniformizerExponent_eq hϖ hu]

theorem uniformizerExponent_unit {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) (u : Oˣ) :
    uniformizerExponent ϖ ((u : O) : F) = 0 := by
  have := uniformizerExponent_eq hϖ hu u 0
  simpa using this

theorem uniformizerExponent_one {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) : uniformizerExponent ϖ (1 : F) = 0 := by
  have := uniformizerExponent_unit hϖ hu 1
  simpa using this

theorem uniformizerExponent_le [IsLocalRing O] {ϖ : O} (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) {x y : F}
    (hx : UpForm ϖ x) (hy : UpForm ϖ y) (z : O) (h : x = y * (z : F)) : uniformizerExponent ϖ y ≤ uniformizerExponent ϖ x := by
  obtain ⟨u, k, rfl⟩ := hx
  obtain ⟨u', k', rfl⟩ := hy
  rw [uniformizerExponent_eq hϖ hu, uniformizerExponent_eq hϖ hu]
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  have hp : (ϖ : F) ^ k ≠ 0 := pow_ne_zero _ hϖ
  have h1 : ((u : O) : F) = ((u' * ϖ ^ (d + 1) * z : O) : F) := by
    apply mul_right_cancel₀ hp
    rw [h, hd]; push_cast; ring
  have h2 : (u : O) = u' * ϖ ^ (d + 1) * z := Subtype.ext h1
  have h3 : IsUnit ((u' : O) * ϖ ^ (d + 1) * z) := h2 ▸ u.isUnit
  have h4 : IsUnit (ϖ ^ (d + 1)) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h3)
  exact hu ((isUnit_pow_iff (Nat.succ_ne_zero d)).1 h4)
end

section
variable {m : ℕ}

def DnCl (T : Finset (Fin m)) : Prop := ∀ x ∈ T, ∀ y, y ≤ x → y ∈ T

theorem dnCl_sum {b a : Fin m → ℤ} (h : DomLe b a) {T : Finset (Fin m)} (hT : DnCl T) :
    ∑ k ∈ T, b k ≤ ∑ k ∈ T, a k := by
  rcases T.eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  · have hTe : T = Finset.univ.filter (· ≤ T.max' hne) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => T.le_max' x hx, fun hx => hT _ (T.max'_mem hne) x hx⟩
    rw [hTe]
    exact h.2 _

theorem rev_sum_nonneg {b a : Fin m → ℤ} (h : DomLe b a) {T : Finset (Fin m)} (hT : DnCl T) :
    0 ≤ ∑ k ∈ T, (b k.rev - a k.rev) := by
  classical
  set U := T.image Fin.rev with hU
  have e1 : ∑ k ∈ T, (b k.rev - a k.rev) = ∑ j ∈ U, (b j - a j) := by
    rw [hU, Finset.sum_image (fun x _ y _ hxy => Fin.rev_injective hxy)]
  have hUc : DnCl Uᶜ := by
    intro x hx y hyx
    rw [Finset.mem_compl] at hx ⊢
    intro hy
    apply hx
    rw [hU, Finset.mem_image] at hy ⊢
    obtain ⟨k, hk, rfl⟩ := hy
    refine ⟨x.rev, hT k hk _ ?_, Fin.rev_rev x⟩
    rw [Fin.le_def] at hyx ⊢
    simp only [Fin.val_rev] at hyx ⊢
    omega
  have h2 := dnCl_sum h hUc
  have htot : ∑ j, (b j - a j) = 0 := by rw [Finset.sum_sub_distrib, h.1, sub_self]
  have h3 := Finset.sum_add_sum_compl U (fun j => b j - a j)
  rw [htot] at h3
  simp only [Finset.sum_sub_distrib] at h3
  rw [e1, Finset.sum_sub_distrib]
  linarith

theorem layer_nonneg (c : Fin m → ℤ) (D : Fin m → ℕ) (hD : Antitone D)
    (hc : ∀ T : Finset (Fin m), DnCl T → 0 ≤ ∑ k ∈ T, c k) : 0 ≤ ∑ k, c k * (D k : ℤ) := by
  classical
  set N := ∑ k, D k with hN
  have hDN : ∀ k, D k ≤ N := fun k => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have e1 : ∀ k, c k * (D k : ℤ) = ∑ t ∈ Finset.range N, if t < D k then c k else 0 := by
    intro k
    rw [← Finset.sum_filter]
    have : (Finset.range N).filter (· < D k) = Finset.range (D k) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; have := hDN k; omega
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun t _ => ?_
  rw [← Finset.sum_filter]
  refine hc _ fun x hx y hyx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact lt_of_lt_of_le hx (hD hyx)

theorem twist_nonneg {b a : Fin m → ℤ} (h : DomLe b a) (D : Fin m → ℕ) (hD : Antitone D) :
    0 ≤ ∑ k, (b k.rev - a k.rev) * (D k : ℤ) :=
  layer_nonneg _ D hD fun _ hT => rev_sum_nonneg h hT
end

end PhiModuleTheory.O.UniformizerExponentSign
end
end
section

noncomputable section
namespace PhiModuleTheory.D.TorusConjugateCoset
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix

theorem matrixMonomial_mapMatrix {m : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (a : Fin m → ℕ) (c : Mono a) (M : Matrix (Fin m) (Fin m) R) :
    minorMonomial a c (f.mapMatrix M) = f (minorMonomial a c M) := by
  simp only [minorMonomial, lastColumnsMinor, map_prod, RingHom.map_det]
  rfl

theorem inContractedUnipotent_mono {R : Type*} [CommRing R] {m : ℕ} {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R) {r s : ℕ}
    (h : r ≤ s) {v : Matrix (Fin m) (Fin m) R} (hv : InContractedUnipotent ϖ s v) : InContractedUnipotent ϖ r v := by
  rw [inContractedUnipotent_iff hϖ] at hv ⊢
  refine ⟨hv.1, fun i j hij => ?_⟩
  exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow ϖ (Nat.mul_le_mul_right _ h))
    (hv.2 i j hij)

theorem inContractedUnipotent_step {R : Type*} [CommRing R] {m : ℕ} {ϖ : R} {r : ℕ} {n n' : Matrix (Fin m) (Fin m) R}
    (hn : IsUni n) (hn' : IsUni n') (h : InContractedUnipotent ϖ r (n⁻¹ * n')) :
    InContractedUnipotent ϖ (r + 1) ((upperPowerConj ϖ (scaledReverseExponent m 1) n)⁻¹ * upperPowerConj ϖ (scaledReverseExponent m 1) n') := by
  obtain ⟨-, w, hw, he⟩ := h
  have hT := upperPowerConj_uni (ϖ := ϖ) (e := scaledReverseExponent m 1) hn
  have hT' := upperPowerConj_uni (ϖ := ϖ) (e := scaledReverseExponent m 1) hn'
  refine ⟨uni_mul (uni_inv hT) hT', w, hw, ?_⟩
  have hD : DiagonalPow ϖ (scaledReverseExponent m (r + 1)) = DiagonalPow ϖ (scaledReverseExponent m 1) * DiagonalPow ϖ (scaledReverseExponent m r) := by
    simp only [DiagonalPow, diagonal_mul_diagonal, ← pow_add, scaledReverseExponent]
    congr 1; funext i; congr 1; ring
  have h1 : (upperPowerConj ϖ (scaledReverseExponent m 1) n)⁻¹ * DiagonalPow ϖ (scaledReverseExponent m 1) = DiagonalPow ϖ (scaledReverseExponent m 1) * n⁻¹ := by
    calc (upperPowerConj ϖ (scaledReverseExponent m 1) n)⁻¹ * DiagonalPow ϖ (scaledReverseExponent m 1)
        = (upperPowerConj ϖ (scaledReverseExponent m 1) n)⁻¹ * (DiagonalPow ϖ (scaledReverseExponent m 1) * n) * n⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, uni_mul_inv hn, Matrix.mul_one]
      _ = DiagonalPow ϖ (scaledReverseExponent m 1) * n⁻¹ := by
          rw [← tconj_mul_diagonalPow (scaledReverseExponent_antitone 1) hn, ← Matrix.mul_assoc (upperPowerConj ϖ (scaledReverseExponent m 1) n)⁻¹,
            uni_inv_mul hT, Matrix.one_mul]
  rw [hD]
  calc (upperPowerConj ϖ (scaledReverseExponent m 1) n)⁻¹ * upperPowerConj ϖ (scaledReverseExponent m 1) n' * (DiagonalPow ϖ (scaledReverseExponent m 1) * DiagonalPow ϖ (scaledReverseExponent m r))
      = (upperPowerConj ϖ (scaledReverseExponent m 1) n)⁻¹ * (upperPowerConj ϖ (scaledReverseExponent m 1) n' * DiagonalPow ϖ (scaledReverseExponent m 1)) *
          DiagonalPow ϖ (scaledReverseExponent m r) := by simp only [Matrix.mul_assoc]
    _ = (upperPowerConj ϖ (scaledReverseExponent m 1) n)⁻¹ * DiagonalPow ϖ (scaledReverseExponent m 1) * (n' * DiagonalPow ϖ (scaledReverseExponent m r)) := by
          rw [tconj_mul_diagonalPow (scaledReverseExponent_antitone 1) hn']; simp only [Matrix.mul_assoc]
    _ = DiagonalPow ϖ (scaledReverseExponent m 1) * (n⁻¹ * n' * DiagonalPow ϖ (scaledReverseExponent m r)) := by
          rw [h1]; simp only [Matrix.mul_assoc]
    _ = DiagonalPow ϖ (scaledReverseExponent m 1) * DiagonalPow ϖ (scaledReverseExponent m r) * w := by rw [he, Matrix.mul_assoc]

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem t0_eq (L : LocalDataAtP O) : L.t0 = DiagonalPow L.ϖp (scaledReverseExponent L.m 1) := by
  unfold LocalDataAtP.t0 DiagonalPow scaledReverseExponent
  congr 1; funext i; rw [one_mul]

theorem upperUnitriangularFactor_tor (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) {a : Fin L.m → ℕ} (ha : Antitone a)
    {n : L.IntegralMatrix₂} (hn : IsUni n) : upperUnitriangularFactor (DiagonalPow L.ϖp a * n) = upperPowerConj L.ϖp a n :=
  (upper_lower_factors_eq_of_eq_mul (upperPowerConj_uni hn) (isRegularLowerTriangular_diagonalPow hϖ) (tconj_mul_diagonalPow ha hn).symm).1

theorem cosetReduction_pointAction (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) {r : ℕ} (hr : r ≤ s) (γ : L.IntegralMatrix₂)
    (p : Pt L s S) :
    levelCoset r (ptAct γ p) = Quotient.mk (cosSetoid L r) ⟨upperUnitriangularFactor (γ * p.1.rep), isUni_upperUnitriangularFactor _⟩ := by
  have h : InContractedUnipotent L.ϖp s ((ptAct γ p).1.rep⁻¹ * upperUnitriangularFactor (γ * p.1.rep)) :=
    Quotient.exact (s := cosSetoid L s) (a := ⟨(ptAct γ p).1.rep, Cos.rep_uni _⟩)
      (b := ⟨upperUnitriangularFactor (γ * p.1.rep), isUni_upperUnitriangularFactor _⟩) (Cos.mk_rep _)
  exact Quotient.sound (inContractedUnipotent_mono hϖ hr h)

theorem cosetReduction_pointAction_of_mem_monoid (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) {r : ℕ}
    (hr : r ≤ s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) :
    levelCoset r (ptAct γ p) = cosAct L r γ (levelCoset r p) :=
  (cosetReduction_pointAction hϖ hr γ p).trans (cosAct_mk hJ hϖ hγ _).symm

def torusConjCoset {r : ℕ} (c : Cos L r) : Cos L (r + 1) :=
  Quotient.mk (cosSetoid L (r + 1)) ⟨upperPowerConj L.ϖp (scaledReverseExponent L.m 1) c.rep, upperPowerConj_uni c.rep_uni⟩

theorem cosetReduction_succ_pointAction_torus (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) {r : ℕ} (hr : r + 1 ≤ s) (p : Pt L s S) :
    levelCoset (r + 1) (ptAct L.t0 p) = torusConjCoset (levelCoset r p) := by
  rw [cosetReduction_pointAction hϖ hr]
  apply Quotient.sound
  show InContractedUnipotent L.ϖp (r + 1) ((upperUnitriangularFactor (L.t0 * p.1.rep))⁻¹ * upperPowerConj L.ϖp (scaledReverseExponent L.m 1) (levelCoset r p).rep)
  rw [t0_eq, upperUnitriangularFactor_tor hϖ (scaledReverseExponent_antitone 1) p.1.rep_uni]
  exact inContractedUnipotent_step p.1.rep_uni (levelCoset r p).rep_uni
    (Quotient.exact (s := cosSetoid L r) (levelCoset r p).mk_rep.symm)

end
end PhiModuleTheory.D.TorusConjugateCoset
end
end
section

noncomputable section
namespace PhiModuleTheory.D.IwahoriMonoidCharacter
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix PhiModuleTheory.D.TorusConjugateCoset

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem mem_Dl_of_mem_IwS {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) : γ ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inl hγ)

theorem mem_Dl_of_mem_TpS {g : L.IntegralMatrix₂} (hg : g ∈ L.TpS) : g ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inr hg)

theorem monoF_omap_eq_coe {a : Fin L.m → ℕ} (c : Mono a) (M : Matrix (Fin L.m) (Fin L.m) O) :
    minorMonomial a c (omap O L.m M) = ((minorMonomial a c M : O) : F) := matrixMonomial_mapMatrix O.subtype a c M

theorem coe_uzpow (u : Oˣ) (k : ℤ) : (((u ^ k : Oˣ) : O) : F) = ((u : O) : F) ^ k := by
  have h := congrArg Units.val (map_zpow (Units.map (O.subtype : O →* F)) u k)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

theorem tau_ne (hτ : ∀ e, L.τ e L.ϖp ≠ 0) {d : Fin L.m → L.Op} {k : ℕ} (hk : ∀ i, d i ∣ L.ϖp ^ k)
    (e : S) (i : Fin L.m) : L.τ e (d i) ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := hk i
  have h : L.τ e L.ϖp ^ k = 0 := by rw [← map_pow, hx, map_mul, h0, zero_mul]
  exact pow_ne_zero k (hτ e) h

theorem mapM_diag (e : S) (d : Fin L.m → L.Op) :
    (L.τ e).mapMatrix (diagonal d) = diagonal fun i => L.τ e (d i) := by
  ext i j
  rw [RingHom.mapMatrix_apply, map_apply, diagonal_apply, diagonal_apply]
  split_ifs <;> simp

def unitTor (d : Fin L.m → L.Op) : S × Fin L.m → Oˣ :=
  fun q => LoFn.upart (L.τ q.1 L.ϖp) (embeddedMatrix (diagonal d) (q.1 : L.Emb) q.2 q.2)

section
variable (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
include hJ hϖ hτ hτu

theorem tor_low {d : Fin L.m → L.Op} {k : ℕ} (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i)
    (hk : ∀ i, d i ∣ L.ϖp ^ k) (p : Pt L s S) (e : S) :
    lowB (diagonal d) p e = embeddedMatrix (diagonal d) e :=
  (ptAct_tor hJ hϖ hτ hτu hd hk p e).2.1

theorem upt_diagonal_eq_unitTor {d : Fin L.m → L.Op} {k : ℕ} (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i)
    (hk : ∀ i, d i ∣ L.ϖp ^ k) (p : Pt L s S) : upt (diagonal d) p = unitTor d := by
  funext q
  show LoFn.upart _ (lowB (diagonal d) p q.1 q.2 q.2) = _
  rw [tor_low hJ hϖ hτ hτu hd hk]
  rfl

theorem tor_key {d : Fin L.m → L.Op} {k : ℕ} (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i)
    (hk : ∀ i, d i ∣ L.ϖp ^ k) (p : Pt L s S) (e : S) :
    (L.τ e).mapMatrix (diagonal d) * pointMatrixIntegral₂ p e =
      pointMatrixIntegral₂ (ptAct (diagonal d) p) e * (L.τ e).mapMatrix (diagonal d) := by
  have h1 := (pointMatrix_key hJ hϖ hτ hτu (mem_Dl_of_mem_TpS ⟨d, k, hd, hk, rfl⟩) p e).1
  have h3 : embeddedMatrix (diagonal d) e * PointMatrix p e =
      PointMatrix (ptAct (diagonal d) p) e * embeddedMatrix (diagonal d) e :=
    calc embeddedMatrix (diagonal d) e * PointMatrix p e
        = PointMatrix (ptAct (diagonal d) p) e * lowB (diagonal d) p e := h1
      _ = PointMatrix (ptAct (diagonal d) p) e * embeddedMatrix (diagonal d) e := by
          rw [tor_low hJ hϖ hτ hτu hd hk]
  apply mapIntegers_inj
  rw [map_mul, map_mul]
  exact h3

theorem tor_mono {d : Fin L.m → L.Op} {k : ℕ} (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i)
    (hk : ∀ i, d i ∣ L.ϖp ^ k) (p : Pt L s S) (e : S) (a' : Fin L.m → ℕ) (c : Mono a') :
    minorMonomialLowerChar a' (diagonal (fun i => L.τ e (d i)) * diagonal (fun i => L.τ e (d i))) *
        minorMonomial a' c (pointMatrixIntegral₂ (ptAct (diagonal d) p) e) =
      torC a' c (fun i => L.τ e (d i)) (fun i => L.τ e (d i)) * minorMonomial a' c (pointMatrixIntegral₂ p e) := by
  have hK := tor_key hJ hϖ hτ hτu hd hk p e
  rw [mapM_diag] at hK
  have hl : (diagonal (fun i => L.τ e (d i)) * diagonal (fun i => L.τ e (d i))).IsLowerTriangular := by
    rw [diagonal_mul_diagonal]; exact blockTriangular_diagonal _
  rw [← minorMonomial_mul_lowerTriangular a' c _ hl, ← minorMonomial_diagonal_mul_diagonal, ← Matrix.mul_assoc, hK]

theorem iwahori_key {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (μe : Fin L.m → ℤ) (hμ : Antitone μe) (e : S)
    (c : Mono (wMult μe)) :
    ∃ Δ : Oˣ, ∀ p : Pt L s S,
      ((∏ i, upt γ p (e, i) ^ μe i.rev : Oˣ) : O) * minorMonomial (wMult μe) c (pointMatrixIntegral₂ (ptAct γ p) e) =
        (Δ : O) * minorMonomial (wMult μe) c ((L.τ e).mapMatrix γ * pointMatrixIntegral₂ p e) := by
  have hdet : IsUnit ((L.τ e).mapMatrix γ).det := by
    rw [← RingHom.map_det]; exact hγ.1.map _
  refine ⟨hdet.unit ^ wDet μe, fun p => ?_⟩
  have hϖF : ((L.τ e L.ϖp : O) : F) ≠ 0 := fun h0 => hτ e (Subtype.ext h0)
  obtain ⟨h1, h2, -⟩ := pointMatrix_key hJ hϖ hτ hτu (mem_Dl_of_mem_IwS hγ) p e
  choose w k hwk hw using fun i => lowB_diag_dvd_pow hJ hϖ hτ hτu (mem_Dl_of_mem_IwS hγ) p e i
  have hdF : ((((L.τ e).mapMatrix γ).det : O) : F) = (embeddedMatrix γ e).det := by
    rw [embeddedMatrix, omap]; exact RingHom.map_det O.subtype _
  have hdb : (embeddedMatrix γ e).det = ∏ i, lowB γ p e i i := by
    have := congrArg Matrix.det h1
    rw [det_mul, det_mul, det_uni (isUni_pointMatrix p e), det_uni (isUni_pointMatrix _ e), one_mul, mul_one] at this
    rw [this, det_of_isLowerTriangular _ h2.1]
  have hprod : (∏ i, w i : O) = ((L.τ e).mapMatrix γ).det := by
    apply Subtype.val_injective
    have e1 : ((∏ i, w i : O) : F) = ∏ i, ((w i : O) : F) := SubmonoidClass.coe_finsetProd w _
    rw [e1, hdF, hdb]
    exact Finset.prod_congr rfl fun i _ => (hw i).symm
  have hwu : ∀ i, IsUnit (w i) := fun i =>
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem w (Finset.mem_univ i)) (hprod ▸ hdet)
  have hupt : ∀ i, upt γ p (e, i) = (hwu i).unit := fun i => by
    show LoFn.upart (L.τ e L.ϖp) (lowB γ p e i i) = _
    have : lowB γ p e i i = ((((hwu i).unit : Oˣ) : O) : F) * ((L.τ e L.ϖp : O) : F) ^ 0 := by
      rw [hw i, pow_zero, mul_one, IsUnit.unit_spec]
    rw [this, LoFn.upart_eq hϖF (hτu e)]
  have h0 : ∀ i, lowB γ p e i i ≠ 0 := fun i => nonZeroDivisors.ne_zero (h2.2 i)
  have hcb := lowerBorelChar_weight μe hμ (lowB γ p e) h0
  have eL : (((∏ i, upt γ p (e, i) ^ μe i.rev : Oˣ) : O) : F) = ∏ i, lowB γ p e i i ^ μe i.rev := by
    rw [Units.coe_prod, SubmonoidClass.coe_finsetProd]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [coe_uzpow, hupt i, IsUnit.unit_spec, ← hw i]
  have eD : (((hdet.unit ^ wDet μe : Oˣ) : O) : F) = (embeddedMatrix γ e).det ^ wDet μe := by
    rw [coe_uzpow, IsUnit.unit_spec, hdF]
  have eM1 : ((minorMonomial (wMult μe) c (pointMatrixIntegral₂ (ptAct γ p) e) : O) : F) =
      minorMonomial (wMult μe) c (PointMatrix (ptAct γ p) e) := (monoF_omap_eq_coe c _).symm
  have eM2 : ((minorMonomial (wMult μe) c ((L.τ e).mapMatrix γ * pointMatrixIntegral₂ p e) : O) : F) =
      minorMonomial (wMult μe) c (embeddedMatrix γ e * PointMatrix p e) := by
    rw [← monoF_omap_eq_coe, map_mul]; rfl
  have key : (∏ i, lowB γ p e i i ^ μe i.rev) * minorMonomial (wMult μe) c (PointMatrix (ptAct γ p) e) =
      (embeddedMatrix γ e).det ^ wDet μe * minorMonomial (wMult μe) c (embeddedMatrix γ e * PointMatrix p e) := by
    rw [h1, minorMonomial_mul_lowerTriangular _ c _ h2.1, ← hcb, lowerBorelChar, hdb]; ring
  apply Subtype.val_injective
  rw [Subring.coe_mul, Subring.coe_mul, eL, eD, eM1, eM2, key]

end

theorem diagonalCharacter_mul_self_ne_zero {d : Fin L.m → L.Op} (e : S) (hne : ∀ i, L.τ e (d i) ≠ 0) (a' : Fin L.m → ℕ) :
    minorMonomialLowerChar a' (diagonal (fun i => L.τ e (d i)) * diagonal (fun i => L.τ e (d i))) ≠ 0 := by
  rw [diagonal_mul_diagonal]
  simp only [minorMonomialLowerChar, diagonal_apply_eq]
  exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun x _ =>
    mul_ne_zero (hne _) (hne _))

end PhiModuleTheory.D.IwahoriMonoidCharacter
end
end
section

noncomputable section
namespace PhiModuleTheory.O.DiagonalExponent
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn PhiModuleTheory.D Matrix PhiModuleTheory.O.UniformizerExponentSign

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

def kDiag (γ : L.IntegralMatrix₂) (p : Pt L s S) (e : S) (k : Fin L.m) : ℕ := uniformizerExponent (L.τ e L.ϖp) (lowB γ p e k k)

theorem embedding_uniformizer_ne_zero (hh : Hyp L s) (e : S) : ((L.τ e L.ϖp : O) : F) ≠ 0 := fun h0 => hh.hτ e (Subtype.ext h0)

theorem lowerFactor_diag_eq_unit_of_mem_iwahori (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (p : Pt L s S) (e : S) (i : Fin L.m) :
    ∃ u : Oˣ, lowB γ p e i i = ((u : O) : F) := by
  have hJ := hh.hJ; have hϖ := hh.hϖ; have hτ := hh.hτ; have hτu := hh.hτu
  have hdet : IsUnit ((L.τ e).mapMatrix γ).det := by
    rw [← RingHom.map_det]; exact hγ.1.map _
  obtain ⟨h1, h2, -⟩ := pointMatrix_key hJ hϖ hτ hτu (IwahoriMonoidCharacter.mem_Dl_of_mem_IwS hγ) p e
  choose w k hwk hw using fun i => lowB_diag_dvd_pow hJ hϖ hτ hτu (IwahoriMonoidCharacter.mem_Dl_of_mem_IwS hγ) p e i
  have hdF : ((((L.τ e).mapMatrix γ).det : O) : F) = (embeddedMatrix γ e).det := by
    rw [embeddedMatrix, omap]; exact RingHom.map_det O.subtype _
  have hdb : (embeddedMatrix γ e).det = ∏ i, lowB γ p e i i := by
    have := congrArg Matrix.det h1
    rw [det_mul, det_mul, det_uni (isUni_pointMatrix p e), det_uni (isUni_pointMatrix _ e), one_mul, mul_one] at this
    rw [this, det_of_isLowerTriangular _ h2.1]
  have hprod : (∏ i, w i : O) = ((L.τ e).mapMatrix γ).det := by
    apply Subtype.val_injective
    have e1 : ((∏ i, w i : O) : F) = ∏ i, ((w i : O) : F) := SubmonoidClass.coe_finsetProd w _
    rw [e1, hdF, hdb]
    exact Finset.prod_congr rfl fun i _ => (hw i).symm
  have hwu : IsUnit (w i) :=
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem w (Finset.mem_univ i)) (hprod ▸ hdet)
  exact ⟨hwu.unit, by rw [IsUnit.unit_spec, hw i]⟩

theorem kDiag_eq_zero_of_mem_iwahori (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (p : Pt L s S) (e : S) (k : Fin L.m) :
    kDiag γ p e k = 0 := by
  obtain ⟨u, hu⟩ := lowerFactor_diag_eq_unit_of_mem_iwahori hh hγ p e k
  rw [kDiag, hu, uniformizerExponent_unit (embedding_uniformizer_ne_zero hh e) (hh.hτu e)]

theorem kDiag_one (hh : Hyp L s) (p : Pt L s S) (e : S) (k : Fin L.m) : kDiag 1 p e k = 0 := by
  rw [kDiag, lowB_one_diag hh.hJ hh.hϖ hh.hτ hh.hτu p e k, uniformizerExponent_one (embedding_uniformizer_ne_zero hh e) (hh.hτu e)]

theorem kDiag_mul (hh : Hyp L s) (hU : LowUp L s S) {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid)
    (p : Pt L s S) (e : S) (k : Fin L.m) : kDiag (γ * γ') p e k = kDiag γ (ptAct γ' p) e k + kDiag γ' p e k := by
  have hc := (((monoid_action_lower_cocycle hh.hJ hh.hϖ hh.hτ hh.hτu (S := S)).2.1 γ hγ γ' hγ' p).2 e).2 k
  rw [kDiag, hc, uniformizerExponent_mul (embedding_uniformizer_ne_zero hh e) (hh.hτu e) (hU γ hγ _ e k) (hU γ' hγ' p e k)]
  rfl

theorem tor_entry {d : Fin L.m → L.Op} (e : S) (k : Fin L.m) :
    embeddedMatrix (diagonal d) e k k = ((L.τ e (d k) : O) : F) := by
  rw [embeddedMatrix, IwahoriMonoidCharacter.mapM_diag]
  simp [omap]

theorem kDiag_tor (hh : Hyp L s) (hU : LowUp L s S) {d : Fin L.m → L.Op} {n : ℕ}
    (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hn : ∀ i, d i ∣ L.ϖp ^ n) (p : Pt L s S) (e : S) :
    Antitone (kDiag (diagonal d) p e) := by
  intro a b hab
  have hmem : diagonal d ∈ L.IwahoriTorusMonoid := IwahoriMonoidCharacter.mem_Dl_of_mem_TpS ⟨d, n, hd, hn, rfl⟩
  have hl := IwahoriMonoidCharacter.tor_low hh.hJ hh.hϖ hh.hτ hh.hτu hd hn p e
  obtain ⟨q, hq⟩ := hd a b hab
  refine uniformizerExponent_le (embedding_uniformizer_ne_zero hh e) (hh.hτu e) (hU _ hmem p e a) (hU _ hmem p e b) (L.τ e q) ?_
  rw [hl, tor_entry, tor_entry, hq, map_mul, Subring.coe_mul]

theorem kDiag_anti (hh : Hyp L s) (hU : LowUp L s S) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S)
    (e : S) : Antitone (kDiag γ p e) := by
  induction hγ using Submonoid.closure_induction generalizing p with
  | mem x hx =>
    rcases hx with hx | ⟨d, n, hd, hn, rfl⟩
    · intro a b _; rw [kDiag_eq_zero_of_mem_iwahori hh hx, kDiag_eq_zero_of_mem_iwahori hh hx]
    · exact kDiag_tor hh hU hd hn p e
  | one => intro a b _; rw [kDiag_one hh, kDiag_one hh]
  | mul x y hx hy ihx ihy =>
    intro a b hab
    rw [kDiag_mul hh hU hx hy, kDiag_mul hh hU hx hy]
    exact Nat.add_le_add (ihx _ hab) (ihy _ hab)

end PhiModuleTheory.O.DiagonalExponent
end
end
section

noncomputable section
namespace PhiModuleTheory.O.TwistedExponentWeight
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn PhiModuleTheory.D Matrix PhiModuleTheory.O.UniformizerExponentSign PhiModuleTheory.O.DiagonalExponent

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B] (lam i : L.Emb → Fin L.m → ℤ)

def twExp (γ : L.IntegralMatrix₂) (p : Pt L s S) (e : S) : ℤ :=
  ∑ k : Fin L.m, (i e k.rev - lam e k.rev) * (uniformizerExponent (L.τ e L.ϖp) (lowB γ p e k k) : ℤ)

theorem twistedWeight_eq_kappaPow (γ : L.IntegralMatrix₂) (p : Pt L s S) : twW L s S B lam i γ p =
    ((kapPow (A := B) fun q : S × Fin L.m => i q.1 q.2.rev) (upt γ p) : B) *
      ∏ e : S, algebraMap O B (L.τ e L.ϖp) ^ (twExp lam i γ p e).toNat := rfl

theorem twExp_nonneg (hh : Hyp L s) (hU : LowUp L s S) (hi : ∀ e, DomLe (i e) (lam e)) {γ : L.IntegralMatrix₂}
    (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S) : 0 ≤ twExp lam i γ p e :=
  twist_nonneg (hi e) (kDiag γ p e) (kDiag_anti hh hU hγ p e)

theorem twExp_mul (hh : Hyp L s) (hU : LowUp L s S) {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid)
    (p : Pt L s S) (e : S) : twExp lam i (γ * γ') p e = twExp lam i γ (ptAct γ' p) e + twExp lam i γ' p e := by
  unfold twExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := kDiag_mul hh hU hγ hγ' p e k
  unfold kDiag at this
  rw [this]; push_cast; ring

theorem twExp_one (hh : Hyp L s) (p : Pt L s S) (e : S) : twExp lam i 1 p e = 0 := by
  unfold twExp
  refine Finset.sum_eq_zero fun k _ => ?_
  have := kDiag_one hh p e k
  unfold kDiag at this
  rw [this]; simp

theorem twistExponent_eq_zero_of_mem_iwahori (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (p : Pt L s S) (e : S) : twExp lam i γ p e = 0 := by
  unfold twExp
  refine Finset.sum_eq_zero fun k _ => ?_
  have := kDiag_eq_zero_of_mem_iwahori hh hγ p e k
  unfold kDiag at this
  rw [this]; simp

theorem twistedWeight_one (hh : Hyp L s) (p : Pt L s S) : twW L s S B lam i 1 p = 1 := by
  rw [twistedWeight_eq_kappaPow]
  have h1 : upt (1 : L.IntegralMatrix₂) p = 1 := lowerDiagonalUnits_one hh.hJ hh.hϖ hh.hτ hh.hτu p
  simp only [h1, map_one, Units.val_one, one_mul, twExp_one lam i hh]
  simp

theorem twistedWeight_mul (hh : Hyp L s) (hU : LowUp L s S) (hi : ∀ e, DomLe (i e) (lam e)) {γ γ' : L.IntegralMatrix₂}
    (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid) (p : Pt L s S) :
    twW L s S B lam i (γ * γ') p = twW L s S B lam i γ' p * twW L s S B lam i γ (ptAct γ' p) := by
  rw [twistedWeight_eq_kappaPow, twistedWeight_eq_kappaPow, twistedWeight_eq_kappaPow]
  have h1 : upt (γ * γ') p = upt γ (ptAct γ' p) * upt γ' p :=
    lowerDiagonalUnits_mul hh.hJ hh.hϖ hh.hτ hh.hτu hU hγ hγ' p
  have h2 : ∀ e : S, (twExp lam i (γ * γ') p e).toNat = (twExp lam i γ (ptAct γ' p) e).toNat +
      (twExp lam i γ' p e).toNat := fun e => by
    rw [twExp_mul lam i hh hU hγ hγ' p e]
    exact Int.toNat_add (twExp_nonneg lam i hh hU hi hγ _ e) (twExp_nonneg lam i hh hU hi hγ' p e)
  simp only [h1, map_mul, Units.val_mul, h2, pow_add, Finset.prod_mul_distrib]
  ring

theorem twistedWeight_eq_of_mem_torus (hh : Hyp L s) {g : L.IntegralMatrix₂} (hg : g ∈ L.TpS) (p p' : Pt L s S) :
    twW L s S B lam i g p = twW L s S B lam i g p' := by
  obtain ⟨d, n, hd, hn, rfl⟩ := hg
  rw [twistedWeight_eq_kappaPow, twistedWeight_eq_kappaPow, IwahoriMonoidCharacter.upt_diagonal_eq_unitTor hh.hJ hh.hϖ hh.hτ hh.hτu hd hn p,
    IwahoriMonoidCharacter.upt_diagonal_eq_unitTor hh.hJ hh.hϖ hh.hτ hh.hτu hd hn p']
  have h : ∀ e, twExp lam i (diagonal d) p e = twExp lam i (diagonal d) p' e := fun e => by
    unfold twExp
    rw [IwahoriMonoidCharacter.tor_low hh.hJ hh.hϖ hh.hτ hh.hτu hd hn p e,
      IwahoriMonoidCharacter.tor_low hh.hJ hh.hϖ hh.hτ hh.hτu hd hn p' e]
  simp only [h]

theorem twistedWeight_of_mem_iwahori (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (p : Pt L s S) :
    twW L s S B lam i γ p = ((kapPow (A := B) fun q : S × Fin L.m => i q.1 q.2.rev) (upt γ p) : B) := by
  rw [twistedWeight_eq_kappaPow]
  simp [twistExponent_eq_zero_of_mem_iwahori lam i hh hγ p]

end PhiModuleTheory.O.TwistedExponentWeight
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight WeightDivisibleSeries

namespace ConstantWeightDivisibleUnits

theorem units_map_C_mem {O : Type} [CommRing O] {ι : Type} (ϖ : O) (w : ι → ℕ) (u : Oˣ) :
    Units.map (MvPowerSeries.C (σ := ι) (R := O)).toMonoidHom u ∈ WeightDivisibleUnits ϖ w := by
  refine ⟨isWeightDivisible_C ϖ w (u : O), ?_⟩
  rw [← map_inv]
  exact isWeightDivisible_C ϖ w ((u⁻¹ : Oˣ) : O)

end ConstantWeightDivisibleUnits

theorem kapAlg : KapAlg := by
  intro O A _ _ _ _ ϖ c J _ μ hO hA hϖA ι _ w u v hw hv
  classical
  have := hO
  have := hA
  set I : Ideal O := Ideal.span {ϖ} with hIdef
  have hϖ : ϖ ∈ I := Ideal.mem_span_singleton_self ϖ
  set φ := algebraMap O A with hφ
  have hIm : ∀ x ∈ I, φ x ∈ IsLocalRing.maximalIdeal A := fun x hx => by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hϖA
  have hD : ∀ j, IsWeightDivisible ϖ w (v j) := fun j => isWeightDivisible_of_coeff_mem (hv j)
  by_cases hU : ∀ j, IsUnit (MvPowerSeries.constantCoeff (1 + v j))
  · have hU' : ∀ j, IsUnit (1 + v j) := fun j => MvPowerSeries.isUnit_iff_constantCoeff.mpr (hU j)
    have hD1 : ∀ j, IsWeightDivisible ϖ w (1 + v j) := fun j => isWeightDivisible_add (isWeightDivisible_one ϖ w) (hD j)
    let g : J → WeightDivisibleUnits ϖ w := fun j =>
      ⟨Units.map (MvPowerSeries.C (σ := ι) (R := O)).toMonoidHom (u j) * (hU' j).unit,
        Subgroup.mul_mem _ (ConstantWeightDivisibleUnits.units_map_C_mem ϖ w (u j)) (unit_mem_weightDivisibleUnits (hD1 j) (hU' j))⟩
    let K : WeightDivisibleUnits ϖ w := ∏ j, g j ^ μ j
    refine ⟨MvPowerSeries.map φ K.1.val, isRestricted_of_isWeightDivisible hϖA hw (isWeightDivisible_map φ K.2.1),
      (isWeightDivisible_iff _ _ _).mp (isWeightDivisible_map φ K.2.1), ?_⟩
    intro x y hy h
    rw [evalRestricted_map φ hIm (isRestricted_of_isWeightDivisible hϖ hw K.2.1) (isRestricted_of_isWeightDivisible hϖA hw (isWeightDivisible_map φ K.2.1)) x,
      ← evalHom_val hϖ hw x K]
    have hg : ∀ j, evalHom hϖ hw x (g j) = u j * y j := fun j => Units.ext (by
      rw [evalHom_val]
      show TateRestrictedSeries.evF I (MvPowerSeries.C (u j : O) * (1 + v j)) x = (u j : O) * y j
      rw [TateRestrictedSeries.restricted_eval_mul (TateRestrictedSeries.isRes_C _) (isRestricted_of_isWeightDivisible hϖ hw (hD1 j)), TateRestrictedSeries.restricted_eval_C,
        TateRestrictedSeries.restricted_eval_add (isRestricted_of_isWeightDivisible hϖ hw (isWeightDivisible_one ϖ w)) (isRestricted_of_isWeightDivisible hϖ hw (hD j)), evalRestricted_one, hy j])
    have hK : evalHom hϖ hw x K = ∏ j, (u j * y j) ^ μ j := by
      simp only [K, map_prod, map_zpow, hg]
    rw [hK]
    show ((Units.map φ.toMonoidHom (∏ j, (u j * y j) ^ μ j) : Aˣ) : A) = ((kapPow μ (u * y) : Aˣ) : A)
    rw [map_prod]
    simp only [map_zpow]
    rfl
  · push Not at hU
    obtain ⟨j0, hj0⟩ := hU
    refine ⟨0, fun k => Set.finite_empty.subset fun j hj => absurd (by show MvPowerSeries.coeff j 0 ∈ _; rw [map_zero]; exact zero_mem _) hj,
      fun l => by rw [map_zero]; exact zero_mem _, ?_⟩
    intro x y hy _
    exfalso
    apply hj0
    have hm := evalRestricted_sub_constantCoeff_mem hϖ hw (hD j0) x
    have hjac := Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot (I := I) hm)
      (-(((y j0)⁻¹ : Oˣ) : O))
    have e1 : ((y j0 : Oˣ) : O) * (((y j0)⁻¹ : Oˣ) : O) = 1 := Units.mul_inv _
    rw [map_add, map_one]
    convert (y j0).isUnit.mul hjac using 1
    linear_combination (TateRestrictedSeries.evF I (v j0) x - MvPowerSeries.constantCoeff (v j0)) * e1 - hy j0

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.O.PositiveRootIwahoriAnalytic
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightDivisibleSeries PhiModuleTheory.O.DiagonalExponent PhiModuleTheory.O.WeightDivisibleRename

local instance fintype_posRoot₂ (m : ℕ) : Fintype (UnipotentCoordinates.PositiveRoot m) := by unfold UnipotentCoordinates.PositiveRoot; infer_instance

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem ht_pos {m : ℕ} (α : UnipotentCoordinates.PositiveRoot m) : 0 < α.ht := Nat.sub_pos_of_lt (Fin.lt_def.mp α.2)

theorem coe_upt_eq_lowB (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (p : Pt L s S) (e : S) (i : Fin L.m) :
    ((upt γ p (e, i) : O) : F) = lowB γ p e i i := by
  obtain ⟨w, hw⟩ := lowerFactor_diag_eq_unit_of_mem_iwahori hh hγ p e i
  have h1 : lowB γ p e i i = ((w : O) : F) * ((L.τ e L.ϖp : O) : F) ^ 0 := by rw [hw, pow_zero, mul_one]
  show ((upart (L.τ e L.ϖp) (lowB γ p e i i) : O) : F) = _
  rw [h1, upart_eq (embedding_uniformizer_ne_zero hh e) (hh.hτu e), pow_zero, mul_one]

def embE (e : S) : UnipotentCoordinates.PositiveRoot L.m ↪ PositiveRootVariables L S := ⟨fun α => (e, α), fun _ _ h => congrArg Prod.snd h⟩

theorem exists_weightDivisible_series_kapPow {B : Type} [CommRing B] [Algebra O B] (hh : Hyp L s) (hCM : T.ClaimMat) {ϖO : O}
    (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp) {ϖB : B} (hϖ : algebraMap O B ϖO = ϖB)
    [IsAdicComplete (Ideal.span {ϖB}) B] (μ : S × Fin L.m → ℤ) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂)
    (c : Cos L s) : ∃ G : MvPowerSeries (PositiveRootVariables L S) B, IsWeightDivisible ϖB (wv L S) G ∧ ∀ p : Pt L s S, p.1 = c →
      evF (Ideal.span {ϖB}) G (fun v => algebraMap O B (p.2 v.1 v.2)) =
        ((kapPow (A := B) μ (upt γ p) : Bˣ) : B) := by
  classical
  set φ := algebraMap O B with hφ
  have hϖB : ϖB ∈ Ideal.span {ϖB} := Ideal.mem_span_singleton_self ϖB
  have hw : ∀ v : PositiveRootVariables L S, 0 < wv L S v := fun v => ht_pos v.2
  choose c' y u v hy hv hp using fun e : S => iwahoriCosetAnalyticAction_holds F O L s S hh hCM γ hγ c e
  have hdO : ∀ e i, IsWeightDivisible ϖO UnipotentCoordinates.PositiveRoot.ht (v e i) := fun e i j => by
    obtain ⟨r, hr⟩ := hdiv e
    refine dvd_trans ?_ (Ideal.mem_span_singleton.mp ((hv e i).2 j))
    rw [hr, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ hh.one)) _
  have hdτ : ∀ (e : S) i, IsWeightDivisible (L.τ e L.ϖp) UnipotentCoordinates.PositiveRoot.ht (v e i) := fun e i j =>
    dvd_trans (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ hh.one)) (Ideal.mem_span_singleton.mp ((hv e i).2 j))
  have hdB : ∀ e i, IsWeightDivisible ϖB UnipotentCoordinates.PositiveRoot.ht (MvPowerSeries.map φ (v e i)) := fun e i => by
    have := isWeightDivisible_map φ (hdO e i); rwa [← hϖ]
  let ser : S × Fin L.m → MvPowerSeries (PositiveRootVariables L S) B := fun q =>
    1 + MvPowerSeries.rename (embE q.1) (MvPowerSeries.map φ (v q.1 q.2))
  have hdS : ∀ q, IsWeightDivisible ϖB (wv L S) (ser q) := fun q =>
    isWeightDivisible_add (isWeightDivisible_one _ _) (isWeightDivisible_rename (embE q.1) (wv L S) (hdB q.1 q.2))
  have hcS : ∀ q, IsUnit (ser q) := fun q => by
    refine MvPowerSeries.isUnit_iff_constantCoeff.mpr ?_
    simp [ser, MvPowerSeries.constantCoeff_rename, (hv q.1 q.2).1]
  let g : S × Fin L.m → WeightDivisibleUnits ϖB (wv L S) := fun q =>
    ⟨Units.map (MvPowerSeries.C (σ := PositiveRootVariables L S) (R := B)).toMonoidHom (Units.map φ.toMonoidHom (u q.1 q.2)) *
      (hcS q).unit, Subgroup.mul_mem _ (ConstantWeightDivisibleUnits.units_map_C_mem ϖB (wv L S) _) (unit_mem_weightDivisibleUnits (hdS q) (hcS q))⟩
  let K : WeightDivisibleUnits ϖB (wv L S) := ∏ q, g q ^ μ q
  refine ⟨K.1.val, K.2.1, fun p hpc => ?_⟩
  set x : PositiveRootVariables L S → B := fun v => φ (p.2 v.1 v.2) with hx
  rw [← evalHom_val hϖB hw x K]
  have hg : ∀ q, evalHom hϖB hw x (g q) = Units.map φ.toMonoidHom (upt γ p q) := fun q => Units.ext (by
    obtain ⟨e, i⟩ := q
    have := hh.cpl e
    rw [evalHom_val]
    have hRv : IsRes (Ideal.span {ϖB}) (MvPowerSeries.map φ (v e i)) := isRestricted_of_isWeightDivisible hϖB ht_pos (hdB e i)
    have hR : IsRes (Ideal.span {ϖB}) (MvPowerSeries.rename (embE e) (MvPowerSeries.map φ (v e i))) :=
      isRestricted_of_isWeightDivisible hϖB hw (isWeightDivisible_rename (embE e) (wv L S) (hdB e i))
    have hIJ : ∀ z ∈ Ideal.span {L.τ e L.ϖp}, φ z ∈ Ideal.span {ϖB} := fun z hz => by
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨r, hr⟩ := hdiv e
      rw [hr, map_mul, map_mul, hϖ]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hϖB)
    have hO : IsRes (Ideal.span {L.τ e L.ϖp}) (v e i) :=
      isRestricted_of_isWeightDivisible (Ideal.mem_span_singleton_self _) ht_pos (hdτ e i)
    show evF (Ideal.span {ϖB}) (MvPowerSeries.C (φ (u e i)) * ser (e, i)) x = φ (upt γ p (e, i))
    have h1R : IsRes (Ideal.span {ϖB}) (1 : MvPowerSeries (PositiveRootVariables L S) B) := by
      have := isRes_C (I := Ideal.span {ϖB}) (ι := PositiveRootVariables L S) (1 : B)
      rwa [map_one] at this
    show evF (Ideal.span {ϖB}) (MvPowerSeries.C (φ (u e i)) *
      (1 + MvPowerSeries.rename (embE e) (MvPowerSeries.map φ (v e i)))) x = _
    rw [restricted_eval_mul (isRes_C _) (IsRes.add h1R hR), restricted_eval_C, restricted_eval_add h1R hR]
    have h1 : evF (Ideal.span {ϖB}) (1 : MvPowerSeries (PositiveRootVariables L S) B) x = 1 := evalRestricted_one _ x
    rw [h1, evalRestricted_rename (embE e) hRv x]
    have h2 : x ∘ embE e = fun α => φ (p.2 e α) := rfl
    rw [h2, evalRestricted_map φ hIJ hO hRv (p.2 e)]
    have h3 : (upt γ p (e, i) : O) = u e i * (1 + evF (Ideal.span {L.τ e L.ϖp}) (v e i) (p.2 e)) :=
      Subtype.ext ((coe_upt_eq_lowB hh hγ p e i).trans ((hp e p hpc).2.2 i))
    rw [h3, map_mul, map_add, map_one])
  have hK : evalHom hϖB hw x K = kapPow (A := B) μ (upt γ p) := by
    simp only [K, map_prod, map_zpow, hg]
    rfl
  rw [hK]

end PhiModuleTheory.O.PositiveRootIwahoriAnalytic
end
end
section

noncomputable section
namespace PhiModuleTheory.D.MonomialProductSpan
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix PhiModuleTheory.D.TorusConjugateCoset PhiModuleTheory.D.IwahoriMonoidCharacter

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] (μ : S → Fin L.m → ℤ)

def monoProd (B : Type) [CommRing B] [Algebra O B] (C : ∀ e : S, Mono (wMult (μ e))) (p : Pt L s S) : B :=
  ∏ e : S, algebraMap O B (minorMonomial (wMult (μ e)) (C e) (pointMatrixIntegral₂ p e))

omit [Fintype β] in
theorem span_mem (r : ℕ) (φ : Cos L r → B) (K : (∀ e : S, Mono (wMult (μ e))) → B) (b₁ : β) :
    (fun (p : Pt L s S) b => if b = b₁ then φ (levelCoset r p) * ∑ C, K C * monoProd μ B C p else 0) ∈
      Submodule.span B (clV (s := s) (S := S) B β μ r) := by
  have h : (fun (p : Pt L s S) b => if b = b₁ then φ (levelCoset r p) * ∑ C, K C * monoProd μ B C p else 0) =
      ∑ C, K C • (fun (p : Pt L s S) b => if b = b₁ then φ (levelCoset r p) * monoProd μ B C p else 0) := by
    funext p b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hb : b = b₁ <;> simp [hb, Finset.mul_sum, mul_left_comm]
  rw [h]
  exact Submodule.sum_mem _ fun C _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ, C, b₁, rfl⟩)

theorem kap_split (u : S × Fin L.m → Oˣ) :
    ((kapPow (A := B) (fun q : S × Fin L.m => μ q.1 q.2.rev) u : Bˣ) : B) =
      ∏ e : S, algebraMap O B ((∏ i, u (e, i) ^ μ e i.rev : Oˣ) : O) := by
  simp only [kapPow, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← map_zpow]; rfl

theorem assemble (R : L.IntegralMatrix₂ → Matrix β β B) (γ : L.IntegralMatrix₂) {r r' : ℕ} (ψ : Cos L r → Cos L r')
    (hcos : ∀ p : Pt L s S, levelCoset r' (ptAct γ p) = ψ (levelCoset r p))
    (hmain : ∀ c : (∀ e : S, Mono (wMult (μ e))), ∃ z : B, z ≠ 0 ∧
      ∃ K : (∀ e : S, Mono (wMult (μ e))) → B, ∀ p : Pt L s S,
        z * (((kapPow (A := B) (fun q : S × Fin L.m => μ q.1 q.2.rev) (upt γ p) : Bˣ) : B) *
          monoProd μ B c (ptAct γ p)) = ∑ C, K C * monoProd μ B C p) :
    ∀ f ∈ clV (s := s) (S := S) B β μ r', ∃ z : B, z ≠ 0 ∧
      (z • fun p b' => ∑ b, clW B β μ R γ p b' b * f (ptAct γ p) b) ∈
        Submodule.span B (clV (s := s) (S := S) B β μ r) := by
  rintro f ⟨φ, c, b₀, rfl⟩
  obtain ⟨z, hz, K, hK⟩ := hmain c
  refine ⟨z, hz, ?_⟩
  have h : (z • fun (p : Pt L s S) b' => ∑ b, clW B β μ R γ p b' b *
      (fun (p : Pt L s S) b => if b = b₀ then φ (levelCoset r' p) *
        ∏ e : S, algebraMap O B (minorMonomial (wMult (μ e)) (c e) (pointMatrixIntegral₂ p e)) else 0) (ptAct γ p) b) =
      ∑ b₁, R γ b₁ b₀ • (fun (p : Pt L s S) b =>
        if b = b₁ then (φ ∘ ψ) (levelCoset r p) * ∑ C, K C * monoProd μ B C p else 0) := by
    funext p b'
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, clW, Matrix.smul_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Function.comp_apply]
    rw [← hK p, hcos p]; unfold monoProd; ring
  rw [h]
  exact Submodule.sum_mem _ fun b₁ _ => Submodule.smul_mem _ _ (span_mem μ r _ K b₁)

end PhiModuleTheory.D.MonomialProductSpan
end
end
