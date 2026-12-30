import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.SphericalOperators
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SatakeIntegralityIsobaric
open IntegralPolynomialFactor
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem q_ne (v : Pl E) : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
theorem sat_integral {S : Finset (Pl E)} {a b : ℕ}
    (φ : TS S (a + b) →ₐ[ℂ] MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ)
    (h : IsSat (S := S) (a := a) (b := b) φ) : φ.toRingHom.IsIntegral := by
  have gen : ∀ v : {v : Pl E // v ∉ S}, (∀ i, φ.toRingHom.IsIntegralElem (MvPolynomial.X (v, .inl i))) ∧
      ∀ j, φ.toRingHom.IsIntegralElem (MvPolynomial.X (v, .inr j)) := fun v => by
    have F := factor (SymplecticTransfer.qv v.1 : ℂ) (q_ne v.1) φ a b
      (fun k => if h : 1 ≤ k ∧ k ≤ a + b then MvPolynomial.X (v, ⟨k - 1, by omega⟩) else 1)
      (fun i => if h : 1 ≤ i ∧ i ≤ a then MvPolynomial.X (v, .inl ⟨i - 1, by omega⟩) else 1)
      (fun j => if h : 1 ≤ j ∧ j ≤ b then MvPolynomial.X (v, .inr ⟨j - 1, by omega⟩) else 1)
      (by simp) (by simp) (by simp) (fun k hk => by
        rcases Nat.eq_zero_or_pos k with rfl | hp
        · simp only [Nat.le_zero_eq]
          rw [Finset.sum_eq_single (0, 0)]
          · simp
          · intro p hp hne
            obtain ⟨-, h2⟩ := Finset.mem_filter.1 hp
            exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
          · intro h'
            exact absurd (Finset.mem_filter.2 ⟨by simp, by simp⟩) h'
        · have hk' : 1 ≤ k ∧ k ≤ a + b := ⟨hp, hk⟩
          simp only [dif_pos hk']
          have := h v ⟨k - 1, by omega⟩
          simp only [Nat.sub_add_cancel hp] at this
          exact this)
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := F.1 (i.val + 1) (by omega)
      have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ a := ⟨by omega, by omega⟩
      simpa [dif_pos hi] using this
    · have := F.2 (j.val + 1) (by omega)
      have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ b := ⟨by omega, by omega⟩
      simpa [dif_pos hj] using this
  intro z
  induction z using MvPolynomial.induction_on with
  | C c =>
    have e : (MvPolynomial.C c : MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ) =
        φ.toRingHom (MvPolynomial.C c) := (φ.commutes c).symm
    rw [e]; exact RingHom.isIntegralElem_map _
  | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp =>
    refine RingHom.IsIntegralElem.mul _ hp ?_
    obtain ⟨v, i | j⟩ := i
    · exact (gen v).1 i
    · exact (gen v).2 j
theorem esymm_add (s t : Multiset ℂ) {a b k : ℕ} (ha : s.card = a) (hb : t.card = b) (hk : k ≤ a + b) :
    (s + t).esymm k = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k, s.esymm p.1 * t.esymm p.2 := by
  subst ha hb
  have e : ∀ u : Multiset ℂ, (u.map fun r => Polynomial.X + Polynomial.C r).prod = pl u.card u.esymm :=
    fun u => Multiset.prod_X_add_C_eq_sum_esymm u
  have h := e (s + t)
  rw [Multiset.map_add, Multiset.prod_add, e, e, polyOfCoeffs_mul, Multiset.card_add] at h
  have := congrArg (fun p => p.coeff (s.card + t.card - k)) h
  beta_reduce at this
  rw [polyOfCoeffs_coeff₂ _ _ hk, polyOfCoeffs_coeff₂ _ _ hk] at this
  exact this.symm
theorem esymm_map_mul (s : Multiset ℂ) (c : ℂ) (j : ℕ) : (s.map (c * ·)).esymm j = c ^ j * s.esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  rw [← (Multiset.mem_powersetCard.1 ht).2]
  clear ht
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Function.comp_apply, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    rw [ih, pow_succ]; ring
def twC (z : ℂ) (π : AutomorphicTensorProduct.CF E) : AutomorphicTensorProduct.CF E := AutomorphicTensorProduct.cf (π.f.twAbs z) π.2
theorem sph_tw {B : AutomorphicTensorProduct.Isob E} {v : Pl E} (z : ℂ) (h : AutomorphicTensorProduct.SphI B v) : AutomorphicTensorProduct.SphI (B.map (twC z)) v := fun π m => by
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
  exact AutomorphicTensorProduct.Sl.sph_abs z (h ρ hρ)
theorem isobaricSatake_twist₂ (B : AutomorphicTensorProduct.Isob E) (z : ℂ) (v : Pl E) (hs : AutomorphicTensorProduct.SphI B v) :
    AutomorphicTensorProduct.satI (B.map (twC z)) v = (AutomorphicTensorProduct.satI B v).map (((SymplecticTransfer.qv v : ℂ) ^ (-z)) * ·) := by
  rw [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.satI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π m => ?_
  show AutomorphicTensorProduct.sat ((π.f.twAbs z).loc v) = _
  rw [TwistedTraceFormula.S.twSat E π.rk π.f z v π.2 (hs π m)]
  exact Multiset.map_congr rfl fun x _ => mul_comm _ _
theorem card_isobaricSatake {B : AutomorphicTensorProduct.Isob E} {v : Pl E} (hs : AutomorphicTensorProduct.SphI B v) : (AutomorphicTensorProduct.satI B v).card = AutomorphicTensorProduct.rank B := by
  simp only [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.rank, Multiset.card_bind]
  exact congrArg _ (Multiset.map_congr rfl fun π m => BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob π.f π.2 (hs π m))
theorem rank_tw (B : AutomorphicTensorProduct.Isob E) (z : ℂ) : AutomorphicTensorProduct.rank (B.map (twC z)) = AutomorphicTensorProduct.rank B := by
  simp [AutomorphicTensorProduct.rank, Multiset.map_map, Function.comp_def, twC]
theorem rank_add (B B' : AutomorphicTensorProduct.Isob E) : AutomorphicTensorProduct.rank (B + B') = AutomorphicTensorProduct.rank B + AutomorphicTensorProduct.rank B' := by simp [AutomorphicTensorProduct.rank]
theorem regularAlgebraic_twAbs_int {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (hn : 0 < n) (m : ℤ) (h : π.IsRegularAlgebraic) : (π.twAbs (m : ℂ)).IsRegularAlgebraic := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun τ i => a τ i - m, fun τ => ⟨fun i j hij => sub_le_sub_right ((ha τ).1 hij) _, ?_⟩⟩
  rw [TwistedTraceFormula.S.twInf E n π m τ hn, (ha τ).2, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  push_cast; ring
theorem sc (r : ℂ) (hr : r ≠ 0) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    (r ^ 2) ^ (i * (b - j)) * r ^ (i * (a - i)) * r ^ (j * (b - j)) =
      r ^ ((i + j) * (a + b - (i + j))) * (r ^ b) ^ i * ((r ^ a)⁻¹) ^ j := by
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : i + A + (j + B) - (i + j) = A + B := by omega
  rw [e, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (pow_ne_zero _ hr))]
  simp only [← pow_mul, ← pow_add]
  congr 1; ring
theorem iso_sum {S : Finset (Pl E)} {a b : ℕ} {c1 c2 c : Pl E → ℕ → ℂ} (h1 : IsIsobaricEigensystem a 1 S c1) (h2 : IsIsobaricEigensystem b 1 S c2)
    (hc : ∀ v ∉ S, ∃ f1 f2 : ℕ → ℂ, f1 0 = 1 ∧ f2 0 = 1 ∧ (∀ i ∈ Finset.Icc 1 a, f1 i = c1 v i) ∧ (∀ j ∈ Finset.Icc 1 b, f2 j = c2 v j) ∧
      ∀ k ∈ Finset.Icc 1 (a + b), c v k = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k,
        (SymplecticTransfer.qv v : ℂ) ^ (p.1 * (b - p.2)) * (f1 p.1 * f2 p.2)) : IsIsobaricEigensystem (a + b) 2 S c := by
  obtain ⟨B1, k1, r1, a1, s1⟩ := h1
  obtain ⟨B2, k2, r2, a2, s2⟩ := h2
  refine ⟨B1.map (twC (-((b : ℂ) / 2))) + B2.map (twC ((a : ℂ) / 2)), ?_, ?_, ?_, ?_⟩
  · rw [Multiset.card_add, Multiset.card_map, Multiset.card_map]; omega
  · rw [rank_add, rank_tw, rank_tw, r1, r2]
  · intro π hπ
    rcases Multiset.mem_add.1 hπ with h | h
    · obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 h
      show ((ρ.f.twAbs _).twAbs ((((a + b : ℕ) : ℂ) - (ρ.rk : ℂ)) / 2)).IsRegularAlgebraic
      rw [AutomorphicRepresentationsGL.twAbs_add]
      have := a1 ρ hρ
      have e : -((b : ℂ) / 2) + (((a + b : ℕ) : ℂ) - (ρ.rk : ℂ)) / 2 = ((a : ℂ) - (ρ.rk : ℂ)) / 2 := by push_cast; ring
      rw [e]; exact this
    · obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 h
      show ((ρ.f.twAbs _).twAbs ((((a + b : ℕ) : ℂ) - (ρ.rk : ℂ)) / 2)).IsRegularAlgebraic
      rw [AutomorphicRepresentationsGL.twAbs_add]
      have := regularAlgebraic_twAbs_int _ ρ.2 (a : ℤ) (a2 ρ hρ)
      rw [AutomorphicRepresentationsGL.twAbs_add] at this
      have e : (a : ℂ) / 2 + (((a + b : ℕ) : ℂ) - (ρ.rk : ℂ)) / 2 = ((b : ℂ) - (ρ.rk : ℂ)) / 2 + ((a : ℤ) : ℂ) := by push_cast; ring
      rw [e]; exact this
  · intro v hv
    obtain ⟨t1, e1⟩ := s1 v hv
    obtain ⟨t2, e2⟩ := s2 v hv
    have t3 : AutomorphicTensorProduct.SphI (B1.map (twC (-((b : ℂ) / 2))) + B2.map (twC ((a : ℂ) / 2))) v := fun π m => by
      rcases Multiset.mem_add.1 m with h | h
      · exact sph_tw _ t1 π h
      · exact sph_tw _ t2 π h
    refine ⟨t3, fun k hk => ?_⟩
    obtain ⟨f1, f2, z1, z2, g1, g2, hk'⟩ := hc v hv
    have hk2 := Finset.mem_Icc.1 hk
    set q : ℂ := (SymplecticTransfer.qv v : ℂ) with hqd
    have qn : q ≠ 0 := q_ne v
    set r : ℂ := q ^ (1 / 2 : ℂ) with hrd
    have hn : ∀ n : ℕ, q ^ ((n : ℂ) / 2) = r ^ n := fun n => by
      rw [hrd, ← Complex.cpow_nat_mul]; congr 1; ring
    have hq2 : r ^ 2 = q := by
      rw [← hn 2]; simp
    have hr : r ≠ 0 := fun h => qn (by rw [← hq2, h]; simp)
    have es0 : ∀ s : Multiset ℂ, s.esymm 0 = 1 := fun s => by simp [Multiset.esymm]
    have f1e : ∀ i ≤ a, f1 i = r ^ (i * (a - i)) * (AutomorphicTensorProduct.satI B1 v).esymm i := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · simp [z1, es0]
      · rw [g1 i (Finset.mem_Icc.2 ⟨hp, hi⟩), e2 |> fun _ => e1 i (Finset.mem_Icc.2 ⟨hp, hi⟩), UnitaryTraceFormula.ev, hn]
    have f2e : ∀ j ≤ b, f2 j = r ^ (j * (b - j)) * (AutomorphicTensorProduct.satI B2 v).esymm j := fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hp
      · simp [z2, es0]
      · rw [g2 j (Finset.mem_Icc.2 ⟨hp, hj⟩), e2 j (Finset.mem_Icc.2 ⟨hp, hj⟩), UnitaryTraceFormula.ev, hn]
    have w1 : q ^ (-(-((b : ℂ) / 2))) = r ^ b := by rw [neg_neg, hn]
    have w2 : q ^ (-((a : ℂ) / 2)) = (r ^ a)⁻¹ := by rw [Complex.cpow_neg, hn]
    have eS : AutomorphicTensorProduct.satI (B1.map (twC (-((b : ℂ) / 2))) + B2.map (twC ((a : ℂ) / 2))) v =
        (AutomorphicTensorProduct.satI B1 v).map ((r ^ b) * ·) + (AutomorphicTensorProduct.satI B2 v).map (((r ^ a)⁻¹) * ·) := by
      rw [AutomorphicTensorProduct.satI, Multiset.add_bind, ← AutomorphicTensorProduct.satI, ← AutomorphicTensorProduct.satI, isobaricSatake_twist₂ _ _ _ t1, isobaricSatake_twist₂ _ _ _ t2, w1, w2]
    rw [hk' k hk, UnitaryTraceFormula.ev, hn, eS, esymm_add _ _ (a := a) (b := b) (by rw [Multiset.card_map, card_isobaricSatake t1, r1])
      (by rw [Multiset.card_map, card_isobaricSatake t2, r2]) hk2.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have p1 := Finset.mem_range.1 (Finset.mem_product.1 h1).1
    have p2 := Finset.mem_range.1 (Finset.mem_product.1 h1).2
    have s := sc r hr (i := p.1) (j := p.2) (a := a) (b := b) (by omega) (by omega)
    rw [h2, hq2] at s
    rw [f1e _ (by omega), f2e _ (by omega), esymm_map_mul, esymm_map_mul]
    linear_combination ((AutomorphicTensorProduct.satI B1 v).esymm p.1 * (AutomorphicTensorProduct.satI B2 v).esymm p.2) * s
theorem sat_iso {S : Finset (Pl E)} {a b : ℕ}
    (φ : TS S (a + b) →ₐ[ℂ] MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ)
    (h : IsSat (S := S) (a := a) (b := b) φ) (θ' : MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ →ₐ[ℂ] ℂ)
    (h1 : IsIsobaricEigensystem a 1 S (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl)))))
    (h2 : IsIsobaricEigensystem b 1 S (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inr))))) :
    IsIsobaricEigensystem (a + b) 2 S (heckeEigensystemOfHom (θ'.comp φ)) := by
  refine iso_sum h1 h2 fun v hv => ⟨fun i => θ' (if h : 1 ≤ i ∧ i ≤ a then MvPolynomial.X (⟨v, hv⟩, .inl ⟨i - 1, by omega⟩) else 1),
    fun j => θ' (if h : 1 ≤ j ∧ j ≤ b then MvPolynomial.X (⟨v, hv⟩, .inr ⟨j - 1, by omega⟩) else 1), by simp, by simp, ?_, ?_, ?_⟩
  · intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have c : v ∉ S ∧ 1 ≤ i ∧ i ≤ a := ⟨hv, hi'⟩
    simp only [heckeEigensystemOfHom, dif_pos c, dif_pos hi']
    simp
  · intro j hj
    have hj' := Finset.mem_Icc.1 hj
    have c : v ∉ S ∧ 1 ≤ j ∧ j ≤ b := ⟨hv, hj'⟩
    simp only [heckeEigensystemOfHom, dif_pos c, dif_pos hj']
    simp
  · intro k hk
    have hk' := Finset.mem_Icc.1 hk
    have c : v ∉ S ∧ 1 ≤ k ∧ k ≤ a + b := ⟨hv, hk'⟩
    simp only [heckeEigensystemOfHom, dif_pos c, AlgHom.comp_apply]
    have := h ⟨v, hv⟩ ⟨k - 1, by omega⟩
    simp only [Nat.sub_add_cancel hk'.1] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
end SatakeIntegralityIsobaric
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
theorem sphEx_holds : SphEx := fun E _ _ N L S h => ⟨SphericalOperatorsAllLevels.sph_act L S h, SphericalOperatorsAllLevels.sph_lev L S h⟩
theorem satakeIntegralityIsobaric_holds : SatakeIntegralityIsobaric₂ := fun E _ _ S a b φ h _ _ => ⟨SatakeIntegralityIsobaric.sat_integral φ h, fun θ' h1 h2 => SatakeIntegralityIsobaric.sat_iso φ h θ' h1 h2⟩
end AutomorphicCohomology
end
end
