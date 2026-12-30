import Gln.Reciprocity.RegularWeight.Families.InitialPoint.CompleteLocalRings
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology

namespace ChangeOfWeight.CharpolyCongruenceCases

theorem nrm_l_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have : ((l : ℚ_[l]) : Ql l) = (l : Ql l) := by simp
  rw [← this, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem nrm_nat_le (l : ℕ) [Fact l.Prime] (c : ℕ) : ‖(c : Ql l)‖ ≤ 1 := by
  have : ((c : ℚ_[l]) : Ql l) = (c : Ql l) := by simp
  rw [← this, PadicAlgCl.norm_extends]
  exact_mod_cast Padic.norm_int_le_one (p := l) (c : ℤ)

theorem nrm_pow_sub (l : ℕ) [Fact l.Prime] (N a n : ℕ) (hN : N ≠ 0) (h : l ^ n ∣ N - 1) :
    ‖(1 : Ql l) - (N : Ql l) ^ a‖ ≤ ‖(l : Ql l)‖ ^ n := by
  have h1 : l ^ n ∣ N ^ a - 1 := by
    exact h.trans (Nat.sub_one_dvd_pow_sub_one N a)
  obtain ⟨c, hc⟩ := h1
  have hNa : 1 ≤ N ^ a := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hN)
  have e : (N : Ql l) ^ a = 1 + (l : Ql l) ^ n * c := by
    have : N ^ a = 1 + l ^ n * c := by omega
    exact_mod_cast this
  rw [e, sub_add_cancel_left, norm_neg, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (nrm_nat_le l c)

theorem lim_eq {l : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) (v c : ℕ → Ql l)
    (A B : Ql l) (hv : Tendsto v U (𝓝 A)) (hc : Tendsto c U (𝓝 B)) (hd : ∀ n, ‖v n - c n‖ ≤ ‖(l : Ql l)‖ ^ n) :
    A = B := by
  have h0 : Tendsto (fun n => ‖(l : Ql l)‖ ^ n) (U : Filter ℕ) (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (nrm_l_lt l)).mono_left hU
  have h1 : Tendsto (fun n => v n - c n) (U : Filter ℕ) (𝓝 0) :=
    squeeze_zero_norm hd h0
  have h2 : Tendsto (fun n => (v n - c n) + c n) (U : Filter ℕ) (𝓝 (0 + B)) := h1.add hc
  simp only [sub_add_cancel, zero_add] at h2
  exact tendsto_nhds_unique hv h2

end ChangeOfWeight.CharpolyCongruenceCases
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter Topology
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.CharpolyCongruenceCases

theorem charpoly_coeff_eq_eval_univ {R ι' : Type} [CommRing R] [Fintype ι'] [DecidableEq ι'] (M : Matrix ι' ι' R) (e : ℕ) :
    M.charpoly.coeff e = MvPolynomial.eval (fun ij : ι' × ι' => M ij.1 ij.2)
      (MvPolynomial.map (Int.castRingHom R) ((Matrix.charpoly.univ ℤ ι').coeff e)) := by
  rw [← MvPolynomial.eval₂_eq_eval_map, ← MvPolynomial.coe_eval₂Hom, Matrix.charpoly.univ_coeff_eval₂Hom]
  rfl

theorem tendsto_charpoly_coeff_of_entries {R ι' : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Fintype ι'] [DecidableEq ι']
    {F : Filter ℕ} (M : ℕ → Matrix ι' ι' R) (M₀ : Matrix ι' ι' R)
    (h : ∀ i j, Tendsto (fun n => M n i j) F (𝓝 (M₀ i j))) (e : ℕ) :
    Tendsto (fun n => (M n).charpoly.coeff e) F (𝓝 (M₀.charpoly.coeff e)) := by
  have e1 : (fun n => (M n).charpoly.coeff e) = fun n => MvPolynomial.eval (fun ij : ι' × ι' => M n ij.1 ij.2)
      (MvPolynomial.map (Int.castRingHom R) ((Matrix.charpoly.univ ℤ ι').coeff e)) := funext fun n => charpoly_coeff_eq_eval_univ (M n) e
  rw [e1, charpoly_coeff_eq_eval_univ M₀ e]
  have hc := (MvPolynomial.continuous_eval
    (MvPolynomial.map (Int.castRingHom R) ((Matrix.charpoly.univ ℤ ι').coeff e))).tendsto
      (fun ij : ι' × ι' => M₀ ij.1 ij.2)
  exact hc.comp (tendsto_pi_nhds.2 fun ij => h ij.1 ij.2)

end ChangeOfWeight.CharpolyCongruenceCases
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter Topology
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.CharpolyCongruenceCases
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem dn_gal {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)} {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)}
    {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : ChangeOfWeight.InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (γ : ℕ → G) (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) :
    (∀ n, γ n ∈ Gal L) ∧ IsSequenceInSubgroup (Gal D.F) γ := by
  have ck := hB.need.A.ck
  have h4 : 4 * x.bb + 4 ≤ x.c := by
    have : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
    omega
  have hO := hB.need.H.fo lam 0 x.c h4 ck.2
  refine ⟨fun n => ?_, fun n => hO.gle (hO.den n (hγ n))⟩
  have h := hO.den n (hγ n)
  rw [hB.hD.1] at h
  exact h

theorem tendsto_charpoly_coeff_ultrafilter {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)} {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)}
    {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : ChangeOfWeight.InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (γ : ℕ → G) (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) (e : ℕ) :
    Tendsto (fun n => (gen R' (γ n)).val.charpoly.coeff e) (b.U : Filter ℕ)
      (𝓝 (OPt.pt b.ξs ((b.Z.r γ).toBlocks₁₁.charpoly.coeff e))) := by
  obtain ⟨hL, hS⟩ := dn_gal b x hB γ hγ
  have e1 : (fun n => (gen R' (γ n)).val.charpoly.coeff e) =
      fun n => (((D.R' (γ n)).toBlocks₁₁).map (OE E).subtype).charpoly.coeff e := by
    funext n
    rw [← hB.blk _ (hL n)]
    rfl
  have e2 : OPt.pt b.ξs ((b.Z.r γ).toBlocks₁₁.charpoly.coeff e) =
      (((b.Z.r γ).toBlocks₁₁).map (OPt.pt b.ξs : b.Z.R.R →+* Ql l)).charpoly.coeff e := by
    rw [Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  rw [e1, e2]
  refine tendsto_charpoly_coeff_of_entries _ _ (fun i j => ?_) e
  exact hB.xs.1 γ hS (Sum.inl i) (Sum.inl j)

end ChangeOfWeight.CharpolyCongruenceCases
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing MvPolynomial

noncomputable section
namespace ChangeOfWeight.CharpolyCongruenceCases

theorem sgn_sq {R : Type} [CommRing R] (k : ℕ) (t : R) : (-1 : R) ^ (k + 1) * ((-1) ^ (k + 1) * t) = t := by
  rw [← mul_assoc, ← mul_pow]; simp

theorem map_neg_one_pow_mul_eq {P R : Type} [CommRing P] [CommRing R] (f : P →+* R) (y : P) (k : ℕ) (t : R)
    (h : f y = (-1) ^ (k + 1) * t) : f ((-1) ^ (k + 1) * y) = t := by
  rw [map_mul, map_pow, map_neg, map_one, h, sgn_sq]

theorem map_neg_one_pow_mul_natCast_pow_mul_eq {P R : Type} [CommRing P] [CommRing R] (f : P →+* R) (y : P) (N a k : ℕ) (T t : R)
    (h : f y = T) (ht : t = (-1) ^ (k + 1) * (N : R) ^ a * T) : f ((-1) ^ (k + 1) * (N : P) ^ a * y) = t := by
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, map_natCast, h, ht]

theorem ev_one {l : ℕ} [Fact l.Prime] {E : Cf l} {σ τ : Type} (θ : τ → OE E) (d : σ → τ) (v : σ) (k : ℕ) :
    ((aeval θ ((rename d).toRingHom ((-1) ^ (k + 1) * (X v : MvPolynomial σ (OE E)))) : OE E) : Ql l) = (-1) ^ (k + 1) * (θ (d v) : Ql l) := by
  simp

theorem ev_two {l : ℕ} [Fact l.Prime] {E : Cf l} {σ τ : Type} (θ : τ → OE E) (d : σ → τ) (v : σ) (N a k : ℕ) :
    ((aeval θ ((rename d).toRingHom ((-1) ^ (k + 1) * (N : MvPolynomial σ (OE E)) ^ a * X v)) : OE E) : Ql l) =
      (-1) ^ (k + 1) * (N : Ql l) ^ a * (θ (d v) : Ql l) := by
  simp

theorem val_small {l : ℕ} [Fact l.Prime] (c ch N : Ql l) (a k n : ℕ) (hc : ‖c‖ ≤ 1)
    (h : N ^ a * c = (-1) ^ (k + 1) * ch) (hN : ‖1 - N ^ a‖ ≤ ‖(l : Ql l)‖ ^ n) :
    ‖(-1) ^ (k + 1) * c - ch‖ ≤ ‖(l : Ql l)‖ ^ n := by
  have e : ch = (-1) ^ (k + 1) * (N ^ a * c) := by rw [h, sgn_sq]
  have e2 : (-1) ^ (k + 1) * c - ch = (-1) ^ (k + 1) * c * (1 - N ^ a) := by rw [e]; ring
  rw [e2, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖c‖ * ‖1 - N ^ a‖ ≤ 1 * ‖1 - N ^ a‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ ‖(l : Ql l)‖ ^ n := by rw [one_mul]; exact hN

theorem val_eq {l : ℕ} [Fact l.Prime] (c ch N : Ql l) (a k : ℕ) (h : N ^ a * c = (-1) ^ (k + 1) * ch) :
    (-1) ^ (k + 1) * N ^ a * c = ch := by
  rw [mul_assoc, h, sgn_sq]

end ChangeOfWeight.CharpolyCongruenceCases
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter Topology MvPolynomial
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.CharpolyCongruenceCases
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem norm_coe_OE_le_one (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := by
  have h := (Valuation.mem_valuationSubring_iff _ _).1 (Subring.mem_inf.1 o.2).2
  exact h

theorem tw_frob {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) (n : ℕ) (i : Fin q) :
    TameTaylorWilesSystems.Ov (b.Λ.w n i) ((Q n).P i) ∧ IsFrob L ((Q n).P i) ((Q n).φ i) ∧
      l ^ n ∣ Ideal.absNorm (b.Λ.w n i).asIdeal - 1 := by
  obtain ⟨h1, hw, -, -, -, h6⟩ := hL.lev n
  have a1 := h1.ov i
  have a2 := h6 i
  rw [hw] at a1 a2
  exact ⟨a1, a2.2, a2.1⟩

theorem case_q {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)} {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)}
    {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : ChangeOfWeight.InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (θ' : IxS Rank.r S → OE E)
    (hθ : ∀ y, IsHeckeEigenvalueOfRep R' y.1.1 (y.2.val + 1) (θ' y)) (n : ℕ) (i : Fin q) (e : Fin Rank.r) :
    ∃ p : MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E), StandardFibreOccurrence.bt b n p = b.levelwiseMap n ((Q n).φ i)⁻¹ e ∧
      ‖((aeval θ' ((rename (StandardFibreOccurrence.dn b hB.okL n)).toRingHom p) : OE E) : Ql l) -
        (gen R' ((Q n).φ i)⁻¹).val.charpoly.coeff e‖ ≤ ‖(l : Ql l)‖ ^ n := by
  have he := e.2
  let k : Fin Rank.r := ⟨Rank.r - 1 - e.val, by omega⟩
  have hke : Rank.r - (k.val + 1) = e.val := by simp only [k]; omega
  refine ⟨(-1) ^ (k.val + 1) * X (Sum.inr (i, k)), ?_, ?_⟩
  · refine map_neg_one_pow_mul_eq _ _ _ _ ?_
    have h := StandardFibreOccurrence.bt_X_inr_eq_neg_one_pow_mul b n (i, k)
    dsimp only at h
    rw [hke] at h
    exact h
  · rw [ev_one]
    obtain ⟨hw, hk⟩ := (StandardFibreOccurrence.isE_bt_X_inr_and_dn_eq b hB.okL hB.okH n).2.2 (i, k) |>.2
    have ht := hθ (StandardFibreOccurrence.dn b hB.okL n (Sum.inr (i, k)))
    rw [hw, hk] at ht
    obtain ⟨hOv, hFr, hdv⟩ := tw_frob b hB.okL n i
    have h2 := ht _ _ hOv hFr
    rw [Nat.add_sub_cancel, hke] at h2
    have hN0 : Ideal.absNorm (b.Λ.w n i).asIdeal ≠ 0 := fun h => (b.Λ.w n i).ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact val_small _ _ _ _ _ _ (norm_coe_OE_le_one _) h2 (nrm_pow_sub l _ _ n hN0 hdv)

end ChangeOfWeight.CharpolyCongruenceCases
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter Topology MvPolynomial
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.CharpolyCongruenceCases
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem case_w {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)} {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)}
    {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : ChangeOfWeight.InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (θ' : IxS Rank.r S → OE E)
    (hθ : ∀ y, IsHeckeEigenvalueOfRep R' y.1.1 (y.2.val + 1) (θ' y)) (n : ℕ) (g : G) (a0 : b.𝒬.I n)
    (hF : FrI (b.ix n a0).1 g) (hH : HkP b.ix n (b.ix n a0).1 (b.levelwiseMap n g)) (e : Fin Rank.r) :
    ∃ p : MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E), StandardFibreOccurrence.bt b n p = b.levelwiseMap n g e ∧
      ‖((aeval θ' ((rename (StandardFibreOccurrence.dn b hB.okL n)).toRingHom p) : OE E) : Ql l) -
        (gen R' g).val.charpoly.coeff e‖ ≤ ‖(l : Ql l)‖ ^ n := by
  have he := e.2
  let k : Fin Rank.r := ⟨Rank.r - 1 - e.val, by omega⟩
  have hke : Rank.r - (k.val + 1) = e.val := by simp only [k]; omega
  obtain ⟨a', hix, hx, -, -⟩ := hH
  refine ⟨(-1) ^ (k.val + 1) * (Ideal.absNorm (b.ix n a0).1.asIdeal : MvPolynomial _ (OE E)) ^ ((k.val + 1) * k.val / 2) *
    X (Sum.inl (a' k)), ?_, ?_⟩
  · refine map_neg_one_pow_mul_natCast_pow_mul_eq _ _ _ _ _ _ _ (StandardFibreOccurrence.bt_X_inl_eq_tW b n (a' k)) ?_
    have h := hx k
    rw [hke] at h
    exact h
  · rw [ev_two]
    have hi := ((StandardFibreOccurrence.isE_bt_X_inr_and_dn_eq b hB.okL hB.okH n).2.1 (a' k)).2
    rw [hix k] at hi
    simp only [Prod.mk.injEq] at hi
    obtain ⟨hw1, hk1, -⟩ := hi
    have ht := hθ (StandardFibreOccurrence.dn b hB.okL n (Sum.inl (a' k)))
    rw [← hw1, ← hk1] at ht
    obtain ⟨P, hOv, hFr⟩ := hF
    have h2 := ht P g⁻¹ hOv hFr
    rw [inv_inv, Nat.add_sub_cancel, hke] at h2
    rw [val_eq _ _ _ _ _ h2, sub_self, norm_zero]
    exact pow_nonneg (norm_nonneg _) _

end ChangeOfWeight.CharpolyCongruenceCases
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.BaseCaseSideConditions
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem seedAt_iwahori_level (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)}
    {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)} {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) : SeedAt ι wt' π' (iwahoriLevelAbove l J) S R' where
  wt := hB.seed.wt
  good := hB.okL.good.2
  rep := hB.seed.rep
  mat := hB.seed.mat
  fix := fun w => by
    have h := hB.seed.fix w
    obtain ⟨y, hy, hf⟩ := h
    refine ⟨y, hy, fun z hz => hf z ?_⟩
    unfold PatchingLocalRings.iwahoriLevelAbove at hz
    split_ifs at hz with hw
    · exact hB.lev w hw hz
    · exact hz

theorem gen_entries_mem_OE (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)}
    {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)} {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) : ∀ g ∈ Gal L, ∀ i j, (gen R' g).val i j ∈ OE E := by
  intro g hg i j
  have h := congrFun (congrFun (hB.blk g hg) i) j
  rw [← h]
  exact Subtype.property _

theorem dn_eq (b : WeightChangeBaseData E L D Q J S r Λp) {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) (n : ℕ) (a : b.𝒬.I n) (t : IxS Rank.r S)
    (h : b.ix n a = (t.1.1, t.2.val + 1, true)) : StandardFibreOccurrence.dn b hL n (Sum.inl a) = t := by
  have h1 : (b.ix n a).1 = t.1.1 := congrArg Prod.fst h
  have h2 : (b.ix n a).2.1 = t.2.val + 1 := congrArg (fun p => p.2.1) h
  refine Prod.ext (Subtype.ext h1) (Fin.ext ?_)
  show (b.ix n a).2.1 - 1 = t.2.val
  omega

theorem dn_ex (b : WeightChangeBaseData E L D Q J S r Λp) {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) (n : ℕ) (t : IxS Rank.r S)
    (hw : t.1.1 ∈ heckeComparisonPlaces₂ l b.cP E₀ L) (hn : ∀ i, b.Λ.w n i ≠ t.1.1) : ∃ a, StandardFibreOccurrence.dn b hL n (Sum.inl a) = t := by
  have h0 := hL.lev n
  obtain ⟨h1, hw', -⟩ := h0
  have h2 := (h1.rng t).2 ⟨hw.1, fun i => by rw [hw']; exact (hn i).symm⟩
  obtain ⟨y, hy⟩ := h2
  have h3 := hL.all n y (by rw [hy]; exact Or.inl hw)
  obtain ⟨a, ha⟩ := h3
  rw [hy] at ha
  exact ⟨a, dn_eq b hL n a t ha⟩

theorem eventually_rename_eq_X (b : WeightChangeBaseData E L D Q J S r Λp) {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) (hm : 0 < Rank.r) :
    ∀ w ∈ heckeComparisonPlaces₂ l b.cP E₀ L, ∀ hw : w ∉ S, ∃ bb : ∀ n, MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E),
      ∀ᶠ n in (b.U : Filter ℕ), (rename (StandardFibreOccurrence.dn b hL n)).toRingHom (bb n) = X (⟨w, hw⟩, ⟨0, hm⟩) := by
  intro w hc hw
  have key : ∀ n, ∃ p : MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E), (∀ i, b.Λ.w n i ≠ w) →
      (rename (StandardFibreOccurrence.dn b hL n)).toRingHom p = X (⟨w, hw⟩, ⟨0, hm⟩) := by
    intro n
    by_cases hn : ∀ i, b.Λ.w n i ≠ w
    · have h := dn_ex b hL n (⟨w, hw⟩, ⟨0, hm⟩) hc hn
      obtain ⟨a, ha⟩ := h
      exact ⟨X (Sum.inl a), fun _ => (rename_X _ _).trans (congrArg X ha)⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose bb hbb using key
  exact ⟨bb, (Filter.eventually_all.2 fun i => hL.twp.2.2 i w).mono fun n hn => hbb n hn⟩

end ChangeOfWeight.BaseCaseSideConditions
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.OccurrenceInductionStep

theorem thGen {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ)
    {PP R : ℕ → Type} [∀ n, CommRing (PP n)] [∀ n, CommRing (R n)] (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n)
    (β : ∀ n, PP n →+* R n) (bb : ∀ n, PP n) (t : ∀ n, R n) (h : ∀ n, β n (bb n) = t n) (T : 𝔇.Tr p)
    (hT : T = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => φ n (C (t n)))) : T = ChangeOfWeight.upP 𝔇 p φ β bb := by
  have e : t = fun n => β n (bb n) := funext fun n => (h n).symm
  subst e
  exact hT

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem thUp (b : WeightChangeBaseData E L D Q J S r Λp) {iw : Prop} {R' : Rep Rank.r (Ol l)} {rad : ℝ → ℝ} {K0 : Fld}
    (hH : b.HeckeIdealLaws iw R' rad K0) (γ : ℕ → G) (i : ℕ)
    (bb : ∀ n, MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E)) (h : ∀ n, StandardFibreOccurrence.bt b n (bb n) = b.levelwiseMap n (γ n) i) :
    b.𝒜.Th γ i = ChangeOfWeight.upP b.𝒜.𝔇 l b.W.φ (StandardFibreOccurrence.bt b) bb :=
  thGen b.𝒜.𝔇 l b.W.φ (StandardFibreOccurrence.bt b) bb (fun n => b.levelwiseMap n (γ n) i) h _ (hH.th γ i)

theorem step (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)}
    {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)} {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (θ' : IxS Rank.r S → OE E)
    (hθ : ∀ y, IsHeckeEigenvalueOfRep R' y.1.1 (y.2.val + 1) (θ' y)) (γ : ℕ → G) (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) (i : Fin Rank.r) (n : ℕ) :
    ∃ p : MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E), StandardFibreOccurrence.bt b n p = b.levelwiseMap n (γ n) i ∧
      ‖((aeval θ' ((rename (StandardFibreOccurrence.dn b hB.okL n)).toRingHom p) : OE E) : Ql l) -
        (gen R' (γ n)).val.charpoly.coeff i‖ ≤ ‖(l : Ql l)‖ ^ n := by
  have h := hB.okH.thD n (γ n) (hγ n)
  rcases h with ⟨j, hj⟩ | ⟨a0, hF, hHk⟩
  · have h1 := CharpolyCongruenceCases.case_q b x hB θ' hθ n j i
    obtain ⟨p, hp1, hp2⟩ := h1
    exact ⟨p, hj ▸ hp1, hj ▸ hp2⟩
  · exact CharpolyCongruenceCases.case_w b x hB θ' hθ n (γ n) a0 hF hHk i

omit [Rank] in
theorem link : StandardFibreOccurrence.InitialPointLimitLink := by
  intro _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam hB θ' hθ z hz γ hγ i
  have hd := step b x hB θ' hθ γ hγ i
  choose bb hbb1 hbb2 using hd
  have h1 : z (b.𝒜.Th γ i) = OPt.pt b.ξs ((b.Z.r γ).toBlocks₁₁.charpoly.coeff i) :=
    (congrArg z (thUp b hB.okH γ i bb hbb1)).trans
      (CharpolyCongruenceCases.lim_eq hB.okL.free _ _ _ _ (hz bb) (CharpolyCongruenceCases.tendsto_charpoly_coeff_ultrafilter b x hB γ hγ i) hbb2)
  exact h1

end ChangeOfWeight.OccurrenceInductionStep
end
end
