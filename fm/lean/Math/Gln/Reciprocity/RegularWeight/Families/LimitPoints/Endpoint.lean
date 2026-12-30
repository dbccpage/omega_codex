import Gln.Reciprocity.RegularWeight.Families.LimitPoints.EndpointStatement
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LocalOutputBounds

theorem odd_out (Z : Finset ℤ) (C : ℤ) : ∃ j : ℤ, j ≤ C ∧ 2 * j + 1 ∉ Z := by
  refine ⟨min C (-(∑ z ∈ Z, |z|) - 1), min_le_left _ _, fun hz => ?_⟩
  have h1 := Finset.single_le_sum (f := fun z => |z|) (fun z _ => abs_nonneg z) hz
  have h2 : min C (-(∑ z ∈ Z, |z|) - 1) ≤ -(∑ z ∈ Z, |z|) - 1 := min_le_right _ _
  have h3 := neg_abs_le (2 * min C (-(∑ z ∈ Z, |z|) - 1) + 1)
  have h4 : 0 ≤ ∑ z ∈ Z, |z| := Finset.sum_nonneg fun z _ => abs_nonneg z
  simp only at h1
  linarith

theorem exists_uniform_abs_bound_of_fintype {α : Type} [Fintype α] {m : ℕ} (g : α → Fin m → ℤ) : ∃ B : ℤ, ∀ a k, |g a k| ≤ B :=
  ⟨∑ a, ∑ k, |g a k|, fun a k =>
    (Finset.single_le_sum (f := fun k => |g a k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun a => ∑ k, |g a k|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ a))⟩

theorem exists_abs_bound_on_finset {α : Type} (T : Finset α) {m : ℕ} (g g' : α → Fin m → ℤ) :
    ∃ B : ℤ, ∀ a ∈ T, ∀ k, |g a k| ≤ B ∧ |g' a k| ≤ B :=
  ⟨∑ a ∈ T, ∑ k, (|g a k| + |g' a k|), fun a ha k => by
    have h1 := Finset.single_le_sum (f := fun k => |g a k| + |g' a k|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (f := fun a => ∑ k, (|g a k| + |g' a k|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ha
    have := abs_nonneg (g a k); have := abs_nonneg (g' a k)
    constructor <;> linarith⟩
end LocalOutputBounds
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LocalOutputAssembly

set_option maxHeartbeats 1600000 in
theorem outLoc_of (hD : ConjugationLimitDoubleCoset.PlaceDictionary₂) (hK : ConjugationLimitDoubleCoset.DBsInvariantUnderSameK) (hC : ConjugationLimitDoubleCoset.LimitPointsConjugation) : T.OutLoc := by
  intro _ l _ E L _ _ q U Λ 𝒬 J hA _ O' LB 𝔇 W z f ϖ lam i X I 𝒢 v fv em T tU h hL hP hI hχ hO
  obtain ⟨em', hqw, hEM, hβ, hSK, hπ, hal⟩ := hD l E L q U Λ 𝒬 J hA O' LB 𝔇 W z f ϖ lam i X I 𝒢 v fv em T tU h hL hP
  obtain ⟨E₁, hE₁, ρ₁, ρ₂, β, β', hR1, hR2, hDB, hc1, hc2⟩ := hI
  obtain ⟨hED, hlim⟩ := hO fv em' T hqw hEM
  have hpi : (fun δ => piE X.Lc (em' δ)) = fun δ => (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l) := funext hπ
  rw [hpi] at hED hlim
  choose rp hrp using fun δ => (hED.rep δ).exists
  choose wt0 wt0' hw0 using hDB
  obtain ⟨Bw, hBw⟩ := LocalOutputBounds.exists_abs_bound_on_finset T wt0 wt0'
  obtain ⟨Bb, hBb⟩ := LocalOutputBounds.exists_uniform_abs_bound_of_fintype X.β
  refine ⟨E₁, hE₁, ρ₁, ρ₂, β, β', hc1, hc2, fun δ => wt0 (rp δ), fun δ => wt0' (rp δ), hR1, hR2,
    fun δ => ⟨hK l E₁ _ _ ρ₁ (rp δ) δ _ hR1 (fun a ha => ((hrp δ).2 a ha).symm) (hw0 (rp δ)).1,
      hK l E₁ _ _ ρ₂ (rp δ) δ _ hR2 (fun a ha => ((hrp δ).2 a ha).symm) (hw0 (rp δ)).2⟩, ?_⟩
  intro M₀ hM₀ Z
  obtain ⟨j₀, hj₀⟩ := hlim M₀ hM₀
  obtain ⟨j, hj, hjZ⟩ := LocalOutputBounds.odd_out Z (min j₀ (-(Bw + Bb + Rank.r + 1)))
  have hjb : j ≤ -(Bw + Bb + Rank.r + 1) := hj.trans (min_le_right _ _)
  obtain ⟨M, s, -, hMd, hLP⟩ := hj₀ j (hj.trans (min_le_left _ _))
  refine ⟨2 * j + 1, hjZ, Rank.r + j, M,
    fun δ => Fin.append (fun k => X.β (em' δ, false) k + j + Rank.r + k.val) fun k => X.β (em' δ, true) k - j + k.val,
    fun _ => s, fun k => ((l : Ql l) ^ fv) ^ (((Rank.r : ℤ) + j) * k) * X.al fv k, hMd, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ δ' hs
    have := (hSK δ δ' hs).2
    exact ⟨by simp only [this], rfl⟩
  · intro δ k
    simp only [Fin.append_left, hβ]
    ring
  · intro δ k k'
    simp only [Fin.append_left, Fin.append_right]
    have a1 := abs_le.mp (hBb (em' δ, false) k)
    have a2 := abs_le.mp (hBb (em' δ, true) k')
    have a3 := abs_le.mp (hBw (rp δ) (hrp δ).1 k).1
    have a4 := abs_le.mp (hBw (rp δ) (hrp δ).1 k').2
    have k1 : (k.val : ℤ) < Rank.r := by exact_mod_cast k.isLt
    have k2 : (0 : ℤ) ≤ k'.val := by positivity
    have b0 : 0 ≤ Bw := (abs_nonneg _).trans (hBw (rp δ) (hrp δ).1 k).1
    have b1 : 0 ≤ Bb := (abs_nonneg _).trans (hBb (em' δ, false) k)
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  · refine hC l _ fv T _ Rank.r M (Rank.r + Rank.r) (fun g => 𝒢.rj j (PadicHodge.res 𝒢.j g)) E₁
      (fun h => PeriodModule.cyclotomicTwist₂ (-((Rank.r : ℤ) + j)) (fun h => Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (ρ₁ h).val 0 0 (PeriodModule.cyclotomicTwist₂ (2 * j + 1) (fun h => (ρ₂ h).val) h))) h)
      (BlockDiagonalTwistScalars.bd β β') _ _ _ ?_ hLP
    intro g hg
    rw [BlockDiagonalTwistScalars.bd_val, BlockDiagonalTwistScalars.tw_map]
    exact BlockDiagonalTwistScalars.blk _ _ _ _ _ _ _ _ _ _ (hc1 g hg) (hc2 g hg) (BlockDiagonalTwistScalars.e_pow E₁ _ g (hχ g hg) _)
      ((BlockDiagonalTwistScalars.e_pow E₁ _ g (hχ g hg) _).trans (by rw [BlockDiagonalTwistScalars.sc_add]; congr 1; ring))
  · intro k h1 h2
    beta_reduce
    rw [hal k h1 h2, ← zpow_natCast (((l : Ql l) ^ fv) ^ ((Rank.r : ℤ) + j)), ← _root_.zpow_mul]
end LocalOutputAssembly
end Classicality
end
end
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace NormSmallVanishing
variable {p : ℕ} [Fact p.Prime]
theorem norm_ppow_pos (n : ℕ) : 0 < ‖(p : ℚ_[p]) ^ n‖ :=
  norm_pos_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
theorem zero_of_small {K : Type} [Field K] [Algebra ℚ_[p] K] {d : ℕ} (b : Module.Basis (Fin d) ℚ_[p] K) (O : ValuationSubring K)
    (hint : ∀ x, x ∈ O ↔ ∀ i, ‖b.repr x i‖ ≤ 1) (x : K) (hx : ∀ n : ℕ, ((p : K) ^ n)⁻¹ * x ∈ O) : x = 0 := by
  have hc : ∀ i, b.repr x i = 0 := by
    intro i
    by_contra hne
    have hpos : 0 < ‖b.repr x i‖ := norm_pos_iff.2 hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖b.repr x i‖)⁻¹
      (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have h1 := (hint _).1 (hx n) i
    have he : ((p : K) ^ n)⁻¹ * x = ((p : ℚ_[p]) ^ n)⁻¹ • x := by
      rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast]
    rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at h1
    have h2 := mul_lt_mul_of_pos_right hn hpos
    rw [inv_mul_cancel₀ hpos.ne'] at h2
    linarith
  exact b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => by simp [hc i])
theorem alg_mem {K : Type} [Field K] [Algebra ℚ_[p] K] {d : ℕ} (b : Module.Basis (Fin d) ℚ_[p] K) (O : ValuationSubring K)
    (hint : ∀ x, x ∈ O ↔ ∀ i, ‖b.repr x i‖ ≤ 1) (c : ℚ_[p]) (hc : ‖c‖ ≤ 1) : algebraMap ℚ_[p] K c ∈ O := by
  rw [hint, Algebra.algebraMap_eq_smul_one]
  intro i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ hc (norm_nonneg _) ((hint 1).1 O.one_mem i)
theorem approx {K : Type} [Field K] [Algebra ℚ_[p] K] {d : ℕ} (b : Module.Basis (Fin d) ℚ_[p] K) (O : ValuationSubring K)
    (hint : ∀ x, x ∈ O ↔ ∀ i, ‖b.repr x i‖ ≤ 1) (c : ℚ_[p]) (n : ℕ) (r : ℚ) (h : ‖c - r‖ < ‖(p : ℚ_[p]) ^ n‖) :
    ((p : K) ^ n)⁻¹ * (algebraMap ℚ_[p] K c - r) ∈ O := by
  have he : ((p : K) ^ n)⁻¹ * (algebraMap ℚ_[p] K c - r) = algebraMap ℚ_[p] K (((p : ℚ_[p]) ^ n)⁻¹ * (c - r)) := by
    rw [map_mul, map_inv₀, map_pow, map_natCast, map_sub, map_ratCast]
  rw [he]
  apply alg_mem b O hint
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_ppow_pos (p := p) n), mul_one]
  exact h.le
theorem alg_comm {K₁ K₂ : Type} [Field K₁] [Algebra ℚ_[p] K₁] [Field K₂] [Algebra ℚ_[p] K₂] {d₁ d₂ : ℕ}
    (b₁ : Module.Basis (Fin d₁) ℚ_[p] K₁) (O₁ : ValuationSubring K₁) (hint₁ : ∀ x, x ∈ O₁ ↔ ∀ i, ‖b₁.repr x i‖ ≤ 1)
    (b₂ : Module.Basis (Fin d₂) ℚ_[p] K₂) (O₂ : ValuationSubring K₂) (hint₂ : ∀ x, x ∈ O₂ ↔ ∀ i, ‖b₂.repr x i‖ ≤ 1)
    (φ : K₁ ≃+* K₂) (hφ : ∀ x, φ x ∈ O₂ ↔ x ∈ O₁) (c : ℚ_[p]) : φ (algebraMap ℚ_[p] K₁ c) = algebraMap ℚ_[p] K₂ c := by
  rw [← sub_eq_zero]
  apply zero_of_small b₂ O₂ hint₂
  intro n
  obtain ⟨r, hr⟩ := Padic.rat_dense (p := p) c (norm_ppow_pos (p := p) n)
  have h1 := (hφ _).2 (approx b₁ O₁ hint₁ c n r hr)
  rw [map_mul, map_inv₀, map_pow, map_natCast, map_sub, map_ratCast] at h1
  have h2 := approx b₂ O₂ hint₂ c n r hr
  have h3 := O₂.sub_mem h1 h2
  rwa [← mul_sub, sub_sub_sub_cancel_right] at h3
theorem dim_eq {K₁ K₂ : Type} [Field K₁] [Algebra ℚ_[p] K₁] [Field K₂] [Algebra ℚ_[p] K₂] {d₁ d₂ : ℕ}
    (b₁ : Module.Basis (Fin d₁) ℚ_[p] K₁) (O₁ : ValuationSubring K₁) (hint₁ : ∀ x, x ∈ O₁ ↔ ∀ i, ‖b₁.repr x i‖ ≤ 1)
    (b₂ : Module.Basis (Fin d₂) ℚ_[p] K₂) (O₂ : ValuationSubring K₂) (hint₂ : ∀ x, x ∈ O₂ ↔ ∀ i, ‖b₂.repr x i‖ ≤ 1)
    (φ : K₁ ≃+* K₂) (hφ : ∀ x, φ x ∈ O₂ ↔ x ∈ O₁) : d₁ = d₂ := by
  let e : K₁ ≃ₗ[ℚ_[p]] K₂ :=
    { φ.toAddEquiv with
      map_smul' := fun c x => by
        show φ (c • x) = c • φ x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, alg_comm b₁ O₁ hint₁ b₂ O₂ hint₂ φ hφ c] }
  have h := e.finrank_eq
  rw [Module.finrank_eq_card_basis b₁, Module.finrank_eq_card_basis b₂] at h
  simpa using h
end NormSmallVanishing
theorem localIsoPreservesDegree_holds : DimensionEqualityStatement.LocalIsoPreservesDegree := fun p _ O E _ _ _ _ L L' I v =>
  (NormSmallVanishing.dim_eq (L.bs (I.pv v)) (L.Ov _) (L.int _) (L'.bs v) (L'.Ov v) (L'.int v) (I.fk v) (I.ov v)).symm
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DimensionEqualityAssembly
theorem assemble (hD : DimensionEqualityStatement.LocalIsoPreservesDegree) : T.A2EndOf := by
  intro hC hPk hHP hLB hA2 hG hO l q _
  have h1 := hHP hC hPk l q
  have h2 := hA2 l q
  obtain ⟨n₁, hn₁⟩ := h1
  obtain ⟨n₂, hn₂⟩ := h2
  refine ⟨fun k => max (n₁ k) (n₂ k), ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 ix J S hA hB _ O' _ LB 𝔇 W ϖ s B _ _ _ eB lam i M u 𝒦 z f _ Φ ρ Θ N₀ Mf hSl hfd hok hσ hr hGJ hGLd hS1 hS2 hS3 hU hUnr hdpos hdsum hJ hev hq2 hRM hdiv heta hsur heB hlam hbad hK hu hz hfu hvan
    hRes hTh hZ v V₀ j fv em Tg tU hPl hint hchi
  have s1 : Classicality.T.Slow Λ n₁ := fun n => (hSl n).imp_right fun h => le_trans (le_max_left _ _) h
  have s2 : Classicality.T.Slow Λ n₂ := fun n => (hSl n).imp_right fun h => le_trans (le_max_right _ _) h
  have hw0 : W.pa v ∈ UnitaryTraceFormula.ovP L l := (W.loc.mem _).2 ⟨v, rfl⟩
  have hLBr := hLB l E L q U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s B eB lam i M u 𝒦 z f (W.pa v) hfd hok hσ (by omega) hGJ hGLd
      (fun A _ _ I η hη hϖ => hn₁ E hfd A I η L q U Λ hη (NormDivisibility.mem_of_norm hok I hϖ) s1)
      hRM hdiv heta hsur heB hlam hbad hK hu hz hfu hw0 hvan
  obtain ⟨X, I, hXok, hϖ, hpv, heta', hpla, hkap, hbeta, hbc, hutuu⟩ := hLBr
  have hphi : (W.D.φ 1 : W.LA.G LB.m) = W.LA.tor (fun v' (a : Fin LB.m) =>
      if v' = I.pv (X.v₀, false) ∧ a.val < (0 : Fin (Rank.r + 1)).val then (1 : ℤ) else 0) :=
    (congrArg Subtype.val (map_one W.D.φ)).trans (NormDivisibility.tor_zero W.LA _ _ (Fin.val_zero _)).symm
  have huu : (∀ t, z (𝔇.utT l t) ≠ 0) → ∀ a, X.ζ (fun _ => MvPolynomial.X a) ≠ 0 := (hutuu X.v₀ 0 1 hphi).2
  have hL : WeightRelationData W z f ϖ lam i (W.pa v) X I := ⟨hϖ, hpv, heta', hpla, hkap, hbeta, hbc, fun w k δ h => (hutuu w k δ h).1, huu⟩
  have hov : (X.pv X.v₀).asIdeal = V₀.P.comap (algebraMap (𝓞 L) Zb) := by rw [hpv]; exact V₀.ov
  have hGr := hG l E L q U Λ 𝒬 ix J S hA O' LB 𝔇 W z f ϖ lam i (W.pa v) X I Φ ρ Θ N₀ ⟨V₀.P, V₀.max, hov⟩ j hL hz hZ hPl.ind
  obtain ⟨𝒢, hGok, hρ, hχ, hcx, hE0, hV, hj⟩ := hGr
  have hdv : ∀ x : X.Lc.V × Bool, W.LA.d (I.pv x) = X.Lc.d x.1 := fun x => (hD _ _ _ W.LA X.Lc.dbl I x).symm
  have hsumW : ∑ v', W.LA.d v' = 2 * ∑ a, X.Lc.d a := by
    rw [← Equiv.sum_comp (I.pv : X.Lc.V × Bool ≃ W.LA.V), Finset.sum_congr rfl fun x _ => hdv x, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_add_distrib, two_mul]
  have hdpos' : ∀ w, 0 < X.Lc.d w := fun w => (hdv (w, false)) ▸ hdpos _
  have hdsum' : ∀ w, (Rank.r ^ 2 + 4) * X.Lc.d w ≤ ∑ v', X.Lc.d v' := by
    intro w
    have h := hdsum (I.pv (w, false))
    rw [hsumW, hdv, mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by norm_num)
  obtain ⟨gι, gE₀, gcx, gc, gχ, gχU, gρ, gR', gg₀, gV₀, gj⟩ := 𝒢
  dsimp only at hρ hχ hcx hE0 hV hj
  subst gρ gj gV₀ gχ gcx gE₀
  have hOut := hn₂ E L U Λ 𝒬 X J S ix s2 (by omega) hXok hGLd hGJ hS1 hS2 hS3 (⟨gι, Φ.E₀, Φ.cx, gc, Φ.χ, gχU, ρ, gR', gg₀, ⟨V₀.P, V₀.max, hov⟩, j⟩ : GaloisInput X) Θ N₀ Mf hU hUnr hr hdpos' hdsum' hJ hev hq2
    hRes hTh hGok
  have hVc : hpv ▸ (⟨V₀.P, V₀.max, hov⟩ : UnitarySimilitudeShimura.Over L (X.pv X.v₀)) = V₀ := NormDivisibility.cast_over hpv _ V₀ rfl
  have hPl' : PlaceAboveData W v (hpv ▸ (⟨V₀.P, V₀.max, hov⟩ : UnitarySimilitudeShimura.Over L (X.pv X.v₀))) j fv em Tg tU := by rw [hVc]; exact hPl
  have key := hO l E L q U Λ 𝒬 J hA O' LB 𝔇 W z f ϖ lam i X I (⟨gι, Φ.E₀, Φ.cx, gc, Φ.χ, gχU, ρ, gR', gg₀, ⟨V₀.P, V₀.max, hov⟩, j⟩ : GaloisInput X) v fv em Tg tU hpv hL hPl' hint hchi hOut
  exact key
end DimensionEqualityAssembly
theorem a2EndOf_holds : T.A2EndOf := DimensionEqualityAssembly.assemble localIsoPreservesDegree_holds
end Classicality
end
end
