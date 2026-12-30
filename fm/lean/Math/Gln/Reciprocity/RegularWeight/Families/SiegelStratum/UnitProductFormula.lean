import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Statement
section

open ChangeOfWeight Filter NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace AugmentationMonomialUnit
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {o : F.Lc.V → Bool}

omit [IsDiscreteValuationRing (OE E)] in
theorem familyRingHom_X (Φ : PowerSeriesCellFamily Z o) (a : IxU Rank.r) : Φ.ρ₀ (fun _ => MvPolynomial.X a) = fun _ => MvPolynomial.X a := by
  funext n; exact MvPolynomial.map_X _ _
omit [IsDiscreteValuationRing (OE E)] in
theorem augMono (Φ : PowerSeriesCellFamily Z o) (hΦ : Φ.Ok) (a : IxU Rank.r) (b : PS E 2) : piPolynomialAugmentation (fun n => F.𝒬₂.WeylInvariantLevelRing F.I n) (IxG F.Lc.V Rank.r) Φ.aug (fun n =>
      MvPolynomial.monomial (monomialImages F.v₀ o a) (Φ.𝒳₂.s n b)) =
      Z.Pk₂.𝒟.al (IxG F.Lc.V Rank.r) (Φ.aug b) * (fun _ => MvPolynomial.monomial (monomialImages F.v₀ o a) 1) := by
  funext n
  show MvPolynomial.map _ (MvPolynomial.monomial _ _) = MvPolynomial.C (Z.Pk₂.𝒟.s n (Φ.aug b)) * _
  rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, mul_one, hΦ.ex₂.1.s₁ n, hΦ.ex₂.1.s₀ n]
  congr 1
  simp only [TensorExtensionRing.aug, TensorExtensionRing.inr]
  erw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul]
  simp
theorem point_X_eq_augmentation_mul (hZo : Z.Ok) (Φ : PowerSeriesCellFamily Z o) (hΦ : Φ.Ok) (a : IxU Rank.r) :
    Φ.pointOnThirdRing (fun _ => MvPolynomial.X a) =
      ((Φ.aug (algebraMap ℤ_[l] (PS E 2) (Φ.ε a)) : OE E) : Ql l) * Z.ζ (fun _ => MvPolynomial.monomial (monomialImages F.v₀ o a) 1) := by
  show Φ.pointOnSecondRing (Φ.ρ₀ _) = _
  rw [familyRingHom_X]
  show Z.ζ (piPolynomialAugmentation _ _ Φ.aug (fun n => Φ.ρw n (MvPolynomial.X a))) = _
  have e : (fun n => Φ.ρw n (MvPolynomial.X a)) = fun n =>
      MvPolynomial.monomial (monomialImages F.v₀ o a) (Φ.𝒳₂.s n (algebraMap ℤ_[l] (PS E 2) (Φ.ε a))) :=
    funext fun n => MvPolynomial.eval₂Hom_X' _ _ _
  rw [e, augMono Φ hΦ, map_mul, hZo.con]

omit [IsDiscreteValuationRing (OE E)] in
theorem aug_eps (Φ : PowerSeriesCellFamily Z o) (hΦ : Φ.Ok) (a : IxU Rank.r) :
    Φ.aug (algebraMap ℤ_[l] (PS E 2) (Φ.ε a)) = algebraMap ℤ_[l] (OE E) (Φ.ε a) := by
  rw [hΦ.aug]
  rfl
omit [IsDiscreteValuationRing (OE E)] in
theorem mono_two (i : ℕ) (hi : i ≤ Rank.r) :
    Z.ζ (fun _ => MvPolynomial.monomial (monomialImages F.v₀ o (.inr ⟨i, by omega⟩ : IxU Rank.r)) 1) =
      Z.ζ (fun _ => MvPolynomial.X (.inr (.inl ((F.v₀, false), ⟨min i Rank.r, by omega⟩)))) *
      Z.ζ (fun _ => MvPolynomial.X (.inr (.inl ((F.v₀, true), 0)))) := by
  rw [← map_mul]
  congr 1
  funext n
  have h0 : (⟨i - Rank.r, by omega⟩ : Fin (Rank.r + 1)) = 0 := Fin.ext (by simp; omega)
  simp only [monomialImages, Pi.mul_apply, h0]
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
end AugmentationMonomialUnit
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace UnitNormExponent

theorem cntLt (i : ℕ) : ∀ m : ℕ, ∑ j ∈ Finset.range m, (if j < i then (1 : ℤ) else 0) = min i m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, cntLt i m]
    split_ifs <;> omega

theorem expo [Rank] {V : Type} (v₀ v : V) (i : ℕ) (hi : i ≤ Rank.r) :
    (∑ j : Fin Rank.r, (exU v₀ (.inr ⟨i, by omega⟩ : IxU Rank.r) v (posB Rank.r false j) -
      exU v₀ (.inr ⟨i, by omega⟩ : IxU Rank.r) v (posB Rank.r true j)) : ℤ) = if v = v₀ then (i : ℤ) else 0 := by
  by_cases h : v = v₀
  · subst h
    have h2 : ∀ j : Fin Rank.r, ¬ (Rank.r + j.val < i) := fun j => by omega
    simp only [exU, posB, true_and, if_true, Bool.false_eq_true, if_false, h2]
    simp only [sub_zero]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < i then (1 : ℤ) else 0), cntLt, min_eq_left hi]
  · simp [exU, h]

theorem eps_norm [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} (Lc : LocalDataAtPrime l (OE E) E) (v₀ : Lc.V) (o : Lc.V → Bool)
    (ho : o v₀ = true) (ε : ℤ_[l]ˣ) (i : ℕ) (hi : i ≤ Rank.r)
    (h : ∃ r : ℕ, ((ε : ℤ_[l]) : ℚ_[l]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
      Algebra.norm ℚ_[l] (Lc.ϖ v : Lc.K v) ^ ((Rank.r : ℤ) * ∑ j, (exU v₀ (.inr ⟨i, by omega⟩ : IxU Rank.r) v (posB Rank.r false j) -
        exU v₀ (.inr ⟨i, by omega⟩ : IxU Rank.r) v (posB Rank.r true j))) = (l : ℚ_[l]) ^ r) :
    ∃ r : ℕ, algebraMap ℚ_[l] (Ql l) ((ε : ℤ_[l]) : ℚ_[l]) *
      (∏ e ∈ Finset.univ.filter (Lc.pl · = v₀), piE Lc e) ^ (Rank.r * i) = (l : Ql l) ^ r := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  simp only [expo v₀ _ i hi] at hr
  rw [Finset.prod_eq_single_of_mem v₀ (by simp [ho]) (fun v _ hv => by simp [hv])] at hr
  simp only [if_true] at hr
  have hn := Lc.nrm v₀ (fun v => (Lc.ϖ v : Lc.K v))
  have key : (∏ e ∈ Finset.univ.filter (Lc.pl · = v₀), piE Lc e) =
      algebraMap ℚ_[l] (Ql l) (Algebra.norm ℚ_[l] (Lc.ϖ v₀ : Lc.K v₀)) := by
    have : algebraMap ℚ_[l] (Ql l) (Algebra.norm ℚ_[l] (Lc.ϖ v₀ : Lc.K v₀)) =
        ((algebraMap ℚ_[l] E (Algebra.norm ℚ_[l] (Lc.ϖ v₀ : Lc.K v₀)) : E) : Ql l) := rfl
    rw [this, hn]
    exact (map_prod (IntermediateField.val E) _ _).symm
  rw [key, ← map_pow, ← map_mul]
  have e2 : ((Rank.r : ℤ) * (i : ℤ)) = ((Rank.r * i : ℕ) : ℤ) := by push_cast; ring
  rw [e2, zpow_natCast] at hr
  rw [hr, map_pow, map_natCast]

theorem abs_pow {l : ℕ} [Fact l.Prime] {E : Cf l} (Lc : LocalDataAtPrime l (OE E) E) (v₀ : Lc.V) (H : Subgroup (PadicHodge.Γ l)) (f : ℕ)
    (T : Finset (PadicHodge.Γ l)) (em : PadicHodge.Γ l → Lc.Emb) (hbij : Set.BijOn em T {e | Lc.pl e = v₀})
    (hD : EmbeddingRepresentatives H f T (fun δ => piE Lc (em δ))) (x : ℚ_[l]) (hx : ‖x‖ = 1) (n r : ℕ)
    (h : algebraMap ℚ_[l] (Ql l) x * (∏ e ∈ Finset.univ.filter (Lc.pl · = v₀), piE Lc e) ^ n = (l : Ql l) ^ r) :
    (l : Ql l) ^ r = ((l : Ql l) ^ f) ^ n := by
  have e1 : (∏ e ∈ Finset.univ.filter (Lc.pl · = v₀), piE Lc e) = ∏ δ ∈ T, piE Lc (em δ) := by
    refine (Finset.prod_nbij em (fun a ha => by simpa using hbij.1 ha) hbij.2.1 ?_ (fun _ _ => rfl)).symm
    intro b hb
    exact hbij.2.2 (by simpa using hb)
  obtain ⟨δ₀, hδ₀, -⟩ := (hD.rep 1).exists
  have hc : T.card ≠ 0 := Finset.card_ne_zero.2 ⟨δ₀, hδ₀⟩
  have hP : ‖(∏ e ∈ Finset.univ.filter (Lc.pl · = v₀), piE Lc e)‖ = ‖(l : Ql l)‖ ^ f := by
    rw [e1, norm_prod, ← pow_left_inj₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity) hc,
      ← Finset.prod_pow, Finset.prod_congr rfl hD.abs, Finset.prod_const]
  have hl : ‖(l : Ql l)‖ = ‖(l : ℚ_[l])‖ := by
    rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap']
  have h2 := congrArg norm h
  rw [norm_mul, norm_algebraMap', hx, one_mul, norm_pow, hP, norm_pow, hl, ← pow_mul] at h2
  have hl0 : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hl1 : ‖(l : ℚ_[l])‖ ≠ 1 := (Padic.norm_p_lt_one (p := l)).ne
  have hr : r = f * n := (pow_right_injective₀ hl0 hl1 h2).symm
  rw [hr, pow_mul]
end UnitNormExponent
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace SwappedWeightLimit

theorem partialSum_weight_succ {N : ℕ} (w : Fin N → ℤ) (i : ℕ) (h : i < N) : PeriodModule.partialWeightSum w (i + 1) = PeriodModule.partialWeightSum w i + w ⟨i, h⟩ := by
  simp only [PeriodModule.partialWeightSum]
  have e : w ⟨i, h⟩ = ∑ x : Fin N, if x = ⟨i, h⟩ then w x else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = ⟨i, h⟩
  · subst hx; simp
  · have : x.val ≠ i := fun e => hx (Fin.ext e)
    by_cases h3 : x.val < i
    · simp [h3, hx, show x.val < i + 1 by omega]
    · simp [h3, hx, show ¬ x.val < i + 1 by omega]

theorem partialSum_unitaryWeight {V Emb : Type} {m : ℕ} (pl : Emb → V) (o : V → Bool) (β : Emb × Bool → Fin m → ℤ) (sh : ℤ) (e : Emb)
    (ho : o (pl e) = true) : ∀ i ≤ m, PeriodModule.partialWeightSum (wtU pl o β sh e) i = PeriodModule.partialWeightSum (β (e, false)) i + sh * i
  | 0, _ => by simp [PeriodModule.partialWeightSum]
  | i + 1, hi => by
    rw [partialSum_weight_succ _ i (by omega), partialSum_weight_succ _ i (by omega), partialSum_unitaryWeight pl o β sh e ho i (by omega)]
    simp only [wtU, dif_pos (show i < m by omega), ho, if_true]
    push_cast; ring

theorem wt_eq {V Emb : Type} {m : ℕ} (pl : Emb → V) (o : V → Bool) (β : Emb × Bool → Fin m → ℤ) (e : Emb)
    (ho : o (pl e) = true) : (fun i : Fin (m + m) => wtU pl o β m e (i.cast (two_mul _).symm) + i.val) =
      Fin.append (fun k => β (e, false) k + m + k.val) fun k => β (e, true) k + k.val := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.append_left]
    simp only [wtU, Fin.val_cast, Fin.val_castAdd, dif_pos k.isLt, ho, if_true]
  · rw [Fin.append_right]
    have hk : (⟨m + k.val - m, by omega⟩ : Fin m) = k := Fin.ext (by simp)
    simp only [wtU, Fin.val_cast, Fin.val_natAdd, dif_neg (show ¬ m + k.val < m by omega), ho, if_true, hk]
    push_cast; ring

theorem lim_congr {p : ℕ} [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (f : ℕ) (T : Finset (PadicHodge.Γ p)) (π : PadicHodge.Γ p → PadicHodge.Qp p)
    (m M : ℕ) {N : ℕ} (ρ : PadicHodge.Γ p → Matrix (Fin N) (Fin N) (PadicHodge.Qp p)) (w w' s : PadicHodge.Γ p → Fin N → ℤ) (A A' : ℕ → PadicHodge.Qp p)
    (hw : w = w') (hA : ∀ i ≤ m, A i = A' i) (h : LimPts H f T π m M ρ w s A) : LimPts H f T π m M ρ w' s A' := by
  subst hw
  obtain ⟨r, k, α, h1, h2, h3, h4⟩ := h
  exact ⟨r, k, α, h1, h2, h3, fun i hi => hA i hi ▸ h4 i hi⟩
end SwappedWeightLimit
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality

namespace UnitProductPowerOfPrime
theorem ofXOne (hX : ZeroExponentActsAsOneStatement.TrivialExponentValueOne) : T.A2CoreOf := by
  intro hZ hU hC hG hT hB hL hMo _ l _ E L _ _ q U _ _ F Z hF hZo 𝒢 M s h𝒢 hD hM
  obtain ⟨o, Φ, hΦ, hLim, hE⟩ := FamilyLimitPointChain.chain hZ hU hC hG hT hB hL l E L q U F Z hF hZo 𝒢 M s h𝒢 hD hM
  refine ⟨hE, ?_⟩
  have hem := h𝒢.loc.2.2
  refine SwappedWeightLimit.lim_congr _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ hLim
  · funext δ
    exact SwappedWeightLimit.wt_eq F.Lc.pl o Z.β (𝒢.em δ) (by rw [hem.pl δ]; exact hΦ.cl)
  · intro i hi
    have hi2 : i < 2 * Rank.r + 1 := by omega
    have hne : ∀ e, F.Lc.pl e = F.v₀ → piE F.Lc e ≠ 0 := by
      intro e hpe h0
      obtain ⟨δ, hδ, hδe⟩ := hem.bij.2.2 (show e ∈ {e | F.Lc.pl e = F.v₀} from hpe)
      rw [← hδe] at h0
      have hc : 𝒢.T.card ≠ 0 := Finset.card_ne_zero.2 ⟨δ, hδ⟩
      have h1 := hE.abs δ hδ
      simp only [h0, norm_zero, zero_pow hc] at h1
      have hl : (0 : ℝ) < ‖(l : PadicHodge.Qp l)‖ ^ 𝒢.f :=
        pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) _
      linarith
    have hprod : ∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ PeriodModule.partialWeightSum (wtU F.Lc.pl o Z.β Rank.r e) i =
        (∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ PeriodModule.partialWeightSum (Z.β (e, false)) i) *
        (∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e) ^ (Rank.r * i) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he => ?_
      have hpe : F.Lc.pl e = F.v₀ := (Finset.mem_filter.1 he).2
      rw [SwappedWeightLimit.partialSum_unitaryWeight _ _ _ _ e (by rw [hpe]; exact hΦ.cl) i hi, zpow_add₀ (hne e hpe), ← zpow_natCast]
      push_cast
      rfl
    obtain ⟨r', hr'⟩ := UnitNormExponent.eps_norm F.Lc F.v₀ o hΦ.cl (Φ.ε (.inr ⟨i, hi2⟩)) i hi (hΦ.eps _)
    have hx : ‖((Φ.ε (.inr ⟨i, hi2⟩) : ℤ_[l]) : ℚ_[l])‖ = 1 :=
      PadicInt.isUnit_iff.1 (Units.isUnit _)
    have hfin := UnitNormExponent.abs_pow F.Lc F.v₀ _ 𝒢.f 𝒢.T 𝒢.em hem.bij hE _ hx _ r' hr'
    have hc : (((algebraMap ℤ_[l] (OE E) (Φ.ε (.inr ⟨i, hi2⟩)) : OE E) : Ql l)) =
        algebraMap ℚ_[l] (Ql l) ((Φ.ε (.inr ⟨i, hi2⟩) : ℤ_[l]) : ℚ_[l]) := rfl
    simp only [normalisedUpEigenvalue, UnitaryHeckeFrame.yU, dif_pos hi2]
    rw [AugmentationMonomialUnit.point_X_eq_augmentation_mul hZo Φ hΦ, AugmentationMonomialUnit.mono_two i hi, hX hMo l E L q U F Z hF hZo, mul_one, AugmentationMonomialUnit.aug_eps Φ hΦ, hc,
      hprod, pow_add, ← hfin, ← hr']
    push_cast
    ring
end UnitProductPowerOfPrime

theorem a2CoreOf_holds : Classicality.T.A2CoreOf := UnitProductPowerOfPrime.ofXOne ZeroExponentActsAsOneProof.xOne_holds
end Classicality

end
end
section

namespace Classicality
theorem pow_near {l : ℕ} [Fact l.Prime] (x : AutomorphyLiftingStatement.Ql l) (N k : ℕ) (h : ‖x ^ N - 1‖ < 1) : ‖x ^ (N * k) - 1‖ < 1 := by
  have h1 : ‖x ^ N‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (x ^ N - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  rw [pow_mul]
  generalize x ^ N = y at *
  induction k with
  | zero => simp
  | succ k ih =>
    have e : y ^ (k + 1) - 1 = y * (y ^ k - 1) + (y - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt ih

theorem resEx_of (h : T.ResFld) : T.ResEx := by
  intro _ l _ L _ _ J₀ N₁ hN
  obtain ⟨N₀, h0, H⟩ := h l L J₀
  refine ⟨N₀ * N₁, Nat.mul_pos h0 hN, Dvd.intro_left _ rfl, ?_⟩
  intro E q U _ Λ 𝒬 X S ix τ τc a b c d e f g z
  obtain ⟨h1, h2⟩ := H _ rfl E q U Λ 𝒬 X S ix τ τc a b c d e f g z
  exact ⟨pow_near _ _ _ h1, pow_near _ _ _ h2⟩
end Classicality
end
