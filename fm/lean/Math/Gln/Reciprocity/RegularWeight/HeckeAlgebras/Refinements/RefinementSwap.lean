import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.SatakeParametersFromU
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.LocalIwahoriSubgroup
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.MatrixGroupComparison
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.IntegralMatrixMonoid
section
open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical
noncomputable section
namespace EichlerShimuraIwahori
set_option maxHeartbeats 1600000 in
theorem refinementSwap_of_adjacentRelabelling (hRA : ChangeOfWeight.T.AdjacentRelabellingPlainFunctor) (hRS : EichlerShimuraIwahori.LocalSettingAtPlace.IwahoriLocalSetting) (hUM : ChangeOfWeight.T.HeckeOperatorMonomial₂) (hAK : ChangeOfWeight.T.AnchoredAnnihilation) :
    ChangeOfWeight.T.AdjacentSwapsPreserveGood := by
  intro _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ LB 𝔇 W s ϖ _ I R _ Pd C hL lam hlam V 𝒦 δ z hN hFr hE hO hStd hK hcl hFin
    hz hG
  have mul : ∀ z0 : 𝔇.Tr l →+* Ql l, Good 𝒦 V (RingHom.ker z0) δ → Pd.IsMultiplicativelyDetermined (fun t => z0 (𝔇.utT l t)) := fun z0 hG0 =>
    HeckeValueMultiplicativity.mulU_of_vanish_on_annihilator W C hUM z0 fun f hf => ValuesFromLevels.val_of_levels 𝔇 l 𝒦 V z0 δ hAK hK hG0 f hf
  have hone : ∀ j (v : 𝒦.K j V), 𝔇.utT l 1 • v = v := fun j v =>
    ValuesFromLevels.utT_one_smul 𝔇 l 𝒦 hAK hK V (fun n a j x => PatchedUnitActsTrivially.heckeOperator_one_smul W.pat (DoubleCosetUniqueness.pt_one W) n a j x) j v
  have hτ : ∀ x, LB.τ x LB.ϖp ≠ 0 := hL.hyp.hτ
  have hza := NormalisedUValueAlgebra.z_alg W z hO hz
  have key : ∀ (v : Pd.V) (a : ℕ), a + 1 < LB.m → ∀ Y : ℕ → Ql l,
      (∀ k, Y k = NormalisedUValueAlgebra.cO O' (NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v k) * z (𝔇.utT l (Pd.tU v k))) → Y 0 = 1 → (∀ k ≤ LB.m, Y k ≠ 0) →
      (∀ e : ℕ, e ≤ 2 → Y (a + 1) ^ 2 ≠ ((l : Ql l) ^ Pd.f v) ^ e * (Y a * Y (a + 2))) →
      ∀ G : Prop, (∀ z' : 𝔇.Tr l →+* Ql l, (∀ f ∈ T.PrimeToPHeckeImage 𝔇 l, z' f = z f) → Good 𝒦 V (RingHom.ker z') δ →
        (∀ v' k, v' ≠ v → k ≤ LB.m → z' (𝔇.utT l (Pd.tU v' k)) = z (𝔇.utT l (Pd.tU v' k))) →
        (∀ k ≤ LB.m, k ≠ a + 1 → NormalisedUValueAlgebra.cO O' (NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v k) * z' (𝔇.utT l (Pd.tU v k)) = Y k) →
        NormalisedUValueAlgebra.cO O' (NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v (a + 1)) * z' (𝔇.utT l (Pd.tU v (a + 1))) =
          Y a * (l : Ql l) ^ Pd.f v * Y (a + 2) / Y (a + 1) → G) → G := by
    intro v a ha Y hYd hY0 hY hgen G hG'
    obtain ⟨K, Gp', _, _, Lc, IwG', ι, expT, Mo, ρ, nv, h1, hf, hq, hdc, hMo, hρ, hnv1, hnvd, hc, hF', hinj, hcls,
      hfin, hdec, hind, hex, hnv, hiw⟩ := hRS l E L q U Λ 𝒬 J hA O' LB 𝔇 W s ϖ I R Pd C hL lam hlam V v hN hFr hE hO hStd
    have hdec' := NonvanishingValueProduct.dec_lift 𝔇 l 𝒦 hAK hK V expT
      (fun t' => ∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup Lc LB.m) hdec
    have eq : (Lc.q : Ql l) = (l : Ql l) ^ Pd.f v := (congrArg (Nat.cast : ℕ → Ql l) hq).trans (Nat.cast_pow _ _)
    have hq0 : (Lc.q : Ql l) ≠ 0 := eq ▸ pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
    have nvk : ∀ k, z (𝔇.alg l (nv (expT (SatakeParameterSwap.ind LB.m k)))) = NormalisedUValueAlgebra.cO O' (NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v k) := fun k => by
      refine (congrArg (fun x => z (𝔇.alg l x)) (hnv _ (UEigenvalueFormula.ind_anti LB.m k))).trans ?_
      exact hza _
    have ik : ∀ k ≤ LB.m, expT (SatakeParameterSwap.ind LB.m k) = Pd.tU v k := hind
    refine (SatakeSwapCore.core hRA 𝔇 l LB.m 𝒦 expT V Mo ρ nv z a ha δ K Gp' Lc IwG' ι
      (fun θ e1 e2 => hRA (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U 𝔇 l LB.m 𝒦 expT V Mo ρ nv z θ 1 ⟨a, by omega⟩ ha δ K Gp' Lc IwG' ι h1
        ⟨Pd.f v, hf, hq⟩ hdc hMo hρ hnv1 hnvd hc hF' hinj hcls hfin hcl hone hFin hdec' hK e1 e2 hG) Y hq0 hY0 hY
      (UEigenvalueFormula.eig_z W C lam z v expT nv _ hq0 (mul z hG) hza hex hnv Y hYd hY0 hY)
      (fun e he => eq ▸ hgen e he)).elim fun z' h => ?_
    refine hG' z' h.1 h.2.1 (fun v' k hv hk => h.2.2.1 _ (hiw v' k hv hk)) (fun k hk hne => ?_) ?_
    · have := h.2.2.2.1 k hk hne
      simp only [nvk] at this
      simp only [ik k hk] at this
      exact this
    · have := h.2.2.2.2
      simp only [nvk] at this
      simp only [ik (a + 1) ha.le, eq] at this
      exact this
  refine ⟨mul z hG, fun u' hSw => ?_⟩
  refine hSw.2.2.2.elim fun v h => h.elim fun i h => ?_
  have hne := hSw.2.2.1
  have hMul' := hSw.2.1
  have hi1 := h.1
  have him := h.2.1
  have hgen := h.2.2.1
  have hrel := h.2.2.2.1
  have jumpPattern_of_ne := h.2.2.2.2
  clear h hSw
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  have P0 : (l : Ql l) ^ Pd.f v ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have N0 : ∀ k, NormalisedUValueAlgebra.cO O' (NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v k) ≠ 0 := fun k => NormalisedUValueAlgebra.cO_ne_zero O'
    (Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hτ x))
  have R0 : NormalisedUValueAlgebra.rho W C lam v ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun x _ => zpow_ne_zero _ (NormalisedUValueAlgebra.cO_ne_zero O' (hτ x))
  have aU := fun u k hk => NormalisedUValueAlgebra.aU_eq_mul_uniformizerWeightProduct W C lam hτ hlam v u k hk
  have Y0 : NormalisedUValueAlgebra.cO O' (NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v 0) * z (𝔇.utT l (Pd.tU v 0)) = 1 := by
    have e1 : z (𝔇.utT l (Pd.tU v 0)) = 1 := (mul z hG).1 v
    have e2 : NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v 0 = 1 := by simp [NormalisedUValueAlgebra.uniformizerWeightProduct]
    simp only [e1, e2, map_one, mul_one]
  refine key v a him (fun k => NormalisedUValueAlgebra.cO O' (NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v k) * z (𝔇.utT l (Pd.tU v k))) (fun _ => rfl) Y0
    (fun k hk => mul_ne_zero (N0 k) (hne v k hk))
    (GenericSatakeTriple.sq_ne_pow_mul_mul_of_normalised _ (NormalisedUValueAlgebra.rho W C lam v) P0 (Pd.aU lam (fun t => z (𝔇.utT l t)) v) _ a
      (fun n hn => aU _ n (by omega)) hgen) _ fun z' h0 hG1 e1 e2 e3 => ⟨z', h0, fun t => ?_, hG1⟩
  have tu : ∀ v' k, k ≤ LB.m → z' (𝔇.utT l (Pd.tU v' k)) = u' (Pd.tU v' k) := by
    intro v' k hk
    by_cases hv : v' = v
    · subst hv
      by_cases hk1 : k = a + 1
      · subst hk1
        refine GenericSatakeTriple.fin_mid _ (NormalisedUValueAlgebra.rho W C lam v') _ _ _
          (fun k => NormalisedUValueAlgebra.cO O' (NormalisedUValueAlgebra.uniformizerWeightProduct W C lam v' k) * z (𝔇.utT l (Pd.tU v' k))) a P0 R0 (N0 _)
          (mul_ne_zero (N0 _) (hne v' _ hk)) ?_ e3
        have := hrel
        simp only [Nat.add_sub_cancel, aU _ (a + 1) hk, aU _ a (by omega), aU _ (a + 1 + 1) (by omega)] at this ⊢
        exact this
      · exact (mul_left_cancel₀ (N0 k) (e2 k hk hk1)).trans (jumpPattern_of_ne v' k hk fun e => hk1 (congrArg Prod.snd e)).symm
    · exact (e1 v' k hv hk).trans (jumpPattern_of_ne v' k hk fun e => hv (congrArg Prod.fst e)).symm
  refine ((mul z' hG1).2 t).trans (Eq.trans ?_ (hMul'.2 t).symm)
  exact Finset.prod_congr rfl fun v' _ => Finset.prod_congr rfl fun i _ =>
    congrArg (· ^ Pd.ex t v' i) (tu v' i (Nat.lt_succ_iff.1 i.isLt))
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace TorusExponentClasses
open ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.SplittingAwayFromPlace EichlerShimuraIwahori.DoubleCosetUniqueness

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)

theorem cls_eq_iff' (d d' : LB.IwahoriTorusMonoid) : LB.cls d' = LB.cls d ↔
    ∃ k ∈ W.LA.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ W.LA.SemilocalIwahoriSubgroup LB.m, (W.D.φ d' : W.LA.G LB.m) = k * W.D.φ d * k' := by
  obtain ⟨j, hj, j', hj', e⟩ := (cls_iff W d (LB.cls d)).1 rfl
  rw [cls_iff W d' (LB.cls d)]
  constructor
  · rintro ⟨k, hk, k', hk', h⟩
    refine ⟨k * j⁻¹, mul_mem hk (inv_mem hj), j'⁻¹ * k', mul_mem (inv_mem hj') hk', ?_⟩
    rw [h, e]; group
  · rintro ⟨k, hk, k', hk', h⟩
    refine ⟨k * j, mul_mem hk hj, j' * k', mul_mem hj' hk', ?_⟩
    rw [h, e]; group

variable {W}
def exponentsAtPlace (v0 : W.LA.V) (e : Fin LB.m → ℕ) : W.LA.V → Fin LB.m → ℤ := fun w i => if w = v0 then (e i : ℤ) else 0

theorem goodE_of_antitone (v0 : W.LA.V) (e : Fin LB.m → ℕ) (he : Antitone e) : IsDominantNonnegExponent (LB := LB) (exponentsAtPlace v0 e) := fun w => by
  by_cases hw : w = v0
  · refine ⟨fun i j hij => ?_, fun i => ?_⟩ <;> simp only [exponentsAtPlace, hw, if_true, Pi.zero_apply]
    · exact_mod_cast he hij
    · exact Int.natCast_nonneg _
  · refine ⟨fun i j hij => ?_, fun i => ?_⟩ <;> simp [exponentsAtPlace, hw]

variable (W)
def dominantTorusPreimage (v0 : W.LA.V) (e : Fin LB.m → ℕ) : LB.IwahoriTorusMonoid :=
  if he : Antitone e then (tor_pre W.D _ (goodE_of_antitone v0 e he)).choose else 1

theorem phi_dominantTorusPreimage (v0 : W.LA.V) (e : Fin LB.m → ℕ) (he : Antitone e) :
    (W.D.φ (dominantTorusPreimage W v0 e) : W.LA.G LB.m) = W.LA.tor (exponentsAtPlace v0 e) := by
  rw [dominantTorusPreimage, dif_pos he]; exact (tor_pre W.D _ (goodE_of_antitone v0 e he)).choose_spec

def dominantTorusClass (v0 : W.LA.V) (e : Fin LB.m → ℕ) : LB.IwahoriDoubleCoset₃ := LB.cls (dominantTorusPreimage W v0 e)

theorem cls_eq_dominantTorusClass_iff (v0 : W.LA.V) (e : Fin LB.m → ℕ) (he : Antitone e) (d : LB.IwahoriTorusMonoid) : LB.cls d = dominantTorusClass W v0 e ↔
    ∃ k ∈ W.LA.SemilocalIwahoriSubgroup LB.m, ∃ k' ∈ W.LA.SemilocalIwahoriSubgroup LB.m, (W.D.φ d : W.LA.G LB.m) = k * W.LA.tor (exponentsAtPlace v0 e) * k' := by
  rw [dominantTorusClass, cls_eq_iff' W, phi_dominantTorusPreimage W v0 e he]

variable {W}
theorem tor_fst (v0 : W.LA.V) (e : Fin LB.m → ℕ) [Fintype (ResRing W.LA v0)] :
    (split W.LA LB.m v0 (W.LA.tor (exponentsAtPlace v0 e))).1 = EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL LB.m (fun j => (localFieldDatum W.LA v0).ϖ ^ e j) := by
  rw [split_fst]; apply Units.ext
  rw [tor_val]
  show _ = Matrix.diagonal _
  congr 1; funext i
  simp [exponentsAtPlace, localFieldDatum]

theorem tor_snd (v0 : W.LA.V) (e : Fin LB.m → ℕ) : (split W.LA LB.m v0 (W.LA.tor (exponentsAtPlace v0 e))).2 = 1 := by
  funext w; apply Units.ext
  rw [split_snd, tor_val]
  simp [exponentsAtPlace, w.2]
end

end TorusExponentClasses
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace DoubleCosetFinitenessUProduct
open DoubleCosetUniqueness DoubleCosetProductUniqueness

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)

include W in
theorem finite_doubleCoset_image_quotient (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) (s : LB.IwahoriDoubleCoset₃) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ g ∈ 𝔇.dc s, (g : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite := by
  have := (hDc (PS E hA) (ArithmeticGroupCohomology.GLq L Rank.r) (W.LA.G LB.m) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ (Classicality.GLLines L Rank.r) U _ W.Pk.𝒟 W.P IntegralDuality.InvariantDownwardFamily.all
    IntegralDuality.InvariantDownwardFamily.emp W.e 𝔇 W.φ W.ε s W.pat (pt_one W)).2.2.2
  refine this.subset fun x hx => ?_
  obtain ⟨G, ⟨δ, h1, h2⟩, h3⟩ := hx
  subst h2 h3
  exact ⟨δ, h1, rfl⟩

include W in
theorem exists_ut_smul_eq_mul_smul (hUM : ChangeOfWeight.T.HeckeOperatorMul) (hLP : ChangeOfWeight.T.LocPEx) (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) (t t' : LB.IwahoriDoubleCoset₃) : ∃ t'' : LB.IwahoriDoubleCoset₃,
    (∀ d d' : LB.IwahoriTorusMonoid, LB.cls d = t → LB.cls d' = t' → LB.cls (d * d') = t'') ∧
    ∀ n (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) j (x : (𝔇.D n a).X j), 𝔇.ut n t'' • x = (𝔇.ut n t * 𝔇.ut n t') • x := by
  obtain ⟨t'', hprod, huniq⟩ := doubleCoset_mul_multiplicity_one W hLP t t'
  obtain ⟨g, hg, hgK⟩ := emb_eq W
  refine ⟨t'', hprod, hUM (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U 𝔇 l (Fact.out) t t' t'' (emb_inj W) ?_
    (fun s _ => finite_doubleCoset_image_quotient W hDc s) ?_ ?_⟩
  · intro k d k' hk hk'
    rw [W.cls] at hk hk' ⊢
    rw [cls_mul_one W _ k' hk', cls_one_mul W d k hk]
  · rintro G ⟨d, hd, rfl⟩ G' ⟨d', hd', rfl⟩
    refine ⟨d * d', ?_, map_mul _ _ _⟩
    rw [W.cls] at hd hd' ⊢
    exact hprod d d' hd hd'
  · rintro G ⟨d₀, hd₀, rfl⟩
    rw [W.cls] at hd₀
    exact uniq_W W g hg hgK t t' d₀ (huniq d₀ hd₀)
end

end DoubleCosetFinitenessUProduct
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriDoubleCosetExponent
open ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.SplittingAwayFromPlace EichlerShimuraIwahori.TorusExponentClasses EichlerShimuraIwahori.DoubleCosetUniqueness

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
  (v0 : W.LA.V) [Fintype (ResRing W.LA v0)] (G : W.LA.G LB.m ≃* 𝔇.Gp) (hg : ∀ d, 𝔇.emb d = G (W.D.φ d))

set_option maxHeartbeats 1000000 in
include hg in
theorem mem_doubleCoset_dominantTorusClass (e : Fin LB.m → ℕ) (he : Antitone e) (g : 𝔇.Gp) :
    (∃ δ', 𝔇.cls δ' = dominantTorusClass W v0 e ∧ 𝔇.emb δ' = g) ↔ ∃ a ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (localFieldDatum W.LA v0) LB.m,
      ∃ b ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (localFieldDatum W.LA v0) LB.m,
      ((G.symm.trans (split W.LA LB.m v0)) g).1 = a * EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL LB.m (fun j => (localFieldDatum W.LA v0).ϖ ^ e j) * b ∧
      ((G.symm.trans (split W.LA LB.m v0)) g).2 ∈ iwahoriAtOtherPlaces W.LA LB.m v0 := by
  simp only [W.cls]
  constructor
  · rintro ⟨δ', h1, rfl⟩
    obtain ⟨k, hk, k', hk', e1⟩ := (cls_eq_dominantTorusClass_iff W v0 e he δ').1 h1
    have hx : (G.symm.trans (split W.LA LB.m v0)) (𝔇.emb δ') =
        split W.LA LB.m v0 (k * W.LA.tor (exponentsAtPlace v0 e) * k') := by
      show split W.LA LB.m v0 (G.symm (𝔇.emb δ')) = _
      rw [hg, MulEquiv.symm_apply_apply, e1]
    rw [hx, map_mul, map_mul]
    rw [mem_iwahori_iff_split W.LA LB.m v0] at hk hk'
    refine ⟨_, hk.1, _, hk'.1, ?_, ?_⟩
    · rw [Prod.fst_mul, Prod.fst_mul, tor_fst]
    · rw [Prod.snd_mul, Prod.snd_mul, tor_snd, mul_one]; exact mul_mem hk.2 hk'.2
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    rw [MulEquiv.trans_apply] at h1 h2
    have hsx : split W.LA LB.m v0 (G.symm g) =
        (a * EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL LB.m (fun j => (localFieldDatum W.LA v0).ϖ ^ e j) * b, (split W.LA LB.m v0 (G.symm g)).2) :=
      Prod.ext h1 rfl
    have hK : (split W.LA LB.m v0).symm (a, (split W.LA LB.m v0 (G.symm g)).2) ∈ W.LA.SemilocalIwahoriSubgroup LB.m := by
      rw [mem_iwahori_iff_split W.LA LB.m v0, MulEquiv.apply_symm_apply]; exact ⟨ha, h2⟩
    have hK' : (split W.LA LB.m v0).symm (b, 1) ∈ W.LA.SemilocalIwahoriSubgroup LB.m := by
      rw [mem_iwahori_iff_split W.LA LB.m v0, MulEquiv.apply_symm_apply]; exact ⟨hb, one_mem _⟩
    have hx : G.symm g = (split W.LA LB.m v0).symm (a, (split W.LA LB.m v0 (G.symm g)).2) *
        W.LA.tor (exponentsAtPlace v0 e) * (split W.LA LB.m v0).symm (b, 1) := by
      apply (split W.LA LB.m v0).injective
      rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      conv_lhs => rw [hsx]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_mul, Prod.fst_mul, tor_fst]
      · rw [Prod.snd_mul, Prod.snd_mul, tor_snd, mul_one, mul_one]
    obtain ⟨κ, -, hκ⟩ := exists_preimage_of_mem_iwahori W.D hK
    obtain ⟨κ', -, hκ'⟩ := exists_preimage_of_mem_iwahori W.D hK'
    refine ⟨κ * dominantTorusPreimage W v0 e * κ', ?_, ?_⟩
    · rw [cls_eq_dominantTorusClass_iff W v0 e he]
      exact ⟨_, hK, _, hK', by rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, hκ, hκ', phi_dominantTorusPreimage W v0 e he]⟩
    · rw [hg, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, hκ, hκ', phi_dominantTorusPreimage W v0 e he, ← hx,
        MulEquiv.apply_symm_apply]

include hg in
theorem split_emb_fst_mem_iwahoriSubgroup (d d' : LB.IwahoriTorusMonoid) (b : W.LA.V → Fin LB.m → ℤ) (hb : ∀ i, b v0 i = 0)
    (hφ : (W.D.φ d : W.LA.G LB.m) = W.LA.tor b) (h : LB.cls d' = LB.cls d) :
    ((G.symm.trans (split W.LA LB.m v0)) (𝔇.emb d')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (localFieldDatum W.LA v0) LB.m := by
  obtain ⟨k, hk, k', hk', e1⟩ := (cls_eq_iff' W d d').1 h
  have hx : (G.symm.trans (split W.LA LB.m v0)) (𝔇.emb d') = split W.LA LB.m v0 (k * W.LA.tor b * k') := by
    show split W.LA LB.m v0 (G.symm (𝔇.emb d')) = _
    rw [hg, MulEquiv.symm_apply_apply, e1, hφ]
  have h1 : (split W.LA LB.m v0 (W.LA.tor b)).1 = 1 := by
    rw [split_fst]; apply Units.ext
    rw [tor_val]
    simp [hb]
  rw [hx, map_mul, map_mul, Prod.fst_mul, Prod.fst_mul, h1, mul_one]
  rw [mem_iwahori_iff_split W.LA LB.m v0] at hk hk'
  exact mul_mem hk.1 hk'.1
end

end IwahoriDoubleCosetExponent
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace TailSumExponent
open ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.SplittingAwayFromPlace EichlerShimuraIwahori.TorusExponentClasses EichlerShimuraIwahori.IwahoriDoubleCosetExponent EichlerShimuraIwahori.DoubleCosetUniqueness

def tailSum {m : ℕ} (f : Fin (m + 1) → ℕ) (n : ℕ) : ℤ := ∑ i : Fin (m + 1), if n < i.val then (f i : ℤ) else 0

theorem tailSum_pred_sub_tailSum {m : ℕ} (f : Fin (m + 1) → ℕ) (k : Fin (m + 1)) (hk : 0 < k.val) :
    tailSum f (k.val - 1) - tailSum f k.val = f k := by
  rw [tailSum, tailSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · have h1 : k.val - 1 < k.val := by omega
    simp [h1]
  · intro i _ hik
    have : i.val ≠ k.val := fun h => hik (Fin.ext h)
    split_ifs with h1 h2 <;> (try simp) <;> omega
  · simp

theorem tailSum_last {m : ℕ} (f : Fin (m + 1) → ℕ) : tailSum f m = 0 :=
  Finset.sum_eq_zero fun i _ => by have := i.isLt; rw [if_neg (by omega)]

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
  (G : W.LA.G LB.m ≃* 𝔇.Gp) (hg : ∀ d, 𝔇.emb d = G (W.D.φ d))
  {R : Type} [CommRing R] {Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃} (C : PlaceComparison W.D Pd)

theorem ex_dominantTorusClass (v : Pd.V) (e : Fin LB.m → ℕ) (he : Antitone e) (v' : Pd.V) (k : Fin (LB.m + 1)) :
    Pd.ex (dominantTorusClass W (C.pv v) e) v' k = if v' = v ∧ 0 < k.val then
      (if h : k.val - 1 < LB.m then e ⟨k.val - 1, h⟩ else 0) - (if h : k.val < LB.m then e ⟨k.val, h⟩ else 0)
      else 0 := by
  obtain ⟨h0, δ, h1, h2⟩ := C.ex (dominantTorusClass W (C.pv v) e)
  obtain ⟨k1, hk1, k2, hk2, h3⟩ := (cls_eq_dominantTorusClass_iff W _ e he δ).1 h1
  rw [h2] at h3
  have hc := tor_uniq W.LA (fun w => (goodE_of_antitone _ e he w).1) hk1 hk2 h3
  set f := Pd.ex (dominantTorusClass W (C.pv v) e) v' with hf
  have key : ∀ a : Fin LB.m, tailSum f a.val = if v' = v then (e a : ℤ) else 0 := fun a => by
    have := congrFun (congrFun hc (C.pv v')) a
    simp only [Equiv.symm_apply_apply, exponentsAtPlace, C.pv.injective.eq_iff] at this
    rw [tailSum, ← this]
  by_cases k0 : k.val = 0
  · have : k = 0 := Fin.ext k0
    subst this
    simp only [hf, h0]; simp
  have hk1 : k.val - 1 < LB.m := by have := k.isLt; omega
  have A := key ⟨k.val - 1, hk1⟩
  have hs := tailSum_pred_sub_tailSum f k (by omega)
  rw [A] at hs
  have hmono : k.val < LB.m → ∀ h : k.val < LB.m, e ⟨k.val, h⟩ ≤ e ⟨k.val - 1, hk1⟩ := fun _ h =>
    he (show (⟨k.val - 1, hk1⟩ : Fin LB.m) ≤ ⟨k.val, h⟩ from Fin.mk_le_mk.2 (by omega))
  rw [dif_pos hk1]
  by_cases hkm : k.val < LB.m
  · have B := key ⟨k.val, hkm⟩
    rw [B] at hs
    rw [dif_pos hkm]
    have := hmono hkm hkm
    by_cases hv : v' = v
    · rw [if_pos ⟨hv, by omega⟩]; simp only [hv, if_true] at hs; omega
    · rw [if_neg (fun h => hv h.1)]; simp only [hv, if_false] at hs; omega
  · have hkm' : k.val = LB.m := by have := k.isLt; omega
    have hz : tailSum f k.val = 0 := by rw [hkm']; exact tailSum_last f
    rw [hz] at hs
    rw [dif_neg hkm]
    by_cases hv : v' = v
    · rw [if_pos ⟨hv, by omega⟩]; simp only [hv, if_true] at hs; omega
    · rw [if_neg (fun h => hv h.1)]; simp only [hv, if_false] at hs; omega

omit [Rank] in
theorem ind_anti (k : ℕ) : Antitone fun j : Fin LB.m => if j.val < k then 1 else 0 := fun i j hij => by
  have : i.val ≤ j.val := hij
  simp only
  split_ifs <;> omega

theorem dominantTorusClass_indicator_eq_tU (v : Pd.V) (k : ℕ) (hk : k ≤ LB.m) :
    dominantTorusClass W (C.pv v) (fun j : Fin LB.m => if j.val < k then 1 else 0) = Pd.tU v k := by
  obtain ⟨δ, h1, h2⟩ := C.tU v k hk
  rw [h1, dominantTorusClass]
  congr 1
  refine phi_inj W.D ?_
  show (W.D.φ (dominantTorusPreimage W (C.pv v) _) : W.LA.G LB.m) = W.D.φ δ
  rw [phi_dominantTorusPreimage W _ _ (ind_anti k), h2]
  congr 1; funext w a
  by_cases hw : w = C.pv v <;> by_cases ha : a.val < k <;> simp [exponentsAtPlace, hw, ha]

include hg in
theorem tU_mem_iwahoriSubgroup (v v' : Pd.V) [Fintype (ResRing W.LA (C.pv v))] (hv : v' ≠ v) (k : ℕ) (hk : k ≤ LB.m) (δ' : LB.IwahoriTorusMonoid)
    (h : 𝔇.cls δ' = Pd.tU v' k) :
    ((G.symm.trans (split W.LA LB.m (C.pv v))) (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (localFieldDatum W.LA (C.pv v)) LB.m := by
  obtain ⟨δ, h1, h2⟩ := C.tU v' k hk
  rw [W.cls, h1] at h
  refine split_emb_fst_mem_iwahoriSubgroup W (C.pv v) G hg δ δ' _ (fun i => ?_) h2 h
  have : C.pv v ≠ C.pv v' := fun e => hv (C.pv.injective e).symm
  simp [this]
end

end TailSumExponent
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeOperatorSplitting
open ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.SplittingAwayFromPlace EichlerShimuraIwahori.TorusExponentClasses EichlerShimuraIwahori.IwahoriDoubleCosetExponent EichlerShimuraIwahori.DoubleCosetUniqueness

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
  (v0 : W.LA.V) [Fintype (ResRing W.LA v0)] (G : W.LA.G LB.m ≃* 𝔇.Gp) (hg : ∀ d, 𝔇.emb d = G (W.D.φ d))

set_option maxHeartbeats 1000000 in
include hg in
theorem ut_factor_mem_iwahoriSubgroup (hUM : ChangeOfWeight.T.HeckeOperatorMul) (hLP : ChangeOfWeight.T.LocPEx) (hDc : ChangeOfWeight.T.DoubleCosetHypotheses) (t : LB.IwahoriDoubleCoset₃) :
    ∃ e, Antitone e ∧ ∃ t', (∀ n (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) j (x : (𝔇.D n a).X j),
      𝔇.ut n t • x = (𝔇.ut n (dominantTorusClass W v0 e) * 𝔇.ut n t') • x) ∧
      ∀ δ', 𝔇.cls δ' = t' → ((G.symm.trans (split W.LA LB.m v0)) (𝔇.emb δ')).1 ∈
        EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (localFieldDatum W.LA v0) LB.m := by
  have ha := goodE_expo W.D t
  let e : Fin LB.m → ℕ := fun i => (expo W.D t v0 i).toNat
  have he : Antitone e := fun i j hij => Int.toNat_le_toNat ((ha v0).1 hij)
  let b : W.LA.V → Fin LB.m → ℤ := fun w i => if w = v0 then 0 else expo W.D t w i
  have hb : IsDominantNonnegExponent (LB := LB) b := fun w => by
    by_cases hw : w = v0
    · exact ⟨fun i j _ => by simp [b, hw], fun i => by simp [b, hw]⟩
    · exact ⟨fun i j hij => by simpa [b, hw] using (ha w).1 hij, fun i => by simpa [b, hw] using (ha w).2 i⟩
  obtain ⟨db, hdb⟩ := tor_pre W.D b hb
  obtain ⟨t'', hprod, hmul⟩ := DoubleCosetFinitenessUProduct.exists_ut_smul_eq_mul_smul W hUM hLP hDc (dominantTorusClass W v0 e) (LB.cls db)
  have hab : exponentsAtPlace v0 e + b = expo W.D t := by
    funext w i
    by_cases hw : w = v0
    · subst hw
      simp [exponentsAtPlace, b, e, Int.toNat_of_nonneg ((ha _).2 i)]
    · simp [exponentsAtPlace, b, hw]
  have ht : t'' = t := by
    rw [← hprod (dominantTorusPreimage W v0 e) db rfl rfl]
    obtain ⟨k, hk, k', hk', h⟩ := exists_eq_iwahori_mul_tor_expo_mul W.D t
    have h2 : LB.cls (dominantTorusPreimage W v0 e * db) = LB.cls (Quot.out t) := by
      rw [cls_eq_iff' W]
      refine ⟨k⁻¹, inv_mem hk, k'⁻¹, inv_mem hk', ?_⟩
      rw [map_mul, Submonoid.coe_mul, phi_dominantTorusPreimage W v0 e he, hdb, tor_mul, hab, h]; group
    rw [h2]; exact Quot.out_eq t
  refine ⟨e, he, LB.cls db, fun n a' j x => by rw [← ht]; exact hmul n a' j x, fun δ' h => ?_⟩
  rw [W.cls] at h
  exact split_emb_fst_mem_iwahoriSubgroup W v0 G hg db δ' b (fun i => by simp [b]) hdb h
end

end HeckeOperatorSplitting
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace LocalMonoidAction
open ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.SplittingAwayFromPlace EichlerShimuraIwahori.TorusExponentClasses EichlerShimuraIwahori.IntegralMatrixEmbedding EichlerShimuraIwahori.CentralScalarSplitting EichlerShimuraIwahori.DoubleCosetUniqueness

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
  (G : W.LA.G LB.m ≃* 𝔇.Gp) [Algebra O' (PS E hA)]
  (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (V' : ProfiniteCoefficientModule (PS E hA) LB.UniformiserPowerDetMonoid) (ev : V.X ≃ₗ[PS E hA] V'.X) (nvS : LB.IwahoriTorusMonoid → O')

def rhoAct : IntegralMatrixMonoid W.D G →* Module.End (PS E hA) V.X where
  toFun g := ev.symm.toLinearMap ∘ₗ V'.act (integralMatrixPreimage W.D G g) ∘ₗ ev.toLinearMap
  map_one' := by
    have h1 : integralMatrixPreimage W.D G 1 = 1 := pre_eq W.D G 1 1 (map_one _)
    apply LinearMap.ext; intro x
    simp [h1]
  map_mul' g h := by
    have h1 : integralMatrixPreimage W.D G (g * h) = integralMatrixPreimage W.D G g * integralMatrixPreimage W.D G h :=
      pre_eq W.D G _ _ (by rw [map_mul, integralMatrixHom_integralMatrixPreimage, integralMatrixHom_integralMatrixPreimage]; rfl)
    apply LinearMap.ext; intro x
    simp [h1]

omit [Algebra O' (PS E hA)] in
theorem rho_apply (g : IntegralMatrixMonoid W.D G) (x : V.X) : rhoAct W G V V' ev g x = ev.symm (V'.act (integralMatrixPreimage W.D G g) (ev x)) := rfl

def classNormaliser : LB.IwahoriDoubleCoset₃ → PS E hA := fun t => algebraMap O' (PS E hA) (nvS (Quot.out t))

variable {nvS}
include W in
theorem nvS_eq_of_cls_eq (hinv : ∀ k δ k' : LB.IwahoriTorusMonoid, (k : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → (k' : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → nvS (k * δ * k') = nvS δ)
    (δ δ' : LB.IwahoriTorusMonoid) (h : LB.cls δ = LB.cls δ') : nvS δ = nvS δ' := by
  obtain ⟨k, hk, k', hk', e⟩ := (cls_eq_iff' W δ' δ).1 h
  obtain ⟨κ, hκ, eκ⟩ := exists_preimage_of_mem_iwahori W.D hk
  obtain ⟨κ', hκ', eκ'⟩ := exists_preimage_of_mem_iwahori W.D hk'
  have : δ = κ * δ' * κ' := phi_inj W.D (by
    show (W.D.φ δ : W.LA.G LB.m) = W.D.φ (κ * δ' * κ')
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, eκ, eκ', e])
  rw [this, hinv κ δ' κ' hκ hκ']

include W in
include W in
theorem classNormaliser_cls (hinv : ∀ k δ k' : LB.IwahoriTorusMonoid, (k : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → (k' : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → nvS (k * δ * k') = nvS δ)
    (δ : LB.IwahoriTorusMonoid) : classNormaliser (hA := hA) nvS (LB.cls δ) = algebraMap O' (PS E hA) (nvS δ) := by
  unfold classNormaliser; congr 1
  exact nvS_eq_of_cls_eq W hinv _ _ (Quot.out_eq _)

include W in
theorem classNormaliser_one (hinv : ∀ k δ k' : LB.IwahoriTorusMonoid, (k : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → (k' : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → nvS (k * δ * k') = nvS δ)
    (h1 : nvS 1 = 1) : classNormaliser (hA := hA) nvS 1 = 1 := by
  have := classNormaliser_cls W hinv 1
  rw [h1, map_one] at this
  exact this

theorem classNormaliser_dvd_pow (hp : ∀ δ, ∃ N : ℕ, nvS δ ∣ ((l : ℕ) : O') ^ N) (t : LB.IwahoriDoubleCoset₃) :
    ∃ N : ℕ, classNormaliser (hA := hA) nvS t ∣ (l : PS E hA) ^ N := by
  obtain ⟨N, hN⟩ := hp (Quot.out t)
  refine ⟨N, ?_⟩
  have := map_dvd (algebraMap O' (PS E hA)) hN
  rwa [map_pow, map_natCast] at this

set_option maxHeartbeats 1000000 in
theorem rho_emb (hg : ∀ d, 𝔇.emb d = G (W.D.φ d)) (hMi : ∀ δ : LB.IwahoriTorusMonoid, (δ : LB.IntegralMatrix₂) ∈ LB.UniformiserPowerDetMonoid)
    (hact : ∀ (δ : LB.IwahoriTorusMonoid) (h : (δ : LB.IntegralMatrix₂) ∈ LB.UniformiserPowerDetMonoid) x,
      V'.act ⟨δ.1, h⟩ (ev x) = algebraMap O' (PS E hA) (nvS δ) • ev (V.act δ x))
    (hinv : ∀ k δ k' : LB.IwahoriTorusMonoid, (k : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → (k' : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → nvS (k * δ * k') = nvS δ)
    (δ' : LB.IwahoriTorusMonoid) : ∃ h : 𝔇.emb δ' ∈ IntegralMatrixMonoid W.D G,
      rhoAct W G V V' ev ⟨_, h⟩ = classNormaliser (hA := hA) nvS (𝔇.cls δ') • V.act δ' := by
  have e1 : integralMatrixHom₂ W.D G ⟨δ'.1, hMi δ'⟩ = 𝔇.emb δ' := by rw [integralMatrixHom_eq_phi, hg]
  refine ⟨⟨_, e1⟩, ?_⟩
  have hp : integralMatrixPreimage W.D G ⟨_, ⟨_, e1⟩⟩ = ⟨δ'.1, hMi δ'⟩ := pre_eq W.D G _ _ e1
  apply LinearMap.ext; intro x
  rw [rho_apply, hp, hact, map_smul, LinearEquiv.symm_apply_apply, W.cls, classNormaliser_cls W hinv, LinearMap.smul_apply]

theorem rho_F (hF : ∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) (g : IntegralMatrixMonoid W.D G) (k : ℕ) (x : V.X) (hx : x ∈ V.F k) :
    rhoAct W G V V' ev g x ∈ V.F k := by
  rw [rho_apply, ← hF, LinearEquiv.apply_symm_apply]
  exact V'.stab k _ _ ((hF k x).2 hx)

set_option maxHeartbeats 1000000 in
theorem rho_sc (v0 : W.LA.V) [Fintype (ResRing W.LA v0)]
    (hsc : ∀ (z : LB.Op) (h : Matrix.diagonal (fun _ => z) ∈ LB.UniformiserPowerDetMonoid), ∃ (c : O') (N : ℕ),
      c ∣ ((l : ℕ) : O') ^ N ∧ ∀ x, V'.act ⟨_, h⟩ x = algebraMap O' (PS E hA) c • x) :
    ∃ (c : PS E hA) (N : ℕ), c ∣ (l : PS E hA) ^ N ∧ ∀ g : IntegralMatrixMonoid W.D G,
      (G.symm.trans (split W.LA LB.m v0)) g = (EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL LB.m (fun _ => (localFieldDatum W.LA v0).ϖ), 1) →
      ∀ x, rhoAct W G V V' ev g x = c • x := by
  obtain ⟨c, N, hc, hact⟩ := hsc _ (diagonal_zScal_mem W.D v0)
  refine ⟨algebraMap O' (PS E hA) c, N, ?_, fun g hg x => ?_⟩
  · have := map_dvd (algebraMap O' (PS E hA)) hc
    rwa [map_pow, map_natCast] at this
  have hp : integralMatrixPreimage W.D G g = ⟨_, diagonal_zScal_mem W.D v0⟩ := by
    refine pre_eq W.D G g _ ?_
    show G (psiL W.D ⟨_, diagonal_zScal_mem W.D v0⟩) = g
    rw [MulEquiv.trans_apply, ← split_psiL_centralScalar W.D v0] at hg
    rw [← (split W.LA LB.m v0).injective hg, MulEquiv.apply_symm_apply]
  rw [rho_apply, hp, hact, map_smul, LinearEquiv.symm_apply_apply]
end

end LocalMonoidAction
end EichlerShimuraIwahori
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace EichlerShimuraIwahori
namespace NormaliserOfExponent
open ChangeOfWeight.LocalMatrixDictionary EichlerShimuraIwahori.LocalResidueIwahori EichlerShimuraIwahori.TorusExponentClasses EichlerShimuraIwahori.LocalMonoidAction

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
  [Algebra O' (PS E hA)] {nvS : LB.IwahoriTorusMonoid → O'}

theorem classNormaliser_dominantTorusClass (lam : LB.Emb → Fin LB.m → ℤ)
    (hinv : ∀ k δ k' : LB.IwahoriTorusMonoid, (k : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → (k' : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ → nvS (k * δ * k') = nvS δ)
    (hdiag : ∀ (δ : LB.IwahoriTorusMonoid) (d : Fin LB.m → LB.Op) (k : LB.Emb → Fin LB.m → ℕ), (δ : LB.IntegralMatrix₂) = Matrix.diagonal d →
      (∀ e i, ∃ u : O'ˣ, LB.τ e (d i) = u * LB.τ e LB.ϖp ^ k e i) →
      nvS δ = ∏ e, ∏ i, LB.τ e LB.ϖp ^ ((lam e i.rev - ChangeOfWeight.MinorMonomialLattice.wDet (lam e)).toNat * k e i))
    (v0 : W.LA.V) (e : Fin LB.m → ℕ) (he : Antitone e) :
    classNormaliser (hA := hA) nvS (dominantTorusClass W v0 e) = algebraMap O' (PS E hA) (∏ x : LB.Emb, ∏ i : Fin LB.m,
      LB.τ x LB.ϖp ^ ((lam x i.rev - ChangeOfWeight.MinorMonomialLattice.wDet (lam x)).toNat * (if W.LA.pl (W.D.em x) = v0 then e i else 0))) := by
  rw [dominantTorusClass, classNormaliser_cls W hinv]
  congr 1
  apply hdiag (dominantTorusPreimage W v0 e) (fun i => uniformizerPowVec W.D (fun w => if w = v0 then e i else 0))
    (fun x i => if W.LA.pl (W.D.em x) = v0 then e i else 0)
  · apply mat_inj W.D; intro w
    rw [← phi_val, phi_dominantTorusPreimage W v0 e he, tor_val, Matrix.diagonal_map (map_zero _)]
    congr 1; funext i
    rw [placeComponentMap_uniformizerPowVec]
    by_cases hw : w = v0
    · simp [exponentsAtPlace, hw]
    · simp [exponentsAtPlace, hw]
  · intro x i
    refine ⟨1, Subtype.ext ?_⟩
    rw [Units.val_one, one_mul, SubmonoidClass.coe_pow, W.D.τ_eq, W.D.τ_eq, ← psi_apply, ← psi_apply, placeComponentMap_uniformizerPowVec, psi_ϖ,
      map_pow]
end

end NormaliserOfExponent
end EichlerShimuraIwahori
end
end
