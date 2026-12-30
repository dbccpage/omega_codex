import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
section

open scoped Matrix
open PadicHodge

namespace EichlerShimuraIwahori
namespace CharacterHodgeTateInvariance
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem hodgeTateSpace_eq_of_sameEmbedding₂ {H : Subgroup (Γ p)} {ρ : LRep p n} {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') (i : ℤ) :
    HodgeTateSpace H ρ δ i = HodgeTateSpace H ρ δ' i := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun a ha l => by rw [← h a ha]; exact h2 a ha l⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun a ha l => by rw [h a ha]; exact h2 a ha l⟩

theorem hasHT_of_sameK {H : Subgroup (Γ p)} {ρ : LRep p n} {δ δ' : Γ p} {M : Multiset ℤ} (h : Classicality.SameFixedFieldEmbedding H δ δ')
    (hM : HasHT H ρ δ M) : HasHT H ρ δ' M := fun i => by rw [hM i, hodgeTateSpace_eq_of_sameEmbedding₂ h]

theorem sameEmbedding_mul_of_mem₂ {H : Subgroup (Γ p)} (δ : Γ p) {s : Γ p} (hs : s ∈ H) : Classicality.SameFixedFieldEmbedding H δ (δ * s) := fun a ha => by
  change δ a = δ (s a); rw [ha s hs]

theorem sameEmbedding_mono₂ {H H' : Subgroup (Γ p)} (hl : H' ≤ H) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H' δ δ') : Classicality.SameFixedFieldEmbedding H δ δ' :=
  fun a ha => h a fun g hg => ha g (hl hg)

theorem deRhamBasis_weight_of_hasHT (hL : SemistableCompatibility.T.SemistableRepLaws p) {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hc : Crys H (SemistableCompatibility.ch1 ψ)) {δ : Γ p} {w : ℤ}
    (hw : HasHT H (SemistableCompatibility.ch1 ψ) δ {w}) : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ) δ ![w] := by
  obtain ⟨v, hv⟩ := PhiModuleTheory.T.DeRhamEigenbasisOfInvariant.exists_dBs_of_deR (hL.dR 1 H _ (hL.cris 1 H _ hc)) δ
  have h1 := (PhiModuleTheory.T.HodgeTateReduction.hodgeTateBasis_of_deRhamBasis hv).has hc.1
  have h2 := PadicHodge.W.hasHodgeTateWeights_unique h1 hw
  have hv0 : v 0 = w := by simpa using h2
  have : v = ![w] := funext fun i => by fin_cases i; simpa using hv0
  rwa [this] at hv

theorem exists_crystallineChar_of_chr (hC : SemistableCompatibility.T.CrystallineCharacterLaws₂ p) (hL : SemistableCompatibility.T.SemistableRepLaws p) {n₀ : ℕ} {H : Subgroup (Γ p)}
    {χ : Fin n₀ → Γ p → (Qp p)ˣ} {a : Γ p → Fin n₀ → ℤ} (h : PhiModuleTheory.P.Chr H χ a) (x : Fin n₀) :
    ∃ b, SemistableCompatibility.IsIntegralCrystallineCharacter H (χ x) b fun δ => a δ x := by
  obtain ⟨hc, hht⟩ := h x
  obtain ⟨b, hb, hf⟩ := hC.frob H (χ x) hc
  exact ⟨b, hc, EichlerShimuraIwahori.RankOneSlopeNorm.integralLocal_rankOne hc.1, hb, fun δ => deRhamBasis_weight_of_hasHT hL hc (hht δ), hf⟩

theorem wt_same {n₀ : ℕ} {H : Subgroup (Γ p)} {χ : Fin n₀ → Γ p → (Qp p)ˣ} {a : Γ p → Fin n₀ → ℤ}
    (h : PhiModuleTheory.P.Chr H χ a) {δ δ' : Γ p} (hs : Classicality.SameFixedFieldEmbedding H δ δ') : a δ = a δ' := funext fun x => by
  have h1 := hasHT_of_sameK hs ((h x).2 δ)
  have h2 := PadicHodge.W.hasHodgeTateWeights_unique h1 ((h x).2 δ')
  simpa using h2

end
end CharacterHodgeTateInvariance
end EichlerShimuraIwahori
end
section

open PadicHodge

namespace EichlerShimuraIwahori
namespace GenericUnitsExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem avoid (S : Set (Qp p)) (hS : S.Countable) : ∃ v : Qp p, ‖v‖ = 1 ∧ v ∉ S := by
  have hT : ((fun x : ℚ_[p] => (algebraMap ℚ_[p] (Qp p) x)) ⁻¹' S).Countable :=
    hS.preimage (algebraMap ℚ_[p] (Qp p)).injective
  have hd := hT.dense_compl ℚ_[p]
  obtain ⟨x, hx1, hx2⟩ := hd.inter_open_nonempty (Metric.ball (1 : ℚ_[p]) 1) Metric.isOpen_ball
    ⟨1, Metric.mem_ball_self one_pos⟩
  have hn : ‖x‖ = 1 := by
    have h1 : ‖x - 1‖ < ‖(1 : ℚ_[p])‖ := by rw [norm_one]; simpa [dist_eq_norm] using hx1
    rw [Padic.norm_eq_of_norm_sub_lt_right h1, norm_one]
  refine ⟨algebraMap ℚ_[p] (Qp p) x, ?_, hx2⟩
  rw [← hn]; exact PadicAlgCl.norm_extends p x

theorem roots_countable (M : Set (Qp p)) (hM : M.Countable) :
    {v : Qp p | ∃ n : ℕ, 0 < n ∧ (v ^ n ∈ M ∨ (v ^ n)⁻¹ ∈ M)}.Countable := by
  classical
  set M' : Set (Qp p) := M ∪ (fun x => x⁻¹) '' M
  have hM' : M'.Countable := hM.union (hM.image _)
  refine Set.Countable.mono (s₂ := ⋃ n : ℕ, ⋃ m ∈ M',
      (((Polynomial.X ^ (n + 1) - Polynomial.C m : Polynomial (Qp p)).roots.toFinset : Finset (Qp p)) : Set (Qp p)))
    ?_ (Set.countable_iUnion fun n => hM'.biUnion fun m _ => Finset.countable_toSet _)
  rintro v ⟨n, hn, h⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm : v ^ (k + 1) ∈ M' := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(v ^ (k + 1))⁻¹, h, inv_inv _⟩
  simp only [Set.mem_iUnion]
  refine ⟨k, v ^ (k + 1), hm, ?_⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero k.succ_pos _)]
  simp

section gen
variable {n₀ K : ℕ} (c : Fin K → Fin n₀ → Qp p) (β : ℕ → Qp p)

def FrobeniusRelationsTrivialUpTo (r : ℕ) (u : Fin n₀ → Qp p) : Prop := ∀ (s : Fin K) (e : Fin n₀ → ℤ) (e' : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k →
  (∀ x : Fin n₀, r ≤ x.val → e x = 0) →
  (∏ x, (c s x * u x) ^ (e x * k)) * (∏ i ∈ e'.support, β i ^ (e' i * k)) = (p : Qp p) ^ j → e = 0 ∧ e' = 0

theorem frobeniusRelationsTrivialUpTo_zero (hβ : SemistableCompatibility.BlockEigenvaluesIndependent β) (u : Fin n₀ → Qp p) : FrobeniusRelationsTrivialUpTo c β 0 u := by
  intro s e e' k j hk he h
  have he0 : e = 0 := funext fun x => he x (Nat.zero_le _)
  subst he0
  simp only [Pi.zero_apply, zero_mul, zpow_zero, Finset.prod_const_one, one_mul] at h
  exact ⟨rfl, hβ e' k j hk h⟩

theorem prod_split (x₀ : Fin n₀) (F G : Fin n₀ → Qp p) (a : Qp p) (h : ∀ x, F x = (if x = x₀ then a else 1) * G x) :
    ∏ x, F x = a * ∏ x, G x := by
  rw [Finset.prod_congr rfl fun x _ => h x, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp

theorem exists_frobeniusRelationsTrivialUpTo_succ (r : ℕ) (hr : r < n₀) (u : Fin n₀ → Qp p) (hu : FrobeniusRelationsTrivialUpTo c β r u) :
    ∃ v : Qp p, ‖v‖ = 1 ∧ FrobeniusRelationsTrivialUpTo c β (r + 1) (Function.update u ⟨r, hr⟩ v) := by
  classical
  set x₀ : Fin n₀ := ⟨r, hr⟩
  let Q : Fin K → (Fin n₀ → ℤ) → ℕ → Qp p := fun s e k =>
    ∏ x, if x = x₀ then c s x₀ ^ (e x₀ * k) else (c s x * u x) ^ (e x * k)
  let Φ : Fin K × (Fin n₀ → ℤ) × (ℕ →₀ ℤ) × ℕ × ℤ → Qp p := fun z =>
    (p : Qp p) ^ z.2.2.2.2 / (Q z.1 z.2.1 z.2.2.2.1 * ∏ i ∈ z.2.2.1.support, β i ^ (z.2.2.1 i * z.2.2.2.1))
  obtain ⟨v, hv, hvb⟩ := avoid _ (roots_countable (Set.range Φ) (Set.countable_range Φ))
  refine ⟨v, hv, fun s e e' k j hk he h => ?_⟩
  have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; exact zero_ne_one hv
  by_cases ht : e x₀ = 0
  · refine hu s e e' k j hk (fun x hx => ?_) ?_
    · by_cases hx0 : x = x₀
      · rw [hx0]; exact ht
      · exact he x (by
          have : x.val ≠ r := fun h' => hx0 (Fin.ext h')
          omega)
    · rw [← h]; congr 1
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx0 : x = x₀
      · subst hx0; simp [ht]
      · rw [Function.update_of_ne hx0]
  · exfalso
    apply hvb
    have hsplit : ∏ x, (c s x * Function.update u x₀ v x) ^ (e x * k) = v ^ (e x₀ * k) * Q s e k := by
      refine prod_split x₀ _ _ _ fun x => ?_
      by_cases hx0 : x = x₀
      · subst hx0; simp [mul_zpow, mul_comm]
      · simp [hx0]
    rw [hsplit, mul_assoc] at h
    have hQB : Q s e k * ∏ i ∈ e'.support, β i ^ (e' i * k) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h; exact (zpow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) h.symm
    have hm : v ^ (e x₀ * k) = Φ (s, e, e', k, j) := by
      simp only [Φ]; rw [← h, mul_div_assoc, div_self hQB, mul_one]
    have hkz : (e x₀ * (k : ℤ)) ≠ 0 := mul_ne_zero ht (by exact_mod_cast hk.ne')
    rcases lt_or_gt_of_ne hkz with hneg | hpos
    · refine ⟨(-(e x₀ * k)).toNat, by omega, Or.inr ⟨(s, e, e', k, j), ?_⟩⟩
      rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    · refine ⟨(e x₀ * k).toNat, by omega, Or.inl ⟨(s, e, e', k, j), ?_⟩⟩
      rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

theorem gen_units (hβ : SemistableCompatibility.BlockEigenvaluesIndependent β) :
    ∃ u : Fin n₀ → Qp p, (∀ x, ‖u x‖ = 1) ∧ ∀ s, SemistableCompatibility.IsGenericFrobeniusValues (fun x => c s x * u x) β := by
  suffices H : ∀ r ≤ n₀, ∃ u : Fin n₀ → Qp p, (∀ x, ‖u x‖ = 1) ∧ FrobeniusRelationsTrivialUpTo c β r u by
    obtain ⟨u, h1, h2⟩ := H n₀ le_rfl
    exact ⟨u, h1, fun s e e' k j hk h => h2 s e e' k j hk (fun x hx => absurd x.2 (by omega)) h⟩
  intro r hr
  induction r with
  | zero => exact ⟨fun _ => 1, fun _ => norm_one, frobeniusRelationsTrivialUpTo_zero c β hβ _⟩
  | succ r ih =>
    obtain ⟨u, h1, h2⟩ := ih (by omega)
    obtain ⟨v, hv, hg⟩ := exists_frobeniusRelationsTrivialUpTo_succ c β r (by omega) u h2
    refine ⟨_, fun x => ?_, hg⟩
    by_cases hx : x = ⟨r, by omega⟩
    · subst hx; simpa using hv
    · rw [Function.update_of_ne hx]; exact h1 x

end gen

end
end GenericUnitsExistence
end EichlerShimuraIwahori
end
section

namespace EichlerShimuraIwahori
namespace SeparatedOrderedWeights
open PairOrderRank
variable {n₀ m : ℕ}

def WeightsSeparated (m G : ℕ) (u : Fin n₀ → ℤ) : Prop := m = 1 ∨ ∃ S, ClAt u m G S

def pv (u : Fin n₀ → ℤ) (G : ℕ) (t : Fin (n₀ * m)) : ℤ :=
  u (finProdFinEquiv.symm t).1 + ((finProdFinEquiv.symm t).2.val * G : ℕ)

def weightSortingEquiv (u : Fin n₀ → ℤ) (G : ℕ) : Fin (n₀ * m) ≃ Fin n₀ × Fin m :=
  (Tuple.sort (pv (m := m) u G)).trans finProdFinEquiv.symm

theorem pair_ne {u : Fin n₀ → ℤ} {G : ℕ} (hu : Function.Injective u) (hs : WeightsSeparated m G u) {x y : Fin n₀} {j j' : Fin m}
    (h : u x + ((j.val * G : ℕ) : ℤ) = u y + ((j'.val * G : ℕ) : ℤ)) : x = y ∧ j = j' := by
  rcases hs with rfl | ⟨S, hS⟩
  · have hj : j = j' := Subsingleton.elim _ _
    subst hj; exact ⟨hu (by omega), rfl⟩
  · have h1 := pair_lt hS x y j.val j'.val j.2 j'.2
    have h2 := pair_lt hS y x j'.val j.val j'.2 j.2
    push_cast at h h1 h2
    have n1 : ¬ (u x + j.val * G < u y + j'.val * G) := by omega
    have n2 : ¬ (u y + j'.val * G < u x + j.val * G) := by omega
    rw [h1] at n1; rw [h2] at n2
    push Not at n1 n2
    by_cases hxy : x ∈ S ↔ y ∈ S
    · obtain ⟨a1, a2⟩ := n1.1 hxy
      obtain ⟨b1, b2⟩ := n2.1 hxy.symm
      have hjj : j.val = j'.val := by omega
      have hu' : u x = u y := by have := a2 hjj; have := b2 hjj.symm; omega
      exact ⟨hu hu', Fin.ext hjj⟩
    · exfalso
      by_cases hx : x ∈ S
      · exact hxy ⟨fun _ => n1.2 hx, fun _ => hx⟩
      · exact hxy ⟨fun a => absurd a hx, fun hy => n2.2 hy⟩

theorem pv_injective {u : Fin n₀ → ℤ} {G : ℕ} (hu : Function.Injective u) (hs : WeightsSeparated m G u) :
    Function.Injective (pv (m := m) u G) := fun t t' h => by
  have := pair_ne hu hs h
  apply finProdFinEquiv.symm.injective
  exact Prod.ext this.1 this.2

theorem weightSortingEquiv_apply (u : Fin n₀ → ℤ) (G : ℕ) (l : Fin (n₀ * m)) :
    u (weightSortingEquiv (m := m) u G l).1 + (((weightSortingEquiv (m := m) u G l).2.val * G : ℕ) : ℤ) = pv u G (Tuple.sort (pv (m := m) u G) l) := rfl

theorem ordSort_weightSortingEquiv {u : Fin n₀ → ℤ} {G : ℕ} (hu : Function.Injective u) (hs : WeightsSeparated m G u) :
    SemistableCompatibility.OrdSort (weightSortingEquiv (m := m) u G) u G := by
  have hsm : StrictMono (pv (m := m) u G ∘ Tuple.sort (pv u G)) :=
    (Tuple.monotone_sort _).strictMono_of_injective ((pv_injective hu hs).comp (Tuple.sort _).injective)
  intro l l' hl
  have := hsm hl
  simp only [Function.comp_apply] at this
  have e1 := weightSortingEquiv_apply (m := m) u G l
  have e2 := weightSortingEquiv_apply (m := m) u G l'
  push_cast at e1 e2 ⊢
  omega

theorem sep_pos {u : Fin n₀ → ℤ} {G : ℕ} (hs : WeightsSeparated m G u) (x : Fin n₀) : m = 1 ∨ 0 < G := by
  rcases hs with h | ⟨S, -, h2, -⟩
  · exact Or.inl h
  · right
    have := h2 x x Iff.rfl
    have h0 : (0 : ℤ) ≤ 4 * n₀ * m := by positivity
    simp at this
    omega

theorem ordMono_weightSortingEquiv {u : Fin n₀ → ℤ} {G : ℕ} (hu : Function.Injective u) (hs : WeightsSeparated m G u) :
    SemistableCompatibility.OrdMono (weightSortingEquiv (m := m) u G) := by
  intro l l' hx
  have hsm := ordSort_weightSortingEquiv hu hs
  have key : l < l' ↔ u (weightSortingEquiv (m := m) u G l).1 + (((weightSortingEquiv (m := m) u G l).2.val * G : ℕ) : ℤ) <
      u (weightSortingEquiv (m := m) u G l').1 + (((weightSortingEquiv (m := m) u G l').2.val * G : ℕ) : ℤ) := by
    have := hsm.lt_iff_lt (a := l) (b := l'); push_cast at this ⊢; exact this.symm
  rw [key, hx]
  rcases sep_pos hs (weightSortingEquiv (m := m) u G l').1 with rfl | hG
  · have e1 : (weightSortingEquiv (m := 1) u G l).2 = (weightSortingEquiv (m := 1) u G l').2 := Subsingleton.elim _ _
    rw [e1]; simp
  · push_cast
    constructor
    · intro h
      have : ((weightSortingEquiv (m := m) u G l).2.val : ℤ) * G < ((weightSortingEquiv (m := m) u G l').2.val : ℤ) * G := by linarith
      have := lt_of_mul_lt_mul_right this (by positivity)
      exact_mod_cast this
    · intro h
      have : ((weightSortingEquiv (m := m) u G l).2.val : ℤ) < (weightSortingEquiv (m := m) u G l').2.val := by exact_mod_cast h
      have := mul_lt_mul_of_pos_right this (by exact_mod_cast hG : (0 : ℤ) < G)
      linarith

theorem sort_of_equiv {u v : Fin n₀ → ℤ} {G : ℕ} (hu : Function.Injective u) (hs : WeightsSeparated m G u)
    (h : ∀ x y (j j' : Fin m), u x + ((j.val * G : ℕ) : ℤ) < u y + ((j'.val * G : ℕ) : ℤ) ↔
      v x + ((j.val * G : ℕ) : ℤ) < v y + ((j'.val * G : ℕ) : ℤ)) : SemistableCompatibility.OrdSort (weightSortingEquiv (m := m) u G) v G := by
  intro l l' hl
  have := ordSort_weightSortingEquiv hu hs hl
  simp only at this ⊢
  have e := h (weightSortingEquiv (m := m) u G l).1 (weightSortingEquiv (m := m) u G l').1 (weightSortingEquiv (m := m) u G l).2 (weightSortingEquiv (m := m) u G l').2
  push_cast at e this ⊢
  exact e.1 this

theorem sep_ordTr {u w : Fin n₀ → ℤ} {G : ℕ} (hw : WeightsSeparated m G w) : WeightsSeparated m G (ordTr u w) := by
  rcases hw with h | ⟨T, hT⟩
  · exact Or.inl h
  · obtain ⟨π, hπ⟩ := ordTr_perm u w
    exact Or.inr ⟨_, hπ ▸ clAt_perm hT π⟩

theorem equiv_ordTr {u w : Fin n₀ → ℤ} {G : ℕ} (hu : Function.Injective u) (hw : Function.Injective w)
    (hsu : WeightsSeparated m G u) (hsw : WeightsSeparated m G w) (x y : Fin n₀) (j j' : Fin m) :
    u x + ((j.val * G : ℕ) : ℤ) < u y + ((j'.val * G : ℕ) : ℤ) ↔
      ordTr u w x + ((j.val * G : ℕ) : ℤ) < ordTr u w y + ((j'.val * G : ℕ) : ℤ) := by
  have ho := ordTr_lt hu hw
  rcases hsu with rfl | ⟨S, hS⟩
  · have hj : j = j' := Subsingleton.elim _ _
    subst hj
    constructor
    · intro h; have := (ho x y).1 (by omega); omega
    · intro h; have := (ho x y).2 (by omega); omega
  · rcases sep_ordTr (u := u) hsw with hm | ⟨S', hS'⟩
    · subst hm
      have hj : j = j' := Subsingleton.elim _ _
      subst hj
      constructor
      · intro h; have := (ho x y).1 (by omega); omega
      · intro h; have := (ho x y).2 (by omega); omega
    · have := cl_eq hS hS' ho
      subst this
      have := pair_lt_iff hS hS' ho x y j.val j'.val j.2 j'.2
      push_cast at this ⊢
      exact this

end SeparatedOrderedWeights
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace ShrunkSubgroupWeightSum
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem shrink {ι : Type} [Fintype ι] (P : ι → Subgroup (Γ p) → Prop)
    (hm : ∀ i (H H' : Subgroup (Γ p)), P i H → H' ≤ H → IsOpen (H' : Set (Γ p)) → P i H')
    (hex : ∀ i (H : Subgroup (Γ p)), IsOpen (H : Set (Γ p)) → ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ P i H')
    (H : Subgroup (Γ p)) (ho : IsOpen (H : Set (Γ p))) : ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∀ i, P i H' := by
  suffices h : ∀ s : Finset ι, ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∀ i ∈ s, P i H' by
    obtain ⟨H', h1, h2, h3⟩ := h Finset.univ
    exact ⟨H', h1, h2, fun i => h3 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨H, le_rfl, ho, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨H₁, l₁, o₁, P₁⟩ := ih
    obtain ⟨H₂, l₂, o₂, P₂⟩ := hex a H₁ o₁
    refine ⟨H₂, l₂.trans l₁, o₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact P₂
    · exact hm i H₁ H₂ (P₁ i hi) l₂ o₂

variable {n₀ m : ℕ}

def aE (a' a : Γ p → Fin n₀ → ℤ) (δ : Γ p) : Fin n₀ → ℤ := PairOrderRank.ordTr (a' δ) (a δ)

def auxiliaryDerivationDatum {Ks : ℕ} (cls : Γ p → Fin Ks) (a' a : Γ p → Fin n₀ → ℤ) (k : Fin Ks) (x : Fin n₀) (δ : Γ p) : ℤ :=
  if cls δ = k then aE a' a δ x - a' δ x else 0

def wS {Ks : ℕ} (cls : Γ p → Fin Ks) (a' a : Γ p → Fin n₀ → ℤ) (k : ℕ) (δ : Γ p) (x : Fin n₀) : ℤ :=
  if (cls δ).val < k then aE a' a δ x else a' δ x

theorem wS_eq_add_sum {Ks : ℕ} (cls : Γ p → Fin Ks) (a' a : Γ p → Fin n₀ → ℤ) (k : ℕ) (δ : Γ p) (x : Fin n₀) :
    wS cls a' a k δ x = a' δ x + ∑ k' ∈ Finset.univ.filter (fun k' : Fin Ks => k'.val < k), auxiliaryDerivationDatum cls a' a k' x δ := by
  unfold wS auxiliaryDerivationDatum
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  by_cases h : (cls δ).val < k
  · rw [if_pos h, Finset.sum_eq_single_of_mem (cls δ) (by simp [h])]
    · ring
    · intro k' hk' hne; simp only [Finset.mem_filter] at hk'; exact absurd hk'.2.2.symm hne
  · rw [if_neg h, Finset.sum_eq_zero]
    · ring
    · intro k' hk'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
      exact absurd (hk'.2 ▸ hk'.1) h

def cb {Ks : ℕ} (b' : Fin n₀ → Qp p) (bθ : Fin Ks → Fin n₀ → Qp p) (s : ℕ) (x : Fin n₀) : Qp p :=
  b' x * ∏ k' ∈ Finset.univ.filter (fun k' : Fin Ks => k'.val < s), bθ k' x

end
end ShrunkSubgroupWeightSum
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace LocalCharacterIngredients
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum

structure LocalChoiceData (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
    (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ) (c Ks : ℕ) (cls : Γ p → Fin Ks) where
  H' : Subgroup (Γ p)
  le : H' ≤ H
  op : IsOpen (H' : Set (Γ p))
  γ : Fin m → Qp p
  β : ℕ → Qp p
  blk : Fin m → ℕ
  lev : Fin m → ℕ
  gC : SemistableCompatibility.IsRealisedByMonodromyDatum H' C J G
  gD : SemistableCompatibility.HasGoodDatumOnOpenSubgroups H' C J G γ
  chain : ∀ H'' ≤ H', IsOpen (H'' : Set (Γ p)) → ∀ f, PeriodModule.RDx H'' f → SemistableCompatibility.ChainC H'' f C γ blk lev
  γeq : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j
  genβ : SemistableCompatibility.BlockEigenvaluesIndependent β
  mB : Monotone blk
  mL : ∀ j j', blk j = blk j' → j < j' → lev j < lev j'
  a' : Γ p → Fin n₀ → ℤ
  a : Γ p → Fin n₀ → ℤ
  chr' : PhiModuleTheory.P.Chr H χ' a'
  chr : PhiModuleTheory.P.Chr H χ a
  inj' : ∀ δ, Function.Injective (a' δ)
  inj : ∀ δ, Function.Injective (a δ)
  brk' : ∀ k, 0 < k → k < n₀ → ¬ PhiModuleTheory.P.Brk a' k
  notBreak : ∀ k, 0 < k → k < n₀ → ¬ PhiModuleTheory.P.Brk a k
  sep' : ∀ δ, SeparatedOrderedWeights.WeightsSeparated m G (a' δ)
  sep : ∀ δ, SeparatedOrderedWeights.WeightsSeparated m G (a δ)
  b' : Fin n₀ → Qp p
  hb' : ∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H' (χ' x) (b' x) fun δ => a' δ x
  υ : Fin n₀ → Γ p → (Qp p)ˣ
  u : Fin n₀ → Qp p
  hυ : ∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H' (υ x) (u x) fun _ => 0
  θ : Fin Ks → Fin n₀ → Γ p → (Qp p)ˣ
  bθ : Fin Ks → Fin n₀ → Qp p
  hθ : ∀ k x, SemistableCompatibility.IsIntegralCrystallineCharacter H' (θ k x) (bθ k x) (auxiliaryDerivationDatum cls a' a k x)
  Eθ : PadicCoeffField p
  fEθ : FiniteDimensional ℚ_[p] Eθ
  vθ : ∀ k x, ∀ g ∈ H', ((θ k x g : (Qp p)ˣ) : Qp p) ∈ OE Eθ ∧ (((θ k x g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE Eθ
  ζ : Fin m → Γ p → (Qp p)ˣ
  ez : Fin m → Γ p → ℤ
  hζ : ∀ j, SemistableCompatibility.IsIntegralCrystallineCharacter H' (ζ j) (γ j) (ez j)
  eqOfSameRestriction : ∀ j δ δ', Classicality.SameFixedFieldEmbedding H' δ δ' → ez j δ = ez j δ'
  gen : ∀ s ≤ Ks, SemistableCompatibility.IsGenericFrobeniusValues (fun x => cb b' bθ s x * u x) β
  f : ℕ
  T : Finset (Γ p)
  π : Γ p → Qp p
  emb : Classicality.EmbeddingRepresentatives H' f T π
  cong : ∀ k x, (∀ h ∈ H', ‖((θ k x h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
    ‖bθ k x ^ f / ∏ δ ∈ T, π δ ^ auxiliaryDerivationDatum cls a' a k x δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖

theorem gam_ne (hC : SemistableCompatibility.T.CrystallineCharacterLaws₂ p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p)))
    {C : LRep p m} {γ : Fin m → Qp p} {blk lev : Fin m → ℕ}
    (hch : ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → SemistableCompatibility.ChainC H' f C γ blk lev) (j : Fin m) : γ j ≠ 0 := by
  obtain ⟨H'', hl, f, T, π, he, -⟩ := hC.nrm H 0 0 Fin.elim0 Fin.elim0 Fin.elim0 ho (fun i => i.elim0)
    (fun i => i.elim0)
  obtain ⟨g, hg, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex he.op he.rd
  obtain ⟨r, N, Y, hwd, hdiag, -⟩ := hch H'' hl he.op f he.rd
  have hu := (hW.str m H'' C r N hwd).2.1 g hg ⟨0, f, hd⟩
  have hdet : ((Matrix.diagonal fun j => γ j ^ f) : Matrix (Fin m) (Fin m) (Qp p)).det ≠ 0 := by
    rw [← hdiag g hg hd, Matrix.det_mul, Matrix.det_mul]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit Y⁻¹) |>.ne_zero
    · exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    · exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit Y) |>.ne_zero
  rw [Matrix.det_diagonal] at hdet
  intro h0
  exact hdet (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0, zero_pow]; exact he.rd.1.1.ne'))

end
end LocalCharacterIngredients
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace SemistableMonotone
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem sSt_of_le_of_isOpen {H H' : Subgroup (Γ p)} {ρ : LRep p n} (h : SSt H ρ) (hl : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) :
    SSt H' ρ := by
  obtain ⟨hr, W, hW⟩ := h
  exact ⟨CharacterRankOneMatrices.rep_mono hr hl ho, W, fun g hg => hW g (hl hg)⟩

theorem wd_mono {H H' : Subgroup (Γ p)} {ρ : LRep p n} {r N} (h : IsWeilDeligneRepOf H ρ r N) (hl : H' ≤ H)
    (ho : IsOpen (H' : Set (Γ p))) : IsWeilDeligneRepOf H' ρ r N := by
  obtain ⟨hr, H₀, W, o₀, l₀, hinv, hmon, hfr⟩ := h
  exact ⟨CharacterRankOneMatrices.rep_mono hr hl ho, H₀ ⊓ H', W, o₀.inter ho, inf_le_right, fun g hg => hinv g hg.1, hmon,
    fun g hg a b hd => hfr g (hl hg) a b hd⟩

theorem monodromyType_restrict_openSubgroup {H H' : Subgroup (Γ p)} {ρ : LRep p n} {J : Matrix (Fin n) (Fin n) ℤ} (h : SemistableCompatibility.TyL J H ρ)
    (hl : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) : SemistableCompatibility.TyL J H' ρ := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, wd_mono hr hl ho⟩

theorem goodC_of_le_of_isOpen {H H' : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ}
    (h : SemistableCompatibility.IsRealisedByMonodromyDatum H C J G) (hl : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) : SemistableCompatibility.IsRealisedByMonodromyDatum H' C J G := by
  obtain ⟨hs, hi, hty, E, hE, lam, δ, N, F, hF, ε, α, ν, cs, blk, lev, β, h1, h2, h3, h4, h5, h6, ⟨ρ₀, hg, hc⟩, h8⟩ := h
  refine ⟨sSt_of_le_of_isOpen hs hl ho, fun g hg => hi g (hl hg), monodromyType_restrict_openSubgroup hty hl ho, E, hE, lam, δ, N, F, hF, ε, α, ν, cs, blk,
    lev, β, h1, h2, h3, fun g hg => h4 g (hl hg), h5, h6, ⟨ρ₀, ?_, fun g hg => hc g (hl hg)⟩, h8⟩
  exact ⟨hg.mon, ho, fun a ha b hb => hg.hom a (hl ha) b (hl hb), fun g hg' => hg.one g (hl hg'),
    fun k => (hg.cont k).imp fun U ⟨hU, hU'⟩ => ⟨hU, fun g hgU hgH => hU' g hgU (hl hgH)⟩,
    fun g hg' => hg.inv g (hl hg'), fun g hg' => hg.fixN g (hl hg'), fun g hg' => hg.fixγ g (hl hg'),
    fun g hg' => hg.fixE g (hl hg')⟩

theorem goodD_of_le {H H' : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {γ : Fin m → Qp p}
    (h : SemistableCompatibility.HasGoodDatumOnOpenSubgroups H C J G γ) (hl : H' ≤ H) : SemistableCompatibility.HasGoodDatumOnOpenSubgroups H' C J G γ := by
  obtain ⟨E₀, hE₀, hall⟩ := h
  exact ⟨E₀, hE₀, fun H'' h'' => hall H'' (h''.trans hl)⟩

end
end SemistableMonotone
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace CharacterDataExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum LocalCharacterIngredients

theorem mem_integers_of_le {E E' : PadicCoeffField p} (h : E ≤ E') {x : Qp p} (hx : x ∈ OE E) : x ∈ OE E' := ⟨h hx.1, hx.2⟩

theorem dth_mul_right_of_mem {H : Subgroup (Γ p)} {Ks : ℕ} (cls : Γ p → Fin Ks) (hcls : ∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ)
    {a' a : Γ p → Fin n₀ → ℤ} (iv' : ∀ δ, ∀ s ∈ H, a' (δ * s) = a' δ) (iv : ∀ δ, ∀ s ∈ H, a (δ * s) = a δ)
    (k : Fin Ks) (x : Fin n₀) (δ : Γ p) {s : Γ p} (hs : s ∈ H) : auxiliaryDerivationDatum cls a' a k x (δ * s) = auxiliaryDerivationDatum cls a' a k x δ := by
  simp only [auxiliaryDerivationDatum, aE, hcls δ s hs, iv' δ s hs, iv δ s hs]

theorem nonempty_ing_of_admissible (hC : SemistableCompatibility.T.CrystallineCharacterLaws₂ p) (hL : SemistableCompatibility.T.SemistableLocalLaws) (hGC : SemistableCompatibility.T.GoodChain p) {H : Subgroup (Γ p)} {C : LRep p m}
    {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ} {c Ks : ℕ} {cls : Γ p → Fin Ks}
    (hG : SemistableCompatibility.IsRealisedByMonodromyDatum H C J G) (hT' : SemistableCompatibility.IsAdmissibleCharacterTuple H m G χ') (hT : SemistableCompatibility.IsAdmissibleCharacterTuple H m G χ)
    (hcls : ∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) : Nonempty (LocalChoiceData H C J G χ' χ c Ks cls) := by
  obtain ⟨hN, hW, -⟩ := hL p
  obtain ⟨H₁, γ, β, blk, lev, l₁, o₁, gC₁, gD₁, ch₁, γeq, genβ, mB, mL⟩ := hGC m H C J G hG
  obtain ⟨a', chr', -, inj', brk', sep'⟩ := hT'
  obtain ⟨a, chr, -, inj, brk, sep⟩ := hT
  have hs' : ∀ δ, SeparatedOrderedWeights.WeightsSeparated m G (a' δ) := fun δ => sep'.elim Or.inl fun h => Or.inr (h δ)
  have hs : ∀ δ, SeparatedOrderedWeights.WeightsSeparated m G (a δ) := fun δ => sep.elim Or.inl fun h => Or.inr (h δ)
  have iv' : ∀ δ, ∀ s ∈ H, a' (δ * s) = a' δ := fun δ s h => (CharacterHodgeTateInvariance.wt_same chr' (CharacterHodgeTateInvariance.sameEmbedding_mul_of_mem₂ δ h)).symm
  have iv : ∀ δ, ∀ s ∈ H, a (δ * s) = a δ := fun δ s h => (CharacterHodgeTateInvariance.wt_same chr (CharacterHodgeTateInvariance.sameEmbedding_mul_of_mem₂ δ h)).symm
  choose b' hb' using fun x => CharacterHodgeTateInvariance.exists_crystallineChar_of_chr hC hN chr' x
  obtain ⟨H₂, l₂, o₂, P₂⟩ := shrink (ι := Fin Ks × Fin n₀)
    (fun i K => K ≤ H₁ ∧ ∃ ψ b, SemistableCompatibility.IsIntegralCrystallineCharacter K ψ b (auxiliaryDerivationDatum cls a' a i.1 i.2) ∧ ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧
      ∀ g ∈ K, ((ψ g : (Qp p)ˣ) : Qp p) ∈ OE E ∧ (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE E)
    (fun i K K' h hl ho => by
      obtain ⟨hK, ψ, b, hψ, E, hE, hv⟩ := h
      exact ⟨hl.trans hK, ψ, b, CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup hψ hl ho, E, hE, fun g hg => hv g (hl hg)⟩)
    (fun i K hK => by
      obtain ⟨K', hl, ho, ψ, b, hψ, hv⟩ := hC.wt (K ⊓ H₁) (auxiliaryDerivationDatum cls a' a i.1 i.2) (hK.inter o₁)
        (fun δ s h => dth_mul_right_of_mem (H := K ⊓ H₁) cls (fun δ s (h : s ∈ K ⊓ H₁) => hcls δ s (l₁ h.2))
          (fun δ s (h : s ∈ K ⊓ H₁) => iv' δ s (l₁ h.2)) (fun δ s (h : s ∈ K ⊓ H₁) => iv δ s (l₁ h.2)) i.1 i.2 δ h)
      exact ⟨K', hl.trans inf_le_left, ho, hl.trans inf_le_right, ψ, b, hψ, hv⟩)
    H₁ o₁
  choose ψθ bθ hθ E hE hv using fun i => (P₂ i).2
  obtain ⟨H₃, l₃, o₃, P₃⟩ := shrink (ι := Fin m)
    (fun j K => ∃ ψ e, SemistableCompatibility.IsIntegralCrystallineCharacter K ψ (γ j) e ∧ ∀ δ δ', Classicality.SameFixedFieldEmbedding K δ δ' → e δ = e δ')
    (fun j K K' h hl ho => by
      obtain ⟨ψ, e, hψ, he⟩ := h
      exact ⟨ψ, e, CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup hψ hl ho, fun δ δ' hk => he δ δ' (CharacterHodgeTateInvariance.sameEmbedding_mono₂ hl hk)⟩)
    (fun j K hK => by
      obtain ⟨K', hl, ho, ψ, e, hψ, he⟩ := hC.frb K (γ j) hK (gam_ne hC hW o₁ ch₁ j)
      exact ⟨K', hl, ho, ψ, e, hψ, he⟩)
    H₂ o₂
  choose ζ ez hζ hez using P₃
  obtain ⟨u, hu1, hgen⟩ := GenericUnitsExistence.gen_units (fun (s : Fin (Ks + 1)) x => cb b' (fun k x => bθ (k, x)) s.val x) β genβ
  choose υ hυ using fun x => hC.unr H₃ (u x) o₃ (hu1 x)
  obtain ⟨H', l', f, T, π, emb, cg⟩ := hC.nrm H₃ (Ks * n₀) c (fun i => ψθ (finProdFinEquiv.symm i))
    (fun i => bθ (finProdFinEquiv.symm i)) (fun i => auxiliaryDerivationDatum cls a' a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) o₃
    (fun i => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hθ _) l₃ o₃)
    (fun i δ s h => dth_mul_right_of_mem cls (fun δ s h => hcls δ s (l₁ (l₂ (l₃ h)))) (fun δ s h => iv' δ s (l₁ (l₂ (l₃ h))))
      (fun δ s h => iv δ s (l₁ (l₂ (l₃ h)))) _ _ δ h)
  have hl : H' ≤ H := l'.trans (l₃.trans (l₂.trans l₁))
  have ho := emb.op
  have : ∀ i, FiniteDimensional ℚ_[p] (E i) := hE
  exact ⟨{
    H' := H', le := hl, op := ho, γ := γ, β := β, blk := blk, lev := lev,
    gC := SemistableMonotone.goodC_of_le_of_isOpen gC₁ (l'.trans (l₃.trans l₂)) ho,
    gD := SemistableMonotone.goodD_of_le gD₁ (l'.trans (l₃.trans l₂)),
    chain := fun H'' h'' o'' f hf => ch₁ H'' (h''.trans (l'.trans (l₃.trans l₂))) o'' f hf,
    γeq := γeq, genβ := genβ, mB := mB, mL := mL, a' := a', a := a, chr' := chr', chr := chr, inj' := inj', inj := inj,
    brk' := brk', notBreak := brk, sep' := hs', sep := hs, b' := b', hb' := fun x => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hb' x) hl ho,
    υ := υ, u := u, hυ := fun x => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hυ x) l' ho,
    θ := fun k x => ψθ (k, x), bθ := fun k x => bθ (k, x),
    hθ := fun k x => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hθ (k, x)) (l'.trans l₃) ho,
    Eθ := ⨆ i, E i, fEθ := inferInstance,
    vθ := fun k x g hg => ⟨mem_integers_of_le (le_iSup E (k, x)) (hv (k, x) g (l₃ (l' hg))).1,
      mem_integers_of_le (le_iSup E (k, x)) (hv (k, x) g (l₃ (l' hg))).2⟩,
    ζ := ζ, ez := ez, hζ := fun j => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hζ j) l' ho,
    eqOfSameRestriction := fun j δ δ' hk => hez j δ δ' (CharacterHodgeTateInvariance.sameEmbedding_mono₂ l' hk),
    gen := fun s hs => hgen ⟨s, by omega⟩, f := f, T := T, π := π, emb := emb,
    cong := fun k x => by simpa using cg (finProdFinEquiv (k, x)) }⟩

end
end CharacterDataExistence
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace StepCharacterWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum LocalCharacterIngredients

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks} (I : LocalChoiceData H C J G χ' χ c Ks cls)

def bef (k : ℕ) : Finset (Fin Ks) := Finset.univ.filter fun k' : Fin Ks => k'.val < k

def chS (k : ℕ) (x : Fin n₀) : Γ p → (Qp p)ˣ := χ' x * I.υ x * ∏ k' ∈ bef k, I.θ k' x

def bS (k : ℕ) (x : Fin n₀) : Qp p := cb I.b' I.bθ k x * I.u x

def aS (k : ℕ) (x : Fin n₀) (δ : Γ p) : ℤ := wS cls I.a' I.a k δ x

def dk (k : Fin Ks) : Γ p := if h : ∃ δ, cls δ = k then h.choose else 1

def oS (k : Fin Ks) : Fin (n₀ * m) ≃ Fin n₀ × Fin m := SeparatedOrderedWeights.weightSortingEquiv (fun x => aS I k.val x (dk (cls := cls) k)) G

def weightBound₂ : ℕ := ∑ δ ∈ I.T, ((∑ x, ((I.a' δ x).natAbs + (aE I.a' I.a δ x).natAbs)) + ∑ j, (I.ez j δ).natAbs) + m * G

def gS : ℕ := (n₀ * m) * (8 * weightBound₂ I + 2 * (n₀ * m) + 2)

def wP (k : Fin Ks) (δ : Γ p) (l : Fin (n₀ * m)) : ℤ := aS I k.val (oS I k l).1 δ + ((oS I k l).2.val * G : ℕ)

def etaWeight (k : Fin Ks) (i : ℕ) (δ : Γ p) : ℤ :=
  if i ≤ n₀ * m then ∑ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i),
    (aS I k.val (oS I k l).1 δ + I.ez (oS I k l).2 δ) else 0

def step (k : Fin Ks) : SemistableCompatibility.WeightChangeStepData p n₀ m where
  IsB δ := cls δ = k
  χ := chS I k.val
  θ := I.θ k
  bθ := I.bθ k
  dθ := auxiliaryDerivationDatum cls I.a' I.a k
  ord := oS I k
  β l := bS I k.val (oS I k l).1 * I.γ (oS I k l).2
  w := wP I k
  η i := ∏ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i), (chS I k.val (oS I k l).1 * I.ζ (oS I k l).2)
  ew := etaWeight I k
  g := gS I
  kB i δ := if cls δ = k ∧ 1 ≤ i ∧ i ≤ n₀ * m then
    ((gS I : ℤ) + PeriodModule.partialWeightSum (wP I k δ) i - etaWeight I k i δ).toNat else 0
  lo _ := -((weightBound₂ I : ℤ) + (n₀ * m : ℕ))
  hi _ := (weightBound₂ I : ℤ) + (n₀ * m : ℕ)
  f := I.f
  T := I.T
  π := I.π

end
end StepCharacterWeights
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace StepCharacterOrderMonotone
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum LocalCharacterIngredients StepCharacterWeights

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks} (I : LocalChoiceData H C J G χ' χ c Ks cls)

theorem crystallineChar_chS (k : ℕ) (x : Fin n₀) : SemistableCompatibility.IsIntegralCrystallineCharacter I.H' (chS I k x) (bS I k x) (fun δ => aS I k x δ) := by
  have h1 := CrystallineCharacterProducts.crystallineChar_mul (CrystallineCharacterProducts.crystallineChar_mul (I.hb' x) (I.hυ x))
    (CrystallineCharacterProducts.crystallineChar_prod (bef k) I.op (fun k' _ => I.hθ k' x))
  have hb : bS I k x = I.b' x * I.u x * ∏ k' ∈ bef k, I.bθ k' x := by
    simp only [bS, cb, bef]; ring
  have ha : (fun δ => aS I k x δ) = ((fun δ => I.a' δ x) + fun _ => 0) + ∑ k' ∈ bef k, auxiliaryDerivationDatum cls I.a' I.a k' x := by
    funext δ
    simp only [aS, Pi.add_apply, Finset.sum_apply, add_zero]
    rw [wS_eq_add_sum]; rfl
  rw [hb, ha]; exact h1

theorem before_succ₂ (k : Fin Ks) : bef (Ks := Ks) (k.val + 1) = insert k (bef k.val) := by
  ext k'; simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)
  · rintro (rfl | h) <;> omega

theorem not_mem_before (k : Fin Ks) : k ∉ bef (Ks := Ks) k.val := by simp [bef]

theorem cb_succ_eq_mul (k : Fin Ks) (x : Fin n₀) : cb I.b' I.bθ (k.val + 1) x = cb I.b' I.bθ k.val x * I.bθ k x := by
  simp only [cb]
  rw [show (Finset.univ.filter fun k' : Fin Ks => k'.val < k.val + 1) = insert k (bef k.val) from before_succ₂ k,
    Finset.prod_insert (not_mem_before k)]
  simp only [bef]; ring

theorem chS_succ_eq_mul (k : Fin Ks) (x : Fin n₀) (h : Γ p) : chS I (k.val + 1) x h = chS I k.val x h * I.θ k x h := by
  simp only [chS, Pi.mul_apply]
  rw [before_succ₂ k, Finset.prod_insert (not_mem_before k), Pi.mul_apply, Finset.prod_apply]; ac_rfl

theorem genB_bS (k : Fin Ks) : SemistableCompatibility.IsGenericFrobeniusValues (bS I k.val) I.β := I.gen k.val k.2.le

theorem genB_bS_mul (k : Fin Ks) : SemistableCompatibility.IsGenericFrobeniusValues (fun x => bS I k.val x * I.bθ k x) I.β := by
  have := I.gen (k.val + 1) k.2
  convert this using 2 with x
  simp only [bS]; rw [cb_succ_eq_mul]; ring

theorem dth_eq_zero_of_cls_ne (k : Fin Ks) (x : Fin n₀) (δ : Γ p) (h : ¬ cls δ = k) : auxiliaryDerivationDatum cls I.a' I.a k x δ = 0 := by
  simp [auxiliaryDerivationDatum, h]

theorem wt_eq {δ δ' : Γ p} (hs : Classicality.SameFixedFieldEmbedding H δ δ') : I.a' δ = I.a' δ' ∧ I.a δ = I.a δ' :=
  ⟨CharacterHodgeTateInvariance.wt_same I.chr' hs, CharacterHodgeTateInvariance.wt_same I.chr hs⟩

theorem aE_eq_of_sameEmbedding {δ δ' : Γ p} (hs : Classicality.SameFixedFieldEmbedding H δ δ') : aE I.a' I.a δ = aE I.a' I.a δ' := by
  simp only [aE, (wt_eq I hs).1, (wt_eq I hs).2]

theorem aS_cls (k : ℕ) (δ : Γ p) : (fun x => aS I k x δ) = I.a' δ ∨ (fun x => aS I k x δ) = aE I.a' I.a δ := by
  by_cases h : (cls δ).val < k
  · right; funext x; simp [aS, wS, h]
  · left; funext x; simp [aS, wS, h]

theorem aS_inj (k : ℕ) (δ : Γ p) : Function.Injective fun x => aS I k x δ := by
  rcases aS_cls I k δ with h | h <;> rw [h]
  · exact I.inj' δ
  · exact PairOrderRank.ordTr_inj (I.inj δ)

theorem aS_sep (k : ℕ) (δ : Γ p) : SeparatedOrderedWeights.WeightsSeparated m G fun x => aS I k x δ := by
  rcases aS_cls I k δ with h | h <;> rw [h]
  · exact I.sep' δ
  · exact SeparatedOrderedWeights.sep_ordTr (I.sep δ)

theorem ordMono (k : Fin Ks) : SemistableCompatibility.OrdMono (oS I k) := SeparatedOrderedWeights.ordMono_weightSortingEquiv (aS_inj I _ _) (aS_sep I _ _)

theorem inj_off (k : Fin Ks) (δ : Γ p) :
    Function.Injective fun l : Fin (n₀ * m) => aS I k.val (oS I k l).1 δ + ((oS I k l).2.val * G : ℕ) := by
  have h := SeparatedOrderedWeights.pv_injective (m := m) (aS_inj I k.val δ) (aS_sep I k.val δ)
  intro l l' e
  apply (Tuple.sort (SeparatedOrderedWeights.pv (m := m) (fun x => aS I k.val x (dk (cls := cls) k)) G)).injective
  apply h
  exact e

end
end StepCharacterOrderMonotone
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace SortedClassesGeneric
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum LocalCharacterIngredients StepCharacterWeights StepCharacterOrderMonotone

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks} (I : LocalChoiceData H C J G χ' χ c Ks cls)

theorem sort_cls (hcls2 : ∀ δ δ', cls δ = cls δ' → Classicality.SameFixedFieldEmbedding H δ δ') (k : Fin Ks) (δ : Γ p) (hδ : cls δ = k)
    (k' : ℕ) (hk' : k' ≤ 1) :
    SemistableCompatibility.OrdSort (oS I k) (fun x => aS I k.val x δ + k' * auxiliaryDerivationDatum cls I.a' I.a k x δ) G := by
  have hex : ∃ δ, cls δ = k := ⟨δ, hδ⟩
  have hd : cls (dk (cls := cls) k) = k := by simp only [dk, dif_pos hex]; exact hex.choose_spec
  have hs := hcls2 δ (dk (cls := cls) k) (hδ.trans hd.symm)
  have e1 : (fun x => aS I k.val x (dk (cls := cls) k)) = I.a' (dk (cls := cls) k) := by
    funext x; simp [aS, wS, hd]
  have eA : I.a' δ = I.a' (dk (cls := cls) k) := (wt_eq I hs).1
  have eE : aE I.a' I.a δ = aE I.a' I.a (dk (cls := cls) k) := aE_eq_of_sameEmbedding I hs
  have hoS : oS I k = SeparatedOrderedWeights.weightSortingEquiv (I.a' (dk (cls := cls) k)) G := by simp only [oS]; rw [e1]
  rw [hoS]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk' with rfl | rfl
  · have : (fun x => aS I k.val x δ + ((0 : ℕ) : ℤ) * auxiliaryDerivationDatum cls I.a' I.a k x δ) = I.a' (dk (cls := cls) k) := by
      funext x; simp [aS, wS, hδ, eA]
    rw [this]; exact SeparatedOrderedWeights.ordSort_weightSortingEquiv (I.inj' _) (I.sep' _)
  · have : (fun x => aS I k.val x δ + ((1 : ℕ) : ℤ) * auxiliaryDerivationDatum cls I.a' I.a k x δ) = aE I.a' I.a (dk (cls := cls) k) := by
      funext x; simp [aS, wS, auxiliaryDerivationDatum, hδ, eE]
    rw [this]
    exact SeparatedOrderedWeights.sort_of_equiv (I.inj' _) (I.sep' _)
      (SeparatedOrderedWeights.equiv_ordTr (I.inj' _) (I.inj _) (I.sep' _) (I.sep _))

theorem a'_inv {δ s : Γ p} (hs : s ∈ I.H') : I.a' (δ * s) = I.a' δ ∧ I.a (δ * s) = I.a δ := by
  have := wt_eq I (CharacterHodgeTateInvariance.sameEmbedding_mul_of_mem₂ δ (I.le hs)); exact ⟨this.1.symm, this.2.symm⟩

theorem aS_inv (k : ℕ) (hcls : ∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) {δ s : Γ p} (hs : s ∈ I.H') (x : Fin n₀) :
    aS I k x (δ * s) = aS I k x δ := by
  simp only [aS, wS, aE, hcls δ s (I.le hs), (a'_inv I hs).1, (a'_inv I hs).2]

theorem ez_mul_of_mem {δ s : Γ p} (hs : s ∈ I.H') (j : Fin m) : I.ez j (δ * s) = I.ez j δ :=
  (I.eqOfSameRestriction j δ (δ * s) (CharacterHodgeTateInvariance.sameEmbedding_mul_of_mem₂ δ hs)).symm

theorem crystallineChar_eta (k : Fin Ks) (i : ℕ) (hi : i ≤ n₀ * m) :
    SemistableCompatibility.IsIntegralCrystallineCharacter I.H' ((step I k).η i) (∏ l : Fin (n₀ * m), if l.val < i then (step I k).β l else 1) ((step I k).ew i) := by
  have h := CrystallineCharacterProducts.crystallineChar_prod (Finset.univ.filter fun l : Fin (n₀ * m) => l.val < i) I.op
    (fun l _ => CrystallineCharacterProducts.crystallineChar_mul (crystallineChar_chS I k.val (oS I k l).1) (I.hζ (oS I k l).2))
  have hb : (∏ l : Fin (n₀ * m), if l.val < i then (step I k).β l else 1) =
      ∏ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i), bS I k.val (oS I k l).1 * I.γ (oS I k l).2 := by
    rw [Finset.prod_filter]; rfl
  have he : (step I k).ew i = ∑ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i),
      ((fun δ => aS I k.val (oS I k l).1 δ) + I.ez (oS I k l).2) := by
    funext δ
    simp only [step, etaWeight, if_pos hi, Finset.sum_apply, Pi.add_apply]
  rw [hb, he]; exact h

theorem pow_ne_prime_pow_mul_pow_of_genB {b : Fin n₀ → Qp p} {β : ℕ → Qp p} (hg : SemistableCompatibility.IsGenericFrobeniusValues b β) (hb : ∀ y, b y ≠ 0) {x x' : Fin n₀}
    (hx : x ≠ x') {f : ℕ} (hf : 0 < f) : b x ^ f ≠ (p : Qp p) ^ f * b x' ^ f := by
  intro h
  let e : Fin n₀ → ℤ := fun y => if y = x then 1 else if y = x' then -1 else 0
  have hp : (∏ y, b y ^ (e y * (f : ℤ))) * (∏ i ∈ (0 : ℕ →₀ ℤ).support, β i ^ ((0 : ℕ →₀ ℤ) i * (f : ℤ))) =
      (p : Qp p) ^ (f : ℤ) := by
    rw [Finsupp.support_zero, Finset.prod_empty, mul_one,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ x),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (show x' ∈ Finset.univ \ {x} by simp [Ne.symm hx]),
      Finset.prod_eq_one (fun y hy => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hy
        simp [e, hy.1, hy.2])]
    simp only [e, if_pos rfl, if_neg (Ne.symm hx), if_true, one_mul, neg_one_mul, zpow_neg, mul_one, zpow_natCast]
    rw [h, mul_inv_cancel_right₀ (pow_ne_zero _ (hb x'))]
  have := (hg e 0 f f hf hp).1
  have h1 := congrFun this x
  simp [e] at h1

end
end SortedClassesGeneric
end EichlerShimuraIwahori
end
