import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.Family

noncomputable section

open IntermediateField AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω}

namespace RankOne

open Polynomial

theorem eq_top_of_le (S : ValuationSubring Ω) (F : IntermediateField k Ω) [Algebra.IsAlgebraic F Ω]
    (le : ∀ x ∈ F, x ∈ S) : S = ⊤ := by
  refine _root_.eq_top_iff.mpr fun x _ => ?_
  have hx : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let j : F →+* S := (algebraMap F Ω).codRestrict S fun y => le y y.2
  have hx' : IsIntegral S x := IsIntegral.map_of_comp_eq j (RingHom.id Ω) (by ext; rfl) hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  exact y.2

theorem aeval_mem (S : ValuationSubring Ω) (const : ∀ x, algebraMap k Ω x ∈ S) {x : Ω} (mem : x ∈ S) (p : k[X]) :
    aeval x p ∈ S := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (const _) (pow_mem mem _)

theorem inv_unit (S : ValuationSubring Ω) (const : ∀ x, algebraMap k Ω x ∈ S) (x : Ω) {u : k[X]} (hu : IsUnit u) :
    (aeval x u)⁻¹ ∈ S := by
  obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [aeval_C, ← map_inv₀]
  exact const _

theorem inv_of_root (S : ValuationSubring Ω) (const : ∀ x, algebraMap k Ω x ∈ S) {x : Ω} {q : k[X]}
    (hq : Irreducible q) {y : k} (root : q.IsRoot y) (inv : (x - algebraMap k Ω y)⁻¹ ∈ S) : (aeval x q)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := dvd_iff_isRoot.mpr root
  have hu : IsUnit u := (hq.isUnit_or_isUnit rfl).resolve_left (not_isUnit_X_sub_C y)
  rw [map_mul, mul_inv, map_sub, aeval_X, aeval_C]
  exact mul_mem inv (inv_unit S const x hu)

theorem eq_top_of_inv (one : OneVariable k Ω) (S : ValuationSubring Ω) (const : ∀ x, algebraMap k Ω x ∈ S)
    {x : Ω} (mem : x ∈ S) (out : x ∉ Set.range (algebraMap k Ω))
    (inv : ∀ q : k[X], Irreducible q → (aeval x q)⁻¹ ∈ S) : S = ⊤ := by
  have := one x out
  have all : ∀ q : k[X], (aeval x q)⁻¹ ∈ S := fun q => by
    induction q using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit u hu => exact inv_unit S const x hu
    | mul a i _ hi ih =>
      rw [map_mul, mul_inv]
      exact mul_mem (inv i hi) ih
  refine eq_top_of_le S (IntermediateField.adjoin k {x}) fun z hz => ?_
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k z).mp hz
  rw [div_eq_mul_inv]
  exact mul_mem (aeval_mem S const mem r) (all s)

theorem inv_mem_of_one_le {x : Ω} (h : 1 ≤ O.valuation x) : x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ h

theorem valuation_const (const : ∀ x, algebraMap k Ω x ∈ O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k Ω c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).mpr (const c)) ?_
  have h := (O.valuation_le_one_iff _).mpr (const c⁻¹)
  rw [map_inv₀, map_inv₀] at h
  have h0 : 0 < O.valuation (algebraMap k Ω c) := by
    rw [zero_lt_iff]
    simpa using hc
  exact (inv_le_one₀ h0).mp h

def away (O : ValuationSubring Ω) {π : Ω} (mem : π ∈ O) : Subring Ω where
  carrier := {x | ∃ n : ℕ, π ^ n * x ∈ O}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by convert mul_mem hm hn using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by convert add_mem (mul_mem hm (pow_mem mem n)) (mul_mem hn (pow_mem mem m)) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, by convert neg_mem hm using 1; ring⟩

theorem exists_root [IsAlgClosed Ω] {f : O[X]} (monic : f.Monic) (deg : f.degree ≠ 0) : ∃ a, f.IsRoot a := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective Ω (IsFractionRing.injective O Ω) f deg
  have hx' : IsIntegral O x := ⟨f, monic, hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  refine ⟨y, IsFractionRing.injective O Ω ?_⟩
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at hx
  rw [hx, map_zero]

theorem exists_root_near [IsAlgClosed Ω] (a₀ : O) (n : ℕ) : ∀ f : O[X], f.natDegree = n → f.Monic →
    f.eval a₀ ∈ IsLocalRing.maximalIdeal O → ∃ a, f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal O := by
  induction n with
  | zero =>
    intro f deg monic mem
    rw [monic.natDegree_eq_zero] at deg
    subst deg
    simp at mem
  | succ n ih =>
    intro f deg monic mem
    have hd : f.degree ≠ 0 := fun h => by
      rw [natDegree_eq_zero_iff_degree_le_zero.mpr h.le] at deg
      omega
    obtain ⟨a, ha⟩ := exists_root monic hd
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr ha
    have hg : g.Monic := (monic_X_sub_C a).of_mul_monic_left monic
    rw [(monic_X_sub_C a).natDegree_mul hg, natDegree_X_sub_C] at deg
    rw [eval_mul] at mem
    rcases (IsLocalRing.maximalIdeal.isMaximal O).isPrime.mem_or_mem mem with h | h
    · refine ⟨a, ha, ?_⟩
      rw [← neg_sub]
      exact neg_mem (by simpa only [eval_sub, eval_X, eval_C] using h)
    · obtain ⟨b, hb, hb'⟩ := ih g (by omega) hg h
      exact ⟨b, hb.dvd (dvd_mul_left _ _), hb'⟩

end RankOne

theorem oneVariable_of [IsAlgClosed k] (τ : Ω) [Algebra.IsAlgebraic k⟮τ⟯ Ω] : OneVariable k Ω := by
  intro x hx
  have : Algebra.IsAlgebraic (Algebra.adjoin k {τ}) Ω := isAlgebraic_adjoin_iff_top.mp inferInstance
  have le := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({τ} : Set Ω)
  have tr : Transcendental k x := fun alg => hx <|
    minpoly.mem_range_of_degree_eq_one k x
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible alg.isIntegral))
  have ind : AlgebraicIndependent k (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.mpr tr
  have basis := ind.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using le)
  have alg := basis.isAlgebraic
  rw [Set.range_const] at alg
  exact isAlgebraic_adjoin_iff_top.mpr alg

theorem OneVariable.exists_residue [IsAlgClosed k] (one : OneVariable k Ω) (const : ∀ x, algebraMap k Ω x ∈ O) (ne : O ≠ ⊤)
    {x : Ω} (mem : x ∈ O) : ∃ y : k, O.valuation (x - algebraMap k Ω y) < 1 := by
  by_contra! h
  refine ne (RankOne.eq_top_of_inv one O const mem ?_ fun q hq => ?_)
  · rintro ⟨y, rfl⟩
    simpa using h y
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q (Polynomial.degree_pos_of_irreducible hq).ne'
    exact RankOne.inv_of_root O const hq hy (RankOne.inv_mem_of_one_le (h y))

theorem OneVariable.isRankOne (one : OneVariable k Ω) (const : ∀ x, algebraMap k Ω x ∈ O) (ne : O ≠ ⊤) : IsRankOne O := by
  refine ⟨ne, fun π h0 h1 x => ?_⟩
  have mem : π ∈ O := (O.valuation_le_one_iff _).mp h1.le
  have le : O.toSubring ≤ RankOne.away O mem := fun y hy => ⟨0, by simpa using hy⟩
  have top : O.ofLE (RankOne.away O mem) le = ⊤ := by
    refine RankOne.eq_top_of_inv one _ (fun c => le (const c)) (le mem) ?_ fun q hq => ?_
    · rintro ⟨c, rfl⟩
      rw [RankOne.valuation_const const (by simpa using h0)] at h1
      exact lt_irrefl _ h1
    · by_cases hc : q.coeff 0 = 0
      · refine RankOne.inv_of_root _ (fun c => le (const c)) hq (y := 0)
          (by rwa [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]) ⟨1, ?_⟩
        simp [h0]
      · refine le (RankOne.inv_mem_of_one_le (le_of_eq ?_))
        have lt : O.valuation (π * Polynomial.aeval π q.divX) < O.valuation (algebraMap k Ω (q.coeff 0)) := by
          rw [RankOne.valuation_const const hc, map_mul]
          exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr
            (RankOne.aeval_mem O const mem _))).trans_lt h1
        conv_rhs => rw [← Polynomial.X_mul_divX_add q]
        rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
          Valuation.map_add_eq_of_lt_right _ lt, RankOne.valuation_const const hc]
  have : x ∈ O.ofLE (RankOne.away O mem) le := top ▸ ValuationSubring.mem_top x
  exact this

variable (O) in
theorem isAlgClosed_residueField [IsAlgClosed Ω] : IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p monic irr => ?_
  obtain ⟨q, rfl, deg, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts p).mpr (Polynomial.map_surjective _ IsLocalRing.residue_surjective p)) monic
  obtain ⟨a, ha⟩ := RankOne.exists_root hq (deg ▸ (Polynomial.degree_pos_of_irreducible irr).ne')
  exact ⟨IsLocalRing.residue O a, ha.map⟩

variable (O) in
theorem henselianLocalRing [IsAlgClosed Ω] : HenselianLocalRing O :=
  { is_henselian := fun f monic a₀ mem _ => RankOne.exists_root_near a₀ _ f rfl monic mem }

theorem IsRankOne.two (h : IsRankOne O) (𝔭 : Ideal O) (prime : 𝔭.IsPrime) : 𝔭 = ⊥ ∨ 𝔭 = IsLocalRing.maximalIdeal O := by
  refine or_iff_not_imp_left.mpr fun hb => le_antisymm (IsLocalRing.le_maximalIdeal prime.ne_top) fun π hπ => ?_
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  by_cases h0 : π = 0
  · exact h0 ▸ 𝔭.zero_mem
  have ha0' : (a : Ω) ≠ 0 := fun e => ha0 (Subtype.ext e)
  obtain ⟨n, hn⟩ := h.2 π (fun e => h0 (Subtype.ext e)) ((O.valuation_lt_one_iff π).mp hπ) (a : Ω)⁻¹
  refine prime.mem_of_pow_mem n ?_
  have : π ^ n = ⟨_, hn⟩ * a := Subtype.ext (by simp [ha0'])
  exact this ▸ 𝔭.mul_mem_left _ ha

theorem IsRankOne.isOpenImmersion (h : IsRankOne O) : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O Ω))) := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ O := by
    by_contra! H
    exact h.1 (_root_.eq_top_iff.mpr fun x _ => H x)
  have x0 : x ≠ 0 := by
    rintro rfl
    exact hx O.zero_mem
  have mem : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have lt : O.valuation x⁻¹ < 1 := by
    by_contra! H
    exact hx (by simpa using RankOne.inv_mem_of_one_le H)
  have : IsLocalization.Away (⟨x⁻¹, mem⟩ : O) Ω := by
    refine IsLocalization.Away.mk _ (inv_ne_zero x0).isUnit (fun s => ?_) fun a b e => ⟨0, ?_⟩
    · obtain ⟨n, hn⟩ := h.2 x⁻¹ (inv_ne_zero x0) lt s
      exact ⟨n, ⟨_, hn⟩, mul_comm _ _⟩
    · rw [IsFractionRing.injective O Ω e]
  exact IsOpenImmersion.of_isLocalization (⟨x⁻¹, mem⟩ : O)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
