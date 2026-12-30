import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.IntegralMatrixReduction
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.IwahoriFactorisation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace ResidueFieldSmallEntries
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem lt_one_le (z : DefiniteUnitaryGroup.Ew E u) (h : Valued.v z < 1) : Valued.v z ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : Valued.v z = 0
  · rw [h0]; exact zero_le
  rw [← WithZero.exp_log h0] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  exact WithZero.exp_le_exp.2 (by omega)

theorem l_prime (hd : DegOne u l) : l.Prime := by
  have := DefiniteUnitaryGroup.res_fin u
  let _ := Fintype.ofFinite (ResidueField (u.adicCompletionIntegers E))
  have hc : Nat.card (ResidueField (u.adicCompletionIntegers E)) = l := by
    rw [AutomorphyLiftingStatement.card_res u, ← hd.1, UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨n, hp, hn⟩ := FiniteField.card (ResidueField (u.adicCompletionIntegers E))
    (ringChar (ResidueField (u.adicCompletionIntegers E)))
  set p := ringChar (ResidueField (u.adicCompletionIntegers E))
  have hlp : l = p ^ (n : ℕ) := by rw [← hc, Nat.card_eq_fintype_card, hn]
  have hres : residue (u.adicCompletionIntegers E) (p : u.adicCompletionIntegers E) = 0 := by
    rw [map_natCast]; exact ringChar.Nat.cast_ringChar
  have hnu : ¬ IsUnit (p : u.adicCompletionIntegers E) := by
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, ← residue_eq_zero_iff]; exact hres
  have hv1 : Valued.v ((p : u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) ≠ 1 := fun h =>
    hnu ((HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).2 h)
  have hvp : Valued.v (p : DefiniteUnitaryGroup.Ew E u) < 1 := by
    have h1 := IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat (u := u) p
    refine lt_of_le_of_ne h1 ?_
    simpa using hv1
  have hl2 := hd.2
  rw [hlp, Nat.cast_pow, map_pow] at hl2
  have h0 : Valued.v (p : DefiniteUnitaryGroup.Ew E u) ≠ 0 := fun h => by
    rw [h, zero_pow n.ne_zero] at hl2; exact WithZero.exp_ne_zero hl2.symm
  rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.exp_inj] at hl2
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hvp
  have hn1 : (n : ℕ) = 1 := by
    have := n.2
    simp only [nsmul_eq_mul] at hl2
    nlinarith
  rw [hlp, hn1, pow_one]; exact hp

theorem nat_small (hd : DegOne u l) {a : ℕ} (ha : a < l) (h : Valued.v (a : DefiniteUnitaryGroup.Ew E u) < 1) : a = 0 := by
  have h1 := IwahoriModel.DiagonalLatticeDivisibility.int_dvd hd (l_prime hd) 1 (a : ℤ) (by push_cast; simpa using lt_one_le _ h)
  rw [pow_one, Int.natCast_dvd_natCast] at h1
  exact Nat.eq_zero_of_dvd_of_lt h1 ha

theorem nat_eq (hd : DegOne u l) {a b : ℕ} (ha : a < l) (hb : b < l)
    (h : Valued.v ((a : DefiniteUnitaryGroup.Ew E u) - b) < 1) : a = b := by
  rcases le_total a b with hab | hab
  · have : b - a = 0 := nat_small hd (by omega) (by
      rw [Valuation.map_sub_swap] at h; rwa [Nat.cast_sub hab])
    omega
  · have : a - b = 0 := nat_small hd (by omega) (by rwa [Nat.cast_sub hab])
    omega

theorem rep (hd : DegOne u l) (z : DefiniteUnitaryGroup.Ew E u) (hz : Valued.v z ≤ 1) :
    ∃ n : Fin l, Valued.v (z - ((n.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) < 1 := by
  have hp := l_prime hd
  obtain ⟨n, c', e⟩ := IwahoriModel.DegreeOnePlaceValuation.approx hd hp (⟨z, hz⟩ : u.adicCompletionIntegers E) 1
  have e' : z = (n : DefiniteUnitaryGroup.Ew E u) + l * (c' : DefiniteUnitaryGroup.Ew E u) := by
    have := congrArg Subtype.val e; simpa using this
  have hn : (n : DefiniteUnitaryGroup.Ew E u) = ((n % l : ℕ) : DefiniteUnitaryGroup.Ew E u) + l * ((n / l : ℕ) : DefiniteUnitaryGroup.Ew E u) := by
    exact_mod_cast (Nat.mod_add_div n l).symm
  refine ⟨⟨n % l, Nat.mod_lt _ hp.pos⟩, ?_⟩
  have : z - ((n % l : ℕ) : DefiniteUnitaryGroup.Ew E u) = (l : DefiniteUnitaryGroup.Ew E u) * (((n / l : ℕ) : DefiniteUnitaryGroup.Ew E u) + c') := by
    rw [e', hn]; ring
  simp only
  rw [this, map_mul, hd.2]
  have h2 : Valued.v (((n / l : ℕ) : DefiniteUnitaryGroup.Ew E u) + c') ≤ 1 :=
    (Valuation.map_add _ _ _).trans (max_le (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _) c'.2)
  calc WithZero.exp (-1 : ℤ) * Valued.v (((n / l : ℕ) : DefiniteUnitaryGroup.Ew E u) + c') ≤ WithZero.exp (-1 : ℤ) * 1 :=
        by gcongr
    _ < 1 := by rw [mul_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem valued_mul_lt_one_of_le_of_lt {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a ≤ 1) (hb : Valued.v b < 1) : Valued.v (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt hb

theorem valued_mul_lt_one_of_lt_of_le {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a < 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) < 1 := by
  rw [mul_comm]; exact valued_mul_lt_one_of_le_of_lt hb ha

theorem int_mul {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem valued_sum_lt_one {ι : Type} {s : Finset ι} {f : ι → DefiniteUnitaryGroup.Ew E u} (h : ∀ i ∈ s, Valued.v (f i) < 1) :
    Valued.v (∑ i ∈ s, f i) < 1 := Valuation.map_sum_lt _ one_ne_zero h

theorem int_sum {ι : Type} {s : Finset ι} {f : ι → DefiniteUnitaryGroup.Ew E u} (h : ∀ i ∈ s, Valued.v (f i) ≤ 1) :
    Valued.v (∑ i ∈ s, f i) ≤ 1 := Valuation.map_sum_le _ h

theorem valued_sub_lt_one₂ {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : Valued.v (a - b) < 1 :=
  (Valuation.map_sub _ _ _).trans_lt (max_lt ha hb)

theorem valued_add_lt_one₃ {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : Valued.v (a + b) < 1 :=
  (Valuation.map_add _ _ _).trans_lt (max_lt ha hb)

theorem int_sub {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a - b) ≤ 1 :=
  (Valuation.map_sub _ _ _).trans (max_le ha hb)

theorem inv_int_iff (hd : DegOne u l) (z : DefiniteUnitaryGroup.Ew E u) : Valued.v ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * z) ≤ 1 ↔ Valued.v z < 1 := by
  rw [map_mul, map_inv₀, hd.2]
  constructor
  · intro h
    have : WithZero.exp (-1 : ℤ) * ((WithZero.exp (-1 : ℤ))⁻¹ * Valued.v z) ≤ WithZero.exp (-1 : ℤ) * 1 := by gcongr
    rw [← mul_assoc, mul_inv_cancel₀ (WithZero.exp_ne_zero), one_mul, mul_one] at this
    exact this.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  · intro h
    have : (WithZero.exp (-1 : ℤ))⁻¹ * Valued.v z ≤ (WithZero.exp (-1 : ℤ))⁻¹ * WithZero.exp (-1 : ℤ) := by
      gcongr; exact lt_one_le z h
    rwa [inv_mul_cancel₀ (WithZero.exp_ne_zero)] at this

theorem valued_prime_mul_lt_one₂ (hd : DegOne u l) {z : DefiniteUnitaryGroup.Ew E u} (hz : Valued.v z ≤ 1) : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) * z) < 1 :=
  valued_mul_lt_one_of_lt_of_le (by rw [hd.2, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega) hz

end ResidueFieldSmallEntries
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace ConjugateLatticeStabilizer

theorem doubleCosetOperator_eq_sum_representatives {G A T : Type} [Group G] [AddCommGroup A] [Fintype T] (H : Subgroup G) (g : G) (t : T → G)
    (ht : ∀ N, t N ∈ H) (hinj : ∀ N N', g⁻¹ * ((t N)⁻¹ * t N') * g ∈ H → N = N')
    (hsurj : ∀ h ∈ H, ∃ N, g⁻¹ * ((t N)⁻¹ * h) * g ∈ H) (f : G → A) (hf : IsRightInvariantUnder H f) (x : G) :
    doubleCosetOperator₄ H H g f x = ∑ N, f (x * (t N * g)) := by
  have hb : Set.BijOn (fun N => ((t N * g : G) : G ⧸ H)) Set.univ (MulAction.orbit H (g : G ⧸ H)) := by
    refine ⟨fun N _ => ⟨⟨t N, ht N⟩, rfl⟩, fun N _ N' _ e => hinj N N' ?_, fun c hc => ?_⟩
    · have := QuotientGroup.eq.1 e
      convert this using 1; group
    · obtain ⟨⟨h, hh⟩, rfl⟩ := hc
      obtain ⟨N, hN⟩ := hsurj h hh
      refine ⟨N, trivial, ?_⟩
      show ((t N * g : G) : G ⧸ H) = ((h * g : G) : G ⧸ H)
      refine QuotientGroup.eq.2 ?_
      convert hN using 1; group
  unfold doubleCosetOperator₄
  rw [← finsum_mem_eq_of_bijOn _ hb (fun _ _ => rfl), finsum_mem_univ, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun N _ => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H (t N * g)
  rw [hk, ← mul_assoc, hf _ _ k.2]

variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem conj_val (e : Fin (2 * Rank.r) → ℤ) (k : LocalGL₃ u) (x y : Ixh) :
    ((diagonalPrimePowers u l hl e)⁻¹ * k * diagonalPrimePowers u l hl e).val x y = (l : DefiniteUnitaryGroup.Ew E u) ^ (-e x) * k.val x y * (l : DefiniteUnitaryGroup.Ew E u) ^ (e y) := by
  show (Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ (-e i)) * k.val * Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ (e i))) x y = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem conj_val' (e : Fin (2 * Rank.r) → ℤ) (k : LocalGL₃ u) (x y : Ixh) :
    (diagonalPrimePowers u l hl e * k * (diagonalPrimePowers u l hl e)⁻¹).val x y = (l : DefiniteUnitaryGroup.Ew E u) ^ (e x) * k.val x y * (l : DefiniteUnitaryGroup.Ew E u) ^ (-e y) := by
  show (Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ (e i)) * k.val * Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ (-e i))) x y = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem valued_zpow_mul_mul_zpow (hd : DegOne u l) (a b : ℤ) (z : DefiniteUnitaryGroup.Ew E u) :
    Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ a * z * (l : DefiniteUnitaryGroup.Ew E u) ^ b) = WithZero.exp (-(a + b)) * Valued.v z := by
  rw [map_mul, map_mul, map_zpow₀, map_zpow₀, hd.2, ← WithZero.exp_zsmul, ← WithZero.exp_zsmul]
  rw [mul_comm _ (Valued.v z), mul_assoc, ← WithZero.exp_add, mul_comm]
  congr 2; simp; ring

theorem e1_iff (w : WithZero (Multiplicative ℤ)) : WithZero.exp (1 : ℤ) * w ≤ 1 ↔ w < 1 := by
  by_cases h0 : w = 0
  · simp [h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]
  omega

theorem e2 {m : ℤ} (hm : m ≤ 0) {w : WithZero (Multiplicative ℤ)} (hw : w ≤ 1) : WithZero.exp m * w ≤ 1 := by
  have : WithZero.exp m ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact hm
  exact mul_le_one' this hw

theorem e3 {m : ℤ} (hm : m ≤ 0) {w : WithZero (Multiplicative ℤ)} (hw : w < 1) : WithZero.exp m * w < 1 := by
  have : WithZero.exp m ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact hm
  exact (mul_le_of_le_one_left' this).trans_lt hw

theorem mem_conj (d k : LocalGL₃ u) : k ∈ (KLf u).map (MulAut.conj d).toMonoidHom ↔ d⁻¹ * k * d ∈ KLf u := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨k', hk', rfl⟩
    convert hk' using 1
    simp [MulAut.conj_apply]; group
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply]; group⟩

theorem det_conj (d k : LocalGL₃ u) : (d⁻¹ * k * d).val.det = k.val.det := by
  have h : (d⁻¹).val.det * d.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
  calc (d⁻¹).val.det * k.val.det * d.val.det = k.val.det * ((d⁻¹).val.det * d.val.det) := by ring
    _ = _ := by rw [h, mul_one]

theorem inv_conj_mem_maximalCompact_iff {k : LocalGL₃ u} (hk : k ∈ KLf u) (d : LocalGL₃ u) : d⁻¹ * k * d ∈ KLf u ↔ UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (d⁻¹ * k * d).val := by
  refine ⟨fun h => (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 h).1, fun h => UnitarySimilitudeShimura.L2.mem_K_of h ?_⟩
  rw [det_conj]; exact UnitarySimilitudeShimura.CC.v_det_K hk

theorem conj_mem_maximalCompact_iff {k : LocalGL₃ u} (hk : k ∈ KLf u) (d : LocalGL₃ u) : d * k * d⁻¹ ∈ KLf u ↔ UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (d * k * d⁻¹).val := by
  have := inv_conj_mem_maximalCompact_iff hk d⁻¹
  rwa [inv_inv] at this

end ConjugateLatticeStabilizer
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace UpperLowerUnipotentMembership
open ResidueFieldSmallEntries ConjugateLatticeStabilizer
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem vertex_matrix_conj_apply (b : ℕ) (k : LocalGL₃ u) (x y : Ixh) : ((dlt u l hl b)⁻¹ * k * dlt u l hl b).val x y =
    (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if x.val < b then 0 else 1 : ℤ)) * k.val x y * (l : DefiniteUnitaryGroup.Ew E u) ^ (if y.val < b then 0 else 1 : ℤ) :=
  conj_val _ k x y

theorem lam_val (j : ℕ) (k : LocalGL₃ u) (x y : Ixh) : ((lam u l hl j)⁻¹ * k * lam u l hl j).val x y =
    (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if x.val < j then 1 else 0 : ℤ)) * k.val x y * (l : DefiniteUnitaryGroup.Ew E u) ^ (if y.val < j then 1 else 0 : ℤ) :=
  conj_val _ k x y

theorem lam_val' (j : ℕ) (k : LocalGL₃ u) (x y : Ixh) : (lam u l hl j * k * (lam u l hl j)⁻¹).val x y =
    (l : DefiniteUnitaryGroup.Ew E u) ^ (if x.val < j then 1 else 0 : ℤ) * k.val x y * (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if y.val < j then 1 else 0 : ℤ)) :=
  conj_val' _ k x y

theorem valued_entry_le_one_of_mem_maximalCompact {k : LocalGL₃ u} (hk : k ∈ KLf u) (x y : Ixh) : Valued.v (k.val x y) ≤ 1 := (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hk).1 x y

theorem intM_dlt_conj_iff (hd : DegOne u l) {k : LocalGL₃ u} (hk : k ∈ KLf u) (b : ℕ) :
    UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ ((dlt u l hl b)⁻¹ * k * dlt u l hl b).val ↔
      ∀ x y : Ixh, y.val < b → b ≤ x.val → Valued.v (k.val x y) < 1 := by
  constructor
  · intro h x y hy hx
    have := h x y
    rw [vertex_matrix_conj_apply, valued_zpow_mul_mul_zpow hd] at this
    rw [if_neg (by omega), if_pos hy] at this
    exact (e1_iff _).1 (by simpa using this)
  · intro h x y
    rw [vertex_matrix_conj_apply, valued_zpow_mul_mul_zpow hd]
    by_cases hxy : y.val < b ∧ b ≤ x.val
    · rw [if_neg (by omega), if_pos hxy.1]
      exact (e1_iff _).2 (by simpa using h x y hxy.1 hxy.2) |>.trans_eq' (by simp)
    · refine e2 ?_ (valued_entry_le_one_of_mem_maximalCompact hk x y)
      split_ifs <;> omega

theorem mem_parahoricSubgroup₃ (hd : DegOne u l) (S : Set ℕ) (k : LocalGL₃ u) : k ∈ ParahoricSubgroup u l hl S ↔
    k ∈ KLf u ∧ ∀ b ∈ S, ∀ x y : Ixh, y.val < b → b ≤ x.val → Valued.v (k.val x y) < 1 := by
  unfold ParahoricSubgroup
  rw [Subgroup.mem_inf]
  simp only [Subgroup.mem_iInf]
  refine and_congr_right fun hk => forall₂_congr fun b _ => ?_
  rw [mem_conj, inv_conj_mem_maximalCompact_iff hk, intM_dlt_conj_iff hd hk]

theorem valued_lower_left_lt_one_of_mem_parahoric (hd : DegOne u l) {S : Set ℕ} {j : ℕ} (hj : IsLevelVertex S j) {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S)
    (x y : Ixh) (hy : y.val < j) (hx : j ≤ x.val) : Valued.v (k.val x y) < 1 := by
  rcases hj with rfl | rfl | ⟨hjS, -⟩
  · omega
  · exact absurd x.2 (by omega)
  · exact ((mem_parahoricSubgroup₃ hd S k).1 hk).2 j hjS x y hy hx

theorem upperBlockUnipotent_val (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : (upU j M).val = 1 + cutMatrix j M := rfl
theorem upperBlockUnipotent_inv_val (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : ((upU j M)⁻¹).val = 1 - cutMatrix j M := rfl
theorem lowerBlockUnipotent_val (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : (lowerBlockUnipotent₂ j M).val = (1 + cutMatrix j M)ᵀ := rfl
theorem lowerBlockUnipotent_inv_val (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : ((lowerBlockUnipotent₂ j M)⁻¹).val = (1 - cutMatrix j M)ᵀ := rfl

theorem valued_cutMatrix_le_one {j : ℕ} {M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u} (hM : ∀ p, Valued.v (M p) ≤ 1) (x y : Ixh) :
    Valued.v (cutMatrix j M x y) ≤ 1 := by
  unfold cutMatrix; rw [Matrix.of_apply]; split_ifs
  · exact hM _
  · simp

theorem one_int (x y : Ixh) : Valued.v ((1 : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) x y) ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem upperBlockUnipotent_mem_parahoric (hd : DegOne u l) (S : Set ℕ) {j : ℕ} {M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u} (hM : ∀ p, Valued.v (M p) ≤ 1) :
    upU j M ∈ ParahoricSubgroup u l hl S := by
  refine (mem_parahoricSubgroup₃ hd S _).2 ⟨UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun x y => ?_, fun x y => ?_⟩, fun b _ x y hy hx => ?_⟩
  · rw [upperBlockUnipotent_val, Matrix.add_apply]; exact (Valuation.map_add _ _ _).trans (max_le (one_int x y) (valued_cutMatrix_le_one hM x y))
  · rw [upperBlockUnipotent_inv_val, Matrix.sub_apply]; exact int_sub (one_int x y) (valued_cutMatrix_le_one hM x y)
  · rw [upperBlockUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (fun e => by subst e; omega)]
    unfold cutMatrix; rw [Matrix.of_apply, dif_neg (fun h => by omega)]; simp

theorem lowerBlockUnipotent_mem_parahoric (hd : DegOne u l) (S : Set ℕ) {j : ℕ} {M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u} (hM : ∀ p, Valued.v (M p) < 1) :
    lowerBlockUnipotent₂ j M ∈ ParahoricSubgroup u l hl S := by
  have hM' : ∀ p, Valued.v (M p) ≤ 1 := fun p => (hM p).le
  refine (mem_parahoricSubgroup₃ hd S _).2 ⟨UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun x y => ?_, fun x y => ?_⟩, fun b _ x y hy hx => ?_⟩
  · rw [lowerBlockUnipotent_val, Matrix.transpose_apply, Matrix.add_apply]
    exact (Valuation.map_add _ _ _).trans (max_le (one_int y x) (valued_cutMatrix_le_one hM' y x))
  · rw [lowerBlockUnipotent_inv_val, Matrix.transpose_apply, Matrix.sub_apply]; exact int_sub (one_int y x) (valued_cutMatrix_le_one hM' y x)
  · rw [lowerBlockUnipotent_val, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply_ne (fun e => by subst e; omega), zero_add]
    unfold cutMatrix; rw [Matrix.of_apply]; split_ifs
    · exact hM _
    · simp

end UpperLowerUnipotentMembership
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace LambdaCosetDecomposition
open ResidueFieldSmallEntries ConjugateLatticeStabilizer UpperLowerUnipotentMembership
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

def coordProjectionGe (j : ℕ) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u) := Matrix.diagonal fun c => if j ≤ c.val then 1 else 0
def coordProjectionLt (j : ℕ) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u) := Matrix.diagonal fun c => if j ≤ c.val then 0 else 1

theorem prj_add (j : ℕ) : coordProjectionLt (u := u) j + coordProjectionGe j = 1 := by
  unfold coordProjectionGe coordProjectionLt
  rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1; funext c; split_ifs <;> simp

theorem key_id (C M M' P Q : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (hM : M' * M = 1) (hPQ : Q + P = 1) :
    (1 - C) * M = M * Q + M * P * M' * Q * M - (C - M * P * M' * P) * M := by
  calc (1 - C) * M = M * (Q + P) - C * M := by rw [hPQ, mul_one, sub_mul, one_mul]
    _ = M * Q + M * P * (M' * ((Q + P) * M)) - C * M := by simp only [hPQ, one_mul, hM, mul_one]; rw [← mul_add, hPQ, mul_one]
    _ = _ := by noncomm_ring

theorem cutMatrix_at_pair {j : ℕ} (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) (p : PairAcrossCut j) : cutMatrix j M p.1.1 p.1.2 = M p := by
  unfold cutMatrix; rw [Matrix.of_apply, dif_pos p.2]

theorem cutMatrix_of_not_across {j : ℕ} (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) {x c : Ixh} (h : ¬ (x.val < j ∧ j ≤ c.val)) : cutMatrix j M x c = 0 := by
  unfold cutMatrix; rw [Matrix.of_apply, dif_neg h]

theorem mix_small (hd : DegOne u l) {S : Set ℕ} {j : ℕ} (hj : IsLevelVertex S j) {M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)}
    (hM : ∀ x y, Valued.v (M x y) ≤ 1) {h' : LocalGL₃ u} (hh' : h' ∈ ParahoricSubgroup u l hl S) (x c : Ixh) :
    Valued.v ((M * coordProjectionGe j * h'.val * coordProjectionLt j : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) x c) < 1 := by
  unfold coordProjectionLt; rw [Matrix.mul_diagonal]
  by_cases hc : j ≤ c.val
  · rw [if_pos hc, mul_zero, map_zero]; exact zero_lt_one
  rw [if_neg hc, mul_one, Matrix.mul_apply]
  refine valued_sum_lt_one fun d _ => ?_
  unfold coordProjectionGe; rw [Matrix.mul_diagonal]
  by_cases hdj : j ≤ d.val
  · rw [if_pos hdj, mul_one]; exact valued_mul_lt_one_of_le_of_lt (hM x d) (valued_lower_left_lt_one_of_mem_parahoric hd hj hh' d c (by omega) hdj)
  · rw [if_neg hdj, mul_zero, zero_mul, map_zero]; exact zero_lt_one

theorem valued_mul_coordProjectionGe_mul_le_one {M M' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM : ∀ x y, Valued.v (M x y) ≤ 1)
    (hM' : ∀ x y, Valued.v (M' x y) ≤ 1) (j : ℕ) (x c : Ixh) : Valued.v ((M * coordProjectionGe j * M' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) x c) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine int_sum fun d _ => int_mul ?_ (hM' d c)
  unfold coordProjectionGe; rw [Matrix.mul_diagonal]
  exact int_mul (hM x d) (by split_ifs <;> simp)

theorem cutMatrix_of_across {j : ℕ} (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) {x c : Ixh} (h : x.val < j ∧ j ≤ c.val) :
    cutMatrix j M x c = M ⟨(x, c), h⟩ := by
  unfold cutMatrix; rw [Matrix.of_apply, dif_pos h]

theorem mul_coordProjectionGe_apply (X : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (j : ℕ) (a c : Ixh) :
    (X * coordProjectionGe j : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a c = X a c * (if j ≤ c.val then 1 else 0) := by
  unfold coordProjectionGe; exact Matrix.mul_diagonal _ _ _ _

theorem mul_coordProjectionLt_apply (X : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (j : ℕ) (a c : Ixh) :
    (X * coordProjectionLt j : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a c = X a c * (if j ≤ c.val then 0 else 1) := by
  unfold coordProjectionLt; exact Matrix.mul_diagonal _ _ _ _

theorem cos_lam (hd : DegOne u l) {S : Set ℕ} {j : ℕ} (hj : IsLevelVertex S j) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (ParahoricSubgroup u l hl S) f) (x : LocalGL₃ u) :
    doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j) f x = ∑ N : PairAcrossCut j → Fin l, f (x * upR u l hl j N) := by
  have ht : ∀ N : PairAcrossCut j → Fin l, upU j (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) ∈ ParahoricSubgroup u l hl S :=
    fun N => upperBlockUnipotent_mem_parahoric hd S (fun p => IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _)
  have e : ∀ N : PairAcrossCut j → Fin l, upR u l hl j N = upU j (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) * lam u l hl j :=
    fun N => rfl
  rw [doubleCosetOperator_eq_sum_representatives (G := LocalGL₃ u) (A := A) (T := PairAcrossCut j → Fin l) (ParahoricSubgroup u l hl S) (lam u l hl j) (fun N => upU j (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u))) ht ?_ ?_ f hf x]
  · exact Finset.sum_congr rfl fun N _ => rfl
  · intro N N' h
    have hK := ((mem_parahoricSubgroup₃ hd S _).1 h).1
    funext p; apply Fin.ext
    refine nat_eq hd (N p).2 (N' p).2 ?_
    have h1 := (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hK).1 p.1.1 p.1.2
    rw [lam_val, valued_zpow_mul_mul_zpow hd, if_pos p.2.1, if_neg (by have := p.2.2; omega)] at h1
    rw [show -(-(1:ℤ) + 0) = 1 by norm_num] at h1
    have h2 := (e1_iff _).1 h1
    rw [Units.val_mul, upperBlockUnipotent_inv_val, upperBlockUnipotent_val, sub_mul, one_mul, mul_add, mul_one, cutMatrix_mul_cutMatrix, add_zero,
      Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne (fun e => by have := p.2; rw [e] at this; omega),
      zero_add, cutMatrix_at_pair, cutMatrix_at_pair] at h2
    rwa [Valuation.map_sub_swap]
  · intro h hh
    have hhK := ((mem_parahoricSubgroup₃ hd S _).1 hh).1
    have hh' : h⁻¹ ∈ ParahoricSubgroup u l hl S := inv_mem hh
    have hMi : ∀ a b, Valued.v (h.val a b) ≤ 1 := valued_entry_le_one_of_mem_maximalCompact hhK
    have hM'i : ∀ a b, Valued.v ((h⁻¹).val a b) ≤ 1 := valued_entry_le_one_of_mem_maximalCompact ((mem_parahoricSubgroup₃ hd S _).1 hh').1
    choose N hN using fun p : PairAcrossCut j => rep hd _ (valued_mul_coordProjectionGe_mul_le_one hMi hM'i j p.1.1 p.1.2)
    refine ⟨N, ?_⟩
    have hk := mul_mem (inv_mem (ht N)) hh
    obtain ⟨hkK, hkS⟩ := (mem_parahoricSubgroup₃ hd S _).1 hk
    have key : ∀ a b : Ixh, a.val < j → j ≤ b.val →
        Valued.v (((upU j (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)))⁻¹ * h).val a b) < 1 := by
      intro a b ha hb
      rw [Units.val_mul, upperBlockUnipotent_inv_val, key_id _ h.val (h⁻¹).val (coordProjectionGe j) (coordProjectionLt j) (Units.inv_mul h) (prj_add j),
        Matrix.sub_apply, Matrix.add_apply, mul_coordProjectionLt_apply, if_pos hb, mul_zero, zero_add]
      refine valued_sub_lt_one₂ ?_ ?_
      · rw [Matrix.mul_apply]; exact valued_sum_lt_one fun c _ => valued_mul_lt_one_of_lt_of_le (mix_small hd hj hMi hh' a c) (hMi c b)
      · rw [Matrix.mul_apply]; refine valued_sum_lt_one fun c _ => valued_mul_lt_one_of_lt_of_le ?_ (hMi c b)
        rw [Matrix.sub_apply, mul_coordProjectionGe_apply]
        by_cases hc : j ≤ c.val
        · rw [if_pos hc, mul_one, cutMatrix_of_across _ ⟨ha, hc⟩, Valuation.map_sub_swap]
          exact hN ⟨(a, c), ha, hc⟩
        · rw [if_neg hc, mul_zero, cutMatrix_of_not_across _ (fun h => hc h.2), sub_zero, map_zero]; exact zero_lt_one
    refine (mem_parahoricSubgroup₃ hd S _).2 ⟨(inv_conj_mem_maximalCompact_iff hkK _).2 fun a b => ?_, fun b' hb' a b hb ha => ?_⟩
    · rw [lam_val, valued_zpow_mul_mul_zpow hd]
      by_cases hab : a.val < j ∧ j ≤ b.val
      · rw [if_pos hab.1, if_neg (by omega)]
        exact ((e1_iff _).2 (key a b hab.1 hab.2)).trans_eq' (by simp)
      · exact e2 (by split_ifs <;> omega) (valued_entry_le_one_of_mem_maximalCompact hkK a b)
    · rw [lam_val, valued_zpow_mul_mul_zpow hd]
      exact e3 (by split_ifs <;> omega) (hkS b' hb' a b hb ha)

end LambdaCosetDecomposition
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace LambdaInverseCosetDecomposition
open ResidueFieldSmallEntries ConjugateLatticeStabilizer UpperLowerUnipotentMembership LambdaCosetDecomposition
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem valued_inv_natCast_mul (hd : DegOne u l) (z : DefiniteUnitaryGroup.Ew E u) :
    Valued.v ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * z) = WithZero.exp (1 : ℤ) * Valued.v z := by
  rw [map_mul, map_inv₀, hd.2, ← WithZero.exp_neg, neg_neg]

theorem valued_mul_coordProjectionLt_mul_lt_one (hd : DegOne u l) {S : Set ℕ} {j : ℕ} (hj : IsLevelVertex S j) {h : LocalGL₃ u} (hh : h ∈ ParahoricSubgroup u l hl S)
    {M' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM' : ∀ x y, Valued.v (M' x y) ≤ 1) {x : Ixh} (hx : j ≤ x.val) (c : Ixh) :
    Valued.v ((h.val * coordProjectionLt j * M' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) x c) < 1 := by
  rw [Matrix.mul_apply]
  refine valued_sum_lt_one fun d _ => valued_mul_lt_one_of_lt_of_le ?_ (hM' d c)
  rw [mul_coordProjectionLt_apply]
  by_cases hd' : j ≤ d.val
  · rw [if_pos hd', mul_zero, map_zero]; exact zero_lt_one
  · rw [if_neg hd', mul_one]; exact valued_lower_left_lt_one_of_mem_parahoric hd hj hh x d (by omega) hx

theorem doubleCosetOperator_lambda_inv_eq_sum (hd : DegOne u l) {S : Set ℕ} {j : ℕ} (hj : IsLevelVertex S j) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (ParahoricSubgroup u l hl S) f) (x : LocalGL₃ u) :
    doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j)⁻¹ f x = ∑ N : PairAcrossCut j → Fin l, f (x * loR u l hl j N) := by
  have ht : ∀ N : PairAcrossCut j → Fin l,
      lowerBlockUnipotent₂ j (fun p => (l : DefiniteUnitaryGroup.Ew E u) * (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) ∈ ParahoricSubgroup u l hl S :=
    fun N => lowerBlockUnipotent_mem_parahoric hd S (fun p => valued_prime_mul_lt_one₂ hd (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _))
  rw [doubleCosetOperator_eq_sum_representatives (G := LocalGL₃ u) (A := A) (T := PairAcrossCut j → Fin l) (ParahoricSubgroup u l hl S) (lam u l hl j)⁻¹
    (fun N => lowerBlockUnipotent₂ j (fun p => (l : DefiniteUnitaryGroup.Ew E u) * (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u))) ht ?_ ?_ f hf x]
  · exact Finset.sum_congr rfl fun N _ => rfl
  · intro N N' h
    rw [inv_inv] at h
    funext p; apply Fin.ext
    refine nat_eq hd (N p).2 (N' p).2 ?_
    have h1 := valued_lower_left_lt_one_of_mem_parahoric hd hj h p.1.2 p.1.1 p.2.1 p.2.2
    rw [lam_val', valued_zpow_mul_mul_zpow hd, if_neg (by have := p.2.2; omega), if_pos p.2.1] at h1
    rw [Units.val_mul, lowerBlockUnipotent_inv_val, lowerBlockUnipotent_val, ← Matrix.transpose_mul, Matrix.transpose_apply, mul_sub, mul_one, add_mul,
      one_mul, cutMatrix_mul_cutMatrix, add_zero, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply_ne (fun e => by have := p.2; rw [e] at this; omega), zero_add, zero_add, cutMatrix_at_pair, cutMatrix_at_pair, ← mul_sub,
      map_mul, hd.2, ← mul_assoc, ← WithZero.exp_add] at h1
    rw [Valuation.map_sub_swap]
    simpa using h1
  · intro h hh
    rw [inv_inv]
    have hhK := ((mem_parahoricSubgroup₃ hd S _).1 hh).1
    have hh' : h⁻¹ ∈ ParahoricSubgroup u l hl S := inv_mem hh
    have hMi : ∀ a b, Valued.v (h.val a b) ≤ 1 := valued_entry_le_one_of_mem_maximalCompact hhK
    have hM'i : ∀ a b, Valued.v ((h⁻¹).val a b) ≤ 1 := valued_entry_le_one_of_mem_maximalCompact ((mem_parahoricSubgroup₃ hd S _).1 hh').1
    have hR : ∀ p : PairAcrossCut j, Valued.v ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ *
        (h.val * coordProjectionLt j * (h⁻¹).val : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) p.1.2 p.1.1) ≤ 1 :=
      fun p => (inv_int_iff hd _).2 (valued_mul_coordProjectionLt_mul_lt_one hd hj hh hM'i p.2.2 _)
    choose N hN using fun p : PairAcrossCut j => rep hd _ (hR p)
    refine ⟨N, ?_⟩
    have hk := mul_mem (inv_mem (ht N)) hh
    obtain ⟨hkK, hkS⟩ := (mem_parahoricSubgroup₃ hd S _).1 hk
    have key : ∀ a b : Ixh, b.val < j → j ≤ a.val → Valued.v ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ *
        ((lowerBlockUnipotent₂ j (fun p => (l : DefiniteUnitaryGroup.Ew E u) * (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)))⁻¹ * h).val a b) < 1 := by
      intro a b hb ha
      rw [Units.val_mul, lowerBlockUnipotent_inv_val, Matrix.transpose_sub, Matrix.transpose_one,
        key_id _ h.val (h⁻¹).val (coordProjectionLt j) (coordProjectionGe j) (Units.inv_mul h) (by rw [add_comm]; exact prj_add j),
        Matrix.sub_apply, Matrix.add_apply, mul_coordProjectionGe_apply, if_neg (by omega), mul_zero, zero_add, mul_sub]
      refine valued_sub_lt_one₂ ?_ ?_
      · rw [Matrix.mul_apply, Finset.mul_sum]
        refine valued_sum_lt_one fun c _ => ?_
        rw [mul_coordProjectionGe_apply]
        by_cases hc : j ≤ c.val
        · rw [if_pos hc, mul_one, ← mul_assoc]
          exact valued_mul_lt_one_of_le_of_lt ((inv_int_iff hd _).2 (valued_mul_coordProjectionLt_mul_lt_one hd hj hh hM'i ha c)) (valued_lower_left_lt_one_of_mem_parahoric hd hj hh c b hb hc)
        · rw [if_neg hc, mul_zero, zero_mul, mul_zero, map_zero]; exact zero_lt_one
      · rw [Matrix.mul_apply, Finset.mul_sum]
        refine valued_sum_lt_one fun c _ => ?_
        rw [← mul_assoc]
        refine valued_mul_lt_one_of_lt_of_le ?_ (hMi c b)
        rw [Matrix.sub_apply, mul_coordProjectionLt_apply, Matrix.transpose_apply]
        by_cases hc : j ≤ c.val
        · rw [if_pos hc, mul_zero, sub_zero, cutMatrix_of_not_across _ (fun h => by omega), mul_zero, map_zero]; exact zero_lt_one
        · rw [if_neg hc, mul_one, cutMatrix_of_across _ ⟨not_le.1 hc, ha⟩, mul_sub, ← mul_assoc, inv_mul_cancel₀ (IwahoriModel.DegreeOnePlaceValuation.l_ne hd),
            one_mul]
          have := hN ⟨(c, a), not_le.1 hc, ha⟩
          rwa [Valuation.map_sub_swap]
    refine (mem_parahoricSubgroup₃ hd S _).2 ⟨(conj_mem_maximalCompact_iff hkK _).2 fun a b => ?_, fun b' hb' a b hb ha => ?_⟩
    · rw [lam_val', valued_zpow_mul_mul_zpow hd]
      by_cases hab : b.val < j ∧ j ≤ a.val
      · rw [if_neg (by omega), if_pos hab.1]
        exact ((e1_iff _).2 (valued_lower_left_lt_one_of_mem_parahoric hd hj hk a b hab.1 hab.2)).trans_eq' (by simp)
      · exact e2 (by split_ifs <;> omega) (valued_entry_le_one_of_mem_maximalCompact hkK a b)
    · rw [lam_val', valued_zpow_mul_mul_zpow hd]
      by_cases hab : b.val < j ∧ j ≤ a.val
      · rw [if_neg (by omega), if_pos hab.1]
        have := key a b hab.1 hab.2
        rw [valued_inv_natCast_mul hd] at this
        exact this.trans_eq' (by simp)
      · exact e3 (by split_ifs <;> omega) (hkS b' hb' a b hb ha)

end LambdaInverseCosetDecomposition
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace OpenSubgroupFiniteOrbit
open ResidueFieldSmallEntries ConjugateLatticeStabilizer UpperLowerUnipotentMembership
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

instance neZeroTwoR : NeZero (2 * Rank.r) := ⟨by have := Rank.pos; omega⟩

def opV (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) : Set (LocalGL₃ u) :=
  {k | k ∈ KLf u ∧ ∀ b ∈ Finset.range (2 * Rank.r + 1), (dlt u l hl b)⁻¹ * k * dlt u l hl b ∈ KLf u}

theorem isOpen_identity_nhd : IsOpen (opV u l hl) := by
  have e : opV u l hl = (KLf u : Set (LocalGL₃ u)) ∩ ⋂ b ∈ Finset.range (2 * Rank.r + 1),
      (fun k : LocalGL₃ u => (dlt u l hl b)⁻¹ * k * dlt u l hl b) ⁻¹' (KLf u : Set (LocalGL₃ u)) := by
    ext k; simp [opV]
  rw [e]
  refine (UnitarySimilitudeShimura.Cg.kos_open (w := u) (N := 2 * Rank.r)).inter (isOpen_biInter_finset fun b _ => ?_)
  exact (UnitarySimilitudeShimura.Cg.kos_open (w := u) (N := 2 * Rank.r)).preimage
    (show Continuous fun k : LocalGL₃ u => (dlt u l hl b)⁻¹ * k * dlt u l hl b from (continuous_const.mul continuous_id).mul continuous_const)

theorem one_mem_identity_nhd : (1 : LocalGL₃ u) ∈ opV u l hl :=
  ⟨one_mem _, fun b _ => by rw [mul_one, inv_mul_cancel]; exact one_mem _⟩

theorem mem_parahoric_of_mem_identity_nhd (hd : DegOne u l) (S : Set ℕ) {k : LocalGL₃ u} (hk : k ∈ opV u l hl) : k ∈ ParahoricSubgroup u l hl S := by
  refine (mem_parahoricSubgroup₃ hd S k).2 ⟨hk.1, fun b _ x y hy hx => ?_⟩
  have hb : b ∈ Finset.range (2 * Rank.r + 1) := Finset.mem_range.2 (by have := x.2; omega)
  exact (intM_dlt_conj_iff hd hk.1 b).1 (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 (hk.2 b hb)).1 x y hy hx

theorem orbit_fin (hd : DegOne u l) (S S' : Set ℕ) (g : LocalGL₃ u) :
    (MulAction.orbit (ParahoricSubgroup u l hl S) (g : LocalGL₃ u ⧸ ParahoricSubgroup u l hl S')).Finite := by
  have hW : IsOpen {w : LocalGL₃ u | g⁻¹ * w * g ∈ opV u l hl} :=
    isOpen_identity_nhd.preimage (show Continuous fun w : LocalGL₃ u => g⁻¹ * w * g from (continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨t, ht⟩ := (UnitarySimilitudeShimura.ParahoricTrace₂.kos_cpt (w := u) (N := 2 * Rank.r)).elim_finite_subcover
    (fun i : KLf u => {y : LocalGL₃ u | (i : LocalGL₃ u)⁻¹ * y ∈ {w : LocalGL₃ u | g⁻¹ * w * g ∈ opV u l hl}})
    (fun i => hW.preimage (show Continuous fun y : LocalGL₃ u => (i : LocalGL₃ u)⁻¹ * y from continuous_const.mul continuous_id))
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, by
      show g⁻¹ * (y⁻¹ * y) * g ∈ opV u l hl
      rw [inv_mul_cancel, mul_one, inv_mul_cancel]; exact one_mem_identity_nhd⟩)
  refine (t.finite_toSet.image fun i : KLf u => ((i * g : LocalGL₃ u) : LocalGL₃ u ⧸ ParahoricSubgroup u l hl S')).subset ?_
  rintro _ ⟨⟨h, hh⟩, rfl⟩
  have hK : h ∈ KLf u := ((mem_parahoricSubgroup₃ hd S h).1 hh).1
  obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.1 (ht hK)
  refine ⟨i, hi, ?_⟩
  show ((i * g : LocalGL₃ u) : LocalGL₃ u ⧸ ParahoricSubgroup u l hl S') = ((h * g : LocalGL₃ u) : LocalGL₃ u ⧸ ParahoricSubgroup u l hl S')
  refine QuotientGroup.eq.2 ?_
  have := mem_parahoric_of_mem_identity_nhd (hl := hl) hd S' hmem
  convert this using 1; group

end OpenSubgroupFiniteOrbit

theorem cosU : LevelDoubleCosetDecomposition := by
  intro E _ _ u l hl hd S
  exact ⟨fun k => UpperLowerUnipotentMembership.mem_parahoricSubgroup₃ hd S k, fun S' g => OpenSubgroupFiniteOrbit.orbit_fin hd S S' g,
    fun A _ f j hj hf x => ⟨LambdaCosetDecomposition.cos_lam hd hj f hf x, LambdaInverseCosetDecomposition.doubleCosetOperator_lambda_inv_eq_sum hd hj f hf x⟩⟩

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace JumpCardinality
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem prim {ι : Type} [Fintype ι] (w : ι → DefiniteUnitaryGroup.Ew E u) (hw : w ≠ 0) :
    ∃ c : DefiniteUnitaryGroup.Ew E u, c ≠ 0 ∧ (∀ i, Valued.v (c * w i) ≤ 1) ∧ ∃ i, Valued.v (c * w i) = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h; push_neg at h; exact hw (funext h)
  haveI : Nonempty ι := ⟨j⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => Valued.v (w i)) Finset.univ_nonempty
  have hwi : w i ≠ 0 := by
    intro h0; have := hi j (Finset.mem_univ _); rw [h0, map_zero] at this
    exact hj ((Valuation.zero_iff _).1 (le_antisymm this zero_le'))
  refine ⟨(w i)⁻¹, inv_ne_zero hwi, fun k => ?_, i, by rw [inv_mul_cancel₀ hwi, map_one]⟩
  rw [map_mul, map_inv₀]
  have h1 : Valued.v (w i) ≠ 0 := (Valuation.ne_zero_iff _).2 hwi
  calc (Valued.v (w i))⁻¹ * Valued.v (w k) ≤ (Valued.v (w i))⁻¹ * Valued.v (w i) :=
        by gcongr; exact hi k (Finset.mem_univ _)
    _ = 1 := inv_mul_cancel₀ h1

theorem exists_jump_unit_coord (W : Subs u) (y : VLf u) (hy : y ∈ W) (hint : ∀ c, Valued.v (y c) ≤ 1)
    (i : Ixh) (hi : Valued.v (y i) = 1) :
    ∃ b, Jmp W b ∧ Valued.v (y b) = 1 := by
  let s := Finset.univ.filter (fun c : Ixh => Valued.v (y c) = 1)
  have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
  have hm : s.max' hs ∈ s := Finset.max'_mem _ _
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  refine ⟨s.max' hs, ⟨y, hy, hint, hm, fun c hc => lt_of_le_of_ne (hint c) fun h => ?_⟩, hm⟩
  have : c ∈ s := by simp [s, h]
  exact absurd (Finset.le_max' _ _ this) (not_le.2 hc)

theorem rank_le (W : Subs u) : Module.finrank (DefiniteUnitaryGroup.Ew E u) W ≤ (Finset.univ.filter (Jmp W)).card := by
  let J := {b : Ixh // Jmp W b}
  let f : W →ₗ[DefiniteUnitaryGroup.Ew E u] (J → DefiniteUnitaryGroup.Ew E u) :=
    { toFun := fun w b => (w : VLf u) b.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hne
    have hw0 : (w : VLf u) ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨c, hc, hint, i, hi⟩ := prim (w : VLf u) hw0
    obtain ⟨b, hb, hv⟩ := exists_jump_unit_coord W (c • (w : VLf u)) (W.smul_mem c w.2) hint i hi
    have : (w : VLf u) b = 0 := congrFun hw ⟨b, hb⟩
    simp [this] at hv
  have := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fintype_fun_eq_card] at this
  rwa [Fintype.card_subtype] at this

theorem mul_lt_one' {a b : WithZero (Multiplicative ℤ)} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 := by
  calc a * b ≤ a * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact ha

theorem mul_lt_one'' {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact mul_lt_one' hb ha

def jumpWitness (W : Subs u) (b : {b : Ixh // Jmp W b}) : W := ⟨b.2.choose, b.2.choose_spec.1⟩

theorem jumpWitness_spec (W : Subs u) (b : {b : Ixh // Jmp W b}) :
    (∀ c, Valued.v ((jumpWitness W b : VLf u) c) ≤ 1) ∧ Valued.v ((jumpWitness W b : VLf u) b.val) = 1 ∧
      ∀ c, b.val < c → Valued.v ((jumpWitness W b : VLf u) c) < 1 := b.2.choose_spec.2

theorem linearIndependent_jumpWitness (W : Subs u) : LinearIndependent (DefiniteUnitaryGroup.Ew E u) (jumpWitness W) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne; push_neg at hne
  have hg0 : g ≠ 0 := by
    obtain ⟨i, hi⟩ := hne; exact fun h => hi (congrFun h i)
  obtain ⟨c, hc, hint, i, hi⟩ := prim g hg0
  set g' := fun j => c * g j with hg'
  have hsum : ∑ j, g' j • (jumpWitness W j : VLf u) = 0 := by
    have := congrArg (fun w : W => c • (w : VLf u)) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.smul_sum, smul_smul, Submodule.coe_zero, smul_zero] at this
    exact this
  let s := Finset.univ.filter (fun j => Valued.v (g' j) = 1)
  have hs : s.Nonempty := ⟨i, by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, hg']; exact hi⟩
  set m := s.max' hs with hm
  have hms : m ∈ s := Finset.max'_mem _ _
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hms
  have hco := congrFun hsum m.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hco
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hco
  have hrest : Valued.v (∑ j ∈ Finset.univ.erase m, g' j * (jumpWitness W j : VLf u) m.val) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hjm : j ≠ m := Finset.ne_of_mem_erase hj
    rw [map_mul]
    rcases lt_or_gt_of_ne hjm with h | h
    · exact mul_lt_one'' (hint j) ((jumpWitness_spec W j).2.2 _ h)
    · refine mul_lt_one' (lt_of_le_of_ne (hint j) fun h1 => ?_) ((jumpWitness_spec W j).1 _)
      have : j ∈ s := by simp [s, h1]
      exact absurd (Finset.le_max' _ _ this) (not_le.2 h)
  have hlead : Valued.v (g' m * (jumpWitness W m : VLf u) m.val) = 1 := by
    rw [map_mul, hms, (jumpWitness_spec W m).2.1, one_mul]
  have := Valuation.map_add_eq_of_lt_left (Valued.v) (x := g' m * (jumpWitness W m : VLf u) m.val)
    (y := ∑ j ∈ Finset.univ.erase m, g' j * (jumpWitness W j : VLf u) m.val) (by rw [hlead]; exact hrest)
  rw [hco, map_zero, hlead] at this
  exact zero_ne_one this

theorem card_le (W : Subs u) : (Finset.univ.filter (Jmp W)).card ≤ Module.finrank (DefiniteUnitaryGroup.Ew E u) W := by
  have := (linearIndependent_jumpWitness W).fintype_card_le_finrank
  rwa [Fintype.card_subtype] at this

theorem card_eq (W : Subs u) : (Finset.univ.filter (Jmp W)).card = Module.finrank (DefiniteUnitaryGroup.Ew E u) W :=
  le_antisymm (card_le W) (rank_le W)
end JumpCardinality
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace ParabolicCoordinateSubspaces
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem par_mul (τ : Ixh → Fin 3) (g g' : LocalGL₃ u) (hg : InPar τ g) (hg' : InPar τ g') : InPar τ (g * g') := by
  intro a b h
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : τ c < τ a
  · rw [hg a c hc, zero_mul]
  · rw [hg' c b (lt_of_lt_of_le h (not_lt.1 hc)), mul_zero]

theorem par_maps (τ : Ixh → Fin 3) (t : Fin 3) (g : LocalGL₃ u) (hg : InPar τ g) (y : VLf u) (hy : y ∈ coordinateSubspace₃ u τ t) :
    g.val *ᵥ y ∈ coordinateSubspace₃ u τ t := by
  intro a ha
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : t < τ c
  · rw [hy c hc, mul_zero]
  · rw [hg a c (lt_of_le_of_lt (not_lt.1 hc) ha), zero_mul]

theorem inv_mul_vec (g : LocalGL₃ u) (y : VLf u) : (g⁻¹).val *ᵥ (g.val *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem mul_inv_vec (g : LocalGL₃ u) (y : VLf u) : g.val *ᵥ ((g⁻¹).val *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem par_inv_maps (τ : Ixh → Fin 3) (t : Fin 3) (g : LocalGL₃ u) (hg : InPar τ g) (y : VLf u) (hy : y ∈ coordinateSubspace₃ u τ t) :
    (g⁻¹).val *ᵥ y ∈ coordinateSubspace₃ u τ t := by
  let f : coordinateSubspace₃ u τ t →ₗ[DefiniteUnitaryGroup.Ew E u] coordinateSubspace₃ u τ t := g.val.mulVecLin.restrict (par_maps τ t g hg)
  have hf : ∀ z, (f z : VLf u) = g.val *ᵥ (z : VLf u) := fun z => rfl
  have hinj : Function.Injective f := fun x x' h => by
    have h1 := congrArg (fun z : coordinateSubspace₃ u τ t => (g⁻¹).val *ᵥ (z : VLf u)) h
    simp only [hf] at h1
    rw [inv_mul_vec, inv_mul_vec] at h1
    exact Subtype.ext h1
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨y, hy⟩
  have hx' : g.val *ᵥ (x : VLf u) = y := by rw [← hf]; exact congrArg Subtype.val hx
  rw [← hx', inv_mul_vec]; exact x.2

theorem par_inv (τ : Ixh → Fin 3) (g : LocalGL₃ u) (hg : InPar τ g) : InPar τ g⁻¹ := by
  intro a b h
  have hb : (Pi.single b 1 : VLf u) ∈ coordinateSubspace₃ u τ (τ b) := fun c hc => by
    have : c ≠ b := fun e => by subst e; exact lt_irrefl _ hc
    simp [Pi.single_eq_of_ne this]
  have := par_inv_maps τ (τ b) g hg _ hb a h
  rwa [Matrix.mulVec_single_one, Matrix.col_apply] at this

theorem mvW_crd_of_inPar (τ : Ixh → Fin 3) (t : Fin 3) (g : LocalGL₃ u) (hg : InPar τ g) : mvW g (coordinateSubspace₃ u τ t) = coordinateSubspace₃ u τ t := by
  ext y
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
  refine ⟨fun h => ?_, par_maps τ t g hg y⟩
  have := par_inv_maps τ t g hg _ h
  rwa [inv_mul_vec] at this

theorem translate_permutation_coordinateSubspace (τ : Ixh → Fin 3) (t : Fin 3) (σ : Equiv.Perm Ixh) :
    mvW (localPermutationMatrix₂ u σ) (coordinateSubspace₃ u τ t) = coordinateSubspace₃ u (τ ∘ σ) t := by
  ext y
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, localPermutationMatrix₂]
  constructor
  · intro h c hc
    have := h (σ c) hc
    simpa [Matrix.permMatrix_mulVec] using this
  · intro h a ha
    have := h (σ⁻¹ a) (by simpa using ha)
    simpa [Matrix.permMatrix_mulVec] using this
end ParabolicCoordinateSubspaces
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace EchelonMatrixIwahori
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open JumpCardinality ParabolicCoordinateSubspaces
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

structure IsIwahoriEchelonMatrix (M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) : Prop where
  int : ∀ a b, Valued.v (M a b) ≤ 1
  diag : ∀ b, Valued.v (M b b) = 1
  low : ∀ a b, b < a → Valued.v (M a b) < 1

theorem echelon_exists_valued_mulVec_eq_one {M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM : IsIwahoriEchelonMatrix M) (x : VLf u) (hx : ∀ i, Valued.v (x i) ≤ 1)
    (i : Ixh) (hi : Valued.v (x i) = 1) : ∃ a, Valued.v ((M *ᵥ x) a) = 1 := by
  let s := Finset.univ.filter (fun c : Ixh => Valued.v (x c) = 1)
  have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
  set m := s.max' hs with hm
  have hms : m ∈ s := Finset.max'_mem _ _
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hms
  refine ⟨m, ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have hrest : Valued.v (∑ j ∈ Finset.univ.erase m, M m j * x j) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hjm : j ≠ m := Finset.ne_of_mem_erase hj
    rw [map_mul]
    rcases lt_or_gt_of_ne hjm with h | h
    · exact mul_lt_one' (hM.low m j h) (hx j)
    · refine mul_lt_one'' (hM.int m j) (lt_of_le_of_ne (hx j) fun h1 => ?_)
      have : j ∈ s := by simp [s, h1]
      exact absurd (Finset.le_max' _ _ this) (not_le.2 h)
  have hlead : Valued.v (M m m * x m) = 1 := by rw [map_mul, hms, hM.diag, one_mul]
  rw [Valuation.map_add_eq_of_lt_left (Valued.v) (x := M m m * x m)
    (y := ∑ j ∈ Finset.univ.erase m, M m j * x j) (by rw [hlead]; exact hrest), hlead]

theorem echelon_valued_le_one_of_mulVec {M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM : IsIwahoriEchelonMatrix M) (x : VLf u)
    (hMx : ∀ a, Valued.v ((M *ᵥ x) a) ≤ 1) (i : Ixh) : Valued.v (x i) ≤ 1 := by
  by_contra hi; push_neg at hi
  have hx0 : x ≠ 0 := fun h => by rw [h, Pi.zero_apply, map_zero] at hi; exact not_lt.2 zero_le' hi
  obtain ⟨c, -, hint, j, hj⟩ := prim x hx0
  have hcs : Valued.v c < 1 := by
    by_contra hc; push_neg at hc
    have := hint i
    rw [map_mul] at this
    exact not_lt.2 this (calc (1 : WithZero (Multiplicative ℤ)) < Valued.v (x i) := hi
      _ = 1 * Valued.v (x i) := (one_mul _).symm
      _ ≤ Valued.v c * Valued.v (x i) := by gcongr)
  obtain ⟨a, ha⟩ := echelon_exists_valued_mulVec_eq_one hM (c • x) (fun k => by simpa using hint k) j (by simpa using hj)
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at ha
  exact absurd ha (ne_of_lt (mul_lt_one' hcs (hMx a)))

theorem echelon_mulVec_injective {M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM : IsIwahoriEchelonMatrix M) : Function.Injective M.mulVec := by
  intro x y h
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.2 hne
  have hMz : M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 h
  obtain ⟨c, -, hint, j, hj⟩ := prim (x - y) hz
  obtain ⟨a, ha⟩ := echelon_exists_valued_mulVec_eq_one hM (c • (x - y)) (fun k => by simpa using hint k) j (by simpa using hj)
  rw [Matrix.mulVec_smul, hMz, smul_zero, Pi.zero_apply, map_zero] at ha
  exact zero_ne_one ha

theorem echelon_isUnit {M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM : IsIwahoriEchelonMatrix M) : IsUnit M :=
  Matrix.mulVec_injective_iff_isUnit.1 (echelon_mulVec_injective hM)

def echelonUnit {M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM : IsIwahoriEchelonMatrix M) : LocalGL₃ u := (echelon_isUnit hM).unit

theorem echelonUnit_val {M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM : IsIwahoriEchelonMatrix M) : (echelonUnit hM).val = M := rfl

theorem echelonUnit_mem_maximalCompact {M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM : IsIwahoriEchelonMatrix M) : echelonUnit hM ∈ KLf u := by
  refine UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨hM.int, fun a b => ?_⟩
  have h1 : (echelonUnit hM).val *ᵥ ((echelonUnit hM)⁻¹.val *ᵥ Pi.single b 1) = Pi.single b 1 := mul_inv_vec _ _
  have := echelon_valued_le_one_of_mulVec hM ((echelonUnit hM)⁻¹.val *ᵥ Pi.single b 1) (fun a' => by
    rw [show M *ᵥ ((echelonUnit hM)⁻¹.val *ᵥ Pi.single b 1) = Pi.single b 1 from h1]
    by_cases h : a' = b
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]) a
  rwa [Matrix.mulVec_single_one, Matrix.col_apply] at this

theorem echelonUnit_mem_iwahori (h : LevelDoubleCosetDecomposition) {l : ℕ} (hl : l ≠ 0) (hd : DegOne u l) {M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hM : IsIwahoriEchelonMatrix M) :
    echelonUnit hM ∈ ParahoricSubgroup u l hl sAll :=
  ((h E u l hl hd sAll).1 _).2 ⟨echelonUnit_mem_maximalCompact hM, fun b _ x y hy hx => hM.low x y (Fin.lt_def.2 (by omega))⟩

end EchelonMatrixIwahori
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace SubspacePairNormalForm
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open JumpCardinality JumpCoordinateCovering ParabolicCoordinateSubspaces EchelonMatrixIwahori
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

def wtJ (W : Subs u) (b : Ixh) : VLf u := if h : Jmp W b then h.choose else Pi.single b 1

theorem wt_spec (W : Subs u) (b : Ixh) :
    (∀ c, Valued.v (wtJ W b c) ≤ 1) ∧ Valued.v (wtJ W b b) = 1 ∧ ∀ c, b < c → Valued.v (wtJ W b c) < 1 := by
  unfold wtJ
  split_ifs with h
  · exact h.choose_spec.2
  · refine ⟨fun c => ?_, by simp, fun c hc => ?_⟩
    · by_cases hc : c = b
      · subst hc; simp
      · simp [Pi.single_eq_of_ne hc]
    · have : c ≠ b := fun e => by subst e; exact lt_irrefl _ hc
      simp [Pi.single_eq_of_ne this]

theorem wt_mem (W : Subs u) (b : Ixh) (h : Jmp W b) : wtJ W b ∈ W := by
  unfold wtJ; rw [dif_pos h]; exact h.choose_spec.1

def normalFormColumn (τ : Ixh → Fin 3) (W₁ W₂ : Subs u) (b : Ixh) : VLf u :=
  if τ b = 0 then wtJ W₁ b else if τ b = 1 then wtJ W₂ b else Pi.single b 1

theorem col_spec (τ : Ixh → Fin 3) (W₁ W₂ : Subs u) (b : Ixh) :
    (∀ c, Valued.v (normalFormColumn τ W₁ W₂ b c) ≤ 1) ∧ Valued.v (normalFormColumn τ W₁ W₂ b b) = 1 ∧
      ∀ c, b < c → Valued.v (normalFormColumn τ W₁ W₂ b c) < 1 := by
  unfold normalFormColumn
  split_ifs
  · exact wt_spec W₁ b
  · exact wt_spec W₂ b
  · have := wt_spec (⊥ : Subs u) b
    unfold wtJ at this; rw [dif_neg (fun h => by
      obtain ⟨y, hy, -, h1, -⟩ := h
      rw [(Submodule.mem_bot _).1 hy, Pi.zero_apply, map_zero] at h1; exact zero_ne_one h1)] at this
    exact this

theorem isIwahoriEchelonMatrix_normalFormColumn (τ : Ixh → Fin 3) (W₁ W₂ : Subs u) : IsIwahoriEchelonMatrix (Matrix.of fun a b => normalFormColumn τ W₁ W₂ b a) :=
  ⟨fun a b => (col_spec τ W₁ W₂ b).1 a, fun b => (col_spec τ W₁ W₂ b).2.1,
    fun a b h => (col_spec τ W₁ W₂ b).2.2 a h⟩

theorem mulVec_col (τ : Ixh → Fin 3) (W₁ W₂ : Subs u) (y : VLf u) :
    (Matrix.of fun a b => normalFormColumn τ W₁ W₂ b a) *ᵥ y = ∑ b, y b • normalFormColumn τ W₁ W₂ b := by
  funext a
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem comap_eq_map (g : LocalGL₃ u) (W : Subs u) : mvW g W = W.map (g⁻¹).val.mulVecLin := by
  ext y
  simp only [Submodule.mem_comap, Submodule.mem_map, Matrix.mulVecLin_apply]
  exact ⟨fun h => ⟨_, h, inv_mul_vec g y⟩, fun ⟨w, hw, e⟩ => by rw [← e, mul_inv_vec]; exact hw⟩

theorem finrank_subspace_translate_le (g : LocalGL₃ u) (W : Subs u) :
    Module.finrank (DefiniteUnitaryGroup.Ew E u) (mvW g W) ≤ Module.finrank (DefiniteUnitaryGroup.Ew E u) W := by
  rw [comap_eq_map]; exact Submodule.finrank_map_le _ _

theorem fin3_a (x : Fin 3) : x = 0 ↔ x ≤ 0 := by revert x; decide
theorem fin3_b (x : Fin 3) : x ≠ 2 ↔ x ≤ 1 := by revert x; decide

theorem subspace_pair_normal_form (h : LevelDoubleCosetDecomposition) {l : ℕ} (hl : l ≠ 0) (hd : DegOne u l) (τ : Ixh → Fin 3) (W₁ W₂ : Subs u)
    (h12 : W₁ ≤ W₂) (hp : HasJumpPatternOn (fun _ => True) τ W₁ W₂) :
    ∃ k ∈ ParahoricSubgroup u l hl sAll, mvW k W₁ = coordinateSubspace₃ u τ 0 ∧ mvW k W₂ = coordinateSubspace₃ u τ 1 := by
  have hM := isIwahoriEchelonMatrix_normalFormColumn τ W₁ W₂
  refine ⟨echelonUnit hM, echelonUnit_mem_iwahori h hl hd hM, ?_, ?_⟩
  · symm
    refine Submodule.eq_of_le_of_finrank_le (fun y hy => ?_) ?_
    · show (echelonUnit hM).val *ᵥ y ∈ W₁
      rw [echelonUnit_val, mulVec_col]
      refine Submodule.sum_mem _ fun b _ => ?_
      by_cases hb : τ b = 0
      · refine W₁.smul_mem _ ?_
        unfold normalFormColumn; rw [if_pos hb]; exact wt_mem _ _ ((hp b trivial).1.2 hb)
      · rw [hy b (by revert hb; generalize τ b = x; revert x; decide), zero_smul]; exact W₁.zero_mem
    · refine le_trans (finrank_subspace_translate_le _ _) (le_of_eq ?_)
      rw [← card_eq, ← card_eq]
      congr 1; refine Finset.filter_congr fun b _ => ?_
      rw [(hp b trivial).1, jump_crd_iff, fin3_a]
  · symm
    refine Submodule.eq_of_le_of_finrank_le (fun y hy => ?_) ?_
    · show (echelonUnit hM).val *ᵥ y ∈ W₂
      rw [echelonUnit_val, mulVec_col]
      refine Submodule.sum_mem _ fun b _ => ?_
      by_cases hb0 : τ b = 0
      · refine W₂.smul_mem _ (h12 ?_)
        unfold normalFormColumn; rw [if_pos hb0]; exact wt_mem _ _ ((hp b trivial).1.2 hb0)
      by_cases hb1 : τ b = 1
      · refine W₂.smul_mem _ ?_
        unfold normalFormColumn; rw [if_neg hb0, if_pos hb1]; exact wt_mem _ _ ((hp b trivial).2.2 (by rw [hb1]; decide))
      · rw [hy b (by revert hb0 hb1; generalize τ b = x; revert x; decide), zero_smul]; exact W₂.zero_mem
    · refine le_trans (finrank_subspace_translate_le _ _) (le_of_eq ?_)
      rw [← card_eq, ← card_eq]
      congr 1; refine Finset.filter_congr fun b _ => ?_
      rw [(hp b trivial).2, jump_crd_iff, fin3_b]
end SubspacePairNormalForm
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace JumpsParahoricInvariance
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open JumpCardinality JumpCoordinateCovering ParabolicCoordinateSubspaces
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem jump_iff_exists_mem_lat (hd : DegOne u l) (W : Subs u) (b : Ixh) :
    Jmp W b ↔ ∃ y ∈ W, y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)) ∧ y ∉ UnitarySimilitudeShimura.lat u _ (dlt u l hl b.val) := by
  rw [jump_iff_lat_inter_ne (hl := hl) hd]
  constructor
  · intro hne
    by_contra hn; push_neg at hn
    exact hne (Set.ext fun x => ⟨fun hx => ⟨hn x hx.2 hx.1, hx.2⟩, fun hx => ⟨lat_mono hd _ hx.1, hx.2⟩⟩)
  · rintro ⟨y, hyW, h1, h2⟩ heq
    have : y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)) ∩ (W : Set (VLf u)) := ⟨h1, hyW⟩
    rw [heq] at this; exact h2 this.1

theorem pres (hd : DegOne u l) (g : LocalGL₃ u) (b : ℕ) (hint : ∀ a c, Valued.v (g.val a c) ≤ 1)
    (hlow : ∀ a c : Ixh, c.val < b → b ≤ a.val → Valued.v (g.val a c) < 1) (x : VLf u)
    (hx : x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b)) : g.val *ᵥ x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b) := by
  rw [mem_lat hd] at hx ⊢
  intro a
  simp only [Matrix.mulVec, dotProduct]
  refine ⟨Valuation.map_sum_le _ fun c _ => ?_, fun ha => Valuation.map_sum_lt _ one_ne_zero fun c _ => ?_⟩
  · rw [map_mul]; exact mul_le_one' (hint a c) (hx c).1
  · rw [map_mul]
    rcases Nat.lt_or_ge c.val b with h | h
    · exact mul_lt_one' (hlow a c h ha) (hx c).1
    · exact mul_lt_one'' (hint a c) ((hx c).2 h)

theorem jump_mvW_iff_of_lat_stable (hd : DegOne u l) (g : LocalGL₃ u) (W : Subs u) (b : Ixh)
    (h1 : ∀ x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)), g.val *ᵥ x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)))
    (h2 : ∀ x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)), (g⁻¹).val *ᵥ x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)))
    (h3 : ∀ x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b.val), g.val *ᵥ x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b.val))
    (h4 : ∀ x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b.val), (g⁻¹).val *ᵥ x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b.val)) :
    Jmp (mvW g W) b ↔ Jmp W b := by
  rw [jump_iff_exists_mem_lat (hl := hl) hd, jump_iff_exists_mem_lat (hl := hl) hd]
  constructor
  · rintro ⟨y, hyW, hy1, hy2⟩
    refine ⟨g.val *ᵥ y, hyW, h1 _ hy1, fun h => hy2 ?_⟩
    have := h4 _ h; rwa [inv_mul_vec] at this
  · rintro ⟨y, hyW, hy1, hy2⟩
    refine ⟨(g⁻¹).val *ᵥ y, ?_, h2 _ hy1, fun h => hy2 ?_⟩
    · show g.val *ᵥ ((g⁻¹).val *ᵥ y) ∈ W; rw [mul_inv_vec]; exact hyW
    · have := h3 _ h; rwa [mul_inv_vec] at this

theorem par_low (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (S : Set ℕ) (k : LocalGL₃ u) (hk : k ∈ ParahoricSubgroup u l hl S) (b : ℕ)
    (hb : IsLevelVertex S b) : (∀ a c, Valued.v (k.val a c) ≤ 1) ∧
      ∀ a c : Ixh, c.val < b → b ≤ a.val → Valued.v (k.val a c) < 1 := by
  have hk' := ((h E u l hl hd S).1 k).1 hk
  refine ⟨(UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hk'.1).1, fun a c hc ha => ?_⟩
  rcases hb with rfl | rfl | ⟨hbS, -⟩
  · omega
  · have := a.2; omega
  · exact hk'.2 b hbS a c hc ha

theorem jump_mvW_iff_of_mem_parahoric (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (W : Subs u) (S : Set ℕ) (b : Ixh) (hb : IsLevelVertex S b.val)
    (hb' : IsLevelVertex S (b.val + 1)) (k : LocalGL₃ u) (hk : k ∈ ParahoricSubgroup u l hl S) : Jmp (mvW k W) b ↔ Jmp W b := by
  have hki : k⁻¹ ∈ ParahoricSubgroup u l hl S := inv_mem hk
  obtain ⟨i1, l1⟩ := par_low h hd S k hk _ hb
  obtain ⟨i2, l2⟩ := par_low h hd S k hk _ hb'
  obtain ⟨i3, l3⟩ := par_low h hd S _ hki _ hb
  obtain ⟨i4, l4⟩ := par_low h hd S _ hki _ hb'
  exact jump_mvW_iff_of_lat_stable (hl := hl) hd k W b (pres hd k _ i2 l2) (pres hd _ _ i4 l4) (pres hd k _ i1 l1) (pres hd _ _ i3 l3)
end JumpsParahoricInvariance
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace JumpRotation
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open JumpCardinality JumpCoordinateCovering PermutationMatrixParahoric
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem finRotate_pow_val (n k : ℕ) (b : Fin n) : (((finRotate n) ^ k) b).val = (b.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt b.2]
  | succ k ih =>
    have := b.neZero
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one']
    exact (Nat.add_mod _ _ _).symm

theorem rot_val (b : Ixh) : (halfRotation b).val = if b.val < Rank.r then b.val + Rank.r else b.val - Rank.r := by
  have hb := b.2
  rw [halfRotation, finRotate_pow_val]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem rot_rot (b : Ixh) : halfRotation (halfRotation b) = b := by
  apply Fin.ext; rw [rot_val, rot_val]; split_ifs <;> omega

def ddR (l : ℕ) (c : Ixh) : DefiniteUnitaryGroup.Ew E u := if c.val < Rank.r then (l : DefiniteUnitaryGroup.Ew E u) else 1

theorem chainRotation_mulVec_apply (y : VLf u) (a : Ixh) : ((chainRotation u l hl).val *ᵥ y) a = ddR l (halfRotation a) * y (halfRotation a) := by
  rw [chainRotation, Units.val_mul, ← Matrix.mulVec_mulVec]
  simp only [localPermutationMatrix₂, lam, diagonalPrimePowers, Matrix.permMatrix_mulVec]
  have hi : halfRotation⁻¹ a = halfRotation a := Equiv.Perm.inv_eq_iff_eq.2 (rot_rot a).symm
  rw [Function.comp_apply, hi, Matrix.mulVec_diagonal]
  unfold ddR; split_ifs <;> simp

theorem rotationScalar_of_lt {c : Ixh} (h : c.val < Rank.r) : ddR (u := u) l c = l := by unfold ddR; rw [if_pos h]
theorem rotationScalar_of_not_lt {c : Ixh} (h : ¬ c.val < Rank.r) : ddR (u := u) l c = 1 := by unfold ddR; rw [if_neg h]
theorem rotationScalar_ne_zero (hd : DegOne u l) (c : Ixh) : ddR (u := u) l c ≠ 0 := by
  unfold ddR; split_ifs; exacts [l_ne' hd, one_ne_zero]
theorem valued_rotationScalar_le_one (hd : DegOne u l) (c : Ixh) : Valued.v (ddR (u := u) l c) ≤ 1 := by
  unfold ddR; split_ifs
  · rw [hd.2]; exact exp_lt.le
  · rw [map_one]

theorem jump_mvW_rotG_iff (hd : DegOne u l) (W : Subs u) (b : Ixh) : Jmp (mvW (chainRotation u l hl) W) b ↔ Jmp W (halfRotation b) := by
  have hb2 := b.2
  have hrb := rot_val b
  have hrr := rot_rot b
  constructor
  · rintro ⟨y, hyW, hint, hb, hgt⟩
    have hyW' : (chainRotation u l hl).val *ᵥ y ∈ W := hyW
    by_cases hbr : b.val < Rank.r
    · rw [if_pos hbr] at hrb
      refine ⟨(l : DefiniteUnitaryGroup.Ew E u)⁻¹ • ((chainRotation u l hl).val *ᵥ y), W.smul_mem _ hyW', fun a => ?_, ?_, fun c hc => ?_⟩
      · have ha := rot_val a
        simp only [Pi.smul_apply, smul_eq_mul, chainRotation_mulVec_apply]
        by_cases har : a.val < Rank.r
        · rw [if_pos har] at ha
          rw [rotationScalar_of_not_lt (by omega), one_mul, inv_mul_eq_div]
          exact div_l_int hd (hgt _ (Fin.lt_def.2 (by omega)))
        · rw [if_neg har] at ha
          rw [rotationScalar_of_lt (by omega), ← mul_assoc, inv_mul_cancel₀ (l_ne' hd), one_mul]; exact hint _
      · simp only [Pi.smul_apply, smul_eq_mul, chainRotation_mulVec_apply, hrr]
        rw [rotationScalar_of_lt hbr, ← mul_assoc, inv_mul_cancel₀ (l_ne' hd), one_mul]; exact hb
      · have hc' := Fin.lt_def.1 hc
        have ha := rot_val c
        rw [if_neg (by omega)] at ha
        simp only [Pi.smul_apply, smul_eq_mul, chainRotation_mulVec_apply]
        rw [rotationScalar_of_lt (by omega), ← mul_assoc, inv_mul_cancel₀ (l_ne' hd), one_mul]
        exact hgt _ (Fin.lt_def.2 (by omega))
    · rw [if_neg hbr] at hrb
      refine ⟨(chainRotation u l hl).val *ᵥ y, hyW', fun a => ?_, ?_, fun c hc => ?_⟩
      · rw [chainRotation_mulVec_apply, map_mul]; exact mul_le_one' (valued_rotationScalar_le_one hd _) (hint _)
      · rw [chainRotation_mulVec_apply, hrr, rotationScalar_of_not_lt hbr, one_mul]; exact hb
      · have hc' := Fin.lt_def.1 hc
        have ha := rot_val c
        rw [chainRotation_mulVec_apply]
        by_cases hcr : c.val < Rank.r
        · rw [if_pos hcr] at ha
          rw [map_mul]; exact mul_lt_one'' (valued_rotationScalar_le_one hd _) (hgt _ (Fin.lt_def.2 (by omega)))
        · rw [if_neg hcr] at ha
          rw [rotationScalar_of_lt (by omega)]; exact small_mul hd (hint _)
  · rintro ⟨z, hzW, hint, hb, hgt⟩
    by_cases hbr : b.val < Rank.r
    · rw [if_pos hbr] at hrb
      refine ⟨fun a => (l : DefiniteUnitaryGroup.Ew E u) * z (halfRotation a) / ddR l a, ?_, fun a => ?_, ?_, fun c hc => ?_⟩
      · show (chainRotation u l hl).val *ᵥ _ ∈ W
        have : (chainRotation u l hl).val *ᵥ (fun a => (l : DefiniteUnitaryGroup.Ew E u) * z (halfRotation a) / ddR l a) = (l : DefiniteUnitaryGroup.Ew E u) • z := by
          funext a; rw [chainRotation_mulVec_apply, rot_rot, Pi.smul_apply, smul_eq_mul]; field_simp [rotationScalar_ne_zero hd]
        rw [this]; exact W.smul_mem _ hzW
      · have ha := rot_val a
        show Valued.v ((l : DefiniteUnitaryGroup.Ew E u) * z (halfRotation a) / ddR l a) ≤ 1
        by_cases har : a.val < Rank.r
        · rw [rotationScalar_of_lt har, mul_div_cancel_left₀ _ (l_ne' hd)]; exact hint _
        · rw [rotationScalar_of_not_lt har, div_one]; exact (small_mul hd (hint _)).le
      · show Valued.v ((l : DefiniteUnitaryGroup.Ew E u) * z (halfRotation b) / ddR l b) = 1
        rw [rotationScalar_of_lt hbr, mul_div_cancel_left₀ _ (l_ne' hd)]; exact hb
      · have hc' := Fin.lt_def.1 hc
        have ha := rot_val c
        show Valued.v ((l : DefiniteUnitaryGroup.Ew E u) * z (halfRotation c) / ddR l c) < 1
        by_cases hcr : c.val < Rank.r
        · rw [if_pos hcr] at ha
          rw [rotationScalar_of_lt hcr, mul_div_cancel_left₀ _ (l_ne' hd)]; exact hgt _ (Fin.lt_def.2 (by omega))
        · rw [rotationScalar_of_not_lt hcr, div_one]; exact small_mul hd (hint _)
    · rw [if_neg hbr] at hrb
      refine ⟨fun a => z (halfRotation a) / ddR l a, ?_, fun a => ?_, ?_, fun c hc => ?_⟩
      · show (chainRotation u l hl).val *ᵥ _ ∈ W
        have : (chainRotation u l hl).val *ᵥ (fun a => z (halfRotation a) / ddR l a) = z := by
          funext a; rw [chainRotation_mulVec_apply, rot_rot]; field_simp [rotationScalar_ne_zero hd]
        rw [this]; exact hzW
      · have ha := rot_val a
        show Valued.v (z (halfRotation a) / ddR l a) ≤ 1
        by_cases har : a.val < Rank.r
        · rw [if_pos har] at ha
          rw [rotationScalar_of_lt har]; exact div_l_int hd (hgt _ (Fin.lt_def.2 (by omega)))
        · rw [rotationScalar_of_not_lt har, div_one]; exact hint _
      · show Valued.v (z (halfRotation b) / ddR l b) = 1
        rw [rotationScalar_of_not_lt hbr, div_one]; exact hb
      · have hc' := Fin.lt_def.1 hc
        have ha := rot_val c
        rw [if_neg (by omega)] at ha
        show Valued.v (z (halfRotation c) / ddR l c) < 1
        rw [rotationScalar_of_not_lt (by omega), div_one]; exact hgt _ (Fin.lt_def.2 (by omega))
end JumpRotation
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace IwahoriShapeRotationConjugate
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open JumpCardinality JumpCoordinateCovering ParabolicCoordinateSubspaces PermutationMatrixParahoric JumpRotation
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

def AwI (M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) : Prop := (∀ a b, Valued.v (M a b) ≤ 1) ∧ ∀ a b, b < a → Valued.v (M a b) < 1

def TrR (l : ℕ) (M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u) :=
  Matrix.of fun a b => M (halfRotation a) (halfRotation b) * ddR l b / ddR l a

theorem rotationScalar_halfRotation_mul (a : Ixh) : (ddR l (halfRotation a) : DefiniteUnitaryGroup.Ew E u) * ddR l a = (l : DefiniteUnitaryGroup.Ew E u) := by
  have := rot_val a
  by_cases h : a.val < Rank.r
  · rw [if_pos h] at this; rw [rotationScalar_of_not_lt (by omega), rotationScalar_of_lt h, one_mul]
  · rw [if_neg h] at this; rw [rotationScalar_of_lt (by omega), rotationScalar_of_not_lt h, mul_one]

theorem tr_tr (hd : DegOne u l) (M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) : TrR l (TrR l M) = M := by
  refine Matrix.ext fun a b => ?_
  simp only [TrR, Matrix.of_apply, rot_rot]
  have h1 := rotationScalar_halfRotation_mul (u := u) (l := l) a
  have h2 := rotationScalar_halfRotation_mul (u := u) (l := l) b
  have := rotationScalar_ne_zero (u := u) hd a; have := rotationScalar_ne_zero (u := u) hd b
  have := rotationScalar_ne_zero (u := u) hd (halfRotation a); have := rotationScalar_ne_zero (u := u) hd (halfRotation b)
  have hl' := l_ne' hd
  field_simp
  linear_combination (M a b) * h2 - (M a b) * h1

theorem iwahoriShape_tr (hd : DegOne u l) (M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (hM : AwI M) : AwI (TrR l M) := by
  have key : ∀ a b : Ixh, Valued.v (TrR l M a b) ≤ 1 ∧ (b < a → Valued.v (TrR l M a b) < 1) := by
    intro a b
    have ha := rot_val a
    have hb := rot_val b
    simp only [TrR, Matrix.of_apply]
    by_cases har : a.val < Rank.r <;> by_cases hbr : b.val < Rank.r
    · rw [if_pos har] at ha; rw [if_pos hbr] at hb
      rw [rotationScalar_of_lt har, rotationScalar_of_lt hbr, mul_div_cancel_right₀ _ (l_ne' hd)]
      exact ⟨hM.1 _ _, fun h => hM.2 _ _ (Fin.lt_def.2 (by have := Fin.lt_def.1 h; omega))⟩
    · rw [if_pos har] at ha; rw [if_neg hbr] at hb
      rw [rotationScalar_of_lt har, rotationScalar_of_not_lt hbr, mul_one]
      refine ⟨div_l_int hd (hM.2 _ _ (Fin.lt_def.2 (by omega))), fun h => ?_⟩
      have := Fin.lt_def.1 h; omega
    · rw [if_neg har] at ha; rw [if_pos hbr] at hb
      rw [rotationScalar_of_not_lt har, rotationScalar_of_lt hbr, div_one, mul_comm]
      have := small_mul hd (hM.1 (halfRotation a) (halfRotation b))
      exact ⟨this.le, fun _ => this⟩
    · rw [if_neg har] at ha; rw [if_neg hbr] at hb
      rw [rotationScalar_of_not_lt har, rotationScalar_of_not_lt hbr, div_one, mul_one]
      exact ⟨hM.1 _ _, fun h => hM.2 _ _ (Fin.lt_def.2 (by have := Fin.lt_def.1 h; omega))⟩
  exact ⟨fun a b => (key a b).1, fun a b h => (key a b).2 h⟩
end IwahoriShapeRotationConjugate
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace RotationParahoricConjugation
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open JumpCardinality JumpCoordinateCovering ParabolicCoordinateSubspaces PermutationMatrixParahoric JumpRotation IwahoriShapeRotationConjugate
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem chainRotation_inv_mulVec_apply (hd : DegOne u l) (z : VLf u) (c : Ixh) :
    ((chainRotation u l hl)⁻¹.val *ᵥ z) c = z (halfRotation c) / ddR l c := by
  have h := chainRotation_mulVec_apply (hl := hl) ((chainRotation u l hl)⁻¹.val *ᵥ z) (halfRotation c)
  rw [mul_inv_vec, rot_rot] at h
  rw [h, mul_div_cancel_left₀ _ (rotationScalar_ne_zero hd c)]

theorem entry (M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (a b : Ixh) : M a b = (M *ᵥ Pi.single b 1) a := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

theorem conj_val (hd : DegOne u l) (k : LocalGL₃ u) : ((chainRotation u l hl)⁻¹ * k * chainRotation u l hl).val = TrR (u := u) l k.val := by
  refine Matrix.ext fun a b => ?_
  have hv : (chainRotation u l hl).val *ᵥ (Pi.single b 1 : VLf u) = (ddR l b : DefiniteUnitaryGroup.Ew E u) • (Pi.single (halfRotation b) 1 : VLf u) := by
    funext c
    rw [chainRotation_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hc : c = halfRotation b
    · subst hc; rw [rot_rot]; simp
    · have : halfRotation c ≠ b := fun e => hc (by rw [← e, rot_rot])
      simp [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne this]
  rw [entry (((chainRotation u l hl)⁻¹ * k * chainRotation u l hl).val) a b, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
    chainRotation_inv_mulVec_apply hd, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← entry k.val]
  simp only [TrR, Matrix.of_apply]
  ring

theorem par_iff (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (k : LocalGL₃ u) :
    k ∈ ParahoricSubgroup u l hl sAll ↔ AwI k.val ∧ AwI (k⁻¹).val := by
  have low : ∀ g : LocalGL₃ u, g ∈ ParahoricSubgroup u l hl sAll → AwI g.val := fun g hg => by
    have hg' := ((h E u l hl hd sAll).1 g).1 hg
    refine ⟨(UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hg'.1).1, fun a b hab => ?_⟩
    have := Fin.lt_def.1 hab
    exact hg'.2 a.val ⟨by omega, a.2⟩ a b this le_rfl
  refine ⟨fun hk => ⟨low k hk, low _ (inv_mem hk)⟩, fun ⟨h1, h2⟩ => ?_⟩
  refine ((h E u l hl hd sAll).1 k).2 ⟨UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨h1.1, h2.1⟩, fun b _ x y hy hx => ?_⟩
  exact h1.2 x y (Fin.lt_def.2 (by omega))

theorem rot_par (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (k : LocalGL₃ u) :
    k ∈ ParahoricSubgroup u l hl sAll ↔ (chainRotation u l hl)⁻¹ * k * chainRotation u l hl ∈ ParahoricSubgroup u l hl sAll := by
  have hinv : ((chainRotation u l hl)⁻¹ * k * chainRotation u l hl)⁻¹ = (chainRotation u l hl)⁻¹ * k⁻¹ * chainRotation u l hl := by group
  rw [par_iff h hd, par_iff h hd, hinv, conj_val hd, conj_val hd]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨iwahoriShape_tr hd _ h1, iwahoriShape_tr hd _ h2⟩
  · rintro ⟨h1, h2⟩
    have e1 := iwahoriShape_tr hd _ h1; have e2 := iwahoriShape_tr hd _ h2
    rw [tr_tr hd] at e1 e2; exact ⟨e1, e2⟩
end RotationParahoricConjugation
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]

theorem jumpNormalFormRotation_of_cosets (h : LevelDoubleCosetDecomposition) : JumpNormalFormRotation := by
  intro E _ _ u l hl hd
  refine ⟨JumpCardinality.card_eq, fun W b => ⟨JumpCoordinateCovering.jump_iff_lat_inter_ne hd W b, JumpCoordinateCovering.jump_iff_forall_exists_sub_mem_lat hd W b⟩,
    fun W S b hb hb' k hk => JumpsParahoricInvariance.jump_mvW_iff_of_mem_parahoric h hd W S b hb hb' k hk, JumpCoordinateCovering.jump_crd_iff,
    fun τ t g hg => ⟨ParabolicCoordinateSubspaces.mvW_crd_of_inPar τ t g hg, ParabolicCoordinateSubspaces.par_inv τ g hg, fun g' hg' => ParabolicCoordinateSubspaces.par_mul τ g g' hg hg'⟩,
    ParabolicCoordinateSubspaces.translate_permutation_coordinateSubspace, fun τ W₁ W₂ h12 hp => SubspacePairNormalForm.subspace_pair_normal_form h hl hd τ W₁ W₂ h12 hp,
    fun i => PermutationMatrixParahoric.adjacentTransposition_matrix_mem_parahoric h hd i, fun W b => JumpRotation.jump_mvW_rotG_iff hd W b, PermutationMatrixParahoric.rot_T hd,
    fun k => RotationParahoricConjugation.rot_par h hd k⟩
end UnitaryVanishing
end
end
