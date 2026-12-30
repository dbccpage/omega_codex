import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ClassGroupChebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnramifiedPlaces
section
noncomputable section
namespace WeightedShifting
namespace IdeleCharacterStatements
open NumberField IsDedekindDomain
def UnitIdeles (L : Type) [Field L] [NumberField L] : Subgroup (FiniteAdeleRing (𝓞 L) L)ˣ :=
  ⨅ v, (AutomorphyLiftingStatement.vl v).ker
theorem mem_unitIdeles_iff₂ {L : Type} [Field L] [NumberField L] {x : (FiniteAdeleRing (𝓞 L) L)ˣ} :
    x ∈ UnitIdeles L ↔ ∀ v, Valued.v (x.val v) = 1 := by
  simp only [UnitIdeles, Subgroup.mem_iInf]; rfl
def TrivialClassIdeleDecomposition : Prop := ∀ (L : Type) [Field L] [NumberField L] (x : (FiniteAdeleRing (𝓞 L) L)ˣ),
  WeilDeligneTheory.clI x = 1 → ∃ a : Lˣ, x * FiniteAdeleRing.unitEmbedding (𝓞 L) L a ∈ UnitIdeles L
def UnitIdeleCharacterExists : Prop := ∀ (L : Type) [Field L] [NumberField L] (q : HeightOneSpectrum (𝓞 L)) (l₂ : ℕ), l₂.Prime →
  l₂ ∣ Ideal.absNorm q.asIdeal - 1 → (∀ u : (𝓞 L)ˣ, ∃ z : 𝓞 L, (u : 𝓞 L) - z ^ l₂ ∈ q.asIdeal) →
  ∃ θ : UnitIdeles L →* (ZMod (l₂ ^ 2))ˣ, (∀ x, θ x ^ l₂ = 1) ∧
    (∀ x : UnitIdeles L, Valued.v ((x : (FiniteAdeleRing (𝓞 L) L)ˣ).val q - 1) < 1 → θ x = 1) ∧
    (∀ x : UnitIdeles L, (x : (FiniteAdeleRing (𝓞 L) L)ˣ) ∈ (FiniteAdeleRing.unitEmbedding (𝓞 L) L).range → θ x = 1) ∧
    ∃ x : UnitIdeles L, (∀ w, w ≠ q → (x : (FiniteAdeleRing (𝓞 L) L)ˣ).val w = 1) ∧
      ((θ x : ZMod (l₂ ^ 2)) = 1 + l₂)
def OneUnitIdelesContainOpenSubgroup : Prop := ∀ (L : Type) [Field L] [NumberField L] (q : HeightOneSpectrum (𝓞 L)),
  ∃ V : Subgroup (FiniteAdeleRing (𝓞 L) L)ˣ, IsOpen (V : Set (FiniteAdeleRing (𝓞 L) L)ˣ) ∧
    ∀ x ∈ V, x ∈ UnitIdeles L ∧ Valued.v (x.val q - 1) < 1
def PsiEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (l₂ : ℕ), l₂.Prime → ∃ ψ : (ZMod (l₂ ^ 2))ˣ →* (AutomorphyLiftingStatement.Ol l)ˣ,
  (∀ a, ψ a ^ l₂ = 1) ∧ ∀ a : (ZMod (l₂ ^ 2))ˣ, (a : ZMod (l₂ ^ 2)) = 1 + l₂ → ψ a ≠ 1
end IdeleCharacterStatements
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace PrincipalIdeleDecomposition
open NumberField IsDedekindDomain IdeleCharacterStatements WithZero FractionalIdeal
open scoped nonZeroDivisors
variable {L : Type} [Field L] [NumberField L]

theorem cnt_int (v : HeightOneSpectrum (𝓞 L)) {r : 𝓞 L} (hr : r ≠ 0) :
    v.valuation L (algebraMap (𝓞 L) L r) = exp (-count L v (spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L r))) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hr, ← coeIdeal_span_singleton,
    count_coe L v (by simpa using hr)]

theorem cnt (v : HeightOneSpectrum (𝓞 L)) {c : L} (hc : c ≠ 0) :
    v.valuation L c = exp (-count L v (spanSingleton (𝓞 L)⁰ c)) := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) c
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hs' : algebraMap (𝓞 L) L s ≠ 0 := by simpa using hs0
  have hr0 : r ≠ 0 := fun h => hc (by simp [h])
  have hr' : algebraMap (𝓞 L) L r ≠ 0 := by simpa using hr0
  rw [div_eq_mul_inv, ← spanSingleton_mul_spanSingleton, ← spanSingleton_inv,
    count_mul L v (spanSingleton_eq_zero_iff.not.2 hr') (inv_ne_zero (spanSingleton_eq_zero_iff.not.2 hs')), count_inv L v, map_mul, map_inv₀,
    cnt_int v hr0, cnt_int v hs0, neg_add, neg_neg, exp_add,
    exp_neg (count L v (spanSingleton (𝓞 L)⁰ ((algebraMap (𝓞 L) L) s))), inv_inv]

theorem trivialClassIdeleDecomposition_holds : TrivialClassIdeleDecomposition := by
  intro L _ _ x hx
  set n : HeightOneSpectrum (𝓞 L) → ℤ := fun v => -log (AutomorphyLiftingStatement.vl v x) with hnd
  have hcof : ∀ᶠ v in Filter.cofinite, AutomorphyLiftingStatement.vl v x = 1 :=
    (FiniteAdeleRing.isUnit_iff.1 x.isUnit).2.mono fun v e => e
  have hn0 : ∀ᶠ v in Filter.cofinite, n v = 0 := hcof.mono fun v e => by simp [hnd, e]
  have hf : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 L) => FractionalIdeal.mk0 L
      ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ n v :=
    (Filter.eventually_cofinite.1 hn0).subset fun v hv e => hv (by simp only [e, zpow_zero])
  set J := ∏ᶠ v : HeightOneSpectrum (𝓞 L), FractionalIdeal.mk0 L
      ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ n v with hJd
  have hJ : ClassGroup.mk L J = WeilDeligneTheory.clI x := by
    rw [WeilDeligneTheory.ideleClass_apply, hJd, (ClassGroup.mk L).map_finprod hf]
    refine finprod_congr fun v => ?_
    rw [map_zpow, ClassGroup.mk_mk0]; rfl
  have hJv : (J : FractionalIdeal (𝓞 L)⁰ L) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 L), (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ n v := by
    refine ((Units.coeHom _).map_finprod hf).trans (finprod_congr fun v => ?_)
    simp
  obtain ⟨c, hc⟩ := ((ClassGroup.mk_eq_one_iff).1 (hJ.trans hx)).principal
  have hJc : (J : FractionalIdeal (𝓞 L)⁰ L) = spanSingleton (𝓞 L)⁰ c :=
    coeToSubmodule_injective (hc.trans (coe_spanSingleton (𝓞 L)⁰ c).symm)
  have hc0 : c ≠ 0 := fun h => J.ne_zero (by rw [hJc, h, spanSingleton_zero])
  have key : ∀ v, AutomorphyLiftingStatement.vl v x = v.valuation L c := fun v => by
    rw [cnt v hc0, ← hJc, hJv, count_finprod L v n hn0, hnd, neg_neg, exp_log ((Group.isUnit x).map (AutomorphyLiftingStatement.vl v)).ne_zero]
  refine ⟨(Units.mk0 c hc0)⁻¹, Subgroup.mem_iInf.2 fun v => MonoidHom.mem_ker.2 ?_⟩
  rw [map_mul, key]
  have h3 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := v) (((Units.mk0 c hc0)⁻¹ : Lˣ) : L)
  have h4 : AutomorphyLiftingStatement.vl v (FiniteAdeleRing.unitEmbedding (𝓞 L) L (Units.mk0 c hc0)⁻¹) =
      v.valuation L (((Units.mk0 c hc0)⁻¹ : Lˣ) : L) := h3
  rw [h4, Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, mul_inv_cancel₀]
  exact (Valuation.ne_zero_iff _).2 hc0
end PrincipalIdeleDecomposition
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace LocalUnitReduction
open NumberField IsDedekindDomain IdeleCharacterStatements
open scoped Classical
variable {L : Type} [Field L] [NumberField L] (q : HeightOneSpectrum (𝓞 L))

theorem approx {y : q.adicCompletion L} (hy : Valued.v y ≤ 1) :
    ∃ b : 𝓞 L, Valued.v (y - algebraMap (𝓞 L) (q.adicCompletion L) b) < 1 := by
  have hopen : IsOpen {z : q.adicCompletion L | Valued.v (y - z) < 1} := by
    have hc : Continuous fun z : q.adicCompletion L => y - z := continuous_const.sub continuous_id
    convert (Valued.isOpen_ball _ 1).preimage hc using 1
    ext z
    show Valued.v (y - z) < 1 ↔ Valued.v.restrict (y - z) < 1
    have h := Valuation.restrict_lt_iff (v := (Valued.v : Valuation (q.adicCompletion L) _))
      (x := y - z) (y := 1)
    rw [map_one, map_one] at h
    exact h.symm
  obtain ⟨c, hz⟩ := (HeightOneSpectrum.denseRange_algebraMap L q).exists_mem_open hopen
    ⟨y, show Valued.v (y - y) < 1 by rw [sub_self, map_zero]; exact zero_lt_one⟩
  have hc' : Valued.v (y - algebraMap L (q.adicCompletion L) c) < 1 := hz
  have hcv : q.valuation L c ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have e : (c : q.adicCompletion L) = y - (y - algebraMap L (q.adicCompletion L) c) := by
      rw [sub_sub_cancel]; rfl
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le hy hc'.le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer q hcv 1
  refine ⟨b, ?_⟩
  have e : y - algebraMap (𝓞 L) (q.adicCompletion L) b = (y - algebraMap L (q.adicCompletion L) c) -
      algebraMap L (q.adicCompletion L) (algebraMap (𝓞 L) L b - c) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 L) L (q.adicCompletion L), map_sub]
    ring
  rw [e]
  refine Valuation.map_sub_lt _ hc' ?_
  have h3 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := q) (algebraMap (𝓞 L) L b - c)
  refine (Eq.trans ?_ h3).trans_lt ?_
  · rfl
  · simpa using hb

theorem int_le (b : 𝓞 L) : Valued.v (algebraMap (𝓞 L) (q.adicCompletion L) b) ≤ 1 := by
  have h3 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := L) (v := q) b
  exact (h3.trans_le (HeightOneSpectrum.valuation_le_one q b) : _)

theorem mk_eq {y : q.adicCompletion L} {b b' : 𝓞 L}
    (hb : Valued.v (y - algebraMap (𝓞 L) (q.adicCompletion L) b) < 1)
    (hb' : Valued.v (y - algebraMap (𝓞 L) (q.adicCompletion L) b') < 1) :
    Ideal.Quotient.mk q.asIdeal b = Ideal.Quotient.mk q.asIdeal b' := by
  rw [Ideal.Quotient.eq, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
  have h := Valuation.map_sub_lt _ hb' hb
  rw [show (y - algebraMap (𝓞 L) (q.adicCompletion L) b') - (y - algebraMap (𝓞 L) (q.adicCompletion L) b) =
    algebraMap (𝓞 L) (q.adicCompletion L) (b - b') by rw [map_sub]; ring] at h
  have h3 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := L) (v := q) (b - b')
  exact h3.symm.trans_lt h

def rd (y : q.adicCompletion L) : 𝓞 L ⧸ q.asIdeal :=
  if h : Valued.v y ≤ 1 then Ideal.Quotient.mk _ (approx q h).choose else 0

theorem residue_eq_mk_of_valuation_sub_lt_one {y : q.adicCompletion L} (hy : Valued.v y ≤ 1) {b : 𝓞 L}
    (hb : Valued.v (y - algebraMap (𝓞 L) (q.adicCompletion L) b) < 1) :
    rd q y = Ideal.Quotient.mk _ b := by
  rw [rd, dif_pos hy]; exact mk_eq q (approx q hy).choose_spec hb

theorem rd_algebraMap_eq_mk (b : 𝓞 L) : rd q (algebraMap (𝓞 L) (q.adicCompletion L) b) = Ideal.Quotient.mk _ b :=
  residue_eq_mk_of_valuation_sub_lt_one q (int_le q b) (by rw [sub_self, map_zero]; exact zero_lt_one)

theorem rd_eq_one_of_valuation_sub_one_lt {y : q.adicCompletion L} (hy : Valued.v (y - 1) < 1) : rd q y = 1 := by
  have hy1 : Valued.v y ≤ 1 := by
    have : y = (y - 1) + 1 := by ring
    rw [this]; exact (Valuation.map_add _ _ _).trans (max_le hy.le (by rw [map_one]))
  rw [residue_eq_mk_of_valuation_sub_lt_one q hy1 (b := 1) (by rwa [map_one]), map_one]

theorem residue_mul_of_valuation_le_one {y y' : q.adicCompletion L} (hy : Valued.v y ≤ 1) (hy' : Valued.v y' ≤ 1) :
    rd q (y * y') = rd q y * rd q y' := by
  obtain ⟨b, hb⟩ := approx q hy
  obtain ⟨b', hb'⟩ := approx q hy'
  rw [residue_eq_mk_of_valuation_sub_lt_one q hy hb, residue_eq_mk_of_valuation_sub_lt_one q hy' hb', ← map_mul]
  refine residue_eq_mk_of_valuation_sub_lt_one q (by rw [map_mul]; exact mul_le_one' hy hy') ?_
  rw [show y * y' - algebraMap (𝓞 L) (q.adicCompletion L) (b * b') =
    y * (y' - algebraMap (𝓞 L) (q.adicCompletion L) b') +
      algebraMap (𝓞 L) (q.adicCompletion L) b' * (y - algebraMap (𝓞 L) (q.adicCompletion L) b) by
    rw [map_mul]; ring]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    calc Valued.v y * Valued.v (y' - algebraMap (𝓞 L) (q.adicCompletion L) b')
        ≤ 1 * Valued.v (y' - algebraMap (𝓞 L) (q.adicCompletion L) b') := mul_le_mul' hy le_rfl
      _ < 1 := by rw [one_mul]; exact hb'
  · rw [map_mul]
    calc Valued.v (algebraMap (𝓞 L) (q.adicCompletion L) b') * Valued.v (y - algebraMap (𝓞 L) (q.adicCompletion L) b)
        ≤ 1 * Valued.v (y - algebraMap (𝓞 L) (q.adicCompletion L) b) := mul_le_mul' (int_le q b') le_rfl
      _ < 1 := by rw [one_mul]; exact hb

theorem ev_mul' (x y : (FiniteAdeleRing (𝓞 L) L)ˣ) : (x * y).val q = x.val q * y.val q := rfl

theorem ev_inv' (x : (FiniteAdeleRing (𝓞 L) L)ˣ) : x.val q * (x⁻¹).val q = 1 :=
  congrArg (fun a : FiniteAdeleRing (𝓞 L) L => a q) x.mul_inv

theorem ev_one' : (1 : (FiniteAdeleRing (𝓞 L) L)ˣ).val q = 1 := rfl

theorem valuation_unitIdele_le_one (x : UnitIdeles L) : Valued.v ((x : (FiniteAdeleRing (𝓞 L) L)ˣ).val q) ≤ 1 :=
  (mem_unitIdeles_iff₂.1 x.2 q).le

theorem valuation_unitIdele_inv_le_one (x : UnitIdeles L) : Valued.v (((x : (FiniteAdeleRing (𝓞 L) L)ˣ)⁻¹).val q) ≤ 1 :=
  valuation_unitIdele_le_one q x⁻¹

def unitIdeleReduction₂ : UnitIdeles L →* (𝓞 L ⧸ q.asIdeal)ˣ where
  toFun x := ⟨rd q ((x : (FiniteAdeleRing (𝓞 L) L)ˣ).val q), rd q (((x : (FiniteAdeleRing (𝓞 L) L)ˣ)⁻¹).val q),
    by rw [← residue_mul_of_valuation_le_one q (valuation_unitIdele_le_one q x) (valuation_unitIdele_inv_le_one q x), ev_inv', rd_eq_one_of_valuation_sub_one_lt q (by rw [sub_self, map_zero]; exact zero_lt_one)],
    by rw [← residue_mul_of_valuation_le_one q (valuation_unitIdele_inv_le_one q x) (valuation_unitIdele_le_one q x), mul_comm, ev_inv',
      rd_eq_one_of_valuation_sub_one_lt q (by rw [sub_self, map_zero]; exact zero_lt_one)]⟩
  map_one' := Units.ext (rd_eq_one_of_valuation_sub_one_lt q (by rw [OneMemClass.coe_one, ev_one', sub_self, map_zero]; exact zero_lt_one))
  map_mul' x y := Units.ext (by
    show rd q ((x * y : (FiniteAdeleRing (𝓞 L) L)ˣ).val q) = _
    rw [ev_mul', residue_mul_of_valuation_le_one q (valuation_unitIdele_le_one q x) (valuation_unitIdele_le_one q y)]; rfl)

theorem unitIdeleReduction_val (x : UnitIdeles L) : (unitIdeleReduction₂ q x : 𝓞 L ⧸ q.asIdeal) = rd q ((x : (FiniteAdeleRing (𝓞 L) L)ˣ).val q) := rfl
end LocalUnitReduction
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace RootOfUnityCharacter

theorem one_add_pow {R : Type} [CommRing R] {x : R} (hx : x * x = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih]; push_cast; linear_combination (n : R) * hx

theorem sq_zero (l₂ : ℕ) : ((l₂ : ZMod (l₂ ^ 2)) * l₂) = 0 := by
  rw [← Nat.cast_mul, ← sq]; exact ZMod.natCast_self _

def uOne (l₂ : ℕ) : (ZMod (l₂ ^ 2))ˣ where
  val := 1 + l₂
  inv := 1 - l₂
  val_inv := by linear_combination - sq_zero l₂
  inv_val := by linear_combination - sq_zero l₂

theorem uOne_pow (l₂ : ℕ) : uOne l₂ ^ l₂ = 1 := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val]
  show (1 + (l₂ : ZMod (l₂ ^ 2))) ^ l₂ = 1
  rw [one_add_pow (sq_zero l₂), sq_zero, add_zero]

theorem uOne_ne {l₂ : ℕ} (hl : l₂.Prime) : uOne l₂ ≠ 1 := by
  intro e
  have h : ((1 + l₂ : ℕ) : ZMod (l₂ ^ 2)) = ((1 : ℕ) : ZMod (l₂ ^ 2)) := by
    push_cast; exact congrArg Units.val e
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have h2 : 1 + l₂ < l₂ ^ 2 := by nlinarith [hl.two_le]
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by nlinarith [hl.two_le])] at h
  have := hl.two_le
  omega

theorem root_mem {l : ℕ} [Fact l.Prime] {x : (AutomorphyLiftingStatement.Ql l)ˣ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    x ∈ (AutomorphyLiftingStatement.Ol l).unitGroup := by
  rw [Valuation.mem_unitGroup_iff]
  have h : (Valued.v (x : AutomorphyLiftingStatement.Ql l)) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hx, Units.val_one, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hn).1 h

theorem psiEx_holds : IdeleCharacterStatements.PsiEx := by
  intro l _ l₂ hl
  have : NeZero (l₂ ^ 2) := ⟨pow_ne_zero 2 hl.ne_zero⟩
  have : NeZero ((Monoid.exponent (ZMod (l₂ ^ 2))ˣ : ℕ) : AutomorphyLiftingStatement.Ql l) :=
    ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod (l₂ ^ 2))ˣ (AutomorphyLiftingStatement.Ql l)
    (uOne_ne hl)
  have htot : ∀ a : (ZMod (l₂ ^ 2))ˣ, a ^ (l₂ * (l₂ - 1)) = 1 := fun a => by
    have := ZMod.pow_totient a
    rwa [Nat.totient_prime_pow hl (by norm_num), pow_one] at this
  let φ' : (ZMod (l₂ ^ 2))ˣ →* (AutomorphyLiftingStatement.Ql l)ˣ := φ ^ (l₂ - 1)
  have hφ' : ∀ a, φ' a ^ l₂ = 1 := fun a => by
    show (φ a ^ (l₂ - 1)) ^ l₂ = 1
    rw [← map_pow, ← map_pow, ← pow_mul, mul_comm, htot, map_one]
  let ψ : (ZMod (l₂ ^ 2))ˣ →* (AutomorphyLiftingStatement.Ol l)ˣ := (AutomorphyLiftingStatement.Ol l).unitGroupMulEquiv.toMonoidHom.comp
    (φ'.codRestrict _ fun a => root_mem hl.ne_zero (hφ' a))
  refine ⟨ψ, fun a => ?_, fun a ha => ?_⟩
  · have : (φ'.codRestrict _ fun a => root_mem hl.ne_zero (hφ' a)) a ^ l₂ = 1 := Subtype.ext (hφ' a)
    show (AutomorphyLiftingStatement.Ol l).unitGroupMulEquiv _ ^ l₂ = 1
    rw [← map_pow, this, map_one]
  · have ea : a = uOne l₂ := Units.ext ha
    subst ea
    intro e
    have e2 : φ' (uOne l₂) = 1 := by
      have := congrArg (fun y => ((AutomorphyLiftingStatement.Ol l).unitGroupMulEquiv.symm y : (AutomorphyLiftingStatement.Ql l)ˣ)) e
      simpa [ψ] using this
    apply hφ
    have h1 : φ (uOne l₂) ^ l₂ = 1 := by rw [← map_pow, uOne_pow, map_one]
    have h2 : φ (uOne l₂) ^ (l₂ - 1) = 1 := e2
    have : φ (uOne l₂) ^ (l₂ - 1 + 1) = 1 := by
      rw [Nat.sub_add_cancel hl.one_le]; exact h1
    rwa [pow_succ, h2, one_mul] at this
end RootOfUnityCharacter
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace IdeleKernelOpen
open NumberField IsDedekindDomain IdeleCharacterStatements
variable {L : Type} [Field L] [NumberField L]

theorem ev_mul (x y : (FiniteAdeleRing (𝓞 L) L)ˣ) (v : HeightOneSpectrum (𝓞 L)) :
    (x * y).val v = x.val v * y.val v := rfl

theorem ev_inv_mul (x : (FiniteAdeleRing (𝓞 L) L)ˣ) (v : HeightOneSpectrum (𝓞 L)) :
    (x⁻¹).val v * x.val v = 1 := by
  have := congrArg (fun a : FiniteAdeleRing (𝓞 L) L => a v) x.inv_mul
  exact this

def UnitIdelesCongruentOne (q : HeightOneSpectrum (𝓞 L)) : Subgroup (FiniteAdeleRing (𝓞 L) L)ˣ where
  carrier := {x | x ∈ UnitIdeles L ∧ Valued.v (x.val q - 1) < 1}
  one_mem' := ⟨(UnitIdeles L).one_mem, by
    show Valued.v ((1 : FiniteAdeleRing (𝓞 L) L) q - 1) < 1
    rw [show (1 : FiniteAdeleRing (𝓞 L) L) q = 1 from rfl, sub_self, map_zero]; exact zero_lt_one⟩
  mul_mem' := fun {x y} hx hy => ⟨(UnitIdeles L).mul_mem hx.1 hy.1, by
    rw [ev_mul, show x.val q * y.val q - 1 = x.val q * (y.val q - 1) + (x.val q - 1) by ring]
    refine Valuation.map_add_lt _ ?_ hx.2
    rw [map_mul, mem_unitIdeles_iff₂.1 hx.1 q, one_mul]; exact hy.2⟩
  inv_mem' := fun {x} hx => ⟨(UnitIdeles L).inv_mem hx.1, by
    have e : (x⁻¹).val q - 1 = (x⁻¹).val q * (-(x.val q - 1)) := by
      linear_combination ev_inv_mul x q
    rw [e, map_mul, Valuation.map_neg, mem_unitIdeles_iff₂.1 ((UnitIdeles L).inv_mem hx.1) q, one_mul]; exact hx.2⟩

theorem isOpen_unitIdeles₂ : IsOpen (UnitIdeles L : Set (FiniteAdeleRing (𝓞 L) L)ˣ) := by
  have hc : Continuous fun x : (FiniteAdeleRing (𝓞 L) L)ˣ => ((1 : (({w : InfinitePlace L // w.IsReal} → ℝˣ) ×
      ({w : InfinitePlace L // w.IsComplex} → ℂˣ))), x) := continuous_const.prodMk continuous_id
  have := (WeilDeligneTheory.isOpen_idelesUnitOutside (k := L) ∅).preimage hc
  convert this using 1
  ext x
  simp only [SetLike.mem_coe, Set.mem_preimage, WeilDeligneTheory.mem_idelesUnitOutside₂, mem_unitIdeles_iff₂]
  exact ⟨fun h v _ => h v, fun h v => h v (Set.notMem_empty v)⟩

theorem isOpen_q (q : HeightOneSpectrum (𝓞 L)) :
    IsOpen {x : (FiniteAdeleRing (𝓞 L) L)ˣ | Valued.v (x.val q - 1) < 1} := by
  have hc0 : Continuous fun x : (FiniteAdeleRing (𝓞 L) L)ˣ => ((1 : (({w : InfinitePlace L // w.IsReal} → ℝˣ) ×
      ({w : InfinitePlace L // w.IsComplex} → ℂˣ))), x) := continuous_const.prodMk continuous_id
  have hc : Continuous fun x : (FiniteAdeleRing (𝓞 L) L)ˣ =>
      ((WeilDeligneTheory.evI q ((1 : (({w : InfinitePlace L // w.IsReal} → ℝˣ) ×
      ({w : InfinitePlace L // w.IsComplex} → ℂˣ))), x) : q.adicCompletion L) - 1) :=
    (Units.continuous_val.comp ((WeilDeligneTheory.continuous_ideleComponent₄ q).comp hc0)).sub continuous_const
  convert (Valued.isOpen_ball _ 1).preimage hc using 1
  ext x
  show Valued.v (x.val q - 1) < 1 ↔ Valued.v.restrict (x.val q - 1) < 1
  have h := Valuation.restrict_lt_iff (v := (Valued.v : Valuation (q.adicCompletion L) _))
    (x := x.val q - 1) (y := 1)
  rw [map_one, map_one] at h
  exact h.symm

theorem oneUnitIdelesContainOpenSubgroup_holds : OneUnitIdelesContainOpenSubgroup := by
  intro L _ _ q
  refine ⟨UnitIdelesCongruentOne q, ?_, fun x hx => hx⟩
  exact isOpen_unitIdeles₂.inter (isOpen_q q)
end IdeleKernelOpen
end WeightedShifting
end
end
section
namespace WeightedShifting
namespace CharacterExtensionLemmas
variable {G M : Type} [CommGroup G] [CommGroup M] {P : Subgroup G} {U : Subgroup G}

theorem wd_eq {χ : U →* M} (hP : ∀ u : U, (u : G) ∈ P → χ u = 1) {p p' : G} (hp : p ∈ P) (hp' : p' ∈ P)
    {u u' : U} (e : p * u = p' * u') : χ u = χ u' := by
  have h1 : ((u * u'⁻¹ : U) : G) ∈ P := by
    have : ((u * u'⁻¹ : U) : G) = p' * p⁻¹ := by
      have e2 : (u : G) = p⁻¹ * (p' * u') := eq_inv_mul_of_mul_eq e
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_eq_iff_eq_mul, e2, mul_left_comm, mul_assoc]
    rw [this]; exact P.mul_mem hp' (P.inv_mem hp)
  have h2 := hP _ h1
  rw [map_mul, map_inv, mul_inv_eq_one] at h2
  exact h2

theorem pow_red {m : M} {l₂ h h' : ℕ} (hm : m ^ l₂ = 1) (hh : h * h' % l₂ = 1) : m ^ (h * h') = m := by
  rw [← Nat.div_add_mod (h * h') l₂, hh, pow_add, pow_mul, hm, one_pow, one_mul, pow_one]

theorem ext_char (h h' l₂ : ℕ) (hh : h * h' % l₂ = 1)
    (hG : ∀ x : G, ∃ p ∈ P, ∃ u : U, x ^ h = p * u)
    (χ : U →* M) (hχ : ∀ u, χ u ^ l₂ = 1) (hP : ∀ u : U, (u : G) ∈ P → χ u = 1) :
    ∃ η : G →* M, (∀ p ∈ P, η p = 1) ∧ ∀ u : U, η u = χ u := by
  choose p hp u hu using hG
  refine ⟨{ toFun := fun x => χ (u x) ^ h', map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
  · have : χ (u 1) = χ 1 := wd_eq hP (hp 1) P.one_mem (by rw [← hu]; simp)
    simp [this]
  · intro x y
    have : χ (u (x * y)) = χ (u x * u y) := wd_eq hP (hp _) (P.mul_mem (hp x) (hp y)) (by
      rw [← hu, mul_pow, hu x, hu y, Subgroup.coe_mul]; exact mul_mul_mul_comm _ _ _ _)
    simp only [this, map_mul, mul_pow]
  · intro q hq
    have : χ (u q) = χ 1 := wd_eq hP (hp q) (P.pow_mem hq h) (by rw [← hu]; simp)
    simp [this]
  · intro v
    have : χ (u v) = χ (v ^ h) := wd_eq hP (hp _) P.one_mem (by rw [← hu]; simp)
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, this, map_pow, ← pow_mul]
    exact pow_red (hχ v) hh
end CharacterExtensionLemmas
end WeightedShifting
end
section
noncomputable section
namespace WeightedShifting
namespace IdeleCharacterExtension
open NumberField IsDedekindDomain IdeleCharacterStatements
open scoped Classical

theorem localIdele_mem_units_of_valuation_eq_one {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (z : (w.adicCompletion L)ˣ)
    (hz : Valued.v (z : w.adicCompletion L) = 1) : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 ∈ UnitIdeles L := by
  rw [mem_unitIdeles_iff₂]
  intro v
  by_cases h : v = w
  · subst h
    exact (AutomorphicRepresentationsGL.ev_update_self v 1 z.val).symm ▸ hz
  · have := AutomorphicRepresentationsGL.ev_update_ne h 1 z.val
    change Valued.v (AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w 1 z.val)) = 1
    rw [this]; exact map_one _

theorem localIdele_val₂ {L : Type} [Field L] [NumberField L] (w v : HeightOneSpectrum (𝓞 L)) (z : (w.adicCompletion L)ˣ) :
    ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 : FiniteAdeleRing (𝓞 L) L) v = AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w 1 z.val) := rfl

theorem extEx_of (h1 : TrivialClassIdeleDecomposition) (h2 : UnitIdeleCharacterExists) (h3 : OneUnitIdelesContainOpenSubgroup) (h4 : PsiEx) : RayClassExistenceStatements.ExtEx := by
  intro L _ _ l _ q₂ l₂ hl hh hd hu
  obtain ⟨θ, hθ, hθ1, hθP, x₀, hx₀, hx₀v⟩ := h2 L q₂ l₂ hl hd hu
  obtain ⟨V, hVo, hV⟩ := h3 L q₂
  obtain ⟨ψ, hψ, hψ1⟩ := h4 l l₂ hl
  obtain ⟨h', hh'⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hh)) hl.one_lt
  have hG : ∀ x : (FiniteAdeleRing (𝓞 L) L)ˣ, ∃ p ∈ (FiniteAdeleRing.unitEmbedding (𝓞 L) L).range,
      ∃ u : UnitIdeles L, x ^ Fintype.card (ClassGroup (𝓞 L)) = p * u := by
    intro x
    obtain ⟨a, ha⟩ := h1 L (x ^ Fintype.card (ClassGroup (𝓞 L))) (by rw [map_pow, pow_card_eq_one])
    refine ⟨FiniteAdeleRing.unitEmbedding (𝓞 L) L a⁻¹, ⟨_, rfl⟩, ⟨_, ha⟩, ?_⟩
    show _ = _ * (x ^ _ * _)
    rw [map_inv, mul_comm (x ^ _), inv_mul_cancel_left]
  obtain ⟨η₀, hηP, hηU⟩ := CharacterExtensionLemmas.ext_char _ h' l₂ hh'.2 hG θ hθ hθP
  have : NeZero (l₂ ^ 2) := ⟨pow_ne_zero 2 hl.ne_zero⟩
  have hker : V ≤ η₀.ker := fun x hx => by
    rw [MonoidHom.mem_ker]
    have := hηU ⟨x, (hV x hx).1⟩
    rw [this]; exact hθ1 _ (hV x hx).2
  let η : LocalGlobalTorsion.RC L (ZMod (l₂ ^ 2)) :=
    ⟨η₀, Subgroup.isOpen_mono hker hVo, fun a => hηP _ ⟨a, rfl⟩⟩
  refine ⟨ZMod (l₂ ^ 2), inferInstance, η, ψ, inferInstance, hψ, ?_, ?_⟩
  · intro w hw y hy
    have hy0 : y ≠ 0 := fun e => by simp [e] at hy
    have hm := localIdele_mem_units_of_valuation_eq_one w (Units.mk0 y hy0) hy
    show ψ (if h : y = 0 then 1 else η₀ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y h)).2) = 1
    rw [dif_neg hy0]
    have := hηU ⟨_, hm⟩
    simp only at this
    rw [this, hθ1, map_one]
    show Valued.v (((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y hy0)).2 : FiniteAdeleRing (𝓞 L) L) q₂ - 1) < 1
    rw [localIdele_val₂, AutomorphicRepresentationsGL.ev_update_ne (Ne.symm hw), map_one, sub_self, map_zero]
    exact zero_lt_one
  · set y : TameTaylorWilesSystems.Fv q₂ := ((x₀ : (FiniteAdeleRing (𝓞 L) L)ˣ) : FiniteAdeleRing (𝓞 L) L) q₂ with hy
    have hyv : Valued.v y = 1 := mem_unitIdeles_iff₂.1 x₀.2 q₂
    have hy0 : y ≠ 0 := fun e => by simp [e] at hyv
    refine ⟨y, hyv, ?_⟩
    have he : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ (Units.mk0 y hy0)).2 = x₀ := by
      refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun v => ?_)
      show ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ (Units.mk0 y hy0)).2 : FiniteAdeleRing (𝓞 L) L) v = _
      rw [localIdele_val₂]
      by_cases hv : v = q₂
      · subst hv; rw [AutomorphicRepresentationsGL.ev_update_self]; rfl
      · rw [AutomorphicRepresentationsGL.ev_update_ne hv]
        exact (hx₀ v hv).symm
    show ψ (if h : y = 0 then 1 else η₀ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ q₂ (Units.mk0 y h)).2) ≠ 1
    rw [dif_neg hy0, he]
    have := hηU x₀
    rw [this]
    exact hψ1 _ hx₀v
end IdeleCharacterExtension
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace LocalCharacterConstruction
open NumberField IsDedekindDomain IdeleCharacterStatements LocalUnitReduction
open scoped Classical
variable {L : Type} [Field L] [NumberField L]

theorem val_emb (a : Lˣ) (v : HeightOneSpectrum (𝓞 L)) :
    Valued.v ((FiniteAdeleRing.unitEmbedding (𝓞 L) L a).val v) = v.valuation L a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := v) (a : L)

theorem int_of {a : Lˣ} (h : FiniteAdeleRing.unitEmbedding (𝓞 L) L a ∈ UnitIdeles L) :
    ∃ b : 𝓞 L, algebraMap (𝓞 L) L b = a :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L) L (a : L) fun v =>
    ((val_emb a v).symm.trans (mem_unitIdeles_iff₂.1 h v)).le

theorem unit_of {a : Lˣ} (h : FiniteAdeleRing.unitEmbedding (𝓞 L) L a ∈ UnitIdeles L) :
    ∃ u : (𝓞 L)ˣ, algebraMap (𝓞 L) L u = a := by
  obtain ⟨b, hb⟩ := int_of h
  obtain ⟨b', hb'⟩ := int_of (a := a⁻¹) (by rw [map_inv]; exact (UnitIdeles L).inv_mem h)
  have e : b * b' = 1 := IsFractionRing.injective (𝓞 L) L (by
    rw [map_mul, hb, hb', map_one, Units.val_inv_eq_inv_val, mul_inv_cancel₀ a.ne_zero])
  exact ⟨⟨b, b', e, by rw [mul_comm]; exact e⟩, hb⟩

theorem locCh_holds : UnitIdeleCharacterExists := by
  intro L _ _ q l₂ hl hd hu
  have : q.asIdeal.IsMaximal := q.isMaximal
  have : Finite (𝓞 L ⧸ q.asIdeal) := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 L ⧸ q.asIdeal)ˣ)
  have hord : orderOf (RootOfUnityCharacter.uOne l₂) ∣ orderOf g := by
    have hc : Nat.card (𝓞 L ⧸ q.asIdeal)ˣ = Nat.card (𝓞 L ⧸ q.asIdeal) - 1 := by
      let _ := Ideal.Quotient.field q.asIdeal
      exact Nat.card_units _
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hc, ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply]
    exact (orderOf_dvd_of_pow_eq_one (RootOfUnityCharacter.uOne_pow l₂)).trans hd
  set T := monoidHomOfForallMemZpowers hg hord with hTd
  have hTg : T g = RootOfUnityCharacter.uOne l₂ := monoidHomOfForallMemZpowers_apply_gen hg hord
  have hT : ∀ w, T w ^ l₂ = 1 := fun w => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg w)
    rw [← hk, map_zpow, hTg, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      RootOfUnityCharacter.uOne_pow, one_zpow]
  refine ⟨T.comp (unitIdeleReduction₂ q), fun x => hT _, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have : unitIdeleReduction₂ q x = 1 := Units.ext (by rw [unitIdeleReduction_val, rd_eq_one_of_valuation_sub_one_lt q hx]; rfl)
    simp [this]
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨u, hua⟩ := unit_of (a := a) (by rw [ha]; exact x.2)
    obtain ⟨z, hz⟩ := hu u
    have hxq : (x : (FiniteAdeleRing (𝓞 L) L)ˣ).val q = algebraMap (𝓞 L) (q.adicCompletion L) u := by
      rw [← ha, IsScalarTower.algebraMap_apply (𝓞 L) L (q.adicCompletion L), hua]; rfl
    have hr : (unitIdeleReduction₂ q x : 𝓞 L ⧸ q.asIdeal) = Ideal.Quotient.mk _ z ^ l₂ := by
      rw [unitIdeleReduction_val, hxq, rd_algebraMap_eq_mk, ← map_pow, Ideal.Quotient.eq]; exact hz
    have hzu : IsUnit (Ideal.Quotient.mk q.asIdeal z) :=
      (isUnit_pow_iff hl.ne_zero).1 (hr ▸ (unitIdeleReduction₂ q x).isUnit)
    have : unitIdeleReduction₂ q x = hzu.unit ^ l₂ := Units.ext (by rw [hr, Units.val_pow_eq_pow_val, IsUnit.unit_spec])
    show T (unitIdeleReduction₂ q x) = 1
    rw [this, map_pow, hT]
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 L ⧸ q.asIdeal)
    have hbq : b ∉ q.asIdeal := fun h => g.ne_zero (by rw [← hb, Ideal.Quotient.eq_zero_iff_mem]; exact h)
    set y := algebraMap (𝓞 L) (q.adicCompletion L) b with hyd
    have hyv : Valued.v y = 1 := by
      have h3 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := L) (v := q) b
      refine h3.trans (le_antisymm (HeightOneSpectrum.valuation_le_one q b) ?_)
      exact not_lt.1 fun h => hbq ((HeightOneSpectrum.valuation_lt_one_iff_mem q b).1 h)
    have hy0 : y ≠ 0 := fun e => by simp [e] at hyv
    refine ⟨⟨(AutomorphicRepresentationsGL.localIdeleEmbedding₂ q (Units.mk0 y hy0)).2, IdeleCharacterExtension.localIdele_mem_units_of_valuation_eq_one q _ hyv⟩, fun w hw => ?_, ?_⟩
    · show ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ q (Units.mk0 y hy0)).2 : FiniteAdeleRing (𝓞 L) L) w = 1
      rw [IdeleCharacterExtension.localIdele_val₂, AutomorphicRepresentationsGL.ev_update_ne hw, map_one]
    · have hq : ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ q (Units.mk0 y hy0)).2 : FiniteAdeleRing (𝓞 L) L) q = y := by
        rw [IdeleCharacterExtension.localIdele_val₂, AutomorphicRepresentationsGL.ev_update_self]; rfl
      have : unitIdeleReduction₂ q ⟨(AutomorphicRepresentationsGL.localIdeleEmbedding₂ q (Units.mk0 y hy0)).2, IdeleCharacterExtension.localIdele_mem_units_of_valuation_eq_one q _ hyv⟩ = g := Units.ext (by
        rw [unitIdeleReduction_val]
        show rd q (((AutomorphicRepresentationsGL.localIdeleEmbedding₂ q (Units.mk0 y hy0)).2 : FiniteAdeleRing (𝓞 L) L) q) = _
        rw [hq, hyd, rd_algebraMap_eq_mk, hb])
      show ((T (unitIdeleReduction₂ q _) : (ZMod (l₂ ^ 2))ˣ) : ZMod (l₂ ^ 2)) = _
      rw [this, hTg]; rfl
end LocalCharacterConstruction
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem extEx_holds : RayClassExistenceStatements.ExtEx :=
  IdeleCharacterExtension.extEx_of PrincipalIdeleDecomposition.trivialClassIdeleDecomposition_holds LocalCharacterConstruction.locCh_holds IdeleKernelOpen.oneUnitIdelesContainOpenSubgroup_holds RootOfUnityCharacter.psiEx_holds
end WeightedShifting
end
