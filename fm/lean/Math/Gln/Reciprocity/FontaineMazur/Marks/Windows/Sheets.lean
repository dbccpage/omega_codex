import Gln.Reciprocity.FontaineMazur.Marks.Windows.Halving
import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.PairingPeriodic
import Gln.ForMathlib.LFunction.Artin.PrimeSums

later_mathlib

open NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone Finset FiltrationCone ModP
  DigitProfile Function Filter LatticeBox Module LocalFrame
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 600000
noncomputable section
namespace FontaineMazurTheory.Windows

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ] [DecidableEq κ]
  {A : FiltrationCone F} {l : ℝ≥0} {V : SampleSpace → R} {k k' : κ}

theorem uniform_equiv {α β : Type} {E : SampleSpace → α} (h : Uniform E) (e : α ≃ β) : Uniform (e ∘ E) :=
  h.comp ⟨Unit, fun _ => (), (e.trans (Equiv.prodPUnit _).symm).bijective⟩

abbrev sheet (C : SplittingHoms F R κ) (k : κ) (V : SampleSpace → R) : SampleSpace → 𝓞 F :=
  fun o => C.hom (V o) k

theorem point_single (C : SplittingHoms F R κ) (hV : IsLocal V) :
    C.digitPoint A (Pi.single k (rampOn l)) V = z A l (sheet C k V) := by
  rw [SplittingHoms.digitPoint, ← A.digitPoint_comp (κ' := Unit) ⟨fun _ => k, fun _ _ _ => rfl⟩ (hV.comp _)
    fun i h => Pi.single_eq_of_ne (fun e => h ⟨(), e.symm⟩) _]
  exact congrArg (A.digitPoint · _) (funext fun _ => Pi.single_eq_same ..)

theorem full_sheets (C : SplittingHoms F R κ) {ω : Basis κ ℤ R} {p : ℕ} (hp : p.Prime) (hl : 0 < l)
    (hV : UniformMod ω p V) : A.HasFullNorm (fun _ => rampOn l) (C.hom ∘ V) := by
  have sum : IsWindowSum p p (window 1 l (p * l)) := by
    simpa using isWindowSum_window hp (NNReal.coe_pos.2 hl) 1 1
  exact (sum.hasFullNorm_hom hV).of_le_smul fun _ => rampOn_le (by gcongr; exact_mod_cast hp.two_le)

theorem full_sheet (C : SplittingHoms F R κ) {ω : Basis κ ℤ R} {p : ℕ} (hp : p.Prime) (hl : 0 < l)
    (hV : UniformMod ω p V) (k : κ) : Full A l (sheet C k V) :=
  (full_sheets C hp hl hV).comp_of_injective (e := fun _ : Unit => k) fun _ _ _ => rfl

theorem inner_sheets (C : SplittingHoms F R κ) {ω : Basis κ ℤ R} {p : ℕ} (hp : p.Prime) (hl : 0 < l)
    (hV : UniformMod ω p V) (ne : k ≠ k') : ⟪z A l (sheet C k V), z A l (sheet C k' V)⟫ = 0 := by
  have := (full_sheets (A := A) C hp hl hV).comp_of_injective (e := Sum.elim (fun _ : Unit => k) fun _ : Unit => k')
    (by rintro (_ | _) (_ | _) <;> simp [ne, ne.symm])
  refine inner_z ?_
  unfold FullPair
  convert this using 1
  · rfl
  · funext o i
    cases i <;> rfl

omit [Fintype κ] in
theorem single_value {μ} : ((Pi.single k (rampOn l 0) : κ → Profile) k' μ : ℝ) =
    if k' = k ∧ l < μ ∧ μ ≤ 2 * l then μ else 0 := by
  by_cases h : k' = k <;> simp [h, rampOn_apply]

theorem weighted_eq {p : ℕ} (φ : Frobenius κ p) (hl : (0 : ℝ) < l) (i : ℕ) (k : κ) :
    φ.weightedDigits hl {i} (Pi.single ((φ.c ^ i) k) (rampOn l 0)) =
      ((p : ℝ≥0) ^ i)⁻¹ • (Pi.single k (rampOn (p ^ i * l)) : κ → DigitProfile) := by
  have pos := φ.pow_pos i
  have two : (2 : ℝ) ≤ p := mod_cast φ.one_lt
  funext k'
  refine DigitProfile.ext fun j => Profile.ext fun μ => NNReal.eq ?_
  have right : (((Pi.single k (rampOn (p ^ i * l)) : κ → DigitProfile) k') j μ : ℝ) =
      if k' = k ∧ j = 0 ∧ p ^ i * l < μ ∧ μ ≤ 2 * (p ^ i * l) then μ else 0 := by
    by_cases h : k' = k <;> simp [h, rampOn_apply]
  change _ = ((p : ℝ) ^ i)⁻¹ * ((Pi.single k (rampOn (p ^ i * l)) : κ → DigitProfile) k') j μ
  rw [right]
  by_cases mem : μ ∈ period p l i
  · rw [Frobenius.weightedDigits_apply_of_mem mem, apply_ite NNReal.toReal, single_value]
    simp only [Multiset.count_singleton_self, EmbeddingLike.apply_eq_iff_eq, lt_div_iff₀' pos,
      div_le_iff₀' pos, mul_left_comm _ (2 : ℝ), Nat.lt_one_iff]
    by_cases hj : j = 0 <;> simp [hj, div_eq_inv_mul]
  · rw [if_neg fun h => mem ⟨h.2.2.1, h.2.2.2.trans (by gcongr)⟩, mul_zero, NNReal.coe_eq_zero]
    by_contra ne
    obtain ⟨i', mem', lt⟩ := Frobenius.exists_mem_period ne
    obtain rfl : i' = i := Multiset.mem_singleton.1 (Multiset.count_pos.1 (by omega))
    exact mem mem'

section Frame
variable {Φ : LocalFrame A R κ κ} {φ : Frobenius κ Φ.p} (h : Φ.IsFrobenius φ) (hl : 0 < l)

local notation "𝐳" l:max k:max V:max => z A l (sheet (toSplittingHoms Φ) k V)

theorem point_zero (φ : Frobenius κ Φ.p) (hV : IsLocal V) :
    Φ.digitPoint A (φ.weightedDigits (t := l) hl {0} (Pi.single k (rampOn l 0))) V = 𝐳 l k V := by
  have := weighted_eq φ (l := l) hl 0 k
  simp only [pow_zero, Equiv.Perm.one_apply, inv_one, one_mul, one_smul] at this
  rw [this, point_single _ hV]

omit [Fintype κ] in
theorem single_small (k' : κ) (μ : ℝ) (lt : μ > l) : ((Pi.single k (rampOn l 0) : κ → Profile) k' μ : ℝ) ≤ μ := by
  rw [single_value]
  split_ifs <;> linarith [l.coe_nonneg]

include h hl

theorem frobenius (hV : UniformMod Φ.basis (Φ.p ^ 2) V) (k : κ) :
    Φ.pairing.SamePairing (𝐳 l (φ.c k) V) ((Φ.p : ℝ≥0)⁻¹ • 𝐳 (Φ.p * l) k V) := by
  have := h.samePairing_weightedDigits (t := l) hl (K := {0}) (K' := {1}) (M := {0, 1}) (by simp) (by simp) hV rfl
    (single_small (k := φ.c k))
  have up := weighted_eq φ (l := l) hl 1 k
  simp only [pow_one] at up
  rwa [point_zero hl φ hV.isLocal, up, SplittingHoms.digitPoint_smul, point_single _ hV.isLocal] at this

theorem preserved (hV : UniformMod Φ.basis Φ.p V) : Φ.PreservesInner (𝐳 l k V) (𝐳 l k' V) := by
  rw [← point_zero hl φ hV.isLocal, ← point_zero hl φ hV.isLocal]
  exact (h.isCentral_weightedDigits _ {0} _).preservesInner (Z := fun _ => ()) (by simpa using hV)
    (φ.eqOneOnSupport_weightedDigits _ le_rfl _)

theorem periodic (hV : UniformMod Φ.basis Φ.p V) {T} (hT : IsLocal T) :
    Φ.pairing.SamePairing (𝐳 l k V) (𝐳 l k (V + Φ.p • T)) := by
  rw [← point_zero hl φ hV.isLocal, ← point_zero hl φ (hV.add_smul_self hT).isLocal]
  simpa only [Multiset.card_singleton, pow_one] using h.samePairing_add_smul (t := l) hl (M := {0}) (V := V)
    (Frobenius.weightedDigits_le (single_small (k := k))) (by simpa using hV) hT

theorem dropped {β : Type} {Z : SampleSpace → β} (hV : UniformMod Φ.basis Φ.p V Z) {y : A} [IsCentered y]
    (hy : DependsOnVar y Z) : Φ.pairing.pair y (𝐳 l k V) ≤ 0 := by
  have := (h.isDroppable (t := l) hl (M := {0}) (n := 1) (γ := Pi.single k (rampOn l 0)) le_rfl).pairing_le
    Φ.pairing (W := V) (by simpa using hV) (.zero Z) hy
  rwa [zero_coneAdd, point_zero hl φ hV.isLocal, BusemannPairing.zero_right] at this

end Frame

section Contact
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {𝔭 : HeightOneSpectrum (𝓞 F)} {x x' y y' n i : A} {r D : ℝ}

local notation "β" 𝔭:max => BusemannPairing.pair (LocalPairing.toBusemannPairing (localPairingAt A 𝔭))

theorem moved (S : Finset (HeightOneSpectrum (𝓞 F))) (y : A) (hx : NearHeightLE r x D) (free : HeightLE n 0) :
    NearHeightLE r (x ∔ n) (D + 2 * ((∑ 𝔮 ∈ S, 𝔮.normalizedLogNorm) * ‖y‖ * r) -
      ∑ 𝔮 ∈ S, 𝔮.normalizedLogNorm * ((β 𝔮) x y + (β 𝔮) n y - (β 𝔮) (x ∔ n) y)) := by
  have one : coneSum (univ : Finset Unit) (fun _ => x) = x := by simp
  have := nearHeightLE_coneSum_sub_gain (ι := Unit) (S := S) (fun _ => hx) free le_rfl (EuclideanCone.norm_nonneg y)
    (gain := fun 𝔮 => (β 𝔮) x y + (β 𝔮) n y - (β 𝔮) (x ∔ n) y) fun 𝔮 _ => ⟨y, le_rfl, by rw [one]; simp⟩
  rw [one] at this
  simpa using this

theorem contact (off : 𝔭 ∉ S) (hy : NearHeightLE r y D) (hn : HeightLE n 0) (hi : HeightLE i 0)
    (gain : ∀ 𝔮 ∈ S, (β 𝔮) (y ∔ n ∔ i) y ≤ 0 ∧ 0 ≤ (β 𝔮) n y ∧ 0 ≤ (β 𝔮) i y) {t : ℝ≥0} (ht : t ≤ 1) :
    letI W := ∑ 𝔮 ∈ S, 𝔮.normalizedLogNorm
    𝔭.normalizedLogNorm * (t * ((β 𝔭) n y - ⟪n, y⟫) - t ^ 2 * ‖n‖ ^ 2 / 2) ≤
      D - W * ‖y‖ ^ 2 + (6 * W + 2 * 𝔭.normalizedLogNorm) * (‖y‖ * r) := by
  classical
  have free (c : ℝ≥0) : HeightLE (c • n) 0 := by simpa using hn.smul c
  have total := lipschitzHeight_nonneg.trans
    (moved S y (moved S y (moved (insert 𝔭 S) y hy (free t)) (free (1 - t))) hi 0)
  rw [coneAdd_smul_coneAdd_smul, add_tsub_cancel_of_le ht, one_smul, sum_insert off, sum_insert off] at total
  have own (𝔮) : ‖y‖ ^ 2 ≤ (β 𝔮) y y := inner_self y ▸ LocalPairing.inner_le_pairing ..
  have others := sum_le_sum fun 𝔮 (mem : 𝔮 ∈ S) => mul_le_mul_of_nonneg_left (show ‖y‖ ^ 2 ≤
    ((β 𝔮) y y + (β 𝔮) (t • n) y - (β 𝔮) (y ∔ t • n) y) + ((β 𝔮) (y ∔ t • n) y + (β 𝔮) ((1 - t) • n) y - (β 𝔮) (y ∔ n) y) +
      ((β 𝔮) (y ∔ n) y + (β 𝔮) i y - (β 𝔮) (y ∔ n ∔ i) y) by
      simp only [BusemannPairing.smul_left, NNReal.coe_sub ht, NNReal.coe_one]
      linarith [own 𝔮, gain 𝔮 mem]) 𝔮.normalizedLogNorm_pos.le
  simp only [mul_add, sum_add_distrib, ← sum_mul] at others
  have here : t * ((β 𝔭) n y - ⟪n, y⟫) - t ^ 2 * ‖n‖ ^ 2 / 2 ≤ (β 𝔭) y y + (β 𝔭) (t • n) y - (β 𝔭) (y ∔ t • n) y := by
    have := (A.localPairingAt 𝔭).defect_nonneg (y ∔ t • n) y
    rw [BusemannPairing.defect, norm_coneAdd_sq, EuclideanCone.norm_smul, EuclideanCone.inner_smul_right, inner_comm] at this
    rw [BusemannPairing.smul_left]
    linarith [own 𝔭]
  rw [NNReal.coe_zero] at total
  linarith [mul_le_mul_of_nonneg_left here 𝔭.normalizedLogNorm_pos.le]

theorem cancel {P : ResiduePoint (𝓞 F)} (B : LocalPairing A P) (same : B.SamePairing y y')
    (opposite : IsOpposite (P.red n) (P.red i)) (hx : Splits n i x) (hx' : Splits n i x')
    (mass : ⟪x, i⟫ = ⟪x', i⟫) (eq : y ∔ n = x ∔ n) (eq' : y' ∔ n = x' ∔ n) (s : ℝ≥0) :
    s * (‖x'‖ ^ 2 - B.pair x' x) ≤ s ^ 2 * ‖x' ∔ n‖ ^ 2 / 2 + (B.pair n y - ⟪n, y⟫) := by
  have opp := ResiduePoint.isOpposite_of_red opposite
  have hv : Splits n i (x' ∔ n) := .coneAdd opp hx' opp.splits_left
  have four := B.two_directions n (s • (x' ∔ n)) (y ∔ n) y
  grw [B.defect_le_dist_sq, dist_comm (y ∔ n), dist_self_coneAdd, dist_sq_eq, B.smul_left, B.smul_left,
    EuclideanCone.norm_smul, EuclideanCone.inner_smul_right] at four
  have self : ‖n‖ ^ 2 + ⟪n, y⟫ ≤ B.pair n (y ∔ n) := by
    rw [← inner_self_coneAdd, coneAdd_comm]
    exact B.inner_le_pairing ..
  have back := B.pairing_add_le_pairing_coneAdd_left x (ResiduePoint.preservesInner_of_splits opposite.symm hv.symm)
  rw [Splits.coneAdd_coneAdd_eq_self opp hx'] at back
  have key : ‖x'‖ ^ 2 - B.pair x' x ≤ ⟪n, x' ∔ n⟫ - (B.pair (x' ∔ n) (y ∔ n) - B.pair (x' ∔ n) y) := by
    have norm := norm_coneAdd_sq_eq_inner_add_inner y' n
    rw [eq', norm_coneAdd_sq_eq_inner_add_inner] at norm
    rw [eq, B.pairing_coneAdd opposite hx hv, same]
    linarith [B.inner_le_pairing (x' ∔ n) y', B.inner_le_pairing i x, inner_comm i x, inner_comm n (x' ∔ n),
      inner_comm x' (x' ∔ n), inner_self_coneAdd x' n, hx'.inner_eq_neg]
  linarith [mul_le_mul_of_nonneg_left key s.coe_nonneg]

end Contact

variable (C : SplittingHoms F R κ) (ω : Basis κ ℤ R)

variable (A) in
abbrev frame (𝔭 : HeightOneSpectrum (𝓞 F)) : LocalFrame A R κ κ := ⟨C, 𝔭.point, ω⟩

omit [NumberField F] [DecidableEq κ] in
theorem boxRep_mem {q : ℕ} [NeZero q] (e : κ → ZMod q) (k : κ) :
    C.hom (boxRep ω e) k ∈ smallCombinations (fun j => C.hom (ω j) k) univ q := by
  refine ⟨0, ω.repr (boxRep ω e), by simp, fun j => mod_cast abs_repr_boxRep_le ω e j, ?_⟩
  conv_lhs => rw [← ω.sum_repr (boxRep ω e)]
  simp [-repr_boxRep, -Basis.sum_repr]

variable {N : ℕ} [NeZero N] {E : SampleSpace → κ → ZMod N} (hE : Uniform E) (even : 2 ∣ N)
include hE even

omit [NeZero N] in
theorem full_box (hl : 0 < l) (k : κ) : Full A l (sheet C k (boxRep ω ∘ E)) :=
  full_sheet C Nat.prime_two hl ((uniformMod_boxRep ω hE hE.isLocal.independent_unit).mono even .rfl) k

theorem removal (hl : 0 < l) {𝔭 : HeightOneSpectrum (𝓞 F)} {φ} (h : (frame A C ω 𝔭).IsFrobenius φ) {Q : ℕ}
    (hQ : Q.Prime) (le : 𝔭.residueChar ^ 2 ≤ Q) (unramified : ¬(Q : ℤ) ∣ discr F)
    (separating : ∀ 𝔮 : HeightOneSpectrum (𝓞 F), 𝔮.residueChar = Q → ∃ φ, (frame A C ω 𝔮).IsFrobenius φ)
    (k : κ) {r D : ℝ} (bound : Bound (fun j => C.hom (ω j) (φ.c k)) ((N + 2) * Q) A l r D) {s : ℝ≥0} (hs : s ≤ 1) :
    𝔭.normalizedLogNorm * (s ^ 3 * (len l ^ 2 - (A.localPairingAt 𝔭).pair
      ((𝔭.residueChar : ℝ≥0)⁻¹ • z A (𝔭.residueChar * l) (sheet C k (boxRep ω ∘ E)))
      (z A l (sheet C (φ.c k) (boxRep ω ∘ E)))) - s ^ 4 * (2 * l * (1 + ‖info A E‖)) ^ 2) ≤
    D - Real.log Q * len l ^ 2 + (6 * Real.log Q + 2 * 𝔭.normalizedLogNorm) * (len l * r) := by
  have hp := 𝔭.residueChar_prime
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have p_pos : (0 : ℝ≥0) < 𝔭.residueChar := mod_cast hp.pos
  have hl' := mul_pos p_pos hl
  obtain ⟨Z₁, hZ₁, fresh₁⟩ := hE.isLocal.exists_uniform_independent (κ → ZMod (𝔭.residueChar ^ 2))
  obtain ⟨Z₂, hZ₂, fresh₂⟩ := (hZ₁.isLocal.prodMk hE.isLocal).exists_uniform_independent (κ → ZMod Q)
  have all := uniform_pair_iff.2 ⟨hZ₂, uniform_pair_iff.2 ⟨hZ₁, hE, fresh₁⟩, fresh₂⟩
  let Z := pair Z₁ Z₂
  have joint : Uniform (pair E Z) := uniform_equiv all
    ⟨fun x => (x.2.2, x.2.1, x.1), fun x => (x.2.2, x.2.1, x.1), fun _ => rfl, fun _ => rfl⟩
  have other : Uniform (pair Z₁ (pair Z₂ E)) := uniform_equiv all
    ⟨fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.1, x.2.2), fun _ => rfl, fun _ => rfl⟩
  let B := boxRep ω ∘ Z₁ + boxRep ω ∘ Z₂
  let W := B + Q • (boxRep ω ∘ E)
  have B_on : B.FactorsThrough Z := by simp +contextual [FactorsThrough, B, Z]
  have B_mod : UniformMod ω Q B E := ((uniformMod_boxRep ω hZ₂ fresh₂).add_left (T := boxRep ω ∘ Z₁)
    (by simp +contextual [FactorsThrough])).mono dvd_rfl (by simp +contextual [FactorsThrough])
  have W_mod : UniformMod ω (𝔭.residueChar ^ 2) W :=
    (((uniformMod_boxRep ω hZ₁ other.independent).add (T := boxRep ω ∘ Z₂) (by simp +contextual [FactorsThrough])).add
      (T := Q • (boxRep ω ∘ E)) (by simp +contextual [FactorsThrough])).unconditional
  have W_full {l} (hl : 0 < l) := full_sheet (A := A) C hp hl (W_mod.mono (dvd_pow_self _ two_ne_zero) .rfl)
  have V_on (k) : (vec (sheet C k (boxRep ω ∘ E))).FactorsThrough E := fun _ _ e => by funext _; simp [vec, sheet, e]
  have W_on (k) : (vec (sheet C k W)).FactorsThrough (pair E Z) := fun _ _ e => by
    funext _; simp [vec, sheet, W, B_on (congrArg Prod.snd e), show E _ = E _ from congrArg Prod.fst e]
  have U_on (k) : (vec (sheet C k B)).FactorsThrough Z := fun _ _ e => by funext _; simp [vec, sheet, B_on e]
  obtain ⟨o, ho⟩ := joint.exists_isOppositeInfo A
  let n := info A Z ∔ o
  have opposite : IsOpposite (𝔭.point.red (info A E)) (𝔭.point.red n) := 𝔭.point.isOpposite_red_info ho joint
  have opp := ResiduePoint.isOpposite_of_red opposite
  have splits {l} (hl : 0 < l) (k) : Splits n (info A E) (z A l (sheet C k (boxRep ω ∘ E))) := by
    have full := full_box (A := A) C ω hE even hl k
    refine (opp.symm.inner_add_inner_nonpos _).antisymm ?_
    linarith [inner_add_inner_le (z A l (sheet C k (boxRep ω ∘ E))) (info A Z) o, full.inner_digitPoint_info hE (V_on k),
      A.neg_profileMass_le_inner_digitPoint_of_isOppositeInfo full.isCompactlySupported full.isLocal ho,
      joint.independent.inner_eq_zero (x := z A l _) (y := info A Z) (dependsOnVar_digitPoint.mono (V_on k)) (dependsOnVar_info joint.snd.isLocal)]
  have drop {l} (hl : 0 < l) (k) : z A l (sheet C k W) ∔ (2 * l) • n = z A l (sheet C k (boxRep ω ∘ E)) ∔ (2 * l) • n := by
    have full := full_box (A := A) C ω hE even hl k
    have ne : (Q : 𝓞 F) ≠ 0 := mod_cast hQ.ne_zero
    have := (full_mul ne full).digitPoint_add_coneAdd_info (ϱ := 2 * l)
      (joint.independent.mono (fun _ _ e => by funext _; simp [vec, sheet, e]) .rfl) (U_on k) fun _ => rampOn_le_const
    rw [show vec (F := F) (fun o => (Q : 𝓞 F) * sheet C k (boxRep ω ∘ E) o) + vec (sheet C k B) = vec (sheet C k W) by
      funext o _; simp [sheet, vec, W, add_comm]] at this
    have assoc {u : A} [IsCentered u] (lies : DependsOnVar u (pair E Z)) :=
      Splits.coneAdd_assoc (ho.isOpposite.symm.smul (2 * l)) ((ho.splits lies).symm.smul_pair _)
        (((ho.splits (y := info A Z) ((dependsOnVar_info joint.snd.isLocal).pair_right E)).symm.smul (2 * l)).smul_pair _)
    rw [smul_coneAdd, ← assoc (dependsOnVar_digitPoint.mono (W_on k)),
      ← assoc ((dependsOnVar_digitPoint.mono (V_on k)).pair_left Z), this]
    exact congrArg (· ∔ _ ∔ _) (z_mul ne (local_of_full full))
  have same : (A.localPairingAt 𝔭).SamePairing (z A l (sheet C (φ.c k) W))
    ((𝔭.residueChar : ℝ≥0)⁻¹ • z A (𝔭.residueChar * l) (sheet C k W)) := frobenius h hl W_mod k
  have norm : ‖(𝔭.residueChar : ℝ≥0)⁻¹ • z A (𝔭.residueChar * l) (sheet C k (boxRep ω ∘ E))‖ = len l := by
    rw [← norm_z (W_full hl (φ.c k)), ← 𝔭.point.norm_red (z ..), same.red_eq, 𝔭.point.norm_red,
      EuclideanCone.norm_smul, EuclideanCone.norm_smul, norm_z (W_full hl' k), norm_z (full_box C ω hE even hl' k)]
  have first := cancel (A.localPairingAt 𝔭) same (n := (2 * l) • n) (i := (2 * l) • info A E)
    (by simpa only [ResiduePoint.red_smul] using opposite.symm.smul _) ((splits hl (φ.c k)).smul_pair _)
    (((splits hl' k).smul (𝔭.residueChar : ℝ≥0)⁻¹).smul_pair _) (by
      have reads {u : A} [IsCentered u] (lies : DependsOnVar u (pair E Z)) :=
        (LocalPairing.pair_info_le_inner (B := A.localPairingAt 𝔭) joint lies).antisymm (LocalPairing.inner_le_pairing ..)
      have := same (info A (pair E Z))
      rw [reads (dependsOnVar_digitPoint.mono (W_on _)), reads ((dependsOnVar_digitPoint.mono (W_on _)).nnreal_smul _),
        inner_comm, inner_comm (info ..), EuclideanCone.inner_smul_left, (W_full hl _).inner_digitPoint_info joint (W_on _),
        (W_full hl' _).inner_digitPoint_info joint (W_on _)] at this
      rw [EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_left,
        (full_box C ω hE even hl _).inner_digitPoint_info hE (V_on _),
        (full_box C ω hE even hl' _).inner_digitPoint_info hE (V_on _), this]) (drop hl _) (by
      have := congrArg ((𝔭.residueChar : ℝ≥0)⁻¹ • ·) (drop hl' k)
      simpa only [smul_coneAdd _ (z ..), smul_smul, mul_left_comm (2 : ℝ≥0), inv_mul_cancel_left₀ p_pos.ne'] using this) s
  have second := contact (𝔭 := 𝔭) (S := primesAbove F {Q}) (n := (2 * l) • n) (i := (2 * l) • info A E)
    (by simp; nlinarith only [hp.two_le, le])
    (bound (sheet C (φ.c k) W) (fun o => by
      have := smallCombinations_add (smallCombinations_add (boxRep_mem C ω (Z₁ o) (φ.c k)) (boxRep_mem C ω (Z₂ o) (φ.c k)))
        (smallCombinations_mul (Nat.abs_cast Q).le (boxRep_mem C ω (E o) (φ.c k)))
      simpa [sheet, W, B] using smallCombinations_mono this (k' := (N + 2) * Q) (by linarith only [le])) (W_full hl _))
    (by simpa using ((heightLE_info_zero Z).coneAdd ho.heightLE).smul (2 * l))
    (by simpa using (heightLE_info_zero (X := A) E).smul (2 * l)) (fun 𝔮 mem => by
      obtain rfl : 𝔮.residueChar = Q := by simpa using mem
      obtain ⟨ψ, hψ⟩ := separating 𝔮 rfl
      have low : (A.localPairingAt 𝔮).SamePairing (z A l (sheet C (φ.c k) B)) (z A l (sheet C (φ.c k) W)) :=
        periodic hψ hl B_mod.unconditional (hE.isLocal.comp _)
      have lies : DependsOnVar (z A l (sheet C (φ.c k) B)) Z := dependsOnVar_digitPoint.mono (U_on _)
      rw [← low, ← low, ← low, drop hl, Splits.coneAdd_coneAdd_eq_self (opp.symm.smul _) ((splits hl _).smul_pair _),
        BusemannPairing.smul_left, BusemannPairing.smul_left]
      exact ⟨dropped hψ hl B_mod (dependsOnVar_digitPoint.mono (V_on _)),
        mul_nonneg (NNReal.coe_nonneg _) (((ho.inner_info_coneAdd_nonneg joint.independent lies).trans_eq (inner_comm ..)).trans
          (LocalPairing.inner_le_pairing ..)),
        mul_nonneg (NNReal.coe_nonneg _) ((joint.independent.inner_eq_zero (dependsOnVar_info hE.isLocal) lies).ge.trans
          (LocalPairing.inner_le_pairing ..))⟩) (pow_le_one₀ (n := 2) zero_le hs)
  rw [sum_normalizedLogNorm_eq_log hQ unramified, norm_z (W_full hl _)] at second
  refine le_trans (mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le) second
  have n_norm : ‖(2 * l) • n‖ = 2 * l * ‖info A E‖ := by rw [EuclideanCone.norm_smul, opp.norm_eq]; rfl
  have square {u : A} (le : ‖u‖ ≤ 2 * l * (1 + ‖info A E‖)) := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (EuclideanCone.norm_nonneg u) le 2) (pow_nonneg s.coe_nonneg 4)
  have a := square (u := (2 * l) • n) (by linarith only [n_norm, l.coe_nonneg])
  have b := square ((norm_coneAdd_le _ _).trans ((add_le_add norm.le n_norm.le).trans (by linarith only [len_le hl])))
  rw [norm] at first
  rw [NNReal.coe_pow]
  linarith only [a, b, mul_le_mul_of_nonneg_left first (sq_nonneg (s : ℝ))]

end FontaineMazurTheory.Windows
