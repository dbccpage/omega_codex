import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Blocks
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.StatementComparison
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.StatementComparison
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.StatementComparison
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.RamificationQuotients
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.NumberFieldRamificationGroups

open NumberField Filter Topology FontaineMazurTheory.Local.Parameters SymmetricPowerDeduction.Loc

namespace FontaineMazurTheory.Automorphy.Parameters.Exponent

def ConductorLE (B : ℕ) (e : ℂ → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ N ≤ B ∧ ∃ c : ℂ, ∀ s, e s = c * (N : ℂ) ^ (-s)

namespace ConductorLE

variable {B B' : ℕ} {e e' : ℂ → ℂ}

theorem one (pos : 0 < B) : ConductorLE B fun _ => 1 := ⟨1, one_pos, pos, 1, by simp⟩

theorem congr (h : ConductorLE B e) (le : B ≤ B') (eq : ∀ s, e s = e' s) : ConductorLE B' e' :=
  funext eq ▸ h.imp fun _ k => ⟨k.1, k.2.1.trans le, k.2.2⟩

theorem mul (h : ConductorLE B e) (h' : ConductorLE B' e') : ConductorLE (B * B') fun s => e s * e' s := by
  obtain ⟨N, pos, le, c, eq⟩ := h
  obtain ⟨N', pos', le', c', eq'⟩ := h'
  exact ⟨N * N', Nat.mul_pos pos pos', Nat.mul_le_mul le le', c * c', fun s => by
    simp only [eq, eq', Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; ring⟩

theorem shift (h : ConductorLE B e) (z : ℂ) : ConductorLE B fun s => e (s + z) := by
  obtain ⟨N, pos, le, c, eq⟩ := h
  exact ⟨N, pos, le, c * (N : ℂ) ^ (-z), fun s => by
    simp only [eq, neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 pos.ne')]; ring⟩

theorem prod {ι : Type} {B : ι → ℕ} {e : ι → ℂ → ℂ} (t : Finset ι) (h : ∀ i ∈ t, ConductorLE (B i) (e i)) :
    ConductorLE (∏ i ∈ t, B i) fun s => ∏ i ∈ t, e i s := by
  induction t using Finset.cons_induction with
  | empty => exact one one_pos
  | cons i t hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.prod_cons] using h.1.mul (ih h.2)

end ConductorLE

open TotallyRealModularity.EllipticConductor in
theorem epsilonExponentArtinConductor_holds₄ : EpsilonExponentArtinConductor :=
  have quot := quotOf ramF
  have ind := aIndOf ramF (hilbOf ramF)
  artEpsOf epsF quot ind (chrOf epsF ramF quot ind)

theorem exists_isCharacter_of_irreducible {x : WeilDeligneTheory.Pt} (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) : ∃ n, WeilDeligneTheory.IsCh x.k x.P n a.1 :=
  a.2.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.2.2⟩

open TotallyRealModularity.EllipticConductor.EpsilonFactorExponent in
theorem conductorLE_epsilon_indecomposable {x : WeilDeligneTheory.Pt} {a : WeilDeligneTheory.IrrF x} {B : ℕ} (h : ConductorLE B fun s => WeilDeligneTheory.standardEpsilon x (a.1.1 * WeilDeligneTheory.nrm x.k x.P s)) :
    ConductorLE ((B * x.q) ^ (a.2 + 1)) (WeilDeligneTheory.indecomposableEpsilon x (WeilDeligneTheory.psi x) a) := by
  obtain ⟨n, ch⟩ := exists_isCharacter_of_irreducible a.1
  have pos : 0 < x.q := one_pos.trans (q_gt x)
  have add (z : ℕ → ℂ) (k : ℕ) : ∃ m, WeilDeligneTheory.IsCh x.k x.P m (a.1.1 * ∑ i ∈ .range (k + 1), WeilDeligneTheory.nrm x.k x.P (z i)) ∧
      WeilDeligneTheory.standardEpsilon x (a.1.1 * ∑ i ∈ .range (k + 1), WeilDeligneTheory.nrm x.k x.P (z i)) = ∏ i ∈ .range (k + 1), WeilDeligneTheory.standardEpsilon x (a.1.1 * WeilDeligneTheory.nrm x.k x.P (z i)) := by
    induction k with
    | zero => simp only [zero_add, Finset.sum_range_one, Finset.prod_range_one, and_true]; exact ⟨n, isCharacter_mul_norm_pow x ch _⟩
    | succ k ih =>
      obtain ⟨m, sum, eq⟩ := ih
      rw [Finset.sum_range_succ, mul_add, Finset.prod_range_succ, ← eq]
      exact ⟨_, TotallyRealModularity.EllipticConductor.ArtinExponentAdditivity.isCharacter_add₃ sum (isCharacter_mul_norm_pow x ch _), isEpsZ.add x _ _ _ _ _ _ (goodPsi_psi x) (isAddHaarMeasure_selfDual_psi x) sum (isCharacter_mul_norm_pow x ch _)⟩
  rw [mul_pow]
  refine .mul ((ConductorLE.prod (.range (a.2 + 1)) fun i _ => h.shift ((a.2 : ℂ) / 2 - i)).congr (by simp) fun s => ?_) ?_
  · simp only [← add_sub_assoc]
    exact (add _ _).choose_spec.2.symm
  split_ifs
  · refine (ConductorLE.prod (.range a.2) fun i _ => ConductorLE.shift (B := x.q)
      ⟨x.q, pos, le_rfl, -a.1.1 (WeilDeligneTheory.Phi x.k x.P), fun _ => rfl⟩ ((a.2 : ℂ) / 2 - (i + 1 : ℕ))).congr ?_ fun s => ?_
    · simpa using Nat.pow_le_pow_right pos a.2.le_succ
    · simp only [add_sub_assoc, neg_mul]
  · exact .one (pow_pos pos _)

variable {p : Nat.Primes}

theorem nPsi_eq_zero (p : Nat.Primes) : WeilDeligneTheory.nPsi (pointAt p) (WeilDeligneTheory.psi (pointAt p)) = 0 := by
  have dvd : (placeAt p).asIdeal ^ _ ∣ differentIdeal ℤ (𝓞 rationals) := CyclicBaseChange.L.TraceIntegralityDifferent.dvd_diff (pointAt p)
  have := map_dvd Ideal.absNorm dvd
  rw [absNorm_differentIdeal rationals, discr_eq_discr_of_ringEquiv _ ratEquiv, Rat.numberField_discr, map_pow, absNorm_placeAt] at this
  exact Int.natAbs_eq_zero.1 ((Nat.pow_eq_one.1 (Nat.dvd_one.1 this)).resolve_left p.2.ne_one)

theorem epsilon_eq_one_of_unramified {φ : WeilDeligneTheory.Par (pointAt p)} (unr : Unr φ) (s : ℂ) : parameterEpsilon φ s = 1 :=
  (WeilDeligneTheory.E.eps' ClassFieldsTheory.deligne41 LocalCoefficients.Loc.WeilGroupRankOne.rc LocalCoefficients.Loc.WeilGroupRankOne.psi WeilDeligneTheory.trGood).unr _ _ φ s (TotallyRealModularity.EllipticConductor.EpsilonFactorExponent.goodPsi_psi _) (nPsi_eq_zero p) unr

theorem abs_re_trace_le (b : Block (chosen p)) (g : (chosen p).group) : |(b.rep g).trace.re| ≤ Fintype.card b.ι := by
  obtain ⟨n, pos, one⟩ := exists_forall_pow b.smooth
  have le {A : Matrix b.ι b.ι ℂ} (h : A ^ (n * 2) = 1) : A.trace.re ≤ Fintype.card b.ι := by
    rcases eq_or_ne A 1 with rfl | ne
    · simp
    · exact (re_trace_lt (by omega) h ne).le
  have pow : b.rep g ^ (n * 2) = 1 := by rw [pow_mul, ← map_pow, one, one_pow]
  exact abs_le'.2 ⟨le pow, by simpa using le (((even_two.mul_left n).neg_pow _).trans pow)⟩

theorem conductorLE_epsilon_artin_bound {L : CharactersWithLocalConditions.Fld} (lev : TotallyRealModularity.EllipticConductor.Lev (pointAt p) L) {b : Block (chosen p)} {a} (h : IsBlockOf b a)
    (one : ∀ g, HasDegree 0 g → g.val ∈ CharactersWithLocalConditions.Gal L → b.rep g = 1) : ConductorLE ((p : ℕ) ^ (TotallyRealModularity.EllipticConductor.dSum (pointAt p) L * (2 * Fintype.card b.ι)))
      fun s => WeilDeligneTheory.standardEpsilon (pointAt p) (a.1.1.1 * WeilDeligneTheory.nrm (pointAt p).k (pointAt p).P s) := by
  have lift {g} (hg : g ∈ WeilDeligneTheory.LocalInertiaGroup (pointAt p).k (pointAt p).P) : ∃ φ : (chosen p).group, φ.val = g ∧ HasDegree 0 φ :=
    have le := LocalCoefficients.Loc.WeilGroupRankOne.weil.le (pointAt p)
    ⟨⟨g, (group_eq p).le (le.2 (le.1 hg))⟩, rfl, hasDegree_zero_iff.2 hg⟩
  have value {g} (deg : HasDegree 0 g) : a.1.1.1 g.val = (b.rep g).trace := by rw [h.trace deg, pow_zero, mul_one]
  obtain ⟨n, ch⟩ := exists_isCharacter_of_irreducible a.1.1
  obtain ⟨f, sum, c, -, eq⟩ := epsilonExponentArtinConductor_holds₄ _ L n _ lev ch fun g hg k hk => by
    obtain ⟨g, rfl, deg⟩ := lift hg
    obtain ⟨k, rfl, deg'⟩ := lift hk.1
    rw [← Subgroup.coe_mul, value (deg.mul deg'), map_mul, one k deg' hk.2, mul_one, value deg]
  have := TotallyRealModularity.EllipticConductor.ArtinExponentAdditivity.finiteInQ lev
  let := Fintype.ofFinite (TotallyRealModularity.EllipticConductor.InertiaQuotientGroup (pointAt p) L)
  have term (g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup (pointAt p) L) : (a.1.1.1 1 - a.1.1.1 g.out).re ∈ Set.Icc (0 : ℝ) (2 * Fintype.card b.ι) := by
    obtain ⟨g', e, deg⟩ := lift g.out.2
    have := abs_le.1 (abs_re_trace_le b g')
    rw [← e, value deg, show a.1.1.1 1 = _ from value hasDegree_one, map_one, Matrix.trace_one, Complex.sub_re, Complex.natCast_re]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  replace sum := congrArg Complex.re sum
  simp only [TotallyRealModularity.EllipticConductor.artin, finsum_eq_sum_of_fintype, Complex.div_natCast_re, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.intCast_re] at sum
  have nonneg := Finset.sum_nonneg (s := .univ) fun (g : TotallyRealModularity.EllipticConductor.InertiaQuotientGroup (pointAt p) L) _ =>
    mul_nonneg (TotallyRealModularity.EllipticConductor.iOf L (pointAt p).P g.out).cast_nonneg (term g).1
  lift f to ℕ using Int.cast_nonneg_iff.1 ((div_nonneg nonneg (Nat.cast_nonneg _)).trans_eq sum)
  refine ⟨(p : ℕ) ^ f, pow_pos p.2.pos f, Nat.pow_le_pow_right p.2.pos ?_, c, fun s => (eq s).trans ?_⟩
  · have le := (sum.ge.trans (div_le_self nonneg (mod_cast Nat.card_pos))).trans
      (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (term g).2 (Nat.cast_nonneg _))
    rw [TotallyRealModularity.EllipticConductor.dSum, finsum_eq_sum_of_fintype, Finset.sum_mul]
    exact_mod_cast le
  · rw [nPsi_eq_zero, q_pointAt, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]; simp

theorem exists_lev (p : Nat.Primes) {U : Set CharactersWithLocalConditions.G} (hU : U ∈ 𝓝 1) : ∃ L, TotallyRealModularity.EllipticConductor.Lev (pointAt p) L ∧ ↑(CharactersWithLocalConditions.Gal L) ⊆ U := by
  obtain ⟨L, fin, normal, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ CharactersWithLocalConditions.Qb U).1 hU
  have : L.fixingSubgroup.Normal := @IntermediateField.restrictNormalHom_ker _ _ _ _ _ L normal ▸ MonoidHom.normal_ker _
  exact ⟨L, ⟨fin, bot_le, fun g _ k hk => this.conj_mem k hk g⟩, sub⟩

theorem exists_conductorLE (p : Nat.Primes) {U : Set CharactersWithLocalConditions.G} (hU : U ∈ 𝓝 1) : ∃ C : ℕ, ∀ (B : Multiset (Block (chosen p)))
    (φ : Multiset (WeilDeligneTheory.IrrF (pointAt p) × ℝ)), Multiset.Rel IsBlockOf B φ → (∀ b ∈ B, ∀ g, HasDegree 0 g → g.val ∈ U → b.rep g = 1) →
      ConductorLE (C ^ (B.map (·.rank)).sum) fun s => (φ.map fun a => WeilDeligneTheory.indecomposableEpsilon (pointAt p) (WeilDeligneTheory.psi _) a.1 (s + a.2)).prod := by
  obtain ⟨L, lev, sub⟩ := exists_lev p hU
  refine ⟨(p : ℕ) ^ (TotallyRealModularity.EllipticConductor.dSum (pointAt p) L * 2 + 1), fun B φ rel one => ?_⟩
  induction rel with
  | zero => exact .one one_pos
  | @cons b a B φ h _ ih =>
    rw [Multiset.forall_mem_cons] at one
    refine (((conductorLE_epsilon_indecomposable (conductorLE_epsilon_artin_bound lev h fun g deg mem => one.1 g deg (sub mem))).shift a.2).mul (ih one.2)).congr ?_
      fun s => by rw [Multiset.map_cons, Multiset.prod_cons]
    rw [Multiset.map_cons, Multiset.sum_cons, pow_add _ b.rank]
    refine Nat.mul_le_mul_right _ ?_
    rw [q_pointAt, ← pow_succ, ← pow_mul, ← pow_mul, Block.rank, h.power, ← mul_assoc _ _ (_ + 1)]
    exact Nat.pow_le_pow_right p.2.pos (Nat.mul_le_mul_right _ (by nlinarith [Fintype.card_pos (α := b.ι)]))

end FontaineMazurTheory.Automorphy.Parameters.Exponent
