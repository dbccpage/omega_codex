import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.SquareIntegrable
import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
open IsLocalRing
variable {n a b : ℕ} {E : Type} [Field E] [NumberField E] {S : Finset (Place E)} (T : Twist S) {e : E} {F : GA (a + b) E → ℂ} {K : Set (Adele E)}

def tame (x : Loc T.u) : ℂ := if h : ‖x‖ = 1 then T.char (atFin T.u (.mk0 x (norm_pos_iff.1 (h ▸ one_pos)))) else 0

theorem tame_unit {x : (Loc T.u)ˣ} (h : ‖x.1‖ = 1) : tame T x = T.char (atFin T.u x) := by simp [tame, h]

theorem tame_congr {x y : Loc T.u} (l : ‖x - y‖ < 1) : tame T x = tame T y := by
  have same {x y : Loc T.u} (l : ‖x - y‖ < 1) (h : ‖y‖ = 1) : ‖x‖ = 1 := by
    simpa [h, l.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (l.trans_eq h.symm).ne
  by_cases h : ‖y‖ = 1
  swap; · simp [tame, h, mt (same (norm_sub_rev x y ▸ l)) h]
  lift x to (Loc T.u)ˣ using Ne.isUnit (norm_pos_iff.1 (same l h ▸ one_pos))
  lift y to (Loc T.u)ˣ using Ne.isUnit (norm_pos_iff.1 (h ▸ one_pos))
  rw [tame_unit T h, tame_unit T (same l h), ← div_mul_cancel x y, map_mul, map_mul, T.tame _ (by rwa [Units.val_div_eq_div_val, div_sub_one y.ne_zero, norm_div, h, div_one]), one_mul]

theorem norm_char (x) : ‖T.char x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (T.char_sq x) two_ne_zero

theorem tame_mul (x y : LocalIntegers₂ T.u) : tame T (x * y : LocalIntegers₂ T.u) = tame T x * tame T y := by
  by_cases h : IsUnit (x * y)
  · obtain ⟨p, q⟩ := (IsUnit.mul_iff.1 h).imp isUnit_iff.1 isUnit_iff.1
    simp [tame, p, q]
  rw [tame, dite_eq_right (isUnit_iff.not.1 h)]
  obtain p | p := (not_and_or.1 (IsUnit.mul_iff.not.1 h)).imp isUnit_iff.not.1 isUnit_iff.not.1 <;> simp [tame, p]

theorem residue_eq {u : Place E} {x y : LocalIntegers₂ u} : residue _ x = residue _ y ↔ ‖x.1 - y.1‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ← not_ne_iff, residue_ne_zero_iff_isUnit, Cusp.isUnit_iff_norm, AddSubgroupClass.coe_sub]

def symbol (c : ResidueField (LocalIntegers₂ T.u)) : ℂ := tame T (Function.surjInv residue_surjective c).1

theorem symbol_residue (x : LocalIntegers₂ T.u) : symbol T (residue _ x) = tame T x := tame_congr T (residue_eq.1 (Function.surjInv_eq residue_surjective _))

theorem symbol_one : symbol T 1 = 1 := (symbol_residue T 1).trans (by simp [tame])

theorem tame_minor {g : GL (Fin (a + b)) (Loc T.u)} {y} (m : upper y * g ∈ maximalCompact _ T.u) {k : GL _ (LocalIntegers₂ T.u)} {A D}
    (h : k.1.map (residue _) = blocks A 0 0 D) : tame T (minor (g * whole k)) = symbol T A.det * tame T (minor g) := by
  obtain ⟨⟨j, m⟩, c, q⟩ := m, residue_surjective A.det
  rw [← minor_upper g y, ← minor_upper (g * _) y, ← mul_assoc, ← m, ← map_mul, ← map_minor, ← map_minor, ← q, symbol_residue]
  refine (symbol_residue T _).symm.trans (.trans ?_ (tame_mul T c _))
  rw [← symbol_residue, map_minor, map_mul, minor_mul _ h, ← map_minor, map_mul, q, mul_comm]

def twisted (F : GA (a + b) E → ℂ) : GA (a + b) E → ℂ := times (fun x => tame T (ev T.u x)) F

theorem seed_twisted (s : IsSeed e F) : IsSeed e (twisted T F) :=
  seed_times s ((IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (eventually_norm_sub_lt x one_pos).mono fun _ => tame_congr T)).comp (continuous_ev _)).measurable fun x => by unfold tame; split_ifs <;> simp [norm_char]

theorem hasType_twisted (s : IsSeed e F) (k : Basic T.u F) : HasType (symbol T) (series (twisted T F)) := by
  obtain ⟨x, p, q⟩ := T.ramified
  refine ⟨symbol_one T, ⟨residue _ ⟨x, mem_integers.2 p.le⟩, (residue_ne_zero_iff_isUnit _).2 (isUnit_iff.2 p), by rwa [symbol_residue, tame_unit T p]⟩,
    (seed_twisted T s).series_global, fun j A D h g => .trans (tsum_congr fun c => ?_) tsum_mul_left⟩
  rw [← mul_assoc]
  generalize _ * g = g
  simp only [twisted, times, k.1 _ ⟨j, rfl⟩]
  obtain z | z := eq_or_ne (F g) 0
  · simp [z]
  rw [ev_minor, ev_minor, map_mul, comp_matrixAt, tame_minor T (k.2 g z).choose_spec h, mul_assoc]

theorem unramified_translate {p : Place E} {F : GA n E → ℂ} (k : IsUnramified p F) {g} (m : comp p g ∈ maximalCompact n p) : IsUnramified p fun x => F (x * g) :=
  fun j h x => .trans (congrArg F (by rw [mul_assoc x g, mul_matrixAt g]; group)) (k _ (mul_mem (mul_mem (inv_mem m) h) m) _)

theorem Basic.translate {p : Place E} {F : GA n E → ℂ} (k : Basic p F) {g} (m : comp p g ∈ maximalCompact n p) : Basic p fun x => F (x * g) :=
  ⟨unramified_translate k.1 m, fun x ne => (k.2 _ ne).imp fun y h => by rwa [map_mul, ← mul_assoc, mul_mem_cancel_right m] at h⟩

theorem seed_translate {F : GA n E → ℂ} (s : IsSeed e F) (g) : IsSeed e fun x => F (x * g) :=
  let ⟨B, l⟩ := s.slab
  ⟨s.1.comp (measurable_mul_const g), by simp [mul_assoc, s.left], ⟨B + |detPos g|, fun x ne => mem_boundedDeterminantSet_iff.2 (by
    have := detPos_mul x g ▸ mem_boundedDeterminantSet_iff.1 (l ne); clear * - this; grind)⟩, s.bounded.imp fun C l x => (series_mul_right (‖F ·‖ₑ) x g).ge.trans (l _)⟩

theorem twisted_translate (k : Basic T.u F) {g} (near : Near T.u g) : twisted T (fun x => F (x * g)) = fun x => twisted T F (x * g) := by
  obtain ⟨j, p, q⟩ := near
  refine funext fun x => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  simp only [ev_minor, map_mul, ← q, tame_minor T ((k.translate ⟨j, q⟩).2 x z).choose_spec (p.trans blocks_one.symm), det_one, symbol_one, one_mul]

theorem eventually_integral (c : IsCompact K) : ∀ᶠ p in cofinite, ∀ x ∈ K, ‖ev p x‖ ≤ 1 := by
  obtain ⟨s, -, h⟩ := c.elim_nhds_subcover (fun x => (· - x) ⁻¹' integral E) fun x _ => (isOpen_integral.preimage (by fun_prop)).mem_nhds (by simp)
  filter_upwards [(eventually_all_finset s).2 fun x _ => x.2.2] with p l x m
  obtain ⟨y, m, k⟩ := Set.mem_iUnion₂.1 (h m)
  simpa using (IsUltrametricDist.norm_add_le_max _ (ev p y)).trans (max_le (k p) (mem_integers.1 (l y m)))

theorem eventually_units (c : IsCompact K) (X) : ∀ᶠ p in cofinite, ∀ x : Idele E, x.1 ∈ K → pos (x : Class E) ≤ X → ‖ev p x.1‖ = 1 := by
  obtain ⟨B, l⟩ := exists_inorm_le (c.add (isCompact_cube (r := 1)))
  filter_upwards [eventually_integral c, (finite_pnorm_le E (B * X.exp)).eventually_cofinite_notMem] with p int large x m le
  refine (int _ m).antisymm (not_lt.1 fun lt => large ?_)
  specialize l (x * atFin p (fin p x)⁻¹) ⟨_, m, adeleAt p (1 - ev p x.1), ⟨by classical simp, fun w => ?_⟩, Adele.ext ?_ fun w => ?_⟩
  · obtain rfl | ne := eq_or_ne w p
    · rw [ev_adeleAt]; exact mem_integers.1 (sub_mem (one_mem _) (mem_integers.2 (int _ m)))
    · rw [ev_adeleAt_ne ne, norm_zero]; exact zero_le_one
  · rw [map_add, arch_adeleAt, add_zero, Units.val_mul, map_mul, show arch (atFin p _).1 = 1 from map_one arch, mul_one]
  · rw [map_add, Units.val_mul, map_mul]
    obtain rfl | ne := eq_or_ne w p
    · rw [ev_atFin_self, ev_adeleAt, ← fin_eq_ev]; simp
    · rw [ev_atFin_other ne]; simp [ne]
  rw [map_mul, inorm_atFin, inorm_eq_exp, Real.exp_neg, inv_mul_le_iff₀' (by positivity), Units.val_inv_eq_inv_val, norm_inv] at l
  have q : (pnorm p : ℝ) ≤ ‖(fin p x).1‖⁻¹ := le_inv_of_le_inv₀ (by simp) (norm_lt_one_iff.1 lt)
  exact (q.trans l).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 le) (nonneg_of_mul_nonneg_left (.trans (by positivity) l) (Real.exp_pos _)))

theorem norm_twisted (c : IsCompact K) (ne : e ≠ 0) (X) : ∃ U U' : Finset (Place E), (∀ p ∈ U, p ∉ S) ∧ (∀ p ∈ U', p ∉ S ∧ T.u ≠ p) ∧
    ∀ F : GA (a + b) E → ℂ, IsSeed e F → Confined K F → ∀ m, detPos m.1 ≤ X → ‖term (times (units U) F) m‖ = ‖term (times (units U') (twisted T F)) m‖ := by
  classical
  obtain ⟨U, h⟩ := (eventually_cofinite.1 (eventually_units c X)).exists_finset
  refine ⟨insert T.u ((U \ S).erase T.u), (U \ S).erase T.u, by simp +contextual [T.notMem], by simp +contextual [eq_comm], fun F s k m l => ?_⟩
  rw [← one_mul ‖term _ _‖, ← norm_char T m.1.det, ← norm_mul, term, term, res_const (seed_units s _) ne, res_const (seed_units (seed_twisted T s) _) ne, double, ← tsum_mul_left]
  refine congrArg _ (tsum_congr fun γ => ?_)
  simp only [twisted, res_times, ← mul_assoc]
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  have one {p} (out : p ∉ U) := not_not.1 ((h p).not.1 out) (rep γ * m).1.det (k.mem z) (show detPos _ ≤ X by simpa [rep, -map_inv])
  have : T.char (rep γ * m).1.det = T.char m.1.det := by
    rw [Prod.fst_mul, map_mul, map_mul, rep, GeneralLinearGroup.map_det]; exact mul_eq_right₀ (by simp [← norm_pos_iff, norm_char]) |>.2 (T.char_diag _)
  rw [← this, ← GeneralLinearGroup.val_det_apply]
  generalize (rep γ * m).1.det = x at one
  simp only [units, Finset.forall_mem_insert]
  by_cases p : ‖ev T.u x.1‖ = 1
  swap; · simp [tame, p]
  simp only [p, true_and]
  split_ifs with q
  swap; · simp
  rw [T.char_eq, finprod_eq_one_of_forall_eq_one fun w => ?_, ← tame_unit T (x := fin T.u x) p]
  · simp [fin_eq_ev]
  refine ite_eq_left_iff.2 fun ne => ite_eq_left ((em (w ∈ S)).imp (T.split w) fun out => ⟨1, ?_⟩)
  simpa using (em (w ∈ U)).elim (fun m => q w (by simp [ne, m, out])) one

end RamanujanBound.Change.Constant
