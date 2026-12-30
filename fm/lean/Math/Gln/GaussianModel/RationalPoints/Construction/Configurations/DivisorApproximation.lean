import Gln.GaussianModel.RationalPoints.Construction.Configurations.Defs
import Gln.GaussianModel.RationalPoints.TestFunctions.BumpFunctions
import Gln.GaussianModel.RationalPoints.TestFunctions.ClassesAndDivisors
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.MarginAlgebra

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration
open Finset Zeros.Spectrum Filter Topology Tests
open Zeros (Spectrum flowTestFunctions conv)
open Zeros.ThetaDivisorTraces (Tr U)
open Rules (mass comass)
open scoped Matrix.Norms.Frobenius
variable {Z : Flow} {S : Spectrum Z} {f g ψ : Z → ℝ} {a b ε : ℝ}

theorem exists_test_below (lie : Z.Lie) (h : Smooth ψ) (k : HasCompactSupport ψ) (n) (pos : 0 < ε) :
    ∃ A : Zeros.ThetaDivisorTraces.Test Z, 0 ≤ A ∧ Below n (⇑A - ψ) (ε • decay) := by
  obtain ⟨A, a⟩ := h.test.below (n + 1); obtain ⟨C, -, c⟩ := h.test.exists_below_conv k n
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt pos (C + A)
  obtain ⟨β, m⟩ := exists_mollifier lie p
  have sub : tsupport β ⊆ Z.pos ⁻¹' {x | |x| < 2} :=
    (closure_minimal (fun z n => (m.small z n).2) (isCompact_abs_pos_le 1).isClosed).trans fun z (l : |Z.pos z| ≤ 1) => l.trans_lt one_lt_two
  obtain ⟨B, t, s, near⟩ := Zeros.flowTestFunctions.dense m.smooth.continuous m.compact (isOpen_lt continuous_abs continuous_const) sub (mul_pos p (Real.exp_pos (-3)))
  have b (z) : |(B - β) z| ≤ (δ • decay) z := by
    by_cases q : |Z.pos z| < 2
    · rw [Pi.sub_apply, abs_of_nonneg (sub_nonneg.2 (near z).1)]
      exact (sub_le_iff_le_add'.2 (near z).2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [le_abs_self (Z.pos z)])) p.le)
    · simpa [image_eq_zero_of_notMem_tsupport (mt (@s z) q), image_eq_zero_of_notMem_tsupport (mt (@sub z) q)] using (mul_pos p (decay_pos z)).le
  have bdd {f : Z → ℝ} (h : Smooth f) k : Zeros.IsBdd f := .of_continuous h.continuous k
  refine ⟨.mk (conv ψ B) (Zeros.flowTestFunctions.bdd_conv t (bdd h k)), Zeros.conv_nonneg h.nonneg (m.smooth.nonneg.trans (near · |>.1)),
    ((c (Slowly.decay.smul p.le) ((Test.of_mem lie t).sub m.smooth.test).rough.1 b).add (m.right a)).congr (fun x => ?_) fun x => ?_⟩
  · simp [Zeros.conv_sub (bdd h k) (Zeros.flowTestFunctions.isBdd t) (bdd m.smooth m.compact)]
  · simp; nlinarith [decay_pos x]

theorem exists_nonneg_tests_converges (lie : Z.Lie) (h : Smooth ψ) : ∃ A : ℕ → Zeros.ThetaDivisorTraces.Test Z, (∀ n, 0 ≤ A n) ∧ Converges atTop (fun n => A n) ψ := by
  obtain ⟨F, -, c, k⟩ := h.exists_cutoffs
  choose A p b using fun n : ℕ => exists_test_below lie (k n).1 (k n).2.1 n (Nat.one_div_pos_of_nat (n := n))
  have : Converges atTop (fun n => ⇑(A n) - F n) 0 := ⟨fun n => (Test.of_mem lie (A n).mem).sub (c.1 n), .zero, fun n => ⟨1, (eventually_ge_atTop n).mono fun i l =>
    (antitone_nat_of_succ_le (f := (Below · _ _)) (fun _ => Below.pred) l (b i)).mono fun x =>
      mul_le_mul_of_nonneg_right (div_le_self zero_le_one (by simp)) (decay_pos x).le⟩,
    fun z => squeeze_zero_norm (fun n => (b n).le z) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (decay z))⟩
  exact ⟨A, p, by simpa using this.add c⟩

variable (S) in
def testTrace : Tr Z := ⟨S.τ, S.isTrace, S.hasMargins⟩

theorem testTrace_E (A) : (testTrace S).E A = S.energy A := (energy_eq_traceSq A.bdd).symm

variable [S.Growth]

variable (S) in
include S in
theorem test_coe (A : Zeros.ThetaDivisorTraces.Test Z) : Test A := .of_mem (Growth.lie S) A.mem

theorem fits_of_margin {A : Zeros.ThetaDivisorTraces.Test Z} (h : S.Margin A a b) (pos : 0 < ε) : (testTrace S).Fits A (mass A + a + ε) (comass A + b + ε) := by
  obtain ⟨m, pm, ma, mb, h⟩ := h
  choose u su le zero pr using h
  intro η pη
  obtain ⟨n, l, l'⟩ := ((pm.tendsto_mass.eventually_const_lt (sub_lt_self _ pη)).and (pm.tendsto_comass.eventually_const_lt (sub_lt_self _ pη))).exists
  obtain ⟨δ, ⟨l, l'⟩, pδ : 0 < δ⟩ := (((Zeros.ThetaDivisorTraces.eventually_add_mul_lt l (mass (cutoff (Z := Z) n))).and
    (Zeros.ThetaDivisorTraces.eventually_add_mul_lt l' (comass (cutoff (Z := Z) n)))).and eventually_mem_nhdsWithin).exists
  obtain ⟨t, cover⟩ := (isCompact_abs_pos_le n).elim_finite_subcover (fun j => {z | u j z < δ}) (fun j => isOpen_lt (su j).continuous continuous_const)
    fun z _ => Set.mem_iUnion.2 ⟨z, by simpa [zero]⟩
  replace cover (z) (l : |Z.pos z| ≤ n) : ∃ j : t, u j z < δ := by simpa using cover l
  refine ⟨t, inferInstance, fun e pe => ?_⟩
  choose B pB cB using fun j : t => exists_nonneg_tests_converges (Growth.lie S) (su j)
  choose R cR sR _ lR using fun j => exists_principal_tendsto (S := S) (cB j).sub_lim
  have c := Converges.sum (s := univ) fun j _ => cR j
  rw [sum_const_zero] at c
  have small {x : ℝ} (p : 0 < x) := (c.tendsto_mass.eventually_lt_const (by simpa using p : _ < x)).and (c.tendsto_comass.eventually_lt_const (by simpa using p : _ < x))
  obtain ⟨k, ⟨x, x'⟩, ⟨y, -⟩, ⟨-, y'⟩, en⟩ := ((small pos).and <| (small (sub_pos.2 l)).and <| (small (sub_pos.2 l')).and <| eventually_all.2 fun j =>
    (tendsto_energy ((Converges.const (test_coe S A)).add (cB j))).eventually_le_const ((pr j).energy.trans_lt pe)).exists
  have pR := (Smooth.sum (s := univ) fun j _ => sR j k).profile
  have bound (j z) : B j k z ≤ u j z + (∑ j, R j k) z := sub_le_iff_le_add'.1 ((le_of_abs_le (lR j k z)).trans (single_le_sum (fun j _ => (sR j k).nonneg) (mem_univ j) z))
  have tail := pm.sub (pm.cut n).profile (pm.cut_le n)
  have bump := ((smooth_cutoff (Z := Z) n).smul pδ.le).profile
  have deg {M : Z → ℝ} {a b} (p : Profile M) : mass M ≤ a → comass M ≤ b → Zeros.DegreesLe M a b := .mk p.2 p.3
  have split := tail.comass_add (pm.cut n).profile
  rw [sub_add_cancel] at split
  refine ⟨(B · k), _, _, deg (pm.add pR) ?_ ?_, deg ((tail.add bump).add pR) ?_ ?_,
    fun j => ⟨pB j k, fun z => (bound j z).trans (add_le_add (le j z) le_rfl), (testTrace_E _).trans_le (en j)⟩, fun z => ?_⟩
  · change _ ≤ _ - mass A; linarith [pm.mass_add pR]
  · change _ ≤ _ - comass A; linarith [pm.comass_add pR]
  · rw [(tail.add bump).mass_add pR, tail.mass_add bump, pm.mass_sub (pm.cut n).profile, Rules.mass_smul]; linarith
  · rw [(tail.add bump).comass_add pR, tail.comass_add bump, Rules.comass_smul]; linarith
  by_cases q : |Z.pos z| < n
  · refine (cover z q.le).imp fun j l => (bound j z).trans (add_le_add (le_add_of_nonneg_of_le (tail.1 z) ?_) le_rfl)
    simp [cutoff_eq_one (q.le.trans (lt_add_one _).le), l.le]
  · refine (cover 1 (by simp)).imp fun j _ => (bound j z).trans (add_le_add (le_add_of_le_of_nonneg ?_ (bump.1 z)) le_rfl)
    simpa [cut, q] using le j z

theorem testTrace_pair (A B : Zeros.ThetaDivisorTraces.Test Z) : (testTrace S).lin (star A * B) = S.pair A B := by
  have e := energy_add (S := S) (test_coe S A) (test_coe S B)
  have k := (testTrace S).lin_star (star A * B)
  simp only [← Zeros.ThetaDivisorTraces.Test.coe_add, ← testTrace_E, Tr.E, star_add, add_mul, mul_add, map_add, star_mul, star_star] at e k
  linarith

def Approaches (A : ℕ → Zeros.ThetaDivisorTraces.Test Z) (x : S.N) : Prop := ∃ f, Test f ∧ S.cls f = x.val ∧ Tendsto (fun n => S.energy (⇑(A n) - f)) atTop (𝓝 0)

variable {A B : ℕ → Zeros.ThetaDivisorTraces.Test Z} {x y : S.N}

theorem approaches (t : S.FinTest f) (h : Converges atTop (fun n => A n) f) : Approaches A (S.classOf f) :=
  ⟨f, t.test, t.val_classOf.symm, by simpa using tendsto_energy (S := S) h.sub_lim⟩

theorem tendsto_pair_of (t : Test f) (u : Test g) (h : Tendsto (fun n => S.energy (⇑(A n) - f)) atTop (𝓝 0))
    (k : Tendsto (fun n => S.energy (⇑(B n) - g)) atTop (𝓝 0)) : Tendsto (fun n => S.pair (A n) (B n)) atTop (𝓝 (S.pair f g)) := by
  have z {F G : ℕ → Z → ℝ} (t : ∀ n, Test (F n)) (u : ∀ n, Test (G n)) (h : Tendsto (fun n => S.energy (F n) * S.energy (G n)) atTop (𝓝 0)) :
      Tendsto (fun n => S.pair (F n) (G n)) atTop (𝓝 0) := squeeze_zero_norm (fun n => Real.abs_le_sqrt (pair_sq_le (t n) (u n))) (by simpa using h.sqrt)
  have a (n) := (test_coe S (A n)).sub t; have b (n) := (test_coe S (B n)).sub u
  convert (((z a b (by simpa using h.mul k)).add (z a (fun _ => u) (by simpa using h.mul_const _))).add
    ((z (fun _ => t) b (by simpa using k.const_mul _)).add_const (S.pair f g))) using 2 with n
  · rw [← pair_add_right (a n) (b n) u, ← pair_add_right t (b n) u, sub_add_cancel, ← pair_add_left (a n) t (test_coe S _), sub_add_cancel]
  · simp

theorem Approaches.trace (h : Approaches A x) (k : Approaches B y) : Tendsto (fun n => (testTrace S).lin (A n * B n)) atTop (𝓝 (N.τ (x * y))) := by
  obtain ⟨f, t, a, h⟩ := h; obtain ⟨g, u, b, k⟩ := k
  convert tendsto_pair_of (A := fun n => star (A n)) t.adj u (h.congr fun n => ?_) k using 2
  · rw [← testTrace_pair, star_star]
  · simp [pair, N.τ_apply, a, b]
  · rw [← energy_adj]; exact congrArg _ (funext fun _ => mul_sub ..)

theorem Approaches.mul (h : Approaches A x) (k : Approaches B y) : Approaches (fun n => A n * B n) (x * y) := by
  obtain ⟨f, t, a, h⟩ := h; obtain ⟨g, u, b, k⟩ := k
  obtain ⟨p, d, e, -⟩ := exists_divisor_low (x * y) 0 one_pos
  replace e : S.cls p = (x * y).val := by rw [← e, d.fin.val_classOf]
  have le {f} (t : Test f) (π) : ‖S.cls f π‖ ^ 2 ≤ 2 * S.energy f := by
    nlinarith [le_hasSum (hasSum_energy (S := S) t) π fun π _ => by have := π.m_pos; positivity, π.one_le_m, sq_nonneg ‖S.cls f π‖]
  refine ⟨p, d.test, e, squeeze_zero (g := fun n => 4 * S.energy (B n) * S.energy (⇑(A n) - f) + 4 * S.energy f * S.energy (⇑(B n) - g))
    (fun _ => energy_nonneg _) (fun n => ?_) (by simpa using! (((tendsto_pair_of u u k k).const_mul 4).mul h).add (k.const_mul _))⟩
  have tA := test_coe S (A n); have tB := test_coe S (B n); have tC := test_coe S (A n * B n)
  refine hasSum_le (fun π => ?_) (hasSum_energy (tC.sub d.test)) (((hasSum_energy (tA.sub t)).mul_left _).add ((hasSum_energy (tB.sub u)).mul_left _))
  have : S.cls (⇑(A n * B n) - p) = S.cls (⇑(A n) - f) * S.cls (B n) + S.cls f * S.cls (⇑(B n) - g) := by
    rw [cls_sub tC d.test, cls_sub tA t, cls_sub tB u, Zeros.ThetaDivisorTraces.Test.coe_mul, cls_conv tA.rough tB.rough tC.rough, e, a, b]; simp [sub_mul, mul_sub]
  have p := π.m_pos
  grw [this, Pi.add_apply, norm_add_le, Pi.mul_apply, Pi.mul_apply, norm_mul_le, norm_mul_le, add_sq_le, mul_pow, mul_pow, le tB, le t]
  exact le_of_eq (by ring)

theorem tendsto_det {I : Type*} [DecidableEq I] {s : Finset I} {P : ℕ → I → I → U Z} {M : I → I → Unitization ℝ S.N}
    (diag : ∀ i ∈ s, Tendsto (fun n => (testTrace S).tr.t (P n i i)) atTop (𝓝 ((trace S).t (M i i))))
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ A, ∃ x : S.N, Approaches A x ∧ M i j = x ∧ ∀ n, P n i j = A n) :
    Tendsto (fun n => DeterminantCycleExpansion.det (testTrace S).tr s (P n)) atTop (𝓝 (DeterminantCycleExpansion.det (trace S) s M)) := by
  induction s using Finset.induction_on generalizing P M with
  | empty => simp
  | insert c s n ih =>
    simp only [DeterminantCycleExpansion.det_insert _ n]
    refine ((diag c (by simp)).mul (ih (fun i m => diag i (by simp [m])) fun i a j b => off i (by simp [a]) j (by simp [b]))).sub
      (tendsto_finsetSum _ fun k m => ih (fun i a => ?_) fun i a j b ne => ?_) <;> obtain ⟨A, x, h, e, q⟩ := off k (by simp [m]) c (by simp) (by grind) <;>
      rcases eq_or_ne i k with rfl | d
    · obtain ⟨B, y, h', e', q'⟩ := off c (by simp) i (by simp [m]) (by grind)
      simpa [e, q, e', q', trace_apply, Tr.t_apply] using h.trace h'
    · simpa [d] using diag i (by simp [a])
    · obtain ⟨B, y, h', e', q'⟩ := off c (by simp) j (by simp [b]) (by grind)
      exact ⟨_, _, h.mul h', by simp [e, q, e', q']⟩
    · simpa [d] using off i (by simp [a]) j (by simp [b]) ne

end GaussianFoundations.Points.Construction.WeightedConfiguration
