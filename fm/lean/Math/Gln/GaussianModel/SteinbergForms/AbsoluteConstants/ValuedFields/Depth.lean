import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.IntegralOperators
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PointExtension
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.CommutingOperators

noncomputable section
namespace SteinbergForms.Absolute.Valued
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology
open GaussianFoundations.Laurent (Op)
open Maass.Adic (Scalars)
open Maass.Adic.Scalars (val)
open Maass.Reduction.ValuationRanks.Valuations (pol poles HasValue pol_eq exists_value rel_mat smul_def diag_apply)
open SteinbergRankThree.Bundles.DeFinettiTheory (toMap)
variable {F L Ω : Lin} [Tensor F] [Tensor L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] (v : Prevaluation F) {θ : ℝ}

theorem r_pow (s t : ℝ) (n : ℕ) (c : Scalars F) : v.r s (val (v t ^ n * c)) = v.r (s - n * t) (val c) := by
  induction n generalizing s with
  | zero => simp
  | succ n h =>
    rw [pow_succ', mul_assoc, show val (v t * (v t ^ n * c)) = v t • val (v t ^ n * c) by rw [map_mul, smul_def]; ext; simp, v.r_smul, h]
    push_cast; ring_nf

theorem r_power {s t : ℝ} {n : ℕ} (l : s ≤ n * t) : v.r s (val (v t ^ n)) = 0 := by
  rw [← mul_one (_ ^ n), r_pow, v.r_of_nonpos (by simp) (by linarith)]

theorem pol_power (p : 0 < θ) : pol v.val (val (v θ)) ≤ 0 := (v.zero p).pol_eq.le

def uniformiser : integralOperators₄ v.val := ⟨(exists_toMap (val (v 1))).choose, (congrArg _ (exists_toMap _).choose_spec).trans_le (pol_power v one_pos)⟩

theorem toMap_uniformiser : toMap (uniformiser v).1 = val (v 1) := (exists_toMap _).choose_spec

theorem integral_depth {f g : ℝ → ℝ} (p : 0 < θ) (h : ∀ s ∈ Set.Ioc 0 θ, f s = g s) : ∫ t in 0..1, f (t * θ) = ∫ t in 0..1, g (t * θ) :=
  intervalIntegral.integral_congr_ae (.of_forall fun t m => by
    rw [Set.uIoc_of_le zero_le_one] at m; exact h _ ⟨mul_pos m.1 p, mul_le_of_le_one_left p.le m.2⟩)

variable [Complete F]

theorem test_const (f : Mat ι κ) {X} (c : v.const X) (p : 0 < θ) : v.test θ f X = rk (X.map f) := by
  refine (integral_depth (f := (v.count · f X)) (g := fun _ => rk (X.map f)) p fun s m => ?_).trans (by simp)
  have := v.rk_le_rOn X (.ofMat f) m.1
  rw [Lin.Map.image_ofMat, show (v.val X).map f = v.val (X.map f) from (v.constants.emb.map_map f c).symm, v.val.rk_eq] at this
  rw [v.count_eq]; exact this.antisymm' (by simpa using v.rOn_le_rk s X (.ofMat f))

theorem exists_valuedField : ∃ (K : Lin) (_ : Tensor K) (_ : ValuedField K) (x : Galois.Point F K),
    (∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : F.Sub ι), test θ f (x X) = v.test θ f X) ∧
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, v.const X → (Data.const : SubField K) (x X)) ∧ ∀ s, scalarGraph s = x (val (v s)).graph := by
  obtain ⟨A, s, c⟩ := ValuedLimit.exists_of_prevaluations (hyperfilter ℕ) _ (θ := fun _ => 1) (fun _ => v) (by simp)
  exact ⟨A.K, _, _, A.diagPoint, fun θ p _ _ _ _ f X => tendsto_nhds_unique (A.tendsto_test f (fun _ => X) p) (by simp),
    fun _ _ X m => (c _).2 ⟨fun _ => X, inferInstance, fun _ => m, rfl⟩, by simpa [A.diagPoint_apply] using s⟩

theorem exists_reduction {m : ℕ} (pos : 0 < m) :
    ∃ (N : Lin) (_ : Ranked N) (β : integralOperators₄ v.val →+* Op N), β (uniformiser v) ^ m = 0 ∧ m * (1 - ‖β (uniformiser v)‖) ≤ 1 := by
  have p : (0 : ℝ) < m := by positivity
  obtain ⟨K, _, _, x, t, -⟩ := exists_valuedField v
  let y := ((redMod m).comp x).toSpec
  have e {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) : rk ((y X).map f) = v.test m f X := (test_eq_rk f (x X) p).symm.trans (t p f X)
  obtain ⟨β, g⟩ := exists_values (x := y) (A := integralOperators₄ v.val) fun a (n : pol _ _ ≤ 0) => show pol _ _ ≤ 0 by
    rw [pol_eq] at n ⊢
    rw [e, Prevaluation.test, integral_depth (f := (v.count · .fst (toMap a).graph)) (g := fun _ => 1) p fun s m => ?_]; simp
    rw [v.count_eq]
    exact ((v.rOn_le_rk ..).trans (rk_le_one _)).antisymm ((v.rk_le_rOn _ (.ofMat .fst) m.1).trans' (by simpa using n))
  have norm (n : ℕ) : ‖β (uniformiser v) ^ n‖ = ∫ t in 0..1, v.r (t * m) (val (v 1 ^ n)) := by
    have : toMap (uniformiser v ^ n).1 = val (v 1 ^ n) := by
      induction n with
      | zero => simpa using toMap_one
      | succ n h => rw [pow_succ, Subring.coe_mul, toMap_mul, h, toMap_uniformiser, pow_succ, map_mul]; rfl
    rw [← map_pow, ← Op.rk_range, Op.range, ← g, e, ← this]
    exact integral_depth (f := (v.count · _ _)) (g := (v.r · _)) p fun s m => (v.count_eq ..).trans (v.rOn_graph (toMap _) m.1)
  refine ⟨_, inferInstance, β, Op.graph_inj.1 (dist_eq_zero.1 ?_), ?_⟩
  · rw [Op.dist_graph, sub_zero, norm, integral_depth (f := (v.r · _)) (g := 0) p fun s n => r_power v (by simpa using n.2)]; simp
  have l : (m : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one m
  have : 1 - (m : ℝ)⁻¹ ≤ ‖β (uniformiser v) ^ 1‖ := by
    rw [norm]
    refine (intervalIntegral.integral_mono_interval (inv_pos.2 p).le l le_rfl (.of_forall fun _ => v.r_nonneg ..)
      ((v.monotone_r _).comp (monotone_mul_right_of_nonneg p.le)).intervalIntegrable).trans' ?_
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 1) (.of_forall fun t n => ?_)]; simp
    rw [Set.uIoc_of_le l] at n
    rw [← mul_one (_ ^ 1), r_pow, _root_.map_one, v.r_one (by simpa using (inv_lt_iff_one_lt_mul₀ p).1 n.1)]; simp
  grw [← pow_one (β _), ← this]; simp [p.ne']

variable {v} {x : Galois.Point F L}

omit [Complete F] in
theorem exists_scalar (h : integralOperators₄ v.val ≤ integralOperators₄ x.toSpec) {c} (l : pol v.val (val c) ≤ 0) : ∃ d, HasValue x.toSpec (val c) (val d) :=
  let ⟨b, (e : x _ = _)⟩ := exists_value (poleOrder_nonpos_of_integralOperators_le h l)
  ⟨(⟨b, show On ∅ b.graph from e ▸ x.on c.on_val⟩ : (On (L := L) ∅).subring Unit), e⟩

omit [Complete F] in
theorem value_pow {c c' d d'} (h : HasValue x.toSpec (val c) (val d)) (k : HasValue x.toSpec (val c') (val d')) (n : ℕ) :
    HasValue x.toSpec (val (c ^ n * c')) (val (d ^ n * d')) := by
  induction n with
  | zero => simpa
  | succ n e => simp only [pow_succ', mul_assoc]; exact h.comp e

theorem exists_prevaluation [Complete Ω] {z : Galois.Point L Ω} {C} (hc : Reduction.Valuation.HasConstants z C)
    (const : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : F.Sub ι⦄, v.const X → v.const Y → rk (X ⊔ Y) ≤ rk (z (x X) ⊔ z (x Y)))
    (fin : integralOperators₄ v.val ≤ integralOperators₄ x.toSpec) (int : integralOperators₄ v.val ≤ integralOperators₄ (z.comp x).toSpec)
    (zero : HasValue (z.comp x).toSpec (val (v 1)) 0) (unit : ¬HasValue x.toSpec (val (v 1)) 0) :
    ∃ w : Prevaluation L, w.const = C ∧ (∀ s, x (val (v s)).graph = (val (w s)).graph) ∧
      ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : F.Sub ι), w.test θ f (x X) = v.test θ f X := by
  have inv {c d} (h : HasValue x.toSpec (val c) (val d)) (m : c ≠ 0) (n : d ≠ 0) : HasValue x.toSpec (val c⁻¹) (val d⁻¹) := .of_le fun u w r => by
    have q {L : Lin} [Tensor L] {c d : Scalars L} (e : c * d = 1) (u) : val c (val d u) = u := DFunLike.congr_fun (congrArg val e) u
    obtain rfl : val d w = u := by simpa using h.rel.1 (rel_mat r (val c).graph .snd .fst (by simp [-map_inv₀, q (mul_inv_cancel₀ m)]))
    exact q (inv_mul_cancel₀ n) w
  obtain ⟨p, one⟩ := exists_scalar fin (pol_power v one_pos)
  have bounded {c s} (l : v.r s (val c) = 0) : ∃ d, HasValue x.toSpec (val c) (val d) := by
    obtain ⟨n, g⟩ := exists_nat_ge (-s)
    obtain ⟨d, h⟩ := exists_scalar (c := v 1 ^ n * c) fin (by rw [← v.r_at_zero, r_pow]; exact (v.r_mono _ (by linarith)).trans l.le)
    have := value_pow (inv one (v.ne_zero 1) fun e => unit (by simpa [e] using one)) h n
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (v.ne_zero 1))] at this; exact ⟨_, this⟩
  choose d h using fun s => bounded (c := v s) (s := s) (by simpa using r_power v (s := s) (t := s) (n := 1))
  have ne s : d s ≠ 0 := fun e => by
    obtain ⟨_, k⟩ := bounded (c := (v s)⁻¹) ((r_pow v 0 s 1 _).symm.trans (v.r_of_nonpos (by simp [v.ne_zero]) le_rfl))
    simpa using HasValue.one.unique (show HasValue x.toSpec (1 : F.Map Unit Unit) 0 by simpa [v.ne_zero, e] using value_pow (h s) k 1) |> congrArg (rk ·.range)
  have mul {c c' d d'} (h : HasValue x.toSpec (val c) (val d)) (k : HasValue x.toSpec (val c') (val d')) : HasValue x.toSpec (val (c * c')) (val (d * d')) := h.comp k
  have down {c d} (h : HasValue x.toSpec (val c) (val d)) (l : pol v.val (val c) ≤ 0) : pol z.toSpec (val d) ≤ 0 := by
    rw [pol, ← h]; exact poleOrder_nonpos_of_integralOperators_le int l
  have small {s} (p : 0 < s) : HasValue (z.comp x).toSpec (val (v s)) 0 := by
    obtain ⟨n, l⟩ := Archimedean.arch 1 p
    obtain ⟨a, h⟩ := exists_scalar int (pol_power v p)
    obtain ⟨b, k⟩ := exists_scalar (c := v s ^ n / v 1) int (by
      have := r_pow v 1 1 1 (v s ^ n / v 1)
      rw [pow_one, mul_div_cancel₀ _ (v.ne_zero 1), r_power v (by simpa using l)] at this; simpa [v.r_at_zero] using this.ge)
    have := value_pow (d := 0) zero k 1
    rw [pow_one, mul_div_cancel₀ _ (v.ne_zero 1), ← mul_one (_ ^ n)] at this
    obtain ⟨rfl, -⟩ : a = 0 ∧ _ := by simpa using Adic.Scalars.val_injective ((value_pow (d' := 1) h .one n).unique this)
    exact h
  let u : Prevaluation F := ⟨Ω, z.comp x, v.const, ⟨v.constants.rich, v.constants.old, const⟩, v, v.ne_zero, fun _ _ => poleOrder_nonpos_of_integralOperators_le int (v.mul_le ..),
    fun _ _ => poleOrder_nonpos_of_integralOperators_le int (v.le_mul ..), small⟩
  let w : Prevaluation L := ⟨Ω, z, C, hc, d, ne, fun s t => down (mul (mul (h s) (h t)) (inv (h _) (v.ne_zero _) (ne _))) (v.mul_le s t),
    fun s t => down (mul (h _) (inv (mul (h s) (h t)) (by simp [v.ne_zero]) (by simp [ne]))) (v.le_mul s t), fun p => (congrArg (z ·) (h _).symm).trans (small p)⟩
  refine ⟨w, rfl, h, fun θ p ι κ _ _ f X => ?_⟩
  have same s : w.count s f (x X) = u.count s f X := by
    have r {L : Lin} [Ranked L] (X : L.Sub ι) (a : L.Map ι κ) : rk (X.comap .fst ⊓ a.graph) = rk X := by
      simpa [Lin.Sub.prod, inf_comm] using Eigen.rk_graph_inf_prod a X ⊤
    refine congrArg (fun Y => rk (poles z.toSpec Y)) (eq_of_le_of_rk_le ((x.inf_le ..).trans (inf_le_inf (x.comap_le ..) ?_)) (by rw [x.rk_eq, r, r, x.rk_eq])).symm
    rw [Eigen.graph_inv_smul (u.ne_zero s), Eigen.graph_inv_smul (w.ne_zero s), ← h s]
    exact fun y m => mem_inter.2 fun k => x.le_comap (fun _ n => mem_inter.1 n k) m
  have near s : u.count s f X ≤ v.count s f X ∧ ∀ t > s, v.count s f X ≤ u.count t f X := by
    have i := v.isProj X
    simp only [Prevaluation.count_eq, u.rOn_eq _ _ ⟨poleOrder_nonpos_of_integralOperators_le int i.pol, i.mem, i.fix⟩]
    exact v.r_coarser (w := u) (fun _ => rfl) (poleOrder_nonpos_of_integralOperators_le int) _ s
  simp only [Prevaluation.test, same]
  rw [intervalIntegral.integral_comp_mul_right (u.count · f X) p.ne', intervalIntegral.integral_comp_mul_right (v.count · f X) p.ne']
  refine congrArg _ (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [(u.monotone_count f X).countable_not_continuousAt.ae_notMem MeasureTheory.volume] with s c _
  exact (near s).1.antisymm (ge_of_tendsto ((not_not.1 c).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi s))) (eventually_nhdsWithin_of_forall (near s).2))

end SteinbergForms.Absolute.Valued
