import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.TestFunctions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open MeasureTheory hiding integral
open scoped Classical

theorem eventually_large {P : ℂ → Prop} {σ : ℝ} (h : ∀ s : ℂ, σ < s.re → P s) : ∀ᶠ s in 𝓝 (σ + 1 : ℂ), P s :=
  eventually_of_mem ((GaussianFoundations.HeckeCharacters₂.isOpen_re σ).mem_nhds (by simp)) h

theorem eq_of_large {a b : ℂ → ℂ} (p : Differentiable ℂ a) (q : Differentiable ℂ b) {σ : ℝ} (h : ∀ s : ℂ, σ < s.re → a s = b s) (s) : a s = b s :=
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => p.analyticAt z) (fun z _ => q.analyticAt z) (eventually_large h)) s

theorem exists_entire {E : ℂ → ℂ} {σ : ℝ} (k : ∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ E s) (p : 0 < σ)
    (h : ∀ z, ∃ Z J : ℂ → ℂ, Differentiable ℂ Z ∧ Differentiable ℂ J ∧ J z ≠ 0 ∧ ∀ s : ℂ, σ < s.re → Z s = E s * J s) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 1 < s.re → L s = E s := by
  choose Z J a b ne e using h
  have o := GaussianFoundations.HeckeCharacters₂.isOpen_re 1
  have d : Differentiable ℂ fun s => Z s s / J s s := fun z => ((a z z).fun_div (b z z) (ne z)).congr_of_eventuallyEq <|
    ((b z z).continuousAt.eventually_ne (ne z)).mono fun s j => (div_eq_div_iff (ne s) j).2 <|
      eq_of_large ((a s).fun_mul (b z)) ((a z).fun_mul (b s)) (σ := σ) (fun u p => by rw [e s u p, e z u p]; ring) s
  exact ⟨_, d, (d.differentiableOn.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (DifferentiableOn.analyticOnNhd (fun s l => (k s l).differentiableWithinAt) o)
    (convex_halfSpace_re_gt 1).isPreconnected (by simpa) (eventually_large fun s l => (div_eq_iff (ne s)).2 (e s s l))⟩

open RamanujanBound.Lat Finset in
theorem exists_inverse {F : Type} [Field F] [NumberField F] (v : Place F) (m : ℕ) : ∃ (X : Type) (T : Finset X) (c : X → ℂ) (y : X → GL (Fin (m + 1)) (v.adicCompletion F)),
    (∀ g ∉ maximalCompact _ v, ∑ i ∈ T, c i * (if (y i).1 * g.1 ∈ whole _ v then 1 else 0) = 0) ∧ ∀ J α, (∀ i, α i ≠ 0) → Satake J α →
      (∀ g, ∀ k ∈ maximalCompact _ v, J (k * g) = J g) → ∑ i ∈ T, c i * J (y i) = (∏ i, (1 - (√(pnorm v : ℝ) : ℝ) ^ m * (α i)⁻¹)) * J 1 := by
  obtain ⟨ϖ, u⟩ := RamanujanBound.Cusp.exists_uniformiser v
  refine ⟨_, (range (m + 2)).sigma fun j => down j (std _ _ _ : RamanujanBound.Cusp.LatAt (m + 1) v), (moebius (pnorm v) ·.1), (·.2.rep⁻¹), fun g o => ?_, fun J α z s l => ?_⟩
  · have k (A : RamanujanBound.Cusp.LatAt (m + 1) v) : A.rep⁻¹.1 * g.1 ∈ whole _ v ↔ g • std _ _ _ ≤ A := by
      rw [← Units.val_mul, ← le_std, ← smul_le_smul (g := A.rep), rep_smul, ← mul_smul, mul_inv_cancel_left]
    simp only [sum_sigma, k, Analysis.Standard.sum_down]
    exact ite_eq_right (mt smul_std_eq.1 o)
  have e {j g} (h : g • (std _ _ _ : RamanujanBound.Cusp.LatAt (m + 1) v) ∈ down j (std _ _ _)) : J g⁻¹ = J (RamanujanBound.Statement.heckeMatrix ϖ j)⁻¹ := by
    obtain ⟨-, x, p, y, q, r⟩ := exists_double u h
    rw [r, mul_inv_rev, mul_inv_rev, l _ _ (inv_mem q), s.right _ _ (inv_mem p)]
  refine .trans ?_ congr($(sum_heckeValue (pnorm v) α⁻¹) * J 1)
  rw [sum_sigma, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [← mul_sum, mul_assoc, ← s.sum_up z]
  rw [sum_eq_card_nsmul fun A h => e (j := j) (by rwa [rep_smul]), card_down_eq_qBinom, sum_eq_card_nsmul fun A h =>
    inv_inv A.rep ▸ e (j := j) (g := A.rep⁻¹) (by rwa [mem_down, ← smul_mem_up (g := A.rep), smul_inv_smul, rep_smul]), card_up_eq_qBinom]

variable [Rank] {S : Finset (Place F)} {α : Place F → Fin n → ℂ} {φ : AdelicMatricesˣ → ℂ} {Φ : AdelicMatrices → ℂ} {v : Place F} {X : Type} {T : Finset X}

theorem isBruhat_sum {Φ : X → AdelicMatrices → ℂ} (b : ∀ i, IsBruhat (Φ i)) (c : X → ℂ) : IsBruhat fun x => ∑ i ∈ T, c i * Φ i x := by
  induction T using Finset.cons_induction with
  | empty => exact Automorphic.Tate.Bruhat.zero
  | cons i T _ ih => simp only [Finset.sum_cons]; exact Automorphic.Tate.Bruhat.add (.const_mul (b i) _) ih

theorem transform_sum {Φ : X → AdelicMatrices → ℂ} (b : ∀ i, IsBruhat (Φ i)) (c : X → ℂ) (ξ) :
    transform (fun x => ∑ i ∈ T, c i * Φ i x) ξ = ∑ i ∈ T, c i * transform (Φ i) ξ := by
  simp only [← transform_eq, Automorphic.Tate.transform, Finset.sum_mul, ← integral_const_mul, mul_assoc]
  exact integral_finsetSum _ fun i _ => (Automorphic.Tate.Rapid.rapid_mul_additive_character (b i).rapid _).integrable.const_mul _

theorem sum_singular {c : X → ℂ} {y : X → GL (Fin n) (v.adicCompletion F)}
    (e : ∀ g ∉ maximalCompact n v, ∑ i ∈ T, c i * (if (y i).1 * g.1 ∈ whole n v then 1 else 0) = 0) {a : Matrix _ _ _} (z : a.det = 0) :
    ∑ i ∈ T, c i * (if (y i).1 * a ∈ whole n v then 1 else 0) = 0 := by
  have : (𝓝[≠] (0 : v.adicCompletion F)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| Metric.mem_closure_iff.2 fun ε p =>
    have ⟨N, z, l⟩ := exists_nat_small {v} fun _ => p
    ⟨N, by simpa, by simpa using l⟩
  have same (i) : ∀ᶠ b in 𝓝 a, (y i).1 * b ∈ whole n v ↔ (y i).1 * a ∈ whole n v := by
    filter_upwards [((continuous_sub_right a).const_mul (y i).1).tendsto' a 0 (by simp) (isOpen_whole.mem_nhds (zero_mem (whole n v)))] with b o
    rw [← add_mem_cancel_left (H := whole n v) (y := (y i).1 * a) o, ← mul_add, sub_add_cancel]
  have t := ((continuous_algebraMap (v.adicCompletion F) _).add_const a).tendsto' 0 a (by simp)
  obtain ⟨ε, ⟨same, l⟩, u⟩ := (((t.eventually ((T.eventually_all.2 fun i _ => same i).and
    ((continuous_id.matrix_det.norm.tendsto' a 0 (by simpa)).eventually_lt_const one_pos))).filter_mono nhdsWithin_le_nhds).and
      (nhdsNE_le_cofinite 0 (-a).finite_spectrum.eventually_cofinite_notMem)).exists
  obtain ⟨g, k⟩ := spectrum.notMem_iff.1 u
  simp only [← k.trans (sub_neg_eq_add ..)] at same l
  simpa only [same] using (Finset.sum_congr rfl fun i m => by rw [same i m]).symm.trans
    (e g fun o => l.ne ((norm_eq_zpow (n := 0) (valued_det o)).trans (zpow_zero _)))

theorem IsUsual.matrixAt_mul (u : IsUsual S Φ) (o : v ∉ S) (a : GL (Fin n) _) (x : AdelicMatrices) :
    Φ ((matrixAt v a).1 * x) = (if a.1 * mat v x ∈ whole n v then 1 else 0) * Φ (x - emb v (mat v x)) := by
  split_ifs with k
  · rw [one_mul, ← u.period (x - _) o k, show (matrixAt v a).1 = 1 + emb v (a.1 - 1) from rfl, one_add_mul, emb_mul, sub_one_mul, emb, Matrix.map_sub _ (map_sub _)]
    exact congrArg Φ (by unfold emb; abel)
  · rw [zero_mul]; exact not_not.1 fun z => k (by simpa using mem_order.1 (u.support z) v o)

theorem IsForm.exists_zeta (h : IsForm S α φ) (b : IsBruhat Φ) (u : IsUsual S Φ) (w : IsUsual S (transform Φ)) (z : ∀ x : AdelicMatrices, x.det = 0 → Φ x = 0) (o : v ∉ S) (x) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, n + 1 < s.re → Z s = (∏ i, (1 - (pnorm v : ℂ) ^ (s - 1) / α v i)) * ∫ g, term Φ (fun g => φ (x * g)) s g := by
  obtain ⟨X, T, c, y, p, q⟩ := exists_inverse v m
  have d (i) := b.mul 1 (matrixAt v (y i))⁻¹
  have B : IsBalanced fun a => ∑ i ∈ T, c i * (size (matrixAt v (y i))⁻¹ : ℂ) ^ n * Φ ((1 : AdelicMatricesˣ) * a * (matrixAt v (y i))⁻¹.1) := by
    refine ⟨isBruhat_sum d _, fun a e => Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (z _ (by simp [e])), fun ξ e => ?_⟩
    have ne (g) : (size g : ℂ) ^ n ≠ 0 := pow_ne_zero _ (mod_cast (size_pos g).ne')
    simp only [transform_sum d, transform_mul]
    simp only [one_mul, mul_assoc, mul_inv_cancel_left₀ (ne _), inv_inv, inv_one, Units.val_one, mul_one, w.matrixAt_mul o]
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact mul_eq_zero_of_left (sum_singular p (by simp [e])) _
  refine ⟨_, differentiable_zeta h.1 B x, fun s l => ?_⟩
  let W (g) := φ (x * g) * (size g : ℂ) ^ (s + m / 2)
  have i (y) : Integrable fun g : AdelicMatricesˣ => Φ g * W (g * y) := ((h.direct b x).comp (continuous_mul_const y)).integrable_mul l y
  have k (g) : Satake (fun a => W (g * matrixAt v a)) _ := h.satake_size (s + m / 2) v o x g
  have J : Satake (fun a => ∫ g : AdelicMatricesˣ, Φ g * W (g * matrixAt v a)) ((pnorm v : ℂ) ^ (-(s + m / 2)) * α v ·) :=
    ⟨fun a b m => by simp only [fun g => (k g).right a b m], fun j a => by
      rw [← integral_finsetSum _ fun _ _ => i _, ← integral_const_mul]
      exact congrArg _ (funext fun g => by rw [← Finset.mul_sum, (k g).sum j a, mul_left_comm])⟩
  have ne : (pnorm v : ℂ) ≠ 0 := mod_cast (one_lt_pnorm v).ne_bot
  replace J := J.twist ⟨⟨fun a => (inorm (atFin v a)⁻¹ : ℂ) ^ n, by simp⟩, fun a b => by simp [mul_pow, mul_comm]⟩ (z := pnorm v ^ n)
    (fun ϖ u => by show (inorm _ : ℂ) ^ n = _; rw [map_inv, inorm_atFin, norm_eq_zpow u]; simp) 1
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, one_mul, ← det_matrixAt, ← map_inv det, show ∀ g, inorm (det g) = size g from fun _ => rfl] at J
  rw [zeta_eq h.1 B x l]
  convert q _ _ (fun i => by simpa [ne] using norm_ne_zero_iff.1 (ne_zero_of_eq_one (h.norm v o i))) J fun a k c => ?_ using 1
  · rw [Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← integral_mul_right_eq_self _ (matrixAt v (y j))⁻¹, ← integral_const_mul],
      ← integral_finsetSum _ fun j _ => ((i _).comp_mul_right _).const_mul _]
    simp only [term, Finset.sum_mul, mul_assoc, inv_mul_cancel, mul_one, W, Units.val_mul, Units.val_one, one_mul]
  · simp only [map_one, inv_one, mul_one, Complex.ofReal_one, one_pow, one_mul]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity), ← Complex.cpow_nat_mul, Complex.ofReal_natCast, ← Complex.cpow_natCast, ← mul_assoc,
      ← Complex.cpow_add _ _ ne, ← div_eq_mul_inv, ← div_div, ← Complex.cpow_sub _ _ ne]
    congr 3; push_cast; ring
  simp only [map_mul, map_inv, size_matrixAt c, one_mul]
  refine congrArg _ (.trans (congrArg _ (funext fun g => ?_)) (integral_mul_right_eq_self _ (matrixAt v k)))
  have right (g : AdelicMatricesˣ) {k} (c : k ∈ maximalCompact n v) (z : Φ g ≠ 0) : Φ (g * matrixAt v k).1 = Φ g := by
    rw [Units.val_mul, mul_matrixAt, u.period _ o (mul_mem (mem_order.1 (u.support z) v o) (sub_mem (mem_compact.1 c).1 (one_mem _)))]
  have left := right (g * matrixAt v k) (inv_mem c)
  rw [map_inv, mul_inv_cancel_right] at left
  rw [mul_assoc, show Φ (g * matrixAt v k).1 = Φ g by have := right g c; grind]

theorem exists_regular : ∃ r > 0, ∀ x : AdelicMatrices, ‖infinite (x - 1)‖ < r → x.det ≠ 0 := by
  let A (u : Inf) : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace F) := .of (fun i j => u (i, j)) + 1
  have c : Continuous A := .add_const (continuous_matrix fun i j => continuous_apply (i, j)) _
  have e (x : AdelicMatrices) : (A (infinite (x - 1))).det = arch x.det := by
    rw [show A _ = arch.mapMatrix (x - 1) + 1 from rfl, map_sub, map_one, sub_add_cancel, RingHom.map_det]
  exact (Metric.eventually_nhds_iff.1 ((c.matrix_det.tendsto' 0 1 (by simpa using e 1)).eventually_ne one_ne_zero)).imp fun r => .imp_right fun k x l z =>
    k ((dist_zero_right _).trans_lt l) (by rw [e, z, map_zero])

variable (h : IsForm S α φ) {x : AdelicMatricesˣ} (ne : φ x ≠ 0) (large : ∀ v ∉ S, ‖ev v (Automorphic.Tate.different F).1‖ = 1) (out : v ∉ S)
include h ne large out

theorem IsForm.exists_ratio (z : ℂ) : ∃ Z J : ℂ → ℂ, Differentiable ℂ Z ∧ Differentiable ℂ J ∧ J z ≠ 0 ∧
    ∀ s : ℂ, n + 1 < s.re → Z s = (∏ i, (1 - (pnorm v : ℂ) ^ (s - 1) / α v i)) * euler S α s * J s := by
  obtain ⟨δ, p, k⟩ := h.exists_ne ne z
  obtain ⟨ε, q, big⟩ := exists_narrow (S := S) (Complex.continuous_ofReal.comp continuous_size) (fun v _ k c g => by simp [size_matrixAt c])
    ((Complex.continuous_re.tendsto _).eventually_const_le (u := 1 / 2) (by norm_num))
  obtain ⟨N, pos, small⟩ := exists_nat_small S fun _ => lt_min p q
  obtain ⟨r, o, regular⟩ := exists_regular
  let γ : ContDiffBump (0 : Inf) := ⟨_, _, half_pos (lt_min q o), half_lt_self (lt_min q o)⟩
  have near {γ' : Inf → ℝ} {x} (e : ∀ u, γ u = 0 → γ' u = 0) (t : test S N 0 (γ' ·) x ≠ 0) : ‖infinite (x - 1)‖ < min ε r :=
    not_le.1 fun l => t (by simp only [test, base, e _ (γ.zero_of_le_dist (by rwa [dist_zero_right])), Complex.ofReal_zero, ite_self, zero_mul])
  have good {γ' : Inf → ℝ} (c : ContDiff ℝ (⊤ : ℕ∞) γ') (e : ∀ u, γ u = 0 → γ' u = 0) : IsBruhat (test S N 0 (γ' ·)) ∧
      IntegrableOn (term (test S N 0 (γ' ·)) (fun g => φ (x * g)) z) (core S) ∧
        Differentiable ℂ fun s => ∫ g in core S, term (test S N 0 (γ' ·)) (fun g => φ (x * g)) s g := by
    have b : IsBruhat (test S N 0 (γ' ·)) := isBruhat_test pos
      ⟨((γ.hasCompactSupport.mono fun u => mt (e u)).comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp c), fun _ => rfl⟩
    have o := (isOpen_core S).measurableSet
    have u := o.inter (continuous_size.measurable (measurableSet_Ici (a := 1 / 2)))
    have zero (s) : ∀ g ∈ (core S : Set AdelicMatricesˣ) \ (core S ∩ size ⁻¹' .Ici (1 / 2)), term (test S N 0 (γ' ·)) (fun g => φ (x * g)) s g = 0 := fun g i =>
      mul_eq_zero_of_left (not_not.1 fun t => i.2 ⟨i.1, big g i.1 (lt_min_iff.1 (near e t)).1.le fun v s i j =>
        ((mem_of_test t).2 v s i j).trans (lt_min_iff.1 (small v s)).2.le⟩) _
    simp only [fun s => setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) o Set.inter_subset_left (zero s)]
    exact ⟨b, ((h.direct b x).tail u one_half_pos (fun _ => And.right) z).of_forall_sdiff_eq_zero o (zero z), (h.direct b x).entire u one_half_pos fun _ => And.right⟩
  obtain ⟨b, i, -⟩ := good γ.contDiff fun _ => id
  obtain ⟨t, -, k⟩ := k N 0 γ _ 1 (fun v s => (lt_min_iff.1 (small v s)).1.le) (fun _ => γ.nonneg) (γ.one_of_mem_closedBall (Metric.mem_closedBall_self γ.rIn_pos.le))
    one_ne_zero (h.direct b x) i fun g _ _ => by simp [show withArch 0 (0 : Adele F) = 0 from Adele.ext (by simp) (by simp)]
  have e (u) : γ u = 0 → gauss t u * γ u = 0 := mul_eq_zero_of_right _
  obtain ⟨b, -, d⟩ := good (contDiff_gauss.mul γ.contDiff) e
  have u {γ} := isUsual_test (S := S) (N := N) (a := 0) (γ := γ) (by simp)
  obtain ⟨Z, a, e⟩ := h.exists_zeta b u (u.transform large) (fun y z => not_not.1 fun t => regular y (lt_min_iff.1 (near e t)).2 z) out x
  exact ⟨Z, _, a, d, k, fun s l => by rw [e s l, h.euler_direct l x b u, mul_assoc]⟩

theorem IsForm.entire : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 1 < s.re → L s = (∏ i, (1 - (pnorm v : ℂ) ^ (s - 1) / α v i)) * euler S α s := by
  refine exists_entire (fun s k => .fun_mul (.fun_finsetProd fun _ _ => ?_) (differentiableAt_euler h.norm k)) (by positivity) (h.exists_ratio ne large out)
  exact (((differentiableAt_id.sub_const 1).const_cpow (.inl (mod_cast (one_lt_pnorm v).ne_bot))).div_const _).const_sub _

end SteinbergForms.Actual.Linear
