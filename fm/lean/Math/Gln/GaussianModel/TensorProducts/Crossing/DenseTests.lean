import Gln.GaussianModel.TensorProducts.Crossing.FirstTerm
import Gln.GaussianModel.TensorProducts.Volume.Defs

namespace GaussianTensorProducts.Cross
open Grand Grand.Limit Finset Theory _root_.GaussianTensorProducts.Cycle Site

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R ω : ι → ℝ} {𝒯 : Theory R P} {Z ϑ U W Γ : ι → P → ℝ} {X : ι → Loc P} {t : ι → ℂ} {a : ι → P → ℂ}

theorem drop {σ : Site 𝒯 Z ϑ} {n w x E} (hW : σ.Small W) (hΓ : 𝒯.Slim Γ) (flat : 𝒯.Null fun i => cut (Γ i) * dv (Γ i)) (l : 𝒯.Label E w) (g : 𝒯.Good x)
    (k : 𝒯.IsTest ϑ fun i => test n (w i) (x i) (E i)) (b : Bounded R ω)
    (e : ∀ i, ∀ p ∈ σ.S i, Γ i p ≠ 0 → w i p ≠ 0 → W i p = Z i p ∧ E i p - min (E i p) (Γ i p) ≤ ω i * Z i p) :
    σ.Eqv W (fun i => dv (Γ i) * test n (w i) (x i) (E i)) fun i => dv (Γ i) * first n (w i) (x i) (E i) := by
  have d := IsTest.dv σ.isCuttingDivisor_theta hΓ.1
  refine ⟨d.mul k, d.mul (test_first k l g), fun {T} y => ?_⟩
  have h := (test_rest (.dv σ.isCuttingDivisor_theta g) (.sub (.dv σ.isCuttingDivisor_theta g) (.dv σ.isCuttingDivisor_theta l.slim.1)) n).mul y
  have m := (l.slim.min hΓ).max .zero
  have le (i p) (o : p ∈ 𝒯.good i) : max (min (E i p) (Γ i p)) 0 ≤ E i p := max_le (min_le_left ..) (l.slim.3 i p o)
  have null := (((lower_null flat m fun i p o => max_le (min_le_right ..) (hΓ.3 i p o)).mul (lower_test l m le).tame).congr
    (Y := fun i => cut (fun p => max (min (E i p) (Γ i p)) 0) * (lab (w i) * dv (Γ i))) fun i => by rw [mul_mul_mul_comm, cut_mul_self, mul_comm (dv _)]).integ m
  replace null := null.congr (Y := fun i => divisorCondition (fun p => w i p * max (min (E i p) (Γ i p)) 0) * dv (Γ i)) fun i => by
    rw [← mul_assoc, integral_mul_divisor _ _ (.mul (.cut _) (.lab _)), integral_cut_mul_label]; simp only [max_assoc, max_self]
  have small : (σ.mul d ((σ.dv hΓ.1).mul_left (.cut σ.isCuttingDivisor_theta))).Small W := let ⟨g, _, b, l⟩ := hW; ⟨g, _, b, fun i => ⟨(l i).1, fun p o => (l i).2 p o.1⟩⟩
  have one := (small.kills_label h l (l.slim.sub m le) (by simp) b fun i p o z => (e i p o.1 o.2 z).imp_right (le_trans (by grind))).of_mul hW
  have two := (hW.eqv (.mul (.divisorCondition σ.isCuttingDivisor_theta (good_label l m le)) d) (.zero σ.isCuttingDivisor_theta) (by simpa only [sub_zero] using null.mul_left σ.test.tame)).val h
  exact (one.add two).congr (fun i => by simp only [Complex.ofReal_sub, mul_sub (w _ _), complexDivisor_sub, test, first]; ring) (by simp)

theorem walls {E : I → ι → P → ℝ} (hΓ : 𝒯.Slim Γ) (x : 𝒯.IsTest ϑ X) (hE : ∀ k, 𝒯.Slim (E k)) (wall : ∀ k, 𝒯.Null fun i => cut (fun p => max (Γ i p - E k i p) 0) * X i)
    (s : Finset I) : ∃ μ, 𝒯.Slim μ ∧ (∀ i p t, t ≤ μ i p ↔ t ≤ Γ i p ∧ ∀ k ∈ s, t ≤ E k i p) ∧ 𝒯.Null fun i => cut (ϑ i) * ((dv (Γ i) - dv (μ i)) * X i) := by
  induction s using cons_induction with
  | empty => exact ⟨Γ, hΓ, by simp, by simpa using Null.zero⟩
  | cons k s _ ih =>
    obtain ⟨μ, g, e, h⟩ := ih
    have u := g.sub (g.min (hE k)) fun _ _ _ => min_le_left ..
    exact ⟨_, g.min (hE k), fun i p t => by simp only [le_min_iff, e, forall_mem_cons]; tauto, (h.add (x.null_mul u.1 u.3 (lower_null (wall k) (x.slim.min u)
      (fun i p _ => by have := ((e i p _).1 le_rfl).1; clear * - this; grind) x.step))).congr fun i => by rw [divisor_sub₂]; ring⟩

theorem IsFibre.exists_evals (f : IsFibre 𝒯 Z) (l : 𝒯.Label U a) (test : ∀ {ϑ}, 𝒯.Slim ϑ → 𝒯.IsTest ϑ X) (h : HasNum 𝒯 Z (fun i => divisorCondition (fun p => a i p * U i p) * X i) Z t) :
    ∃ B y, Evals R 𝒯.good B (fun i => lab (a i) * X i) U y ∧ Negligible R fun i => deg (cl (Z i) * y i) - t i := by
  obtain ⟨V, v, e⟩ := l.slim.1
  have x := test l.slim
  have le (i p) (o : p ∈ 𝒯.good i) : |U i p| ≤ 1 * U i p := by rw [one_mul, abs_of_nonneg (l.slim.3 i p o)]
  have key {w : ι → P → ℝ} (k : 𝒯.Label U fun i p => w i p) : ∃ y, Evals R 𝒯.good V (fun i => lab (fun p => w i p) * X i) U y ∧
      Evals R 𝒯.good Z (fun i => GaussianTensorProducts.dv (fun p => w i p * U i p) * X i * 1) Z fun i => y i * cl (Z i) := by
    obtain ⟨⟨y, h, -⟩, Q, b, o⟩ := And.intro ((k.isTest.mul x).exists_evals .refl v.normed e .refl) k.bounded
    refine ⟨y, h, .mul (test (l.slim.max f.fibre)) (.trans (.of_le_mul b fun i p m => ?_) (Below.refl.of_le fun i p o => (le i p o).trans (by simp)))
      (Below.refl.of_le fun i p o => by simp [abs_of_nonneg (f.fibre.3 i p o)]) ((Evals.label_iff x .refl k l.slim.1 (.const 1) le v.normed (Theory.Below.refl.near e) .refl).1 h) (f.normed.evals_one .refl .refl)⟩
    obtain z | z := (l.slim.3 i p m).eq_or_lt'
    · simp [z]
    simpa [abs_of_pos z, z] using o i p m z
  obtain ⟨y, p, q⟩ := key (w := fun i p => (a i p).re) (((l.add l.conj).mul (.const l.slim (.const 2⁻¹))).congr fun _ _ _ _ => (Complex.re_eq_add_conj _).symm)
  obtain ⟨y', p', q'⟩ := key (w := fun i p => (a i p).im) (((l.sub l.conj).mul (.const l.slim (.const (2 * Complex.I)⁻¹))).congr fun _ _ _ _ => (Complex.im_eq_sub_conj _).symm)
  refine ⟨V, _, (p.add (p'.smul (.const Complex.I))).congr (fun i => ?_) (fun _ _ _ => rfl) fun _ => rfl,
    h.eq f.lies ((q.add (q'.smul (.const Complex.I))).congr (fun i => by simp [dvc_eq_dv_re_add_I_smul_dv_im, add_mul]) (fun _ _ _ => rfl) fun i => by rw [mul_comm (cl _), add_mul, smul_mul_assoc])⟩
  rw [← smul_mul_assoc, ← add_mul, ← label_const_mul, ← label_add₂]; simp only [mul_comm Complex.I, Complex.re_add_im]

theorem le_least [Nonempty I] {P : Type} {E : I → P → ℝ} {p t} : t ≤ least E p ↔ ∀ k, t ≤ E k p := le_ciInf_iff (Finite.bddBelow_range _)

theorem slim_least_of_forall [Nonempty I] {E : I → ι → P → ℝ} (h : ∀ k, 𝒯.Slim (E k)) : 𝒯.Slim fun i => least (E · i) :=
  (inf'_induction univ_nonempty E (p := 𝒯.Slim) (fun _ a _ => a.min) fun k _ => h k).congr fun i p _ => by simp only [Finset.inf'_apply, inf'_univ_eq_ciInf (E · i p), least]

set_option maxHeartbeats 400000 in
theorem dense [Nonempty I] {w θ : I → ι → P → ℂ} {x E : I → ι → P → ℝ} {X : I → ι → Loc P} (f : IsFibre 𝒯 Z) (ha : 𝒯.Label U a) (hϑ : 𝒯.Slim ϑ) (hΓ : 𝒯.Slim Γ) (b : Bounded R ω)
    (flat : 𝒯.Null fun i => cut (U i) * dv (U i)) (hw : ∀ k, 𝒯.Label (E k) (w k)) (hθ : ∀ k, 𝒯.Label (E k) (θ k)) (hx : ∀ k, 𝒯.Good (x k))
    (left : ∀ k, 𝒯.IsTest ϑ fun i => test (r k) (w k i) (x k i) (E k i)) (right : ∀ k, 𝒯.IsTest ϑ (X k)) (le : ∀ k i, ∀ p ∈ 𝒯.good i, w k i p ≠ 0 → E k i p ≤ U i p)
    (eq : ∀ i, ∀ p ∈ 𝒯.good i, 2 * Z i p ≤ ω i * Z i p ∧ Γ i p = max (U i p - ω i * Z i p) 0 ∧ 2 * ϑ i p = min (Z i p) (max (U i p - Z i p) 0))
    (wall : ∀ k, 𝒯.Null fun i => cut (fun p => max (Γ i p - E k i p) 0) * first (r k) (w k i) (x k i) (E k i))
    (cross : ∀ k {ϑ' W u} (σ : Site 𝒯 Z ϑ'), σ.Small W → 𝒯.Slim u → (∀ i, ∀ p ∈ 𝒯.good i, ϑ' i p ≤ ϑ i p ∧ ϑ' i p ≤ E k i p) →
      (∀ i, ∀ p ∈ σ.S i, a i p ≠ 0 ∧ w k i p ≠ 0 ∧ (0 < u i p → W i p = Z i p ∧ u i p + 2 * Z i p ≤ E k i p)) →
      σ.Eqv W (fun i => dv (u i) * (theta (dv (x k i)) (dv (x k i) - dv (E k i)) (r k) * X k i))
        fun i => dv (u i) * (lab (θ k i) * (dv (x k i) * (dv (x k i) - dv (E k i))) ^ (r k - 1))) :
    ∃ t, HasNum 𝒯 Z (fun i => dv (Γ i) * (cut (U i) * lab (a i) * ((∏ k, test (r k) (w k i) (x k i) (E k i)) * ∏ k, X k i))) (fun i p => 2 * ϑ i p) t ∧
      HasNum 𝒯 Z (fun i => divisorCondition (fun p => a i p * (∏ k, w k i p * θ k i p) * least (E · i) p) * ∏ k, (dv (x k i) * (dv (x k i) - dv (E k i))) ^ (r k - 1)) Z t := by
  classical
  have hU := ha.slim
  have hZ := f.fibre
  have hE (k) := (hw k).slim
  replace eq (i p o) := And.intro (eq i p o) (And.intro (hZ.3 i p o) (hU.3 i p o))
  have under (i p) (o : p ∈ 𝒯.good i) : ϑ i p ≤ Z i p ∧ ϑ i p ≤ U i p := by have := eq i p o; clear * - this; grind
  have double {ϑ} (σ : Site 𝒯 Z ϑ) : σ.Small fun i p => 2 * ϑ i p := .const_mul ⟨σ.isCuttingDivisor_theta.1, .refl σ.isCuttingDivisor_theta⟩ (.const 2)
  let σ := f.site hϑ fun i p o => (under i p o).1
  have hW := double σ
  have ones (k) := test_first (left k) (hw k) (hx k)
  have all := IsTest.prod (s := univ) hϑ fun k _ => ones k
  have rest := (lower_test ha hϑ fun i p o => (under i p o).2).mul (.prod (s := univ) hϑ fun k _ => right k)
  have one := hW.prod_beside (.dv hϑ hΓ.1) left ones (fun k => drop hW hΓ ((((f.cong (.cut hΓ) hΓ.1 (hU.1.sub (hZ.1.const_mul b)) fun i p o (z : 0 < Γ i p) => by
      have := eq i p o; clear * - this z; grind).null.add (lower_null flat hΓ fun i p o => by have := eq i p o; clear * - this; grind)).sub
      ((f.flat.smul b.ofReal).mul_left (.cut hΓ))).congr fun i => by rw [divisor_sub₂, divisor_const_mul]; ring) (hw k) (hx k) (left k) b fun i p o y z => by
    have := eq i p o.1; have l := le k i p o.1 z; clear * - this y l; grind) univ
  obtain ⟨μ, hμ, inf, null⟩ := walls hΓ all hE (fun k =>
    ((wall k).mul (.prod (s := univ.erase k) fun k _ => (lives_first (hw k) (hx k) (r k)).tame)).congr fun i => by
      rw [mul_assoc, mul_prod_erase univ (fun k => first (r k) (w k i) (x k i) (E k i)) (mem_univ k)]) univ
  replace inf (i p) : μ i p = min (Γ i p) (least (E · i) p) := eq_of_forall_le_iff (by simp [inf, le_least])
  have low (i p k) : least (E · i) p ≤ E k i p := le_least.1 le_rfl k
  obtain ⟨u, hu, top⟩ : ∃ u, 𝒯.Slim u ∧ ∀ i p, u i p = max (μ i p - 2 * Z i p) 0 := ⟨_, by tame, fun _ _ => rfl⟩
  obtain ⟨M, hM, most⟩ : ∃ M, 𝒯.Slim M ∧ ∀ i p, M i p = min (U i p) (least (E · i) p) := ⟨_, hU.min (slim_least_of_forall hE), fun _ _ => rfl⟩
  replace eq (i p o) := And.intro (eq i p o) (And.intro (inf i p) (And.intro (top i p) (most i p)))
  have deep (i p) (o : p ∈ 𝒯.good i) (z : u i p ≠ 0) : 2 * min (ϑ i p) (M i p) = Z i p ∧ 2 * ϑ i p = Z i p ∧ u i p + 2 * Z i p ≤ least (E · i) p := by
    obtain ⟨⟨⟨a, b, c⟩, d, e⟩, -⟩ := eq i p o
    have pos := not_le.1 (mt ((top i p).trans <| max_eq_right ·) z)
    obtain ⟨x, y⟩ := le_min_iff.1 (inf i p).le
    have := (le_max_iff.1 (x.trans_eq b)).resolve_right (by linarith)
    rw [min_eq_left (le_max_of_le_left (by linarith))] at c
    rw [most, min_eq_left (le_min (by linarith) (by linarith)), top, max_eq_left pos.le]
    exact ⟨c, c, by linarith⟩
  have h₁ := hϑ.min hM
  have du := IsTest.dv hϑ hu.1
  have two : σ.Eqv (fun i p => 2 * ϑ i p) (fun i => dv (μ i)) fun i => dv (u i) := ⟨.dv hϑ hμ.1, du, fun y => by
    simpa only [divisor_sub₂] using ((hW.const_mul (.const 2)).of_le (hμ.1.sub hu.1) fun i p o => by
      have := eq i p o.1; have z := hμ.3 i p o.1; clear * - this z; grind).kills hW y fun i p o k => by have := eq i p o.1; have z := hμ.3 i p o.1; clear * - this z k; grind⟩
  have three := ((one.trans (hW.eqv one.2 (two.1.mul all) (null.congr fun i => by simp only [σ, IsFibre.site]; ring))).trans (two.mul (hW.refl all))).mul (hW.refl rest)
  obtain ⟨t, v⟩ := hW.exists_val three.1
  have same {ϑ} {X X' : ι → Loc P} (s : 𝒯.IsTest ϑ X) (k : ∀ i, Step (X' i)) (e : ∀ i, ∀ p ∈ 𝒯.good i, ∀ s : NNReal, s < ϑ i p → X i p s = X' i p s) : 𝒯.Null fun i => cut (ϑ i) * (X i - X' i) :=
    .of_zero (fun i => .mul (.cut _) ((s.step i).sub (k i))) fun i p o s => by by_cases l : s < ϑ i p; simp [e i p o s l]; simp [cut_apply, l]
  refine ⟨t, (v.num hW.1 (Below.refl.const_mul (.const 2)) fun _ _ _ => rfl).imp fun _ => .imp_left fun h => ?_, ?_⟩
  · have s (i) : Step (dv (Γ i) * (cut (U i) * lab (a i) * ((∏ k, test (r k) (w k i) (x k i) (E k i)) * ∏ k, X k i))) :=
      .mul (.dv _) (.mul (ha.tame.step i) (.mul (.prod fun k _ => (left k).step i) (.prod fun k _ => (right k).step i)))
    refine h.null hϑ (same (v.2.mul σ.test) s fun i p o s l => ?_) (Below.refl.const_mul (.const 2)) s
    simp only [σ, IsFibre.site, Pi.mul_apply, Pi.one_apply, cut_apply, l.trans_le (under i p o).2, ↓reduceIte]; ring
  have leE (k i p) (_ : p ∈ 𝒯.good i) : M i p ≤ E k i p := (most i p).trans_le (min_le_of_right_le (low i p k))
  have labA := lower_test ha hM fun i p _ => (most i p).trans_le (min_le_left ..)
  have labB := Label.mul labA (.prod (s := univ) hM fun k _ => lower_test ((hw k).mul (hθ k)) hM (leE k))
  have labW : 𝒯.Label _ _ := lower_test (Label.mul labA (.prod (s := univ) hM fun k _ => lower_test (hw k) hM (leE k))) h₁ fun _ _ _ => min_le_right ..
  let σ₁ := (f.site h₁ fun i p o => min_le_of_left_le (under i p o).1).mul labW (lives_label labW)
  have poly {ϑ} (s : 𝒯.Slim ϑ) (k) : 𝒯.IsTest ϑ fun i => (dv (x k i) * (dv (x k i) - dv (E k i))) ^ (r k - 1) := ((IsTest.dv s (hx k)).mul (.sub (.dv s (hx k)) (.dv s (hE k).1))).pow _
  have polys {ϑ} (s : 𝒯.Slim ϑ) := IsTest.prod (s := univ) s fun k _ => poly s k
  have four := (double σ₁).prod_beside (.dv h₁ hu.1)
    (fun k => (test_theta (.dv h₁ (hx k)) (.sub (.dv h₁ (hx k)) (.dv h₁ (hE k).1)) _).mul (lower_test (right k) h₁ fun _ _ _ => min_le_left ..))
    (fun k => (lower_test (hθ k) h₁ fun i p o => min_le_of_right_le (leE k i p o)).mul (poly h₁ k))
    (fun k => cross k σ₁ (double _) hu (fun i p o => ⟨min_le_left .., min_le_of_right_le (leE k i p o)⟩) fun i p o =>
      ⟨left_ne_zero_of_mul o.2, prod_ne_zero_iff.1 (right_ne_zero_of_mul o.2) k (mem_univ k), fun z => (deep i p o.1.1 z.ne').imp_right (·.2.trans (low i p k))⟩) univ
  have below := Below.const_mul (Below.refl (𝒯 := 𝒯) (u := fun i p => min (ϑ i p) (M i p))) (.const 2)
  have abs (i p o) := (abs_of_nonneg (h₁.3 i p o)).trans_le (min_le_left ..)
  replace v := ((three.mp v).move (W' := fun i p => 2 * min (ϑ i p) (M i p)) (.const_mul ⟨h₁.1, .of_le fun i p o => abs i p o.1⟩ (.const 2)) (((f.dv hu.1).mul_right (all.mul rest).tame).congr fun _ => by ring)
    fun i p o z => (deep i p o.1 z).1.trans (deep i p o.1 z).2.1.symm).num (double σ₁).1 ((Below.refl.of_le abs).const_mul (.const 2)) fun _ _ _ => rfl
  replace v := v.null (four.1.mul σ₁.test) below <| .congr (same (four.1.mul σ₁.test) (three.2.mul σ.test).step fun i p o s l => by
    have e (k) : cut (E k i) p s = 1 := ite_eq_left (l.trans_le (min_le_of_right_le (leE k i p o)))
    simp only [σ, σ₁, Site.mul, IsFibre.site, first, label_mul₃, label_prod, Pi.mul_apply, Pi.one_apply, Finset.prod_apply, e, one_mul, prod_mul_distrib, prod_const_one]; ring).neg fun _ => by ring
  replace v := ((four.mp ((double σ₁).val four.1 (double σ₁).1 below (fun _ _ _ => rfl) v)).num (double σ₁).1 below fun _ _ _ => rfl)
  have uM (i p) (o : p ∈ 𝒯.good i) : u i p ≤ M i p := by have := eq i p o; have z := hM.3 i p o; clear * - this z; grind
  have good := good_label labB hu uM
  replace v := v.null (.mul (.divisorCondition h₁ good) (polys h₁)) below (((lower_null (exchange_label labB hu uM) h₁ fun _ _ _ => min_le_right ..).mul (polys h₁).tame).congr fun i => by
    rw [mul_mul_mul_comm, cut_mul_self]; simp only [σ₁, Site.mul, IsFibre.site, prod_mul_distrib, label_mul₃, label_prod]; ring)
  let σ₂ := f.site hZ fun _ _ _ => le_rfl
  have z : σ₂.Small Z := ⟨hZ.1, .refl hZ⟩
  replace abs (i p o) := (abs i p o).trans (under i p o).1
  have s : σ₂.Small _ := .const_mul ⟨h₁.1, .of_le fun i p o => abs i p o.1⟩ (.const 2)
  replace v := (s.val (.mul (.divisorCondition hZ good) (polys hZ)) s.1 ((Below.refl.of_le abs).const_mul (.const 2)) (fun _ _ _ => rfl) (v.congr fun _ => (mul_one _).symm)).move z
    (((Lives.divisorCondition good (((f.vertical good.re).abs.add (f.vertical good.im).abs).of_le fun _ _ _ => (abs_norm _).trans_le (Complex.norm_le_abs_re_add_abs_im _))).mul_right
      (polys hZ).tame).congr fun _ => mul_left_comm ..) fun i p o k => (deep i p o.1 (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul k))).1.symm
  replace v := v.add (z.kills_label (polys hZ) labB (hM.sub hu uM) (fun i p o => sub_le_self _ (hu.3 i p o)) (b.add (.const 2)) fun i p o _ =>
    ⟨rfl, by have := eq i p o.1; rw [add_mul]; clear * - this; grind⟩)
  simp only [add_zero] at v
  obtain ⟨y, h, near⟩ := v.num hZ.1 .refl fun _ _ _ => rfl
  refine ⟨y, h.null hZ ?_ .refl fun i => .mul (.divisorCondition _) ((polys hZ).step i), near⟩
  refine ((Null.divisorCondition (w := fun i p => a i p * (∏ k, w k i p * θ k i p) * M i p - a i p * (∏ k, w k i p * θ k i p) * least (E · i) p)
    (.of_eq_zero fun i p o => ?_)).mul (polys hZ).tame).congr fun i => by simp only [σ₂, IsFibre.site, Complex.ofReal_sub, mul_sub (a _ _ * _), complexDivisor_sub]; ring
  obtain ⟨k⟩ := ‹Nonempty I›
  by_cases z : w k i p = 0
  · rw [prod_eq_zero (mem_univ k) (by simp [z])]; simp
  rw [most, min_eq_right ((low i p k).trans (le k i p o z)), sub_self]

end GaussianTensorProducts.Cross
