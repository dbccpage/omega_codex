import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.FirstBlock
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Limits

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity Filter Topology Real
open Newton (invertibles)
open Capelli (Mat Weights leftFunDerivation envelope isOpen_det)
open Thom (Bdd)
open Matrix (of)
open Mean (stretch)
open Complex (I)

variable {k K : ℕ} {σ a : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {h : Mat 2} {τ : ℂ} {D E : Module.End ℂ (Weights (k + 2))} {v : Weights (k + 2)} {c : Weights 2}

theorem stretch_eq : stretch (k := k) (2 * π * I) = scalar (.mk0 _ (Complex.exp_ne_zero (-(2 * π * I / (k + 2))))) := LinearMap.ext fun u => Weights.ext fun g _ => by
  rw [Mean.stretch_apply, scalar_apply]; congr 1; ext i j
  by_cases h : i = 0 <;> simp [Mean.first, h, mul_sub, Complex.exp_sub, Complex.exp_neg, div_eq_mul_inv]

theorem centre_le : centre k ≤ finiteOrder σ μ := Algebra.adjoin_le <| by
  rintro _ (rfl | ⟨e, rfl | rfl⟩); exacts [translate_mem _, rightAlg_le (levi_le (levi_mem e).1), rightAlg_le (levi_le (levi_mem e).2)]

theorem commute_centre (m : D ∈ centre k) (z : ∀ z, Commute (scalar z) E) (b : ∀ e, Commute (tr e) E ∧ Commute (block (rightF e) 0) E) (u) : E (D u) = D (E u) :=
  LinearMap.congr_fun (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := E) m (by
    rintro _ (rfl | ⟨e, rfl | rfl⟩); exacts [stretch_eq ▸ (z _).symm, (b e).1.symm, (b e).2.symm])).eq u

theorem centre_envelope (m : D ∈ centre k) (mem : E ∈ envelope _) (u) : E (D u) = D (E u) :=
  commute_centre m (scalar_envelope · mem) (fun _ => commute_block fun _ _ => (commute_rightF mem ..).symm) u

theorem centre_levi (m : D ∈ centre k) (mem : E ∈ levi k) (u) : E (D u) = D (E u) := by
  have this (e e' a b) : Commute (tr (k := k) e) (rightF e' (top a) (top b)) ∧ Commute (block (k := k) (rightF e) 0) (rightF e' (top a) (top b)) := by
    obtain rfl | ne := eq_or_ne e e'; exacts [(block_rules (isGL_rightF e) a).1 b, commute_block (rightF_mixed ne · · _ _)]
  refine commute_centre m (fun _ => commute_rightAlg (translate_rightF _) (levi_le mem)) (fun e => ?_) u
  constructor <;> apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute mem <;> rintro _ ⟨e', a, b, rfl⟩; exacts [(this ..).1, (this ..).2]

variable (σ μ) in
def coefs : Filter (Weights (k + 2)) where
  sets := {S | ∃ N, ∀ u, (IsCoef σ μ N fun _ : Unit => u) → u ∈ S}
  univ_sets := ⟨0, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨N, h⟩ l => ⟨N, fun u c => l (h u c)⟩
  inter_sets := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, fun u c => ⟨a u (c.mono (by simp)), b u (c.mono (by simp))⟩⟩

theorem tendsto_coefs (m : E ∈ finiteOrder σ μ) : Tendsto E (coefs σ μ) (coefs σ μ) := fun _ ⟨N, h⟩ => (m N).imp fun _ m _ c => h _ (m c)

theorem exists_fits {S} (c : IsCompact S) (sub : S ⊆ invertibles 2) : ∃ M ≥ 1, ∀ h ∈ S, ∀ s : ℂ, 0 ≤ s.re → Fits M h 0 s := by
  have pos h (m : h ∈ S) : 0 < ‖h‖ := norm_pos_iff.2 (by rintro rfl; simpa [invertibles] using sub m)
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (exists_subset_slab_of_isCompact c sub) (c.exists_bound_of_continuousOn (continuousOn_id.prodMk (continuous_norm.continuousOn.inv₀ (pos · · |>.ne'))))
  obtain ⟨M, one, x, y⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop A).and (eventually_ge_atTop B))).exists
  refine ⟨M, one, fun h m s p => ?_⟩
  have := (b h m).trans y
  simp [inv_le_iff_one_le_mul₀ (pos h m)] at this
  exact ⟨⟨sub m, (a m).2.1.trans x, (a m).2.2.trans x⟩, by simpa using this.1, by simpa using this.2, p⟩

theorem Tiny.eventually (t : Tiny σ μ K D) : ∀ᶠ u in coefs σ μ, ∀ h ∈ invertibles 2, ∃ C, ∀ s : ℂ, 0 ≤ s.re → ‖D u (pt h s)‖ ≤ C * exp ((4 * σ - 2 * k - K) * s.re) :=
  t.imp fun _ t _ c h m => let ⟨M, one, f⟩ := exists_fits isCompact_singleton (Set.singleton_subset_iff.2 m)
    (t c 1 (one_mem _) M one).imp fun _ l s p => by simpa using l.2 () _ _ _ (f h rfl s p)

theorem tendsto_scaled (neg : τ.re + a < 0) {f : ℕ → ℂ} {C} (le : ∀ j, ‖f j‖ ≤ C * exp (a * j)) : Tendsto (fun j : ℕ => (τ * j).exp * f j) atTop (𝓝 0) :=
  squeeze_zero_norm (fun j => by grw [norm_mul, le]; simp [Complex.norm_exp, add_mul, exp_add, mul_left_comm])
    (mul_zero C ▸ (tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg neg)).const_mul C)

def Leads (τ : ℂ) (a : ℝ) (v : Weights (k + 2)) (c : Weights 2) : Prop :=
  Bdd (invertibles 2) (fun j : ℕ => exp ((τ.re + a) * j)) fun j => ⇑((τ * j).exp • res j v - c)

namespace Leads
variable (l : Leads τ a v c)
include l

theorem tendsto (neg : τ.re + a < 0) (m : h ∈ invertibles 2) : Tendsto (fun j : ℕ => (τ * j).exp * v (pt h j)) atTop (𝓝 (c h)) := by
  obtain ⟨C, -, le⟩ := Bdd.le l m
  simp only [abs_exp] at le
  simpa [tendsto_sub_nhds_zero_iff] using tendsto_scaled (τ := 0) (by simpa using neg) le

theorem left {B} (m : B ∈ envelope 2) (e : ∀ s u, B (res s u) = res s (E u)) : Leads τ a (E v) (B c) := by simpa only [map_sub, map_smul, e] using! bdd_envelope l m

theorem right (e i j) : Leads τ a ((rightF e (top i) (top j) - (if i = j then 2⁻¹ else 0 : ℂ) • tr e : Module.End ℂ (Weights (k + 2))) v) (rightF e i j c) := by
  have turn {w} {u : ℕ → Weights 2} (b : Bdd (invertibles 2) w (u ·)) : Bdd (invertibles 2) w fun i => Tempered.flip (u i) :=
    b.pull (Φ := fun (g : Mat 2) a b => g b a) isOpen_det (fun _ _ => by fun_prop) fun g m => (Matrix.det_transpose (of g)).trans_ne m
  have eq f : Tempered.flip (leftFunDerivation e i j (Tempered.flip f)) = _ := LinearMap.congr_fun (flipped_leftF (n := 2) e i j) f
  have := turn (bdd_envelope (turn l) (leftF_mem_envelope e i j))
  simp only [eq] at this
  simpa only [map_sub, map_smul, rightF_res] using! this

end Leads

section
variable (neg : τ.re + (4 * σ - 2 * k - K) < 0) (t : Tiny σ μ K ((tr false + tr true - algebraMap ℂ _ τ) * D))
include neg t

theorem Tiny.cauchy : ∃ N, ∀ ⦃κ : Type⦄ ⦃u : κ → _⦄, IsCoef σ μ N u → ∀ E ∈ envelope (k + 2), ∀ M ≥ 1, ∃ C ≥ 0, ∀ i h x s, Fits M h x s → ∀ l ≥ (0 : ℝ),
    ‖(τ * l).exp * E (D (u i)) (pt h (s + l)) - E (D (u i)) (pt h s)‖ ≤ C * exp ((4 * σ - 2 * k - K) * s.re + (K - 2) * x) := by
  refine t.imp fun N t _ u c E m M one => ?_
  obtain ⟨C, p, le⟩ := t c E m M one
  generalize 4 * σ - 2 * k - K = a at neg le
  refine ⟨C / -(τ.re + a), div_nonneg p (by linarith), fun i h x s f l pos => ?_⟩
  have comm e := centre_envelope (D := tr e) (Algebra.subset_adjoin (.inr ⟨e, .inl rfl⟩)) m
  have ne := neg.ne
  have := flow_sub_le (c := -τ) (g := fun l => -E (((tr false + tr true - algebraMap ℂ _ τ) * D : Module.End ℂ (Weights (k + 2))) (u i)) (pt h (s + l)))
    (fun l => ((has_pt f.det.1 (E (D (u i)))).line s 1 l).congr_deriv (by simp [comm]; ring))
    (fun l => ((hasDerivAt_id l).const_mul (τ.re + a)).exp.const_mul (-(C / -(τ.re + a) * exp (a * s.re + (K - 2) * x)))) pos fun l m => by
      grw [norm_neg, le i h x _ ⟨f.1, f.2, f.3, f.4.trans (by simpa using m.1)⟩]
      apply le_of_eq; simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, neg_neg, id, add_mul, mul_add a, exp_add]; field_simp
  refine le_of_eq_of_le (by simp) (this.trans ?_)
  have := neg_pos.2 neg
  simp only [id, mul_zero, exp_zero, mul_one, neg_mul, neg_sub_neg]; exact sub_le_self _ (by positivity)

theorem Tiny.exists_leads : ∀ᶠ u in coefs σ μ, ∃ c, Leads τ (4 * σ - 2 * k - K) (D u) c := (t.cauchy neg).imp fun N cauchy u c => by
  clear t; generalize 4 * σ - 2 * k - K = a at *
  let F (j : ℕ) := (τ * j).exp • res j (D u)
  have steps : Bdd (invertibles 2) (fun j : ℕ => exp ((τ.re + a) * j)) fun j => ⇑(F (j + 1) - F j) := bdd_of_envelope fun B m S compact sub => by
    obtain ⟨⟨E, m, e⟩, M, one, fits⟩ := And.intro (lifts_envelope (k := k) m) (exists_fits compact sub)
    refine (cauchy c E m M one).imp fun C => .imp_right fun le j h m => ?_
    convert norm_mul_le_of_le (le_refl ‖(τ * j).exp‖) (le () _ _ _ (fits h m j (by simp)) 1 zero_le_one) using 1
    · congr 1; simp [F, e, mul_add, Complex.exp_add]; ring
    · simp [Complex.norm_exp, add_mul, exp_add, mul_left_comm]
  have sum : Summable fun j : ℕ => exp ((τ.re + a) * j) := by simpa [mul_comm] using summable_exp_nat_mul_iff.2 neg
  replace steps := steps.index (w' := fun p : ℕ × ℕ => exp ((τ.re + a) * p.1) * exp ((τ.re + a) * p.2)) (fun p => p.2 + p.1) 1 (by simp [mul_add, ← exp_add, add_comm])
  have tail := steps.tsum (w := fun j : ℕ => exp ((τ.re + a) * j)) sum
  refine ⟨F 0 + .of _ (tail.base.smooth 0), tail.neg.congr fun j h m => ?_⟩
  rw [Weights.sub_apply, Weights.add_apply, show Weights.of _ (tail.base.smooth 0) h = _ from Weights.of_apply m,
    ← (steps.summable (w := fun j : ℕ => exp ((τ.re + a) * j)) sum 0 m).sum_add_tsum_nat_add j]
  simp only [Weights.sub_apply, add_zero, Finset.sum_range_sub (F · h)]; ring

theorem Tiny.decays (o : 0 ≤ σ) (m : D ∈ centre k) (N) :
    ∀ᶠ u in coefs σ μ, ∀ c, Leads τ (4 * σ - 2 * k - K) (D u) c → Decays (τ.re / 2 + 2 * σ - k - 1) N fun _ : Unit => c := by
  induction N with
  | succ N ih =>
    choose E mem eq using fun e a b => lifts_envelope (k := k) (leftF_mem_envelope e a b)
    have inside e a b (z : ℂ) : rightF e (top a) (top b) - z • tr e ∈ levi k := sub_mem (Algebra.subset_adjoin ⟨e, a, b, rfl⟩) (Subalgebra.smul_mem _ (levi_mem e).1 _)
    filter_upwards [ih, eventually_all.2 fun e => eventually_all.2 fun a => eventually_all.2 fun b => ((tendsto_coefs (envelope_le (mem e a b))).eventually ih).and
      ((tendsto_coefs (rightAlg_le (levi_le (inside e a b (if a = b then 2⁻¹ else 0))))).eventually ih)] with u x y c l
    exact ⟨x c l, fun e a b => ⟨(y e a b).1 _ (centre_envelope m (mem e a b) u ▸ l.left (leftF_mem_envelope e a b) (eq e a b)), (y e a b).2 _ (by
      rw [← centre_levi m (inside _ _ _ _)]; exact l.right e a b)⟩⟩
  | zero =>
    obtain ⟨⟨i, cauchy⟩, j, start⟩ := And.intro (t.cauchy neg) ((Null.base (μ := μ) (centre_le m)).tiny o)
    refine ⟨i + j, fun u coef c l => ?_⟩
    obtain ⟨⟨A, pA, a⟩, B, pB, b⟩ := And.intro (cauchy (coef.mono (by simp)) 1 (one_mem _) 3 (by simp)) (start (coef.mono (by simp)) 1 (one_mem _) 3 (by simp))
    refine ⟨B + A, by positivity, fun _ g det => ?_⟩
    obtain ⟨x, e⟩ : ∃ x, exp x = 1 + ‖g‖ := ⟨_, exp_log (by positivity)⟩
    have big : 1 ≤ 2 * ‖g‖ ^ 2 := by simpa [det] using Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (A := of g) (entry_le g)
    have fits : Fits 3 g x x := ⟨by simp [boundedDeterminantSet, invertibles, det], by linarith [norm_nonneg g], by nlinarith [norm_nonneg g], le_rfl⟩
    refine le_of_tendsto (l.tendsto neg fits.det.1).norm ((tendsto_natCast_atTop_atTop.eventually_ge_atTop x).mono fun j le => ?_)
    convert norm_mul_le_of_le (le_refl ‖(τ * x).exp‖) (norm_add_le_of_le (b () _ _ _ fits) (a () _ _ _ fits _ (sub_nonneg.2 le))) using 1
    · congr 1; simp [← mul_assoc, ← Complex.exp_add, ← mul_add]
    · simp only [← e, ← exp_mul, Complex.norm_exp, add_mul B, mul_add (exp _), mul_left_comm (exp _), ← exp_add]; congr 3 <;> simp <;> ring

theorem Tiny.of_leads (m : D ∈ centre k) (mem : h ∈ invertibles 2) (zero : ∀ᶠ u in coefs σ μ, ∀ c, Leads τ (4 * σ - 2 * k - K) (D u) c → c h = 0) : Tiny σ μ K D := by
  obtain ⟨⟨N, cauchy⟩, N', zero⟩ := And.intro (t.cauchy neg) (zero.and (t.exists_leads neg))
  refine ⟨N + N', fun _ u coef E env M one => (cauchy (coef.mono (by simp)) E env M one).imp fun C => .imp_right fun le i g x s fits => ?_⟩
  obtain ⟨γ, move⟩ : ∃ γ : GL (Fin (k + 2)) ℂ, γ.1 * of (pt h 0) = of (pt g s) :=
    ⟨_, congrArg Units.val (inv_mul_cancel_right (Matrix.GeneralLinearGroup.mkOfDetNeZero _ (pt_mem fits.det.1 s)) (.mkOfDetNeZero _ (pt_mem mem 0)))⟩
  obtain ⟨zero, c, l⟩ := zero _ ((((coef.mono (by simp)).left env).comp fun _ : Unit => i).translate (t := fun _ => γ) isCompact_singleton
    (Set.singleton_subset_iff.2 γ.det_ne_zero) fun _ => rfl)
  have same (l : ℂ) : of.symm (γ.1 * of (pt h l)) = pt g (s + l) := by
    ext a b; rw [pt_add, ← show _ = pt g s a b from congr($move a b)]
    simp only [Matrix.of_symm_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, mul_assoc, ← pt_add, zero_add]
  have lim := l.tendsto neg mem
  simp only [zero c l, ← commute_centre m (scalar_translate · γ 1) fun _ => commute_block fun _ _ => (translate_rightF ..).symm, ← centre_envelope m env, translate_apply,
    Units.val_one, mul_one, same] at lim
  simpa using le_of_tendsto' (lim.sub_const _).norm fun j => le i g x s fits j j.cast_nonneg

end

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))} {t d : Bool → A} {z : A} {χ : A →ₐ[ℂ] ℂ}

theorem ActsAsBlockOperators.isType (names : ActsAsBlockOperators ρ t d z) (neg : τ.re + (4 * σ - 2 * k - K) < 0) (eigen : ∀ a, Tiny σ μ K ((ρ a - algebraMap ℂ _ (χ a)) * D)) :
    ∀ᶠ u in coefs σ μ, ∀ c, Leads τ (4 * σ - 2 * k - K) (D u) c →
      IsType (fun e => χ (d e) - 4⁻¹ * χ (t e) ^ 2 + 2⁻¹ * χ (t e)) (χ z * (I * (χ (t true) - χ (t false)) * π).exp) c := by
  filter_upwards [(eigen z).eventually, eventually_all.2 fun e => (eigen (t e)).eventually,
    eventually_all.2 fun e => (eigen (d e - (4⁻¹ : ℂ) • t e ^ 2 + (2⁻¹ : ℂ) • t e)).eventually] with u unit trace casimir c l
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply, Weights.sub_apply, Weights.smul_apply] at unit trace casimir
  generalize D u = v at unit trace casimir l
  refine ⟨fun e => Weights.ext fun h m => ?_, Weights.ext fun h m => ?_⟩
  · obtain ⟨C, le⟩ := casimir e h m
    have := (((((l.right e 1 1).right e 0 0).tendsto neg m).sub ((l.right e 0 0).tendsto neg m)).sub (((l.right e 1 0).right e 0 1).tendsto neg m)).sub
      (tendsto_scaled neg fun j => le j (by simp))
    refine .trans (by simp [block]) (tendsto_nhds_unique (this.congr fun j => ?_) ((l.tendsto neg m).const_mul _))
    have comm := congrArg (· v) (isGL_rightF (n := k + 2) e 1 1 0 0)
    simp [sub_eq_zero] at comm
    simp [names.trace, names.det, block, tr, top, sq, comm]; ring
  choose C le using (trace · h m)
  obtain ⟨B, unit⟩ := unit h m
  have turn (j : ℕ) := (flow_period (w := (C true + C false) * exp ((4 * σ - 2 * k - K) * j)) (c := I * (χ (t true) - χ (t false)))
    (g := fun x => I * ((ρ (t true) v (pt h (j + x * I)) - χ (t true) * v (pt h (j + x * I))) - (ρ (t false) v (pt h (j + x * I)) - χ (t false) * v (pt h (j + x * I)))))
    (fun x => ((has_pt m v).line j I x).congr_deriv (by simp [names.trace]; ring)) pi_pos.le fun x _ => by
      grw [norm_mul, norm_sub_le, le _ _ (by simp), le _ _ (by simp)]; simp [add_mul]).trans_eq (mul_assoc ..).symm
  have := (((l.tendsto neg m).const_mul (χ z * (I * (χ (t true) - χ (t false)) * π).exp)).add ((tendsto_scaled neg turn).const_mul (χ z))).add
    (tendsto_scaled (C := B) neg fun j => (unit (j + π * I) (by simp)).trans_eq (by simp))
  rw [mul_zero, add_zero, add_zero] at this
  rw [scalar_apply, Units.val_neg, Units.val_one, neg_one_smul]
  refine tendsto_nhds_unique (l.tendsto neg (h := -h) (by simpa [invertibles, Matrix.det_fin_two] using m)) (this.congr fun j => ?_)
  rw [show ρ z v (pt h (j + π * I)) = v (pt (-h) j) by
    rw [names.unit, stretch_eq, scalar_apply]; congr 1; ext a b
    simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0, pt, ← mul_assoc, ← Complex.exp_add]; congr 2
    · ring
    · ext; simp [Complex.exp_add, Complex.exp_neg]]
  simp; ring

end FormsAsCovers.Summit.Tempered.Coef
