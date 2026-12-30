import Gln.GaussianModel.RationalPoints.TestFunctions.Taylor
import Gln.GaussianModel.RationalPoints.TestFunctions.DivisorLifts

noncomputable section
namespace GaussianFoundations.Zeros.Spectrum
open Filter Topology MeasureTheory Set Points Tests
open scoped Matrix.Norms.Frobenius
variable {Z : Flow} {S : Spectrum Z} {α : Type*} {l : Filter α} {f g : Z → ℝ} {F : α → Z → ℝ} {a a' b ε : ℝ}

def Touches (S : Spectrum Z) (g : Z → ℝ) (a : ℝ) : Prop :=
  ∃ P, S.Principal P ∧ ∀ z, |P z| ≤ a * decay z ∧ (|Z.pos z| ≤ 1 → |P z - g z| ≤ a * size z ^ 2)

namespace Touches

theorem mono (h : S.Touches f a) (l : a ≤ b) : S.Touches f b :=
  let ⟨P, p, h⟩ := h; ⟨P, p, fun z => by have := decay_pos z; exact ⟨by grw [← l, (h z).1], fun s => by grw [← l, (h z).2 s]⟩⟩

theorem of_le (p : 0 ≤ a) (h : ∀ z, |Z.pos z| ≤ 1 → |f z| ≤ a * size z ^ 2) : S.Touches f a :=
  ⟨0, .zero, fun z => by simpa using And.intro (mul_nonneg p (decay_pos z).le) (h z)⟩

protected theorem add (h : S.Touches f a) (k : S.Touches g b) : S.Touches (f + g) (a + b) :=
  let ⟨P, p, h⟩ := h; let ⟨Q, q, k⟩ := k
  ⟨_, p.add q, fun z => ⟨by grw [Pi.add_apply, abs_add_le, (h z).1, (k z).1, add_mul], fun s => by
    grw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, abs_add_le, (h z).2 s, (k z).2 s, add_mul]⟩⟩

protected theorem smul (h : S.Touches f a) (c : ℝ) : S.Touches (c • f) (|c| * a) :=
  let ⟨P, p, h⟩ := h; ⟨_, p.smul c, fun z => by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]; exact ⟨by grw [(h z).1], fun s => by grw [(h z).2 s]⟩⟩

protected theorem sum {s : Finset α} {a : α → ℝ} (h : ∀ i, S.Touches (F i) (a i)) : S.Touches (∑ i ∈ s, F i) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => exact .of_le le_rfl (by simp)
  | cons i s n ih => simpa only [Finset.sum_cons] using (h i).add ih

end Touches

variable [S.Growth]

theorem exists_principal_near (h : Test g) (k : HasCompactSupport g) (r : ℝ) (pos : 0 < ε) :
    ∃ P d, S.Principal P ∧ Below 2 d (ε • decay) ∧ ∀ z, Z.pos z ≤ r → P z = g z + d z := by
  obtain ⟨f, t, b⟩ := exists_finTest_below (S := S) (Growth.lie S) h k 2 pos
  obtain ⟨ψ, d, e, -, v⟩ := exists_divisor_high (S.classOf f) r one_pos
  exact ⟨f - ψ, _, (t.sub d.fin).principal (by simp [classOf_sub t d.fin, e]), b, fun z l => by simp [v z l]⟩

theorem exists_touches_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : Z → E} (k : Coords e)
    (test : ∀ ℓ : E →ₗ[ℝ] ℝ, Test (cutoff 0 * fun z => ℓ (e z))) :
    ∃ C > 0, ∀ {g v : Z → ℝ}, Below 2 g v → S.Touches g (C * v 1) := by
  obtain ⟨C, taylor⟩ := k.taylor
  let J : ℝ × (E →L[ℝ] ℝ) →ₗ[ℝ] Z → ℝ := ⟨⟨fun p z => p.1 + p.2 (e z), fun _ _ => by ext; simp; ring⟩, fun _ _ => by ext; simp [mul_add]⟩
  have jet {g v : Z → ℝ} (b : Below 2 g v) (p : 0 < v 1) : ∃ j, ‖j‖ ≤ 2 * v 1 ∧ S.Touches (g - J j) (|C| * v 1) :=
    let ⟨ℓ, n, h⟩ := taylor b p le_rfl
    ⟨(g 1, ℓ), max_le ((b.le 1).trans (by linarith)) n, .of_le (by positivity) fun z s => by grw [← le_abs_self C, ← h z s, sub_sub]; rfl⟩
  let V : Submodule ℝ (ℝ × (E →L[ℝ] ℝ)) :=
    { carrier := {j | ∃ a, S.Touches (J j) a}
      zero_mem' := ⟨0, .of_le le_rfl (by simp)⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, J.map_add .. ▸ a.add b⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, J.map_smul .. ▸ a.smul c⟩ }
  have all (j) : j ∈ V := V.closed_of_finiteDimensional.closure_subset <| Metric.mem_closure_iff.2 fun ε pos => by
    obtain ⟨P, d, p, b, eq⟩ := exists_principal_near (S := S) (g := cutoff 0 * J j) (ε := ε / 4)
      (by convert ((smooth_cutoff 0).test.smul j.1).add (test j.2); ext; simp [J]; ring) (flowTestFunctions.compact (cutoff_mem 0)).mul_right 1 (by positivity)
    obtain ⟨i, n, t⟩ := jet b (by simpa)
    obtain ⟨A, a0, a⟩ := p.test.rough.le
    have : S.Touches (J j + d) A := ⟨P, p, fun z => ⟨a z, fun s => by
      simp [eq z (le_of_abs_le s), cutoff_eq_one (n := 0) (z := z) (by simpa)]; positivity⟩⟩
    exact ⟨j + i, ⟨_, (show J j + d + (-1 : ℝ) • (d - J i) = J (j + i) by simp) ▸ this.add (t.smul (-1))⟩, by simp at n ⊢; linarith⟩
  let B := Module.finBasis ℝ (ℝ × (E →L[ℝ] ℝ))
  choose A a using fun i => all (B i)
  refine ⟨|C| + ∑ i, ‖(B.coord i).toContinuousLinearMap‖ * 2 * |A i| + 1, by positivity, fun {g v} b => ?_⟩
  obtain p | p := (b.nonneg 1).eq_or_lt
  · have : g 1 = 0 := by simpa [← p] using b.le 1
    exact .of_le (by simp [← p]) fun z s => by simpa [← p, Tests.diff, this] using (b.2 z s).le 1
  obtain ⟨j, n, t⟩ := jet b p
  have := t.add (.sum (s := .univ) fun i => ((a i).mono (le_abs_self _)).smul (B.repr j i))
  simp only [← J.map_smul, ← map_sum J, B.sum_repr, sub_add_cancel] at this
  refine this.mono ?_
  rw [add_mul, add_mul, Finset.sum_mul]
  refine le_add_of_le_of_nonneg (add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _) (by linarith)
  exact (mul_le_mul_of_nonneg_right ((B.coord i).toContinuousLinearMap.le_opNorm_of_le n) (abs_nonneg _)).trans_eq (by ring)

theorem exists_touches (S : Spectrum Z) [S.Growth] : ∃ C > 0, ∀ {g v : Z → ℝ}, Below 2 g v → S.Touches g (C * v 1) := by
  refine exists_touches_aux (e := emb) ⟨⟨one_pos, fun _ => by simpa using norm_emb_le _, fun _ _ => by simpa using norm_emb_mul _ _⟩, size_inv_mul_le⟩ fun ℓ => ?_
  let c : Matrix (faithful Z).ι (faithful Z).ι ℂ →ₗ[ℂ] ℂ := Module.Dual.extendRCLike (ℓ ∘ₗ .inr ..)
  have re (M) : (c M).re = ℓ (0, M) := Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) ..
  have m : (fun z => c ((faithful Z).hom z)) ∈ polys Z := by
    convert sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => SMulMemClass.smul_mem (c (.single i j 1)) ((faithful Z).entry_mem i j) with z
    conv_lhs => rw [Matrix.matrix_eq_sum_single ((faithful Z).hom z)]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (c _)]
    congr! 2; rw [← smul_eq_mul, ← map_smul]; simp
  convert Test.of_mem (Growth.lie S) (add_mem (flowTestFunctions.smooth_mul (cutoff_mem 0) (φ := fun x => x * ℓ (1, 0) - ℓ (0, 1)) (by fun_prop)) (flowTestFunctions.poly_mul (cutoff_mem 0) m))
  ext z
  rw [Pi.mul_apply, show emb z = Z.pos z • (1, 0) - (0, 1) + (0, (faithful Z).hom z) by simp [emb, neg_add_eq_sub], map_add, map_sub, map_smul]
  simp [re]; ring

theorem exists_principal_well (S : Spectrum Z) [S.Growth] :
    ∃ R, S.Principal R ∧ R 1 = 0 ∧ ∀ z, (|Z.pos z| ≤ 1 → size z ^ 2 ≤ R z) ∧ (1 ≤ |Z.pos z| → decay z ≤ R z) := by
  obtain ⟨C, c0, touch⟩ := S.exists_touches
  obtain ⟨ε, pos, l⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / 4 by simp) (C + 1)
  obtain ⟨P, d, p, b, eq⟩ := exists_principal_near (S := S) (.of_mem (Growth.lie S) (quad_mem (n := 4))) (flowTestFunctions.compact quad_mem) 5 pos
  obtain ⟨Q, q, h⟩ := touch b
  simp only [Pi.smul_apply, decay_one, smul_eq_mul, mul_one] at h
  replace eq (z) (s : |Z.pos z| ≤ 5) : P z = quad z + d z := by simp [eq z (le_of_abs_le s), cutoff_eq_one (n := 4) (z := z) (by push_cast; linarith)]
  obtain ⟨K, k0, k⟩ := (p.sub q).test.rough.le
  obtain ⟨R, s, pr, r⟩ := S.exists_principal_right 0
  refine ⟨_, ((p.sub q).add ((pr.add pr.adj).smul (K + 1))).smul 4, ?_, fun z => ?_⟩
  · have : Q 1 = d 1 := by simpa [sub_eq_zero] using (h 1).2
    simp [Flow.adj, (r 1).1, eq 1, quad, this]
  have r0 : 0 ≤ R z := s.nonneg z; have r0' : 0 ≤ Z.adj R z := s.adj.nonneg z
  have : 0 ≤ (K + 1) * (R z + Z.adj R z) := by positivity
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  refine ⟨fun s => ?_, fun s => ?_⟩
  · nlinarith [eq z (by linarith), le_of_abs_le ((h z).2 s), le_quad z, sq_nonneg (size z)]
  rcases le_total |Z.pos z| 5 with t | t
  · have a : |d z| ≤ ε := (b.le z).trans (mul_le_of_le_one_right pos.le (decay_le_one z))
    have a' := (h z).1.trans (mul_le_of_le_one_right (by positivity) (decay_le_one z))
    linarith [eq z t, neg_le_of_abs_le a, le_of_abs_le a', le_quad z, one_le_pow₀ (n := 2) (s.trans (abs_pos_le_size z)), decay_le_one z]
  have big : decay z ≤ R z + Z.adj R z := (le_abs.1 t).elim (fun t => le_add_of_le_of_nonneg ((r z).2 (by simpa)) r0') fun t =>
    le_add_of_nonneg_of_le r0 ((adj_decay z).ge.trans (mul_le_mul_of_nonneg_left ((r _).2 (by simpa)) (inv_pos.2 (Z.exp_pos z)).le))
  linarith [neg_le_of_abs_le (a := P z - Q z) (k z), mul_le_mul_of_nonneg_left big k0]

theorem exists_margin_le (S : Spectrum Z) [S.Growth] : ∃ C : ℝ, ∀ {f W : Z → ℝ} {a}, Test f → Weight W → Below 2 f W →
    C * ∫ z, W z * (1 + Z.exp z) ≤ a → S.Margin f a a := by
  obtain ⟨C, c0, touch⟩ := S.exists_touches; obtain ⟨A, maj⟩ := S.exists_majorants
  obtain ⟨T, t, t1, well⟩ := S.exists_principal_well; obtain ⟨K, k0, k⟩ := t.test.rough.le
  refine ⟨|A 2 + 1| * (1 + C * (K + 1)), fun {f W a} test w b le => ?_⟩
  have m := w.rough.profile w.nonneg; have m' := m.smul (t := |A 2 + 1| * (1 + C * (K + 1))) (by positivity)
  have e : ∫ z, W z * (1 + Z.exp z) = Rules.mass W + Rules.comass W := .trans (by simp only [mul_comm (W _), one_add_mul]) (integral_add m.2 m.3)
  rw [e, mul_add (_ * _), ← Rules.mass_smul, ← Rules.comass_smul] at le
  refine ⟨_, m', by linarith [m'.comass_nonneg], by linarith [m'.mass_nonneg], fun y => ?_⟩
  obtain ⟨R, -, r, l, d⟩ := maj W w
  have u : Below 2 (R - f) (|A 2 + 1| • W) := ((d 2).sub b).mono fun x =>
    (add_one_mul ..).ge.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (w.nonneg x))
  replace w := w.smul (abs_nonneg (A 2 + 1))
  rw [mul_comm, mul_smul]; generalize |A 2 + 1| • W = V at u w
  obtain ⟨P, p, h⟩ := touch (u.right y)
  simp only [one_mul, Pi.sub_apply] at h
  have v0 := mul_nonneg c0.le (w.nonneg y)
  have pr := r.add (((t.smul (C * V y)).sub p).shift y)
  refine ⟨_, ⟨pr.test.sub test, (mul_right_surjective y).forall.2 fun z => ?_⟩, (mul_right_surjective y).forall.2 fun z => ?_, ?_, by rwa [add_sub_cancel]⟩ <;>
    simp only [Flow.shift, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_inv_cancel_right]
  · rcases le_total |Z.pos z| 1 with s | s
    · linarith [le_of_abs_le ((h z).2 s), mul_le_mul_of_nonneg_left ((well z).1 s) v0]
    · linarith [le_of_abs_le (h z).1, mul_le_mul_of_nonneg_left ((well z).2 s) v0, l (z * y), le_of_abs_le (b.le (z * y))]
  · linarith [neg_le_of_abs_le (h z).1, mul_le_mul_of_nonneg_left (le_of_abs_le (k z)) v0, le_of_abs_le (a := R (z * y) - f (z * y)) (u.le _),
      mul_le_mul_of_nonneg_left (w.le z y) (show 0 ≤ C * (K + 1) by positivity)]
  · have : P 1 = R y - f y := by simpa [sub_eq_zero] using (h 1).2
    simp [t1, this]

theorem eventually_margin (h : Converges l F 0) (pos : 0 < ε) : ∀ᶠ i in l, S.Margin (F i) ε ε := by
  obtain ⟨C, k⟩ := S.exists_margin_le; obtain ⟨A, a0, a⟩ := h.bounded.nonneg 3
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt (half_pos pos) (C * A * ∫ z, decay z * (1 + Z.exp z))
  obtain ⟨β, m⟩ := exists_mollifier (Growth.lie S) p
  obtain ⟨B, b0, b⟩ := m.smooth.test.exists_below_conv m.compact 2
  obtain ⟨W, -, w, -, -, t⟩ := h.exists_weights
  filter_upwards [a, ((t.const_mul B).const_mul C).eventually_le_const (u := ε / 2) (by simpa)] with i a le
  have c := m.smooth.test.conv_rough m.compact (h.1 i).rough
  simpa using (k (a := ε / 2) c ((w i).1.smul b0) (b (w i).1.1 (h.1 i).rough.1 (w i).2) (by simpa [mul_assoc, integral_const_mul])).add
    (k (a := ε / 2) (c.sub (h.1 i)).neg ((Weight.decay.smul a0).smul p.le) (m.left a).neg (by simp [mul_assoc, integral_const_mul]; linarith))

theorem Margin.eventually (m : S.Margin f a a') (h : Converges l F f) (pos : 0 < ε) : ∀ᶠ i in l, S.Margin (F i) (a + ε) (a' + ε) :=
  (eventually_margin (S := S) h.sub_lim pos).mono fun _ h => by simpa using m.add h

theorem exists_margin (h : Test f) (pos : 0 < a) : ∃ a', S.Margin f a a' := by
  obtain ⟨F, fin, c⟩ := exists_finTest_tendsto (S := S) h
  obtain ⟨i, m⟩ := (eventually_margin (S := S) (sub_self f ▸ (Converges.const h).sub c) (half_pos pos)).exists
  let x := S.classOf (F i)
  obtain ⟨D, d, -⟩ := exists_lifts_high x.ideal 0 one_pos
  have z : D 0 = 0 := by simpa using d.smul 0 le_rfl
  have t : Tendsto (fun t => N.shift (Z.real (-t)) x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.sqrt.mul_const ‖x‖)
  obtain ⟨t, n⟩ := (eventually_margin (S := S) (z ▸ (d.converges 0).comp t) (half_pos pos)).exists
  have := m.add ((n.shift (Z.real t)).congr (fin i).test (by
    rw [← ((d.divisor _).fin.shift _).val_classOf, classOf_shift (d.divisor _).fin,
      d.classOf (x := N.shift _ x) (Submodule.smul_mem _ _ (N.rot_mem_ideal x.self_mem_ideal _))]
    simpa [N.shift_shift, Z.real_neg] using (fin i).val_classOf))
  rw [sub_add_cancel, add_halves] at this; exact ⟨_, this⟩

theorem exists_margin' (h : Test f) (pos : 0 < a') : ∃ a, S.Margin f a a' :=
  (exists_margin (S := S) h.adj pos).imp fun _ m => transpose_transpose f ▸ m.adj

end GaussianFoundations.Zeros.Spectrum
