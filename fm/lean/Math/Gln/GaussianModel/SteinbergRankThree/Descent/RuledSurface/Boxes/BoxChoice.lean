import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.Evenness
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.Variety

noncomputable section
namespace SteinbergRankThree.Descent.Base.Packings
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open scoped Nat
variable {G : HaarGroup} {B : Base G} (R : B.Packings) {a : Fin 2 → ℝ} {ε t : ℝ} {h : Fin 2 → Height B.V.const B.V.field}

def pairs (a : Fin 2 → ℝ) : Filter (Fin 2 → Sys B.Ω) := .pi fun i => B.near (a i • R.N i)

theorem pairs_neBot (p : ∀ i, 0 < a i) : (R.pairs a).NeBot := pi_neBot.2 fun i => B.near_neBot ((R.isNull i).nef.smul (p i).le)

theorem tendsto_pairs (a i) : Tendsto (· i) (R.pairs a) (B.near (a i • R.N i)) := tendsto_eval_pi ..

theorem pairs_finite (a) : ∀ᶠ Z in R.pairs a, ∀ i, B.V.Finite (Z i) := eventually_all.2 fun i => (R.tendsto_pairs a i).eventually (B.near_finite _)

theorem tendsto_mul (a) : Tendsto (fun Z => Z 0 * Z 1) (R.pairs a) (B.near (a 0 • R.N 0 + a 1 • R.N 1)) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 ((((B.tendsto_near _).comp (R.tendsto_pairs a 0)).add ((B.tendsto_near _).comp (R.tendsto_pairs a 1))).congr'
    ((R.pairs_finite a).mono fun _ z => (cls_mul (z 0) (z 1)).symm)), tendsto_principal.2 ((R.pairs_finite a).mono fun _ z => (z 0).mul (z 1))⟩

theorem degree_N (i j) : R.N (1 - j) ⬝ R.N i = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [(R.isNull _).null, R.N_dot, dot_comm (R.N 1) (R.N 0)]

theorem box_dot (x y : ℝ) : (x • R.N 0 + y • R.N 1) ⬝ (x • R.N 0 + y • R.N 1) = 2 * (x * y) := by
  simp [(R.isNull _).null, R.N_dot, dot_comm (R.N 1) (R.N 0)]; ring

def boxes (a : Fin 2 → ℝ) : Filter ((Fin 2 → Sys B.Ω) × ℝ) := (R.pairs a).bind fun Z => (𝓝[>] 0).bind fun η => atTop.bind fun n =>
  (R.flow.finePads 1 n ! η).map fun p => (![p.1 * R.flow.fine 1 n ! (Z 0), R.flow.fine 1 n ! (Z 1)], 2 * p.2)

theorem finePads_le (n η) : R.flow.finePads 1 n ! η ≤ B.V.pads η := by simpa using R.flow.finePads_le (η := η) one_pos n.factorial_pos

theorem eventually_boxes {P : Sys B.Ω → ℝ → Prop} (k : ∀ᶠ Z in B.near (a 0 • R.N 0 + a 1 • R.N 1), ∀ᶠ η in 𝓝[>] 0, ∀ᶠ n in atTop,
    ∀ᶠ p in R.flow.finePads 1 n ! η, 0 < p.2 → P (p.1 * R.flow.fine 1 n ! Z) (2 * p.2)) : ∀ᶠ q in R.boxes a, P (∏ i, q.1 i) q.2 := by
  simp only [boxes, eventually_bind, eventually_map]
  filter_upwards [(R.tendsto_mul a).eventually k, R.pairs_finite a] with Z k z
  filter_upwards [k, self_mem_nhdsWithin] with η k n0
  refine k.mono fun n k => ?_
  filter_upwards [k, R.finePads_le n η (B.V.pad_over n0)] with p k o
  simpa [R.flow.fine_mul (z 0) (z 1), mul_assoc] using k o.2

theorem exists_box {P : Sys B.Ω → ℝ → Prop} (k : ∃ᶠ q in R.boxes a, P (∏ i, q.1 i) q.2) (e : 0 < ε) :
    ∃ Y, ∃ η ∈ Set.Ioc 0 ε, B.V.Finite Y ∧ ‖B.V.cls Y - ∑ i, a i • R.N i‖ ≤ ε ∧ ∃ᶠ p in B.V.pads η, P (p.1 * Y) (2 * p.2) := by
  by_contra! no
  refine k (R.eventually_boxes (P := fun X κ => ¬P X κ) ?_)
  filter_upwards [B.near_finite _, R.flow.eventually_cls_fine (ξ := a 0 • R.N 0 + a 1 • R.N 1)
    (fun s => by simp [(R.isNull _).scales s, smul_comm (Real.exp s)]) e] with Z z near
  filter_upwards [Ioc_mem_nhdsGT e] with η small
  exact .of_forall fun n => R.finePads_le n η
    ((no _ η small (R.flow.finite_fine z ..) (by simpa using near _ n.factorial_pos)).mono fun _ h _ => h)

variable (m : ∀ i, Measures (h i) (R.N (1 - i))) (r : ∀ i, R.flow.Rescales (h i))
include m r

theorem eventually_isBox (a) (t0 : 0 < t) (e : 0 < ε) :
    ∀ᶠ Z in R.pairs a, ∀ᶠ n in atTop, Height.IsBox h (fun i => R.flow.fine t n (Z i)) (fun i => t * a i) ε ε := by
  filter_upwards [R.pairs_finite a, eventually_all.2 fun i => eventually_all.2 fun j => (R.tendsto_pairs a i).eventually
    ((m j).even_fine (r j) (a i • R.N i) t0 e)] with Z z k
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (k i)] with n k
  exact ⟨fun i => (R.flow.finite_fine (z i) ..).over, fun i => by simpa [degree_N] using k i i, fun {i j} n => by simpa [degree_N, n] using k i j⟩

theorem isBoxFamilyOfDegree_boxes (p : ∀ i, 0 < a i) : IsBoxFamilyOfDegree h a (R.boxes a) where
  neBot := (frequently_true_iff_neBot _).1 fun k => by
    simp only [boxes, eventually_bind, eventually_map] at k
    have := R.pairs_neBot p
    obtain ⟨-, k⟩ := k.exists
    obtain ⟨η, k, n0⟩ := (k.and self_mem_nhdsWithin).exists
    obtain ⟨n, k⟩ := k.exists
    have := R.flow.finePads_neBot 1 n.factorial_pos n0
    simpa using k.exists
  isBox {ε} e := by
    obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε / 4 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
    simp only [boxes, eventually_bind, eventually_map]
    filter_upwards [R.eventually_isBox m r a one_pos d0] with Z b
    filter_upwards [eventually_all.2 fun i => (m i).even_pad d0, self_mem_nhdsWithin] with η k n0
    filter_upwards [factorial_tendsto_atTop.eventually b] with n b
    filter_upwards [R.finePads_le n η ((B.V.pad_over n0).and (eventually_all.2 k))] with q ⟨⟨o, q0⟩, k⟩
    simp only [one_mul] at b
    have left {j D} (x : (h j).Even (R.flow.fine 1 n ! (Z 0)) D δ δ) : (h j).Even (q.1 * R.flow.fine 1 n ! (Z 0)) D ε ε := by
      simpa using ((k j).mul x o (b.over 0) d1).mono (t' := ε) (η' := ε) (by linarith) (by linarith)
    have c := b.mono (t' := ε) (η' := ε) (by linarith) (by linarith)
    refine ⟨⟨Fin.forall_fin_two.2 ⟨o.mul (b.over 0), b.over 1⟩, Fin.forall_fin_two.2 ⟨left (b.same 0), c.same 1⟩, fun {i j} n => ?_⟩, by positivity⟩
    fin_cases i
    exacts [left (b.other n), c.other n]
  hull {Λ} l := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => by
    refine R.eventually_boxes (P := fun X κ => |X.hull B.V.const (Λ * κ) / κ - min (∏ i, a i) Λ| ≤ ε) ?_
    filter_upwards [B.near_finite _, (((show Continuous fun b : B.SurfaceClass => min (b ⬝ b) (2 * Λ) by fun_prop).tendsto _).comp (B.tendsto_near _)).eventually
      (Metric.closedBall_mem_nhds _ e)] with Z z (near : |_| ≤ ε)
    refine (R.flow.eventually_hull_fine z (mul_nonneg two_pos.le l) e).mono fun η k => (factorial_tendsto_atTop.eventually k).mono fun n k =>
      (k 1 one_pos).mono fun q k _ => ?_
    rw [box_dot, ← mul_min_of_nonneg _ _ two_pos.le] at near
    simp only [one_pow, one_mul, mul_one, Function.comp, abs_le, Fin.prod_univ_two] at k near ⊢
    rw [show Λ * (2 * q.2) = q.2 * (2 * Λ) by ring, mul_comm 2 q.2, ← div_div]
    constructor <;> linarith
  absorbs {X Λ ε} x l e := by
    have a0 := p 0; have a1 := p 1
    obtain ⟨γ, g0, g⟩ := exists_pos_mul_lt (half_pos e) Λ
    obtain ⟨Y, w, y, covers⟩ := B.exists_covers x g0
    have w0 : 0 < 2 * (a 0 + a 1) := by positivity
    have := B.V.pads_neBot w0
    have lim := B.v.tower.tendsto_pads w0
    have time : Timelike ((2 * (a 0 + a 1)) • B.H - (a 0 • R.N 0 + a 1 • R.N 1)) := B.v.tower.timelike_H.of_pos
      (by simp [(R.isNull _).null, R.N_dot, dot_comm (R.N 1) (R.N 0), dot_comm (R.N _) B.H, (R.isNull _).degree]; nlinarith)
      (by simp [(R.isNull _).degree]; linarith)
    obtain ⟨⟨W, _⟩, wide, big, time⟩ := ((B.eventually_width (lt_add_one _)).and (((((show Continuous fun a : B.SurfaceClass => a ⬝ a by fun_prop).tendsto _).comp
      lim).eventually_const_lt (u := 0) (by simp; positivity)).and ((lim.sub_const _).eventually time.eventually))).exists
    obtain ⟨δ, d0, absorb⟩ := R.flow.exists_absorb ((1 : ℝ) • R.N 0 + (1 : ℝ) • R.N 1) (mul_nonneg two_pos.le l) (half_pos e)
    obtain ⟨t, t0, large⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((tendsto_id.const_mul_atTop d0).eventually_ge_atTop
      ((2 * (a 0 + a 1) + 1) * 1 + w))).exists
    have := R.pairs_neBot (a := fun _ => 1) fun _ => one_pos
    obtain ⟨Z, z, absorb, b⟩ := ((R.pairs_finite _).and (((R.tendsto_mul fun _ => 1).eventually absorb).and (R.eventually_isBox m r _ t0 e))).exists
    obtain ⟨j, absorb, b⟩ := (absorb.and b).exists
    refine ⟨_, _, fun _ => mul_pos t0 one_pos, b, ?_⟩
    have o := (R.flow.finite_fine ((z 0).mul (z 1)) t j).over
    rw [Fin.prod_univ_two fun i => R.flow.fine t j (Z i), ← R.flow.fine_mul (z 0) (z 1), show ∏ _ : Fin 2, t * 1 = t ^ 2 by simp]
    refine R.eventually_boxes (P := fun Q κ => (Q * (X * R.flow.fine t j (Z 0 * Z 1))).hull B.V.const (Λ * t ^ 2 * κ) / κ ≤ (1 + ε) * t ^ 2) ?_
    filter_upwards [B.near_finite _, ((B.tendsto_near _).const_sub _).eventually time.eventually] with U u time
    filter_upwards [R.flow.eventually_le_fine u (.of_width wide) (sub_nonneg.1 time.nonneg) big ((B.V.width_over y).mul o)
      (Λ := t ^ 2 * (2 * Λ)) (ε := t ^ 2 * (ε / 2)) (by positivity) (by positivity), Ioc_mem_nhdsGT (mul_pos d0 t0)] with η k small
    refine k.mono fun n k => ?_
    filter_upwards [k, R.finePads_le n η ((B.V.pad_over small.1).and
      (absorb t t0 _ (B.V.width_mono (B.V.width_mul (R.flow.width_fine wide one_pos n.factorial_pos) y) large) η small))] with q k ⟨⟨oq, _⟩, c⟩ q0
    grw [div_le_iff₀ (by positivity), show Λ * t ^ 2 * (2 * q.2) = q.2 * (t ^ 2 * (2 * Λ)) by ring, mul_left_comm _ X,
      covers _ ((oq.mul (R.flow.finite_fine u ..).over).mul o).top _ (by positivity), mul_left_comm Y, k, ← mul_assoc _ Y, mul_assoc q.1, c, box_dot]
    linear_combination 2 * q.2 * t ^ 2 * g.le

end SteinbergRankThree.Descent.Base.Packings
