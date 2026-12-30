import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.Limit
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.StrictGradings
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.RoundedCentres

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Finset Poincare Galois Stages
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] [FiniteDimensional ℝ U] {k : Type} [Field k] [Module k L.M] [Scalars k L] {K K₀ : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Ranked K₀] [Module k K₀.M] [Linear k K₀] {V W₀ W : Stages c U I} {𝒰 : Ultrafilter I} {Λ : W.Limit 𝒰 k K} {Λ₀ : W₀.Limit 𝒰 k K₀}
  {F : FlatSheaf k U K} {F₀ : FlatSheaf k U K₀} {A μ : ℝ} {x v : U} {e : c.spectrum.N} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N]
set_option linter.unusedSectionVars false

namespace Compare

theorem exists_twists (x : U) (e : c.spectrum.N) : ∃ N : Submodule ℝ c.spectrum.N, IsProbeSpace N ∧ e ∈ N ∧ ∀ (f : Form U) v, f.kappa x v ∈ N := by
  obtain ⟨s, h⟩ := Module.Finite.fg_top (R := ℝ) (M := Form U)
  suffices ∃ N : Submodule ℝ c.spectrum.N, IsProbeSpace N ∧ e ∈ N ∧ ∀ f ∈ s, ∀ v, f.kappa x v ∈ N from this.imp fun N n => ⟨n.1, n.2.1, fun f v =>
    Submodule.span_induction (p := fun f _ => Form.kappa f x v ∈ N) (fun f m => n.2.2 f m v) (by simp) (fun _ _ _ _ a b => by simpa using N.add_mem a b)
      (fun t _ _ a => by simpa using N.smul_mem t a) (h.ge trivial)⟩
  clear h; classical
  induction s using Finset.induction with
  | empty => exact ⟨e.ideal, inferInstance, e.self_mem_ideal, by simp⟩
  | insert f s _ h =>
    obtain ⟨N, _, a, b⟩ := h
    exact ⟨N ⊔ LinearMap.range (f.kappaMap x).1, inferInstance, Submodule.mem_sup_left a,
      (forall_mem_insert ..).2 ⟨fun v => Submodule.mem_sup_right ⟨v, rfl⟩, fun f m v => Submodule.mem_sup_left (b f m v)⟩⟩

theorem Null.zero : Null W 𝒰 fun _ _ => 0 := ⟨by simp, by simp⟩

theorem null_rounds {r} (h : W.Rounds 𝒰 r) (ℓ : Module.Dual ℝ (Form U)) : Null W 𝒰 fun n j => ℓ (r n j - (W n j).form) ^ 2 := by
  have m : ℓ ∈ Submodule.span ℝ (Set.range fun x : U => (⟨⟨fun f => f x, by simp⟩, by simp⟩ : Module.Dual ℝ (Form U))) := by
    rw [Submodule.span_eq_top_of_ne_zero fun f n => ?_]; · trivial
    contrapose! n; exact Form.ext fun x => n _ ⟨x, rfl⟩
  induction m using Submodule.span_induction with
  | zero => simpa using Null.zero
  | add a b _ _ p q =>
    exact (p.add q).mono 2 (fun _ _ => sq_nonneg _) fun n j => by rw [LinearMap.add_apply]; linarith [sq_nonneg (a (r n j - (W n j).form) - b (r n j - (W n j).form))]
  | smul t a _ p => exact p.mono (t ^ 2) (fun _ _ => sq_nonneg _) fun _ _ => (mul_pow ..).le
  | mem _ m =>
    obtain ⟨x, rfl⟩ := m
    obtain ⟨q, p⟩ := Form.exists_posDef U
    refine ⟨fun _ _ => sq_nonneg _, tendsto_order.2 ⟨fun a l => .of_forall fun n => l.trans_le (Stage.sum_nonneg _ fun _ => mul_nonneg (Piece.size_nonneg _) (sq_nonneg _)), fun a l => ?_⟩⟩
    obtain ⟨t, tp, l⟩ := exists_pos_mul_lt l (q x ^ 2)
    exact (h.near (√t • q) fun v n => mul_pos (by positivity) (p v n)).mono fun n h => (h x).trans_lt (by simpa [mul_pow, tp.le, mul_comm] using l)

theorem Predicts.recentre {r f : ∀ n, (W n).J → Form U} {g} (p : Predicts W 𝒰 (fun n j => (W n j).form - f n j) g x v e) (h : W.Rounds 𝒰 r) (m : ∀ f : Form U, f.kappa x v ∈ N) :
    Predicts (W.recentre r) 𝒰 (fun n j => r n j - f n j) g x v e := by
  let b := stdOrthonormalBasis ℝ N
  let κ : Form U →ₗ[ℝ] N := ⟨⟨fun f => ⟨_, m f⟩, by simp⟩, by simp⟩
  have ev y := null_rounds h ⟨⟨fun f => f y, by simp⟩, by simp⟩
  have : Null W 𝒰 fun n j => ‖κ (r n j - (W n j).form)‖ ^ 2 := ⟨fun _ _ => sq_nonneg _, by
    simp only [← b.sum_sq_inner_right, mul_sum, Stage.sum_sum]
    exact (tendsto_finsetSum univ fun i _ => (null_rounds h (innerₗ N (b i) ∘ₗ κ)).2).mono_right (by simp)⟩
  suffices h : Predicts W 𝒰 (fun n j => r n j - f n j) g x v e from ⟨h.1, h.2⟩
  refine (Null.add p (((ev x).add (ev v)).add this)).mono 2 (fun _ _ => by positivity) fun n j => ?_
  have sq (a b : c.spectrum.N) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]
  obtain ⟨d, e⟩ : ∃ d, r n j = (W n j).form + d := ⟨_, (add_sub_cancel ..).symm⟩
  beta_reduce; rw [e, add_sub_cancel_left, add_sub_right_comm]; generalize (W n j).form - f n j = a
  change _ ≤ 2 * (_ + (d x ^ 2 + d v ^ 2 + ‖d.kappa x v‖ ^ 2))
  simp only [map_add, LinearMap.add_apply, Form.add_apply, add_sub_right_comm]; grw [sq]
  linarith [sq_nonneg (a x - g n j (0, 0) - d x), sq_nonneg (a v - g n j (0, 1) - d v)]

variable (K) in
open Classical in
@[simps] def origin : Label K Chern where
  event B := if MeasurableSet B ∧ 0 ∈ B then ⊤ else ⊥
  law := .dirac 0
  prob := inferInstance
  union {A B} a b := by by_cases 0 ∈ A <;> simp [*]
  rk_eq {A} a := by by_cases 0 ∈ A <;> simp [MeasureTheory.Measure.real, *]
  junk := by simp +contextual

theorem origin_open {B : Set Chern} (o : IsOpen B) (m : 0 ∈ B) : origin K B = ⊤ ∧ (origin K).law (frontier B) = 0 :=
  ⟨ite_eq_left ⟨o.measurableSet, m⟩, by simp [o.frontier_eq, m]⟩

theorem labels_origin : Λ.Labels (fun _ _ => 0) (origin K) := fun B m _ => by
  by_cases h : 0 ∈ B
  · rw [show origin K B = ⊤ from ite_eq_left ⟨m, h⟩]; exact Λ.to_hi.of_eq fun _ _ => (ite_eq_left h).symm
  · rw [show origin K B = ⊥ from ite_eq_right fun a => h a.2]; exact Λ.to_lo.of_eq fun _ _ => (ite_eq_right h).symm

theorem eq_T {G : F.Untwisted x N A} {a T} (h : G.Uncentred A (origin K) a T) (l : a ≤ A) : T = G.T a := by
  have o ε : IsOpen {r : Chern | |r (0, 0)| < ε} := isOpen_lt (by fun_prop) continuous_const
  have e {ε : ℝ} (p : 0 < ε) := origin_open (K := K) (o ε) (by simpa)
  have := G.pos
  refine le_antisymm (le_of_small G.pos fun ε p => ?_) (le_of_small G.pos fun ε p => ?_)
  · rcases le_total (a + ε) A with w | w
    · have u := h.le (o ε).measurableSet (e p).2 w fun r m => by linarith [(abs_lt.1 m.out).2]
      rw [(e p).1, Lax.map_top, inf_top_eq] at u; grw [u, mul_excess_T_le_sub G (by linarith) w]; simp
    · grw [le_T G T, mul_excess_T_le_sub G l le_rfl]; linarith
  · have u := h.ge (o ε).measurableSet (e p).2 (a' := a - ε) (by linarith) fun r m => by linarith [(abs_lt.1 m.out).1]
    rw [(e p).1, Lax.map_top, inf_top_eq] at u; grw [← u, mul_excess_T_le_sub G (by linarith) l]; simp

theorem refines {G₀ : F₀.Untwisted x N A} {G : F.Untwisted x N A} {gr gr'}
    (h : ∀ v (e : N), Compares G₀.toValues G.toValues A 0 v e.2 e.2 (origin K₀) (origin K) gr gr') : G₀.Refines G.toValues A gr gr' where
  Φ := (h 0 0).Φ
  T {a} l := by
    have r : rk (gr' (G₀.T a)) = rk (G.T a) := mul_left_cancel₀ G.pos.ne' (by rw [gr'.rk_eq, G.rk_T l, G₀.rk_T l])
    refine (eq_of_le_of_rk_le (le_of_small G.pos fun ε q => le_trans ?_ q.le) r.le).symm
    rcases le_or_gt a 0 with p | p
    · exact (mul_le_mul_of_nonneg_left (excess_le_rk₂ ..) G.pos.le).trans ((G.rk_T l).trans_le (by simpa))
    obtain ⟨_, _, t₀, t, u⟩ := (h 0 0).sections p
    rwa [eq_T t₀ l, eq_T t l, zero_div] at u
  ht {ι _ X v} f e := by
    let C {δ : ℝ} (p : 0 < δ) : Cells (.dirac 0) δ := ⟨{0}, fun _ => Metric.ball 0 δ, fun _ => measurableSet_ball, by simp,
      fun _ _ => (origin_open (K := K) Metric.isOpen_ball (by simpa)).2, by simp +contextual [le_of_lt]⟩
    have key {τ : ℝ} (p : τ ∈ Set.Ioc 0 1) : G.sheaf.Fin (v, e) (gr' X) ∧ G.sheaf.ht (v, e) (gr' X) + rk X ≤
        (1 + τ) * ((1 + τ) * G₀.sheaf.ht (v, e) X + 100 * τ / ‖e.1‖ ^ 4 * G₀.sheaf.ht (0, e) X + rk X + Nat.card ι * (2 * τ)) := by
      have b (K : Lin) [Ranked K] : origin K (Metric.ball 0 τ) = ⊤ := ite_eq_left ⟨measurableSet_ball, by simpa using p.1⟩
      have := (h v e).degree (C p.1) (C p.1) 1 1 one_pos p.1.le p.1 p.2 f (by simp [Cells.rest, C, b, -origin_event])
      rw [show 100 * τ ^ 2 = τ * (100 * τ) by ring, mul_div_mul_left _ _ p.1.ne'] at this
      simp only [C, b, Lax.map_top, pow_top, inf_top_eq] at this
      exact ⟨this.1 0 (by simp) e, by simpa [gr'.rk_eq] using this.2⟩
    refine ⟨(key ⟨one_pos, le_rfl⟩).1, ?_⟩
    have lim {a} {f : ℝ → ℝ} (h : ∀ ε ∈ Set.Ioc 0 1, a ≤ f ε) (c : Continuous f) : a ≤ f 0 :=
      ge_of_tendsto (x := 𝓝[>] 0) c.continuousWithinAt (mem_of_superset (Ioc_mem_nhdsGT one_pos) h)
    simpa using lim (fun _ p => (key p).2) (by fun_prop)

end Compare

open Compare in
theorem Stages.CommonGrading.Strict.compares {D : CommonGrading V W₀ W} (s : D.Strict) {τ : PolesAndGrids c V.sites} (mem : ∀ (f : Form U) v, f.kappa x v ∈ N) {f₀ f gr}
    (r₀ : W₀.Rounds 𝒰 f₀) (r : W.Rounds 𝒰 f) {G₀ : F₀.Untwisted x N A} {G : F.Untwisted x N A}
    (R₀ : (τ.master (W₀.recentre f₀) s.same₀.1 x).Realises (Λ₀.recentre f₀) G₀.toValues A)
    (R : (τ.master (W.recentre f) s.same.1 x).Realises (Λ.recentre f) G.toValues A) (h : D.IsGr Λ₀ Λ gr) (gives : Λ.Gives F) :
    ∃ gr', ∀ {γ g v e l₀ l μ} (m : e ∈ N), Predicts W₀ 𝒰 (fun n j => (W₀ n j).form - (V n (D.over₀ n j)).form) γ x v e →
      Predicts W 𝒰 (fun n j => (W n j).form - (V n (D.over₁ n j)).form) g x v e → Λ₀.Labels γ l₀ → Λ.Labels g l →
      (∀ᶠ n in 𝒰, (W n).sum (fun j => (W n j).size * ‖g n j‖ ^ 4) ≤ μ) → Compares G₀.toValues G.toValues A μ v m m l₀ l gr gr' := by
  let C : Comparison V (W₀.recentre f₀) (W.recentre f) :=
    ⟨⟨D.over₀, D.over₁, D.part, D.sites₀, D.sites, D.on_part, D.vars₀, D.vars, D.probe_over_base, D.probe, D.weight₀, D.weight, D.fin_part, D.valid⟩,
      τ, x, N, mem, s.same₀, s.same, s.lo_le, s.hi_le, fun n => ⟨(s.spans n).1, (s.spans n).2⟩⟩
  obtain ⟨gr', -, h'⟩ := (C.values A).exists_gr (𝒰 := τ.ultra 𝒰) R₀.limit R.limit (((C.M.degree_even G.pos.le).fine G.pos).mono fun _ => C.spans_values)
  exact ⟨gr', fun m p₀ p a₀ a₁ moment => C.compares R₀ R h' (p₀.recentre r₀ (mem · _)) (p.recentre r (mem · _)) a₀ a₁ moment h (gives.recentre r).neutral m⟩

end GaussianFoundations.Points.Construction.Flat
