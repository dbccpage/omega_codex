import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.ThetaFunctions

noncomputable section
namespace SteinbergForms.Abelian
open Matrix Module Filter Topology
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

theorem exists_dual_points {K S X : Type*} [Field K] [AddCommGroup S] [Module K S] [FiniteDimensional K S] (v : X → Dual K S) (h : ∀ s, (∀ x, v x s = 0) → s = 0) :
    ∃ (r : ℕ) (b : Basis (Fin r) K S) (a : Fin r → X), ∀ s i, b.repr s i = v (a i) s := by
  classical
  obtain ⟨α, a, -, s, l⟩ := exists_linearIndependent' K v
  have := l.finite
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let c := (Basis.mk l (s.trans (Submodule.span_eq_top_of_ne_zero fun z n => by simpa using mt (h z) n)).ge).reindex e
  exact ⟨r, c.dualBasis.map (evalEquiv K S).symm, a ∘ e.symm, fun s i => by simp [c]⟩

theorem exists_tensor {X : Type} (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] {F : X → X → ℂ} (a : ∀ y, (F · y) ∈ S) (b : ∀ x, F x ∈ S) :
    ∃ (r : ℕ) (u v : Fin r → S), ∀ x y, F x y = ∑ i, (u i).1 x * (v i).1 y := by
  obtain ⟨r, c, p, h⟩ := exists_dual_points (fun x => .proj x ∘ₗ S.subtype) fun s h => Subtype.ext (funext h)
  exact ⟨r, c, fun i => ⟨_, b (p i)⟩, fun x y => by simpa [h, mul_comm, -Basis.sum_repr] using congr($(c.sum_repr ⟨_, a y⟩).1 x).symm⟩

theorem exists_quotient {α : Type*} {u v : α → (ι → ℂ) → ℂ} (a : ∀ i, Differentiable ℂ (u i)) (b : ∀ i, Differentiable ℂ (v i))
    (h : ∀ i j z, u i z * v j z = u j z * v i z) (n : ∀ z, ∃ i, v i z ≠ 0) : ∃ e : (ι → ℂ) → ℂ, Differentiable ℂ e ∧ ∀ i z, u i z = e z * v i z := by
  choose j n using n
  have k (i z) : u i z = u (j z) z / v (j z) z * v i z := by rw [div_mul_eq_mul_div, eq_div_iff (n z), h]
  refine ⟨_, fun z => ((a (j z) z).mul ((b _ z).inv (n z))).congr_of_eventuallyEq ?_, k⟩
  filter_upwards [(b _ z).continuousAt.eventually_ne (n z)] with x m
  exact (eq_mul_inv_iff_mul_eq₀ m).2 (k ..).symm

theorem addition_shift {r : ℕ} {u v : Fin r → (ι → ℂ) → ℂ} (h : ∀ x y, f (x + y) * g (x - y) = ∑ i, u i x * v i y) (a b x y) :
    shift H (a + b) f (x + y) * shift H (a - b) g (x - y) = ∑ i, shift (2 • H) a (u i) x * shift (2 • H) b (v i) y := by
  simp only [shift_apply, mul_mul_mul_comm (Complex.exp _) _ (Complex.exp _), ← Finset.mul_sum, ← h, ← Complex.exp_add]
  congr 2
  · simp only [nsmul_herm]; simp; ring
  all_goals congr 1; abel

namespace Torus
variable {A : Torus V ι} {Λ : Submodule ℤ V}

theorem add_sub_mem_theta (h : H.IsHermitian) (a : f ∈ A.theta Λ H) (b : g ∈ A.theta Λ H) (y) : (fun x => f (x + y) * g (x - y)) ∈ A.theta Λ (2 • H) := by
  simpa only [two_nsmul, sub_eq_add_neg] using square_mem_theta h h a b (x := y) (y := -y) (by simp [mulVec_neg])

variable [Λ.IsLattice ℚ]

theorem exists_addition (p : H.PosDef) (d : A.Divisible Λ H 2) (a : f ∈ A.theta Λ H) (b : g ∈ A.theta Λ H) :
    ∃ (r : ℕ) (u v : Fin r → A.theta Λ (2 • H)), ∀ x y, f (x + y) * g (x - y) = ∑ i, (u i).1 x * (v i).1 y :=
  have := finite_theta (two_nsmul H ▸ p.add p) (d.nsmul 2)
  exists_tensor _ (add_sub_mem_theta p.1 a b) fun x => by simpa only [add_comm, neg_sub] using add_sub_mem_theta p.1 a (neg_mem_theta b) x

theorem Ample.le_span_split (a : A.Ample Λ H) : A.theta Λ (2 • H) ≤ .span ℂ {f | f ∈ A.theta Λ (2 • H) ∧
    (∃ u ∈ A.theta Λ H, ∀ z, f z * f z = u (2 • z)) ∧ ∃ g, Differentiable ℂ g ∧ g 0 ≠ 0 ∧
    ∃ (r : ℕ) (u v : Fin r → A.theta Λ H), ∀ z x, f (z + x) * g x = ∑ i, (v i).1 z * (u i).1 (z + 2 • x)} := by
  obtain ⟨L, _, l⟩ := exists_lattice_smul Λ two_ne_zero
  have p := (a.nsmul two_pos).1
  have d : A.Divisible L (2 • H) 2 := fun x m y n => (a.2.of_dvd (e := 4) (by decide) _ ((l x).1 m) _ ((l y).1 n)).imp fun k e => by
    rw [nsmul_form]; simp at e ⊢; linarith
  obtain ⟨θ, t, n⟩ := exists_theta_ne p d 0
  refine (le_span_eigen p (d.of_dvd (one_dvd 2)) le_rfl (fun x m f k => shift_mem_theta p.1 k fun y n => by rw [nsmul_form]; simpa using a.2.int ((l x).1 m) n)
    (θ := θ) (fun e => n (congrFun e 0)) (χ := 1) (by simp) fun a m => by rw [t.2 a m]; simp).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨m, b, f, u, rfl, e⟩
  obtain rfl | z := eq_or_ne f 0
  · simp
  replace u : f ∈ A.theta L (2 • H) := ⟨u, fun a m => (e a m).trans (one_smul ..)⟩
  obtain ⟨g, v, n⟩ := exists_theta_ne p d (A.emb b)
  let T (q : ℚ) (f : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ := shift (2 • H) (A.emb b) f ((q : ℝ) • z)
  have k {q r : ℚ} (i : q = 2⁻¹ ∨ q = -2⁻¹) (j : r = 2⁻¹ ∨ r = -2⁻¹) {g : (ι → ℂ) → ℂ} (v : g ∈ A.theta L (2 • H)) (y : ι → ℂ) :
      (fun x => T q f (x + y) * T r g (x + -y)) ∈ A.theta Λ H := by
    refine ⟨by have := m.1; have := differentiable_shift (H := 2 • H) v.1 (A.emb b); simp only [T]; fun_prop, fun x h => ?_⟩
    obtain ⟨k, e⟩ := int_of_shift_mem p.1 (theta_mono (fun x m => (l x).2 (by rw [two_smul]; exact add_mem m m)) u) z m x h
    have s {q : ℚ} (i : q = 2⁻¹ ∨ q = -2⁻¹) {f} (u : f ∈ A.theta L (2 • H)) : shift ((2 : ℝ)⁻¹ • H) (A.emb x) (T q f) = cis k • T q f := by
      rw [show (2 : ℝ)⁻¹ • H = (q : ℝ) ^ 2 • 2 • H by obtain rfl | rfl := i <;> push_cast <;> module]
      simp only [T]
      rw [shift_real, shift_comm p.1, ← emb_rat, u.2 _ ((l _).2 (by obtain rfl | rfl := i <;> simpa using h)), ← form, form_rat_right, e]
      ext z; simp only [Pi.smul_apply]; congr 1
      obtain rfl | rfl := i
      · simp
      · rw [← mul_one (cis _), ← cis_two_mul_eq_one_iff.2 ⟨k, rfl⟩, ← cis_add]; push_cast; ring_nf
    conv_lhs => arg 1; rw [show H = (2 : ℝ)⁻¹ • H + (2 : ℝ)⁻¹ • H by module]
    rw [shift_square (a.1.1.smul (.all _)) (by simp [mulVec_neg]), s i u, s j v]
    ext z; simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_mul_mul_comm, ← cis_add, ← two_mul, cis_two_mul_eq_one_iff.2 ⟨k, rfl⟩, one_mul]
  have := finite_theta a.1 a.even
  have s := k (.inl rfl) (.inl rfl) u 0
  obtain ⟨r, u, v, h⟩ := exists_tensor (A.theta Λ H) (k (.inl rfl) (.inl rfl) v) fun x => by
    convert k (.inl rfl) (.inr rfl) v x using 3
    · rw [add_comm]
    · simp only [T]; refine congrArg _ ?_; push_cast; module
  refine Submodule.subset_span ⟨m, ⟨_, s, fun z => by simp only [T]; refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_) <;> push_cast <;> module⟩,
    shift (2 • H) (A.emb b) g, differentiable_shift ‹g ∈ A.theta L (2 • H)›.1 _, by rw [shift_apply_zero p.1]; simpa using n, r, u, v, fun z x => ?_⟩
  simp only [mul_comm ((v _).1 z), ← h, T]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_) <;> push_cast <;> module

theorem Ample.theta_sq (a : A.Ample Λ H) : A.theta Λ H * A.theta Λ H = A.theta Λ (2 • H) := by
  refine le_antisymm (Submodule.mul_le.2 fun f m g n => two_nsmul H ▸ mul_mem_theta m n) (a.le_span_split.trans (Submodule.span_le.2 ?_))
  rintro f ⟨-, -, g, -, n, r, u, v, h⟩
  refine (Submodule.smul_mem_iff _ n).1 ?_
  convert Submodule.sum_mem _ (t := .univ) fun i _ => Submodule.mul_mem_mul (v i).2 (u i).2
  ext z; simpa [mul_comm] using h z 0

theorem theta_le_span_square (a : A.Ample Λ H) (b : A.Ample Λ H') : A.theta Λ (H + H') ≤
    .span ℂ {h | ∃ x y, H *ᵥ x + H' *ᵥ y = 0 ∧ ∃ f ∈ A.theta Λ H, ∃ g ∈ A.theta Λ H', h = fun z => f (z + x) * g (z + y)} := by
  classical
  refine theta_irreducible (a.add b).1 ((a.add b).2.of_dvd (one_dvd _))
    (Submodule.span_le.2 fun _ ⟨x, y, e, f, m, g, n, h⟩ => h ▸ square_mem_theta a.1.1 b.1.1 m n e) (fun e => ?_) fun c i => ?_
  · obtain ⟨f, m, u⟩ := exists_theta_ne a.1 a.even 0
    obtain ⟨g, n, v⟩ := exists_theta_ne b.1 b.even 0
    simpa [u, v] using congrFun (Submodule.span_eq_bot.1 e _ ⟨0, 0, by simp, f, m, g, n, rfl⟩) 0
  refine fun f m => (Submodule.map_span_le ..).2 ?_ (Submodule.mem_map_of_mem m)
  rintro _ ⟨x, y, e, f, m, g, n, rfl⟩
  obtain ⟨w, k⟩ := mulVec_surjective_iff_isUnit.2 b.1.isUnit ((H + H') *ᵥ A.emb c)
  have j (z) : herm H' w z = herm (H + H') (A.emb c) z := congrArg (_ ⬝ᵥ ·) k
  have t {s : Set ((ι → ℂ) → ℂ)} {f g} (c : ℂ) (m : g ∈ s) (e : c • g = f) : f ∈ Submodule.span ℂ s := e ▸ Submodule.smul_mem _ c (Submodule.subset_span m)
  refine t (Complex.exp (π * (herm H' (y + A.emb c - w) w + herm H' w w / 2 - herm (H + H') (A.emb c) (A.emb c) / 2))) ⟨x + A.emb c, y + A.emb c - w, ?_, f, m, shift H' w g,
    ⟨differentiable_shift n.1 w, fun t l => by rw [shift_comm b.1.1, n.2 t l, j, ← form, cis_two_mul_eq_one_iff.2 (i t l), one_smul]⟩, rfl⟩ (funext fun z => ?_)
  · simp only [mulVec_add, mulVec_sub, k, add_mulVec]; linear_combination e
  have j := congr(conj $(j z))
  rw [conj_herm b.1.1, conj_herm (a.add b).1.1] at j
  simp only [Pi.smul_apply, smul_eq_mul, shift_apply]
  rw [mul_left_comm (f _), ← mul_assoc, ← Complex.exp_add, herm_add_left (x := z), j]
  congr 2
  · ring
  all_goals congr 1; abel

theorem Ample.theta_mul (a : A.Ample Λ H) (b : A.Ample Λ H') (p : (H' - H).PosDef) : A.theta Λ H * A.theta Λ H' = A.theta Λ (H + H') := by
  classical
  have l : A.theta Λ H * A.theta Λ H' ≤ _ := Submodule.mul_le.2 fun f m g => mul_mem_theta m
  have := finite_theta (a.add b).1 (a.add b).even
  have := Submodule.finiteDimensional_of_le l
  refine l.antisymm (le_trans (by rw [show 2 • H + (H' - H) = H + H' by abel]) ((theta_le_span_square (a.nsmul two_pos) ⟨p, b.2.sub a.2⟩).trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨x, y, e, f, m, g, n, rfl⟩
  replace m := a.le_span_split m
  induction m using Submodule.span_induction with
  | zero => simpa [Pi.zero_def] using Submodule.zero_mem (A.theta Λ H * A.theta Λ H')
  | add _ _ _ _ u v => simpa [add_mul, Pi.add_def] using Submodule.add_mem _ u v
  | smul c _ _ u => simpa [mul_assoc, Pi.smul_def] using Submodule.smul_mem _ c u
  | mem f h =>
    obtain ⟨c, -, G, d, o, r, u, v, h⟩ := h
    have := c.1.continuous
    have := n.1.continuous
    have k (t) : (2 • H) *ᵥ t + (H' - H) *ᵥ (y + (H' - H)⁻¹ *ᵥ (2 • H) *ᵥ (x - t)) = 0 := by
      rw [mulVec_add, mulVec_mulVec _ (H' - H), mul_nonsing_inv _ p.det_pos.ne'.isUnit, one_mulVec, mulVec_sub]; linear_combination e
    have s := map_mem_closure (f := fun t z => f (z + t) * g (z + (y + (H' - H)⁻¹ *ᵥ (2 • H) *ᵥ (x - t)))) (t := (A.theta Λ H * A.theta Λ H' : Submodule ℂ _))
      (by fun_prop) (dense_ne_zero d (fun e => o (congrFun e 0)) x) fun t o => (Submodule.smul_mem_iff _ o).1 <| by
        convert Submodule.sum_mem _ (t := .univ) fun i _ => Submodule.mul_mem_mul (v i).2 (add_sub_cancel H H' ▸
          square_mem_theta a.1.1 p.1 (u i).2 n (x := 2 • t) (by rw [mulVec_smul, ← smul_mulVec]; exact k t))
        ext z; simp only [Finset.sum_apply, Pi.mul_apply, ← mul_assoc, ← Finset.sum_mul, ← h, Pi.smul_apply, smul_eq_mul]; ring
    simpa [(Submodule.closed_of_finiteDimensional _).closure_eq] using s

theorem Ample.mem_lattice (a : A.Ample Λ H) {z} (h : ∀ f ∈ A.theta Λ H, ∀ g ∈ A.theta Λ H, ∀ x, f (x + z) * g x = g (x + z) * f x) : z ∈ A.lattice Λ := by
  obtain ⟨e, d, k⟩ := exists_quotient (u := fun f : A.theta Λ H => shift H z f) (v := fun f => f) (fun f => differentiable_shift f.2.1 z) (·.2.1)
    (fun f g x => by simp [mul_assoc, h f f.2 g g.2]) fun x => by simpa using exists_theta_ne a.1 a.even x
  simp only [Subtype.forall] at k
  have b := IsZLattice.isCompact_range_of_periodic (A.lattice Λ) (‖e ·‖) d.continuous.norm <| by
    rintro x _ ⟨y, m, rfl⟩
    obtain ⟨f, t, n⟩ := exists_theta_ne a.1 a.even x
    have p (x) := norm_shift (f := f) a.1.1 (A.emb y) x
    have q (x) := norm_shift (f := f) a.1.1 z x
    simp only [t.2 y m, k f t, norm_mul, mul_assoc] at p q
    have := q (x + A.emb y)
    rw [add_right_comm, ← p, ← p, ← q] at this
    exact mul_right_cancel₀ (by simpa using n) this
  obtain ⟨c, rfl⟩ := d.exists_eq_const_of_bounded (isBounded_iff_forall_norm_le.2 (by simpa [bddAbove_def] using b.bddAbove))
  have k (f) (m : f ∈ A.theta Λ H) : shift H z f = c • f := funext (k f m)
  obtain ⟨f, m, n⟩ := exists_theta_ne a.1 a.even 0
  refine mem_lattice_of_form a.1 a.rational fun b i => cis_two_mul_eq_one_iff.1 ?_
  have e := shift_comm a.1.1 z (A.emb b) f
  rw [k _ (shift_mem_theta a.1.1 m i), ← map_smul, ← k f m] at e
  exact smul_left_injective ℂ (by simpa using fun e : f = 0 => n (congrFun e 0)) (e.symm.trans (one_smul ..).symm)

theorem Ample.exists_tangent (a : A.Ample Λ H) {v : ι → ℂ} (n : v ≠ 0) : ∃ f ∈ A.theta Λ (2 • H), f 0 = 0 ∧ fderiv ℂ f 0 v ≠ 0 := by
  by_contra! h
  have D {f : (ι → ℂ) → ℂ} (d : Differentiable ℂ f) (x t) : HasDerivAt (fun t : ℂ => f (x + t • v)) (fderiv ℂ f (x + t • v) v) t :=
    (d _).hasFDerivAt.comp_hasDerivAt t (by simpa using ((hasDerivAt_id t).smul_const v).const_add x)
  have z {f} (m : f ∈ A.theta Λ H) {x} (e : f x = 0) : fderiv ℂ f x v = 0 := by
    obtain ⟨g, k, n⟩ := exists_theta_ne a.1 a.even (-x)
    have s := add_sub_mem_theta a.1.1 m k x
    have := (D s.1 0 0).unique (((D m.1 x 0).mul (D k.1 (-x) 0)).congr_of_eventuallyEq (.of_forall fun t => by simp [add_comm, sub_eq_add_neg]))
    simpa [h _ s (by simp [e]), e, n] using this.symm
  have w {f g} (m : f ∈ A.theta Λ H) (k : g ∈ A.theta Λ H) {x} (n : g x ≠ 0) (t : ℂ) : f (x + t • v) * g x = g (x + t • v) * f x := by
    obtain ⟨r, p, b⟩ := Metric.eventually_nhds_iff_ball.1 ((D k.1 x 0).continuousAt.eventually_ne (y := 0) (by simpa using n))
    have d (t) (l : t ∈ Metric.ball (0 : ℂ) r) : HasDerivAt (fun t : ℂ => f (x + t • v) / g (x + t • v)) 0 t := by
      have := z (sub_mem (Submodule.smul_mem _ (g (x + t • v)) m) (Submodule.smul_mem _ (f (x + t • v)) k)) (x := x + t • v) (by simp [mul_comm])
      rw [(((m.1 _).hasFDerivAt.const_smul _).sub ((k.1 _).hasFDerivAt.const_smul _)).fderiv] at this
      exact ((D m.1 x t).div (D k.1 x t) (b t l)).congr_deriv (div_eq_zero_iff.2 (.inl (by simpa [mul_comm] using this)))
    refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun t _ => Differentiable.analyticAt (fun t => ((D m.1 x t).mul_const (g x)).differentiableAt) t)
      (fun t _ => Differentiable.analyticAt (fun t => ((D k.1 x t).mul_const (f x)).differentiableAt) t) ?_) t
    filter_upwards [Metric.ball_mem_nhds 0 p] with t l
    simpa [div_eq_div_iff (b t l) n, mul_comm] using Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
      (fun t l => (d t l).differentiableAt.differentiableWithinAt) (fun t l => (d t l).deriv) l (Metric.mem_ball_self p)
  have l (t : ℂ) : t • v ∈ A.lattice Λ := a.mem_lattice fun f m g k x => by
    by_cases i : g x = 0; swap; exact w m k i t
    by_cases j : f x = 0; swap; exact (w k m j t).symm
    simp [i, j]
  exact not_countable_complex (Set.countable_univ_iff.2 (Function.Injective.countable (f := fun t => (⟨_, l t⟩ : A.lattice Λ))
    fun s t e => smul_left_injective ℂ n (congrArg Subtype.val e)))

theorem Ample.exists_fderiv (a : A.Ample Λ H) (φ : Dual ℂ (ι → ℂ)) : ∃ f ∈ A.theta Λ (2 • H), f 0 = 0 ∧ ∀ v, fderiv ℂ f 0 v = φ v := by
  let S : Submodule ℂ (Dual ℂ (ι → ℂ)) :=
    { carrier := {φ | ∃ f ∈ A.theta Λ (2 • H), f 0 = 0 ∧ ∀ v, fderiv ℂ f 0 v = φ v}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨f, m, e, d⟩ ⟨g, n, e', d'⟩ => ⟨f + g, add_mem m n, by simp [e, e'], by simp [fderiv_add (m.1 0) (n.1 0), d, d']⟩
      smul_mem' := fun c _ ⟨f, m, e, d⟩ => ⟨c • f, Submodule.smul_mem _ c m, by simp [e], by simp [fderiv_const_smul (m.1 0), d]⟩ }
  refine S.span_eq.le ((Submodule.span_eq_top_of_ne_zero fun v n => ?_).ge trivial)
  obtain ⟨f, m, e, d⟩ := a.exists_tangent n
  exact ⟨(fderiv ℂ f 0).toLinearMap, ⟨f, m, e, fun _ => rfl⟩, d⟩

end Torus
end SteinbergForms.Abelian
