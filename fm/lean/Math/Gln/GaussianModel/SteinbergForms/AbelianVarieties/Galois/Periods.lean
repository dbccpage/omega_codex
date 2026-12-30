import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.GreenConjugateGrowth
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.AlgebraicRelations

noncomputable section
namespace SteinbergForms.Abelian
open Matrix Module Asymptotics Filter Topology
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

theorem contDiff_of_entire (d : Differentiable ℂ f) : ContDiff ℂ 1 f := contDiff_one_iff_fderiv.2 ⟨d, continuous_clm_apply.2 fun v => by
  convert ((hasTaylor_taylor (f := fun z : ι ⊕ Unit → ℂ => f fun i => z (.inl i) + z (.inr ()) * v i) (by fun_prop)).slice (.single () 1)).differentiable.continuous with z
  rw [(hasTaylor_taylor (by simp only [Sum.elim_inl, Sum.elim_inr]; fun_prop)).coeff_single]
  have := ((d _).hasFDerivAt.comp (0 : Unit → ℂ) (((hasFDerivAt_apply (𝕜 := ℂ) () _).smul_const v).const_add z)).fderiv
  exact (congr($this (Pi.single () 1)).trans (by simp)).symm⟩

theorem eventually_eq_root {X : Type} {l : Filter X} (p : Polynomial (MvPolynomial ι ℂ)) {x : X → ι → ℂ} {y y' : X → ℂ} {a b} (u : Tendsto x l (𝓝 a))
    (v : Tendsto y l (𝓝 b)) (w : Tendsto y' l (𝓝 b)) (n : p.derivative.eval₂ (MvPolynomial.eval a) b ≠ 0)
    (e : ∀ᶠ t in l, p.eval₂ (MvPolynomial.eval (x t)) (y t) = p.eval₂ (MvPolynomial.eval (x t)) (y' t)) : y =ᶠ[l] y' := by
  obtain ⟨q, c, d, k⟩ : ∃ q : (ι → ℂ) × ℂ × ℂ → ℂ, Continuous q ∧ q (a, b, b) = p.derivative.eval₂ (MvPolynomial.eval a) b ∧
      ∀ x y y', q (x, y, y') * (y - y') = p.eval₂ (MvPolynomial.eval x) y - p.eval₂ (MvPolynomial.eval x) y' := by
    clear n e
    induction p using Polynomial.induction_on' with
    | add _ _ u v =>
      obtain ⟨q, c, d, k⟩ := u; obtain ⟨q', c', d', k'⟩ := v
      exact ⟨q + q', c.add c', by simp [d, d'], by simp [add_mul, k, k', sub_add_sub_comm]⟩
    | monomial n r =>
      have := r.continuous_eval
      exact ⟨fun x => r.eval x.1 * ∑ i ∈ .range n, x.2.1 ^ i * x.2.2 ^ (n - 1 - i), by fun_prop,
        by simp [geom_sum₂_self, Polynomial.derivative_monomial, mul_assoc], fun _ _ _ => by rw [mul_assoc, geom_sum₂_mul]; simp [mul_sub]⟩
  filter_upwards [e, ((c.tendsto _).comp (u.prodMk_nhds (v.prodMk_nhds w))).eventually_ne (d ▸ n)] with t e n
  exact sub_eq_zero.1 ((mul_eq_zero_iff_left n).1 ((k ..).trans (sub_eq_zero.2 e)))

variable (σ A Λ H) in
def Same (P Q : V × (ι → ℂ)) : Prop := ∃ c, ∀ f ∈ A.theta Λ H, ev H σ A f P = c * ev H σ A f Q

variable [Λ.IsLattice ℚ] {P Q R : V × (ι → ℂ)}

theorem Same.trans : Same σ A Λ H P Q → Same σ A Λ H Q R → Same σ A Λ H P R := fun ⟨c, u⟩ ⟨d, v⟩ => ⟨c * d, fun f m => by rw [u f m, v f m, mul_assoc]⟩

theorem Same.two (h : Same σ A Λ H P Q) (a : A.Ample Λ H) : Same σ A Λ (2 • H) P Q := by
  obtain ⟨c, h⟩ := h
  refine ⟨c * c, fun f m => ?_⟩
  replace m := a.theta_sq.ge m
  induction m using Submodule.mul_induction_on' with
  | mem_mul_mem f m g n => rw [ev_two a m n, ev_two a m n, h f m, h g n]; ring
  | add f m g n u v => simp only [ev_add (a.nsmul two_pos) (a.theta_sq.le m) (a.theta_sq.le n), u, v, mul_add]

theorem Same.add (h : Same σ A Λ H P Q) (a : A.Ample Λ H) (R) : Same σ A Λ H (P + R) (Q + R) := by
  obtain ⟨c, h⟩ := h.two a
  obtain ⟨g, m, n⟩ := exists_ev_ne a σ (P - R)
  refine ⟨c * ev H σ A g (Q - R) / ev H σ A g (P - R), fun f k => ?_⟩
  obtain ⟨r, u, v, e⟩ := ev_addition (σ := σ) a k m
  rw [div_mul_eq_mul_div, eq_div_iff n, mul_right_comm, mul_assoc, e, e]; simp only [h _ (u _).2, Finset.mul_sum, mul_assoc]

theorem Same.change (h : Same σ A Λ H P Q) (a : A.Ample Λ H) (b : A.Ample Λ H') : Same σ A Λ H' P Q := by
  have p (k : ℕ) : Same σ A Λ (2 ^ k • H) P Q := by
    induction k with
    | zero => simpa using h
    | succ k h => rw [pow_succ', mul_smul]; exact h.two (a.nsmul (by positivity))
  obtain ⟨k, t⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (a.eventually_sub b.1.1 b.2)).exists
  obtain ⟨c, h⟩ := p k
  obtain ⟨g, m, n⟩ := exists_ev_ne t σ P
  refine ⟨c * ev (2 ^ k • H - H') σ A g Q / ev (2 ^ k • H - H') σ A g P, fun f l => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff n, mul_comm, mul_assoc, ← ev_mul t b m l, ← ev_mul t b m l, sub_add_cancel]
  exact h _ (by simpa only [sub_add_cancel] using mul_mem_theta m l)

theorem same_of_span (a : A.Ample Λ H) {s} (e : .span ℂ s = A.theta Λ H) (c) (h : ∀ f ∈ s, ev H σ A f P = c * ev H σ A f Q) : Same σ A Λ H P Q := ⟨c, fun f m => by
  replace m := e.ge m
  induction m using Submodule.span_induction with
  | mem f m => exact h f m
  | zero => simp
  | add _ _ m n u v => simp only [ev_add a (e.le m) (e.le n), u, v, mul_add]
  | smul _ _ m u => simp only [ev_smul a (e.le m), u, mul_left_comm]⟩

variable (σ A Λ) in
def periods : AddSubgroup (V × (ι → ℂ)) where
  carrier := {P | ∀ H, A.Ample Λ H → Same σ A Λ H P 0}
  zero_mem' _ _ := ⟨1, by simp⟩
  add_mem' p q H a := ((p H a).add a _).trans (by simpa using q H a)
  neg_mem' {P} p H a := by
    obtain ⟨c, h⟩ := (p H a).add a (-P)
    obtain ⟨g, m, n⟩ := exists_ev_ne a σ 0
    simp only [add_neg_cancel, zero_add] at h
    exact ⟨c⁻¹, fun f k => by rw [h f k, inv_mul_cancel_left₀ (left_ne_zero_of_mul (h g m ▸ n))]⟩

theorem same_iff (a : A.Ample Λ H) : Same σ A Λ H P Q ↔ P - Q ∈ periods σ A Λ :=
  ⟨fun h _ b => by simpa [sub_eq_add_neg] using (h.add a (-Q)).change a b, fun h => by simpa using (h H a).add a Q⟩

theorem exists_chart (σ) (a : A.Ample Λ H) : ∃ g ∈ A.theta Λ (2 • H), ∃ (x : ι → A.theta Λ (2 • H)) (e : OpenPartialHomeomorph (ι → ℂ) (ι → ℂ)),
    ev (2 • H) σ A g 0 ≠ 0 ∧ 0 ∈ e.source ∧ ∀ z i, e z i = ev (2 • H) σ A (x i) (0, z) / ev (2 • H) σ A g (0, z) := by
  classical
  have b := a.nsmul two_pos
  obtain ⟨g, m, n⟩ := exists_ev_ne b σ 0
  choose x k z d using fun i => a.exists_fderiv (g 0 • .proj i)
  have u (i) := conj_theta σ b (k i)
  have v := conj_theta σ b m
  have o : twist σ g 0 ≠ 0 := by simpa [ev] using n
  have s : HasStrictFDerivAt (fun z i => twist σ (x i) z * (twist σ g z)⁻¹) (ContinuousLinearEquiv.refl ℂ (ι → ℂ)).toContinuousLinearMap 0 := hasStrictFDerivAt_pi'' fun i => by
    refine ((((contDiff_of_entire (u i).right).contDiffAt.hasStrictFDerivAt one_ne_zero).mul
      (((contDiff_of_entire v.right).contDiffAt.inv o).hasStrictFDerivAt one_ne_zero))).congr_fderiv (ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ ι).ext fun j => ?_))
    have e := (hasTaylor_taylor (u i).right).coeff_single j
    rw [(u i).taylor_eq, MvPowerSeries.coeff_map, (hasTaylor_taylor (k i).1).coeff_single, d] at e
    simp [(u i).value, z, ← e, ← v.value, Pi.single_apply, apply_ite σ, o]
  exact ⟨g, m, fun i => ⟨_, k i⟩, s.toOpenPartialHomeomorph, n, s.mem_toOpenPartialHomeomorph_source, fun z i => by simp [ev_origin, div_eq_mul_inv]⟩

theorem eventually_periods (σ) (a : A.Ample Λ H) : ∀ᶠ z in 𝓝 0, (0, z) ∈ periods σ A Λ → z = 0 := by
  obtain ⟨g, m, x, e, n, s, h⟩ := exists_chart σ a
  filter_upwards [e.open_source.mem_nhds s] with z t p
  obtain ⟨c, k⟩ := p _ (a.nsmul two_pos)
  obtain ⟨f, l, n⟩ := exists_ev_ne (a.nsmul two_pos) σ (0, z)
  exact e.injOn t s (funext fun i => by rw [h, h, k _ m, k _ (x i).2, mul_div_mul_left _ _ (left_ne_zero_of_mul (k f l ▸ n))]; rfl)

theorem exists_open (σ) (a : A.Ample Λ H) : ∃ z₀, ∀ {X : Type} (l : Filter X) (P : X → V × (ι → ℂ)) (c : X → ℂ),
    (∀ f ∈ A.theta Λ (2 • H), Tendsto (fun t => c t * ev (2 • H) σ A f (P t)) l (𝓝 (ev (2 • H) σ A f (0, z₀)))) →
      ∀ᶠ t in l, ∃ z, ‖z - z₀‖ < 1 ∧ P t - (0, z) ∈ periods σ A Λ := by
  obtain ⟨g, m, x, e, n, s, h⟩ := exists_chart σ a
  replace a := a.nsmul two_pos
  generalize 2 • H = H at a m x n h ⊢
  let U := {P // ev H σ A g P ≠ 0}
  let r (f) (P : V × (ι → ℂ)) := ev H σ A f P / ev H σ A g P
  have b (k : ℕ) := a.nsmul k.succ_pos
  let φ (k : ℕ) : A.theta Λ ((k + 1) • H) →ₛₗ[σ.toRingHom] U → ℂ :=
    ⟨⟨fun f P => ev ((k + 1) • H) σ A f P / ev H σ A g P ^ (k + 1), fun f f' => funext fun P => by rw [Submodule.coe_add, ev_add (b k) f.2 f'.2]; exact add_div ..⟩,
      fun c f => funext fun P => by dsimp only; rw [Submodule.coe_smul, ev_smul (b k) f.2]; exact mul_div_assoc ..⟩
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have t {f} (m : f ∈ A.theta Λ H) := (conj_ev (σ := σ) a m 0).right.continuous
  let O := e.source ∩ {z | ev H σ A g (0, z) ≠ 0}
  have o : IsOpen O := e.open_source.inter (isOpen_ne_fun (t m) continuous_const)
  have E (q : MvPolynomial ι ℂ) (P : U) : q.aeval (fun i (P : U) => r (x i) P) P = q.eval fun i => r (x i) P := by
    exact MvPolynomial.comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ : U => ℂ) P) q
  replace h (z) : e z = fun i => r (x i) (0, z) := funext (h z)
  have k (f) (k : f ∈ A.theta Λ H) : ∃ p : Polynomial (MvPolynomial ι ℂ), (∀ P : U, p.eval₂ (MvPolynomial.eval fun i => r (x i) P) (r f P) = 0) ∧
      ∀ᶠ z in residual _, z ∈ O → p.derivative.eval₂ (MvPolynomial.eval (e z)) (r f (0, z)) ≠ 0 := by
    have mul {f} (n : f ∈ A.theta Λ H) (k u) : u ∈ (φ k).range → u * (fun P : U => r f P) ∈ (φ (k + 1)).range := fun ⟨v, e⟩ =>
      ⟨⟨v * f, succ_nsmul H _ ▸ mul_mem_theta v.2 n⟩, e ▸ funext fun P => by
        change ev _ σ A (v * f) P / _ = _ / _ * (_ / _); rw [div_mul_div_comm, ← ev_mul (b k) a v.2 n, ← succ_nsmul, ← pow_succ]⟩
    have fin (k) := finite_theta (b k).1 (b k).even
    have sp (k) : (φ k).range = .span ℂ (Set.range (φ k ∘ finBasis ℂ _)) := by rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top]
    obtain ⟨p, z, d, j, u, v⟩ := exists_simple (fun k => (φ k).range) (fun k => sp k ▸ .span_of_finite _ (Set.finite_range _)) (c := A.vol Λ H)
      (fun k => by rw [sp]; exact (Nat.cast_le.2 (finrank_range_le_card _)).trans (by rw [Fintype.card_fin, finrank_theta (b k).1 (b k).even, vol_nsmul]; simp))
      ⟨⟨g, by simpa using m⟩, funext fun P => by change _ / _ = (1 : ℂ); simp [P.2]⟩ (monotone_nat_of_le_succ fun k u n => by convert mul m k u n; ext P; simp [r, P.2])
      (x := fun i (P : U) => r (x i) P) (y := fun P : U => r f P) (algebraicIndependent_iff.2 fun q z => MvPolynomial.funext fun w => by
        refine ((AnalyticOnNhd.eval_mvPolynomial q).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (z₀ := e 0) trivial ?_ trivial).trans (by simp)
        rw [← e.map_nhds_eq s]; filter_upwards [image_mem_map (o.mem_nhds ⟨s, n⟩)]
        rintro _ ⟨w, m, rfl⟩; rw [h]; exact (E q ⟨_, m.2⟩).symm.trans (congrFun z _))
      fun j i => i.rec (mul k j) fun i => mul (x i).2 j
    have F (p : Polynomial (MvPolynomial ι ℂ)) (P : U) : p.eval₂ (MvPolynomial.aeval fun i (P : U) => r (x i) P).toRingHom (fun P : U => r f P) P =
        p.eval₂ (MvPolynomial.eval fun i => r (x i) P) (r f P) :=
      (Polynomial.hom_eval₂ (p := p) (g := Pi.evalRingHom (fun _ : U => ℂ) P) ..).trans (congrArg (p.eval₂ · _) (RingHom.ext (E · P)))
    have c := conj_theta σ (b j) u.2
    refine ⟨p, fun P => (F p P).symm.trans (congrFun z P), mem_of_superset (residual_of_dense_open (isOpen_ne_fun c.right.continuous continuous_const)
      (dense_ne_zero c.right (c.ne_zero fun e => d (by rw [← v, show u = 0 from Subtype.ext e, map_zero])))) fun w n m => ?_⟩
    rw [h, ← F _ ⟨_, m.2⟩, ← v]; exact div_ne_zero (by rwa [ev_origin]) (pow_ne_zero _ m.2)
  choose! p root gen using k
  obtain ⟨z, u, v⟩ := (dense_of_mem_residual ((eventually_all_finset _).2 fun f m => gen f (mem_of_gens a m))).exists_mem_open o ⟨0, s, n⟩
  refine ⟨z, fun l P c T => ?_⟩
  have N := (T g m).eventually_ne v.2
  have R {f} (k : f ∈ A.theta Λ H) : Tendsto (fun t => r f (P t)) l (𝓝 (r f (0, z))) :=
    ((T f k).div (T g m) v.2).congr' (N.mono fun t n => mul_div_mul_left _ _ (left_ne_zero_of_mul n))
  have X : Tendsto (fun t i => r (x i) (P t)) l (𝓝 (e z)) := h z ▸ tendsto_pi_nhds.2 fun i => R (x i).2
  have Z := (e.tendsto_symm v.1).comp X
  have I := Z.eventually (o.mem_nhds v)
  filter_upwards [N, I, Z.eventually (eventually_norm_sub_lt z one_pos), (eventually_all_finset _).2 fun f k =>
    eventually_eq_root (p f) X (R (mem_of_gens a k)) ((((t (mem_of_gens a k)).tendsto z).div ((t m).tendsto z) v.2).comp Z) (u f k v) (by
      filter_upwards [N, I, X.eventually (e.eventually_right_inverse' v.1)] with t n i j
      have := root f (mem_of_gens a k) ⟨_, i.2⟩
      simp only [← h, Function.comp_apply, j] at this
      exact (root f (mem_of_gens a k) ⟨_, right_ne_zero_of_mul n⟩).trans this.symm)] with t n i j k
  refine ⟨_, j, (same_iff a).1 (same_of_span a (span_gens a) (ev H σ A g (P t) / ev H σ A g (0, e.symm fun i => r (x i) (P t))) fun f m => ?_)⟩
  rw [div_mul_comm]; exact (div_eq_iff (right_ne_zero_of_mul n)).1 (k f m)

theorem exists_close (σ) (a : A.Ample Λ H) (P : ℕ → V × (ι → ℂ)) : ∃ j k z, j < k ∧ ‖z‖ < 1 ∧ P k - P j - (0, z) ∈ periods σ A Λ := by
  obtain ⟨z, h⟩ := exists_open σ a
  replace a := a.nsmul two_pos
  generalize 2 • H = H at a h
  let l := hyperfilter ℕ
  let X (j) := (0, z) - P j
  let w (P) : ℂ := (size σ A Λ H P ^ 2 : ℝ)
  have lim (P : ℕ → _) (f : A.theta Λ (2 • H)) : ∃ c, Tendsto (fun k => ev (2 • H) σ A f (P k) / w (P k)) l (𝓝 c) := by
    obtain ⟨c, b⟩ := isBigO_top.1 (ev_isBigO_sq (σ := σ) (p := P) a f.2)
    obtain ⟨c, -, t⟩ := (isCompact_closedBall (0 : ℂ) c).ultrafilter_le_nhds' (l.map fun k => ev (2 • H) σ A f (P k) / w (P k)) <| univ_mem' (f := l.toFilter) fun k =>
      mem_closedBall_zero_iff.2 <| by
      simpa [w, div_le_iff₀ (sq_pos_iff.2 (size_ne a _))] using b k
    exact ⟨c, t⟩
  choose L lim using lim
  have key {f g} (m : f ∈ A.theta Λ H) (n : g ∈ A.theta Λ H) : ∃ c, ∀ {T : Type} {F : Filter T} (j k : T → ℕ), Tendsto j F l → Tendsto k F l →
      Tendsto (fun t => ev H σ A g (P (k t) - X (j t)) / (w (P (k t)) * w (X (j t))) * ev H σ A f (P (k t) + X (j t))) F (𝓝 c) := by
    obtain ⟨r, u, v, e⟩ := ev_addition (σ := σ) a m n
    exact ⟨_, fun j k s t => (tendsto_finsetSum .univ fun i _ => ((lim P (u i)).comp t).mul ((lim X (v i)).comp s)).congr fun t => by
      rw [mul_comm (_ / _), ← mul_div_assoc, e, Finset.sum_div]; simp only [Function.comp, div_mul_div_comm]⟩
  have dia (g) (n : g ∈ A.theta Λ H) : ∃ d, Tendsto (fun k => ev H σ A g (P k - X k) / (w (P k) * w (X k))) l (𝓝 d) := by
    obtain ⟨f, m, o⟩ := exists_ev_ne a σ (0, z)
    obtain ⟨c, t⟩ := key m n
    exact ⟨_, ((t id id tendsto_id tendsto_id).div_const (ev H σ A f (0, z))).congr (by simp [X, o])⟩
  choose! d dia using dia
  obtain ⟨g, m, n⟩ : ∃ g ∈ A.theta Λ H, d g ≠ 0 := by
    by_contra! e
    obtain ⟨c, b⟩ := isBigO_top.1 (size_le_add_sub (σ := σ) (p := P) (q := X) a)
    have := (tendsto_finsetSum (gens A Λ H) fun g m => (e g (mem_of_gens a m) ▸ dia g (mem_of_gens a m)).norm).const_mul (c * size σ A Λ H (0, z))
    refine one_pos.not_ge ((ge_of_tendsto' this fun k => ?_).trans (by simp))
    simp only [norm_div, ← Finset.sum_div, ← mul_div_assoc]
    rw [one_le_div (by simp [w, size_ne a, sq_pos_iff]), ← size]
    simpa [w, X, mul_pow, abs_of_nonneg (size_nonneg _), mul_assoc] using b k
  obtain ⟨j, t⟩ := (h (l ×ˢ l : Filter _) (fun t => P t.2 + X t.1) (fun t => (d g)⁻¹ * (ev H σ A g (P t.2 - X t.1) / (w (P t.2) * w (X t.1)))) fun f k => by
    obtain ⟨c, t⟩ := key k m
    obtain rfl := tendsto_nhds_unique (t id id tendsto_id tendsto_id) (((dia g m).mul_const (ev H σ A f (0, z))).congr (by simp [X]))
    simpa only [mul_assoc, inv_mul_cancel_left₀ n] using (t _ _ tendsto_fst tendsto_snd).const_mul (d g)⁻¹).curry.exists
  obtain ⟨k, ⟨y, b, p⟩, q⟩ := (t.and (Nat.hyperfilter_le_atTop (eventually_gt_atTop j))).exists
  exact ⟨j, k, _, q, b, by convert p using 1; ext1 <;> simp [X] <;> abel⟩

variable [A.HasCM]

theorem exists_period (σ) (b : V) : ∃ z, (b, -z) ∈ periods σ A Λ := by
  obtain ⟨H, a⟩ := A.exists_ample Λ
  let S := (periods σ A Λ).map (.fst ..)
  have : Finite (V ⧸ S) := by
    by_contra! h
    obtain ⟨j, k, z, l, -, m⟩ := exists_close σ a fun k => ((h.natEmbedding _ k).out, 0)
    exact l.ne' ((h.natEmbedding).injective (by simpa using QuotientAddGroup.eq_iff_sub_mem.2 (show _ - _ ∈ S from ⟨_, m, sub_zero _⟩)))
  obtain ⟨P, m, e : P.1 = _⟩ := S.nsmul_index_mem ((S.index : ℚ)⁻¹ • b)
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by simpa using S.index_ne_zero_of_finite)] at e
  exact ⟨-P.2, by simpa [← e] using m⟩

variable (σ A Λ) in
def periodLattice : Submodule ℤ (ι → ℂ) := ((periods σ A Λ).comap (.inr ..)).toIntSubmodule

theorem mem_periodLattice {z} : z ∈ periodLattice σ A Λ ↔ (0, z) ∈ periods σ A Λ := Iff.rfl

instance : DiscreteTopology (periodLattice σ A Λ) := by
  obtain ⟨H, a⟩ := A.exists_ample Λ
  refine discreteTopology_of_isOpen_singleton_zero (isOpen_iff_mem_nhds.2 ?_)
  rintro _ rfl
  exact ((continuous_subtype_val.tendsto (0 : periodLattice σ A Λ)).eventually (eventually_periods σ a)).mono fun z h => Subtype.ext (h z.2)

instance : IsZLattice ℝ (periodLattice σ A Λ) := ⟨by
  obtain ⟨H, a⟩ := A.exists_ample Λ
  by_contra h
  obtain ⟨φ, n, l⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top h)
  obtain ⟨c, p, b⟩ := φ.toContinuousLinearMap.bound
  obtain ⟨v, e⟩ := φ.surjective n c
  obtain ⟨j, k, z, q, r, m⟩ := exists_close σ a fun k => (0, (k : ℝ) • v)
  have := l (Submodule.subset_span (mem_periodLattice.2 (by simpa using m)))
  have t := (le_abs_self _).trans (b z)
  have q : (j + 1 : ℝ) ≤ k := by exact_mod_cast q
  simp [e] at this t; nlinarith⟩

end Galois
end SteinbergForms.Abelian
