import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.ThickGraph
import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.ConjugatePoints
import Gln.GaussianModel.Varieties.Fibre.PermutationGraphs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent Contract Weil Weil.Super Generic
open Jets (rlen)

variable {A F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [FaithfulSMul A Qbar] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]
  {P : Factor} {m : ℕ} [OpField F] [Algebra Qbar F] [IsHard (lin F)] [AlgClosed F] {γ : Germs F R} [γ.HasModels] [NeZero m] {X : Variety A} [e : Embedded X (P.power m)] [Jets.Base X]

variable (γ) in
structure IsFinite (v : Place A) (p j : ℕ) [Fact p.Prime] (s : Set Qbar) : Prop where
  pos : j ≠ 0
  q : v.q = p ^ j
  scale : Tendsto v.N v.filter (γ.filter.map γ.n)
  field : ∃ _ : Algebra A (ZMod p), IsResidue (ZMod p) (p : A)
  out : ∃ (Λ : Type) (_ : Ring Λ) (_ : BigLength Λ) (Q : v.Value Λ), Q.op v.π = 0 ∧ moduleLength Λ Q = 1 ∧
    ∀ h > (0 : ℝ), Null Q (p ^ ⌈h * v.N ·⌉₊) ∧ ∀ x ∈ s, IsIntegral ℤ x → Null Q ((v.conj x ^ p ^ j - x) ^ ⌈h * v.N ·⌉₊)

theorem eventually_coprime {x : Qbar} (ne : x ≠ 0) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (R : Subalgebra A Qbar) (m : x ∈ R), IsCoprime (⟨x, m⟩ : R) p := by
  obtain ⟨f, n, z⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero ne)
  refine (eventually_gt_atTop (f.coeff 0).natAbs).mono fun p l prime R m => ?_
  have := (Int.isCoprime_iff_nat_coprime (a := f.coeff 0) (b := p)).2 (Nat.coprime_of_lt_prime (by simpa) l prime).symm |>.intCast (R := R)
  refine .of_isCoprime_of_dvd_left (by simpa using this) ?_
  simpa [show Polynomial.aeval (⟨x, m⟩ : R) f = 0 from Subtype.ext ((Polynomial.aeval_algebraMap_apply Qbar (⟨x, m⟩ : R) f).symm.trans z)] using
    map_dvd (Polynomial.aeval (⟨x, m⟩ : R)) (Polynomial.X_dvd_sub_C (p := f))

theorem conj_trace {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (J : V →ₗ⋆[ℂ] V) (bij : Bijective J) {f : End ℂ V} (h : ∀ x, f (J x) = J (f x)) :
    starRingEnd ℂ (f.trace ℂ V) = f.trace ℂ V := by
  let e := LinearEquiv.ofBijective J bij
  let b := finBasis ℂ V
  let ℓ (i) : Dual ℂ V := ⟨⟨fun x => starRingEnd ℂ (b.repr (e.symm x) i), by simp⟩, by simp [e.symm.map_smulₛₗ]⟩
  have back (x : V) : e.symm (J x) = x := e.symm_apply_apply x
  have : f = ∑ i, (ℓ i).smulRight (J (f (b i))) := LinearMap.ext <| bij.2.forall.2 fun x => by
    simpa [ℓ, back, h, -Basis.sum_repr] using congr(J (f $((b.sum_repr x).symm)))
  conv_rhs => rw [this]
  simp [ℓ, back, LinearMap.trace_eq_matrix_trace ℂ b f, Matrix.trace, LinearMap.toMatrix_apply]

open CategoryTheory CartesianMonoidalCategory in
set_option maxHeartbeats 600000 in
theorem trace_of_finite (C : Variety A) [Embedded C (curve.blocks false)] [Jets.Base C] (g : Good (X.prod X) γ Sum.isLeft curve) (const) (c : Equiv.Perm (Fin m) → ℝ)
    (gen : General A ((P.power m).prod (P.power m))) (spans : Spans g const) [Transfer.Rational A] (top : ↑g.filter ≤ (atTop : Filter ℕ))
    {p j : ℕ → ℕ} [∀ t, Fact (p t).Prime] (large : Tendsto p g.filter atTop)
    (finite : ∀ s : Set Qbar, s.Finite → ∀ᶠ t in g.filter, IsFinite γ (g.v t) (p t) (j t) s) {β : ℕ → ℝ} (h : ∀ ℓ : Dual ℂ ((super γ).A (square P m)),
      (fun t => ℓ (immanant (H.kernel ((symmetry (g.symmetry t) (const t)).onH (X := obj P)).toLinearMap).even (c ·⁻¹) (snd .. ≫ proj P ·) (fst .. ≫ proj P ·))) =O[g.filter] β) :
    (fun t => ∑ σ, c σ * ((twisted (AlgebraicClosure (ZMod (p t))) P (p t ^ j t) σ).ncard -
      (Young.cyc (fun n => H.str (((symmetry (g.symmetry t) (const t)).onH (X := obj P)).toLinearMap ^ n)) σ).re)) =o[g.filter] β := .of_bound fun ε pos => by
  have := Fact.mk top
  obtain ⟨δ, hδ, main⟩ := exists_trace C g const c gen spans h pos
  obtain ⟨o, wide⟩ := exists_wide X
  obtain ⟨a, roomy, lo⟩ := ((eventually_roomy (X.prod X)).and (eventually_ge_atTop o)).exists
  obtain ⟨a', ⟨b, lb, T, hT, main⟩, la⟩ := (main.and (eventually_gt_atTop (2 * a + 2 * (m * P.d) + 2))).exists
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ b by omega)
  let z (w : T × Fin m × P.Var) := w.1.1.1.eval ((((P.power m).embedded Qbar).system w.2.1).val w.2.2)
  have : Algebra.IsAlgebraic ℤ Qbar := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩
  classical
  obtain ⟨d, ne, int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (univ.image z)
  replace int (w) := int _ (mem_image_of_mem z (mem_univ w))
  choose k hk using fun w : T × Fin m => exists_notMem (((P.power m).embedded Qbar).system w.2) w.1.1.1.pt
  filter_upwards [main, finite _ (Set.finite_range (d • z ·)), large.eventually <| eventually_all.2 fun w : T × Fin m => eventually_coprime (A := A) (x := d • z (w.1, w.2, k w))
    (smul_ne_zero ne (mt (w.1.1.1.mem_pt (System.mem ..)).2 (hk w)))] with t main ⟨nj, q, scale, ⟨_, res⟩, Λ, _, _, Q, kill, one, null⟩ unit
  have sc : (g.v t).scale (S := (P.power m).prod (P.power m)) Sum.isLeft = Sum.elim (fun _ => p t ^ j t) 1 := funext fun | .inl _ => q | .inr _ => rfl
  have hu : (g.L t).u = ((g.v t).N · • Sum.elim (fun _ => p t ^ j t) 1) := funext₂ fun n k => by rw [(g.isUnitLayout_at_each_place t).u, sc, mul_comm]; cases k <;> rfl
  have scalar (x : A) : Q.scalar (algebraMap A _ x) = (action Q .one).op fun _ => x • 1 := congrArg Q.op (((g.v t).mat_const x).symm.trans (congrArg ((g.v t).mat .one) (by ext; simp)))
  let Y := (P.power m).var (ZMod (p t))
  obtain ⟨bad, count, tight⟩ := exists_tight X Y hu (g.v t).tendsto_N res fun h l => Null.kills scalar (by simpa using (null h l).1) _
  simp only [mul_sub, sum_sub_distrib]
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨D, r, hD, hr, main⟩ := main η pos
  generalize ∑ σ, c σ * (Young.cyc _ σ : ℂ).re = tr at main ⊢
  suffices ∀ x ∉ bad, x < δ → 0 < x ∧ (∀ v ∈ T, ∑ i, v.2 i < x) →
      |(x / δ) ^ (m * P.d) * ∑ σ, c σ * (twisted (AlgebraicClosure (ZMod (p t))) P (p t ^ j t) σ).ncard - tr| ≤ ε * |β t| + η by
    refine le_of_tendsto_of_frequently (x := 𝓝 δ) ((((continuous_id.div_const δ).pow (m * P.d)).mul_const
      (∑ σ, c σ * (twisted (AlgebraicClosure (ZMod (p t))) P (p t ^ j t) σ).ncard) |>.sub (continuous_const (y := tr))).abs.tendsto' _ _ (by simp [hδ.1.ne'])) <| frequently_iff.2 fun {U} near => ?_
    obtain ⟨l, lt, sub⟩ := exists_Ioc_subset_of_mem_nhds (inter_mem near ((eventually_gt_nhds hδ.1).and (T.eventually_all.2 fun v k => eventually_gt_nhds (hT v k).2))) (exists_lt δ)
    obtain ⟨x, good, k⟩ := (count.dense_compl ℝ).exists_between lt
    exact ⟨x, (sub ⟨k.1, k.2.le⟩).1, this x good k.2 (sub ⟨k.1, k.2.le⟩).2⟩
  rintro x good lt ⟨px, marks⟩
  have hx : x ∈ Set.Ioc 0 1 := ⟨px, lt.le.trans hδ.2⟩
  obtain ⟨dim, tight⟩ := tight x ⟨hx, good⟩
  have graded := graded_times (g.L t) Q (fun i => e.graph (p t ^ j t) 1 ^ ⌈x * (g.v t).N i⌉₊) one kill
  convert main Q _ kill one ⟨graded, fun _ _ k a t => Fibre.mem_top _ Q (Action.span_mono _ (fun _ => inf_le_left) (k a t))⟩ fun n l => ⟨?_, fun s mem => ?_, ?_⟩ using 3
  · have val (w hw σ y hy) := jets_graph X Y hu (g.v t).tendsto_N res one nj scale (tight (b + a) (by omega)) hx (by omega) (g.v t).pos roomy wide lo gen
      (fun d l => le_trans (by omega) (hD.letters w hw d l)) (lt_of_lt_of_le (by omega) (hD.long w hw)) σ (hr.mem y hy)
    simp only [map_sum, map_smul, sc, Ord.jets_graph, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_congr rfl fun w hw => sum_congr rfl fun y hy => by rw [val w hw σ y hy]]
    simp only [smul_eq_mul, ← mul_sum, ← mul_assoc (r _), ← sum_mul, ← mul_div_assoc (r _), ← sum_div]
    rw [show ∑ i ∈ D.support, D i = _ from hD.sum, show ∑ i ∈ r.support, r i * i ^ (m * P.d) = _ from hr.sum, q]
    have := hδ.1; have := NeZero.pos (p t)
    simp only [div_pow]; push_cast; field_simp
  · exact (degreeDefect_times_nonpos one res (fun c _ => tight c (by omega)) <| (eventually_good X Y hu (g.v t).tendsto_N (d := n) (by omega) 0).mono fun i h => by
      simpa only [Embedded.unit_nought, sub_zero] using h.2 x hx.2).antisymm (graded.degreeDefect_nonneg _)
  · refine Local.Value.mem_sol.2 ⟨fun a => Fibre.mem_top _ Q (Action.span_mono _ (fun _ => inf_le_left) (mem a trivial)), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    let O := Algebra.adjoin A (.range (Sum.elim (d • z ·) ((g.v t).conj <| d • z ·)))
    have := times_le_mark scalar X (σ := (g.v t).conj) hu (funext fun k => ((g.isUnitLayout_at_each_place t).conj k).trans (by cases k <;> rfl)) (g.v t).tendsto_N (R := O)
      (fg_adjoin_of_finite (Set.finite_range _) (Set.forall_mem_range.2 (Sum.rec (int · |>.tower_top) fun w => ((int w).map (g.v t).conj.toRingHom.toIntAlgHom).tower_top)))
      (fun k a => ⟨d • z (⟨v, hv⟩, k, a), Algebra.subset_adjoin ⟨.inl _, rfl⟩⟩) (fun k a => ⟨_, Algebra.subset_adjoin ⟨.inr (⟨v, hv⟩, k, a), rfl⟩⟩) (fun _ _ => rfl)
      (fun k => ⟨_, unit (⟨v, hv⟩, k) Fact.out O _⟩) (fun h l => ⟨(null h l).1, fun _ _ => (null h l).2 _ ⟨_, rfl⟩ (int _)⟩) (hT v hv).1 (marks v hv)
      (fun k => {f | MvPolynomial.eval (fun a => z (⟨v, hv⟩, k.elim id id, a)) f = 0}) (fun _ _ _ => by simp; ring) n mem
    convert! Submodule.mem_comap.1 this using 2
    · have l (i a) : (Embedded.system (X := ((P.power m).var Qbar).prod ((P.power m).var Qbar)) Embedded.prod i).val a = _ := MvPolynomial.aeval_X ..
      funext k; cases k <;> simp only [Jets.coordsMark, comp_def, l] <;> simp [z, Coords.map] <;> congr! 6 <;> erw [Algebra.TensorProduct.productMap_apply_tmul] <;> simp <;> rfl
    · ext; simp [Local.Value.form]
  · rw [(tight n (by omega)).rlen one res]
    exact (exists_le_rlen_thickGraph X Y hu (g.v t).tendsto_N res one nj scale (tight n (by omega)) lt.le hδ.2 wide (by omega)).imp fun _ => id

end GaussianVarieties.Fibre
