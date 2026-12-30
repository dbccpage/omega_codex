import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.PullbackFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.GlobalClass

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Generic
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Hecke NumberField Filter Topology Fibres
open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (Inside IsFinite on)
open FormsAsCovers.Infinity.True (void void_sum mem_void)
open MvPolynomial (X supported rename)
variable {P : Type}

theorem eq_one_add {A : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A] {x y : A} {c : ℝ} (nil : IsNilpotent x) (sq : y ^ 2 = 0) (log : Grand.GradedComplexes.nilLog (1 - x) = -(-c • y)) :
    1 - x = 1 + c • y := by
  rw [← (Grand.GradedComplexes.nilLog_spec (u := 1 - x) (by simpa using nil)).2, log, neg_smul, neg_neg,
    IsNilpotent.exp_eq_sum (k := 2) (by rw [Algebra.smul_def, mul_pow, sq, mul_zero])]
  simp [Finset.sum_range_succ]

theorem twist_eq_add {T : Sheaves P} {Q a t M u} (q : T.IsThick Q) (test : T.IsTest Q a t) (m : Q M) (div : u ∈ T.Div) (sq : X u ^ 2 ∈ q.null) (c : ℝ) :
    t (T.twist (c • u) M) = t M + c * T.op (X u) t M := by
  obtain ⟨A, _, _, π, eq⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (π : T.Ring →ₐ[ℝ] A), ∀ x y, π x = π y ↔ x - y ∈ q.kernel :=
    ⟨T.Ring ⧸ q.kernel, inferInstance, inferInstance, Ideal.Quotient.mkₐ ℝ q.kernel, fun _ _ => Ideal.Quotient.eq⟩
  let _ : Algebra ℚ A := .compHom A (algebraMap ℚ ℝ)
  have zero {x} {n : ℕ} (m : x ^ n ∈ q.kernel) : π x ^ n = 0 := by rwa [← map_pow, ← map_zero π, eq, sub_zero]
  have nil := zero (q.triv_le (pow_mem_triv (-(-c • u))))
  have log := (exists_logPoly (2 * T.C)).choose_spec _ _ nil
  have lin : π (T.log (-c • u)) = π (-c • T.log u) := (eq ..).2 fun _ _ t _ m => by
    rw [map_sub, map_smul, ← op_X, ← op_X]; exact sub_eq_zero.2 (q.op_X_smul t m div _)
  rw [Polynomial.aeval_algHom_apply, ← map_mul] at log
  have key : π (T.shift (c • u)) = π (1 + c • T.log u) := by
    simpa using eq_one_add ⟨_, nil⟩ (zero (by simpa [IsThick.null] using sq)) (log.trans (congrArg Neg.neg (lin.trans (map_smul ..))))
  simpa [act_shift (T.Div.smul_mem c div), op_X, sub_eq_zero] using (eq ..).1 key test m

variable [Divisors P] {Ω : Set P} {Z W D C : P → ℝ} {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n]
  {pr : P → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

section
variable {c : P → Chain n} {τ : P → ℝ → ℝ} {S u : Ω → ℝ} {k : ℝ} (adm : (atlas N Ω c τ).Admits {z | |spot z - σ| ≤ 1 / 4} S k) (B : ChartNet N Ω c τ)
include adm

theorem op_cycle {C : Chart N Ω c τ} {e v Θ} (h : C.Carries W e v Θ f) (smooth : IsSmooth f) (near : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) (div : u ∈ (space Ω).Div)
    (pos : 0 ≤ u) (le : u ≤ on Ω W ⊔ 0) : ∀ᶠ T in (space Ω).rich, ∀ ⦃a χ M⦄, T.IsTest (fun _ => True) a χ → T.LiesOn S M →
      T.op (X (on Ω v * (u ⊓ on Ω e)) * Θ.rename (on Ω)) χ M = T.op (X u) (B.net.test T f S χ) M := by
  have d := inf_div div h.div
  obtain ⟨G, part, sum⟩ := exists_parts (F := fun x : Fin (frank n) × Fin (frank n) => (on Ω e - C.patch.a x.1 ⊔ C.patch.b x.2) ⊔ 0) .univ
    (fun _ => sup_div (sub_mem h.div (sup_div (C.patch.left.div _) (C.patch.right.div _))) (zero_mem _)) (fun _ => le_sup_right) d (le_inf pos (h.mem · |>.1)) fun p => by
      obtain ⟨⟨i, x⟩, j, y⟩ := And.intro (C.patch.left.zero p) (C.patch.right.zero p)
      rw [Finset.sum_apply]
      exact le_trans (by simp [x, y]) (Finset.single_le_sum (fun _ _ => le_max_right ..) (Finset.mem_univ (i, j)))
  have low x : |G x| ≤ on Ω e := (abs_of_nonneg (part x).2.1).trans_le ((part x).2.2.trans (inf_le_left.trans inf_le_right))
  have piece x := (part x).2.2.trans inf_le_right
  have key : X (on Ω v * (u ⊓ on Ω e)) * Θ.rename (on Ω) - ∑ x, C.patch.form ((atlas N Ω c τ).weight C f) x.1 x.2 * X (G x) ∈ void (space Ω) := by
    rw [← Ideal.Quotient.eq, ← sum, Finset.mul_sum, map_mul, void_sum fun x => h.mul_div smooth (part x).1 (low x), Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun x _ => Ideal.Quotient.eq.2 (h.void_eq smooth _ _ (part x).1 ((abs_of_nonneg (part x).2.1).trans_le (piece x)) (low x))
  filter_upwards [B.net.isFar_test (i := C) adm smooth.mem near h.core, mem_void.1 key, eventually_all.2 fun x => eventually_div (part x).1, eventually_div (sub_mem div d),
    C.patch.vanishes (w := (atlas N Ω c τ).weight C f) adm.div (sub_mem div d) zero_le_one fun p _ q ne => by
      have : u p ≤ max (W p) 0 ∧ _ := ⟨le p, (h.mem p).1⟩
      refine le_trans ?_ ((h.cover p q (ne_of_eq_of_ne (Atlas.weight_eq (i := C) smooth.mem q).symm ne)).trans (one_mul _).ge)
      show u p - min (u p) (e p) ≤ _
      clear * - this; grind] with T far key dG dR zero a χ M t o
  have q := T.thick_liesOn S
  have t' : T.IsTest (T.LiesOn S) a χ := t.mono fun _ _ => trivial
  replace far := far a χ t'
  replace key := key a χ t M
  simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply, Finset.sum_apply] at key
  suffices ∀ s : Finset _, T.op (X (∑ x ∈ s, G x + (u - u ⊓ on Ω e))) (B.net.test T f S χ) M =
      ∑ x ∈ s, T.op (C.patch.form ((atlas N Ω c τ).weight C f) x.1 x.2 * X (G x)) χ M by rw [key, ← this, sum, add_sub_cancel]
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    have e : T.Eff _ := ⟨dR, sub_nonneg.2 inf_le_left⟩
    rw [Finset.sum_empty, zero_add, ← q.res_eq_op e far.1 o, q.res_congr (s := 0) e (zero a χ _ (t.mono fun _ _ => trivial) far) o]; simp
  | cons x s _ ih =>
    have e : T.Eff _ := ⟨dG x, (part x).2.1⟩
    rw [Finset.sum_cons, Finset.sum_cons, add_assoc, q.op_X_add far.1 o (dG x) (add_mem (sum_mem fun x _ => dG x) dR), ih, mul_comm _ (X _), op_mul,
      ← q.res_eq_op e far.1 o, ← q.res_eq_op e (q.additive_op t'.1 _) o]
    exact congrArg (· + _) (q.res_congr e (fun _ a b => far.cycle a
      (b.mono fun p q => ((le_max_iff.1 (piece x p)).resolve_right q.not_ge).trans (sub_le_sub_right (h.mem p).2 _))) o)

theorem hasSum_splits (cv : (space Ω).ConvexOn {p | 0 < S p} (-S)) {a : ℕ → ℝ} {g} (h : Splits a g f σ) (smooth : IsSmooth f) : ∀ᶠ T in (space Ω).rich, ∀ ⦃b χ⦄,
    T.IsTest (T.LiesOn S) b χ → ∀ M, T.LiesOn S M → HasSum (fun i => (a i • B.net.test T (g i) S χ) M) (B.net.test T f S χ M) := by
  obtain ⟨_, _, b⟩ := B.bounded
  have fast d : ∃ K : ℕ → ℝ, Summable (fun i => |a i| * K i) ∧ ∀ i, B.net.Decays (g i) d (K i) := by
    obtain ⟨e, A, k⟩ := B.decays d
    obtain ⟨K, s, f⟩ := h.falls e
    exact ⟨(A * K ·), by simpa only [mul_left_comm] using s.mul_left A, fun i => k (f i)⟩
  have lim := Infinity.True.tendsto_test B.net b adm cv smooth.mem (fun i => ⟨(h.1 i).mem, h.2 i⟩) h.sum fast
  choose d E bound using B.net.exists_bound b
  choose K s decays using fast
  filter_upwards [lim, eventually_absorbs (Atlas.Net.Bounded.convex (N := B.net) b),
    eventually_countable_forall.2 fun x : ℕ × ℕ => bound x.1 adm cv (h.1 x.2).mem (h.2 _) (decays _ _)] with T lim ⟨R, one, nef⟩ bound b χ t M o
  have k i := ((bound (T.C, i) rfl R b χ one nef t).2.smul (a i)).of_le (a := E T.C * R ^ d T.C * (|a i| * K (d T.C) i) * b) (le_of_eq (by ring))
  exact ((Objects.IsTest.tsum k (((s (d T.C)).mul_left (E T.C * R ^ d T.C)).mul_right b)).1 M o).hasSum_iff_tendsto_nat.2 (lim b χ t M o)

end

theorem sq_null {u : P → ℝ} (flat : IsConvex u ∧ IsConvex (-u)) (S) : X (on Ω (u ⊔ 0)) ^ 2 ∈ (space Ω).null S := by
  have du : on Ω u ∈ (space Ω).Div := on_div (mem_div (Y := whole P) flat.1)
  have dU : on Ω (u ⊔ 0) ∈ (space Ω).Div := sup_div du (zero_mem _)
  have := cls_mul (Y := space Ω) (D := S) (u := on Ω (u ⊔ 0)) (v := on Ω (u ⊔ 0) - on Ω u)
    (fun p _ => show max (u p) 0 = 0 ∨ max (u p) 0 - u p = 0 by grind) dU (sub_mem dU du)
  rw [cls_sub dU du, cls_flat (Y := space Ω) (D := S) (u := on Ω u) ⟨⟨on Ω u, ⟨u, flat.1, rfl⟩, fun _ _ => rfl⟩, on Ω (-u), ⟨-u, flat.2, rfl⟩, fun _ _ => rfl⟩ du, sub_zero] at this
  rwa [Space.mem_null, map_pow, mk_X, sq]

theorem eventually_slope {u : P → ℝ} {S} (flat : IsConvex u ∧ IsConvex (-u)) (dS : S ∈ (space Ω).Div) (div : D ∈ (whole P).Div) (dC : C ∈ (whole P).Div)
    (same : ∀ p ∈ Ω, 0 < C p → D p = max (u p) 0) : ∀ᶠ T in (space Ω).rich, ∀ ⦃a t M⦄, T.IsTest (T.LiesOn S) a t → T.LiesOn S M → T.LiesOn (on Ω C) M →
      ∀ Λ : ℝ, t (T.twist (on Ω (Λ • (u ⊔ 0))) M) = t M + Λ * T.op (X (on Ω D)) t M := by
  have dU : on Ω (u ⊔ 0) ∈ (space Ω).Div := on_div (sup_div (mem_div (Y := whole P) flat.1) (zero_mem _))
  have congr : X (on Ω D) - X (on Ω (u ⊔ 0)) ∈ (space Ω).null (S ⊓ on Ω C) :=
    toChow_eq.1 (cls_congr (u := on Ω D) (v := on Ω (u ⊔ 0)) (fun p q => same p p.2 (lt_min_iff.1 q).2) (on_div div) dU)
  filter_upwards [eventually_null (sq_null flat S) dS, eventually_null congr (inf_div dS (on_div dC)), eventually_inf dS (on_div dC), eventually_div dU]
    with T sq congr inf dU a t M test x y Λ
  replace congr := congr (test.mono fun _ m => m.mono fun _ _ => inf_le_left) (inf M x y)
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero] at congr
  rw [congr, map_smul]
  exact twist_eq_add (T.thick_liesOn S) test x dU ((T.thick_liesOn S).mem_null.2 sq) Λ

variable (Φ : PullbackFormula Z pr f σ) {ζ : Exact.Class P} (ext : Extends pr W ζ f σ) (div : D ∈ (whole P).Div) (mem : D ∈ Set.Icc 0 (W ⊔ 0))
include ext div mem

theorem PullbackFormula.tendsto_inner : ∀ᶠ T in (space (sharp pr)).rich, ∀ ⦃a χ M⦄, T.IsTest (fun _ => True) a χ → T.LiesOn (on (sharp pr) Z) M →
    Tendsto (fun j => T.op ((ζ.poly D j).rename (on (sharp pr))) χ M) atTop (𝓝 (T.op (X (on (sharp pr) D)) (Φ.sectionSystem.net.test T f (on (sharp pr) Z) χ) M)) := by
  obtain ⟨⟨_, adm⟩, a, t, s, v, ⟨g, splits, k⟩, terms⟩ := And.intro Φ.supportCondition.admits ext
  choose C k using k _ rfl
  filter_upwards [hasSum_splits adm Φ.sectionSystem Φ.supportCondition.convexOn splits Φ.rapid.1,
    eventually_countable_forall.2 fun i => op_cycle adm Φ.sectionSystem (k i) (splits.1 i) (splits.2 i) (on_div div) (mem.1 ·) (mem.2 ·)] with T sum cycle b χ M test o
  refine (((T.thick_liesOn _).hasSum_act (sum (test.mono fun _ _ => trivial)) (MvPolynomial.aeval T.log (X (on (sharp pr) D) : Tests.Poly _)) o).comp
    (tendsto_atTop.2 fun b => (eventually_all_finset b).2 fun i _ => (v i).2)).congr fun j => ?_
  obtain ⟨r, zero, e⟩ := terms j
  let L : Tests.Poly P →ₗ[ℝ] ℝ := .proj M ∘ₗ LinearMap.applyₗ χ ∘ₗ T.op.toLinearMap ∘ₗ (rename (on (sharp pr))).toLinearMap
  have eq (t : Exact.Term P) : L (t.poly D) = T.op (X (on (sharp pr) t.f * (on (sharp pr) D ⊓ on (sharp pr) t.e)) * t.Θ.rename (on (sharp pr))) χ M :=
    congrArg (T.op · χ M) ((map_mul (rename _) ..).trans (congrArg (· * _) (MvPolynomial.rename_X ..)))
  change ∑ i ∈ s j, T.op (X (on (sharp pr) D)) _ M = L _
  rw [Exact.Class.poly, map_multiset_sum, Multiset.map_map, e, Multiset.map_add, Multiset.sum_add, Multiset.sum_eq_zero (s := r.map _), add_zero, Multiset.map_map]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Exact.Term.smul_poly, map_smul, eq, cycle i test o, Pi.smul_apply]
  refine Multiset.forall_mem_map_iff.2 fun t m => (eq t).trans ?_
  rw [show on (sharp pr) t.e = 0 from funext fun p => (zero t m).2 p p.2, inf_eq_right.2 (show 0 ≤ on (sharp pr) D from (mem.1 ·))]
  simp [op_X, Sheaves.log, shift_zero]

omit [NeZero n] in
theorem poly_supported (j) : ζ.poly D j ∈ supported ℝ (whole P).Div := by
  obtain ⟨a, t, s, v, -, k⟩ := ext
  obtain ⟨r, z, e⟩ := k j
  refine Subalgebra.multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun u m => ?_)
  rw [e, Multiset.mem_add, Multiset.mem_map] at m
  obtain ⟨i, -, rfl⟩ | m := m
  exacts [((v i).1.smul (a i)).poly div mem.1, (z u m).1.poly div mem.1]

theorem PullbackFormula.tendsto {u : P → ℝ} (flat : IsConvex u ∧ IsConvex (-u)) (dC : C ∈ (whole P).Div) (pC : 0 ≤ C) (same : ∀ p ∈ sharp pr, 0 < C p → D p = max (u p) 0) :
    ∀ᶠ S in (whole P).rich, ∀ ⦃Q c a χ M⦄ ⦃s : ℕ → _⦄, IsFinite (whole P) S (sharp pr) Q c → S.IsTest (fun _ => True) a χ → (∀ l, IsTerm Φ.1 S (fun M => Q M ∧ S.LiesOn Z M) χ l (s l)) →
      Q M → S.LiesOn Z M → S.LiesOn C M → ∃ x, Tendsto (fun j => S.op (ζ.poly D j) χ M) atTop (𝓝 x) ∧ ∀ Λ : ℝ, ∑' l, s l (S.twist (Λ • (u ⊔ 0)) M) = ∑' l, s l M + Λ * x := by
  obtain ⟨⟨_, adm⟩, _, _, b⟩ := And.intro Φ.supportCondition.admits Φ.sectionSystem.bounded
  have valid := poly_supported ext div mem
  have inner := ((Φ.isTerm Φ.eff.2 adm).and (Φ.tendsto_inner ext div mem)).and <| (eventually_slope flat adm.div div dC same).and <|
    (Φ.sectionSystem.net.isTest b adm Φ.supportCondition.convexOn (Φ.sectionSystem.rapid Φ.rapid)).and <| eventually_countable_forall.2 fun j => eventually_op (Ω := sharp pr) (valid j)
  have spaces := Φ.within.and <| ((spaces_mem (sup_div (mem_div (Y := whole P) flat.1) (zero_mem _))).and (spaces_mem dC)).and <|
    eventually_countable_forall.2 fun j => spaces_supported (valid j)
  filter_upwards [exists_inside inner spaces (whole P).Convex.zero_mem, term_unique (Ω := sharp pr) Φ.1 Φ.eff.1 Φ.eff.2 le_rfl] with S k unique Q c a χ M s fin t term q o oC
  obtain ⟨V, T, ι, I, -, -, ⟨⟨main, lim⟩, slope, ⟨_, bound⟩, op⟩, has, ⟨mU, mC⟩, polys⟩ := k fin 1 one_pos (by simpa using S.nef)
  obtain ⟨M, rfl⟩ := I.range.1 q
  rw [← I.liesOn has.1 Φ.eff.2] at o
  have test (Q) : T.IsTest Q a (χ ∘ ι) := I.isTest t fun _ _ => trivial
  have eq {M} (o : T.LiesOn (on (sharp pr) Z) M) : ∑' l, s l (ι M) = Φ.sectionSystem.net.test T f (on (sharp pr) Z) (χ ∘ ι) M := by
    refine tsum_congr fun l => ?_
    rw [unique fin (term l) (main I has has.1 t l) (fun _ a b => ⟨⟨a, b⟩, a, b⟩) _ (I.mem M) ((I.liesOn has.1 Φ.eff.2).1 o), I.injective.extend_apply]
  refine ⟨_, (lim (test _) o).congr fun j => (op j I (polys j) t M).symm, fun Λ => ?_⟩
  rw [← I.twist (V.smul_mem Λ mU), eq o, eq ((T.thick_liesOn _).twist _ o)]
  exact slope (bound a _ (test _)).2 o ((I.liesOn mC pC).2 oC) Λ

end FormsAsCovers.Summit.Generic
