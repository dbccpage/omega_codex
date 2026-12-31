import Gln.GaussianModel.Varieties.Fibre.LargePlace.Twist
import Gln.GaussianModel.Varieties.Fibre.LargePlace.Pairing
import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.ThickGraph
import Gln.GaussianModel.Varieties.Fibre.Generic.AlgebraicExtension

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent ClassSpace CorrespondenceSpace TensorProduct
open CategoryTheory hiding Mod

variable {A I : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {S : Blocks} {X : Variety A} [e : Embedded X S] [base : Jets.Base X]

theorem chi_chern_pow {k K : Type} [Field k] [Ring K] [Algebra k K] [Norm K] [Neumann K] {Z : Variety k} [Z.Projective] {d} (l : Z.dim ≤ d) (g : Z.G) (x : ClassSpace Z K) (n : ℕ) :
    chi ((chern g ^ d : ClassSpace Z K →L[ℝ] _) x) = (fwdDiff 1)^[d] (fun n : ℕ => chi (twist (n • g) x)) n := by
  have (r : ℕ) : (fwdDiff 1)^[r] (fun n : ℕ => chi (twist (n • g) x)) = fun n => chi (twist (n • g) (((twist g - 1) ^ r : ClassSpace Z K →L[ℝ] _) x)) :=
    r.rec rfl fun r ih => by rw [iterate_succ_apply', ih, pow_succ']; ext; simp [fwdDiff, twist_twist, add_smul, add_comm]
  refine n.rec (by simp [this, chern_pow_top l]) fun n ih => ih.trans (sub_eq_zero.1 ?_).symm
  exact congr($(((iterate_succ_apply' ..).symm.trans (this (d + 1)))) n).trans (by rw [← chern_pow_top (l.trans d.le_succ), chern_pow _ (Nat.lt_succ_of_le l)]; simp)

theorem fwdDiff_nonneg {d : ℕ} {f : ℕ → ℝ} {c} (h : ∀ n, c = (fwdDiff 1)^[d] f n) (pos : ∀ᶠ n in atTop, 0 ≤ f n) : 0 ≤ c := not_lt.1 fun neg => by
  suffices ∀ᶠ n in atTop, f n ≤ c from have ⟨_, a, b⟩ := (pos.and this).exists; (a.trans b).not_gt neg
  clear pos
  induction d generalizing f with
  | zero => exact .of_forall (h · |>.ge)
  | succ d ih =>
    obtain ⟨k, l⟩ := eventually_atTop.1 (ih h)
    have (n : ℕ) : f (n + k) ≤ f k + n * c := n.rec (by simp) fun n h => by have := l (n + k) le_add_self; rw [fwdDiff, add_right_comm] at this; push_cast; linarith
    rw [← map_add_atTop_eq_nat k]
    exact (tendsto_atBot_mono this (tendsto_atBot_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg))).eventually_le_atBot c

theorem Nice.chi_pull {k : Type} [Field k] [Algebra A k] [RingHomSurjective (algebraMap A k)] {p : A} (H : IsResidue k p) (K : Type) [OpField K] [Algebra k K] {Y : Variety k}
    [Y.IsSmooth] (f : Embedded Y S) {E : X.Mod} (n : Nice E) (v) : chi (ClassSpace.twist (f.unit v) (ord K ((e.change f).pull E))) = finrank A (E.deg (e.unit v)) := by
  have ⟨_, _⟩ := n.free (e.unit_mem_cone v); have := n.finite
  have R := H.reduces X f
  let r : E.deg (e.unit v) →ₛₗ[algebraMap A k] (e.change f).pull E := .comp (σ₁₂ := .id A) ⟨((e.change f).toPull E).toAddHom, (e.change f).toPull_smul⟩ (Submodule.subtype _)
  rw [twist_ord, chi_ord .of_finite, Mod.euler_twist, (n.good_pull Y H v).euler, zero_add, ← finrank_top A,
    ← Summand.finrank_map H (W := (⊤ : Submodule A (E.deg (e.unit v)))) ⟨inferInstance, inferInstance, le_rfl, .id, fun _ => Submodule.mem_top, fun _ _ => rfl⟩ r fun m z =>
      have ⟨g, k, z⟩ := Mod.exists_preimage (p • 𝟙 E) m.2 (R.toPull_eq_zero.1 z); ⟨⟨g, k⟩, Subtype.ext z⟩,
    show Submodule.map r ⊤ = ((e.change f).pull E).deg ((e.change f).deg (e.unit v)) from le_antisymm (Submodule.map_le_iff_le_comap.2 fun m _ => (e.change f).toPull_mem m.2) fun _ k =>
      have ⟨m, k, z⟩ := H.lift (N := (e.change f).pull E) ((e.change f).toPull E) (fun _ _ => (e.change f).toPull_mem) k ((e.change f).toPull_surjective R.surj E _); ⟨⟨m, k⟩, trivial, z⟩,
    e.change_unit]
  rfl

theorem finrank_deg {X : Variety A} (M : X.Mod) {g h} (z : g = h) : finrank A (M.deg g) = finrank A (M.deg h) := by rw [z]

theorem null_of_deg {k : Type} [CommRing k] {Y : Variety k} {M : Y.Mod} (h : ∀ (x : Y.Point) g, ∀ m ∈ M.deg g, ∃ a ∉ x.ideal, a • m = 0) : Y.Null M :=
  Mod.apply_mem_torsion (𝟙 M) fun x m => Variety.injOn_iff.1 (Mod.injOn_of_deg (0 : M ⟶ M) fun x _ g m k _ => h x g m k) x (Set.mem_univ x) m rfl

theorem exists_basis_mod {p r : ℕ} [Fact p.Prime] [Algebra A (ZMod p)] (H : IsResidue (ZMod p) (p : A)) {K : Type} [OpField K] [Algebra (ZMod p) K] [Algebra (AlgebraicClosure (ZMod p)) K]
    [IsScalarTower (ZMod p) (AlgebraicClosure (ZMod p)) K] {Y : Variety (ZMod p)} [Y.IsSmooth] [f : Embedded Y S] {E : (X.prod X).Mod} (n : Nice E) {φ : Map Y Y} [φ.Linear]
    (c : Carried ((Map.id Y).pair φ) (ord K (((Embedded.prod (e := e) (e' := e)).change (Embedded.prod (e := f) (e' := f))).pull E)) r) :
    (∃ v : Fin (r * p ^ S.dim) → E.deg (p • S.width • e.unit 1, 0), ∀ h, e.GoodFrom X.O (e.unit h) → ∀ x : _ → X.deg (e.unit h),
      (∃ y, (p : A) • y = ∑ j, (X.fst X).ring (x j) ^ p • (v j).1) → ∀ j, ∃ y, (p : A) • y = (x j).1) ∧
    ∀ k : ℕ, e.GoodFrom X.O (k • e.unit 1) → (fwdDiff 1)^[S.dim] (fun n : ℕ => (finrank A (E.deg (p • n • e.unit 1, 0)) - r * p ^ S.dim * finrank A (X.deg (n • e.unit 1)) : ℝ)) k = 0 := by
  obtain ⟨-, pure⟩ := f.smooth_of_jacobian fun i => (base.jacobian i).tower _
  have F := isFrobenius f one_ne_zero
  rw [pow_one] at F
  have := n.finite; have := F.affine
  set ρ := (Embedded.prod (e := e) (e' := e)).change (Embedded.prod (e := f) (e' := f))
  let Φ := (f.frob p 1).comp (Y.fst Y)
  let N := Φ.push ((ρ.pull E).H 0)
  have deg (v) : Φ.deg (f.unit v) = (Embedded.prod (e := f) (e' := f)).unit (Sum.elim (p • v) 0) := Prod.ext ((F.deg_eq _).trans (f.unit_times ..).symm) f.unit_nought.symm
  have good := n.good_pull (Y.prod Y) H
  have reg : f.GoodFrom N 0 := Embedded.goodFrom_push _ Φ (fun v => ⟨_, deg v⟩) fun v => Mod.good_H.2 (map_zero Φ.deg ▸ good v).higher
  have coh : Y.Coherent N := Coherent.of_finite.push_H Φ 0
  obtain ⟨w, nil, eq⟩ := c
  have direct : ord K N = ClassSpace.push Φ (ord K (ρ.pull E)) := by
    refine .symm ((push_ord Φ .of_finite).trans ((finsum_eq_single _ 0 fun i n => ?_).trans (by simp [N])))
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n
    refine smul_eq_zero_of_right _ ((isAdditive_ord K).null (null_of_deg fun x g m k => ?_))
    obtain ⟨s, ns, v, z⟩ := f.exists_cone x g 0
    replace k := Mod.smul_mem' _ s.mem k (z.trans (sub_zero _)).symm
    exact ⟨_, ns, Φ.push_eq k (zero_mem _) (.trans (((good.good _ ((zero_add _).trans (deg v).symm)).higher i).le (Φ.fromPush_mem k)) (map_zero _).symm)⟩
  replace eq : ord K N = ClassSpace.push (f.frob p 1) w := by rw [direct, ← eq]; simp [Φ]
  have rank (y : Y.Point) (max : IsMax y) : (ord K N - ((r * p ^ S.dim : ℕ) : ℝ) • 1) ⬝ ord K y.sheaf = 0 := by
    have o : y.sheaf.IsCoherentSupportedIn (Y.pointsOfDimLT 1) := .of_finite fun x m => Nat.lt_one_iff.2 (Point.dim_eq_zero.2 (max.mono (supp_quot_ring.le m)))
    have one := nilpotent_dot (AlgebraicClosure (ZMod p)) (nilpotent_bundle (R := K) (F.bundleOfRank pure)) o
    have two : (w - (r : ℝ) • 1) ⬝ pull (f.frob p 1) (ord K y.sheaf) = 0 := by
      rw [pull_ord _ o.1]
      exact finsum_induction (· ∈ (dot (w - (r : ℝ) • 1)).ker) (zero_mem _) (fun _ _ => add_mem) fun i => Submodule.smul_of_tower_mem _ _ <|
        nilpotent_dot (AlgebraicClosure (ZMod p)) nil ⟨Map.coherent_tor _ o.1 i, fun x m => ((f.frob p 1).dim_pt x).ge.trans_lt (o.2 ((f.frob p 1).rightExact.supp_tor _ i m))⟩
    rw [← push_ord_of_le _ Map.Affine.out .of_finite, ord_O] at one
    rw [← push_dot] at two
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, eq] at one two ⊢
    push_cast at one ⊢; linear_combination two + r * one
  refine ⟨?_, fun k line => ?_⟩
  · obtain ⟨v, ind⟩ := exists_independent coh (reg.at (h := 0 + S.width • f.unit 1) (by simp))
      (Mod.Regular.null_quot (S := f.axes 1) (g := 0) (r := S.width) (fun n => reg.good _ (congrArg _ (f.unit_times n 1))) (f.polarises fun _ => one_pos).ample (by simp)) (freeRank_eq pure coh rank)
    have R := H.reduces (X.prod X) (Embedded.prod (e := f) (e' := f))
    have z : Φ.deg (0 + S.width • f.unit 1) = ρ.deg (p • S.width • e.unit 1, 0) := by
      rw [zero_add, ← f.unit_times, deg, ← e.unit_times, ← e.unit_times, ← e.unit_nought]; exact (Embedded.change_unit ..).symm
    choose y hy eq using fun j => (good.good _ (by rw [zero_add, zero_add, ← f.unit_times, deg])).exists (Φ.fromPush_mem (v j).2)
    choose m hm eq' using fun j => H.lift (N := ρ.pull E) (ρ.toPull E) (fun _ _ => ρ.toPull_mem) (z ▸ hy j) (ρ.toPull_surjective R.surj E _)
    refine ⟨(⟨_, hm ·⟩), fun h line x zero j => (H.reduces X f).zero.1 <| ind ((e.change f).ring <| x ·) (Φ.fromPush_injective _ (fun _ _ z => F.deg_injective congr(($z).1)) ?_) j _ ?_
      ((e.change f).map_mem (x j).2)⟩
    · have := congrArg ((Y.prod Y).toH (ρ.pull E)) ((R.toPull_eq_zero (E := E)).2 zero)
      simp only [map_sum, LinearMap.map_smulₛₗ, map_zero, map_pow, eq', eq, ρ, change_fst] at this ⊢
      simpa only [Φ, Map.comp_ring, RingHom.comp_apply, frob_apply, pow_one, map_pow] using! this
    · simpa using Mod.good_twist.1 ((Mod.good_congr _ (Mod.equiv ((e.change f).pullLine _)).bijective).1 ((nice_line line).good_pull Y H 0))
  refine .trans ?_ <| (chi_chern_pow (dim_le_of_pure pure) (f.unit 1) (ord K N - ((r * p ^ S.dim : ℕ) : ℝ) • 1) k).symm.trans <|
    .trans (by rw [chern_pow_eq_mul, chern_pow_eq_mul, ord_O, mul_one, mul_comm]; exact (dot_def ..).symm) (zeroCycles_le (A := (dot _).ker) rank
      (chern_pow_mem_zeroCycles (V := Y.O) (dim_le_of_pure pure) (f.unit 1) .of_finite))
  simp only [fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  have a := (nice_line line).chi_pull H K f (j • 1)
  have b := n.chi_pull H K (Embedded.prod (e := f) (e' := f)) (Sum.elim (p • (k + j) • 1) 0)
  rw [ord_congr ((e.change f).pullLine _), ← twist_ord, ClassSpace.twist_twist, map_nsmul, e.change_unit, f.unit_times, ← add_smul, add_comm] at a
  rw [smul_eq_mul, mul_one, map_sub, map_sub, map_smul, map_smul, ← ord_O, a, direct, ← push_twist, chi_push, ← f.unit_times, deg, b,
    finrank_deg E (show (p • (k + j) • e.unit 1, 0) = (Embedded.prod (e := e) (e' := e)).unit (Sum.elim (p • (k + j) • 1) 0) from
      Prod.ext (show _ = e.unit (p • (k + j) • 1) by rw [e.unit_times, e.unit_times]) e.unit_nought.symm),
    show finrank A (X.deg _) = finrank A ((X.O.twist (k • e.unit 1)).deg (e.unit (j • 1))) from finrank_deg X.O (by rw [e.unit_times]; module), smul_eq_mul, Nat.cast_mul, Nat.cast_pow]

theorem exists_homotopy {P Q : Type} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] {p : ℕ} (prime : p.Prime) (fermat : ∀ a : A, (p : A) ∣ a ^ p - a) (f : P →ₗ[A] Q)
    {W : Submodule A Q} {x} (s : Summand W x) (le : f.range ≤ W) (inj : ∀ x, (∃ y, (p : A) • y = f x) → ∃ y, (p : A) • y = x) :
    ∃ h : Q →ₗ[A] P, ∀ x, ∃ y, (p : A) • y = x + h (f x) := by
  obtain ⟨n, v, l, a, -, -, dual, eq⟩ := s.smith le
  choose y hy using fun i => eq.ge (Submodule.subset_span ⟨i, rfl⟩)
  choose b hb using fun i => fermat (a i)
  refine ⟨-∑ i, (l i).smulRight (a i ^ (p - 2) • y i), fun x => inj _ ?_⟩
  obtain ⟨c, z⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (eq.le ⟨x, rfl⟩)
  refine ⟨∑ i, (-c i * b i) • v i, ?_⟩
  have (i : _) : l i (f x) = c i * a i := by simp [← z, dual]
  simp only [map_add, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, map_neg, map_sum, map_smul, hy, this]
  rw [← z, smul_sum, ← sub_eq_add_neg, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by linear_combination (norm := module) (c i * ((congrArg (· - a i) (pow_sub_mul_pow (a i) prime.two_le)).trans (hb i))) • v i

variable {R K Λ : Type} [OpField R] [Algebra Qbar R] [Ring K] [Algebra Qbar K] [Norm K] [Neumann K] [Ring Λ] [Algebra Qbar Λ] [Norm Λ] [Neumann Λ] (P : Pairing Qbar R K Λ)
  {Z : Variety Qbar} [e' : Embedded Z S] [Z.IsSmooth] (pure : Z.PureDim S.dim) [IsHard (lin R)] [AlgClosed R]
include pure

theorem cap_zeroCycle {C : Z.Rep K} (s : C.IsSheaf) (h : chi ((chern (e'.unit 1) ^ S.dim : ClassSpace Z K →L[ℝ] _) C.cl) = 0) {z} (m : z ∈ zeroCycles Z R) : chi (cap P (.id Z) z C.cl) = 0 := by
  let φ : ClassSpace Z R →L[ℝ] ℝ := chi ∘L (cap P (.id Z)).flip C.cl
  have ample := (e'.polarises (u := 1) fun _ => one_pos).ample
  have top {V : Z.Mod} (b : Z.Bundle V) : φ ((chern (e'.unit 1) ^ S.dim : ClassSpace Z R →L[ℝ] _) (ord R V)) = chi ((chern (e'.unit 1) ^ S.dim : ClassSpace Z K →L[ℝ] _) (ClassSpace.times V C.cl)) := by
    obtain ⟨d, naive⟩ := exists_naive Z
    have : cap P (.id Z) (ord R V) = ClassSpace.map P.right ∘L ClassSpace.times V := ext_syzygy d fun E s => by
      rw [cap_comm, ord, (naive P.symm s (Rep.isSheaf_times R (have := b.finite; .of_finite))).2.2, (P.symm.like_product_times E V).cl, ContinuousLinearMap.comp_apply, times_cl b s.isSheaf,
        map_cl _ (s.isSheaf.tensor b)]; rfl
    have (n : ℕ) : cap P (.id Z) (((twist (e'.unit 1) - 1) ^ n : ClassSpace Z R →L[ℝ] _) (ord R V)) C.cl = ClassSpace.map P.right (((twist (e'.unit 1) - 1) ^ n : ClassSpace Z K →L[ℝ] _) (ClassSpace.times V C.cl)) :=
      n.rec congr($this _) fun n ih => by simp only [pow_succ', mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self, map_sub, twist_cap, ih, map_twist]; rfl
    simp only [chern_pow_top (dim_le_of_pure pure)]
    exact (congrArg chi (this _)).trans (chi_map ..)
  have bundle (c : Z.Component) : Z.Bundle c.1.sheaf := ⟨inferInstance, projDimLE_zero_iff.1 <| projDimLE_of_supp <| (IsoOn.projDimLE_iff (f := c.1.ideal.mkQ) <| .mk
    (Variety.injOn_iff.2 fun _ m _ z => (Point.mem_isMin_iff c.2 (supp_quot_ring.le m.2)).1 (Ideal.Quotient.eq_zero_iff_mem.1 z)) (.of_surjective (Submodule.mkQ_surjective _))).1
      projDimLE_of_projective⟩
  have zero := (Fintype.sum_eq_zero_iff_of_nonneg (f := fun c : Z.Component => φ ((chern (e'.unit 1) ^ S.dim : ClassSpace Z R →L[ℝ] _) (ord R c.1.sheaf)))
    fun c => (fwdDiff_nonneg (chi_chern_pow (dim_le_of_pure pure) _ _) <| ((s.tensor (bundle c)).eventually ample 0).mono fun n r => by
    rw [times_cl (bundle c) s, twist_cl, chi_cl ((s.tensor (bundle c)).twist _), Rep.chi_twist, Rep.Fine.chi (by simpa using r 0)]
    exact ENNReal.toReal_nonneg).trans_eq (top (bundle c)).symm).1 <| by
    rw [← map_sum, ← map_sum, (isAdditive_ord R).sum_components, top ⟨inferInstance, flatOn_of_flat⟩, times_O]; exact h
  rw [← one_mul z, ← ord_O, ← (isAdditive_ord R).sum_components, sum_mul]
  refine (map_sum φ ..).trans (sum_eq_zero fun c _ => ?_)
  obtain ⟨p, eq⟩ := exists_pointClass (R := R) c
  have := eq _ (chern_pow_mem_zeroCycles (V := Z.O) (dim_le_of_pure pure) (e'.unit 1) .of_finite)
  rw [chern_pow_eq_mul, ord_O, mul_one, mul_comm, ← chern_pow_eq_mul] at this
  rw [eq z m, map_smul, (mul_eq_zero.1 ((φ.map_smul ..).symm.trans (congr(φ $this.symm).trans congr($zero c)))).resolve_left (chi_chern_pow_pos pure ample c).ne', smul_zero]

variable [Flat A Qbar] {w : I → Type} [∀ i, Fintype (w i)] [∀ i, DecidableEq (w i)] {p r : I → ℕ} {θ : Action A K K w} (H : θ.HasLargeCharacteristic p)

theorem Action.HasLargeCharacteristic.cap_zeroCycle {E : I → X.Mod} (b : Big p (size w) E) {x} (lim : θ.Ratio r x) (v : ∀ i, Fin (r i) → (E i).deg (p i • e.unit (S.width • 1)))
    (ind : ∀ i h, e.GoodFrom X.O (e.unit h) → ∀ x : _ → X.deg (e.unit h), (∃ y, (p i : A) • y = ∑ j, (x j).1 ^ p i • (v i j).1) → ∀ j, ∃ y, (p i : A) • y = (x j).1)
    (count : ∀ (i) (k : ℕ), e.GoodFrom X.O (k • e.unit 1) →
      (fwdDiff 1)^[S.dim] (fun n : ℕ => (finrank A ((E i).deg (p i • n • e.unit 1)) - r i * finrank A (X.deg (n • e.unit 1)) : ℝ)) k = 0) {z} (m : z ∈ zeroCycles Z R) :
    chi (cap P (.id Z) z (H.cl Z E)) = x * chi z := by
  classical
  obtain ⟨N, -, val, h⟩ := H.exists_sheaf Z E
  obtain ⟨k, line⟩ := (Jets.eventually_goodFrom X X.O).exists
  replace line := line 1 fun _ => one_pos
  let U (i) : Submodule A (Fin (r i) → A) := if r i ≤ (|x| + 1) * Fintype.card (w i) then ⊤ else ⊥
  have top : ∀ᶠ i in θ.filter, U i = ⊤ := (lim.eventually_le_const ((le_abs_self x).trans_lt (lt_add_one _))).mono fun i l => by simp [U, (div_le_iff₀ (mod_cast H.pos i)).1 l]
  have B : Bounded w U := ⟨|x| + 1, fun i => by
    unfold U; split_ifs
    exacts [⟨inferInstance, inferInstance, by simpa, .id, by simp, by simp⟩, ⟨inferInstance, inferInstance, by simp; positivity, 0, by simp, by simp⟩]⟩
  obtain ⟨_, _⟩ := θ.projective B.coords.choose_spec.some
  have dim : rdim K (θ.span U) = x := (θ.finLen_and_rlen_span_eq H.pos moduleDim_self B (lim.congr' (top.mono fun i z => by dsimp only; rw [z]; simp))).2
  have inside (i c) : Fintype.linearCombination A (v i · |>.1) c ∈ (E i).deg (p i • e.unit (S.width • 1)) := by
    rw [Fintype.linearCombination_apply]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (v i j).2
  obtain ⟨t, ht⟩ : ∃ t : θ.span U →ₗ[K] N.Part (e'.unit (S.width • 1)), ∀ s, val (t s).val = Fibre.push K (fun i => Fintype.linearCombination A (v i · |>.1)) s.1 := by
    choose t k z using fun s : θ.span U => (h.bij (S.width • 1)).surjOn (θ.push_mem (fun i c _ => inside i c) s.2)
    exact ⟨⟨⟨(⟨_, k ·⟩), fun a b => Rep.Part.ext ((h.bij _).injOn (k _) (add_mem (k a) (k b)) (by simp [z]))⟩,
      fun c a => Rep.Part.ext ((h.bij _).injOn (k _) (N.act_mem c (k a)) ((z _).trans (.trans (by simp [z]) (val.map_smul c _).symm)))⟩, z⟩
  have inj : Z.InjOn .univ (N.fromFree t).hom := Mod.injOn_of_deg (N.fromFree t).mod fun y _ g m hm zero => by
    obtain ⟨u, s, ns, deg⟩ := e'.exists_notMem y (g + -e'.unit (S.width • 1)) (e'.unit (k • 1))
    let β := finBasis A (X.deg (e.unit (k • 1 + u)))
    obtain ⟨c, eq⟩ := exists_sum_tmul β ((Z.O.times K (θ.span U)).smul_mem' s.mem hm (deg.trans (e'.unit_plus ..).symm))
    obtain ⟨c', mem, proj⟩ := θ.exists_pi (c · |>.2)
    let f (j i) := Algebra.lsmul A A (E i) ((β j).1 ^ p i) ∘ₗ Fintype.linearCombination A (v i · |>.1) ∘ₗ .proj (φ := fun _ => Fin (r i) → A) j
    have : Fibre.push K (∑ j, f j) c' = 0 := (θ.push_sum _ _ mem).trans <| .trans (by
      rw [show s.val • m = _ from eq, map_sum, map_sum]
      exact sum_congr rfl fun j _ => by rw [Rep.fromFree_tmul, h.smul, ht, ← proj]; rfl) (show val (N.fromFree t (s.val • m)) = 0 by rw [LinearMap.map_smul, zero, smul_zero, map_zero])
    replace := θ.span_bot.le <| H.kills.span_le (E := fun i => ((p i : A) • LinearMap.id).range) (.of_forall fun i _ ⟨y, z⟩ => ⟨-y, by simp [← z]⟩) <| θ.mem_of_push (fun i =>
      (exists_homotopy (H.prime i) (H.fermat i) _ ((b.nice i).summand (add_mem (e.smul_mem_cone (p i) (k • 1 + u)) (e.smul_mem_cone (p i) (S.width • 1)))) ?_ ?_).imp
        fun _ h x _ => h x) mem this
    · exact ⟨_, ns, eq.trans (sum_eq_zero fun j _ => by rw [show c j = 0 from Subtype.ext ((proj j).symm.trans (congrArg _ this)), tmul_zero])⟩
    · rintro _ ⟨c, rfl⟩
      rw [Finset.sum_apply, LinearMap.sum_apply]
      exact sum_mem fun j _ => (E i).smul_mem (X.pow_mem (β j).2 _) (inside i _)
    rintro c ⟨y, z⟩
    have pow (l) : (p i : X.A) ∣ (∑ j, c j l • β j).1 ^ p i - ∑ j, c j l • (β j).1 ^ p i := by
      refine Finset.cons_induction (by simp [(H.prime i).ne_zero]) (fun j s _ ⟨d, ih⟩ => ?_) (univ : Finset (Fin (finrank A (X.deg (e.unit (k • 1 + u))))))
      obtain ⟨⟨a, one⟩, b, two⟩ := exists_add_pow_prime_eq (H.prime i) (c j l • (β j).1) (∑ j ∈ s, c j l • β j).1, H.fermat i (c j l)
      rw [sum_cons, sum_cons, Submodule.coe_add, Submodule.coe_smul, one, smul_pow, sub_eq_iff_eq_add.1 two, sub_eq_iff_eq_add.1 ih]
      exact ⟨b • (β j).1 ^ p i + d + c j l • (β j).1 * (∑ j ∈ s, c j l • β j).1 * a, by simp only [Algebra.smul_def, map_add, map_mul, map_natCast]; ring⟩
    choose d pow using pow
    choose y z using ind i _ (line.up (e.unit_mem_cone u) (by rw [e.unit_plus, e.unit_times])) (fun l => ∑ j, c j l • β j) ⟨∑ l, d l • (v i l).1 + y, by
      simp only [sub_eq_iff_eq_add.1 (pow _), smul_add, z, add_smul, sum_add_distrib, sum_smul]
      rw [sum_comm]; simp [f, Fintype.linearCombination_apply, smul_sum, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm (c _ _), -map_pow]⟩
    exact ⟨(Jets.coord β · <| y ·), funext₂ fun j l => by simpa [Jets.coord_self] using congr(Jets.coord β j $(z l))⟩
  have short := Rep.Short.of_on _ (Rep.toCoker _) inj (.of_exact (LinearMap.exact_map_mkQ_range _)) (.of_surjective (Submodule.mkQ_surjective _))
  have free := (Rep.isFree_free (R := K) (θ.span U) ⟨‹_›, ‹_›⟩ (-e'.unit (S.width • 1))).isSheaf
  have sheaf := short.isSheaf₃ free (h.isSheaf b)
  have eq := short.cl free sheaf
  rw [← twist_cl, cl_times .of_finite, dim, ord_O] at eq
  rw [H.cl_of h, eq, map_add, map_add, Fibre.cap_zeroCycle P pure sheaf ?_ m, cap_twist, map_smul, cap_one, pull_id, map_smul, ← map_twist, twist_zeroCycle m]
  · simp
  have := (chi_chern_pow (dim_le_of_pure pure) (e'.unit 1) (twist (-e'.unit (S.width • 1)) (x • 1 : ClassSpace Z K)) (k + S.width)).trans <|
    .trans (by simp only [fwdDiff_iter_eq_sum_shift, twist_twist, e'.unit_times]; congr! 5; module) (chi_chern_pow (dim_le_of_pure pure) (e'.unit 1) (x • 1 : ClassSpace Z K) k).symm
  rw [eq_sub_of_add_eq' eq.symm, map_sub, map_sub, this, ← map_sub, ← map_sub, chi_chern_pow (dim_le_of_pure pure) _ _ k, fwdDiff_iter_eq_sum_shift]
  have (j : ℕ) : Tendsto (fun i => (finrank A ((E i).deg (p i • (k + j) • e.unit 1)) - r i * finrank A (X.deg ((k + j) • e.unit 1)) : ℝ) / size w i) θ.filter
      (𝓝 (chi (twist ((k + j) • e'.unit 1) (N.cl - x • 1)))) := by
    have B := b.bounded (slow_prime ((k + j) • 1))
    obtain ⟨⟨fine, ⟨f⟩⟩, y, l⟩ := h.fine b ((k + j) • 1), θ.exists_ratio H.pos (B.choose_spec · |>.le)
    have one := Generic.chi_lift (R := R) (Y := Z) (line.good (j • 1) (h := e.unit ((k + j) • 1)) (by simp only [e.unit_times]; module))
    rw [Generic.lift_O, e.change_unit, ← ord_O, twist_ord, chi_ord .of_finite] at one
    rw [← e.unit_times, ← e'.unit_times, map_sub, map_sub, map_smul, map_smul, ← ord_O, twist_ord, chi_ord .of_finite, one, twist_cl, chi_cl ((h.isSheaf b).twist _), Rep.chi_twist,
      zero_add, fine.chi, Rep.dimH_of_good ((h.good b.nice).good _ (zero_add _)), realModuleDim_congr f, show rdim K _ = y from (θ.finLen_and_rlen_span_eq H.pos moduleDim_self B l).2]
    exact (l.sub (lim.mul_const _)).congr fun i => by rw [sub_div, mul_div_right_comm]
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => (this _).const_smul _) (tendsto_const_nhds.congr fun i => ?_)
  simpa only [fwdDiff_iter_eq_sum_shift, sum_div, smul_div_assoc, zero_div] using congr($((count i k line).symm) / size w i)

end GaussianVarieties.Fibre
