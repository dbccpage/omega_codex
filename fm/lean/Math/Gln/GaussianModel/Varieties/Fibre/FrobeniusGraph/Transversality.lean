import Gln.GaussianModel.Varieties.Fibre.ReductionModPrime
import Gln.GaussianModel.Varieties.PointCounts.IntegralModel
import Gln.GaussianModel.Cohomology.Variety.Cubic
import Gln.GaussianModel.Cohomology.Weil.Transversal
import Gln.GaussianModel.Cohomology.Motive.ScalarExtension
import Gln.GaussianModel.Varieties.Fibre.RankZeroNilpotent

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function GaussianFoundations.Laurent ClassSpace CorrespondenceSpace GaussianCohomology.Weil

variable {k : Type} [Field k] {X Y : Variety k}

def pullQuot {A B : Type} [CommRing A] [CommRing B] {X : Variety A} {Y : Variety B} (f : Map Y X) {J : Ideal X.A} {I : Ideal Y.A} [X.Homog J] [Y.Homog I]
    (e : J.map f.ring = I) : f.pull (X.O.quot J) ≅ Y.O.quot I :=
  have one (a) : f.ring a • f.toPull (X.A ⧸ J) (J.mkQ 1) = f.toPull _ (J.mkQ a) := by rw [← map_smulₛₗ, ← map_smul, smul_eq_mul, mul_one]
  f.pullIsoOf (X.O.quot J) (Y.O.quot I) (J.mapQ I f.ring.toSemilinearMap fun _ m => e.le (Ideal.mem_map_of_mem f.ring m))
    (by rintro _ _ ⟨m, hm, rfl⟩; exact ⟨_, f.map_mem hm, rfl⟩)
    (fun U h => I.mkQ_surjective.forall.2 fun b => by
      have : I.mkQ (b * f.ring 1) ∈ U := U.smul_mem b (h (J.mkQ 1))
      rwa [map_one, mul_one] at this)
    ⟨I.liftQ (.toSpanSingleton Y.A _ (f.toPull (X.A ⧸ J) (J.mkQ 1))) (e.ge.trans <| Ideal.map_le_iff_le_comap.2 fun a m =>
      (one a).trans ((congrArg _ ((Submodule.Quotient.mk_eq_zero J).2 m)).trans (map_zero _))), J.mkQ_surjective.forall.2 one⟩

theorem graph_mult [X.Projective] [X.IsSmooth] {R : Type} [OpField R] [Algebra k R] (Φ : Map X X) [Φ.Linear] (y : ClassSpace X R) :
    graph Φ ⊚ mult y = push ((Map.id X).pair Φ) y := by rw [comp_mult, CorrespondenceSpace.graph, mul_push]; simp

section
variable [X.Projective] {Φ : Map X X} {q : ℕ} (h : ∀ a, ∃ b, Φ.ring a = b ^ q) (two : 2 ≤ q) {x : X.Point}
include h two

theorem exists_mul_mem (hx : x ∈ Φ.fixed) {a} (m : a ∈ x.ideal) : ∃ u ∉ x.ideal, u * a ∈ Φ.fixIdeal := by
  refine Point.algebraMap_mem_map.1 <| Submodule.le_of_le_smul_of_le_jacobson_bot (I := x.ideal.map (algebraMap _ x.Ring)) (IsNoetherian.noetherian _)
    (Localization.AtPrime.map_eq_maximalIdeal.trans_le (IsLocalRing.maximalIdeal_le_jacobson _)) ?_ (Ideal.mem_map_of_mem _ m)
  rw [smul_eq_mul, ← Ideal.map_mul, ← Ideal.map_sup, Ideal.map_le_iff_le_comap, ← sq]
  refine le_of_forms fun a m => Point.algebraMap_mem_map.2 ?_
  obtain ⟨g, ample⟩ := X.exists_ample
  obtain ⟨n, ⟨c, hc, nc⟩, ⟨b, hb, nb⟩, d, hd, nd⟩ := ((ample x 0).and ((ample (Φ.pt x) a.deg).and (ample x a.deg))).exists
  rw [Φ.mem_pt hb] at nb
  have fix {d} (hd : d ∈ X.deg _) : d * Φ.ring b - b * Φ.ring d ∈ Φ.fixIdeal := Ideal.subset_span ⟨_, d, hd, b, hb, rfl⟩
  have f := fix (X.mul_mem a.mem hc)
  have := (x.isPrime.mem_or_mem ((Submodule.sub_mem_iff_right _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m))).1 (hx f))).resolve_left
    fun m => x.isPrime.mul_notMem nd nb ((Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ m)).1 (hx (fix hd)))
  obtain ⟨r, e⟩ := h (a.val * c)
  rw [e] at f this
  refine ⟨_, x.isPrime.mul_notMem nc nb, ?_⟩
  convert Submodule.add_mem_sup f (Ideal.mul_mem_left _ b (Ideal.pow_le_pow_right two (Ideal.pow_mem_pow (x.isPrime.mem_of_pow_mem _ this) q))) using 1
  ring

theorem isMax_fixed (hx : x ∈ Φ.fixed) : IsMax x := fun _ l _ m =>
  let ⟨_, n, e⟩ := exists_mul_mem h two (mem_zeros_of_le hx l) m; (x.isPrime.mem_or_mem (hx e)).resolve_left (n <| l ·)

theorem euler_fixed [IsAlgClosed k] : (X.O.quot Φ.fixIdeal).euler 0 = Φ.fixed.ncard := by
  have := ((finite_minimal (isClosed_zeros Φ.fixIdeal)).subset (t := Φ.fixed) fun _ m => ⟨m, fun _ m l => isMax_fixed h two m l⟩).fintype
  let u : X.O.quot Φ.fixIdeal ⟶ .pi fun x : Φ.fixed => X.O.quot x.1.ideal := Mod.piLift fun x => Mod.quotMap (CategoryTheory.CategoryStruct.id X.O) _ _ x.2
  rw [Mod.euler_congr u (.mk (injOn_iff.2 ?_) (surjOn_iff.2 fun x _ f => ?_)), Mod.euler_pi fun _ => .of_finite]
  · have (x : Φ.fixed) : (X.O.quot x.1.ideal).euler 0 = 1 := (Point.euler_sheaf (isMax_fixed h two x.2)).trans <| by
      obtain ⟨v, e⟩ := Point.exists_coords (isMax_fixed h two x.2)
      simp [← e, v.degree_pt]
    simp only [this]
    simp
  · rintro x - ⟨a⟩ e
    suffices ∃ u ∉ x.ideal, u * a ∈ Φ.fixIdeal from this.imp fun _ => And.imp_right Ideal.Quotient.eq_zero_iff_mem.2
    by_cases hx : x ∈ Φ.fixed
    · exact exists_mul_mem h two hx (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun e ⟨x, hx⟩))
    · exact (Set.not_subset.1 hx).imp fun _ m => ⟨m.2, Ideal.mul_mem_right _ _ m.1⟩
  classical
  obtain ⟨s, m, n⟩ := Set.not_subset.1 fun l : ({y | y.1 ≠ x} : Finset Φ.fixed).inf (·.1.ideal) ≤ x.ideal =>
    let ⟨y, n, l⟩ := x.isPrime.inf_le'.1 l; (Finset.mem_filter.1 n).2 ((isMax_fixed h two y.2).eq_of_le l)
  obtain ⟨a, e⟩ : ∃ a : X.A, ∀ y : Φ.fixed, y.1 = x → Submodule.Quotient.mk a = f y := by
    by_cases hx : x ∈ Φ.fixed
    · exact (Submodule.Quotient.mk_surjective _ (f ⟨x, hx⟩)).imp fun a e => by rintro y rfl; exact e
    · exact ⟨0, fun y e => (hx (e ▸ y.2)).elim⟩
  refine ⟨s, n, Submodule.Quotient.mk (s * a), funext fun y => ?_⟩
  by_cases c : y.1 = x
  · exact congrArg (s • ·) (e y c)
  · obtain ⟨b, e⟩ := Submodule.Quotient.mk_surjective _ (f y)
    replace m : s ∈ y.1.ideal := Submodule.mem_finsetInf.1 m y (by simpa)
    exact ((Submodule.Quotient.eq _).2 (sub_mem (Ideal.mul_mem_right a _ m) (Ideal.mul_mem_right b _ m))).trans (congrArg (s • ·) e)

theorem trace_eq_ncard [IsAlgClosed k] [Φ.Linear] {R : Type} [OpField R] [Algebra k R] [X.IsSmooth] {d : ℕ} (p : X.PureDim d) {y : ClassSpace X R} {r : ℝ}
    (nil : IsNilpotent (y - r • 1)) : trace (graph Φ ⊚ mult y) = r * Φ.fixed.ncard := by
  have a := acyclic_of_finite p ((Map.id X).pair Φ) (((Map.id X).pair (.id X)).isLocalCompleteIntersectionOf_imageIdeal (p.prod p) p)
    fun y m => isMax_fixed h two ((fixIdeal_le Φ).trans ((Map.le_pt _).1 m))
  have z := (RankZero.of_nilpotent nil).mul_zeroCycle (ord_mem_zeroCycles (V := X.O.quot Φ.fixIdeal)
    (.of_finite fun x m => Nat.lt_one_iff.2 (Point.dim_eq_zero.2 (isMax_fixed h two (supp_quot_ring.le m)))))
  rw [sub_mul, sub_eq_zero, smul_one_mul] at z
  rw [graph_mult, ← dot_Δ, push_dot, Δ_def, push_immersion_one, pull_ord_of_acyclic _ .of_finite a, ord_congr (pullQuot _ rfl),
    ← ord_of_isoOn _ (isoOn_quotMap (fixIdeal_le Φ) fun x _ _ _ _ => exists_mul_mem_fixIdeal Φ x), dot_def, z, map_smul, chi_ord .of_finite, euler_fixed h two]
  simp

end

variable {S : Blocks} {K : Type} [Field K] [Algebra k K] {P : Factor} {m : ℕ}

theorem map_eq_prod_mul {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {X : Variety A} (e : Embedded X S) {φ ψ : X.A →ₐ[A] B} {c : S.ι → B}
    (h : ∀ i j, ψ ((e.system i).val j) = c i * φ ((e.system i).val j)) {g a} (m : a ∈ X.deg g) : ψ a = (∏ i, c i ^ (e.degree.symm g i).toNat) * φ a := by
  obtain ⟨f, w, rfl⟩ := (e.deg_eq (e.degree.symm g)).le (by simpa using m)
  clear m
  induction w using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add, a, b, mul_add]
  | monomial d r w =>
    have (i : S.ι) : e.degree.symm g i = (∑ j, d ⟨i, j⟩ : ℕ) := by
      rw [← w, Finsupp.weight_eq_sum, Fintype.sum_sigma, Finset.sum_apply, Fintype.sum_eq_single i fun j n => by simp [n.symm]]; simp
    simp only [this, Int.toNat_natCast, ← Finset.prod_pow_eq_pow_sum]
    simp only [Embedded.system] at h
    simp [MvPolynomial.monomial_eq, Fintype.prod_sigma, h, mul_pow, Finset.prod_mul_distrib, mul_left_comm]

variable (P K) in
def twisted (q : ℕ) (σ : Equiv.Perm (Fin m)) : Set (Fin m → P.points K) := {x | ∀ i, ∃ c, ∀ j, (x (σ i)).1.rep j ^ q = c * (x i).1.rep j}

theorem exists_mul_of_minors {ι : Type} {v w : ι → K} (n : v ≠ 0) (h : ∀ a b, v a * w b = v b * w a) : ∃ c, ∀ j, w j = c * v j :=
  have ⟨a, (n : v a ≠ 0)⟩ := ne_iff.1 n
  ⟨w a / v a, fun j => by field_simp; linear_combination h a j⟩

variable (e : Embedded X (P.power m))

theorem ncard_fixed [IsAlgClosed K] {Y : Variety K} [Y.Projective] {ρ : Map Y X} (G : ρ.Ground (algebraMap k K))
    (lift : ∀ φ : X.A →ₐ[k] K, ∃ ψ : Y.A →ₐ[K] K, ∀ a, ψ (ρ.ring a) = φ a) {q : ℕ} {σ : Equiv.Perm (Fin m)} (Φ : Map Y Y) [Φ.Linear]
    (h : ∀ i j, Φ.ring (ρ.ring ((e.system i).val j)) = ρ.ring ((e.system (σ i)).val j) ^ q) (max : ∀ x ∈ Φ.fixed, IsMax x) :
    Φ.fixed.ncard = (twisted K P q σ).ncard := by
  have mem (i j) := ρ.map_mem ((e.system i).mem j)
  let res (φ : Y.A →ₐ[K] K) : X.A →ₐ[k] K := ⟨φ.toRingHom.comp ρ.ring, by simp [G.commutes]⟩
  have scale {φ ψ : Y.A →ₐ[K] K} {c : Fin m → K} (h : ∀ i j, ψ (ρ.ring ((e.system i).val j)) = c i * φ (ρ.ring ((e.system i).val j))) (g) :
      ∃ n : Fin m → ℕ, ∀ a ∈ Y.deg g, ψ a = (∏ i, c i ^ n i) * φ a := by
    obtain ⟨g, rfl⟩ := G.bijective.2 g
    exact ⟨fun i => (e.degree.symm g i).toNat, fun a m => G.deg_induction m (fun a m => map_eq_prod_mul e (φ := res φ) (ψ := res ψ) h m)
      (fun _ _ a => by simp [a, mul_left_comm]) fun _ _ a b => by simp [a, b, mul_add]⟩
  have rel (φ : Y.A →ₐ[K] K) : Y.irr ≤ RingHom.ker φ ↔ ∃ i, (fun j => φ (ρ.ring ((e.system i).val j))) = 0 := by
    have := RingHom.ker_isPrime (res φ)
    have p := (RingHom.ker_isPrime φ).isRadical
    exact .trans ⟨fun l => Ideal.map_le_iff_le_comap.1 (G.irr_le.trans (p.radical_le_iff.2 l)), fun l => ρ.irr_le.trans (p.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 l))⟩
      ((e.irr_le_iff (P := RingHom.ker (res φ))).trans (exists_congr fun _ => funext_iff.symm))
  have (y : Fin m → P.points K) : ∃ v : Y.Coords K, ∀ i j, v.eval (ρ.ring ((e.system i).val j)) = (y i).1.rep j := by
    obtain ⟨φ, eq⟩ := lift (e.desc (MvPolynomial.aeval fun v => (y v.1).1.rep v.2) (Blocks.ideal_le_ker fun i f m => by simpa using (y i).2 f m))
    have (i : Fin m) (j : P.Var) : φ (ρ.ring ((e.system i).val j)) = (y i).1.rep j := (eq _).trans (by simp [Embedded.system])
    exact ⟨⟨φ, fun l => ((rel φ).1 l).elim fun i z => (y i).1.rep_nonzero ((funext (this i)).symm.trans z)⟩, this⟩
  choose v hv using this
  have fix (y) : (v y).pt ∈ Φ.fixed ↔ y ∈ twisted K P q σ := (v y).mem_zeros.trans ⟨fun H i => exists_mul_of_minors (y i).1.rep_nonzero fun a b => by
      simpa only [map_sub, map_mul, h, map_pow, ← hv, sub_eq_zero] using H _ (Ideal.subset_span ⟨_, _, mem i a, _, mem i b, rfl⟩),
    fun H => (Ideal.span_le (I := RingHom.ker (v y).eval)).2 <| by
      choose c H using H
      rintro _ ⟨g, a, ha, b, hb, rfl⟩
      obtain ⟨n, s⟩ := scale (φ := (v y).eval) (ψ := (v y).eval.comp Φ.alg) (c := c)
        (fun i j => by rw [hv, ← H, ← hv, ← map_pow]; exact congrArg (v y).eval (h i j)) g
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_mul, show (v y).eval (Φ.ring a) = _ from s a ha, show (v y).eval (Φ.ring b) = _ from s b hb]
      ring⟩
  refine (Set.BijOn.ncard_eq (f := fun y => (v y).pt) ⟨fun y => (fix y).2, fun y _ z _ eq => ?_, fun p m => ?_⟩).symm
  · obtain ⟨χ, H⟩ := Coords.pt_eq_iff.1 eq
    refine funext fun i => Subtype.ext ?_
    rw [← (y i).1.mk_rep, ← (z i).1.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨_, funext fun j => by rw [Pi.smul_apply, ← hv, ← hv]; exact (H _ _ (mem i j)).symm⟩
  obtain ⟨w, rfl⟩ := Point.exists_coords (max p m)
  have ne (i) : (fun j => w.eval (ρ.ring ((e.system i).val j))) ≠ 0 := fun z => w.relevant ((rel _).2 ⟨i, z⟩)
  choose c hc using fun i => Projectivization.exists_smul_eq_mk_rep K _ (ne i)
  let y (i) : P.points K := ⟨.mk K _ (ne i), fun f m => (Count.aeval_rep (P.homogeneous m) _).2 <|
    (MvPolynomial.comp_aeval_apply _ (res w.eval).toIntAlgHom f).symm.trans (by rw [e.aeval_system i f m, map_zero])⟩
  have eq : (v y).pt = w.pt := by
    have (s : Y.Form) : s.val ∈ (v y).pt.ideal ↔ s.val ∈ w.pt.ideal := by
      obtain ⟨n, H⟩ := scale (φ := w.eval) (ψ := (v y).eval) (c := (c ·)) (fun i j => (hv y i j).trans (congr_fun (hc i) j).symm) s.deg
      rw [Coords.mem_pt _ s.mem, Coords.mem_pt _ s.mem, H _ s.mem]
      simp [Finset.prod_eq_zero_iff]
    exact le_antisymm (le_of_forms fun s => (this s).1) (le_of_forms fun s => (this s).2)
  exact ⟨y, (fix y).1 (eq ▸ m), eq⟩

theorem exists_eq_pow {B : Type} [CommRing B] [Algebra k B] [PerfectField k] (p n : ℕ) [Fact p.Prime] [CharP k p] (f : B →ₐ[k] B) :
    ∃ C : Subalgebra k B, ∀ a, a ∈ C ↔ ∃ b, f a = b ^ p ^ n := by
  obtain h | h := subsingleton_or_nontrivial B
  · exact ⟨⊤, fun a => iff_of_true trivial ⟨a, Subsingleton.elim ..⟩⟩
  have : CharP B p := charP_of_injective_algebraMap' k p
  refine ⟨⟨(iterateFrobenius B p n).rangeS.comap f.toRingHom, fun c => ?_⟩, fun _ => exists_congr fun _ => eq_comm⟩
  obtain ⟨r, rfl⟩ := (iterateFrobeniusEquiv k p n).surjective c
  exact ⟨algebraMap k _ r, (map_pow ..).symm.trans (f.commutes _).symm⟩

variable (K) in
theorem trace_twisted [IsAlgClosed K] {R : Type} [OpField R] [Algebra k R] [Algebra K R] [IsScalarTower k K R] (p : ℕ) [Fact p.Prime] [CharP k p] {n d : ℕ} (pos : n ≠ 0)
    [X.IsSmooth] (pure : X.PureDim d) (σ) {y : ClassSpace X R} {r : ℝ} (nil : IsNilpotent (y - r • 1)) :
    trace (graph ((e.permute σ).comp (e.frob p n)) ⊚ mult y) = r * (twisted K P (p ^ n) σ).ncard := by
  set Φ := (e.permute σ).comp (e.frob p n)
  have : CharP K p := charP_of_injective_algebraMap' k p
  have sq := (Map.extendMap_toExtend (Φ.comp (X.extendMap K))).symm
  have h (i j) : (Φ.baseChange K).ring ((X.extendMap K).ring ((e.system i).val j)) = (X.extendMap K).ring ((e.system (σ i)).val j) ^ p ^ n := by
    rw [← map_pow]; exact congr(($sq.symm).ring _).trans (congrArg (X.extendMap K).ring (by simp [Φ, Embedded.system]))
  have pow (a : (X.extend K).A) : ∃ b, (Φ.baseChange K).ring a = b ^ p ^ n := by
    obtain ⟨B, mem⟩ := exists_eq_pow p n (Φ.baseChange K).alg
    refine (mem a).1 <| TensorProduct.inductionOn a (fun c a => ?_) fun _ _ => B.add_mem
    obtain ⟨f, rfl⟩ := e.surjective a
    rw [← mul_one c, ← one_mul (e.reduce f), ← Algebra.TensorProduct.tmul_mul_tmul]
    refine B.mul_mem (B.algebraMap_mem c) (show (X.extendMap K).ring (e.reduce f) ∈ B from ?_)
    induction f using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.algHom_C, Map.Linear.commutes]; exact B.algebraMap_mem _
    | add _ _ a b => rw [map_add, map_add]; exact B.add_mem a b
    | mul_X _ v a => rw [map_mul, map_mul]; exact B.mul_mem a ((mem _).2 ⟨_, h v.1 v.2⟩)
  have two := Nat.one_lt_pow pos (Fact.out : p.Prime).one_lt
  have g := ground_extend K X
  have s : ∀ a, OpHom.id R (algebraMap k R a) = algebraMap K R (algebraMap k K a) := IsScalarTower.algebraMap_apply k K R
  have c : (X.extendMap K).Changes (OpHom.id R).toRingHom := g.changes _ s
  let T : ClassSpace X R →+* ClassSpace (X.extend K) R := .mk' ⟨⟨change (X.extendMap K) (OpHom.id R).toRingHom, change_one c⟩, change_mul c⟩ (map_add (change _ _))
  rw [← ncard_fixed e g (fun φ => ⟨AlgHom.liftEquiv k K X.A K φ, fun a => one_smul K (φ a)⟩) _ h fun _ => isMax_fixed pow two, ← trace_change g s, change_comp g g g s, change_graph g g s _ (Φ.baseChange K) sq, change_mult g s]
  exact trace_eq_ncard pow two (pure.extend K) (by simpa [change_one c] using show IsNilpotent (change _ _ _) from nil.map T)

end GaussianVarieties.Fibre
