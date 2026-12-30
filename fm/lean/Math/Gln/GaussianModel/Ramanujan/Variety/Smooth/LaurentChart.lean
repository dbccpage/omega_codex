import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Primes
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.JacobianCriterion
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings

noncomputable section
namespace RamanujanBound.Variety
open Filter
variable {k : Type} [CommRing k] {X : Variety k} {s t : X.Form}

theorem Point.exists_chart_of_ample [AddGroup.FG X.G] {h : X.G} (hh : X.Ample h) (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ s.IsChart := by
  obtain ⟨s, hs, hx⟩ := Variety.exists_form x.relevant
  obtain ⟨T, hT⟩ := (AddGroup.fg_iff_addMonoid_fg.1 ‹AddGroup.FG X.G›).fg_top
  choose n a ha na using fun g => (Form.isAffine_of_ample hh (Ideal.le_radical hs)).cone g hx
  obtain ⟨t, ht⟩ : ∃ t : X.Form, t.val = ∏ g ∈ T, a g := ⟨∏ g ∈ T, ⟨_, _, ha g⟩, by simp⟩
  refine ⟨s * t, x.isPrime.mul_notMem hx (by simp [ht, Ideal.IsPrime.prod_mem_iff, na]), X.irr.mul_mem_right _ hs, fun g => ?_⟩
  induction g using AddSubmonoid.dense_induction _ hT with
  | mem g m =>
    refine ⟨n g, _, X.mul_mem (ha g) (X.pow_mem t.mem (n g)) (by simp [add_assoc]), n g + 1, ?_⟩
    rw [Form.val_mul, mul_pow, pow_succ' t.val]
    exact (mul_dvd_mul_right (ht ▸ Finset.dvd_prod_of_mem a m) _).mul_left _
  | zero => exact ⟨0, 1, by simpa using X.one_mem, 0, one_dvd _⟩
  | add g g' h h' =>
    obtain ⟨⟨n, a, ha, m, d⟩, n', a', ha', m', d'⟩ := And.intro h h'
    exact ⟨n + n', _, X.mul_mem ha ha' (by module), m + m', by rw [pow_add]; exact mul_dvd_mul d d'⟩

theorem Point.exists_chart [X.Projective] (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ s.IsChart :=
  x.exists_chart_of_ample (Projective.exists_polarises (X := X)).choose_spec.ample

instance Form.finiteType_chart [Algebra.FiniteType k X.A] (s : X.Form) : Algebra.FiniteType k s.Chart := by
  classical
  obtain ⟨T, top, hT⟩ : ∃ T : Finset X.A, Algebra.adjoin k (T : Set X.A) = ⊤ ∧ ∀ a : T, ∃ g, a.1 ∈ X.deg g := by
    obtain ⟨T, e⟩ := Algebra.FiniteType.out (R := k) (A := X.A)
    refine ⟨T.biUnion fun a => (X.O.degrees a).image (X.O.proj · a), top_unique (e.ge.trans (Algebra.adjoin_le fun a m => ?_)), fun ⟨a, m⟩ => ?_⟩
    · rw [SetLike.mem_coe, ← X.O.sum_proj a]
      exact sum_mem fun g h => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨a, m, Finset.mem_image_of_mem _ h⟩)
    · obtain ⟨b, -, m⟩ := Finset.mem_biUnion.1 m
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 m
      exact ⟨g, X.O.proj_mem g b⟩
  choose d hd using hT
  let M := AddMonoidHom.eqLocusM ((Fintype.linearCombination ℕ d).toAddMonoidHom.comp (.fst _ ℕ)) ((multiplesHom _ s.deg).comp (.snd ..))
  have hM {v} : v ∈ M ↔ ∑ i, v.1 i • d i = v.2 • s.deg := .rfl
  have mon (v : T → ℕ) : ∏ i, i.1 ^ v i ∈ X.deg (∑ i, v i • d i) := SetLike.prod_pow_mem_graded _ _ _ _ fun i _ => hd i
  obtain ⟨S, hS⟩ : M.FG := AddSubmonoid.fg_eqLocusM ..
  refine ⟨S.image fun v => s.frac v.2 (∏ i, i.1 ^ v.1 i), top_unique fun z _ => ?_⟩
  generalize hR : Algebra.adjoin k (A := s.Chart) _ = R
  have key (v) (m : v ∈ M) : s.frac v.2 (∏ i, i.1 ^ v.1 i) ∈ R := by
    rw [← hS] at m
    induction m using AddSubmonoid.closure_induction with
    | mem v m => exact hR ▸ Algebra.subset_adjoin (Finset.mem_image_of_mem _ m)
    | zero => simp [show s.frac 0 1 = 1 by simpa using s.frac_self 0]
    | add v w m _ a b => simpa only [s.frac_mul (hM.1 (hS ▸ m) ▸ mon v.1), Prod.fst_add, Prod.snd_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib] using R.mul_mem a b
  obtain ⟨n, a, -, rfl⟩ := s.exists_frac z
  refine (Submodule.span_le (p := R.toSubmodule.comap (s.frac n))).2 (fun b m => ?_) ((Algebra.adjoin_eq_span k _).le (top.ge (x := a) trivial))
  obtain ⟨v, rfl⟩ := Submonoid.mem_closure_iff_of_fintype.1 m
  by_cases e : ∑ i : T, v i • d i = n • s.deg
  · exact key (v, n) e
  · have : 0 = s.frac n (∏ i : T, i.1 ^ v i) := (eq_ratioIn_iff' (s.isUnit_away_pow n)).2 (by rw [deg_pow, X.O.proj_of_ne (mon v) e]; simp)
    exact show s.frac n (∏ i : T, i.1 ^ v i) ∈ R from this ▸ R.zero_mem

instance [X.Projective] : Algebra.FinitePresentation k X.A := have := Projective.noetherian X; Algebra.FinitePresentation.of_finiteType.1 inferInstance
instance [X.Projective] : Algebra.FinitePresentation k s.Chart := have := Projective.noetherian X; Algebra.FinitePresentation.of_finiteType.1 inferInstance
instance [X.Projective] : IsNoetherianRing s.Chart := have := Projective.noetherian X; Algebra.FiniteType.isNoetherianRing k _

def Form.HasDeg (s : X.Form) (g : X.G) (z : s.Away) : Prop := ∃ n : ℕ, ∃ a ∈ X.deg (g + n • s.deg), z * algebraMap X.A _ s.val ^ n = algebraMap X.A _ a

namespace Form
variable {g g' : X.G} {z w : s.Away}

theorem hasDeg_algebraMap {a : X.A} (ha : a ∈ X.deg g) : s.HasDeg g (algebraMap X.A _ a) := ⟨0, a, by simpa, by simp⟩

theorem HasDeg.mul : s.HasDeg g z → s.HasDeg g' w → s.HasDeg (g + g') (z * w) := fun ⟨m, _, ha, e⟩ ⟨n, _, hb, f⟩ =>
  ⟨m + n, _, X.mul_mem ha hb (by module), by rw [map_mul, ← e, ← f]; ring⟩

theorem hasDeg_zero : s.HasDeg 0 z ↔ z ∈ s.Chart := by
  refine ⟨fun ⟨n, a, ha, e⟩ => ⟨n • s.deg, a, by simpa using ha, _, (s ^ n).mem, s.isUnit_away_pow n, by simpa using e⟩, fun h => ?_⟩
  obtain ⟨n, a, ha, e⟩ := s.exists_frac ⟨z, h⟩
  exact ⟨n, a, by simpa, (s.eq_frac_iff ha).1 e⟩

theorem HasDeg.eventually (h : s.HasDeg g z) : ∀ᶠ n : ℕ in atTop, ∃ a ∈ X.deg (g + n • s.deg), z * algebraMap X.A _ s.val ^ n = algebraMap X.A _ a := by
  obtain ⟨n, a, ha, e⟩ := h
  refine eventually_atTop.2 ⟨n, fun l h => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, X.mul_mem ha (X.pow_mem s.mem m) (by module), by rw [map_mul, map_pow, ← e]; ring⟩

theorem HasDeg.eq_zero {z : X.G → s.Away} (h : ∀ g, s.HasDeg g (z g)) {T : Finset X.G} (e : ∑ g ∈ T, z g = 0) (m : g ∈ T) : z g = 0 := by
  obtain ⟨n, h⟩ := (T.eventually_all.2 fun g _ => (h g).eventually).exists
  choose! a ha f using h
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (S := s.Away) s.val (a := ∑ g ∈ T, a g) (b := 0)
    (by rw [map_sum, ← Finset.sum_congr rfl f, ← Finset.sum_mul, e]; simp)
  have := X.O.proj_add_smul (X.pow_mem s.mem l) (g + n • s.deg) (∑ g ∈ T, a g)
  rw [smul_eq_mul, hl, map_sum, Finset.sum_eq_single_of_mem g m fun g' m n => X.O.proj_of_ne (ha g' m) (by simpa), X.O.proj_of_mem (ha g m)] at this
  rw [← (s.isUnit_away.pow n).mul_left_eq_zero, f g m, IsLocalization.map_eq_zero_iff (.powers s.val)]
  exact ⟨⟨_, l, rfl⟩, by simpa using this.symm⟩

theorem chartIdeal_core (I : Ideal X.A) : s.chartIdeal (X.core I) = s.chartIdeal I := Ideal.ext fun z => by
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  simp only [s.frac_mem_chartIdeal ha, fun m => mem_core (I := I) (X.mul_mem (X.pow_mem s.mem m) ha rfl)]

namespace IsChart

theorem mul (h : s.IsChart) (t : X.Form) : (s * t).IsChart := by
  refine ⟨X.irr.mul_mem_right _ h.mem_irr, fun g => ?_⟩
  obtain ⟨n, a, ha, m, d⟩ := h.unit g
  refine ⟨n, _, X.mul_mem ha (X.pow_mem t.mem n) (by simp [add_assoc]), m + n, ?_⟩
  rw [val_mul, pow_add, mul_pow, mul_pow]
  exact mul_dvd_mul (d.mul_right _) (dvd_mul_left ..)

theorem pow (h : s.IsChart) {n : ℕ} (hn : n ≠ 0) : (s ^ n).IsChart := mul_pow_sub_one hn s ▸ h.mul _

theorem exists_char [Module.Free ℤ X.G] (h : s.IsChart) : ∃ χ : AddChar X.G s.Away, ∀ g, s.HasDeg g (χ g) := by
  let H : AddSubgroup (X.G × Additive s.Awayˣ) :=
    { carrier := {v | s.HasDeg v.1 v.2.toMul.1 ∧ s.HasDeg (-v.1) v.2.toMul⁻¹.1}
      zero_mem' := by simp [hasDeg_zero]
      add_mem' := fun a b => ⟨a.1.mul b.1, by simpa using b.2.mul a.2⟩
      neg_mem' := fun a => by simpa using a.symm }
  obtain ⟨f, e⟩ := Module.projective_lifting_property ((AddMonoidHom.fst ..).comp H.subtype).toIntLinearMap .id fun g => by
    obtain ⟨n, a, ha, m, d⟩ := h.unit g
    obtain ⟨c, hc, e⟩ := exists_cofactor ha (X.pow_mem s.mem m) d
    obtain ⟨w, hw⟩ := (s.isUnit_away.pow n).exists_left_inv
    obtain ⟨w', hw'⟩ := (s.isUnit_away.pow m).exists_left_inv
    have : algebraMap X.A _ a * w * (algebraMap X.A _ (c * s.val ^ n) * w') = 1 := by
      rw [← one_mul 1]; nth_rw 1 [← hw, ← hw']; rw [← map_pow _ _ m, ← e]; simp only [map_mul, map_pow]; ring
    exact ⟨⟨(g, .ofMul (.mkOfMulEqOne _ _ this)), ⟨n, a, ha, (mul_assoc ..).trans (by rw [hw, mul_one])⟩,
      m, _, X.mul_mem hc (X.pow_mem s.mem n), (mul_assoc _ w' _).trans (by rw [hw', mul_one])⟩, rfl⟩
  refine ⟨⟨fun g => (f g).1.2.toMul.1, by simp, by simp⟩, fun g => ?_⟩
  simpa [show (f g).1.1 = g from congr($e g)] using (f g).2.1

theorem exists_laurent [Module.Free ℤ X.G] (h : s.IsChart) : ∃ e : AddMonoidAlgebra s.Chart X.G ≃ₐ[s.Chart] s.Away,
    ∀ g, ∀ a ∈ X.deg g, ∃ c, e (.single g c) = algebraMap X.A _ a := by
  obtain ⟨χ, hχ⟩ := h.exists_char
  let f := AddMonoidAlgebra.lift s.Chart s.Away X.G χ.toMonoidHom
  have key {g z} (h : s.HasDeg g z) : ∃ c, f (.single g c) = z :=
    ⟨⟨z * χ (-g), hasDeg_zero.1 (by simpa using h.mul (hχ (-g)))⟩, by simp [f, Subalgebra.smul_def, mul_assoc, ← AddChar.map_add_eq_mul]⟩
  refine ⟨.ofBijective f ⟨(injective_iff_map_eq_zero _).2 fun z e => ?_, fun z => ?_⟩, fun g a ha => key (hasDeg_algebraMap ha)⟩
  · rw [AddMonoidAlgebra.lift_apply] at e
    refine AddMonoidAlgebra.ext (Finsupp.ext fun g => by_contra fun n => n (Subtype.ext ((χ.val_isUnit g).mul_left_eq_zero.1 ?_)))
    exact HasDeg.eq_zero (z := fun g => (z.coeff g).1 * χ g) (fun g => by simpa using (hasDeg_zero.2 (z.coeff g).2).mul (hχ g)) e (Finsupp.mem_support_iff.2 n)
  · obtain ⟨⟨a, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (.powers s.val) z
    change IsLocalization.mk' _ a _ ∈ f.range
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    induction a using X.O.induction with
    | mem g a ha =>
      rw [← IsLocalization.mk'_eq_mul_mk'_one]
      exact (key (g := g - n • s.deg) ⟨n, a, by simpa, by rw [← map_pow]; exact IsLocalization.mk'_spec ..⟩).elim fun _ e => ⟨_, e⟩
    | add a b ha hb => rw [map_add, add_mul]; exact add_mem ha hb

theorem finiteType [Algebra.FiniteType k X.A] (_ : s.IsChart) : Algebra.FiniteType k s.Chart := inferInstance

theorem free [Module.Free ℤ X.G] (h : s.IsChart) : Module.Free s.Chart s.Away := h.exists_laurent.elim fun e _ => .of_equiv e.toLinearEquiv

variable [X.Projective]

theorem isSmoothAt_iff (h : s.IsChart) {q : Ideal X.A} [i : q.IsPrime] (hq : s.val ∉ q) {p : Ideal s.Chart} [p.IsPrime] (e : s.chartIdeal q = p) :
    Algebra.IsSmoothAt k p ↔ Algebra.IsSmoothAt k q := by
  obtain ⟨f, -⟩ := h.exists_laurent
  have d : Disjoint (Submonoid.powers s.val : Set X.A) q := Set.disjoint_left.2 ((Submonoid.powers_le (P := q.primeCompl)).2 hq)
  have := IsLocalization.isPrime_of_isPrime_disjoint _ s.Away q i d
  refine ((Smoothness.congr ?_).trans ((Smoothness.laurent_iff _).trans (Smoothness.iff_of_equiv (f.restrictScalars k) (q.map (algebraMap X.A s.Away))))).trans
    ((Smoothness.iff_of_isLocalization (.powers s.val) _).symm.trans (Smoothness.congr (IsLocalization.under_map_of_isPrime_disjoint _ _ i d)))
  exact e ▸ Ideal.ext fun z => Iff.of_eq congr($((f.commutes z).symm) ∈ q.map (algebraMap X.A s.Away))

theorem smooth_iff (h : s.IsChart) : Algebra.Smooth k s.Chart ↔ ∀ x : X.Point, s.val ∉ x.ideal → Algebra.IsSmoothAt k x.ideal := by
  refine ⟨fun _ x hx => (h.isSmoothAt_iff hx (p := (prime hx).asIdeal) rfl).1 inferInstance, fun H => ⟨?_, inferInstance⟩⟩
  refine Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun p => ?_)
  obtain ⟨x, hx, rfl⟩ := exists_prime_eq h.isAffine.mem_irr p
  exact (h.isSmoothAt_iff hx (p := (prime hx).asIdeal) rfl).2 (H x hx)

end Form.IsChart

namespace Point
variable (x : X.Point) [X.Projective]

instance : Algebra.EssFiniteType k x.Local := by
  obtain ⟨s, hx, h⟩ := x.exists_chart
  let := (x.germ hx).toAlgebra
  have := IsScalarTower.of_algHom (x.germ hx)
  have := h.isAffine.isLocalization hx
  have := Algebra.EssFiniteType.of_isLocalization x.Local (Form.prime hx).asIdeal.primeCompl
  exact .comp k s.Chart _

instance : IsNoetherianRing x.Local := have := Projective.noetherian X; Algebra.EssFiniteType.isNoetherianRing k _

instance : Module.FaithfullyFlat x.Local x.Ring := by
  obtain ⟨s, hx, h⟩ := x.exists_chart
  let := (x.germ hx).toAlgebra
  have := h.isAffine.isLocalization hx
  let : Algebra s.Away x.Ring := (IsLocalization.Away.lift s.val (x.isUnit_ring_iff.2 hx)).toAlgebra
  have : IsScalarTower X.A s.Away x.Ring := .of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq s.val (x.isUnit_ring_iff.2 hx) a).symm
  have : IsScalarTower s.Chart x.Local x.Ring := .of_algebraMap_eq fun _ => rfl
  have : Module.Flat s.Away x.Ring := (Module.flat_iff_of_isLocalization _ (.powers s.val) _).2 inferInstance
  have := h.free
  have : Module.Flat x.Local x.Ring := (Module.flat_iff_of_isLocalization _ (Form.prime hx).asIdeal.primeCompl _).2 (.trans _ s.Away _)
  exact .of_flat_of_isLocalHom

theorem map_comap_local (I : Ideal X.A) [X.Homog I] :
    ((I.map (algebraMap _ x.Ring)).comap (algebraMap x.Local x.Ring)).map (algebraMap _ x.Ring) = I.map (algebraMap _ x.Ring) := by
  obtain ⟨s, hx, h⟩ := x.exists_chart
  refine le_antisymm Ideal.map_comap_le (Ideal.map_le_iff_le_comap.2 (le_of_forms fun b hb => ?_))
  obtain ⟨n, c, nc, m⟩ := h.isAffine.exists_mul hx b
  have e := x.frac_spec (b := s ^ n) (Form.pow_notMem_point hx n) m
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (x.isUnit_ring_iff.2 nc), ← map_mul, ← e]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap x.Local x.Ring) (x := x.frac (s ^ n) (c * b.val)) ?_)
  exact (Ideal.mul_unit_mem_iff_mem (I.map _) (x.isUnit_ring_iff.2 (Form.pow_notMem_point hx n))).1
    (Set.mem_of_eq_of_mem e (Ideal.mem_map_of_mem _ (I.mul_mem_left _ hb)))

theorem map_maximalIdeal_local : (IsLocalRing.maximalIdeal x.Local).map (algebraMap _ x.Ring) = IsLocalRing.maximalIdeal x.Ring := by
  simpa only [Localization.AtPrime.map_eq_maximalIdeal, IsLocalRing.maximalIdeal_comap] using x.map_comap_local x.ideal

theorem regular_local_iff : IsRegularLocalRing x.Local ↔ IsRegularLocalRing x.Ring := RegularLocal.iff_of_flat _ _ x.map_maximalIdeal_local

theorem smooth_local_iff : Algebra.FormallySmooth k x.Local ↔ Algebra.IsSmoothAt k x.ideal := by
  obtain ⟨s, hx, h⟩ := x.exists_chart
  let := (x.germ hx).toAlgebra
  have := IsScalarTower.of_algHom (x.germ hx)
  have := h.isAffine.isLocalization hx
  exact ((Smoothness.formallySmooth_iff_lifts (Form.prime hx).asIdeal.primeCompl _).trans (Smoothness.iff_lifts _).symm).trans (h.isSmoothAt_iff hx rfl)

end Point
end RamanujanBound.Variety
