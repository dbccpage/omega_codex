import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Primes

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Function
variable {k k' : Type} [CommRing k] [CommRing k'] {X Y : Variety k} (s : X.Form) (t : Y.Form) {a : X.A} {n : ℕ}

theorem Map.ker_onChart {Y : Variety k'} (f : Map Y X) : RingHom.ker (f.onChart s) = s.chartIdeal (RingHom.ker f.ring) := Ideal.ext fun z => by
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  rw [RingHom.mem_ker, f.onChart_frac s ha, s.frac_mem_chartIdeal ha, Form.frac_eq_zero _ (by simpa using f.map_mem ha)]
  simp

namespace Form

variable {s} in
theorem IsChart.comap (h : s.IsChart) {Y : Variety k'} (f : Map Y X) (surj : Surjective f.deg) (irr : X.irr.map f.ring ≤ Y.irr) : (f.form s).IsChart :=
  ⟨irr (Ideal.mem_map_of_mem _ h.mem_irr), surj.forall.2 fun g =>
    have ⟨n, a, ha, m, d⟩ := h.unit g
    ⟨n, f.ring a, by simpa using f.map_mem ha, m, by simpa using map_dvd f.ring d⟩⟩

def chartLift {B : Type} [CommRing B] (φ : X.A →+* B) (u : IsUnit (φ s.val)) : s.Chart →+* B := (IsLocalization.Away.lift s.val u).comp (algebraMap s.Chart s.Away)

theorem chartLift_frac {B : Type} [CommRing B] (φ : X.A →+* B) (u : IsUnit (φ s.val)) (ha : a ∈ X.deg (n • s.deg)) {b : B} :
    s.chartLift φ u (s.frac n a) = b ↔ φ a = b * φ s.val ^ n := by
  have : s.chartLift φ u (s.frac n a) * φ s.val ^ n = φ a := by simpa [chartLift] using congrArg (IsLocalization.Away.lift s.val u) (s.frac_spec ha)
  rw [← this, (u.pow n).mul_left_inj]

theorem chartLift_algebraMap {B : Type} [CommRing B] (φ : X.A →+* B) (u : IsUnit (φ s.val)) (c : k) : s.chartLift φ u (algebraMap k _ c) = φ (algebraMap k _ c) :=
  IsLocalization.Away.lift_eq s.val u (algebraMap k _ c)

instance [IsReduced X.A] : IsReduced s.Chart := isReduced_of_injective s.Chart.val Subtype.val_injective

variable {s} in
theorem isDomain_away [h : X.Integral] (hs : s.val ∈ X.irr.radical) {x : X.Point} (hx : s.val ∉ x.ideal) : IsDomain s.Away := by
  obtain ⟨⟨η, l⟩, m, hs⟩ := And.intro h.out hs
  have zero (a) (ha : a ∈ η.ideal) : ∃ n, s.val ^ n * a = 0 := (l ha _ hs).elim fun n e => ⟨m * n, by rwa [pow_mul]⟩
  have nη : s.val ∉ η.ideal := fun h => (zero _ h).elim fun n e => pow_notMem_point hx (n + 1) (by simp [pow_succ, e])
  have := IsLocalization.isPrime_of_isPrime_disjoint _ s.Away _ η.isPrime (Set.disjoint_left.2 ((Submonoid.powers_le (P := η.ideal.primeCompl)).2 nη))
  rw [(Ideal.map_eq_bot_iff_le_ker _).2 fun a ha => (zero a ha).elim fun n e =>
    (IsLocalization.map_eq_zero_iff (.powers s.val) s.Away a).2 ⟨⟨_, n, rfl⟩, e⟩] at this
  exact .of_bot_isPrime _

theorem frac_prod {ι : Type*} (T : Finset ι) {m : ι → ℕ} {a : ι → X.A} (h : ∀ i, a i ∈ X.deg (m i • s.deg)) :
    ∏ i ∈ T, s.frac (m i) (a i) = s.frac (∑ i ∈ T, m i) (∏ i ∈ T, a i) := by
  induction T using Finset.cons_induction with
  | empty => simpa using (s.frac_self 0).symm
  | cons i T _ ih => rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, ih, s.frac_mul (h i)]

theorem onChart_cut_surjective (J : Ideal X.A) [X.Homog J] : Surjective ((X.cutMap J).onChart s) := fun z => by
  obtain ⟨n, _, ⟨a, ha, rfl⟩, rfl⟩ := exists_frac _ z
  exact ⟨_, (X.cutMap J).onChart_frac s ha⟩

def cutChart (J : Ideal X.A) [X.Homog J] : (s.Chart ⧸ s.chartIdeal J) ≃ₐ[k] ((X.cutMap J).form s).Chart :=
  (Ideal.quotientEquivAlgOfEq k (((X.cutMap J).ker_onChart s).trans (congrArg _ Ideal.mk_ker)).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (X.cutMap J).chartAlg s ⟨1, by simp⟩) (s.onChart_cut_surjective J))

@[simp] theorem cutChart_mk (J : Ideal X.A) [X.Homog J] (z : s.Chart) : s.cutChart J (Ideal.Quotient.mk _ z) = (X.cutMap J).onChart s z := rfl

@[simps] def outer : (X.prod Y).Form := ⟨(s.deg, t.deg), s.val ⊗ₜ t.val, Submodule.apply_mem_map₂ _ s.mem t.mem⟩

theorem fst_mul_snd (a : X.A) (b : Y.A) : (X.fst Y).ring a * (X.snd Y).ring b = a ⊗ₜ b :=
  show a ⊗ₜ[k] 1 * 1 ⊗ₜ[k] b = a ⊗ₜ[k] b by simp

theorem outer_mem_irr (hs : s.val ∈ X.irr) (ht : t.val ∈ Y.irr) : (s.outer t).val ∈ (X.prod Y).irr :=
  Set.mem_of_eq_of_mem (fst_mul_snd s.val t.val).symm (Ideal.mul_mem_mul (Ideal.mem_map_of_mem (X.fst Y).ring hs) (Ideal.mem_map_of_mem (X.snd Y).ring ht))

theorem fst_dvd_outer : ∃ m, (X.fst Y).ring s.val ∣ (s.outer t).val ^ m := ⟨1, Dvd.intro _ ((fst_mul_snd _ t.val).trans (pow_one _).symm)⟩
theorem snd_dvd_outer : ∃ m, (X.snd Y).ring t.val ∣ (s.outer t).val ^ m := ⟨1, Dvd.intro_left _ ((fst_mul_snd s.val _).trans (pow_one _).symm)⟩

variable {s t} in
theorem IsChart.outer (hs : s.IsChart) (ht : t.IsChart) : (s.outer t).IsChart := by
  refine ⟨s.outer_mem_irr t hs.mem_irr ht.mem_irr, fun g => ?_⟩
  obtain ⟨⟨n, a, ha, m, d⟩, n', a', ha', m', d'⟩ := And.intro (hs.unit g.1) (ht.unit g.2)
  obtain ⟨c, e⟩ : a * s.val ^ n' ∣ s.val ^ (m + n' + (m' + n)) := by rw [pow_add, pow_add]; exact (mul_dvd_mul_right d _).mul_right _
  obtain ⟨c', e'⟩ : a' * t.val ^ n ∣ t.val ^ (m + n' + (m' + n)) := by rw [pow_add, pow_add _ m']; exact (mul_dvd_mul_right d' _).mul_left _
  have := X.mul_mem (l := g.1 + (n + n') • s.deg) ha (X.pow_mem s.mem n') (by module)
  refine ⟨n + n', _, Submodule.apply_mem_map₂ _ this (Y.mul_mem (l := g.2 + (n + n') • t.deg) ha' (Y.pow_mem t.mem n) (by module)), m + n' + (m' + n), c ⊗ₜ c', ?_⟩
  change (s.val ⊗ₜ[k] t.val) ^ _ = (a * s.val ^ n') ⊗ₜ[k] (a' * t.val ^ n) * c ⊗ₜ[k] c'
  simp [e, e']

def toProdChart : s.Chart ⊗[k] t.Chart →ₐ[k] (s.outer t).Chart :=
  Algebra.TensorProduct.productMap ((X.fst Y).chartAlg s (s.fst_dvd_outer t)) ((X.snd Y).chartAlg t (s.snd_dvd_outer t))

theorem toProdChart_frac {b : Y.A} (ha : a ∈ X.deg (n • s.deg)) (hb : b ∈ Y.deg (n • t.deg)) :
    s.toProdChart t (s.frac n a ⊗ₜ t.frac n b) = (s.outer t).frac n (a ⊗ₜ b) := by
  refine ((s.outer t).eq_frac_iff (Submodule.apply_mem_map₂ _ ha hb)).2 ?_
  have := congr($((X.fst Y).chartTo_spec s (s.fst_dvd_outer t) ha) * $((X.snd Y).chartTo_spec t (s.snd_dvd_outer t) hb))
  rwa [mul_mul_mul_comm, ← mul_pow, ← map_mul, ← map_mul, fst_mul_snd, fst_mul_snd] at this

theorem toProdChart_surjective : Surjective (s.toProdChart t) := fun z => by
  obtain ⟨n, a, ha, rfl⟩ := exists_frac _ z
  have : (X.prod Y).deg (n • (s.outer t).deg) ≤ (s.toProdChart t).range.toSubmodule.comap ((s.outer t).frac n) :=
    Submodule.map₂_le.2 fun a ha b hb => Submodule.mem_comap.2 ((Subalgebra.mem_toSubmodule _).2
      ((AlgHom.mem_range _).2 ⟨s.frac n a ⊗ₜ t.frac n b, s.toProdChart_frac (n := n) t ha hb⟩))
  exact (AlgHom.mem_range _).1 (this ha)

theorem toProdChart_bijective : Bijective (s.toProdChart t) := by
  refine ⟨?_, s.toProdChart_surjective t⟩
  · let φ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k X.A s.Away) (IsScalarTower.toAlgHom k Y.A t.Away)
    have u : IsUnit (φ (s.val ⊗ₜ t.val)) := by
      simpa [φ] using (s.isUnit_away.map (Algebra.TensorProduct.includeLeftRingHom (R := k))).mul (t.isUnit_away.map Algebra.TensorProduct.includeRight)
    let ψ := (s.outer t).chartLift φ.toRingHom u
    have e (z) : ψ (s.toProdChart t z) = map s.Chart.val.toLinearMap t.Chart.val.toLinearMap z := by
      induction z with
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul z w =>
        obtain ⟨n, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := ((s.eventually_frac z).and (t.eventually_frac w)).exists
        rw [s.toProdChart_frac t ha hb]
        exact ((s.outer t).chartLift_frac φ.toRingHom u (Submodule.apply_mem_map₂ _ ha hb)).2
          (show φ (a ⊗ₜ b) = _ * φ (s.val ⊗ₜ t.val) ^ n by simp [φ, s.frac_spec ha, t.frac_spec hb])
    obtain ⟨⟨r, hr⟩, r', hr'⟩ := And.intro s.exists_retraction t.exists_retraction
    refine LeftInverse.injective (g := fun z => map r r' (ψ z)) fun z => ?_
    simp only [e]
    clear e
    induction z <;> simp [*]

def prodChart : s.Chart ⊗[k] t.Chart ≃ₐ[k] (s.outer t).Chart := .ofBijective _ (s.toProdChart_bijective t)

section
variable (K : Type) [CommRing K] [Algebra k K]

def toExtendChart : K ⊗[k] s.Chart →ₐ[K] ((X.extendMap K).form s).Chart :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId ..) ⟨(X.extendMap K).onChart s, (X.extendMap K).chartTo_algebraMap s _⟩

theorem toExtendChart_frac (c : K) (ha : a ∈ X.deg (n • s.deg)) : s.toExtendChart K (c ⊗ₜ s.frac n a) = ((X.extendMap K).form s).frac n (c ⊗ₜ a) := by
  rw [tmul_eq_smul_one_tmul c a, map_smul, Algebra.smul_def]
  exact congrArg (_ * ·) ((X.extendMap K).onChart_frac s ha)

theorem toExtendChart_bijective : Bijective (s.toExtendChart K) := by
  refine ⟨?_, fun z => ?_⟩
  · let φ := Algebra.TensorProduct.map (.id k K) (IsScalarTower.toAlgHom k X.A s.Away)
    have u : IsUnit (φ.toRingHom ((X.extendMap K).form s).val) := s.isUnit_away.map Algebra.TensorProduct.includeRight
    let ψ := ((X.extendMap K).form s).chartLift φ.toRingHom u
    have e (z) : ψ (s.toExtendChart K z) = s.Chart.val.toLinearMap.lTensor K z := by
      induction z with
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul c z =>
        obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
        rw [s.toExtendChart_frac K c ha]
        exact (((X.extendMap K).form s).chartLift_frac φ.toRingHom u (Submodule.tmul_mem_baseChange_of_mem c ha)).2
          (show φ (c ⊗ₜ a) = _ * φ (1 ⊗ₜ s.val) ^ n by simp [φ, s.frac_spec ha])
    obtain ⟨r, hr⟩ := s.exists_retraction
    refine LeftInverse.injective (g := fun z => r.lTensor K (ψ z)) fun z => ?_
    simp only [e]
    clear e
    induction z <;> simp [*]
  · obtain ⟨n, _, ⟨w, rfl⟩, rfl⟩ := exists_frac _ z
    change _ ∈ (s.toExtendChart K).range
    induction w with
    | add z w hz hw => rw [map_add, map_add]; exact add_mem hz hw
    | tmul c a => exact ⟨_, s.toExtendChart_frac K c a.2⟩

def extendChart : K ⊗[k] s.Chart ≃ₐ[K] ((X.extendMap K).form s).Chart := .ofBijective _ (s.toExtendChart_bijective K)

end

variable (k) {σ : Type} [Finite σ] (i : σ)

@[simps] def ofVariable : (space k σ).Form := ⟨(1 : ℤ), .X i, MvPolynomial.isWeightedHomogeneous_X ..⟩

theorem isChart_ofVariable : (ofVariable k i).IsChart := by
  refine ⟨?_, fun (g : ℤ) => ⟨(-g).toNat, (ofVariable k i).val ^ g.toNat, ?_, _, dvd_rfl⟩⟩
  · change MvPolynomial.X i ∈ ∏ _ : Unit, Ideal.span (MvPolynomial.X (R := k) '' .univ)
    rw [Fintype.prod_unique]
    exact Ideal.subset_span ⟨i, trivial, rfl⟩
  · convert (space k σ).pow_mem (ofVariable k i).mem g.toNat using 2
    exact show g + (-g).toNat • (1 : ℤ) = g.toNat • (1 : ℤ) by simp; omega

def toSpaceChart : MvPolynomial {j // j ≠ i} k →ₐ[k] (ofVariable k i).Chart := MvPolynomial.aeval fun j => (ofVariable k i).frac 1 (ofVariable k j.1).val

theorem toSpaceChart_bijective : Bijective (toSpaceChart k i) := by
  classical
  have mem (j : σ) : (ofVariable k j).val ∈ (space k σ).deg (1 • (ofVariable k i).deg) := (ofVariable k j).mem
  refine ⟨?_, fun z => ?_⟩
  · let φ : MvPolynomial σ k →+* MvPolynomial {j // j ≠ i} k := MvPolynomial.eval₂Hom MvPolynomial.C fun j => if h : j = i then 1 else .X ⟨j, h⟩
    have u : IsUnit (φ (.X i)) := by simp [φ]
    obtain ⟨ψ, h, h'⟩ : ∃ ψ : (ofVariable k i).Chart →+* MvPolynomial {j // j ≠ i} k, (∀ c, ψ (algebraMap k _ c) = φ (.C c)) ∧
        ∀ j : {j // j ≠ i}, ψ ((ofVariable k i).frac 1 (ofVariable k j.1).val) = .X j :=
      ⟨(ofVariable k i).chartLift φ u, (ofVariable k i).chartLift_algebraMap φ u, fun j =>
        ((ofVariable k i).chartLift_frac φ u (mem j)).2 (show φ (.X j) = .X j * φ (.X i) ^ 1 by simp [φ, j.2])⟩
    refine LeftInverse.injective (g := ψ) fun z => ?_
    induction z using MvPolynomial.induction_on with
    | C c => rw [toSpaceChart, MvPolynomial.aeval_C, h]; simp [φ]
    | add z w hz hw => simp only [map_add, hz, hw]
    | mul_X z j hz => rw [map_mul, map_mul, hz, toSpaceChart, MvPolynomial.aeval_X, h']
  · obtain ⟨n, a, ha, rfl⟩ := exists_frac _ z
    change _ ∈ (toSpaceChart k i).range
    have e : a = ∑ d ∈ MvPolynomial.support a, (show MvPolynomial σ k from a).coeff d • ∏ j ∈ d.support, (ofVariable k j).val ^ d j :=
      (MvPolynomial.as_sum a).trans (Finset.sum_congr rfl fun d _ => MvPolynomial.monomial_eq.trans MvPolynomial.C_mul')
    rw [e, map_sum]
    refine sum_mem fun d hd => ?_
    have : Finsupp.weight (fun _ => (1 : ℤ)) d = n • (1 : ℤ) := ha (MvPolynomial.mem_support_iff.1 hd)
    replace : ∑ j ∈ d.support, 1 * d j = n := by zify; simpa [Finsupp.weight_apply, Finsupp.sum] using this
    rw [map_smul, ← this, ← frac_prod _ _ fun j => by simpa only [one_mul, one_smul] using (space k σ).pow_mem (mem j) (d j)]
    refine Subalgebra.smul_mem _ (Subalgebra.prod_mem _ fun j _ => ?_) _
    rw [← frac_pow _ (mem j)]
    refine Subalgebra.pow_mem _ ?_ _
    by_cases h : j = i
    · rw [h, (congrArg _ (pow_one _).symm).trans ((ofVariable k i).frac_self 1)]; exact Subalgebra.one_mem _
    · exact ⟨.X ⟨j, h⟩, MvPolynomial.aeval_X ..⟩

def spaceChart : MvPolynomial {j // j ≠ i} k ≃ₐ[k] (ofVariable k i).Chart := .ofBijective _ (toSpaceChart_bijective k i)

end Form
end RamanujanBound.Variety
