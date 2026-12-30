import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.ClosedImage
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Etale
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Nakayama
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.Families
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

namespace RamanujanBound.Formal.Space.Premodel
open TopologicalSpace Filter Variety IsLocalRing
variable {k : Type} [Field k] {p : ℕ} [IsAlgClosed k] {𝔛 : Space k p} (M : 𝔛.Premodel) {x : 𝔛.Z} {U : Opens 𝔛.Z} {s : M.X.Form} {n : ℕ}
  {a : M.X.A} (c : 𝔛.IsChart U) (b : 𝔛.IsBasic (M.ring s.val) U)

section
include b

omit [IsAlgClosed k] in
theorem notMem_of_isBasic (h : x ∈ U) : s.val ∉ (M.pt x).ideal := M.mem_opens.1 (M.eq_opens b ▸ h)

include c

theorem exists_inverse : ∃ v ∈ 𝔛.deg U (-M.weight s.deg), M.on U s.val * v = 1 :=
  𝔛.exists_inverse c (M.on_mem U s.mem) fun x h => by simpa using ((b x).1 h).2

theorem isUnit_on : IsUnit (M.on U s.val) := let ⟨_, _, e⟩ := M.exists_inverse c b; .of_mul_eq_one _ e

theorem chartLift_mem (z : s.Chart) : chartLift s _ (M.isUnit_on c b) z ∈ 𝔛.deg U 0 := by
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  obtain ⟨v, hv, e⟩ := M.exists_inverse c b
  have := SetLike.mul_mem_graded (SetLike.pow_mem_graded n hv) (M.on_mem U ha)
  rwa [← chartLift_frac s _ (M.isUnit_on c b) ha, ← mul_assoc, ← mul_pow, mul_comm v, e, one_pow, one_mul, map_nsmul, smul_neg, neg_add_cancel] at this

end

noncomputable def toChart : s.Chart →ₐ[k] 𝔛.deg U 0 where
  toFun z := ⟨_, M.chartLift_mem c b z⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul ..)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add ..)
  commutes' _ := Subtype.ext (AlgHom.commutes ..)

theorem toChart_frac (ha : a ∈ M.X.deg (n • s.deg)) : M.on U s.val ^ n * M.toChart c b (s.frac n a) = M.on U a :=
  chartLift_frac s _ (M.isUnit_on c b) ha

variable [Fact p.Prime] [CharP k p]

theorem series_toChart (h : x ∈ U) (z : s.Chart) : 𝔛.series h (M.toChart c b z) = M.expand (M.notMem_of_isBasic b h) z := by
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  refine ((M.isUnit_taylor (M.notMem_of_isBasic b h)).pow n).mul_left_cancel ?_
  simpa only [map_mul, map_pow, M.series_on, M.expand_frac _ ha] using congrArg (𝔛.series h) (M.toChart_frac c b ha)

variable (pos : 0 < M.weight s.deg)
include pos

theorem exists_monic (f : 𝔛.deg U 0) :
    ∃ P : Polynomial s.Chart, P.Monic ∧ ∀ x (h : x ∈ U), 𝔛.ev h (P.eval₂ (M.toChart c b).toRingHom f).1 = 0 := by
  have fam : 𝔛.IsFamily (M.weight s.deg) fun V => M.on V s.val := ⟨fun _ => M.on_mem _ s.mem, by simp⟩
  have ext : ∀ᶠ m : ℕ in atTop, ∃ a, 𝔛.IsFamily (m * M.weight s.deg + 0) a ∧ M.on U s.val ^ m * f - a U ∈ 𝔛.ideal U := by
    obtain rfl : U = 𝔛.support fun V => M.on V s.val := SetLike.ext fun x => by rw [fam.mem_support, b x]; simp [Space.value]
    exact 𝔛.eventually_extend fam c f.2
  obtain ⟨m, hm, gen, a, ha, e⟩ := ((eventually_gt_atTop 0).and ((M.polarises pos).ample.generated.and ext)).exists
  obtain ⟨w, ew⟩ := Int.eq_ofNat_of_zero_le pos.le
  rw [add_zero, ew, ← Nat.cast_mul] at ha
  obtain ⟨l, τ, hτ, cover⟩ := gen.exists_forms
  obtain ⟨N, q, hq, E⟩ := 𝔛.exists_equation (Nat.mul_pos hm (by omega)) (fun i => M.regular (hτ i) (by simp [ew]))
    (fun z => ((irr_le_radical_span fun i => ⟨_, _, hτ i⟩).1 cover (M.pt z)).imp fun i => mt (M.mem_pt_iff (hτ i)).2) ha.regular
  refine ⟨_, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt fun j => (q j).aeval fun i => s.frac m (τ i)), fun x h => ?_⟩
  let χ : 𝔛.deg U 0 →ₐ[k] k := (𝔛.ev h).comp (IsScalarTower.toAlgHom k _ _)
  have e₁ : 𝔛.value x a = M.value x s.val ^ m * χ f := by
    have := 𝔛.ev_eq_zero c h e
    rwa [map_sub, sub_eq_zero, ha.ev c, map_mul, map_pow, M.ev_on, eq_comm] at this
  have e₂ (i) : M.value x (τ i) = M.value x s.val ^ m * χ (M.toChart c b (s.frac m (τ i))) := by
    rw [← M.ev_on h, ← M.toChart_frac c b (hτ i), map_mul, map_pow, M.ev_on]; rfl
  have e₃ (j) (u : k) (v : Fin l → k) : (q j).aeval (fun i => u * v i) = u ^ (N - j) * (q j).aeval v := by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact Finset.sum_congr rfl fun α m => by rw [← (hq j).degree_eq_sum_deg_support m, mul_left_comm]
  refine (mul_eq_zero_iff_left (pow_ne_zero N (pow_ne_zero m (show M.value x s.val ≠ 0 from ((b x).1 h).2)))).1 (.trans ?_ (E x))
  change _ * χ _ = _
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_add, map_sum,
    map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.comp_aeval_apply, e₁, e₂, e₃, mul_add, Finset.mul_sum, mul_pow]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [mul_mul_mul_comm, pow_sub_mul_pow _ j.2.le])

variable {M} (E : M.IsEtale) (inj : M.pt.Injective)
include E inj

theorem exists_sub_toChart (N : ℕ) (f : 𝔛.deg U 0) : ∃ z, f.1 - M.toChart c b z ∈ 𝔛.ideal U ^ N := by
  let := (M.toChart c b).toAlgebra
  have := IsScalarTower.of_algHom (M.toChart c b)
  have := 𝔛.noetherian c
  have : Algebra.FiniteType k (𝔛.deg U 0 ⧸ 𝔛.ideal₀ U) := 𝔛.finiteType c
  have := Algebra.FiniteType.of_restrictScalars_finiteType k s.Chart (𝔛.deg U 0 ⧸ 𝔛.ideal₀ U)
  have : Algebra.IsIntegral s.Chart (𝔛.deg U 0 ⧸ 𝔛.ideal₀ U) := ⟨Ideal.Quotient.mk_surjective.forall.2 fun f => by
    obtain ⟨P, m, e⟩ := M.exists_monic c b pos f
    obtain ⟨N, h⟩ := 𝔛.exists_pow_mem c (Subtype.property _) e
    refine ⟨P ^ N, m.pow N, (Polynomial.hom_eval₂ _ (M.toChart c b).toRingHom (Ideal.Quotient.mk _) f).symm.trans ?_⟩
    rwa [Ideal.Quotient.eq_zero_iff_mem, Polynomial.eval₂_pow]⟩
  have := Algebra.IsIntegral.finite (R := s.Chart) (A := 𝔛.deg U 0 ⧸ 𝔛.ideal₀ U)
  refine (exists_sub_mem_pow (R := s.Chart) (𝔛.ideal₀ U) (fun m _ f => ?_) (fun m n _ _ l => ?_) N f).imp fun z h =>
    Ideal.le_comap_pow _ _ (Ideal.pow_le_pow_right N.le_succ h)
  all_goals obtain ⟨x, h, e⟩ := 𝔛.exists_of_isMaximal c m
  · refine (E.exists_jet pos (M.notMem_of_isBasic b h) (𝔛.series h f)).imp fun z H =>
      Ideal.pow_right_mono (fun f m => (e f).2 ?_) 2 ((𝔛.isTaylor c h).mem_pow ?_)
    · simpa [MvPowerSeries.isUnit_iff_constantCoeff] using m
    · rwa [← M.series_toChart c b h, ← map_sub] at H
  obtain ⟨y, h', e'⟩ := 𝔛.exists_of_isMaximal c n
  have key {x} (h : x ∈ U) (z) : 𝔛.ev h (M.toChart c b z) = 0 ↔ ¬ IsUnit (M.expand (M.notMem_of_isBasic b h) z) := by
    simp [← M.series_toChart c b h, MvPowerSeries.isUnit_iff_constantCoeff]
  obtain rfl : x = y := inj <| (M.isMax_pt x).eq_of_le <| le_of_forms fun a ha => by
    obtain ⟨j, t, -, ht, A⟩ := M.exists_associated pos (M.notMem_of_isBasic b h') a
    refine not_not.1 fun n => (key h' _).1 ((e' _).1 (l ((e _).2 ((key h _).2 ?_)))) (A.isUnit_iff.2 (M.isUnit_taylor n))
    rw [(M.associated_frac _ ht).isUnit_iff, M.isUnit_taylor_iff ht, not_not]
    exact Ideal.mul_mem_left _ _ ha
  exact SetLike.ext fun f => (e f).trans (e' f).symm

include c b in
theorem exists_fraction {g : M.X.G} {f : 𝔛.O U} (hf : f ∈ 𝔛.deg U (M.weight g)) (N : ℕ) :
    ∃ m : ℕ, ∃ a ∈ M.X.deg (g + m • s.deg), M.on U s.val ^ m * f - M.on U a ∈ 𝔛.ideal U ^ N := by
  obtain ⟨m, gen⟩ := ((M.polarises pos).ample.eventually_generated g).exists
  obtain ⟨l, τ, hτ, cover⟩ := gen.exists_forms
  obtain ⟨v, hv, one⟩ := 𝔛.exists_partition c (fun i => M.on_mem U (hτ i)) fun z h =>
    ((irr_le_radical_span fun i => ⟨_, _, hτ i⟩).1 cover (M.pt z)).imp fun i => M.ev_on h _ ▸ mt (M.mem_pt_iff (hτ i)).2
  choose z hz using fun i => exists_sub_toChart c b pos E inj N ⟨v i * (f * M.on U s.val ^ m), by
    simpa only [map_add, map_nsmul, neg_add_cancel] using
      SetLike.mul_mem_graded (hv i) (SetLike.mul_mem_graded hf (SetLike.pow_mem_graded m (M.on_mem U s.mem)))⟩
  obtain ⟨n, H⟩ := (eventually_all.2 fun i => s.eventually_frac (z i)).exists
  choose a ha e using H
  refine ⟨m + n, ∑ i, τ i * a i, sum_mem fun i _ => M.X.mul_mem (hτ i) (ha i) (by rw [add_smul, add_assoc]), ?_⟩
  rw [← one_mul (_ * f), ← one, Finset.sum_mul, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  convert Ideal.mul_mem_left _ (M.on U (τ i) * M.on U s.val ^ n) (hz i) using 1
  rw [map_mul, ← M.toChart_frac c b (ha i), e]
  ring

omit pos

theorem map_vanishing (x : 𝔛.Z) : M.vanishing.map (M.taylor x) = 𝔛.idealAt x := by
  obtain ⟨s, pos, c, h, -⟩ := M.exists_form (M.isEmbedding_of_injective inj) (x := x) univ_mem
  refine (M.map_vanishing_le x).antisymm <| Submodule.le_of_le_smul_of_le_jacobson_bot (I := 𝔛.idealAt x) (Submodule.fg_span (Set.finite_range _))
    ((idealAt_le_ker x).trans ((le_maximalIdeal (RingHom.ker_ne_top _)).trans (maximalIdeal_le_jacobson _))) ?_
  refine (𝔛.map_ideal_series c h).ge.trans <| Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun j => ?_
  obtain ⟨u, -, v, hv, e⟩ := 𝔛.exists_units c (𝔛.weight j)
  obtain ⟨m, a, ha, H⟩ := exists_fraction c (M.isBasic s) pos E inj (g := 0) (f := v * 𝔛.t _ j)
    (by simpa using SetLike.mul_mem_graded hv (𝔛.t_mem j c)) 2
  have : M.on _ a ∈ 𝔛.ideal (M.opens s) ^ 1 := (pow_one (𝔛.ideal _)).ge <| (Submodule.sub_mem_iff_right _ <|
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)))).1 (Ideal.pow_le_self two_ne_zero H)
  obtain ⟨n, I⟩ := (𝔛.eventually_taylor_mul_mem (M.ring_mem s.mem) (M.ring_mem ha) (N := 1)
    (by simpa using (𝔛.mem_ideal_pow c (M.on_mem _ ha)).1 this)).exists
  replace I := Ideal.mem_map_of_mem (M.taylor x) ((M.mem_vanishing (s ^ n * ⟨_, a, ha⟩)).2 (by simpa using I))
  rw [Form.val_mul, map_mul, Form.val_pow, map_pow, Ideal.unit_mul_mem_iff_mem _ ((M.isUnit_taylor (M.mem_opens.1 h)).pow n)] at I
  replace H := Ideal.mem_map_of_mem (𝔛.series h) H
  rw [Ideal.map_pow, 𝔛.map_ideal_series c, sq, map_sub, M.series_on] at H
  rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ (.of_mul_eq_one_right _ e), ← Ideal.unit_mul_mem_iff_mem _ ((M.isUnit_on c (M.isBasic s)).pow m)]
  exact Submodule.mem_sup.2 ⟨_, I, _, H, add_sub_cancel ..⟩

noncomputable abbrev IsEtale.model : 𝔛.Model where
  toPremodel := M
  I := M.vanishing
  isEmbedding := M.isEmbedding_of_injective inj
  range_pt := M.range_eq
  map_ideal {U} c := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 <| le_of_forms fun a m => ?_) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
    · exact (pow_one (𝔛.ideal U)).le ((𝔛.mem_ideal_pow c (M.on_mem U a.mem)).2 fun x _ => by simpa using (M.mem_vanishing a).1 m x)
    refine 𝔛.mem_of_series c ?_ (𝔛.t_mem j c) fun x h => ?_
    · obtain ⟨n, a, e⟩ := exists_forms (I := M.vanishing) (IsNoetherian.noetherian _)
      rw [← e, Ideal.map_span, ← Set.range_comp]
      exact Ideal.homogeneous_span _ _ (Set.forall_mem_range.2 fun i => ⟨_, M.on_mem U (a i).mem⟩)
    · rw [Ideal.map_mapₐ, show (𝔛.series h).comp (M.on U) = M.taylor x from AlgHom.ext (M.series_on h), map_vanishing E inj, ← 𝔛.map_ideal_series c h]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  fraction n c pos b hf := exists_fraction c b pos E inj hf n
  kernel {U s a} n c pos b H := by
    have : M.X.Homog ((M.vanishing ^ n).colon (Ideal.span {a.val})) := .of_mod <| M.X.O.homog_of_proj fun g t m =>
      Ideal.mem_colon_span_singleton.2 <| by
        have := M.X.O.proj_mem_of_mem (S := M.vanishing ^ n) (m := t • a.val) (Ideal.mem_colon_span_singleton.1 m) (g + a.deg)
        rwa [M.X.O.proj_smul_right a.mem, add_sub_cancel_right] at this
    suffices M.X.zeros ((M.vanishing ^ n).colon (Ideal.span {a.val})) ⊆ M.X.zeros (.span {s.val}) by
      obtain ⟨i, hi⟩ := (M.polarises pos).mem_radical s.mem
      obtain ⟨j, hj⟩ := zeros_subset_iff.1 this (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hi)
      exact ⟨(i + 1) * j, by rwa [pow_mul, pow_succ', ← Ideal.mem_colon_span_singleton]⟩
    refine fun ξ z => (Ideal.span_singleton_le_iff_mem _).2 (not_not.1 fun ns => ?_)
    obtain ⟨y, l, max, ns⟩ := Point.exists_isMax_notMem ns
    replace z := mem_zeros_of_le z l
    obtain ⟨x, rfl⟩ := M.range_eq.ge ⟨Ideal.IsPrime.le_of_pow_le (Ideal.le_colon.trans z), max⟩
    have h : x ∈ U := M.eq_opens b ▸ M.mem_opens.2 ns
    replace H := Ideal.mem_map_of_mem (𝔛.series h) H
    rw [Ideal.map_pow, 𝔛.map_ideal_series c, ← map_vanishing E inj, ← Ideal.map_pow, 𝔛.series_res] at H
    obtain ⟨t, nt, m⟩ := E.exists_mul_mem H
    exact nt (z (Ideal.mem_colon_span_singleton.2 m))

end RamanujanBound.Formal.Space.Premodel
