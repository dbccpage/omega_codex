import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.SurjectiveFibres
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GenericFibre
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Main

noncomputable section
namespace RamanujanBound.Variety
open Function MvPolynomial Average
variable {k K : Type} [Field k] [Field K] [Algebra k K] {P X : Variety k}

theorem IsGeneric.exists_numerator {ι : Type} {a : ι → K} (ha : IsGeneric k a) {g : X.G} {s : (X.extend K).A} (hs : s ∈ (X.extend K).deg g) :
    ∃ (q : MvPolynomial ι k) (p : MvPolynomial ι X.A), aeval a q ≠ 0 ∧ (∀ m, p.coeff m ∈ X.deg g) ∧
      p.eval₂ (X.extendMap K).ring (fun i => algebraMap K _ (a i)) = aeval a q • s := by
  classical
  have ev (q : MvPolynomial ι k) : (q.map (algebraMap k X.A)).eval₂ (X.extendMap K).ring (fun i => algebraMap K _ (a i)) =
      algebraMap K _ (aeval a q) := by
    rw [eval₂_map, aeval_def, eval₂_comp_left]
    exact congrArg (eval₂ · _ q) (RingHom.ext fun c => Map.Linear.commutes (f := X.extendMap K) c)
  have mem (q : MvPolynomial ι k) {p : MvPolynomial ι X.A} (h : ∀ m, p.coeff m ∈ X.deg g) (m) : (q.map (algebraMap k X.A) * p).coeff m ∈ X.deg g := by
    simpa only [coeff_mul, coeff_map, ← Algebra.smul_def] using sum_mem fun _ _ => Submodule.smul_mem _ _ (h _)
  rw [show (X.extend K).deg g = _ from Submodule.baseChange_eq_span ..] at hs
  induction hs using Submodule.closure_induction with
  | zero => exact ⟨1, 0, by simp, by simp, (eval₂_zero ..).trans (smul_zero _).symm⟩
  | add s t _ _ h h' =>
    obtain ⟨⟨q, p, n, h, e⟩, q', p', n', h', e'⟩ := And.intro h h'
    refine ⟨q * q', q'.map (algebraMap k X.A) * p + q.map (algebraMap k X.A) * p', by simp [n, n'], fun m => add_mem (mem _ h m) (mem _ h' m), ?_⟩
    simp only [eval₂_add, eval₂_mul, ev, e, e', ← Algebra.smul_def, map_mul]
    module
  | smul_mem z s hs =>
    obtain ⟨c, hc, rfl⟩ := hs
    obtain ⟨p, q, rfl⟩ := ha.fraction z
    by_cases n : aeval a q = 0
    · exact ⟨1, 0, by simp [n]⟩
    refine ⟨q, p.map (algebraMap k X.A) * C c, n, mem _ fun m => by rw [coeff_C]; split_ifs; exacts [hc, zero_mem _], ?_⟩
    rw [eval₂_mul, ev, eval₂_C, ← Algebra.smul_def, smul_smul, mul_div_cancel₀ _ n]
    rfl

namespace Params.Dominant
variable {B : P.Params} {f : Map P X} (h : B.Dominant f)
include h

theorem coeff_mem {S : Type} [CommRing S] (ψ : P.A →+* S) (ker : ∀ c, ψ c = 0 → c ∈ P.torsion P.A) {a : B.τ → S}
    (e : ∀ v, ψ (B.eqn v) = a v * ψ (B.lead (B.block v))) {g : X.G} {p : MvPolynomial B.τ X.A} (hp : ∀ m, p.coeff m ∈ X.deg g)
    (z : p.eval₂ (ψ.comp f.ring) a = 0) (m) : p.coeff m ∈ X.torsion X.A := by
  classical
  by_cases hm : m ∈ p.support
  swap; · simp [notMem_support_iff.1 hm]
  let n (m : B.τ →₀ ℕ) (j) := ∑ v with B.block v = j, m v
  have le {m} (hm : m ∈ p.support) (j) : n m j ≤ p.totalDegree :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset ..)).trans (by simpa [Finsupp.sum_fintype] using le_totalDegree hm)
  let E (m : B.τ →₀ ℕ) : B.ι ⊕ B.τ →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim (p.totalDegree - n m ·) m)
  have inj : Injective E := fun _ _ e => Finsupp.ext fun v => congr($e (.inr v))
  have := h g (Finsupp.equivFunOnFinite.symm fun _ => p.totalDegree) (∑ m ∈ p.support, monomial (E m) (p.coeff m)) (fun l => ?_)
    (.sum _ _ _ fun m hm => isWeightedHomogeneous_monomial _ _ _ ?_) (ker _ ?_) (E m)
  · simpa only [coeff_sum, coeff_monomial, inj.eq_iff, Finset.sum_ite_eq', hm, ite_true] using this
  · rw [coeff_sum]
    exact sum_mem fun m _ => by rw [coeff_monomial]; split_ifs <;> simp [hp]
  · ext j
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_ite, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, id]
    simpa [E, n, Finset.sum_filter, apply_ite (HMul.hMul _)] using Nat.sub_add_cancel (le hm j)
  · rw [← zero_mul (∏ j, ψ (B.lead j) ^ p.totalDegree), ← z, eval₂_eq' _ _ p, Finset.sum_mul, eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have : ∏ j, ψ (B.lead j) ^ p.totalDegree = (∏ j, ψ (B.lead j) ^ (p.totalDegree - n m j)) * ∏ v, ψ (B.lead (B.block v)) ^ m v := by
      rw [← Finset.prod_fiberwise .univ B.block, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_sub_mul_pow _ (le hm j), ← Finset.prod_pow_eq_pow_sum]
      exact congrArg _ (Finset.prod_congr rfl (by simp +contextual))
    simp [this, eval₂_monomial, E, e, mul_pow, Finset.prod_mul_distrib]
    ring

variable [P.Integral] [X.Integral] [f.Linear]

theorem horizontal : (family B).Horizontal P.generic := by
  classical
  have top := Ideal.IsPrime.ne_top (I := X.torsion X.A) inferInstance
  have ker (c) (e : algebraMap P.A P.generic.ideal.ResidueField c = 0) := P.generic_ideal.le (Ideal.algebraMap_residueField_eq_zero.1 e)
  have lead (j) : B.lead j ∉ P.torsion P.A := fun t => top <| (Ideal.eq_top_iff_one _).2 <| by
    simpa using h 0 _ (.X (.inl j)) (fun m => by rw [coeff_X]; split_ifs <;> simp [X.one_mem]) (isWeightedHomogeneous_X ..) (by simpa) (.single (.inl j) 1)
  refine algebraicIndependent_iff.2 fun p z => MvPolynomial.ext _ _ fun m => by_contra fun n => top ?_
  refine Ideal.eq_top_of_isUnit_mem _ (h.coeff_mem _ ker (a := (family B).coord P.generic) (g := 0) (p := p.map (algebraMap k X.A))
    (fun v => (div_mul_cancel₀ _ (mt (ker _) (lead _))).symm) (fun m => by simpa [coeff_map] using SetLike.algebraMap_mem_graded X.deg _) ?_ m) ?_
  · rw [← z, eval₂_map, aeval_def]
    exact congrArg (eval₂ · _ p) (RingHom.ext fun c => by simp [Map.Linear.commutes, ← IsScalarTower.algebraMap_apply])
  · rw [coeff_map]
    exact (Ne.isUnit n).map _

variable {a : B.τ → K} (ha : IsGeneric k a)
include ha

theorem integral_fibre : ((family B).fibre a).Integral := (family B).integral_fibre ha h.horizontal

variable [P.Projective] [X.Projective]

theorem surjective_fibreTo : Surjective ((family B).fibreTo a f).pt := by
  obtain ⟨y, hy⟩ := ((family B).range_pt_fibre ha.1).superset h.horizontal
  refine Map.surjective_of_le _ fun x => ⟨y, le_of_forms fun s hs => ?_⟩
  obtain ⟨q, p, n, hp, e⟩ := ha.exists_numerator s.mem
  let π := (Ideal.Quotient.mk y.ideal).comp ((family B).fibreTo a f).ring
  have := h.coeff_mem ((Ideal.Quotient.mk y.ideal).comp ((family B).fibreMap a).ring) (a := fun v => π (algebraMap K _ (a v)))
    (fun c z => by rw [← generic_ideal, ← hy, Family.mem_pt_fibre]; exact Ideal.Quotient.eq_zero_iff_mem.1 z) (fun v => ?_) hp ?_
  · rw [← Ideal.unit_mul_mem_iff_mem _ (n.isUnit.map (algebraMap K _)), ← Algebra.smul_def, ← e, eval₂_eq]
    exact sum_mem fun m _ => Ideal.mul_mem_right _ _ ((Map.mem_pt _ (hp m)).1 (generic_le _ (X.generic_ideal.ge (this m))))
  · simp only [π, RingHom.comp_apply, Family.fibreTo_algebraMap, ← map_mul]
    exact congrArg _ ((family B).fibre_num a v)
  · refine (eval₂_comp_left π (X.extendMap K).ring _ p).symm.trans ?_
    rw [e, Algebra.smul_def, map_mul, show π s.val = 0 from Ideal.Quotient.eq_zero_iff_mem.2 ((Map.mem_pt _ s.mem).1 hs), mul_zero]

theorem weakLefschetz_genericFibre {I : Ideal X.A} [X.Homog I] (w : X.WeakLefschetz₃ I) {J : Ideal P.A} [P.Homog J] (e : P.zeros J = f.pt ⁻¹' X.zeros I) [(X.extend K).Integral] :
    ((family B).fibre a).WeakLefschetz₃ (J.map ((family B).fibreMap a).ring) :=
  have := h.integral_fibre ha
  (w.fibre (family B) a f (h.surjective_fibreTo ha)).of_zeros_eq (by simp only [Map.zeros_map, e])

end Params.Dominant
end RamanujanBound.Variety
