import Gln.Reciprocity.AllWeights.PadicHodgeTheory.ToricChart.ExponentSplitting
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.EdgeMap
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.TopClass

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Torus

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem pull_cmp {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R} {S : Type}
    [CommRing S] {F : TestObjectOver ι R ⥤ ModuleCat.{0} S} (D : Dat T F) (G : TestObjectOver ι R ⥤ TestObjectOver ι R) (e : G ⋙ (ab S).obj F ⟶ (ab S).obj F)
    (t : compatibleRootsFunctor ι T ⟶ G ⋙ compatibleRootsFunctor ι T) (q : ℕ) (x : D.N.cont.Z q) (s : S)
    (eq : ∀ (c : TestObjectOver ι R) (y : (cechNerveTuples (compatibleRootsFunctor.u ι T) q).obj c) (y' : (cechNerveTuples (compatibleRootsFunctor.u ι T) q).obj (G.obj c)), (∀ i, y'.1 i = t.app c (y.1 i)) →
      e.app c ⟨FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) q ⋙ uliftFunctor.{1}) (F := F) _ ⟨y'⟩ (D.j.f q x.1)⟩ =
        ⟨s • FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) q ⋙ uliftFunctor.{1}) (F := F) c ⟨y⟩ (D.j.f q x.1)⟩) :
    pull G e q (D.cmp q (D.N.cont.cl q x)) = s • D.cmp q (D.N.cont.cl q x) := by
  refine (pull_edge F G e (compatibleRootsFunctor.u ι T) (compatibleRootsFunctor.hu ι T) t q (D.j.z q x) (s • D.j.z q x) fun c y y' h => (eq c y y' h).trans
    (congrArg ULift.up (map_smul (FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) q ⋙ uliftFunctor.{1}) (F := F) c ⟨y⟩) s (D.j.f q x.1)).symm)).trans ?_
  rw [map_smul, map_smul]
  rfl

theorem exists_cmp {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {R : Type} [CommRing R] [Algebra R₀ R] {T : Fin d → R} {S : Type}
    [CommRing S] {F : TestObjectOver ι R ⥤ ModuleCat.{0} S} (D : Dat T F) (z : ℤ_[p] →+* S) {N₀ : Type} [AddCommGroup N₀] [Module S N₀]
    {i : N₀ →ₗ[S] D.N.N} {c : S} (s : Splitting D.N i c) {n : ℕ} (kill : ∀ x : D.N.N, (p : S) ^ n • x = 0) (q : ℕ)
    (h : PerfectRingCohomology.IsoUp c (D.cmp q)) : ∃ Ψ : (Sub d q → N₀) →ₗ[S] FunctorExtGroup (ZZ (TestObjectOver ι R)) F q, PerfectRingCohomology.IsoUp (c ^ 2) Ψ ∧
      ∀ v, ∃ (x : D.N.HomogeneousLocallyConstantCochains q) (hx : D.N.cont.d q x = 0),
        (∀ γ, x.1 γ = ∑ J, z (kappa J.e γ) • i (v J)) ∧ Ψ v = D.cmp q (D.N.cont.cl q ⟨x, hx⟩) := by
  obtain ⟨Φ, hΦ, hx⟩ := s.exists_isoUp z kill q
  refine ⟨D.cmp q ∘ₗ Φ, by rw [sq]; exact hΦ.comp h, fun v => ?_⟩
  obtain ⟨x, h0, h1, h2⟩ := hx v
  exact ⟨x, h0, h1, congrArg (D.cmp q) h2⟩

variable {ι : ℤ_[p] →+* PadicComplexIntegers₃ p} {R : Type} [CommRing R] [Algebra ℤ_[p] R] {T : Fin d → R}

theorem algebraMap_teichmuller_primeFlat : algebraMap (Ainf p) (IntegralBaseChange ι R) (tm (pb p)) = (p : IntegralBaseChange ι R) := by
  rw [IntegralBaseChange.alg, theta_teichmuller_eq_untilt₂, untilt_pb_eq_p, map_natCast]

theorem cmp_spec (h : Chart ℤ_[p] T) (n q : ℕ) :
    (toricTowerModPowData ι T n).IsEvaluationCochainMap (toricTowerModPowData ι T n).j ∧ PerfectRingCohomology.IsoUp (p : IntegralBaseChange ι R) ((toricTowerModPowData ι T n).cmp q) := by
  have H := L.cmp' ι T h (toricTowerModPowData ι T n) ((L.ac ι T h).2.2 n ((Z.coef p).2.2.1 n) (L.fntAll.an n))
  refine ⟨H.1, ?_⟩
  rw [← algebraMap_teichmuller_primeFlat]
  exact H.2.2.2 q (pb p) (by rw [PadicHodge.tiltNorm_pFlat₄]; exact norm_p_lt)

theorem kill_Sq (n : ℕ) (x : (ToricTowerModPow.sm ι T n).N) : (p : IntegralBaseChange ι R) ^ n • x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ToricTowerRing ι T) ^ n}) x
  change Ideal.Quotient.mk (Ideal.span {(p : ToricTowerRing ι T) ^ n}) ((p : IntegralBaseChange ι R) ^ n • y) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem smul_toSq (n : ℕ) (k : ℤ_[p]) (r : R) : algebraMap ℤ_[p] (IntegralBaseChange ι R) k • toSq ι T n (Ideal.Quotient.mk _ (IntegralBaseChange.r ι r)) =
    Ideal.Quotient.mk (Ideal.span {(p : ToricTowerRing ι T) ^ n}) (ToricTowerRing.r ι T (k • r)) := by
  have h : IntegralBaseChange.r ι (k • r) = algebraMap ℤ_[p] (IntegralBaseChange ι R) k * IntegralBaseChange.r ι r := by
    rw [Algebra.smul_def, map_mul]
    exact congrArg (· * IntegralBaseChange.r ι r) ((Algebra.TensorProduct.includeRight : R →ₐ[ℤ_[p]] IntegralBaseChange ι R).commutes k)
  rw [← map_smul]
  exact congrArg (fun y => toSq ι T n (Ideal.Quotient.mk _ y)) h.symm

theorem sum_toSq (n : ℕ) {κ : Type} [Fintype κ] (k : κ → ℤ_[p]) (r : κ → R) :
    ∑ J, algebraMap ℤ_[p] (IntegralBaseChange ι R) (k J) • toSq ι T n (Ideal.Quotient.mk _ (IntegralBaseChange.r ι (r J))) =
      Ideal.Quotient.mk (Ideal.span {(p : ToricTowerRing ι T) ^ n}) (ToricTowerRing.r ι T (∑ J, k J • r J)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun J _ => smul_toSq n _ _

theorem exists_span (h : Chart ℤ_[p] T) (n q : ℕ) :
    ∃ Ψ : (Sub d q → IntegralBaseChange ι R ⧸ Ideal.span {(p : IntegralBaseChange ι R) ^ n}) →ₗ[IntegralBaseChange ι R] FunctorExtGroup (ZZ (TestObjectOver ι R)) (RelativeModPowFunctor ι R n) q,
      PerfectRingCohomology.IsoUp ((p : IntegralBaseChange ι R) ^ 2) Ψ ∧ ∀ r : Sub d q → R, ∃ (x : (toricTowerModPowData ι T n).N.HomogeneousLocallyConstantCochains q) (hx : (toricTowerModPowData ι T n).N.cont.d q x = 0),
        (∀ γ, x.1 γ = Ideal.Quotient.mk (Ideal.span {(p : ToricTowerRing ι T) ^ n}) (ToricTowerRing.r ι T (∑ J, kappa J.e γ • r J))) ∧
          Ψ (fun J => Ideal.Quotient.mk _ (IntegralBaseChange.r ι (r J))) = (toricTowerModPowData ι T n).cmp q ((toricTowerModPowData ι T n).N.cont.cl q ⟨x, hx⟩) := by
  obtain ⟨s⟩ := nonempty_splitting ι T h n
  obtain ⟨Ψ, hΨ, hx⟩ := exists_cmp (toricTowerModPowData ι T n) (algebraMap ℤ_[p] (IntegralBaseChange ι R)) (i := toSq ι T n) s (kill_Sq n) q (cmp_spec h n q).2
  refine ⟨Ψ, hΨ, fun r => ?_⟩
  obtain ⟨x, h0, h1, h2⟩ := hx fun J => Ideal.Quotient.mk _ (IntegralBaseChange.r ι (r J))
  exact ⟨x, h0, fun γ => (h1 γ).trans (sum_toSq n (fun J : Sub d q => kappa J.e γ) r), h2⟩

theorem sum_kappa_smul {q : ℕ} (r : Sub d q → R) (t : ℤ_[p]) (γ : Fin (q + 1) → Fin d → ℤ_[p]) :
    ∑ J, kappa J.e (t • γ) • r J = t ^ q • ∑ J, kappa J.e γ • r J := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun J _ => by rw [kappa_smul, mul_smul]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Torus
