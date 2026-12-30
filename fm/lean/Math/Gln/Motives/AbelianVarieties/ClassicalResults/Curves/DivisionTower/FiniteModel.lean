import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.LeadingCoefficients

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Transport ShtukaTheory.Abelian.Tower Polynomial
open scoped LaurentSeries

theorem exists_monic_map_eq_prod {R L K : Type} [CommRing R] [CommRing L] [Field K] {D : ℕ} (τ : R →+* L) (ι : R →+* K)
    (inj : Function.Injective ι) (γ : Fin D → L →+* K) (dist : Function.Injective γ) (comp : ∀ i P, γ i (τ P) = ι P)
    (e : Fin D → L) (span : ∀ u, ∃ P : Fin D → R, ∑ l, τ (P l) * e l = u) (f : L) :
    ∃ χ : R[X], χ.Monic ∧ χ.eval₂ τ f = 0 ∧ χ.map ι = ∏ i, (X - C (γ i f)) := by
  have li : LinearIndependent K fun i => (γ i : L → K) :=
    (linearIndependent_monoidHom L K).comp (fun i => (γ i : L →* K)) (RingHom.coe_monoidHom_injective.comp dist)
  let B : Matrix (Fin D) (Fin D) K := .of fun l i => γ i (e l)
  have val (P : Fin D → R) (i) : γ i (∑ l, τ (P l) * e l) = ∑ l, ι (P l) * B l i := by
    simp only [map_sum, map_mul, comp, B, Matrix.of_apply]
  have det : B.det ≠ 0 := fun z => by
    obtain ⟨c, ne, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 z
    refine ne (funext (Fintype.linearIndependent_iff.1 li c (funext fun u => ?_)))
    obtain ⟨P, rfl⟩ := span u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, val, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : ∑ i, B l i * c i = 0 := congrFun hc l
    rw [← mul_zero (ι (P l)), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have zero (u) (h : ∀ i, γ i u = 0) : u = 0 := by
    obtain ⟨P, rfl⟩ := span u
    have := Matrix.eq_zero_of_vecMul_eq_zero det (v := fun l => ι (P l)) (funext fun i => (val P i).symm.trans (h i))
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show P l = 0 from inj ((congrFun this l).trans (map_zero ι).symm), map_zero, zero_mul]
  choose U hU using fun l => span (f * e l)
  have conj : (Matrix.of U).map ι * B = B * Matrix.diagonal fun i => γ i f := by
    ext l i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    refine (val (U l) i).symm.trans ?_
    rw [hU, map_mul, mul_comm]; rfl
  have eq : (Matrix.of U).charpoly.map ι = ∏ i, (X - C (γ i f)) := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_diagonal, ← Matrix.mul_nonsing_inv_cancel_right B ((Matrix.of U).map ι) det.isUnit,
      conj, Matrix.charpoly_mul_comm, Matrix.nonsing_inv_mul_cancel_left B _ det.isUnit]
  refine ⟨_, Matrix.charpoly_monic _, zero _ fun i => ?_, eq⟩
  rw [hom_eval₂, show (γ i).comp τ = ι from RingHom.ext (comp i), eval₂_eq_eval_map, eq, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

variable (ℓ : ℕ) [Fact ℓ.Prime] (g r : ℕ)

theorem lFiniteModel : LFiniteModel ℓ g r := by
  rintro T d δ G v j u ⟨smooth, b, p, int, sep⟩
  obtain ⟨e, -, basis, -⟩ := G.split j
  let t₀ : T.level j := ⟨T.t, G.t_mem⟩
  let t : T.model v j := ⟨T.t, t_mem_model G u⟩
  have val₀ (P : Qbar[X]) : (aeval t₀ P).1 = aeval T.t P := (aeval_algHom_apply (T.level j).val t₀ P).symm
  have val (P : (integers v)[X]) : (aeval t P).1 = aeval T.t P := (aeval_algHom_apply (T.model v j).val t P).symm
  let ι : Qbar[X] →+* Qbar⸨X⸩ := eval₂RingHom HahnSeries.C (HahnSeries.single (-1) 1)
  have exp : IsExp (X : Qbar[X]) (.id Qbar) ι := ⟨fun c => eval₂_C _ _, eval₂_X _ _⟩
  have co (P : Qbar[X]) (m : ℕ) : (ι P).coeff (-m) = P.coeff m := by simpa using exp.coeff P m
  have key := exists_monic_map_eq_prod (aeval t₀).toRingHom ι
    (fun P Q h => Polynomial.ext fun m => by rw [← co, h, co]) (fun i => (b i).comp (T.level j).val.toRingHom)
    (fun i i' h => by
      by_contra ne
      obtain ⟨f, m, k, -, one⟩ := sep i i' ne
      have : b i f = b i' f := congr($h ⟨f, ((mem_model u).1 m).1⟩)
      simp [this] at one)
    (fun i P => by
      refine (congrArg (b i) (val₀ P)).trans ?_
      rw [aeval_def, hom_eval₂, (p i).2, show (b i).comp (algebraMap Qbar T.A) = HahnSeries.C from RingHom.ext (p i).1]
      rfl)
    e fun w => (basis w w.2).exists.imp fun P h => Subtype.ext <| by
      rw [← h, AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * (e l).1) (val₀ (P l))
  let _ : Algebra (integers v)[X] (T.model v j) := (aeval t).toRingHom.toAlgebra
  have : IsScalarTower (integers v) (integers v)[X] (T.model v j) :=
    .of_algebraMap_eq fun c => ((aeval t).commutes c).symm
  have : Algebra.FiniteType (integers v)[X] (T.model v j) := .of_restrictScalars_finiteType (integers v) _ _
  have : Algebra.IsIntegral (integers v)[X] (T.model v j) := ⟨fun f => by
    obtain ⟨χ, monic, root, eq⟩ := key ⟨f, ((mem_model u).1 f.2).1⟩
    have : ∀ i, ∃ z, lmap (integers v).subtype z = b i f := fun i =>
      ⟨⟨fun m => ⟨_, (mem_integers u).2 (int i m f f.2)⟩, (b i f).isPWO_support.mono fun _ h e => h (Subtype.ext e)⟩, rfl⟩
    choose z hz using this
    have eq' : χ.map ι = (∏ i, (X - C (z i))).map (lmap (integers v).subtype) := by
      rw [eq, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_sub, map_X, map_C, hz]; rfl
    obtain ⟨q, hq, -, m⟩ := lifts_and_natDegree_eq_and_monic (f := mapRingHom (algebraMap (integers v) Qbar))
      ((lifts_iff_coeff_lifts χ).2 fun n => (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun m => by
        rw [← co, ← coeff_map, eq', coeff_map, coeff_lmap]
        exact ⟨_, rfl⟩)) monic
    refine ⟨q, m, Subtype.ext ?_⟩
    have r := congrArg (T.level j).val.toRingHom root
    rw [map_zero, hom_eval₂, ← hq, eval₂_map] at r
    refine (hom_eval₂ q _ (T.model v j).val.toRingHom f).trans (Eq.trans ?_ r)
    congr 1
    exact RingHom.ext fun P => (val P).trans ((val₀ _).trans (aeval_map_algebraMap Qbar _ P)).symm⟩
  have := Algebra.IsIntegral.finite (R := (integers v)[X]) (A := T.model v j)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := (integers v)[X]) (M := T.model v j)
  refine ⟨n, s, fun w hw => ?_⟩
  obtain ⟨P, hP⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := ⟨w, hw⟩)))
  refine ⟨P, Eq.trans ?_ (congrArg Subtype.val hP)⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun l _ => congrArg (· * (s l).1) (val (P l)).symm

end AbelianMotives.ClassicalResults₂.Curves
