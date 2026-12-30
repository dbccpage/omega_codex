import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.Radicial

noncomputable section
namespace RamanujanBound.Tube.CompletedPolynomialRing
open AdicCompletion
variable {k P S : Type} [CommRing k] [CommRing P] [CommRing S] [Algebra k P] [Algebra k S] {I : Ideal P}

theorem exists_sum {σ : Type} [Fintype σ] [IsAdicComplete I P] (φ : P →+* S) [H : IsHausdorff (I.map φ) S] (v : σ → S)
    (h : ∀ x, ∃ c : σ → P, ∑ i, φ (c i) * v i - x ∈ I.map φ) (x : S) : ∃ c : σ → P, ∑ i, φ (c i) * v i = x := by
  classical
  let := φ.toAlgebra
  have : IsHausdorff I S := IsHausdorff.map_algebraMap_iff.1 H
  have : IsPrecomplete I (σ → P) := ⟨fun f hf => by
    choose L hL using fun i => IsPrecomplete.prec' (I := I) (fun n => f n i) fun l => SModEq.sub_mem.2 <|
      Submodule.smul_top_le_comap_smul_top _ (LinearMap.proj i) (SModEq.sub_mem.1 (hf l))
    refine ⟨L, fun n => SModEq.sub_mem.2 ?_⟩
    rw [← Finset.univ_sum_single (f n - L)]
    exact sum_mem fun i _ => Submodule.smul_top_le_comap_smul_top _ (LinearMap.single P (fun _ => P) i) (SModEq.sub_mem.1 (hL i n))⟩
  refine surjective_of_mkQ_comp_surjective (I := I) (f := Fintype.linearCombination P v) ?_ x
  rintro ⟨x⟩
  exact (h x).imp fun c e => (Submodule.Quotient.eq _).2 (by rwa [Ideal.smul_top_eq_map])

theorem finite [IsAdicComplete I P] (φ : P →+* S) [IsHausdorff (I.map φ) S] (h : ((Ideal.Quotient.mk (I.map φ)).comp φ).Finite) : φ.Finite := by
  let := φ.toAlgebra
  have : Module.Finite P (S ⧸ I.map φ) := RingHom.finite_algebraMap.1 h
  obtain ⟨n, v, e⟩ := this.exists_fin
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left v
  refine Module.Finite.of_surjective (Fintype.linearCombination P v) (exists_sum (I := I) φ v fun x => ?_)
  exact ((Submodule.mem_span_range_iff_exists_fun P).1 (e.ge (Submodule.mem_top (x := Ideal.Quotient.mk _ x)))).imp
    fun c e => Ideal.Quotient.eq.1 ((map_sum ..).trans e)

variable (k I) in
def proj (n : ℕ) : AdicCompletion I P →ₐ[k] P ⧸ I ^ n := (evalₐ I n).restrictScalars k

local notation "ι" => algebraMap P (AdicCompletion I P)

@[simp] theorem proj_algebraMap (n : ℕ) (f : P) : proj k I n (ι f) = Ideal.Quotient.mk _ f := (evalₐ I n).commutes f

theorem isNilpotent_mk (n : ℕ) {f : P} (m : f ∈ I) : IsNilpotent (Ideal.Quotient.mk (I ^ n) f) :=
  ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow m n⟩

variable [IsNoetherianRing P]

instance instIsAdicCompleteAdicCompletionMapRingHomAlgebraMap : IsAdicComplete (I.map ι) (AdicCompletion I P) :=
  (IsAdicComplete.map_algebraMap_iff _ _).2 (isAdicComplete I.fg_of_isNoetherianRing)

theorem sub_mem {n : ℕ} {x : AdicCompletion I P} {f : P} (h : Ideal.Quotient.mk _ f = evalₐ I n x) : ι f - x ∈ (I ^ n).map ι := by
  have : ι f - x ∈ (I ^ n • ⊤ : Submodule P _) := by
    rw [pow_smul_top_eq_ker_eval I.fg_of_isNoetherianRing, LinearMap.mem_ker, ← factor_evalₐ_eq_eval _ _ (by simp), map_sub, ← h,
      AlgHom.commutes]
    simp
  rwa [Ideal.smul_top_eq_map] at this

theorem dense (n : ℕ) (x : AdicCompletion I P) : ∃ f, ι f - x ∈ (I ^ n).map ι := (Ideal.Quotient.mk_surjective _).imp fun _ => sub_mem

theorem exists_kill (a : P →+* S) (h : ∀ f ∈ I, IsNilpotent (a f)) : ∃ n, ∀ f ∈ I ^ n, a f = 0 :=
  Ideal.exists_pow_le_of_le_radical_of_fg (J := RingHom.ker a) (fun f m => (h f m).imp (by simp)) I.fg_of_isNoetherianRing

theorem apply_eq (a : AdicCompletion I P →+* S) {n : ℕ} (z : ∀ f ∈ I ^ n, a (ι f) = 0) {x : AdicCompletion I P} {f : P}
    (h : Ideal.Quotient.mk _ f = evalₐ I n x) : a (ι f) = a x :=
  (RingHom.sub_mem_ker_iff a).1 (Ideal.map_le_iff_le_comap.2 z (sub_mem h))

theorem exists_eq (a : AdicCompletion I P →+* S) (h : ∀ f ∈ I, IsNilpotent (a (ι f))) (x : AdicCompletion I P) : ∃ f, a (ι f) = a x :=
  let ⟨_, z⟩ := exists_kill (a.comp ι) h
  (Ideal.Quotient.mk_surjective _).imp fun _ => apply_eq a z

theorem hom_ext (a b : AdicCompletion I P →+* S) (h : ∀ f ∈ I, IsNilpotent (a (ι f))) (e : ∀ f, a (ι f) = b (ι f)) (x) : a x = b x := by
  obtain ⟨n, z⟩ := exists_kill (a.comp ι) h
  obtain ⟨f, m⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  rw [← apply_eq a z m, e, apply_eq b (fun f m => e f ▸ z f m) m]

theorem exists_ringHom (a : P →+* S) (h : ∀ f ∈ I, IsNilpotent (a f)) : ∃ b : AdicCompletion I P →+* S, ∀ f, b (ι f) = a f :=
  let ⟨n, z⟩ := exists_kill a h
  ⟨(Ideal.Quotient.lift _ a z).comp (evalₐ I n), by simp⟩

theorem exists_algHom (a : P →ₐ[k] S) (h : ∀ f ∈ I, IsNilpotent (a f)) : ∃ b : AdicCompletion I P →ₐ[k] S, ∀ f, b (ι f) = a f :=
  let ⟨n, z⟩ := exists_kill a.toRingHom h
  ⟨(Ideal.Quotient.liftₐ _ a z).comp (proj k I n), fun f => by rw [AlgHom.comp_apply, proj_algebraMap]; rfl⟩

theorem exists_factor (a : AdicCompletion I P →ₐ[k] S) (h : ∀ f ∈ I, IsNilpotent (a (ι f))) :
    ∃ (n : ℕ) (g : _ →ₐ[k] S), g.comp (proj k I n) = a := by
  obtain ⟨n, z⟩ := exists_kill (a.toRingHom.comp ι) h
  refine ⟨n, Ideal.Quotient.liftₐ _ (a.comp (IsScalarTower.toAlgHom ..)) z, AlgHom.ext fun x => ?_⟩
  obtain ⟨f, m⟩ := Ideal.Quotient.mk_surjective (proj k I n x)
  rw [AlgHom.comp_apply, ← m]
  exact apply_eq a.toRingHom z m

instance instIsNoetherianRingAdicCompletion : IsNoetherianRing (AdicCompletion I P) := by
  obtain ⟨n, v, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 I.fg_of_isNoetherianRing
  let M := MvPolynomial.idealOfVars (Fin n) P
  have : IsNoetherianRing (AdicCompletion M (MvPolynomial (Fin n) P)) :=
    isNoetherianRing_of_ringEquiv _ (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) P).toRingEquiv
  have E : M.map (MvPolynomial.aeval v) = I := by simp [M, Ideal.map_span, ← Set.range_comp, Function.comp_def, ← e]
  let q (n : ℕ) : _ ⧸ M ^ n →ₐ[P] P ⧸ I ^ n := Ideal.quotientMapₐ _ (MvPolynomial.aeval v) (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, E])
  let φ := liftAlgHom I (fun n => (q n).comp (proj P M n)) fun {m n} l => AlgHom.ext fun x =>
    (hom_ext ((q m).comp (proj P M m)).toRingHom ((Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right l)).comp ((q n).comp (proj P M n))).toRingHom
      (fun f h => by simpa using (isNilpotent_mk m h).map (q m)) (by simp [q]) x).symm
  have c : φ.toRingHom.comp (algebraMap (MvPolynomial (Fin n) P) _) = (ι).comp (MvPolynomial.aeval v).toRingHom :=
    RingHom.ext fun f => ext_evalₐ fun n => by simp [φ, q]
  have m : (M.map (algebraMap _ _)).map φ.toRingHom = I.map ι := by rw [Ideal.map_map, c, ← Ideal.map_map]; exact congrArg _ E
  refine isNoetherianRing_of_surjective _ _ φ.toRingHom
    (surjective_of_mk_map_comp_surjective (I := M.map (algebraMap _ _)) _ (haus := by rw [m]; infer_instance) ?_)
  rintro ⟨x⟩
  obtain ⟨f, h⟩ := dense 1 x
  exact ⟨algebraMap P _ f, Ideal.Quotient.eq.2 (by rw [m]; simpa using h)⟩

theorem eq_zero [Algebra.FiniteType k P] (φ : AdicCompletion I P →ₐ[k] S) (fin : φ.Finite) {x : S}
    (h : ∀ (T : Type) [CommRing T] [Algebra k T] [Algebra.FiniteType k T] (g : S →ₐ[k] T), (∀ f ∈ I, IsNilpotent (g (φ (ι f)))) → g x = 0) :
    x = 0 := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite (AdicCompletion I P) S := fin
  refine (IsHausdorff.of_le_jacobson (I.map ι) S (IsAdicComplete.le_jacobson_bot _)).haus _ fun n => ?_
  rw [SModEq.zero, Ideal.smul_top_eq_map, Ideal.map_pow]
  let g := Ideal.Quotient.mkₐ k ((I.map ι).map φ.toRingHom ^ n)
  have nil (f) (m : f ∈ I) : IsNilpotent (g (φ (ι f))) := isNilpotent_mk n (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m))
  obtain ⟨m, q, e⟩ := exists_factor (g.comp φ) nil
  have : q.Finite := .of_comp_finite (f := proj k I m) (e ▸ (AlgHom.Finite.of_surjective g (Ideal.Quotient.mkₐ_surjective _ _)).comp fin)
  have := (RingHom.Finite.finiteType this).comp (RingHom.finiteType_algebraMap (A := k).2 inferInstance)
  have := RingHom.finiteType_algebraMap.1 (q.comp_algebraMap ▸ this)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (h _ g nil)

open TensorProduct in
theorem exists_pow (p : ℕ) [Fact p.Prime] [CharDvd S p] [Algebra.FiniteType k P] (φ : AdicCompletion I P →ₐ[k] S) (fin : φ.Finite) (n : ℕ)
    (h : ∀ (T : Type) [CommRing T] [Algebra k T] [Algebra.FiniteType k T] (g g' : S →ₐ[k] T), g.comp φ = g'.comp φ →
      (∀ f ∈ I, IsNilpotent (g (φ (ι f)))) → ∀ x, g x ^ p ^ n = g' x ^ p ^ n) (x : S) : ∃ (n : ℕ) (f : _), φ f = x ^ p ^ n := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite (AdicCompletion I P) S := fin
  have : IsScalarTower k (AdicCompletion I P) S := .of_algHom φ
  refine Radicial.exists_pow (A := AdicCompletion I P) p (fun c => ⟨n, sub_eq_zero.1 ?_⟩) x
  refine eq_zero (IsScalarTower.toAlgHom k (AdicCompletion I P) _) (RingHom.finite_algebraMap.2 inferInstance) fun T _ _ _ g nil => ?_
  let l (u : S →ₐ[AdicCompletion I P] S ⊗[AdicCompletion I P] S) := g.comp (u.restrictScalars k)
  have e (u f) : l u (φ f) = g (algebraMap _ _ f) := congrArg g (u.commutes f)
  have := h T (l Algebra.TensorProduct.includeLeft) (l Algebra.TensorProduct.includeRight) (AlgHom.ext fun f => (e ..).trans (e ..).symm) nil c
  rw [← map_pow, ← map_pow] at this
  rwa [map_sub, sub_eq_zero]

end RamanujanBound.Tube.CompletedPolynomialRing
