import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.NakayamaKrull
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Complete

open TensorProduct

theorem exists_extension {P Q A : Type} [CommRing P] [CommRing Q] [CommRing A] (ι : P →+* Q) (t : P)
    (hs : ∀ (n : ℕ) (q : Q), ∃ x, ι t ^ n ∣ q - ι x) (hk : ∀ (n : ℕ) (x : P), ι t ^ n ∣ ι x → t ^ n ∣ x)
    (a : A) [IsAdicComplete (Ideal.span {a}) A] (y : P →+* A) (hy : y t = a) : ∃ Y : Q →+* A, Y.comp ι = y := by
  have key : ∀ n : ℕ, ∃ f : Q →+* A ⧸ Ideal.span {a} ^ n,
      ∀ q x, ι t ^ n ∣ q - ι x → f q = Ideal.Quotient.mk _ (y x) := by
    intro n
    let g : P →+* Q ⧸ Ideal.span {ι t ^ n} := (Ideal.Quotient.mk _).comp ι
    have hq : ∀ q x, ι t ^ n ∣ q - ι x → Ideal.Quotient.mk (Ideal.span {ι t ^ n}) q = g x := fun q x h =>
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)
    have hg : Function.Surjective g := fun z => by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨x, hx⟩ := hs n q
      exact ⟨x, (hq q x hx).symm⟩
    have hle : RingHom.ker g ≤ RingHom.ker ((Ideal.Quotient.mk (Ideal.span {a} ^ n)).comp y) := fun x hx => by
      have h1 : ι t ^ n ∣ ι x := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← hy, ← map_pow]
      exact map_dvd y (hk n x h1)
    refine ⟨(g.liftOfSurjective hg ⟨_, hle⟩).comp (Ideal.Quotient.mk _), fun q x h => ?_⟩
    rw [RingHom.comp_apply, hq q x h, RingHom.liftOfSurjective_comp_apply]
    rfl
  choose f hf using key
  have hc : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow (Ideal.span {a}) hle).comp (f n) = f m := by
    intro m n hle
    refine RingHom.ext fun q => ?_
    obtain ⟨x, hx⟩ := hs n q
    rw [RingHom.comp_apply, hf n q x hx, hf m q x ((pow_dvd_pow _ hle).trans hx)]
    rfl
  refine ⟨IsAdicComplete.liftRingHom _ f hc, DFunLike.coe_injective (IsHausdorff.funext' (Ideal.span {a}) fun n x => ?_)⟩
  rw [RingHom.comp_apply, IsAdicComplete.mk_liftRingHom, hf n _ x (by simp)]

theorem extension_unique {P Q A : Type} [CommRing P] [CommRing Q] [CommRing A] (ι : P →+* Q) (p : ℕ)
    (hs : ∀ (n : ℕ) (q : Q), ∃ x, (p : Q) ^ n ∣ q - ι x) [IsAdicComplete (Ideal.span {(p : A)}) A] {Y Y' : Q →+* A}
    (h : Y.comp ι = Y'.comp ι) : Y = Y' := by
  refine DFunLike.coe_injective (IsHausdorff.funext' (Ideal.span {(p : A)}) fun n q => ?_)
  obtain ⟨x, c, hc⟩ := hs n q
  have h1 : Y (ι x) = Y' (ι x) := RingHom.congr_fun h x
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, sub_eq_iff_eq_add.1 hc]
  refine ⟨Y c - Y' c, ?_⟩
  simp only [map_add, map_mul, map_pow, map_natCast, h1]
  ring

theorem eval_eq_zero {R : Type} [CommRing R] (t : R) (n : ℕ) (q : AdicCompletion (Ideal.span {t}) R) :
    AdicCompletion.eval (Ideal.span {t}) R n q = 0 ↔ algebraMap R _ t ^ n ∣ q := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton t),
    Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem dense {R : Type} [CommRing R] (t : R) (n : ℕ) (q : AdicCompletion (Ideal.span {t}) R) :
    ∃ x, algebraMap R _ t ^ n ∣ q - algebraMap R _ x := by
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (Ideal.span {t}) R n q)
  refine ⟨x, (eval_eq_zero t n _).1 ?_⟩
  rw [map_sub, ← hx]
  exact sub_self _

theorem pure {R : Type} [CommRing R] (t : R) (n : ℕ) (x : R)
    (h : algebraMap R (AdicCompletion (Ideal.span {t}) R) t ^ n ∣ algebraMap R _ x) : t ^ n ∣ x := by
  have h1 : x ∈ (Ideal.span {t} ^ n • ⊤ : Submodule R R) := (Submodule.Quotient.mk_eq_zero _).1 ((eval_eq_zero t n _).2 h)
  rwa [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1

theorem noetherian {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R] (φ : R →+* S) (a : S)
    [IsAdicComplete (Ideal.span {a}) S] (hs : ∀ q : S, ∃ x, a ∣ q - φ x) : IsNoetherianRing S := by
  obtain ⟨Y, hY⟩ := exists_extension (Polynomial.coeToPowerSeries.ringHom (R := R)) Polynomial.X
    (fun n q => ⟨q.trunc n, PowerSeries.mk fun i => PowerSeries.coeff (i + n) q, by
      simpa using sub_eq_iff_eq_add.2 (q.eq_X_pow_mul_shift_add_trunc n)⟩)
    (fun n x h => by simpa [PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff] using h)
    a (Polynomial.eval₂RingHom φ a) (by simp)
  have hX : Y PowerSeries.X = a := by simpa using RingHom.congr_fun hY Polynomial.X
  have hC : ∀ x, Y (PowerSeries.C x) = φ x := fun x => by simpa using RingHom.congr_fun hY (Polynomial.C x)
  have hm : (Ideal.span {PowerSeries.X}).map Y = Ideal.span {a} := by rw [Ideal.map_span, Set.image_singleton, hX]
  have : IsHausdorff ((Ideal.span {PowerSeries.X}).map Y) S := by rw [hm]; infer_instance
  refine isNoetherianRing_of_surjective _ _ Y
    (surjective_of_mk_map_comp_surjective (I := Ideal.span {PowerSeries.X}) Y fun z => ?_)
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, hx⟩ := hs q
  refine ⟨PowerSeries.C x, ?_⟩
  rw [RingHom.comp_apply, hC, eq_comm, Ideal.Quotient.eq, hm, Ideal.mem_span_singleton]
  exact hx

variable {R₀ R : Type} (R₁ : Type) [CommRing R₀] [CommRing R] [CommRing R₁] [Algebra R₀ R] [Algebra R₀ R₁]

omit [Fact p.Prime] in
theorem nearFinite_baseChange (h : NearFinite p (algebraMap R₀ R)) : NearFinite p (algebraMap R₁ (R₁ ⊗[R₀] R)) := by
  obtain ⟨h1, h2, w, h3⟩ := h
  have h1 : Algebra.FiniteType R₀ R := RingHom.finiteType_algebraMap.1 h1
  have h2 : Module.Finite R₀ (R ⧸ Ideal.span {(p : R)}) := RingHom.finite_algebraMap.1 h2
  rw [← IsScalarTower.algebraMap_eq, RingHom.etale_algebraMap] at h3
  refine ⟨RingHom.finiteType_algebraMap.2 inferInstance, ?_, 1 ⊗ₜ w, ?_⟩
  · let J : Ideal (R₁ ⊗[R₀] R) := Ideal.span {(p : R₁ ⊗[R₀] R)}
    let g : (R ⧸ Ideal.span {(p : R)}) →ₐ[R₀] (R₁ ⊗[R₀] R) ⧸ J :=
      Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R₀ J).comp Algebra.TensorProduct.includeRight) fun x hx => by
        refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ?_)
        have := map_dvd (Algebra.TensorProduct.includeRight : R →ₐ[R₀] R₁ ⊗[R₀] R) (Ideal.mem_span_singleton.1 hx)
        rwa [map_natCast] at this
    let G : R₁ ⊗[R₀] (R ⧸ Ideal.span {(p : R)}) →ₐ[R₁] (R₁ ⊗[R₀] R) ⧸ J :=
      Algebra.TensorProduct.lift (Algebra.ofId _ _) g fun _ _ => .all _ _
    have hG : Function.Surjective G := fun z => by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
      induction q with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        obtain ⟨a', ha⟩ := ha
        obtain ⟨b', hb⟩ := hb
        exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
      | tmul a b =>
        refine ⟨a ⊗ₜ Ideal.Quotient.mk _ b, ?_⟩
        change Ideal.Quotient.mk J (a ⊗ₜ 1) * Ideal.Quotient.mk J (1 ⊗ₜ b) = _
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have : Module.Finite R₁ ((R₁ ⊗[R₀] R) ⧸ J) := Module.Finite.of_surjective G.toLinearMap hG
    exact RingHom.finite_algebraMap.2 this
  · have e : (p : R₁ ⊗[R₀] R) * (1 + p * (1 : R₁) ⊗ₜ[R₀] w) = (1 : R₁) ⊗ₜ[R₀] ((p : R) * (1 + p * w)) := by
      rw [← Algebra.TensorProduct.includeRight_apply, ← Algebra.TensorProduct.includeRight_apply]
      simp only [map_mul, map_add, map_one, map_natCast]
    rw [← IsScalarTower.algebraMap_eq, RingHom.etale_algebraMap, e]
    exact Algebra.Etale.of_equiv (IsLocalization.Away.tensorProductEquivTMulRight R₀ R₁ ((p : R) * (1 + p * w))
      (Localization.Away ((p : R) * (1 + p * w))))

omit [Fact p.Prime] in
theorem samePoints_baseChange (h : SamePoints p (algebraMap R₀ R₁)) :
    SamePoints p (Algebra.TensorProduct.includeRight : R →ₐ[R₀] R₁ ⊗[R₀] R).toRingHom := by
  intro A _ _ tf
  have hc : ∀ a : R₀, (algebraMap R₀ R₁ a) ⊗ₜ[R₀] (1 : R) = (1 : R₁) ⊗ₜ[R₀] algebraMap R₀ R a := fun a =>
    ((Algebra.TensorProduct.includeRight : R →ₐ[R₀] R₁ ⊗[R₀] R).commutes a).symm
  refine ⟨fun y y' hy => Algebra.TensorProduct.ringHom_ext ((h A tf).1 (RingHom.ext fun a => ?_)) hy, fun y => ?_⟩
  · change y ((algebraMap R₀ R₁ a) ⊗ₜ[R₀] (1 : R)) = y' ((algebraMap R₀ R₁ a) ⊗ₜ[R₀] (1 : R))
    rw [hc]
    exact RingHom.congr_fun hy _
  · obtain ⟨z, hz⟩ := (h A tf).2 (y.comp (algebraMap R₀ R))
    let _ : Algebra R₀ A := (y.comp (algebraMap R₀ R)).toAlgebra
    refine ⟨(Algebra.TensorProduct.productMap (⟨z, RingHom.congr_fun hz⟩ : R₁ →ₐ[R₀] A)
      (⟨y, fun _ => rfl⟩ : R →ₐ[R₀] A)).toRingHom, RingHom.ext fun x => ?_⟩
    change z 1 * y x = y x
    rw [map_one, one_mul]

theorem splits_baseChange (h : Splits (algebraMap R₀ R)) : Splits (algebraMap R₁ (R₁ ⊗[R₀] R)) := by
  obtain ⟨π, h1, h2⟩ := h
  let l : R →ₗ[R₀] R₀ := { π with map_smul' := fun a x => by simpa [Algebra.smul_def] using h2 a x }
  have hl : l 1 = 1 := h1
  let L : R₁ ⊗[R₀] R →ₗ[R₁] R₁ := (AlgebraTensorModule.rid R₀ R₁ R₁).toLinearMap ∘ₗ l.baseChange R₁
  refine ⟨L.toAddMonoidHom, ?_, fun a x => ?_⟩
  · simp [L, Algebra.TensorProduct.one_def, hl]
  · rw [← Algebra.smul_def]
    exact L.map_smul a x

end Complete

theorem exists_completion (R₀ : Type) [CommRing R₀] [IsNoetherianRing R₀] : ∃ (R₁ : Type) (_ : CommRing R₁) (_ : Algebra R₀ R₁),
    IsNoetherianRing R₁ ∧ IsAdicComplete (Ideal.span {(p : R₁)}) R₁ ∧ SamePoints p (algebraMap R₀ R₁) := by
  have e : algebraMap R₀ (AdicCompletion (Ideal.span {(p : R₀)}) R₀) p = p := map_natCast _ p
  have hc : IsAdicComplete (Ideal.span {(p : AdicCompletion (Ideal.span {(p : R₀)}) R₀)})
      (AdicCompletion (Ideal.span {(p : R₀)}) R₀) := by
    rw [← e, ← Set.image_singleton (f := algebraMap R₀ _), ← Ideal.map_span, IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have hd := Complete.dense (p : R₀)
  refine ⟨AdicCompletion (Ideal.span {(p : R₀)}) R₀, inferInstance, inferInstance,
    Complete.noetherian (algebraMap R₀ _) p fun q => ?_, hc, fun A _ _ _ => ⟨fun y y' hy => ?_, fun y => ?_⟩⟩
  · have := hd 1 q
    rwa [e, pow_one] at this
  · rw [e] at hd
    exact Complete.extension_unique _ p hd hy
  · exact Complete.exists_extension _ (p : R₀) hd (Complete.pure _) (p : A) y (map_natCast y p)

theorem NearFinite.exists_finiteEtale {R₀ R : Type} [CommRing R₀] [CommRing R] [IsNoetherianRing R₀] {f : R₀ →+* R} (h : NearFinite p f) :
    ∃ (R₁ R' : Type) (_ : CommRing R₁) (_ : CommRing R') (_ : Algebra R₁ R') (φ₀ : R₀ →+* R₁) (φ : R →+* R'),
      φ.comp f = (algebraMap R₁ R').comp φ₀ ∧ SamePoints p φ₀ ∧ SamePoints p φ ∧ FiniteEtale p R₁ R' ∧
        (Splits f → Splits (algebraMap R₁ R')) := by
  let _ : Algebra R₀ R := f.toAlgebra
  obtain ⟨R₁, _, _, _, _, h₁⟩ := exists_completion (p := p) R₀
  obtain ⟨K, hK, hs, hp⟩ := (Complete.nearFinite_baseChange (R₀ := R₀) (R := R) R₁ h).exists_quotient
  refine ⟨R₁, TensorProduct R₀ R₁ R ⧸ K, inferInstance, inferInstance, inferInstance, algebraMap R₀ R₁,
    (Ideal.Quotient.mk K).comp (Algebra.TensorProduct.includeRight : R →ₐ[R₀] TensorProduct R₀ R₁ R).toRingHom,
    RingHom.ext fun a => ?_, h₁, fun A _ _ tf => ?_, hK, fun hf => hp (Complete.splits_baseChange R₁ hf)⟩
  · exact congrArg (Ideal.Quotient.mk K)
      ((Algebra.TensorProduct.includeRight : R →ₐ[R₀] TensorProduct R₀ R₁ R).commutes a)
  · exact (Complete.samePoints_baseChange (R := R) R₁ h₁ A tf).comp (hs A tf)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
