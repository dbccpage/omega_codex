import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Defs

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Krull

theorem mem_pow_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (a : R) (n : ℕ) (x : M) :
    x ∈ (Ideal.span {a} ^ n • ⊤ : Submodule R M) ↔ ∃ y, a ^ n • y = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem eq_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (a : R) [h : IsHausdorff (Ideal.span {a}) M]
    (x : M) (hx : ∀ n : ℕ, ∃ y, a ^ n • y = x) : x = 0 :=
  h.haus x fun n => SModEq.zero.mpr ((mem_pow_smul a n x).mpr (hx n))

theorem isPrecomplete_pi {R ι : Type} [CommRing R] (a : R) [h : IsPrecomplete (Ideal.span {a}) R] :
    IsPrecomplete (Ideal.span {a}) (ι → R) := by
  refine ⟨fun f hf => ?_⟩
  have H : ∀ i, ∃ L : R, ∀ n, f n i ≡ L [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule R R)] := fun i =>
    h.prec (f := fun n => f n i) fun {m n} hmn => by
      obtain ⟨y, hy⟩ := (mem_pow_smul a m _).mp (SModEq.sub_mem.mp (hf hmn))
      exact SModEq.sub_mem.mpr ((mem_pow_smul a m _).mpr ⟨y i, congrFun hy i⟩)
  choose L hL using H
  refine ⟨L, fun n => SModEq.sub_mem.mpr ((mem_pow_smul a n _).mpr ?_)⟩
  choose y hy using fun i => (mem_pow_smul a n _).mp (SModEq.sub_mem.mp (hL i n))
  exact ⟨y, funext hy⟩

theorem surjective {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] (a : R)
    [IsPrecomplete (Ideal.span {a}) R] [IsHausdorff (Ideal.span {a}) M] (f : (ι → R) →ₗ[R] M)
    (hf : ∀ y, ∃ x z, a • z = f x - y) : Function.Surjective f := by
  haveI := isPrecomplete_pi (ι := ι) a
  refine surjective_of_mkQ_comp_surjective (I := Ideal.span {a}) fun y => ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨x, z, h⟩ := hf y
  refine ⟨x, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [← h]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) Submodule.mem_top

theorem exists_ideal {B : Type} [CommRing B] [IsNoetherianRing B] (a : B) :
    ∃ (K : Ideal B) (w : B), (∀ x, x ∈ K ↔ ∀ n : ℕ, ∃ y, a ^ n * y = x) ∧ ∀ x ∈ K, (1 + a * w) * x = 0 := by
  obtain ⟨r, hr, h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {a})
    (⨅ i : ℕ, Ideal.span {a} ^ i • ⊤ : Submodule B B) (IsNoetherian.noetherian _) (fun x hx => by
      obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ x).mp hx
      rw [← hr]
      exact Submodule.smul_mem_smul r.2 hx)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hr
  refine ⟨(⨅ i : ℕ, Ideal.span {a} ^ i • ⊤ : Submodule B B), w, fun x => ?_, fun x hx => ?_⟩
  · rw [Submodule.mem_iInf]
    exact forall_congr' fun n => mem_pow_smul a n x
  · rw [← hw, add_sub_cancel]
    exact h x hx

theorem etale {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C] [Algebra B C]
    [IsScalarTower R B C] (a u v : B) [IsLocalization.Away (u * v) C] [Algebra.Etale R (Localization.Away (a * u))] :
    Algebra.Etale R (Localization.Away (algebraMap B C a)) := by
  haveI h1 : IsLocalization.Away (a * (u * v)) (Localization.Away (algebraMap B C a)) :=
    IsLocalization.Away.mul C _ (u * v) a
  haveI h2 : IsLocalization.Away (a * (u * v)) (Localization.Away (algebraMap B (Localization.Away (a * u)) v)) := by
    rw [← mul_assoc]
    exact IsLocalization.Away.mul' (Localization.Away (a * u)) _ (a * u) v
  exact Algebra.Etale.of_equiv ((IsLocalization.algEquiv (Submonoid.powers (a * (u * v)))
    (Localization.Away (algebraMap B (Localization.Away (a * u)) v))
    (Localization.Away (algebraMap B C a))).restrictScalars R)

end Krull

theorem NearFinite.exists_quotient {R₀ B : Type} [CommRing R₀] [CommRing B] [Algebra R₀ B] [IsNoetherianRing R₀]
    [IsAdicComplete (Ideal.span {(p : R₀)}) R₀] (h : NearFinite p (algebraMap R₀ B)) :
    ∃ K : Ideal B, FiniteEtale p R₀ (B ⧸ K) ∧ SamePoints p (Ideal.Quotient.mk K) ∧
      (Splits (algebraMap R₀ B) → Splits (algebraMap R₀ (B ⧸ K))) := by
  obtain ⟨hft, hfin, w, het⟩ := h
  haveI : Algebra.FiniteType R₀ B := RingHom.finiteType_algebraMap.mp hft
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R₀ B
  haveI : Module.Finite R₀ (B ⧸ Ideal.span {(p : B)}) := RingHom.finite_algebraMap.mp hfin
  haveI : Algebra.Etale R₀ (Localization.Away ((p : B) * (1 + p * w))) := by
    rw [← IsScalarTower.algebraMap_eq] at het
    exact RingHom.etale_algebraMap.mp het
  obtain ⟨K, w', hK, hw'⟩ := Krull.exists_ideal (p : B)
  haveI : IsHausdorff (Ideal.span {(p : R₀)}) (B ⧸ K) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ((hK x).mpr fun n => ?_)
    obtain ⟨y, hy⟩ := (Krull.mem_pow_smul _ n _).mp (SModEq.zero.mp (hx n))
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have : Ideal.Quotient.mk K x = Ideal.Quotient.mk K ((p : B) ^ n * y) := by
      rw [← hy, Algebra.smul_def, map_pow, map_natCast, map_mul, map_pow, map_natCast]
    obtain ⟨z, hz⟩ := (hK _).mp (Ideal.Quotient.eq.mp this) n
    exact ⟨y + z, by rw [mul_add, hz]; ring⟩
  obtain ⟨m, g₀, hg₀⟩ := Module.Finite.exists_fin' R₀ (B ⧸ Ideal.span {(p : B)})
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ R₀ (Ideal.span {(p : B)})).toLinearMap g₀
    (Ideal.Quotient.mkₐ_surjective R₀ _)
  have hs : ∀ c : B, Function.Surjective
      ((Ideal.Quotient.mkₐ R₀ K).toLinearMap ∘ₗ LinearMap.mulLeft R₀ (1 + (p : B) * c) ∘ₗ g) := fun c => by
    refine Krull.surjective (p : R₀) _ fun y => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := hg₀ (Ideal.Quotient.mk _ y)
    rw [← hg] at hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hx)
    refine ⟨x, Ideal.Quotient.mk K (z + c * g x), ?_⟩
    change _ = Ideal.Quotient.mk K ((1 + (p : B) * c) * g x) - _
    rw [Algebra.smul_def, map_natCast, ← map_natCast (Ideal.Quotient.mk K), ← map_mul, ← map_sub]
    congr 1
    linear_combination -hz
  have hu : ∀ c : B, IsUnit (Ideal.Quotient.mk K (1 + (p : B) * c)) := fun c => by
    obtain ⟨x, hx⟩ := hs c 1
    exact IsUnit.of_mul_eq_one (Ideal.Quotient.mk K (g x)) hx
  haveI : IsLocalization.Away ((1 + (p : B) * w) * (1 + (p : B) * w')) (B ⧸ K) := by
    refine IsLocalization.Away.mk _ ?_ (fun s => ?_) fun a b hab => ⟨1, ?_⟩
    · rw [map_mul]
      exact (hu w).mul (hu w')
    · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact ⟨0, s, by simp⟩
    · have := hw' _ (Ideal.Quotient.eq.mp hab)
      linear_combination (1 + (p : B) * w) * this
  refine ⟨K, ⟨inferInstance, Module.Finite.of_surjective _ (hs 0), ?_⟩, fun A _ _ _ => ⟨fun y y' hy => ?_, fun y => ?_⟩, ?_⟩
  · rw [← map_natCast (algebraMap B (B ⧸ K)) p]
    exact Krull.etale (p : B) (1 + (p : B) * w) (1 + (p : B) * w')
  · exact Ideal.Quotient.ringHom_ext hy
  · refine ⟨Ideal.Quotient.lift K y fun x hx => Krull.eq_zero (p : A) _ fun n => ?_, RingHom.ext fun _ => rfl⟩
    obtain ⟨z, rfl⟩ := (hK x).mp hx n
    exact ⟨y z, by rw [smul_eq_mul, map_mul, map_pow, map_natCast]⟩
  · rintro ⟨π, h1, hπ⟩
    refine ⟨QuotientAddGroup.lift K.toAddSubgroup π fun x hx => Krull.eq_zero (p : R₀) _ fun n => ?_, h1, fun a x => ?_⟩
    · obtain ⟨z, rfl⟩ := (hK x).mp hx n
      exact ⟨π z, by rw [smul_eq_mul, ← hπ, map_pow, map_natCast]⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact hπ a x

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
