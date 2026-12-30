import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.TensorProduct

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.ClosedImmersionTensor

section
variable {C : Type 1} [Category.{0} C] {R : C ⥤ CommRingCat.{0}} (𝒯 : Tens R) (E : C ⥤ AddCommGrpCat.{1}) {c c' : C}

theorem tmul_mul_congr {e a : R.obj c} {m o : E.obj c} (h : 𝒯.tm E c e m = 𝒯.tm E c a o) (b : R.obj c) :
    𝒯.tm E c (b * e) m = 𝒯.tm E c (b * a) o := by
  rw [← 𝒯.auxiliary_group_relation, h, 𝒯.auxiliary_group_relation]

theorem tm_nsmul_left_eq_nsmul_right (a : R.obj c) (m : E.obj c) (j : ℕ) : 𝒯.tm E c (j • a) m = 𝒯.tm E c a (j • m) := by
  rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]

theorem exists_tmul_one_eq_tmul_generator {T W : Type} [CommRing T] [CommRing W] (t : T →* W) (r : W →+* R.obj c) (t0 : t 0 = 0)
    (sup : ∀ e e', IsIdempotentElem e → IsIdempotentElem e' → t (e + (1 - e) * e') = t e + (1 - t e) * t e')
    {Q : Type} (U : Q → Set T)
    (ind : ∀ G : T → Prop, G 0 → (∀ e e', IsIdempotentElem e → IsIdempotentElem e' → G e → G e' → G (e + (1 - e) * e')) →
      (∀ q, ∃ e ∈ U q, G e) → G 1)
    (m o : E.obj c) (loc : ∀ q, ∃ e ∈ U q, ∃ j : ℕ, Van R E (r (t e)) (m - j • o)) : ∃ a, 𝒯.tm E c 1 m = 𝒯.tm E c a o := by
  have h := ind (fun e => ∃ a, 𝒯.tm E c (r (t e)) m = 𝒯.tm E c a o) ⟨0, by simp [t0]⟩ ?_ fun q => ?_
  · rwa [map_one, map_one] at h
  · rintro e e' i i' ⟨a, h⟩ ⟨a', h'⟩
    refine ⟨a + r (1 - t e) * a', ?_⟩
    rw [sup e e' i i', map_add, map_mul, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, h, tmul_mul_congr 𝒯 E h']
  · obtain ⟨e, he, j, v⟩ := loc q
    refine ⟨e, he, j • r (t e), ?_⟩
    rw [tm_nsmul_left_eq_nsmul_right, ← sub_eq_zero, ← map_sub]
    exact 𝒯.van E c _ _ v

theorem bijective (u : c ⟶ c') (o : E.obj c) {N : AddCommGrpCat.{1}} (l : (𝒯.T.obj E).obj c' ⟶ N) (π : R.obj c → N)
    (hl : ∀ a, l.hom (𝒯.tm E c' ((R.map u).hom a) ((E.map u).hom o)) = π a)
    (gen : ∀ m, ∃ a, 𝒯.tm E c 1 m = 𝒯.tm E c a o) (surj : Function.Surjective π)
    (ker : ∀ a, π a = 0 → ∃ (ε b : R.obj c) (j : ℕ), Van R E ε o ∧ j • o = 0 ∧ a = a * ε + j • b) :
    Function.Bijective ((𝒯.T.obj E).map u ≫ l) := by
  have ev : ∀ a, ((𝒯.T.obj E).map u ≫ l).hom (𝒯.tm E c a o) = π a := fun a =>
    (congrArg l.hom (𝒯.map_c E u a o)).trans (hl a)
  have on : ∀ t, ∃ a, 𝒯.tm E c a o = t := fun t => by
    have h : AddSubgroup.closure {t | ∃ a m, 𝒯.tm E c a m = t} ≤ ((𝒯.tm E c).flip o).range := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, m, rfl⟩
      obtain ⟨b, hb⟩ := gen m
      have := tmul_mul_congr 𝒯 E hb a
      rw [mul_one] at this
      exact ⟨a * b, this.symm⟩
    rw [𝒯.gen] at h
    exact h (AddSubgroup.mem_top t)
  refine ⟨(injective_iff_map_eq_zero ((𝒯.T.obj E).map u ≫ l).hom).2 fun t ht => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := on t
    obtain ⟨ε, b, j, v, hj, e⟩ := ker a ((ev a).symm.trans ht)
    rw [e, map_add, AddMonoidHom.add_apply, tm_nsmul_left_eq_nsmul_right, hj, map_zero, add_zero, ← 𝒯.auxiliary_group_relation, 𝒯.van E c ε o v, map_zero]
  · obtain ⟨a, rfl⟩ := surj y
    exact ⟨_, ev a⟩

end

theorem decomp {W S : Type} [CommRing W] [CommRing S] (r : W →+* S) {I : Ideal W} (hI : ∀ x ∈ I, r x = 0) {p n : ℕ} {ε w : W}
    (h : (1 - ε) * w ∈ I ⊔ Ideal.span {(p : W) ^ n}) : ∃ b, r w = r w * r ε + p ^ n • b := by
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  have h := congrArg r e
  simp only [map_add, map_mul, map_pow, map_natCast, map_sub, map_one, hI y hy] at h
  refine ⟨r b, ?_⟩
  rw [nsmul_eq_mul, Nat.cast_pow]
  linear_combination -h

theorem square {A B D : Type*} [Category* A] [Category* B] [Category* D] {Φ : A ⥤ D} {P : A ⥤ B} {Ψ : B ⥤ D} (τ : Φ ⟶ P ⋙ Ψ)
    {x y : A} {z : B} (β : x ⟶ y) (κ : P.obj y ⟶ z) {γ : P.obj x ⟶ z} (h : P.map β ≫ κ = γ) :
    Φ.map β ≫ τ.app y ≫ Ψ.map κ = τ.app x ≫ Ψ.map γ := by
  rw [← h, Ψ.map_comp, τ.naturality_assoc]
  rfl

theorem closed_map {X P S T : Scheme.{0}} {π : P ⟶ S} {f : X ⟶ S} {e : X ⟶ P} [h : IsClosedImmersion e] (he : e ≫ π = f) (g : T ⟶ S)
    (h₁) (h₂) : IsClosedImmersion (pullback.map f g π g e (𝟙 _) (𝟙 _) h₁ h₂) :=
  haveI : MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsClosedImmersion := ⟨fun _ _ _ _ => inferInstance⟩
  MorphismProperty.pullbackMap (C := Scheme.{0}) (P := @IsClosedImmersion) h (inferInstanceAs (IsClosedImmersion (𝟙 T))) he.symm (Category.id_comp g).symm

theorem not_mem_range {X P X' P' U : Scheme.{0}} {e : X ⟶ P} {e' : X' ⟶ P'} {a : X' ⟶ X} {b : P' ⟶ P} (h : e' ≫ b = a ≫ e)
    (g : U ⟶ P') (x : U) (hx : (g ≫ b) x ∉ Set.range e) : g x ∉ Set.range e' := by
  rintro ⟨y, hy⟩
  refine hx ⟨a y, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply, hy, Scheme.Hom.comp_apply]

theorem exists_const {A : Type} [CommRing A] {N : ℕ} [NeZero N] (φ : LocallyConstant (PrimeSpectrum A) (ZMod N)) (q : PrimeSpectrum A) :
    ∃ (a : A) (j : ℕ), IsIdempotentElem a ∧ a ∉ q.asIdeal ∧ ∀ (A' : Type) [CommRing A'] (g : A →+* A'), g a = 1 →
      ∀ q' : PrimeSpectrum A', φ (PrimeSpectrum.comap g q') - j • (1 : ZMod N) = 0 := by
  obtain ⟨a, ha, e⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (φ.isLocallyConstant.isClopen_fiber (φ q))
  have k : ∀ q', φ q' = φ q ↔ a ∉ q'.asIdeal := Set.ext_iff.1 e
  refine ⟨a, (φ q).val, ha, (k q).1 rfl, fun A' _ g hg q' => ?_⟩
  have h : φ (PrimeSpectrum.comap g q') = φ q := (k _).2 fun h => (Ideal.ne_top_iff_one _).1 q'.2.ne_top (hg ▸ h)
  rw [h, nsmul_one, ZMod.natCast_zmod_val, sub_self]

theorem cast_val_one {S : Type} [CommRing S] {N : ℕ} (h : (N : S) = 0) : (((1 : ZMod N).val : ℕ) : S) = 1 := by
  have e := congrArg (Nat.cast : ℕ → S) (Nat.mod_add_div 1 N)
  rw [Nat.cast_add, Nat.cast_mul, h, zero_mul, add_zero, Nat.cast_one] at e
  rw [ZMod.val_one_eq_one_mod, e]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.ClosedImmersionTensor
