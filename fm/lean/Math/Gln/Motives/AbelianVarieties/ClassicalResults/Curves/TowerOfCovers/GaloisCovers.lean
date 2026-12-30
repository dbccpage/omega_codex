import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Pre
open scoped TensorProduct

variable {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} {ℓ : ℕ} [Fact ℓ.Prime] {s : M.Setup g} {φ : R →+* Qbar}

namespace RealLevel

theorem eq_zero_of_points {K T : Type} [Field K] [IsAlgClosed K] [CommRing T] [IsReduced T] (ι : K →+* T) (hι : ι.FiniteType)
    (x : T) (h : ∀ χ : T →+* K, χ.comp ι = RingHom.id K → χ x = 0) : x = 0 := by
  algebraize [ι]
  have : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := K)
  have hx : x ∈ (⊥ : Ideal T).radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    rintro 𝔪 ⟨-, h𝔪⟩
    let _ := Ideal.Quotient.field 𝔪
    have : Module.Finite K (T ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing K (T ⧸ 𝔪)
    let e : K ≃+* T ⧸ 𝔪 := RingEquiv.ofBijective (algebraMap K (T ⧸ 𝔪)) IsAlgClosed.algebraMap_bijective_of_isIntegral
    have := h (e.symm.toRingHom.comp (Ideal.Quotient.mk 𝔪)) (RingHom.ext fun c => e.symm_apply_apply c)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (e.symm.injective (this.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := hx
  exact IsNilpotent.eq_zero ⟨k, hk⟩

theorem isReduced_of_etale (B T : Type) [CommRing B] [IsDomain B] [CommRing T] [Algebra B T] [Algebra.Etale B T] :
    IsReduced T :=
  have : IsReduced (FractionRing B ⊗[B] T) := Algebra.FormallyUnramified.isReduced_of_field (FractionRing B) _
  isReduced_of_injective (Algebra.TensorProduct.includeRight (R := B) (A := FractionRing B) (B := T))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective B _))

theorem mem_range_of_points {K B B' : Type} [Field K] [IsAlgClosed K] [CommRing B] [CommRing B'] [IsDomain B'] [Algebra K B']
    [Algebra.FiniteType K B'] (β : B →+* B') (h₁ : β.Etale) (h₂ : β.FaithfullyFlat) (b : B')
    (h : ∀ χ₁ χ₂ : B' →+* K, χ₁.comp (algebraMap K B') = RingHom.id K → χ₁.comp β = χ₂.comp β → χ₁ b = χ₂ b) :
    ∃ a, β a = b := by
  algebraize [β]
  have := isReduced_of_etale B' (B' ⊗[B] B')
  refine (Algebra.IsEffective.of_faithfullyFlat B B' b).1 ?_
  refine eq_zero_of_points ((algebraMap B' (B' ⊗[B] B')).comp (algebraMap K B'))
    ((RingHom.finiteType_algebraMap.2 inferInstance).comp (RingHom.finiteType_algebraMap.2 inferInstance)) _ fun χ hχ => ?_
  rw [Algebra.TensorProduct.includeLeftSubRight_apply, map_sub, sub_eq_zero]
  refine h (χ.comp (algebraMap B' _)) (χ.comp Algebra.TensorProduct.includeRight.toRingHom) hχ (RingHom.ext fun a => ?_)
  exact congrArg χ (Algebra.TensorProduct.tmul_one_eq_one_tmul a)

theorem isUnit_level (j : ℕ) : IsUnit ((ℓ ^ j : ℕ) : Qbar) :=
  (Nat.cast_ne_zero.2 (pow_ne_zero j (Fact.out : ℓ.Prime).ne_zero)).isUnit

section
variable {A : Type} [CommRing A] [Algebra Qbar A] {Q : ℕ → M.Pt ((algebraMap Qbar A).comp φ)} {p : V n A}

omit [Fact ℓ.Prime] in
theorem level_pow_smul (h : s.IsLim ℓ φ Q p) (j m : ℕ) : ℓ ^ m • Q (j + m) = Q j := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_smul, ← add_assoc, h.step, ih]

omit [Fact ℓ.Prime] in
theorem level_fits (h : s.IsLim ℓ φ Q p) (j : ℕ) : M.Fits s.σ s.υ (ℓ ^ j • Q j) p := by
  have := level_pow_smul h 0 j
  rw [zero_add] at this
  rw [this]; exact h.fits

end

theorem level_exists_algHom {S T L : Type} [CommRing S] [CommRing T] [Algebra S T] {φ : R →+* S} {l} {μ : L → V n R} {N : ℕ}
    (B : M.Rep φ l μ N) {χ : R →+* T} {Q' : M.Pt χ} {p' : V n T} (e : (algebraMap S T).comp φ = χ)
    (h : M.Fits l μ (N • Q') p') : ∃ α : B.B →ₐ[S] T, M.Maps α.toRingHom B.Q Q' :=
  let ⟨α, ⟨h1, h2⟩, _⟩ := B.univ T (algebraMap S T) χ Q' p' e h
  ⟨⟨α, fun c => RingHom.congr_fun h1 c⟩, h2⟩

theorem mem_level {r : ℕ} {C : Tower ℓ g r} {j : ℕ} {f : C.A} : f ∈ C.level j ↔ ∀ a, C.deck (ℓ ^ j • a) f = f := by
  simp [Tower.level, Algebra.mem_iInf]

end RealLevel
open RealLevel

theorem realLevel_of (hM : M.IsModel g) (hB : RepBasic M) (hE : PencilEtale M g) (hD : CurveDomain M g) : RealLevel M g ℓ := by
  intro s φ tor C c j B α hα
  have hℓ : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    refine mem_level.2 fun a => ?_
    have h := c.deck (ℓ ^ j • a) j
    rw [(c.tate.1 _).2, map_zero, add_zero] at h
    · exact RingHom.congr_fun (hM.rep_ext B (RingHom.ext fun x => by simp) (hα.comp h) hα) b
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      have : (((ℓ ^ j • a) i : ℤ_[ℓ]) : ℚ_[ℓ]) / ℓ ^ j = a i := by simp [hℓ]
      rw [this]; exact (a i).2
  intro f hf
  obtain ⟨m, hm⟩ := c.lim.exhaust f
  obtain ⟨B'⟩ := hB.nonempty φ s.σ s.υ (ℓ ^ (j + m)) (isUnit_level _)
  obtain ⟨α', hα'⟩ := level_exists_algHom B' rfl (level_fits c.lim (j + m))
  obtain ⟨b, rfl⟩ := hm (j + m) (Nat.le_add_left _ _) B' α' hα'
  obtain ⟨β, hβ⟩ := level_exists_algHom B (Q' := ℓ ^ m • B'.Q) (p' := B'.p) rfl (by rw [← mul_smul, ← pow_add]; exact B'.fits)
  obtain ⟨-, h₁, h₂⟩ := hB.cover (ℓ ^ m) B B' β (pow_add _ _ _) (isUnit_level _) hβ
  have hαβ : α'.toRingHom.comp β.toRingHom = α.toRingHom := by
    have := hβ.comp (hα'.nsmul (ℓ ^ m))
    rw [level_pow_smul c.lim] at this
    exact hM.rep_ext B (RingHom.ext fun x => by simp) this hα
  have := hD s Qbar φ _ (isUnit_level _) B'
  have := ((hE _ _ _ s.pencil Qbar φ _ (isUnit_level _)).2 B').1
  suffices h : ∃ a, β.toRingHom a = b by
    obtain ⟨a, rfl⟩ := h
    exact ⟨a, (RingHom.congr_fun hαβ a).symm⟩
  refine mem_range_of_points (K := Qbar) _ h₁ h₂ b fun χ₁ χ₂ e₁ e => ?_
  have e₂ : χ₂.comp (algebraMap Qbar B'.B) = RingHom.id _ := by
    rw [← e₁]
    ext x
    simpa using (RingHom.congr_fun e (algebraMap Qbar B.B x)).symm
  have m₁ := maps_map (α := χ₁) (χ := φ) (by rw [← RingHom.comp_assoc, e₁]; rfl) B'.Q
  have m₂ := maps_map (α := χ₂) (χ := φ) (by rw [← RingHom.comp_assoc, e₂]; rfl) B'.Q
  generalize M.map χ₁ _ B'.Q = P₁ at m₁
  generalize M.map χ₂ _ B'.Q = P₂ at m₂
  have h0 : ℓ ^ m • (P₂ - P₁) = 0 := by
    rw [smul_sub, ((hβ.comp (m₁.nsmul _)).congr e).unique (hβ.comp (m₂.nsmul _)), sub_self]
  obtain ⟨a, ha⟩ := c.tate.2 m _ h0
  rw [← ha, ← map_nsmul, c.tate.1, pi_norm_le_iff_of_nonneg zero_le_one] at h0
  let a₀ : HomologyBasisIndex g → ℤ_[ℓ] := fun i => ⟨_, h0 i⟩
  have hd := c.deck (ℓ ^ j • a₀) (j + m)
  have : (fun i => (((ℓ ^ j • a₀) i : ℤ_[ℓ]) : ℚ_[ℓ]) / ℓ ^ (j + m)) = a := by
    ext i
    have e₃ : ((a₀ i : ℤ_[ℓ]) : ℚ_[ℓ]) = ℓ ^ m * a i := by simp [a₀]
    have e₄ : (((ℓ ^ j • a₀) i : ℤ_[ℓ]) : ℚ_[ℓ]) = ℓ ^ j * a₀ i := by
      generalize a₀ = x
      simp
    rw [e₄, e₃, pow_add]
    field_simp
  rw [this] at hd
  have mt := maps_map (α := algebraMap Qbar B'.B) rfl (tor a)
  obtain ⟨τ, hτ⟩ := level_exists_algHom B' (Q' := B'.Q + M.map (algebraMap Qbar B'.B) rfl (tor a)) (p' := B'.p) rfl (by
    have e₅ : ℓ ^ (j + m) • tor a = 0 := by
      rw [pow_add, mul_smul, ← map_nsmul tor (ℓ ^ m), (c.tate.1 _).2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 h0), smul_zero]
    rw [smul_add, ← map_nsmul, e₅, map_zero, add_zero]
    exact B'.fits)
  have hb : τ b = b := by
    apply c.lim.inj _ B' α' hα'
    have k := mt.of_comp (β := α'.toRingHom) ((maps_map (α := algebraMap Qbar C.A) rfl (tor a)).congr
      (RingHom.ext fun x => by simp))
    exact (RingHom.congr_fun (hM.rep_ext B' (RingHom.ext fun x => by simp) (hτ.comp (hα'.add k)) (hα'.comp hd)) b).trans
      (mem_level.1 hf a₀)
  have k := hτ.comp (m₁.add (mt.of_comp (β := χ₁) ((Maps.id (tor a)).congr e₁.symm)))
  rw [ha, add_sub_cancel] at k
  have := RingHom.congr_fun (hM.rep_ext B' (by
    rw [e₂, ← e₁]; exact RingHom.ext fun x => by simp) k m₂) b
  rw [← this]
  exact congrArg χ₁ hb.symm

end AbelianMotives.ClassicalResults₂.Cv
