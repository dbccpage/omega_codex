import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField Filter Matrix Polynomial Topology
open scoped Classical

namespace FModel

section
variable {G k k' : Type} [Field k] [Field k'] {n : ℕ}

lemma toRep_apply [Group G] (r : G →* GL (Fin n) k) (g : G) (x : Fin n → k) : toRep r g x = (r g).val *ᵥ x := rfl

lemma toRep_eq [Group G] (r : G →* GL (Fin n) k) (g : G) : toRep r g = Matrix.toLin' (r g).val := by
  ext1
  ext1
  rfl

lemma along_val (f : k →+* k') (r : G → GL (Fin n) k) (g : G) : (along f r g).val = (r g).val.map f := rfl

lemma along_charpoly (f : k →+* k') (r : G → GL (Fin n) k) (g : G) : (along f r g).val.charpoly = (r g).val.charpoly.map f := by
  rw [along_val, Matrix.charpoly_map]

lemma along_trace (f : k →+* k') (r : G → GL (Fin n) k) (g : G) : (along f r g).val.trace = f (r g).val.trace := by
  simp [along_val, Matrix.trace, map_sum]

lemma along_eq_one (f : k →+* k') (r : G → GL (Fin n) k) (g : G) : along f r g = 1 ↔ r g = 1 := by
  constructor
  · intro h
    ext i j
    have := congrArg (fun u : GL (Fin n) k' => u.val i j) h
    apply f.injective
    simp only [along_val, Matrix.map_apply, Units.val_one] at this
    rw [this, Units.val_one]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · intro h
    simp [along, h]

lemma root_of_fixed [IsAlgClosed k'] [Algebra k k'] (A : Matrix (Fin n) (Fin n) k) (j : ℕ) (hj : 0 < j) (x : Fin n → k) (hx : x ≠ 0)
    (h : (A ^ j) *ᵥ x = x) : ∃ z ∈ A.charpoly.aroots k', z ^ j = 1 := by
  have h0 : (1 - A ^ j).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨x, hx, by rw [Matrix.sub_mulVec, h, Matrix.one_mulVec, sub_self]⟩
  have h1 : (1 : k') ∈ spectrum k' ((A.map (algebraMap k k')) ^ j) := by
    rw [spectrum.mem_iff, map_one, Matrix.isUnit_iff_isUnit_det]
    have : 1 - (A.map (algebraMap k k')) ^ j = (algebraMap k k').mapMatrix (1 - A ^ j) := by
      rw [map_sub, map_one, map_pow]; rfl
    rw [this, ← RingHom.map_det, h0, map_zero]
    exact not_isUnit_zero
  rw [spectrum.map_pow_of_pos _ hj] at h1
  obtain ⟨z, hz, hz1⟩ := h1
  refine ⟨z, ?_, hz1⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hz
  exact (Polynomial.mem_roots ((Matrix.charpoly_monic A).map _).ne_zero).2 hz
end

lemma pow_eq_one_of_finite {G H : Type} [Group G] [Monoid H] (f : G →* H) (hf : (Set.range f).Finite) (g : G) : ∃ j : ℕ, 0 < j ∧ f (g ^ j) = 1 := by
  obtain ⟨a, b, hab, h⟩ := hf.exists_lt_map_eq_of_forall_mem (f := fun a : ℕ => f (g ^ a)) fun a => Set.mem_range_self _
  refine ⟨b - a, by omega, ?_⟩
  have : g ^ (b - a) = (g ^ a)⁻¹ * g ^ b := by
    rw [eq_inv_mul_iff_mul_eq, ← pow_add]; congr 1; omega
  rw [this, map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]

lemma densityOne_of_cofinite (h : MainClauses.IntegralRep.St_places) {K : Type} [Field K] [NumberField K] (p : Place K → Prop)
    (hp : ∀ᶠ v in cofinite, p v) : DensityOne (ResidueFieldCard₂ (K := K)) p := by
  have := (h K).cofinite (s := {v | p v}) hp
  unfold MainClauses.IntegralRep.DensityOne at this
  unfold DensityOne
  refine this.congr fun x => ?_
  congr 2
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v => and_comm)

end FModel
open FModel

theorem hypothesis (h₁ : MainClauses.IntegralRep.St_places) : St_hypothesis := by
  intro K _ _ ℓ N _ R hR
  refine ⟨⟨fun x l => ?_, hR.unramified.mono fun v hv σ hσ => ?_⟩, by norm_num, ?_⟩
  · exact l.continuous_of_finiteDimensional.comp
      (Continuous.matrix_mulVec (Units.continuous_val.comp R.continuous) continuous_const)
  · rw [toRep_eq]
    have : R.toMonoidHom σ = 1 := hv σ hσ
    rw [this, Units.val_one, Matrix.toLin'_one]
    rfl
  · obtain ⟨C, hC⟩ := hR.trace
    refine ⟨C, densityOne_of_cofinite h₁ _ (hC.mono fun v hv σ hσ => ?_)⟩
    obtain ⟨a, ha, hb⟩ := hv σ hσ
    refine ⟨a, ?_, by rwa [← Real.sqrt_eq_rpow]⟩
    rw [toRep_eq, Matrix.trace_toLin'_eq]
    exact ha

theorem finite_part (h₁ : MainClauses.IntegralRep.St_frobenius) (h₂ : MainClauses.IntegralRep.St_places) : St_finite_part := by
  intro K _ _ ℓ N _ R hR V₀ hV
  have := (h₂ K).infinite
  obtain ⟨v, hv⟩ := hR.infinite.exists
  obtain ⟨⟨𝔓, h𝔓⟩, hF, -⟩ := h₁ K v
  obtain ⟨σ, hσ⟩ := hF 𝔓 h𝔓
  obtain ⟨j, hj, h1⟩ := pow_eq_one_of_finite _ hV σ
  apply Subrepresentation.toSubmodule_injective
  change V₀.toSubmodule = ⊥
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  have h2 : ((R σ).val ^ j) *ᵥ x = x := by
    have := congrArg (fun u => ((u ⟨x, hx⟩ : V₀.toSubmodule) : Fin N → ℚ_[ℓ])) h1
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    exact this
  obtain ⟨z, hz, hz1⟩ := root_of_fixed (k' := PadicAlgCl ℓ) _ j hj x hx0 h2
  exact hv σ ⟨𝔓, h𝔓.1, h𝔓.2, hσ⟩ z hz j hj hz1

theorem model (h₁ : St_embeds) (h₂ : St_trace_bound) (h₃ : SemisimplificationExists) (h₄ : St_block_sum) (h₅ : St_descend)
    (h₆ : St_extend_semisimple) : St_model := by
  intro K _ _ ℓ m _ M _ _ P hP hr
  have hr' : ∀ ψ : M →+* PadicAlgCl ℓ, ∃ t : Rep K ℓ m, Semisimple t ∧ ∀ᶠ v in cofinite, HasPolynomial t v ((P v).map ψ) := fun ψ => by
    obtain ⟨r, hr⟩ := hr ψ
    obtain ⟨t, ht, ht'⟩ := h₃ _ _ m r
    exact ⟨t, ht, hr.mono fun v hv 𝔓 a b σ =>
      ⟨fun h => (ht' σ).2 ((hv 𝔓 a b σ).1 h), fun h => (ht' σ).1.trans ((hv 𝔓 a b σ).2 h)⟩⟩
  choose t ht polarization_condition using hr'
  have hall : ∀ᶠ v in cofinite, ∀ ψ, HasPolynomial (t ψ) v ((P v).map ψ) := eventually_all.2 polarization_condition
  obtain ⟨hex, hsum⟩ := h₄ (GaloisGroup K) (PadicAlgCl ℓ) (M →+* PadicAlgCl ℓ) fun _ => m
  obtain ⟨r, hrs⟩ := hex t
  obtain ⟨-, hr1, hr2, hr3⟩ := hsum _ _ _ hrs
  obtain ⟨e, N, s, R, hs, hR⟩ := h₅ (GaloisGroup K) ℓ _ r
  obtain ⟨-, hR1, hR2, hR3⟩ := (h₄ (GaloisGroup K) (PadicAlgCl ℓ) (Fin (e + 1)) _).2 _ _ _ hR
  obtain ⟨C, hC⟩ := h₂ K M (PadicAlgCl ℓ) m P hP
  obtain ⟨ψ₀⟩ : Nonempty (M →+* PadicAlgCl ℓ) := inferInstance
  have hchar : ∀ v : Place K, (∀ ψ, HasPolynomial (t ψ) v ((P v).map ψ)) → ∀ σ, IsFrobeniusAt v σ →
      ∀ ψ, (t ψ σ).val.charpoly = (P v).map ψ := fun v hv σ ⟨𝔓, a, b, c⟩ ψ => (hv ψ 𝔓 a b σ).2 c
  have hdeg : ∀ (v : Place K) σ, (t ψ₀ σ).val.charpoly = (P v).map ψ₀ → (P v).natDegree ≤ m := fun v σ h => by
    rw [← Polynomial.natDegree_map ψ₀, ← h, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨N, R, ⟨?_, ?_, ⟨(e + 1) * C, ?_⟩, ?_⟩, fun ψ => ⟨t ψ, ht ψ, polarization_condition ψ, ?_⟩⟩
  · exact (h₆ _ _ _ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) N R.toMonoidHom).1.2
      (hR1 fun i => (h₆ _ _ _ (s i : PadicAlgCl ℓ →+* PadicAlgCl ℓ) _ r.toMonoidHom).1.1 (hr1 ht))
  · refine hall.mono fun v hv σ ⟨𝔓, a, b, c⟩ => ?_
    rw [← along_eq_one (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), (hR3 σ).2.2]
    intro i
    rw [along_eq_one, (hr3 σ).2.2]
    exact fun ψ => (hv ψ 𝔓 a b σ).1 c
  · refine (hall.and hC).mono fun v ⟨hv, hb⟩ σ hσ => ?_
    have hc := hchar v hv σ hσ
    obtain ⟨⟨a, ha, hab⟩, -⟩ := hb (hdeg v σ (hc ψ₀))
    have hta : (r σ).val.trace = a := by
      rw [(hr3 σ).2.1, ← ha]
      exact Finset.sum_congr rfl fun ψ _ => by rw [← hc ψ, Matrix.trace_eq_sum_roots_charpoly]
    refine ⟨(e + 1) * a, ?_, ?_⟩
    · apply (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective
      rw [← along_trace, (hR3 σ).2.1]
      simp [along_trace, hta]
    · have he : (0 : ℝ) ≤ e + 1 := by positivity
      push_cast
      rw [abs_mul, abs_of_nonneg he, mul_assoc]
      exact mul_le_mul_of_nonneg_left hab he
  · refine (hall.and hC).mono fun v ⟨hv, hb⟩ σ hσ z hz j hj hz1 => ?_
    have hc := hchar v hv σ hσ
    obtain ⟨-, hroot⟩ := hb (hdeg v σ (hc ψ₀))
    have h0 : ((R σ).val.charpoly.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).IsRoot z := Polynomial.isRoot_of_mem_roots hz
    rw [← along_charpoly, (hR3 σ).1, Polynomial.isRoot_prod] at h0
    obtain ⟨i, -, hi⟩ := h0
    obtain ⟨w, rfl⟩ := (s i).surjective z
    rw [along_charpoly] at hi
    have hw : (r σ).val.charpoly.IsRoot w := Polynomial.IsRoot.of_map hi (s i).injective
    rw [(hr3 σ).1, Polynomial.isRoot_prod] at hw
    obtain ⟨ψ, -, hψ⟩ := hw
    refine hroot ψ w ?_ j hj ((s i).injective (by rw [map_pow, hz1, map_one]))
    rw [← hc ψ]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hψ
  · refine (h₁ _ _ _ (RingHom.id _) _ _ _ _ _ _ (hr2 ψ)).2 ?_
    have := hR2 0
    rw [hs] at this
    exact this

end MainClauses.AbelianCuspForms
