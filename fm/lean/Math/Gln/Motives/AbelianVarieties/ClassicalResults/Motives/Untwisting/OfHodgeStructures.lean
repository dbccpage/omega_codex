import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Twist Matrix Filter Topology

theorem injective_of_span {L ι κ : Type} [Field L] [Fintype ι] [Fintype κ] [DecidableEq κ] {w : Matrix ι κ L} (ne : w ≠ 0)
    {X : Set (Matrix κ κ L)} (sp : Submodule.span L X = ⊤) (h : ∀ B ∈ X, ∃ A : Matrix ι ι L, A * w = w * B) :
    Function.Injective w.mulVec := by
  refine (injective_iff_map_eq_zero w.mulVecLin).2 fun y (z : w *ᵥ y = 0) => ?_
  have all (B : Matrix κ κ L) : (w * B) *ᵥ y = 0 := by
    have m : B ∈ Submodule.span L X := sp ▸ Submodule.mem_top
    induction m using Submodule.span_induction with
    | mem B m => obtain ⟨A, e⟩ := h B m; rw [← e, ← mulVec_mulVec, z, mulVec_zero]
    | zero => simp
    | add B C _ _ a b => rw [Matrix.mul_add, add_mulVec, a, b, add_zero]
    | smul c B _ a => rw [Matrix.mul_smul, smul_mulVec, a, smul_zero]
  funext b
  by_contra hb
  refine ne (Matrix.ext fun x a => ?_)
  have := congrFun (all (single a b 1)) x
  rw [← mulVec_mulVec, single_mulVec] at this
  simpa [mulVec, dotProduct, Function.update_apply, show y b ≠ 0 from hb] using this

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem u3 [ShtukaTheory.Chebotarev] (u8 : U8 ℓ) : U3 ℓ := by
  rintro pub N V m _ β ϑ - inv sp ⟨s, r, tw⟩
  obtain ⟨K, _, S, n, T, τ, i, q, ⟨A, ⟨t⟩⟩, hτ, hT, sm⟩ := u8 pub m β inv
  obtain ⟨j⟩ := Weights.Examples.exists_j ℓ
  obtain ⟨μ, ρ, b, mot, e, hb⟩ := N.variety K t
  have hV := isRep_rep V
  have near : ∀ᶠ σ in 𝓝 (1 : GalQ), σ ∈ V.H := hV.isOpen.mem_nhds (one_mem _)
  obtain ⟨F, _, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (tw.and (near.and (hT.isOpen.mem_nhds (one_mem _))))
  have le : F.fixingSubgroup ≤ K.fixingSubgroup := fun σ m => (sub m).2.2
  obtain ⟨k, μ₁, ρ₁, c, m₁, e₁, inj, l⟩ := exists_motive N (j := j.comp (algebraMap ℚ_[ℓ] _)) (ϑ := fun σ => j (ϑ σ))
    (β := fun σ => (β σ).map j) (s := s.map j) (r := r.map j)
    (hV.mono F.fixingSubgroup_isOpen (fun σ m => (sub m).2.1) Finset.subset_union_left)
    (hT.mono F.fixingSubgroup_isOpen le Finset.subset_union_right) frequently_frob mot e b
    (fun σ m => by rw [hb (K.fixingSubgroupEquiv ⟨σ, le m⟩) σ fun _ => rfl, hτ _ σ fun _ => rfl])
    (fun σ m => (sm σ (le m)).map j) fun σ m => map_smul_eq j (ϑ σ) (β σ) ▸ (sub m).1.map j
  obtain ⟨α, u, z, w, eq, comm⟩ := exists_components j c
  obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := by
    by_contra! all
    exact one_ne_zero (inj 1 (by simp [eq, all]))
  have key : ∀ᶠ σ in 𝓝 (1 : GalQ), (ρ₁ σ).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * w a = w a * (ϑ σ • β σ) := by
    filter_upwards [l, tw] with σ l tw
    refine comm _ _ ?_ a
    have := congrArg (· * s.map j) l
    have one := (tw.map j).one
    have incl : (V.E.val (rep V σ)).map (j.comp (algebraMap ℚ_[ℓ] _)) * s.map j = _ := (tw.map j).incl
    simp only [Matrix.mul_assoc, incl, one, Matrix.mul_one] at this
    rwa [← Matrix.mul_assoc (r.map j), one, Matrix.one_mul] at this
  have unit : ∀ᶠ σ in 𝓝 (1 : GalQ), ϑ σ ≠ 0 := by
    filter_upwards [near, tw] with σ mem tw zero
    have := congrArg (r * (V.E.val (rep V σ⁻¹)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * ·) tw.incl
    simp only [zero, zero_smul, Matrix.mul_zero] at this
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ s, ← Matrix.map_mul, ← hV.mul (inv_mem mem) mem, inv_mul_cancel, hV.one,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, tw.one] at this
    exact one_ne_zero this
  have inj' := injective_of_span ha (sp _ (key.and unit)) <| by
    rintro _ ⟨σ, ⟨h, ne⟩, rfl⟩
    exact ⟨(ϑ σ)⁻¹ • _, by rw [Matrix.smul_mul, h, Matrix.mul_smul, inv_smul_smul₀ ne]⟩
  obtain ⟨x, hx⟩ := N.riemann m₁ e₁
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := (x : Set Qbar)) fun a _ =>
    Algebra.IsIntegral.isIntegral a
  have nf : NumberField (IntermediateField.adjoin ℚ (x : Set Qbar)) := {}
  obtain ⟨B, τ', t', hτ'⟩ := hx (IntermediateField.adjoin ℚ (x : Set Qbar)) fun a h =>
    ⟨⟨a, IntermediateField.subset_adjoin _ _ h⟩, rfl⟩
  exact ⟨_, inferInstance, nf, inferInstance, B, k, τ', w a, t', inj', key.mono fun γ h σ e => by
    rw [hτ' σ γ e, LinearMap.toMatrix'_toLin', h]⟩

end AbelianMotives.ClassicalResults₂.Hodge
