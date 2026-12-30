import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.ShimuraTaniyamaStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.CMField
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.EndomorphismCentre
import Gln.Motives.AbelianVarieties.Weights.Examples.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Twist Filter Topology Matrix FlipField NumberField
open MainClauses.AbelianCuspForms (GaloisGroup Rep Pair Constituent)

variable {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ}

theorem HasSlopes.unique [ShtukaTheory.Chebotarev] {j : Qbar →+* PadicAlgCl ℓ} {β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)}
    {r r' : GalQ → ℤ} (h : HasSlopes j β r) (h' : HasSlopes j β r') : r = r' := by
  obtain ⟨_, -, p₀, h⟩ := h
  obtain ⟨_, -, p₁, h'⟩ := h'
  obtain ⟨σ, ⟨p, v, hv, le, F⟩, h, h'⟩ := ((frequently_frob (max p₀ p₁)).and_eventually (h.and h')).exists
  obtain ⟨a, -, ja, h⟩ := h p v hv ((le_max_left _ _).trans le) F
  obtain ⟨b, -, jb, h'⟩ := h' p v hv ((le_max_right _ _).trans le) F
  obtain rfl : a = b := j.injective (ja.trans jb.symm)
  have one : (1 : ℝ) < p := by exact_mod_cast hv.prime.one_lt
  funext c
  exact neg_injective (zpow_right_injective₀ (zero_lt_one.trans one) one.ne' ((h c).symm.trans (h' c)))

section
variable {K : Type} [Field K] [NumberField K] [Algebra K Qbar] (ι : AlgebraicClosure K ≃ₐ[K] Qbar)

theorem eventually_lift {U : Set (GaloisGroup K)} (hU : U ∈ 𝓝 (1 : GaloisGroup K)) :
    ∀ᶠ γ : GalQ in 𝓝 1, ∃ σ ∈ U, ∀ x, ι (σ x) = γ (ι x) := by
  obtain ⟨M, _, hM⟩ := (krullTopology_mem_nhds_one_iff K _ _).1 hU
  have : NumberField M := NumberField.of_module_finite K M
  filter_upwards [eventually_fix ((ι : AlgebraicClosure K →+* Qbar).comp (algebraMap M (AlgebraicClosure K)))] with γ h
  have h' (x : AlgebraicClosure K) (hx : x ∈ M) : ι.symm (γ (ι x)) = x := by
    rw [show γ (ι x) = ι x from h ⟨x, hx⟩, AlgEquiv.symm_apply_apply]
  refine ⟨AlgEquiv.ofRingEquiv (f := (ι.toRingEquiv.trans γ.toRingEquiv).trans ι.symm.toRingEquiv)
    fun x => h' _ (M.algebraMap_mem x), hM ((IntermediateField.mem_fixingSubgroup_iff _ _).2 h'), fun x => ?_⟩
  exact ι.apply_symm_apply _

variable {ι} {t : Rep K ℓ m} {β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)}

theorem Reads.irreducible [NeZero m] (h : Reads ι t β) (s : Spans β) (U : OpenSubgroup (GaloisGroup K)) :
    MainClauses.AbelianCuspForms.Irreducible fun σ : U => t σ := by
  refine ⟨NeZero.pos m, fun V hV => ?_⟩
  have all (A : Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) (x) (hx : x ∈ V) : A *ᵥ x ∈ V := by
    have hA : A ∈ Submodule.span (PadicAlgCl ℓ) (β '' _) :=
      s _ (h.and (eventually_lift ι (U.isOpen.mem_nhds U.one_mem))) ▸ Submodule.mem_top
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨γ, ⟨e, σ, hσ, k⟩, rfl⟩ := hA
      rw [e σ k]
      exact hV ⟨σ, hσ⟩ x hx
    | zero => simp
    | add A B _ _ a b => rw [add_mulVec]; exact V.add_mem a b
    | smul c A _ a => rw [smul_mulVec]; exact V.smul_mem c a
  refine or_iff_not_imp_left.2 fun ne => eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff V).1 ne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (PadicAlgCl ℓ) x0
  have := all (LinearMap.toMatrix' (f.smulRight y)) x hx
  rwa [LinearMap.toMatrix'_mulVec, LinearMap.smulRight_apply, hf, one_smul] at this

theorem Reads.inVariety (u : U1b ℓ) (h : Reads ι t β) {A : MainClauses.AbelianCuspForms.AbelianVariety K} {lam : A.Centre → PadicAlgCl ℓ}
    {d : ℕ} (c : Constituent A lam d t) : InVariety β := by
  obtain ⟨hd, -, T, j, inj, eqv, -⟩ := c
  obtain ⟨S, -⟩ := (MainClauses.AbelianCuspForms.coordinates K ℓ A).1 T
  let τ : Representation ℚ_[ℓ] Gal(Qbar/K) (Fin T.N → ℚ_[ℓ]) :=
    (MainClauses.AbelianCuspForms.toRep T.ρ).comp ι.autCongr.symm.toMonoidHom
  have hτ (σ) : τ (ι.autCongr σ) = MainClauses.AbelianCuspForms.toRep T.ρ σ :=
    congrArg (MainClauses.AbelianCuspForms.toRep T.ρ) (ι.autCongr.symm_apply_apply σ)
  let g : (Fin m → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin T.N → PadicAlgCl ℓ) := j ∘ₗ LinearMap.pi fun _ => LinearMap.id
  have hg (x) : LinearMap.toMatrix' g *ᵥ x = j fun _ => x := LinearMap.toMatrix'_mulVec g x
  refine ⟨K, ‹_›, ‹_›, ‹_›, MainClauses.AbelianCuspForms.Bridge.toAbelianVarietyModel A, T.N, τ, LinearMap.toMatrix' g,
    u K _ _ ι _ _ _ τ hτ (MainClauses.AbelianCuspForms.Bridge.tateModuleToModel S), fun x y e => ?_, h.mono fun γ h σ' k => ?_⟩
  · rw [hg, hg] at e
    exact congrFun (inj e) ⟨0, hd⟩
  · obtain ⟨σ, rfl⟩ := ι.autCongr.surjective σ'
    have e : LinearMap.toMatrix' (MainClauses.AbelianCuspForms.toRep T.ρ σ) = (T.ρ σ).val := LinearMap.toMatrix'_toLin' _
    rw [hτ, e, h σ fun x => by rw [← k]; simp [AlgEquiv.autCongr_apply]]
    refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg, hg, ← eqv]

end

theorem lieDim_cancel {K : Type} [Field K] {P : Pair K ℂ} {τ : K →+* ℂ} {d a b : ℕ} (hd : 0 < d)
    (h : P.LieDim τ (d * a)) (h' : P.LieDim τ (d * b)) : a = b :=
  Nat.eq_of_mul_eq_mul_left hd
    (le_antisymm (MainClauses.AbelianCuspForms.LieAlgebraEigenspaces.lieDim_le h h') (MainClauses.AbelianCuspForms.LieAlgebraEigenspaces.lieDim_le h' h))

theorem halfTwist_slopes_of_halfTwist [ShtukaTheory.Chebotarev] (u1 : U1b ℓ) (ua : U5a ℓ) (ub : U5b ℓ) : U9 ℓ (HalfTwist ℓ) := by
  intro pub half m _ j β r k hβ sp hr odd bd
  obtain ⟨κ⟩ := Weights.Examples.exists_j ℓ
  obtain ⟨K, _, _, _, ι, P, ψ, d, t, hψ, con, rd⟩ := ub pub m κ β hβ sp
  obtain ⟨r₀, s₀, lie⟩ := ua pub K ι κ j P ψ m d t β hψ con rd
  obtain rfl := hr.unique s₀
  obtain ⟨_, hE⟩ := centre_of pub K P
  obtain ⟨F, _, _, lam, le, hlam, fac⟩ := exists_cm (κ.comp j) P.E hE k odd.1 odd.2
  choose c hc using exists_gal (κ.comp j) lam
  have seam {E : Subfield ℂ} (le : E ≤ F) (g : GalQ) (φ : F →+* ℂ) (h : ∀ x, φ x = κ.comp j (g (lam x))) (a : Qbar)
      (x : E) (e : κ (j a) = x) : φ.comp (Subfield.inclusion le) x = κ (j (g a)) := by
    obtain rfl : a = lam (Subfield.inclusion le x) := (κ.comp j).injective (e.trans (hlam (Subfield.inclusion le x)).symm)
    exact h _
  let e : AlgebraicClosure K →+* ℂ := (κ.comp j).comp (ι : AlgebraicClosure K →+* Qbar)
  have he : e.comp (algebraMap K (AlgebraicClosure K)) = (κ.comp j).comp (algebraMap K Qbar) :=
    RingHom.ext fun x => congrArg (κ.comp j) (ι.commutes x)
  obtain ⟨K', _, ι', P', le', ψ', d', t', χ, hψ', con', tw, lie'⟩ := half K e P κ ψ m d t F le (fun φ => k (c φ))
    (fun φ => r₀ (c φ)) (fun φ => ((r₀ (c φ) : ℤ) + m * k (c φ)).toNat) hψ con (rd.irreducible sp)
    (fun φ => by
      obtain ⟨s, hs⟩ := exists_conj ((κ.comp j).comp (c φ : Qbar →+* Qbar))
      rw [← odd.2 _ s (c φ) hs]
      refine fac _ _ fun x => (κ.comp j).injective ?_
      rw [← hc, ComplexEmbedding.conjugate_coe_eq, hc φ]
      exact (hs _).symm)
    (fun φ => ⟨he ▸ lie (c φ) _ (seam le (c φ) φ (hc φ)), Int.toNat_of_nonneg (bd _).1, Int.toNat_le.2 (bd _).2⟩)
  let _ : Algebra K' Qbar := ((ι : AlgebraicClosure K →+* Qbar).comp (algebraMap K' (AlgebraicClosure K))).toAlgebra
  let ι₂ : AlgebraicClosure K' ≃ₐ[K'] Qbar :=
    AlgEquiv.ofRingEquiv (f := ι'.symm.toRingEquiv.trans ι.toRingEquiv) fun x => congrArg ι (ι'.symm.commutes x)
  have h₂ (x) : ι₂ (ι' x) = ι x := congrArg ι (ι'.symm_apply_apply x)
  classical
  let ϑ : GalQ → PadicAlgCl ℓ := fun γ =>
    if h : ∃ σ' : GaloisGroup K', ∀ x, ι₂ (σ' x) = γ (ι₂ x) then χ h.choose else 1
  have rd' : Reads ι₂ t' fun γ => ϑ γ • β γ := by
    filter_upwards [rd, eventually_lift ι univ_mem] with γ h ⟨σ, _, hσ⟩ σ' hσ'
    have ex : ∃ σ' : GaloisGroup K', ∀ x, ι₂ (σ' x) = γ (ι₂ x) := ⟨σ', hσ'⟩
    have eq : ex.choose = σ' := AlgEquiv.ext fun x => ι₂.injective ((ex.choose_spec x).trans (hσ' x).symm)
    have hϑ : ϑ γ = χ σ' := (dite_eq_left ex).trans (congrArg χ eq)
    rw [hϑ, h σ hσ, tw σ' σ fun x => ι₂.injective (by rw [hσ', h₂, h₂, hσ])]
  obtain ⟨r₁, s₁, lie₁⟩ := ua pub K' ι₂ κ j P' ψ' m d' t' _ hψ' con' rd'
  refine ⟨ϑ, rd'.inVariety u1 con', ?_⟩
  have eq : (fun g => (r₁ g : ℤ)) = fun g => (r₀ g : ℤ) + m * k g := by
    funext g
    let φ : F →+* ℂ := ((κ.comp j).comp (g : Qbar →+* Qbar)).comp lam
    have a : r₁ g = _ := lieDim_cancel con'.1 (lie₁ g _ (seam le' g φ fun _ => rfl)) (lie' φ)
    have b : r₀ (c φ) = r₀ g :=
      lieDim_cancel con.1 (lie (c φ) _ (seam le (c φ) φ (hc φ))) (lie g _ (seam le g φ fun _ => rfl))
    have f : k (c φ) = k g := fac _ _ fun x => (κ.comp j).injective (hc φ x).symm
    rw [a, b, f]
    exact Int.toNat_of_nonneg (bd g).1
  exact eq ▸ s₁

end AbelianMotives.ClassicalResults₂.Hodge
