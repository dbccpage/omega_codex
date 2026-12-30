import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
section
open ArithmeticGroupCohomology.Top (Nice Cpc sat StarHull)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.GeometricDatumPullback
variable {Γ Γ' Y Y' S S' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [MulAction Γ S]
  [MulAction Γ' S'] {𝒮 : InvariantDownwardFamily Γ Y} {𝒮' : InvariantDownwardFamily Γ' Y'} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) (φ : Γ' →* Γ) (ψ : Y' → Y) (j : S' → S)

theorem nice_pullback_of_injective [MulAction Γ' X.D] (hact : ∀ (δ : Γ') (x : X.D), δ • x = φ δ • x) (hφ : Function.Injective φ)
    (hj : ∀ γ σ, j (γ • σ) = φ γ • j σ) (hc : Countable S') : Nice S' X.D Γ' n := by
  have N := X.nice
  have := N.cts
  refine ⟨⟨fun δ => ?_⟩, N.cell, ?_, hc, ?_, ?_⟩
  · have : (fun x : X.D => δ • x) = fun x => φ δ • x := funext (hact δ)
    rw [this]; exact continuous_const_smul _
  · intro m hm δ
    obtain ⟨h, hh, hx⟩ := N.ori m hm (φ δ)
    exact ⟨h, hh, fun x => (hx x).trans (hact δ x).symm⟩
  · intro C hC σ σ'
    refine ((N.prop C hC (j σ) (j σ')).preimage hφ.injOn).subset ?_
    rintro δ ⟨⟨x, hx, hδx⟩, hδ⟩
    refine ⟨⟨x, hx, ?_⟩, ?_⟩
    · rw [← hact]; exact hδx
    · rw [← hj, hδ]
  · intro δ σ x h1 h2
    apply hφ
    rw [map_one]
    refine N.free (φ δ) (j σ) x ?_ ?_
    · rw [← hj, h1]
    · rw [← hact, h2]

def pullbackDatumCore (F : S → Set (Γ × S')) (C : Set (S × X.D)) : Set (S' × X.D) :=
  {p | ∃ σ c γ, (σ, c) ∈ C ∧ (γ, p.1) ∈ F σ ∧ p.2 = γ • c}

theorem cpc_coreP (F : S → Set (Γ × S')) (hF : ∀ σ, (F σ).Finite) (C : Set (S × X.D)) (hC : Cpc C) :
    Cpc (pullbackDatumCore X F C) := by
  have := X.nice.cts
  constructor
  · refine (hC.1.biUnion fun σ _ => (hF σ).image Prod.snd).subset ?_
    rintro _ ⟨p, ⟨σ, c, γ, hc, hγ, -⟩, rfl⟩
    exact Set.mem_biUnion (x := σ) ⟨(σ, c), hc, rfl⟩ ⟨(γ, p.1), hγ, rfl⟩
  · intro σ'
    have : {x | (σ', x) ∈ pullbackDatumCore X F C} =
        ⋃ σ ∈ Prod.fst '' C, ⋃ q ∈ {q ∈ F σ | q.2 = σ'}, (q.1 • ·) '' {c | (σ, c) ∈ C} := by
      ext x
      constructor
      · rintro ⟨σ, c, γ, hc, hγ, rfl⟩
        exact Set.mem_biUnion (x := σ) ⟨(σ, c), hc, rfl⟩ (Set.mem_biUnion (x := (γ, σ')) ⟨hγ, rfl⟩ ⟨c, hc, rfl⟩)
      · intro h
        obtain ⟨σ, -, h⟩ := Set.mem_iUnion₂.1 h
        obtain ⟨q, ⟨hq, hq2⟩, c, hc, rfl⟩ := Set.mem_iUnion₂.1 h
        refine ⟨σ, c, q.1, hc, ?_, rfl⟩
        rw [← hq2]; exact hq
    rw [this]
    refine hC.1.isCompact_biUnion fun σ _ => ((hF σ).subset fun q hq => hq.1).isCompact_biUnion fun q _ => ?_
    exact (hC.2 σ).image (continuous_const_smul q.1)

open Classical in
def pullbackGeometricDatum [MulAction Γ' X.D] (hact : ∀ (δ : Γ') (x : X.D), δ • x = φ δ • x) (hφ : Function.Injective φ)
    (hψ : Function.Bijective ψ) (hψe : ∀ γ y, ψ (γ • y) = φ γ • ψ y) (hj : ∀ γ σ, j (γ • σ) = φ γ • j σ)
    (hS : ∀ A, 𝒮'.mem A ↔ 𝒮.mem (ψ '' A)) (hc : Countable S') (F : S → Set (Γ × S')) (hF : ∀ σ, (F σ).Finite)
    (hFm : ∀ σ γ σ', j σ' = γ • σ → ∃ δ : Γ', (φ δ * γ, δ • σ') ∈ F σ) : HoroballGeometricDatum S' 𝒮' n where
  D := X.D
  nice := nice_pullback_of_injective X φ j hact hφ hj hc
  ne := X.ne.map fun y => (hψ.2 y).choose
  ht ℓ σ x := X.ht (ψ ℓ) (j σ) x
  pos ℓ σ x := X.pos _ _ _
  cont ℓ σ := X.cont _ _
  inv δ ℓ σ x := by
    show X.ht (ψ (δ • ℓ)) (j (δ • σ)) (δ • x) = X.ht (ψ ℓ) (j σ) x
    rw [hψe, hj, hact]; exact X.inv _ _ _ _
  locallyFiniteHeight σ C hC := Set.Finite.preimage (f := ψ) hψ.1.injOn (X.locallyFiniteHeight (j σ) C hC)
  small σ x := (hS _).2 (by
    have := Set.image_preimage_eq {ℓ | X.ht ℓ (j σ) x < 1} hψ.2
    rw [Set.preimage_ofPred_eq] at this
    rw [this]; exact X.small _ _)
  meet σ ε hε A hA := by
    obtain ⟨x, hx⟩ := X.meet (j σ) ε hε (A.image ψ) (by rw [Finset.coe_image]; exact (hS _).1 hA)
    exact ⟨x, fun ℓ hℓ => hx _ (Finset.mem_image_of_mem ψ hℓ)⟩
  conv σ ε hε A hA hm C hC hCs := by
    have he : {x | ∀ ℓ ∈ A, X.ht (ψ ℓ) (j σ) x < ε} = {x | ∀ ℓ ∈ A.image ψ, X.ht ℓ (j σ) x < ε} := by
      ext x; simp only [Set.mem_ofPred_eq, Finset.forall_mem_image]
    change C ⊆ {x | ∀ ℓ ∈ A, X.ht (ψ ℓ) (j σ) x < ε} at hCs
    change StarHull {x | ∀ ℓ ∈ A, X.ht (ψ ℓ) (j σ) x < ε} C
    rw [he] at hCs ⊢
    exact X.conv (j σ) ε hε (A.image ψ) (hA.image ψ) (by rw [Finset.coe_image]; exact (hS _).1 hm) C hC hCs
  core ε hε := by
    obtain ⟨C, hC, hCm⟩ := X.core ε hε
    refine ⟨pullbackDatumCore X F C, cpc_coreP X F hF C hC, fun σ' x hx => ?_⟩
    obtain ⟨γ, hγ⟩ := hCm (j σ') x (fun ℓ => by obtain ⟨ℓ', rfl⟩ := hψ.2 ℓ; exact hx ℓ')
    obtain ⟨δ, hδ⟩ := hFm (γ • j σ') γ⁻¹ σ' (by rw [inv_smul_smul])
    exact ⟨δ, γ • j σ', γ • x, φ δ * γ⁻¹, hγ, hδ, show δ • x = _ by rw [hact, mul_smul, inv_smul_smul]⟩

theorem geometricDatum_pullback : GeometricDatumPullback₂ := by
  intro Γ Γ' Y Y' S S' _ _ _ _ _ _ 𝒮 𝒮' n X φ ψ j hφ hψ hψe hj hS hc hF
  choose F hF hFm using hF
  let _ : MulAction Γ' X.D := MulAction.compHom X.D φ
  exact ⟨pullbackGeometricDatum X φ ψ j (fun _ _ => rfl) hφ hψ hψe hj hS hc F hF hFm, Equiv.refl _, fun _ _ _ => rfl⟩

end IntegralDuality.GeometricDatumPullback
end
end
section
open ArithmeticGroupCohomology.Top (Cos)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.PullbackFinitenessTransfer
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K Kp : Subgroup 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢}
  (hP : SPartProjection ι K Kp Γ' e)
include hP

theorem e_f (g : 𝒢) : e ((e g)⁻¹ * g) = 1 := by rw [map_mul, map_inv, hP.idem, inv_mul_cancel]

theorem comm_f (g h : 𝒢) : e g * ((e h)⁻¹ * h) = ((e h)⁻¹ * h) * e g := hP.comm g _ (e_f hP h)

def fS : 𝒢 →* 𝒢 where
  toFun g := (e g)⁻¹ * g
  map_one' := by simp
  map_mul' g h := by
    have c := comm_f hP h⁻¹ g
    rw [map_inv] at c
    show (e (g * h))⁻¹ * (g * h) = (e g)⁻¹ * g * ((e h)⁻¹ * h)
    rw [map_mul, mul_inv_rev]
    calc (e h)⁻¹ * (e g)⁻¹ * (g * h) = ((e h)⁻¹ * ((e g)⁻¹ * g)) * h := by group
      _ = ((e g)⁻¹ * g) * (e h)⁻¹ * h := by rw [c]
      _ = _ := by group

theorem fS_apply (g : 𝒢) : fS hP g = (e g)⁻¹ * g := rfl

theorem e_fS (g : 𝒢) : e (fS hP g) = 1 := e_f hP g

theorem comm_fS (g h : 𝒢) : e g * fS hP h = fS hP h * e g := comm_f hP g h

theorem fS_eq' (g : 𝒢) : fS hP g = g * (e g)⁻¹ := by
  have c := comm_f hP g g
  rw [mul_inv_cancel_left] at c
  rw [fS_apply, eq_mul_inv_iff_mul_eq]; exact c.symm

def jQ : 𝒢 ⧸ Kp → 𝒢 ⧸ K := Quotient.map' (fS hP) fun a b h =>
  QuotientGroup.leftRel_apply.2 (by
    rw [← map_inv, ← map_mul]; exact (hP.memP _).1 (QuotientGroup.leftRel_apply.1 h))

def jS : Cos (ι.comp Γ'.subtype) Kp → Cos ι K := jQ hP

theorem cosetMap_mk₃ (g : 𝒢) : jS hP (QuotientGroup.mk g) = QuotientGroup.mk (fS hP g) := rfl

theorem jS_injective₂ : Function.Injective (jS hP) := by
  intro a b h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  have h' : (QuotientGroup.mk (fS hP a) : 𝒢 ⧸ K) = QuotientGroup.mk (fS hP b) := h
  rw [QuotientGroup.eq] at h'
  show (QuotientGroup.mk a : 𝒢 ⧸ Kp) = QuotientGroup.mk b
  rw [QuotientGroup.eq, hP.memP]
  show fS hP (a⁻¹ * b) ∈ K
  rw [map_mul, map_inv]; exact h'

theorem jS_smul (δ : Γ') (σ : Cos (ι.comp Γ'.subtype) Kp) :
    jS hP (δ • σ) = ((δ : Γ) • (jS hP σ : Cos ι K) : Cos ι K) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
  show (QuotientGroup.mk (fS hP (ι δ * g)) : 𝒢 ⧸ K) = QuotientGroup.mk (ι δ * fS hP g)
  have c := comm_fS hP (ι δ) g
  have hk : e (ι δ) ∈ K := (hP.memG δ).1 δ.2
  rw [QuotientGroup.eq, map_mul, fS_eq' hP (ι δ)]
  convert hk using 1
  set F := fS hP g
  calc (ι δ * (e (ι δ))⁻¹ * F)⁻¹ * (ι δ * F) = F⁻¹ * (e (ι δ) * F) := by group
    _ = e (ι δ) := by rw [c]; group

theorem mul_inv_mem_of_jS_eq_smul {σ : Cos ι K} {γ₀ γ : Γ} {σ₀ σ' : Cos (ι.comp Γ'.subtype) Kp}
    (h0 : jS hP σ₀ = γ₀ • σ) (h1 : jS hP σ' = γ • σ) : γ₀ * γ⁻¹ ∈ Γ' := by
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective σ
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective σ₀
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ'
  change (QuotientGroup.mk (fS hP g₀) : 𝒢 ⧸ K) = QuotientGroup.mk (ι γ₀ * s) at h0
  change (QuotientGroup.mk (fS hP g) : 𝒢 ⧸ K) = QuotientGroup.mk (ι γ * s) at h1
  rw [QuotientGroup.eq] at h0 h1
  have hm := hP.eK _ (K.mul_mem h0 (K.inv_mem h1))
  rw [hP.memG]
  convert hm using 1
  simp only [map_mul, map_inv, e_fS]
  group

theorem exists_finite_cosetPair_representatives (σ : Cos ι K) : ∃ F : Set (Γ × Cos (ι.comp Γ'.subtype) Kp), F.Finite ∧
    ∀ γ σ', jS hP σ' = γ • σ → ∃ δ : Γ', (Γ'.subtype δ * γ, δ • σ') ∈ F := by
  by_cases hx : ∃ p : Γ × Cos (ι.comp Γ'.subtype) Kp, jS hP p.2 = p.1 • σ
  · obtain ⟨⟨γ₀, σ₀⟩, h0⟩ := hx
    refine ⟨{(γ₀, σ₀)}, Set.finite_singleton _, fun γ σ' h1 => ⟨⟨γ₀ * γ⁻¹, mul_inv_mem_of_jS_eq_smul hP h0 h1⟩, ?_⟩⟩
    refine Prod.ext (by simp) (jS_injective₂ hP ?_)
    rw [jS_smul, h1, h0, smul_smul]
    simp
  · exact ⟨∅, Set.finite_empty, fun γ σ' h1 => (hx ⟨(γ, σ'), h1⟩).elim⟩

omit hP in
theorem pullS_main (hG : GeometricDatumPullback₂) : GeometricDatumSLevel := by
  intro Γ 𝒢 Y Y' _ _ _ ι K Kp Γ' _ e 𝒮 𝒮' n ψ hP hψ hψe hS hX
  obtain ⟨X, hX⟩ := hX
  have hc : Countable (Cos ι K) := X.nice.cnt
  obtain ⟨X', u, hu⟩ := hG Γ Γ' Y Y' (Cos ι K) (Cos (ι.comp Γ'.subtype) Kp) 𝒮 𝒮' n X Γ'.subtype ψ (jS hP)
    (fun a b h => Subtype.ext h) hψ hψe (jS_smul hP) hS (jS_injective₂ hP).countable (exists_finite_cosetPair_representatives hP)
  refine ⟨X', fun h => ?_⟩
  obtain ⟨c, hc0, hb⟩ := hX (fS hP h)
  refine ⟨c, hc0, fun ℓ g x => ?_⟩
  rw [hu, hu]
  show X.ht _ (cosMk ι K (fS hP (g * h))) _ ≤ c * X.ht _ (cosMk ι K (fS hP g)) _
  rw [map_mul]; exact hb _ _ _

end IntegralDuality.PullbackFinitenessTransfer
end
end
section
namespace IntegralDuality

theorem geometricDatum_pullback_holds : GeometricDatumPullback₂ := GeometricDatumPullback.geometricDatum_pullback

theorem pullS_of (h : GeometricDatumPullback₂) : GeometricDatumSLevel := PullbackFinitenessTransfer.pullS_main h

end IntegralDuality

end
