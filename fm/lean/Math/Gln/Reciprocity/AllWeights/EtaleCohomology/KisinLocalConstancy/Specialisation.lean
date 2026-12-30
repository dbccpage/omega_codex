import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.RankOneValuations
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.ChevalleyExtension

noncomputable section

open Function

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] (𝓕 : Family ℓ A)
  {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]


namespace Special

theorem map_congr {B B' : Type} [CommRing B] [CommRing B'] {a : A →+* B} {a' : A →+* B'} {j j' : B →+* B'} (e : j = j')
    (h : j.comp a = a') (h' : j'.comp a = a') : 𝓕.map j h = 𝓕.map j' h' := by
  subst e
  rfl

theorem map_map {B B' B'' : Type} [CommRing B] [CommRing B'] [CommRing B''] {a : A →+* B} {a' : A →+* B'} {a'' : A →+* B''}
    {j : B →+* B'} {j' : B' →+* B''} {i : B →+* B''} (e : j'.comp j = i) (h : j.comp a = a') (h' : j'.comp a' = a'')
    (h'' : i.comp a = a'') (t : 𝓕.T a) : 𝓕.map j' h' (𝓕.map j h t) = 𝓕.map i h'' t := by
  subst e
  rw [𝓕.map_comp h h' h'']
  rfl

theorem map_square {B B₁ B₂ C : Type} [CommRing B] [CommRing B₁] [CommRing B₂] [CommRing C]
    {a : A →+* B} {a₁ : A →+* B₁} {a₂ : A →+* B₂} {c : A →+* C}
    {i₁ : B →+* B₁} {j₁ : B₁ →+* C} {i₂ : B →+* B₂} {j₂ : B₂ →+* C} (e : j₁.comp i₁ = j₂.comp i₂)
    (h₁ : i₁.comp a = a₁) (g₁ : j₁.comp a₁ = c) (h₂ : i₂.comp a = a₂) (g₂ : j₂.comp a₂ = c) (t : 𝓕.T a) :
    𝓕.map j₁ g₁ (𝓕.map i₁ h₁ t) = 𝓕.map j₂ g₂ (𝓕.map i₂ h₂ t) := by
  have h : (j₂.comp i₂).comp a = c := by rw [RingHom.comp_assoc, h₂, g₂]
  rw [map_map 𝓕 e h₁ g₁ h, map_map 𝓕 rfl h₂ g₂ h]

theorem bijective_of_inverse {B B' : Type} [CommRing B] [CommRing B'] {a : A →+* B} {a' : A →+* B'} {j : B →+* B'} {i : B' →+* B}
    (ij : i.comp j = RingHom.id B) (ji : j.comp i = RingHom.id B') (h : j.comp a = a') : Bijective (𝓕.map j h) := by
  have h' : i.comp a' = a := by rw [← h, ← RingHom.comp_assoc, ij, RingHom.id_comp]
  refine bijective_iff_has_inverse.2 ⟨𝓕.map i h', fun t => ?_, fun t => ?_⟩
  · rw [map_map 𝓕 ij h h' (RingHom.id_comp a), 𝓕.map_id]
    rfl
  · rw [map_map 𝓕 ji h' h (RingHom.id_comp a'), 𝓕.map_id]
    rfl

end Special

theorem Family.exists_specialisation (one : OneVariable k Ω) {O : ValuationSubring Ω} (const : ∀ x, algebraMap k Ω x ∈ O) (ne : O ≠ ⊤)
    {a : A →+* Ω} (mem : ∀ x, a x ∈ O) : ∃ (b : A →+* k) (e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T b), ∀ (γ : Ω ≃+* Ω) (γ₀ : k →+* k),
      (∀ x, γ (algebraMap k Ω x) = algebraMap k Ω (γ₀ x)) → (∀ x, γ x ∈ O ↔ x ∈ O) → 𝓕.Matches e (γ : Ω →+* Ω) γ₀ := by
  have rk : IsRankOne O := one.isRankOne const ne
  let aO : A →+* O := a.codRestrict O mem
  let c : k →+* O := (algebraMap k Ω).codRestrict O const
  let r : k →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp c
  have rb : Bijective r := by
    refine ⟨r.injective, fun z => ?_⟩
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨y, hy⟩ := one.exists_residue const ne x.2
    refine ⟨y, ?_⟩
    have hm : x - c y ∈ IsLocalRing.maximalIdeal O := (O.valuation_lt_one_iff (x - c y)).2 hy
    have h0 := (IsLocalRing.residue_eq_zero_iff _).2 hm
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  let ρ : k ≃+* IsLocalRing.ResidueField O := RingEquiv.ofBijective r rb
  let s : IsLocalRing.ResidueField O →+* k := ρ.symm.toRingHom
  have rs : r.comp s = RingHom.id _ := RingHom.ext fun z => ρ.apply_symm_apply z
  have sr : s.comp r = RingHom.id _ := RingHom.ext fun z => ρ.symm_apply_apply z
  let π : O →+* k := s.comp (IsLocalRing.residue O)
  have ha : (algebraMap O Ω).comp aO = a := RingHom.ext fun _ => rfl
  have hπ : Bijective (𝓕.map π (rfl : π.comp aO = π.comp aO)) := by
    have h1 : (IsLocalRing.residue O).comp aO = (IsLocalRing.residue O).comp aO := rfl
    have h2 : s.comp ((IsLocalRing.residue O).comp aO) = π.comp aO := rfl
    have h3 := 𝓕.map_comp h1 h2 (rfl : π.comp aO = π.comp aO)
    have h4 := (Special.bijective_of_inverse 𝓕 rs sr h2).comp (𝓕.special rk h1)
    rw [← LinearMap.coe_comp, ← h3] at h4
    exact h4
  let g := LinearEquiv.ofBijective _ (𝓕.generic rk ha)
  refine ⟨π.comp aO, g.symm.trans (LinearEquiv.ofBijective _ hπ), fun γ γ₀ hk hO h => ?_⟩
  let γO : O →+* O := ((γ : Ω →+* Ω).comp (algebraMap O Ω)).codRestrict O fun x => (hO x).2 x.2
  have γb : Bijective γO := by
    refine ⟨fun x y hxy => Subtype.ext (γ.injective (congrArg Subtype.val hxy)), fun y => ?_⟩
    refine ⟨⟨γ.symm y, (hO _).1 (by rw [γ.apply_symm_apply]; exact y.2)⟩, Subtype.ext (γ.apply_symm_apply y)⟩
  have hγa : γO.comp aO = aO := RingHom.ext fun x => Subtype.ext (RingHom.congr_fun h x)
  have sq1 : (γ : Ω →+* Ω).comp (algebraMap O Ω) = (algebraMap O Ω).comp γO := RingHom.ext fun _ => rfl
  have πc : ∀ y, π (c y) = y := fun y => RingHom.congr_fun sr y
  have sq2 : π.comp γO = γ₀.comp π := by
    refine RingHom.ext fun x => ?_
    have hm : x - c (π x) ∈ IsLocalRing.maximalIdeal O := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact (RingHom.congr_fun rs (IsLocalRing.residue O x)).symm
    have hm' : γO (x - c (π x)) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm ⊢
      intro hu
      apply hm
      have hv := hu.map (RingEquiv.ofBijective γO γb).symm
      have hw := (RingEquiv.ofBijective γO γb).symm_apply_apply (x - c (π x))
      exact hw ▸ hv
    have h0 : π (γO (x - c (π x))) = 0 := by
      change s (IsLocalRing.residue O _) = 0
      rw [(IsLocalRing.residue_eq_zero_iff _).2 hm', map_zero]
    have hc : γO (c (π x)) = c (γ₀ (π x)) := Subtype.ext (hk (π x))
    rw [map_sub, map_sub, hc, πc, sub_eq_zero] at h0
    exact h0
  have h₀ : γ₀.comp (π.comp aO) = π.comp aO := by
    rw [← RingHom.comp_assoc, ← sq2, RingHom.comp_assoc, hγa]
  refine ⟨h₀, fun t => ?_⟩
  obtain ⟨u, rfl⟩ := g.surjective t
  have h1 : 𝓕.map (γ : Ω →+* Ω) h (g u) = g (𝓕.map γO hγa u) := Special.map_square 𝓕 sq1 ha h hγa ha u
  rw [h1, LinearEquiv.trans_apply, LinearEquiv.trans_apply, g.symm_apply_apply, g.symm_apply_apply]
  exact Special.map_square 𝓕 sq2 hγa rfl rfl h₀ u

theorem Family.exists_of_trivial (one : OneVariable k Ω) {M : IntermediateField k Ω} [Algebra.IsAlgebraic M Ω] {V : ValuationSubring M}
    (const : ∀ x, algebraMap k M x ∈ V) (ne : V ≠ ⊤) {a : A →+* Ω} (mem : ∀ x, ∃ y ∈ V, (y : Ω) = a x)
    (trivial : ∀ (η : Gal(Ω/M)) (h : (η : Ω →+* Ω).comp a = a), 𝓕.map (η : Ω →+* Ω) h = LinearMap.id) :
    ∃ (b : A →+* k) (e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T b), ∀ (γ : Ω ≃+* Ω) (γ₀ : k →+* k),
      (∀ x, γ (algebraMap k Ω x) = algebraMap k Ω (γ₀ x)) → (∀ x, γ x ∈ M ↔ x ∈ M) →
      (∀ x y : M, (y : Ω) = γ x → (y ∈ V ↔ x ∈ V)) → 𝓕.Matches e (γ : Ω →+* Ω) γ₀ := by
  haveI : CharZero M := algebraRat.charZero M
  haveI : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois M Ω := inferInstance
  obtain ⟨O, hO⟩ := exists_valuationSubring_over Ω V
  have hV : ∀ y : M, y ∈ V ↔ (y : Ω) ∈ O := fun y => by
    rw [← hO]
    rfl
  have const' : ∀ x, algebraMap k Ω x ∈ O := fun x => (hV _).1 (const x)
  have ne' : O ≠ ⊤ := by
    rintro rfl
    exact ne (eq_top_iff.2 fun y _ => (hV y).2 (ValuationSubring.mem_top _))
  have mem' : ∀ x, a x ∈ O := fun x => by
    obtain ⟨y, hy, e⟩ := mem x
    exact e ▸ (hV y).1 hy
  obtain ⟨b, e, he⟩ := 𝓕.exists_specialisation one const' ne' mem'
  refine ⟨b, e, fun γ γ₀ hk hM hγ h => ?_⟩
  have same : O.comap (algebraMap M Ω) = (O.comap (γ.symm : Ω →+* Ω)).comap (algebraMap M Ω) := by
    ext y
    have hx : γ.symm y ∈ M := (hM _).1 (by rw [γ.apply_symm_apply]; exact y.2)
    exact (hV y).symm.trans ((hγ ⟨γ.symm y, hx⟩ y (γ.apply_symm_apply y).symm).trans (hV _))
  obtain ⟨η, hη⟩ := exists_conj_valuationSubring same
  have ηM : ∀ y : M, η (y : Ω) = y := fun y => η.commutes y
  have ηa : (η : Ω →+* Ω).comp a = a := RingHom.ext fun x => by
    obtain ⟨y, -, ey⟩ := mem x
    change η (a x) = a x
    rw [← ey, ηM]
  have ec : (η : Ω →+* Ω).comp (γ : Ω →+* Ω) = (γ.trans η.toRingEquiv : Ω →+* Ω) := RingHom.ext fun _ => rfl
  have h' : (γ.trans η.toRingEquiv : Ω →+* Ω).comp a = a := by rw [← ec, RingHom.comp_assoc, h, ηa]
  obtain ⟨h₀, ht⟩ := he (γ.trans η.toRingEquiv) γ₀ (fun x => by
    change η (γ (algebraMap k Ω x)) = _
    rw [hk]
    exact ηM (algebraMap k M (γ₀ x))) (fun x => by
    refine (hη (γ x)).trans ?_
    change γ.symm (γ x) ∈ O ↔ _
    rw [γ.symm_apply_apply]) h'
  refine ⟨h₀, fun t => ?_⟩
  rw [← ht t, ← Special.map_map 𝓕 ec h ηa h' t, trivial η ηa]
  rfl

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
