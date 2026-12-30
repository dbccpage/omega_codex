import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.SignTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.LocalLift
import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.GaloisFixedElement
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.EmbeddingProblemStep
open FramedDeformation.LinearPaths FramedDeformation.WeakSolutionStatements

theorem gal_realSubfield_le_of_tower (h4 : Tower) {L₁ L₂ : Fld} (h1 : Fd L₁) (h2 : Fd L₂) (hT : FieldTower₃ L₁ L₂) :
    Gal (kp L₂) ≤ Gal (kp L₁) :=
  IntermediateField.fixingSubgroup_le (h4.2.2.2.1 L₁ L₂ h1 h2 (h4.2.2.1 L₁ L₂ hT)).1

theorem isSmoothHomOn_mono {Γ : Type} [Group Γ] {H H' : Subgroup G} {f : G → Γ} (h : IsSmoothHomOn H f) (hle : H' ≤ H) :
    IsSmoothHomOn H' f :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb),
    let ⟨N, hN, hN1⟩ := h.2; ⟨N, hN, fun g hg hgN => hN1 g (hle hg) hgN⟩⟩

theorem centralStepOrderP_of_field_and_localLift (hK : PreimageFieldExists) (hC : PreimageFieldContainsRootsOfUnity) (hO : PreimageFieldNoRealPlaceOfOdd) (hL : LiftsLocallyAfterTower) (hSF : SignFixP) : CentralStepOrderP := by
  intro h1 h2 h3 h4 p L M Γ₁ Γ₀ _ _ π σ 𝓘 P L₁ K₁ Γ' _ _ Z _ 𝓘' ψ hE hP hpg hZc hZcard hsq hcj hA hK₁ hψ hc
  obtain ⟨L₂, hA₂, hT, hloc⟩ := hL h1 h2 p L M Γ₁ Γ₀ π σ 𝓘 P L₁ K₁ Γ' (Γ' ⧸ Z) (QuotientGroup.mk' Z) ψ
    hE hA hK₁ (QuotientGroup.mk'_surjective Z) hψ
  obtain ⟨K₂, hK₂⟩ := hK h1 p L M Γ₁ Γ₀ π σ 𝓘 P L₂ hE hA₂
  have hle : Gal K₂ ≤ Gal K₁ := fun g hg => by
    have h := (hK₂.2.2 g).1 hg
    exact (hK₁.2.2 g).2 ⟨gal_realSubfield_le_of_tower h1 hA.2.1 hA₂.2.1 hT h.1, h.2⟩
  have hψ₂ : IsSmoothHomOn (Gal K₂) ψ := isSmoothHomOn_mono hψ hle
  obtain ⟨ψ₀, hS₀, hl₀⟩ := h3 p K₂ Γ' (Γ' ⧸ Z) (QuotientGroup.mk' Z) ψ hE.prime hK₂.1
    (hC h1 p L M Γ₁ Γ₀ π σ 𝓘 P L₂ K₂ hE hP hA₂ hK₂) (QuotientGroup.mk'_surjective Z)
    (hpg.to_quotient Z) (by rw [QuotientGroup.ker_mk']; exact hZc)
    (by rw [QuotientGroup.ker_mk']; exact hZcard) hψ₂ (hloc K₂ hK₂) (fun c hc' hcK => by
      obtain ⟨γ, hγ, h⟩ := hc c hc' (hle hcK)
      exact ⟨γ, by rw [QuotientGroup.mk'_apply]; exact h, hsq γ hγ⟩)
  have hl₀' : ∀ g ∈ Gal K₂, (ψ₀ g : Γ' ⧸ Z) = ψ g := fun g hg => by
    rw [← hl₀ g hg, QuotientGroup.mk'_apply]
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨z, hz1, hzu⟩ := (Nat.card_eq_two_iff' (1 : Z)).1 hZcard
    have hZ : ∀ w : Z, w = 1 ∨ w = z := fun w => by
      by_cases hw : w = 1
      · exact Or.inl hw
      · exact Or.inr (hzu w hw)
    have hzz : (z : Γ') * z = 1 := by
      have := pow_card_eq_one' (G := Z) (x := z)
      rw [hZcard, pow_two] at this
      exact congrArg Subtype.val this
    obtain ⟨ψ', hS', h01, hc'⟩ := hSF h4 K₂ Γ' z ψ₀ 𝓘' hK₂.1 hzz (hZc z.2) hS₀ hcj
      (fun c hc' hcK => by
        obtain ⟨γ, hγ, h⟩ := hc c hc' (hle hcK)
        rw [← hl₀' c hcK, QuotientGroup.eq] at h
        rcases hZ ⟨_, h⟩ with h5 | h5
        · left
          have h6 := congrArg Subtype.val h5
          simp only [OneMemClass.coe_one] at h6
          rw [← mul_inv_cancel_left γ (ψ₀ c), h6, mul_one]; exact hγ
        · right
          have h6 := congrArg Subtype.val h5
          simp only at h6
          have : ψ₀ c = γ * z := by rw [← h6, mul_inv_cancel_left]
          rw [this, mul_assoc, hzz, mul_one]; exact hγ)
    refine ⟨L₂, K₂, ψ', hA₂, hT, hK₂, hle, hS', fun g hg => ?_, hc'⟩
    rcases h01 g hg with h | h
    · rw [h, hl₀' g hg]
    · rw [h, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (z : Γ')).2 z.2, mul_one, hl₀' g hg]
  · refine ⟨L₂, K₂, ψ₀, hA₂, hT, hK₂, hle, hS₀, hl₀', fun c hc' hcK => ?_⟩
    exact absurd hcK (hO h1 p L M Γ₁ Γ₀ π σ 𝓘 P L₂ K₂ hE hP hp2 hA₂ hK₂ c hc')

end FramedDeformation.EmbeddingProblemStep
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.EmbeddingProblemInduction
open FramedDeformation.LinearPaths FramedDeformation.WeakSolutionStatements

theorem exists_mem_center_orderOf_eq_prime {p : ℕ} [hp : Fact p.Prime] {Γ' : Type} [Group Γ'] [Finite Γ'] (hpg : IsPGroup p Γ')
    (W : Subgroup Γ') [W.Normal] (hW : W ≠ ⊥) :
    ∃ z ∈ W, z ∈ Subgroup.center Γ' ∧ orderOf z = p := by
  have hWp : IsPGroup p W := hpg.to_subgroup W
  have : Nontrivial W := (Subgroup.nontrivial_iff_ne_bot W).2 hW
  obtain ⟨k, hk0, hk⟩ := hWp.nontrivial_iff_card.1 inferInstance
  have hdvd : p ∣ Nat.card W := hk ▸ dvd_pow_self _ (ne_of_gt hk0)
  obtain ⟨b, hb, hb1⟩ := (hpg.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    W hdvd (a := 1) (fun g => smul_one g)
  have hbc : (b : Γ') ∈ Subgroup.center Γ' := by
    rw [Subgroup.mem_center_iff]; intro g
    have h := congrArg Subtype.val (hb (ConjAct.toConjAct g))
    rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul] at h
    calc g * b = g * b * g⁻¹ * g := by group
      _ = b * g := by rw [h]
  let C := W ⊓ Subgroup.center Γ'
  have hCp : IsPGroup p C := hpg.to_subgroup C
  have hCnt : Nontrivial C :=
    ⟨⟨⟨b, b.2, hbc⟩, 1, fun h => hb1 (Subtype.ext (congrArg Subtype.val h).symm)⟩⟩
  obtain ⟨j, hj0, hj⟩ := hCp.nontrivial_iff_card.1 hCnt
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) p (hj ▸ dvd_pow_self _ (ne_of_gt hj0))
  exact ⟨x, x.2.1, x.2.2, by rw [Subgroup.orderOf_coe]; exact hx⟩

theorem ind_of (hS : CentralStepOrderP) : PGroupKernelInduction := by
  intro h1 h2 h3 h4 p L M Γ₁ Γ₀ _ _ π σ 𝓘 P
  suffices H : ∀ (n : ℕ) (L₁ K₁ : Fld) (Γ' Γ : Type) [Group Γ'] [Group Γ] [Finite Γ'] (π' : Γ' →* Γ)
      (𝓘' : Set Γ') (ψ : G → Γ), Nat.card Γ' = n → Emb p L M π σ 𝓘 → IsPGroup p P → IsPGroup p Γ' →
      Function.Surjective π' → (∀ γ ∈ 𝓘', γ * γ = 1) → (∀ γ ∈ 𝓘', ∀ δ, δ * γ * δ⁻¹ ∈ 𝓘') →
      Adm L M L₁ → IsFieldOfSubgroup σ P L₁ K₁ → IsSmoothHomOn (Gal K₁) ψ → (∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K₁ → ∃ γ ∈ 𝓘', π' γ = ψ c) →
      ∃ (L₂ K₂ : Fld) (ψ' : G → Γ'), Adm L M L₂ ∧ FieldTower₃ L₁ L₂ ∧ IsFieldOfSubgroup σ P L₂ K₂ ∧ Gal K₂ ≤ Gal K₁ ∧
        IsSmoothHomOn (Gal K₂) ψ' ∧ (∀ g ∈ Gal K₂, π' (ψ' g) = ψ g) ∧ ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K₂ → ψ' c ∈ 𝓘' by
    intro L₁ K₁ Γ' Γ _ _ _ π' 𝓘' ψ
    exact H _ L₁ K₁ Γ' Γ π' 𝓘' ψ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L₁ K₁ Γ' Γ _ _ _ π' 𝓘' ψ hn hE hP hpg hsurj hsq hcj hA hK hψ hc
  by_cases hW : π'.ker = ⊥
  · have hinj : Function.Injective π' := (MonoidHom.ker_eq_bot_iff π').1 hW
    let ψ' : G → Γ' := fun g => Function.surjInv hsurj (ψ g)
    have hψ' : ∀ g, π' (ψ' g) = ψ g := fun g => Function.surjInv_eq hsurj _
    refine ⟨L₁, K₁, ψ', hA, Relation.ReflTransGen.refl, hK, le_rfl, ⟨fun a ha b hb => hinj ?_, ?_⟩,
      fun g _ => hψ' g, fun c hc' hcK => ?_⟩
    · rw [map_mul, hψ', hψ', hψ', hψ.1 a ha b hb]
    · obtain ⟨N, hN, hN1⟩ := hψ.2
      exact ⟨N, hN, fun g hg hgN => hinj (by rw [hψ', hN1 g hg hgN, map_one])⟩
    · obtain ⟨γ, hγ, hπγ⟩ := hc c hc' hcK
      have : ψ' c = γ := hinj (by rw [hψ', hπγ])
      rw [this]; exact hγ
  · have : Fact p.Prime := ⟨hE.prime⟩
    obtain ⟨z, hzW, hzc, hzo⟩ := exists_mem_center_orderOf_eq_prime hpg π'.ker hW
    let Z := Subgroup.zpowers z
    have hZc : Z ≤ Subgroup.center Γ' := (Subgroup.zpowers_le).2 hzc
    have hZW : Z ≤ π'.ker := (Subgroup.zpowers_le).2 hzW
    have hZn : Z.Normal := ⟨fun x hx g => by
      have := Subgroup.mem_center_iff.1 (hZc hx) g
      rw [this, mul_inv_cancel_right]; exact hx⟩
    have hZcard : Nat.card Z = p := by rw [Nat.card_zpowers, hzo]
    let π'' : Γ' ⧸ Z →* Γ := QuotientGroup.lift Z π' hZW
    have hπ'' : ∀ x : Γ', π'' (x : Γ' ⧸ Z) = π' x := fun x => QuotientGroup.lift_mk _ _ _
    have hlt : Nat.card (Γ' ⧸ Z) < n := by
      rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup Z, hZcard]
      have : 0 < Nat.card (Γ' ⧸ Z) := Nat.card_pos
      have := hE.prime.two_le
      nlinarith
    obtain ⟨L₂, K₂, ψ₁, hA₂, hT₂, hK₂, hle₂, hS₂, hl₂, hc₂⟩ := ih _ hlt L₁ K₁ (Γ' ⧸ Z) Γ π''
      ((↑) '' 𝓘') ψ rfl hE hP (hpg.to_quotient Z)
      (fun y => by obtain ⟨x, rfl⟩ := hsurj y; exact ⟨x, hπ'' x⟩)
      (by rintro _ ⟨γ, hγ, rfl⟩; rw [← QuotientGroup.mk_mul, hsq γ hγ]; rfl)
      (by
        rintro _ ⟨γ, hγ, rfl⟩ δ
        obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective δ
        exact ⟨d * γ * d⁻¹, hcj γ hγ d, by simp⟩)
      hA hK hψ (fun c hc' hcK => by
        obtain ⟨γ, hγ, h⟩ := hc c hc' hcK
        exact ⟨γ, ⟨γ, hγ, rfl⟩, by rw [hπ'', h]⟩)
    obtain ⟨L₃, K₃, ψ', hA₃, hT₃, hK₃, hle₃, hS₃, hl₃, hc₃⟩ := hS h1 h2 h3 h4 p L M Γ₁ Γ₀ π σ 𝓘 P L₂ K₂
      Γ' Z 𝓘' ψ₁ hE hP hpg hZc hZcard hsq hcj hA₂ hK₂ hS₂ (fun c hc' hcK => by
        obtain ⟨γ, hγ, h⟩ := hc₂ c hc' hcK
        exact ⟨γ, hγ, h⟩)
    refine ⟨L₃, K₃, ψ', hA₃, hT₂.trans hT₃, hK₃, hle₃.trans hle₂, hS₃, fun g hg => ?_, hc₃⟩
    rw [← hπ'', hl₃ g hg, hl₂ g (hle₃ hg)]

end FramedDeformation.EmbeddingProblemInduction
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.EmbeddingConjugacy
open FramedDeformation.LinearPaths FramedDeformation.WeakSolutionStatements

theorem exists_embedding_eq_embedding_apply (φA φA' : Qb →ₐ[ℚ] ℂ) (x : Qb) : ∃ y, φA y = φA' x := by
  let e : Qb ≃ₐ[ℚ] φA.fieldRange := AlgEquiv.ofInjectiveField φA
  have : Normal ℚ φA.fieldRange := Normal.of_algEquiv (h := IsAlgClosure.normal ℚ Qb) e
  let f : φA.fieldRange →ₐ[ℚ] ℂ := φA'.comp e.symm.toAlgHom
  have hf := @AlgHom.fieldRange_of_normal ℚ ℂ _ _ _ φA.fieldRange this f
  have hx : φA' x ∈ φA.fieldRange := by
    rw [← hf]
    refine ⟨e x, ?_⟩
    simp [f]
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy⟩

theorem range_sub (φ φ' : Qb →+* ℂ) (x : Qb) : ∃ y, φ y = φ' x :=
  exists_embedding_eq_embedding_apply φ.toRatAlgHom φ'.toRatAlgHom x

theorem exists_aut (φ φ' : Qb →+* ℂ) : ∃ t : G, ∀ x, φ (t x) = φ' x := by
  choose s hs using range_sub φ φ'
  let tA : Qb →ₐ[ℚ] Qb :=
    { toFun := s
      map_one' := φ.injective (by rw [hs, map_one, map_one])
      map_mul' := fun a b => φ.injective (by rw [hs, map_mul, map_mul, hs, hs])
      map_zero' := φ.injective (by rw [hs, map_zero, map_zero])
      map_add' := fun a b => φ.injective (by rw [hs, map_add, map_add, hs, hs])
      commutes' := fun r => φ.injective (by rw [hs, eq_ratCast, map_ratCast, map_ratCast]) }
  have hb : Function.Bijective tA := Algebra.IsAlgebraic.algHom_bijective tA
  exact ⟨AlgEquiv.ofBijective tA hb, fun x => hs x⟩

theorem embConj (K : Fld) (φ φ' : Qb →+* ℂ) (c c' : G) (hc : ConjBy φ c) (hc' : ConjBy φ' c')
    (hK : ∀ x ∈ K, φ' x = φ x) : ∃ t ∈ Gal K, c' = t⁻¹ * c * t := by
  obtain ⟨t, ht⟩ := exists_aut φ φ'
  refine ⟨t, ?_, ?_⟩
  · show t ∈ K.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact φ.injective (by rw [ht, hK x hx])
  · have h : t * c' = c * t := by
      ext x
      show t (c' x) = c (t x)
      apply φ.injective
      rw [ht, hc', hc, ht]
    rw [mul_assoc, ← h, ← mul_assoc, inv_mul_cancel, one_mul]

end FramedDeformation.EmbeddingConjugacy
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.SignFixing
open FramedDeformation.LinearPaths FramedDeformation.WeakSolutionStatements

def rest (K : Fld) (φ : Qb →+* ℂ) : K →ₐ[ℚ] ℂ := φ.toRatAlgHom.comp K.val

theorem agree_iff (K : Fld) (φ φ' : Qb →+* ℂ) :
    (∀ x ∈ K, φ' x = φ x) ↔ rest K φ' = rest K φ := by
  constructor
  · intro h
    ext x
    exact h x x.2
  · intro h x hx
    have := congrArg (fun f : K →ₐ[ℚ] ℂ => f ⟨x, hx⟩) h
    exact this

def RealRest (K : Fld) : Set (K →ₐ[ℚ] ℂ) :=
  {s | ∃ (φ : Qb →+* ℂ) (c : G), ConjBy φ c ∧ c ∈ Gal K ∧ rest K φ = s}

theorem units_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

theorem one_ne_neg : (1 : ℤˣ) ≠ -1 := by decide

theorem smooth_const_one (H : Subgroup G) : Sm H (fun _ : G => (1 : ℤˣ)) :=
  ⟨⊥, inferInstance, fun _ _ _ => rfl⟩

theorem char_of (hS : Sign) (K : Fld) (hK : FiniteDimensional ℚ K) (T : Finset (K →ₐ[ℚ] ℂ))
    (hT : ∀ s ∈ T, s ∈ RealRest K) :
    ∃ χ : G → ℤˣ, IsSmoothHomOn (Gal K) χ ∧ ∀ φ' c', ConjBy φ' c' → c' ∈ Gal K →
      (χ c' = -1 ↔ rest K φ' ∈ T) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, ⟨fun _ _ _ _ => by simp, smooth_const_one _⟩, fun _ _ _ _ => ?_⟩
    simp only [Finset.notMem_empty, iff_false]
    exact one_ne_neg
  | insert a T ha ih =>
    obtain ⟨χT, hχT, hT'⟩ := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
    obtain ⟨φ, c, hc, hcK, rfl⟩ := hT _ (Finset.mem_insert_self _ _)
    obtain ⟨χa, hχa, ha'⟩ := hS K φ c hK hc hcK
    obtain ⟨Na, hNa, hNa1⟩ := hχa.2
    obtain ⟨NT, hNT, hNT1⟩ := hχT.2
    refine ⟨fun g => χa g * χT g, ⟨fun x hx y hy => ?_, ⟨Na ⊔ NT, inferInstance, fun g hg hgN => ?_⟩⟩,
      fun φ' c' hc' hc'K => ?_⟩
    · simp only [hχa.1 x hx y hy, hχT.1 x hx y hy]
      exact mul_mul_mul_comm _ _ _ _
    · have h1 : g ∈ Gal Na := IntermediateField.fixingSubgroup_antitone le_sup_left hgN
      have h2 : g ∈ Gal NT := IntermediateField.fixingSubgroup_antitone le_sup_right hgN
      simp only [hNa1 g hg h1, hNT1 g hg h2, mul_one]
    · have e1 := ha' φ' c' hc' hc'K
      have e2 := hT' φ' c' hc' hc'K
      rw [agree_iff] at e1
      show χa c' * χT c' = -1 ↔ _
      rw [Finset.mem_insert]
      rcases units_cases (χa c') with h | h <;> rcases units_cases (χT c') with k | k
      · rw [h, k, mul_one]
        refine ⟨fun e => absurd e one_ne_neg, fun hh => ?_⟩
        rcases hh with q | q
        · exact absurd (h.symm.trans (e1.2 q)) one_ne_neg
        · exact absurd (k.symm.trans (e2.2 q)) one_ne_neg
      · rw [h, k, one_mul]
        exact iff_of_true rfl (Or.inr (e2.1 k))
      · rw [h, k, mul_one]
        exact iff_of_true rfl (Or.inl (e1.1 h))
      · exfalso
        have q1 := e1.1 h
        have q2 := e2.1 k
        rw [q1] at q2
        exact ha q2

theorem hom_one {Γ' : Type} [Group Γ'] (K : Fld) (ψ : G → Γ') (h : IsHom (Gal K) ψ) : ψ 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  exact (mul_eq_left.mp this.symm)

theorem hom_inv {Γ' : Type} [Group Γ'] (K : Fld) (ψ : G → Γ') (h : IsHom (Gal K) ψ) (t : G)
    (ht : t ∈ Gal K) : ψ t⁻¹ = (ψ t)⁻¹ := by
  have := h t ht t⁻¹ (inv_mem ht)
  rw [mul_inv_cancel, hom_one K ψ h] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

def Bad {Γ' : Type} (K : Fld) (ψ : G → Γ') (𝓘' : Set Γ') : Set (K →ₐ[ℚ] ℂ) :=
  {s | ∃ (φ : Qb →+* ℂ) (c : G), ConjBy φ c ∧ c ∈ Gal K ∧ ψ c ∉ 𝓘' ∧ rest K φ = s}

theorem signFix (hS : Sign) (K : Fld) (Γ' : Type) [Group Γ'] (z : Γ') (ψ : G → Γ') (𝓘' : Set Γ')
    (hK : FiniteDimensional ℚ K) (hz : z * z = 1) (hzc : z ∈ Subgroup.center Γ') (hψ : IsSmoothHomOn (Gal K) ψ)
    (hI : ∀ γ ∈ 𝓘', ∀ δ, δ * γ * δ⁻¹ ∈ 𝓘') (hc : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K → ψ c ∈ 𝓘' ∨ ψ c * z ∈ 𝓘') :
    ∃ ψ' : G → Γ', IsSmoothHomOn (Gal K) ψ' ∧ (∀ g ∈ Gal K, ψ' g = ψ g ∨ ψ' g = ψ g * z) ∧
      ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K → ψ' c ∈ 𝓘' := by
  have hfin : (Bad K ψ 𝓘').Finite := Set.toFinite _
  obtain ⟨χ, hχ, hχc⟩ := char_of hS K hK hfin.toFinset (fun s hs => by
    obtain ⟨φ, c, h1, h2, -, h4⟩ := (Set.Finite.mem_toFinset hfin).mp hs
    exact ⟨φ, c, h1, h2, h4⟩)
  have hzm : ∀ g : Γ', z * g = g * z := fun g => (Subgroup.mem_center_iff.mp hzc g).symm
  refine ⟨fun g => if χ g = -1 then ψ g * z else ψ g, ⟨fun a ha b hb => ?_, ?_⟩, fun g _ => ?_, ?_⟩
  · have hab := hχ.1 a ha b hb
    simp only [hψ.1 a ha b hb, hab]
    rcases units_cases (χ a) with h | h <;> rcases units_cases (χ b) with k | k <;>
      simp only [h, k, mul_one, one_mul, one_ne_neg, neg_mul_neg, reduceIte]
    · rw [mul_assoc]
    · rw [mul_assoc, mul_assoc, hzm]
    · rw [mul_assoc, ← mul_assoc z, hzm, mul_assoc, hz, mul_one]
  · obtain ⟨N1, hN1, hN1'⟩ := hψ.2
    obtain ⟨N2, hN2, hN2'⟩ := hχ.2
    refine ⟨N1 ⊔ N2, inferInstance, fun g hg hgN => ?_⟩
    have h1 : g ∈ Gal N1 := IntermediateField.fixingSubgroup_antitone le_sup_left hgN
    have h2 : g ∈ Gal N2 := IntermediateField.fixingSubgroup_antitone le_sup_right hgN
    show (if χ g = -1 then ψ g * z else ψ g) = 1
    rw [hN2' g hg h2, if_neg one_ne_neg, hN1' g hg h1]
  · show (if χ g = -1 then ψ g * z else ψ g) = ψ g ∨ (if χ g = -1 then ψ g * z else ψ g) = ψ g * z
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro c hcc hcK
    obtain ⟨φ, hφ⟩ := hcc
    have e := hχc φ c hφ hcK
    rw [Set.Finite.mem_toFinset] at e
    show (if χ c = -1 then ψ c * z else ψ c) ∈ 𝓘'
    split_ifs with h
    · obtain ⟨φ₀, c₀, h1, h2, h3, h4⟩ := e.1 h
      obtain ⟨t, ht, htc⟩ := FramedDeformation.EmbeddingConjugacy.embConj K φ₀ φ c₀ c h1 hφ ((agree_iff K φ₀ φ).mpr h4.symm)
      have hbad : ψ c ∉ 𝓘' := by
        intro hin
        apply h3
        have hc0 : c₀ = t * c * t⁻¹ := by rw [htc]; group
        have hm : ψ c₀ = ψ t * ψ c * (ψ t)⁻¹ := by
          rw [hc0, hψ.1 _ (mul_mem ht hcK) _ (inv_mem ht), hψ.1 _ ht _ hcK, hom_inv K ψ hψ.1 t ht]
        rw [hm]
        exact hI _ hin _
      exact (hc c ⟨φ, hφ⟩ hcK).resolve_left hbad
    · by_contra hn
      exact h (e.2 ⟨φ, c, hφ, hcK, hn, rfl⟩)

end FramedDeformation.SignFixing
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.WeakSolutionStatements
open FramedDeformation.LinearPaths

theorem embConjP_holds : EmbConjP := fun K φ φ' c c' hc hc' hK =>
  FramedDeformation.EmbeddingConjugacy.embConj K φ φ' c c' hc hc' hK

theorem signFixP_holds : SignFixP := by
  intro hS K Γ' _ z ψ 𝓘' hK hz hzc hψ hI hc
  exact FramedDeformation.SignFixing.signFix hS K Γ' z ψ 𝓘' hK hz hzc hψ hI hc

end FramedDeformation.WeakSolutionStatements

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

theorem FramedDeformation.LinearPaths.liftOverSylowField_holds (h1 : FramedDeformation.LinearPaths.CSplit) (h2 : FramedDeformation.LinearPaths.LocLift) (h3 : FramedDeformation.LinearPaths.Sign) (h4 : FramedDeformation.LinearPaths.Tower) :
    FramedDeformation.LinearPaths.LiftOverSylowField :=
  FramedDeformation.WeakSolutionStatements.liftOverSylowField_of_pGroupKernelInduction FramedDeformation.AuxiliaryFieldIndex.kEx_holds FramedDeformation.AuxiliaryFieldIndex.kIdx_holds
    (FramedDeformation.EmbeddingProblemInduction.ind_of (FramedDeformation.EmbeddingProblemStep.centralStepOrderP_of_field_and_localLift FramedDeformation.AuxiliaryFieldIndex.kEx_holds FramedDeformation.AuxiliaryFieldCyclic.kCyc_holds
      FramedDeformation.AuxiliaryFieldIndex.kOdd_holds FramedDeformation.LocalEmbeddingSolution.loc_holds FramedDeformation.WeakSolutionStatements.signFixP_holds)) h1 h2 h3 h4

end
section

namespace FramedDeformation.LinearPaths

theorem twSign_holds : TwSign :=
  FramedDeformation.LpTwSt.twSign_of FramedDeformation.LpTwO.signOdd_holds
    (FramedDeformation.LpTwSt.signTw_holds sign_holds cores_holds tower_holds FramedDeformation.LpTwC.complexEmbeddingsConjugate_holds)

theorem realise_of_cs (h : CSplit) : FramedDeformation.T.Realise :=
  realise_of (liftOverSylowField_holds h locLift_holds sign_holds tower_holds) gasch_holds twSign_holds
    (twOnto_holds existsSeparatingCharacter_holds cores_holds tower_holds) tower_holds

end FramedDeformation.LinearPaths

end
section

theorem FramedDeformation.realise_holds : FramedDeformation.T.Realise :=
  FramedDeformation.LinearPaths.realise_of_cs (FramedDeformation.LinearPaths.cSplit_holds FramedDeformation.LinearPaths.hasseNormTheorem_holds FramedDeformation.LinearPaths.smoothHilbert90_holds)
end
