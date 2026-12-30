import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.FamilyLocalSystem
import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.AlgebraicFunctionExpansion
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.PointNumberField

noncomputable section

open DeRhamLocal IntermediateField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "𝕂" => PadicAlgCl p

variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] (𝓕 : Family p A) {d : ℕ} {Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)} [Γ.FiniteIndex]
  {ρ : Γ → Matrix (Fin d) (Fin d) ℚ_[p]}

namespace Step

theorem range_eq {L Ω Ω' : Type} [Field L] [Field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra L Ω] [Algebra.IsAlgebraic L Ω]
    (j φ : Ω →+* Ω') (h : ∀ z : L, φ (algebraMap L Ω z) = j (algebraMap L Ω z)) (x : Ω) : ∃ y, j y = φ x := by
  letI := j.toAlgebra
  letI : Algebra L Ω' := (j.comp (algebraMap L Ω)).toAlgebra
  haveI : IsScalarTower L Ω Ω' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have alg : IsAlgebraic L (φ x) := (Algebra.IsAlgebraic.isAlgebraic x).algHom (⟨φ, h⟩ : Ω →ₐ[L] Ω')
  exact Induction.mem_range_of_isAlgebraic (alg.tower_top Ω)

theorem exists_level {k Ω : Type} [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (τ : Ω)
    [Algebra.IsAlgebraic k⟮τ⟯ Ω] (a : A →+* Ω) (n : ℕ) :
    ∃ S : Finset Ω, (∀ x, a x ∈ Algebra.adjoin k (insert τ (S : Set Ω))) ∧
      ∀ {Ω' : Type} [Field Ω'] [IsAlgClosed Ω'] (j : Ω →+* Ω') (σ : Ω' ≃+* Ω') {a' : A →+* Ω'}, j.comp a = a' →
        (∀ z ∈ Algebra.adjoin k (insert τ (S : Set Ω)), σ (j z) = j z) →
        ∀ (h : (σ : Ω' →+* Ω').comp a' = a') (t : 𝓕.T a'), ∃ s, 𝓕.map (σ : Ω' →+* Ω') h t - t = (p : ℤ_[p]) ^ n • s := by
  classical
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  let L : IntermediateField k Ω := adjoin k (insert τ (Set.range a))
  have : Algebra.IsAlgebraic L Ω := Trivial.isAlgebraic_of_le (K := k⟮τ⟯)
    (adjoin_simple_le_iff.2 (subset_adjoin _ _ (Set.mem_insert _ _)))
  obtain ⟨S, hS⟩ := 𝓕.smooth (L := L) a
    (fun x => ⟨⟨a x, subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨x, rfl⟩)⟩, rfl⟩) n
  have mem (x : A) : a x ∈ Algebra.adjoin k (insert τ ((S ∪ G.image a : Finset Ω) : Set Ω)) := by
    have hx : x ∈ Algebra.adjoin ℚ (G : Set A) := hG ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem a hx))))
    | algebraMap r =>
      have : a (algebraMap ℚ A r) = algebraMap k Ω (algebraMap ℚ k r) :=
        DFunLike.congr_fun (RingHom.ext_rat (a.comp (algebraMap ℚ A)) ((algebraMap k Ω).comp (algebraMap ℚ k))) r
      exact this ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact map_add a x y ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul a x y ▸ mul_mem hx hy
  refine ⟨S ∪ G.image a, mem, fun {Ω'} _ _ j σ a' hj fix h t => ?_⟩
  have fixL (z : Ω) (hz : z ∈ L) : σ (j z) = j z := by
    induction hz using adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨x, rfl⟩
      · exact fix _ (Algebra.subset_adjoin (Set.mem_insert _ _))
      · exact fix _ (mem x)
    | algebraMap r => exact fix _ (Subalgebra.algebraMap_mem _ _)
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨γ, hγ⟩ := Induction.exists_equiv j σ
    (range_eq (L := L) j ((σ : Ω' →+* Ω').comp j) fun z => fixL z.1 z.2)
    (range_eq (L := L) j ((σ.symm : Ω' →+* Ω').comp j) fun z => σ.symm_apply_eq.2 (fixL z.1 z.2).symm)
  let η : Gal(Ω/L) := { γ with commutes' := fun z => j.injective ((hγ _).trans (fixL z.1 z.2)) }
  have hη : (η : Ω →+* Ω).comp a = a := RingHom.ext fun x => j.injective ((hγ _).trans (fix _ (mem x)))
  obtain ⟨t, rfl⟩ := (𝓕.closed j hj).surjective t
  obtain ⟨s, hs⟩ := hS η (fun s hs => j.injective ((hγ _).trans (fix _ (Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_union_left _ hs))))))) hη t
  refine ⟨𝓕.map j hj s, ?_⟩
  rw [← Induction.map_square 𝓕 hj (RingHom.ext hγ : j.comp (η : Ω →+* Ω) = (σ : Ω' →+* Ω').comp j) hη h, ← map_sub, hs, map_smul]

end Step

theorem exists_step {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (ι : Ω →+* 𝕂) {τ : Ω}
    {τ₀ : ℚ_[p]} (rational : ι τ = algebraMap ℚ_[p] 𝕂 τ₀) [Algebra.IsAlgebraic k⟮τ⟯ Ω]
    (stable : ∀ g : PadicAbsoluteGaloisGroup₃ p, ∃ (γ : Ω ≃+* Ω) (γ₀ : k ≃+* k), (∀ x, ι (γ x) = g (ι x)) ∧ ∀ x, γ (algebraMap k Ω x) = algebraMap k Ω (γ₀ x))
    {a : A →+* Ω} (h : IsFibre 𝓕 Γ (ι.comp a) ρ) :
    ∃ (b : A →+* k) (ρ' : _), IsFibre 𝓕 Γ (ι.comp ((algebraMap k Ω).comp b)) ρ' ∧ Sim (fun g : Γ => (g : PadicAbsoluteGaloisGroup₃ p)) ρ ρ' := by
  by_cases out : τ ∈ Set.range (algebraMap k Ω)
  · have : Algebra.IsAlgebraic k k⟮τ⟯ := by
      obtain ⟨x, rfl⟩ := out
      exact isAlgebraic_adjoin_simple isIntegral_algebraMap
    have : Algebra.IsAlgebraic k Ω := Algebra.IsAlgebraic.trans k k⟮τ⟯ Ω
    obtain ⟨b, hb⟩ := Induction.exists_lift (algebraMap k Ω) a fun x =>
      Induction.mem_range_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (a x))
    obtain rfl : (algebraMap k Ω).comp b = a := RingHom.ext hb
    exact ⟨b, ρ, h, h.sim h _⟩
  obtain ⟨n, near⟩ := exists_near 𝓕
  obtain ⟨S, mem, level⟩ := Step.exists_level 𝓕 (k := k) τ a n
  obtain ⟨e, j, hj, one, fixed, close⟩ := exists_expansion ι rational out S
  let a₀ : A →+* Algebra.adjoin k (insert τ (S : Set Ω)) := a.codRestrict _ mem
  obtain ⟨x, hx⟩ := Tate.exists_point (p := p) (c := 1) norm_one.le
  obtain ⟨δ, pos, hδ⟩ := near Γ (e.comp a₀)
    (fun g hg z => by
      obtain ⟨γ, γ₀, hγ, comm⟩ := stable g
      obtain ⟨_, -, hc⟩ := h
      obtain ⟨fix, -⟩ := hc ⟨g, hg⟩
      exact fixed g γ γ₀ hγ comm (a₀ z) (ι.injective ((hγ _).trans (RingHom.congr_fun fix z))))
    (fun σ hσ t => level j σ.toRingEquiv
      (RingHom.ext fun z => hj (a₀ z) : j.comp a = (algebraMap (Tate p) (TateFractionAlgebraicClosure p)).comp (e.comp a₀))
      (fun z hz => by
        rw [hj ⟨z, hz⟩, IsScalarTower.algebraMap_apply (Tate p) (Frac p) (TateFractionAlgebraicClosure p)]
        exact σ.commutes _) hσ t)
    x (ι.comp a) (hx.trans rfl) (fun z => (one x hx (a₀ z)).symm) d ρ h
  obtain ⟨c, y, hc, hy, val⟩ := close δ pos
  obtain ⟨b, hb⟩ := Induction.exists_lift ((algebraMap 𝕂 ℂ_[p]).comp (ι.comp (algebraMap k Ω)))
    ((y : Tate p →+* ℂ_[p]).comp (e.comp a₀)) fun z => (val (a₀ z)).imp fun _ hw => hw.symm
  exact ⟨b, hδ c y _ hc hy hb⟩

theorem Step.exists_algOver (ε : AlgebraicClosure ℚ →+* 𝕂) (s : Finset ℚ_[p]) :
    ∀ (a : A →+* 𝕂) (ρ : Γ → Matrix (Fin d) (Fin d) ℚ_[p]), (∀ x, a x ∈ Induction.algOver (algebraMap ℚ_[p] 𝕂 '' s)) →
      IsFibre 𝓕 Γ a ρ →
      ∃ (b : A →+* AlgebraicClosure ℚ) (ρ' : _), IsFibre 𝓕 Γ (ε.comp b) ρ' ∧ Sim (fun g : Γ => (g : PadicAbsoluteGaloisGroup₃ p)) ρ ρ' := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ρ mem h
    obtain ⟨b, hb⟩ := Induction.exists_lift ε a fun x => by
      letI := ε.toAlgebra
      have hx := mem x
      rw [Finset.coe_empty, Set.image_empty] at hx
      exact Induction.mem_range_of_isAlgebraic
        (Induction.isAlgebraic_of_mem (L := AlgebraicClosure ℚ) (RingHom.id 𝕂) (fun _ h => h.elim) hx)
    obtain rfl : ε.comp b = a := RingHom.ext hb
    exact ⟨b, ρ, h, h.sim h _⟩
  | insert τ₀ s _ ih =>
    intro a ρ mem h
    obtain ⟨Ω, _, _, ι, hι⟩ := Induction.exists_model (algebraMap ℚ_[p] 𝕂 '' (insert τ₀ s : Finset ℚ_[p]))
    obtain ⟨a, ha⟩ := Induction.exists_lift ι a fun x => (hι _).1 (mem x)
    obtain rfl : ι.comp a = _ := RingHom.ext ha
    obtain ⟨k, _, _, κ, hκ⟩ := Induction.exists_model (algebraMap ℚ_[p] 𝕂 '' s)
    haveI : CharZero k := κ.charZero
    obtain ⟨j, hj⟩ := Induction.exists_lift ι κ fun x => (hι _).1
      (Induction.algOver_mono (Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert τ₀ s))) ((hκ _).2 ⟨x, rfl⟩))
    letI := j.toAlgebra
    obtain ⟨τ, hτ⟩ := (hι _).1 (Induction.subset_algOver ⟨τ₀, Finset.mem_coe.2 (Finset.mem_insert_self _ _), rfl⟩)
    have alg : Algebra.IsAlgebraic k⟮τ⟯ Ω := by
      refine ⟨fun x => Induction.isAlgebraic_of_mem ι ?_ ((hι _).2 ⟨x, rfl⟩)⟩
      rintro _ ⟨t, ht, rfl⟩
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 ht) with rfl | ht
      · exact ⟨⟨τ, mem_adjoin_simple_self _ τ⟩, hτ⟩
      · obtain ⟨y, hy⟩ := (hκ _).1 (Induction.subset_algOver ⟨t, Finset.mem_coe.2 ht, rfl⟩)
        exact ⟨⟨_, IntermediateField.algebraMap_mem _ y⟩, (hj y).trans hy⟩
    obtain ⟨c, ρ', h', sim⟩ := exists_step 𝓕 (k := k) ι hτ (fun g => by
      obtain ⟨γ, hγ⟩ := Induction.exists_restrict_model hι g
      obtain ⟨γ₀, hγ₀⟩ := Induction.exists_restrict_model hκ g
      have sq : ∀ x, γ (j x) = j (γ₀ x) := fun x => ι.injective (by rw [hγ, hj, hj, hγ₀])
      exact ⟨γ, γ₀, hγ, sq⟩) h
    obtain ⟨b, ρ'', h'', sim'⟩ := ih _ ρ' (fun x => (hκ _).2 ⟨c x, (hj _).symm⟩) h'
    exact ⟨b, ρ'', h'', sim.trans sim'⟩

theorem exists_algebraic (ε : AlgebraicClosure ℚ →+* 𝕂) {a : A →+* 𝕂} (h : IsFibre 𝓕 Γ a ρ) :
    ∃ (b : A →+* AlgebraicClosure ℚ) (ρ' : _), IsFibre 𝓕 Γ (ε.comp b) ρ' ∧ Sim (fun g : Γ => (g : PadicAbsoluteGaloisGroup₃ p)) ρ ρ' := by
  obtain ⟨s, hs⟩ := Induction.exists_range_le (F := ℚ_[p]) a
  exact Step.exists_algOver 𝓕 ε s a ρ hs h

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
