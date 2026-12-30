import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.ArithmeticSide

open scoped NumberField Pointwise Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace KummerDataExistence

theorem reps {Γ : Type} [Group Γ] [Fintype Γ] (S : Subgroup Γ) :
    ∃ R : Finset Γ, ∀ γ, ∃! r, r ∈ R ∧ r⁻¹ * γ ∈ S := by
  refine ⟨Finset.univ.image (fun q : Γ ⧸ S => q.out), fun γ => ?_⟩
  refine ⟨((γ : Γ ⧸ S)).out, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
  · exact QuotientGroup.eq.1 (Quotient.out_eq' _)
  · rintro r ⟨hr, h⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    have h1 : (q.out : Γ ⧸ S) = (γ : Γ ⧸ S) := QuotientGroup.eq.2 h
    rw [← h1, QuotientGroup.out_eq']

theorem datEx : DatEx := by
  intro p N F Λ ω _ _ _ a ε T c hS
  have hl := hS.prime
  have : NeZero (p ^ (N + 2)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have a1 : a 1 = 1 := hS.one
  have ainv : ∀ g ∈ Gal F, a g = 1 → a g⁻¹ = 1 := fun g hg h => by
    have := hS.hom g⁻¹ (inv_mem hg) g hg
    rw [inv_mul_cancel, a1, h, mul_one] at this
    exact this.symm
  let H : Subgroup G :=
    { carrier := {g | g ∈ Gal F ∧ a g = 1 ∧ g ∈ Gal (cyc (p ^ (N + 2)))}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1,
        by rw [hS.hom x hx.1 y hy.1, hx.2.1, hy.2.1, one_mul], mul_mem hx.2.2 hy.2.2⟩
      one_mem' := ⟨one_mem _, a1, one_mem _⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, ainv x hx.1 hx.2.1, inv_mem hx.2.2⟩ }
  obtain ⟨N₀, hN, hNa⟩ := hS.sm
  have := hS.tr.1
  let L : Fld := F ⊔ N₀ ⊔ cyc (p ^ (N + 2))
  have hL : Gal L ≤ H := fun g hg => by
    simp only [L, Gal_sup, Subgroup.mem_inf] at hg
    exact ⟨hg.1.1, hNa g hg.1.1 hg.1.2, hg.2⟩
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono hL (isOpen_Gal L)
  let K : Fld := IntermediateField.fixedField H
  have e : Gal K = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
  have fd : FiniteDimensional ℚ K :=
    (InfiniteGalois.isOpen_iff_finite K).1 (by change IsOpen (Gal K : Set G); rwa [e])
  have mK : ∀ x, x ∈ K ↔ ∀ g ∈ H, g x = x := fun x => by
    rw [IntermediateField.mem_fixedField_iff]
  have hgal : GalOver F K := ⟨fun x hx => (mK x).2 fun g hg => mem_Gal.1 hg.1 x hx, fun g hg h hh => by
    rw [e] at hh ⊢
    refine ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), ?_, ?_⟩
    · rw [hS.hom _ (mul_mem hg hh.1) _ (inv_mem hg), hS.hom _ hg _ hh.1, hh.2.1, mul_one,
        ← hS.hom _ hg _ (inv_mem hg), mul_inv_cancel, a1]
    · refine mem_Gal_cyc.2 fun z hz => ?_
      have h3 : g⁻¹ z ^ (p ^ (N + 2)) = 1 := by rw [← map_pow, hz, map_one]
      simp only [AlgEquiv.mul_apply]
      rw [mem_Gal_cyc.1 hh.2.2 _ h3]
      exact g.apply_symm_apply z⟩
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → Out F T P → LocalInertiaGroup F P ≤ Gal K := fun P hP hO g hg => by
    rw [e]
    have : P.IsMaximal := hP
    refine ⟨hg.2, hS.unr P hP hO g ⟨hg.1, hg.2⟩, mem_Gal_cyc.2 fun z hz => ?_⟩
    refine WeilDeligneTheory.inertia_fixes_rootOfUnity₄ (P := P) ?_ hz hg.1
    intro hm
    rw [Nat.cast_pow] at hm
    exact hS.ell P hP hO (Ideal.IsPrime.mem_of_pow_mem inferInstance _ hm)
  have hmu : ClassFieldsTheory.ContainsRootsOfUnity₂ K (p ^ 2) := fun z hz => (mK z).2 fun g hg => mem_Gal_cyc.1 hg.2.2 z (by
    rw [pow_add, mul_comm, pow_mul, hz, one_pow])
  refine ⟨K, fd, hgal, hmu, hunr, fun g hg => ?_, fun g hg => ?_⟩
  · rw [e] at hg; exact hg.2.1
  · rw [e] at hg; exact hg.2.2

theorem kumEx : ExistsKummerData := by
  intro l E
  refine ⟨⟨E.p_surj, kap_inj E, fun g a => kap_eqv E g a, fun x hx => kap_fix E x hx, fun n hn x => ?_⟩,
    ?_, fun S => reps S⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : Qbˣ) : Qb) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl; rw [zero_pow hn] at hz; exact (Units.ne_zero _) hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    rw [← ofMul_pow]
    change Additive.ofMul _ = Additive.ofMul (Additive.toMul x)
    congr 1; apply Units.ext; simpa using hz
  · intro Λ ω _ _ _ a ha a1 at1
    have eqa : ∀ g g' : Gal E.F, E.p g = E.p g' → a g = a g' := fun g g' e => by
      have h0 : E.p (g'⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
      have h1 := at1 _ (E.p_one.1 h0)
      have h2 := ha (g' : G) g'.2 ((g'⁻¹ * g : Gal E.F) : G) (g'⁻¹ * g).2
      rw [h1, mul_one] at h2
      rw [← h2]; congr 1; simp
    refine ⟨{ toFun := fun γ => a (sec E γ), map_one' := ?_, map_mul' := fun x y => ?_ }, fun g => ?_⟩
    · have := eqa (sec E 1) 1 (by rw [p_sec, map_one])
      rw [this]; exact a1
    · have := eqa (sec E (x * y)) (sec E x * sec E y) (by rw [map_mul, p_sec, p_sec, p_sec])
      rw [this, Subgroup.coe_mul, ha _ (sec E x).2 _ (sec E y).2]
    · exact eqa _ _ (p_sec E _)

end KummerDataExistence
end FramedDeformation.GreenbergWiles₄
