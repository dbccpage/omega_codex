import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.FibreTateModule

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange specAlongRingHom specAlong GaloisGroup)
open MainClauses.AbelianCuspForms.PointSpecialisation (pointsAlong specHom)
open VersalFamily (sp AV cpt)

namespace Desc

theorem mem_fix {C : Type} [Field C] {c : Set C} {σ : RingAut C} : σ ∈ fix c ↔ ∀ x ∈ c, σ x = x := mem_fixingSubgroup_iff _

theorem rat_mul {R : Type} [Field R] [CharZero R] {l m n : Type} [Fintype m] (a : Matrix l m ℚ) (b : Matrix m n ℚ) :
    rat R (a * b) = rat R a * rat R b := Matrix.map_mul (f := Rat.castHom R)

theorem rat_one {R : Type} [Field R] {n : Type} [DecidableEq n] : rat R (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem mem_of_gen {S L : Type} [CommRing S] [CommRing L] {t : Finset S} (ht : Algebra.adjoin ℤ (t : Set S) = ⊤) (f : S →+* L)
    (A : Subring L) (h : ∀ x ∈ t, f x ∈ A) (x : S) : f x ∈ A := by
  have : Algebra.adjoin ℤ (t : Set S) ≤ subalgebraOfSubring (A.comap f) := Algebra.adjoin_le h
  exact this (ht ▸ Algebra.mem_top)

theorem special (hGal : StGal) (hRed : StRed) {N : ℕ} {j : SquareMatrix₁₄ N ℝ} (T : Tor j) {k : Type} [Field k] [IsAlgClosed k] (O : Subring ℂ)
    [IsLocalRing O] (F : T.M.S →+* O) (hF : O.subtype.comp F = T.M.f) (h : O →+* k) (h2 : IsUnit (2 : O))
    (hO : ∀ x : ℂ, IsIntegral O x → x ∈ O) : ∃ C' : Coord 2 (T.g + T.g) (specAlongRingHom (h.comp F) ⟶ T.M.𝒴.X),
      (∀ (σ : RingAut ℂ) (τ : O →+* O) (δ : k →+* k) (w), τ.comp F = F → O.subtype.comp τ = (σ : ℂ →+* ℂ).comp O.subtype →
        h.comp τ = δ.comp h → T.Gal σ w → ∀ x, (cpt C' ((rat ℚ_[2] T.b * w * rat ℚ_[2] T.b') *ᵥ x)).left = sp δ ≫ (cpt C' x).left) ∧
      ∀ (φ : T.Y.X ⟶ T.Y.X) (Φ : T.M.𝒴.X ⟶ T.M.𝒴.X) (f), Ind T.u T.u φ f → φ.left ≫ T.M.pr = T.M.pr ≫ Φ.left →
        ∀ x, (cpt C' (intMat ℚ_[2] f *ᵥ x)).left = (cpt C' x).left ≫ Φ.left := by
  obtain ⟨S₀, h1, h3, -⟩ := hGal _ j T
  obtain ⟨E, hE⟩ : ∃ E : T.Y.Pt ≃* (specAlongRingHom (O.subtype.comp F) ⟶ T.M.𝒴.X), ∀ y, (E y).left = y.left ≫ T.M.pr := by
    rw [hF]
    exact (MainClauses.AbelianCuspForms.base_hom _ _ T.M.f _ _ _ _ _ _ T.M.base T.M.base).1 ℂ (RingHom.id ℂ)
  obtain ⟨C, hC⟩ := exists_comap S₀ E.symm.toMonoidHom E.symm.injective fun x => ⟨E _, E.symm_apply_apply _⟩
  obtain ⟨hi, C', hC'⟩ := hRed _ k O F h T.M.𝒴 _ C T.M.comm h2 hO
  have hy (x) : ∃ y : specAlongRingHom F ⟶ T.M.𝒴.X, sp O.subtype ≫ y.left = (cpt S₀ x).left ≫ T.M.pr ∧ sp h ≫ y.left = (cpt C' x).left := by
    obtain ⟨y, e, e'⟩ := hC' (.ofAdd (x ∘ finSumFinEquiv.symm))
    refine ⟨y, e.trans (Eq.trans ?_ (hE _)), e'⟩
    exact congrArg (fun z : specAlongRingHom (O.subtype.comp F) ⟶ T.M.𝒴.X => z.left) (E.symm_apply_eq.1 (hC _))
  refine ⟨C', fun σ τ δ w e1 e2 e3 hw x => ?_, fun φ Φ f hf e x => ?_⟩
  · obtain ⟨y, a, b⟩ := hy x
    obtain ⟨y', a', b'⟩ := hy ((rat ℚ_[2] T.b * w * rat ℚ_[2] T.b') *ᵥ x)
    have c : _ = sp (σ : ℂ →+* ℂ) ≫ (cpt S₀ x).left ≫ T.M.pr := (h3 σ w).1 hw x
    have d : y' = pointsAlong _ F τ F e1 y := hi _ _ (by
      refine a'.trans (c.trans ?_)
      rw [← a]
      change sp _ ≫ sp _ ≫ y.left = sp _ ≫ sp τ ≫ y.left
      rw [← Category.assoc, ← Category.assoc, sp_comp, sp_comp, e2])
    rw [← b', ← b, d]
    change sp _ ≫ sp τ ≫ y.left = sp _ ≫ sp _ ≫ y.left
    rw [← Category.assoc, ← Category.assoc, sp_comp, sp_comp, e3]
  · obtain ⟨y, a, b⟩ := hy x
    obtain ⟨y', a', b'⟩ := hy (intMat ℚ_[2] f *ᵥ x)
    have c := cpt_intMat S₀ (· ≫ φ) f (fun a => by rw [h1, h1, ← intMat_vec, hf.2]) x
    have d : y' = y ≫ Φ := hi _ _ (by
      refine a'.trans ?_
      rw [c]
      refine (Category.assoc _ _ _).trans ((congrArg ((cpt S₀ x).left ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans ?_))
      exact (congrArg (· ≫ Φ.left) a.symm).trans (Category.assoc _ _ _))
    rw [← b', ← b, d]
    exact (Category.assoc _ _ _).symm

end Desc

open Desc in
theorem stDesc (hModel : StModel) (hHom : StHom) (hGal : StGal) (hSpec : StSpec) (hLarge : StLarge) (hRed : StRed)
    (hAn : LieAlgebraIsAnalyticRep) (hConst : StLieConst) : StDesc := by
  classical
  intro K _ _ e N j T Λ _ m H ⟨cH, hH⟩ hm
  choose k φ f hk hf hfm using fun i => (hHom _ _ j j T T (m i) (hm i).1.symm.eq).1
  obtain ⟨M, Φ, ⟨t, ht⟩, hΦ⟩ := hModel T.Y Λ φ fun i => (hf i).1
  let T' : Tor j := {T with M := M}
  obtain ⟨c, hc⟩ := (hHom _ _ j j T T' 1 (by rw [rat_one, Matrix.one_mul, Matrix.mul_one])).2
  obtain ⟨c₀, hc₀⟩ := T.M.gen
  obtain ⟨s, s1, s2, s3, s4⟩ : ∃ s : Finset ℂ, (∀ x ∈ t, M.f x ∈ s) ∧ c ⊆ s ∧ c₀ ⊆ s ∧ cH ⊆ s :=
    ⟨t.image M.f ∪ c ∪ c₀ ∪ cH, fun x hx => by simp [Finset.mem_image_of_mem M.f hx], fun x hx => by simp [hx], fun x hx => by simp [hx],
      fun x hx => by simp [hx]⟩
  let _ := e.toAlgebra
  obtain ⟨⟨π⟩, -, hs⟩ := hSpec (AlgebraicClosure K) ℂ s
  have hint (x) (hx : x ∈ Algebra.adjoin (AlgebraicClosure K) (s : Set ℂ)) : IsIntegral (Algebra.adjoin (AlgebraicClosure K) (s : Set ℂ)) x :=
    isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin (AlgebraicClosure K) (s : Set ℂ)))
  obtain ⟨H', ⟨c', hH'⟩, hl⟩ := hs π s H (fun x hx => (hint x (Algebra.subset_adjoin hx)).isAlgebraic)
    ((hLarge ℂ).2.2 H _ _ (Finset.coe_subset.2 s4) hH)
  let A : Subring ℂ := (intCl (AlgebraicClosure K) s).toSubring
  obtain ⟨O, _, em, h, hι, hh, hu, hO, hτ⟩ := exists_local A π.toRingHom fun x hx =>
    isIntegral_trans (A := integralClosure (Algebra.adjoin (AlgebraicClosure K) (s : Set ℂ)) ℂ) x hx
  let F : M.S →+* O := em.comp (M.f.codRestrict A (mem_of_gen ht M.f A fun x hx => hint _ (Algebra.subset_adjoin (s1 x hx))))
  have hF : O.subtype.comp F = M.f := RingHom.ext fun x => hι _
  obtain ⟨C', hg, hend⟩ := special hGal hRed T' O F hF h (by
    have := hu 2 (by rw [map_ofNat]; exact two_ne_zero)
    rwa [map_ofNat] at this) hO
  let K₁ := IntermediateField.adjoin K ((t.image (h.comp F) ∪ c' : Finset _) : Set (AlgebraicClosure K))
  have fin : FiniteDimensional K K₁ := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hψ : ∀ x, h.comp F x ∈ K₁ := mem_of_gen ht (h.comp F) K₁.toSubring fun x hx =>
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
  let β : Matrix (Fin (T.g + T.g)) (Fin N) ℚ_[2] := (rat ℚ_[2] T.b).submatrix finSumFinEquiv.symm id
  let β' : Matrix (Fin N) (Fin (T.g + T.g)) ℚ_[2] := (rat ℚ_[2] T.b').submatrix id finSumFinEquiv.symm
  have hβ (w : SquareMatrix₁₄ N ℚ_[2]) : β * w * β' = (rat ℚ_[2] T.b * w * rat ℚ_[2] T.b').submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
  have b1 : β * β' = 1 := by
    have := hβ 1
    rwa [Matrix.mul_one, Matrix.mul_one, ← rat_mul, T.right, rat_one, submatrix_one_equiv] at this
  have b2 : β' * β = 1 := by
    rw [submatrix_mul_equiv, ← rat_mul, T.left, rat_one, submatrix_id_id]
  obtain ⟨ρ, hρ⟩ := exists_galois M.𝒴 (h.comp F) C' K₁ hψ β β' b1 b2
  let r : K₁.fixingSubgroup →* RingAut (AlgebraicClosure K) := MonoidHom.mk' (fun δ => δ.1.toRingEquiv) fun _ _ => rfl
  refine ⟨K₁, ρ, H'.comap r, fin, ⟨fun h0 => hH' ?_⟩, fun δ hδ => ?_, fun K' _ iso le => ?_⟩
  · rw [Subgroup.index_comap] at h0
    refine Subgroup.relIndex_eq_zero_of_le_right ?_ h0
    rintro _ ⟨δ, rfl⟩
    exact mem_fix.2 fun x hx => δ.2 ⟨x, IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_right _ hx))⟩
  · obtain ⟨σ, hσ, L⟩ := hl _ hδ
    refine ⟨σ, hσ, L.const, ?_⟩
    have fx := mem_fix.1 L.fixes
    have fM : ∀ x, σ (M.f x) = M.f x := mem_of_gen ht M.f (RingHom.eqLocus (σ : ℂ →+* ℂ) (RingHom.id ℂ)) fun x hx => fx _ (s1 x hx)
    obtain ⟨τ, t1, t2⟩ := hτ (δ.1 : AlgebraicClosure K →+* AlgebraicClosure K) (σ : ℂ →+* ℂ) L.comm
    obtain ⟨w, hw⟩ : ∃ w, T.Gal σ w := let ⟨_, _, _, _, q⟩ := hGal _ j T
      let ⟨_, q⟩ := q σ (hc₀ σ (mem_fix.2 fun x hx => fx x (s3 hx))); ⟨_, q⟩
    obtain ⟨w', hw'⟩ : ∃ w, T'.Gal σ w := let ⟨_, _, _, _, q⟩ := hGal _ j T'
      let ⟨_, q⟩ := q σ fM; ⟨_, q⟩
    have e1 := hc σ (mem_fix.2 fun x hx => fx x (s2 hx)) w w' hw hw'
    rw [rat_one, Matrix.one_mul, Matrix.mul_one] at e1
    subst e1
    have t0 : τ.comp F = F := RingHom.ext fun x => Subtype.ext ((RingHom.congr_fun t1 (F x)).trans (by
      change σ (O.subtype.comp F x) = O.subtype.comp F x
      rw [hF, fM]))
    have e2 : β * w * β' = β * (ρ δ).val * β' := MainClauses.AbelianCuspForms.InducedTateMatrix.matrix_unique (MainClauses.AbelianCuspForms.TateLatticeCoordinates.add C') C'.ker _ _ fun x =>
      congrArg Additive.ofMul (Over.OverMorphism.ext (by
        refine Eq.trans ?_ (hρ δ x).symm
        rw [hβ, (cpt_mulVec C' _ x).2, (cpt_mulVec C' 1 x).1]
        exact hg σ τ _ w t0 t1 t2 hw' _))
    have e3 (v : SquareMatrix₁₄ N ℚ_[2]) : β' * (β * v * β') * β = v := by
      rw [Matrix.mul_assoc β, ← Matrix.mul_assoc β', b2, Matrix.one_mul, Matrix.mul_assoc, b2, Matrix.mul_one]
    rwa [← e3 (ρ δ).val, ← e2, e3]
  · obtain ⟨B, pr, S', hB, hS⟩ := exists_fibre M.𝒴 (h.comp F) C' K' (fun x => le (hψ x)) iso
    obtain ⟨ρ', -, hρ'⟩ := MainClauses.AbelianCuspForms.galois K' 2 _ B S'
    refine ⟨B, ⟨_, ρ', S'.p, S'.ker, S'.range, hρ'⟩, β, β', b1, b2, fun σ' δ hσ => ?_, fun i => ?_⟩
    · refine MainClauses.AbelianCuspForms.InducedTateMatrix.matrix_unique (MainClauses.AbelianCuspForms.TateLatticeCoordinates.add S') S'.ker _ _ fun x =>
        congrArg Additive.ofMul (hB.hom_ext ?_)
      refine (congrArg (· ≫ pr) (hρ' σ' x)).trans ((Category.assoc _ _ _).trans (Eq.trans ?_ (hS _).symm))
      rw [hρ]
      refine (congrArg (sp (σ' : AlgebraicClosure K' →+* AlgebraicClosure K') ≫ ·) (hS _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ (C'.p (.ofAdd x)).left) ?_) (Category.assoc _ _ _))
      exact (sp_comp _ _).trans ((congrArg sp (RingHom.ext hσ)).trans (sp_comp _ _).symm)
    · obtain ⟨-, q1, q2⟩ := MainClauses.AbelianCuspForms.base_hom _ _ _ _ _ _ _ pr pr hB hB
      obtain ⟨φ', hφ', -⟩ := q1 (Φ i)
      have mon := (q2 _ _ hφ').1 (hΦ i).1
      refine ⟨k i, φ', hk i, mon, fun x => hB.hom_ext ?_, ?_⟩
      · have e1 : intMat ℚ_[2] (f i) = k i • (rat ℚ_[2] T.b * rat ℚ_[2] (m i) * rat ℚ_[2] T.b') := by
          rw [← rat_mul, ← rat_mul]
          ext a b
          have := congrArg (fun z : Mx T.g ℚ => (z a b : ℚ_[2])) (hfm i)
          simpa using this
        have e2 : k i • (β * rat ℚ_[2] (m i) * β') = (intMat ℚ_[2] (f i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
          rw [e1]; rfl
        refine (hS _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg ((S'.p (.ofAdd x)).left ≫ ·) hφ').trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Φ i).left) (hS _)).trans (Category.assoc _ _ _))))).symm)
        refine congrArg (sp (iso : AlgebraicClosure K →+* AlgebraicClosure K') ≫ ·) ?_
        refine (congrArg (fun z => (C'.p (.ofAdd (z *ᵥ x))).left) e2).trans ?_
        rw [(cpt_mulVec C' _ x).2, (cpt_mulVec C' 1 x).1]
        exact hend (φ i) (Φ i) (f i) (hf i) (hΦ i).2 _
      · obtain ⟨tr, htr⟩ := hConst _ O F M.𝒴 (Φ i) (hΦ i).1
        have l1 := lieTr_unique (hf i).1 T.dim (htr ℂ ℂ M.f (RingHom.id ℂ) O.subtype T.Y M.pr (φ i) hF.symm M.base (hf i).1 (hΦ i).2)
          (hAn _ j T (φ i) (f i) (hf i))
        have l2 : T.b' * intMat ℚ (f i) * T.b = k i • m i := by
          rw [hfm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc T.b, ← Matrix.mul_assoc T.b', T.left, Matrix.one_mul,
            Matrix.mul_assoc, T.left, Matrix.mul_one]
        obtain ⟨x₀, hx⟩ := (hm i).2
        rw [l2, ltr_nsmul, ← hx, ← map_natCast e, ← map_mul] at l1
        have l3 : tr = em (algebraMap _ (intCl (AlgebraicClosure K) s) (k i * x₀)) := Subtype.ext ((hι _).trans l1.symm).symm
        have l4 : e.comp h tr = k i * complexTrace₂ j (m i) := by
          rw [l3, RingHom.comp_apply, hh, ← hx, ← map_natCast e, ← map_mul]
          exact congrArg e (π.commutes _)
        rw [← l4]
        exact htr K' ℂ _ _ (e.comp h) B pr φ' rfl hB mon hφ'

end AbelianMotives.ClassicalResults₂.HalfTwist₂
