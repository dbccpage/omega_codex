import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingPullback

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj Matrix MainClauses.AbelianCuspForms MainClauses.AbelianCuspForms.WeilPairingPoints

theorem IsSemilinear.eq_one {k : Type} [Field k] {τ : k ≃+* k} {A A' : AbelianVariety k} {x : A.X.left ⟶ A'.X.left}
    (h : IsSemilinear τ A A' x) {y' : A'.Pt} (hy : (1 : A.Pt).left ≫ x = spec (τ : k →+* k) ≫ y'.left) : y' = 1 := by
  have hid : spec (algebraMap k k) = 𝟙 _ := RiemannForm.specMap_algebraMap_self
  let g : Over.mk (spec (τ : k →+* k)) ⟶ specAlong (algebraMap k k) := Over.homMk (spec (τ : k →+* k))
    ((congrArg (spec (τ : k →+* k) ≫ ·) hid).trans (Category.comp_id _))
  have e1 : spec (τ : k →+* k) ≫ (1 : A'.Pt).left = (1 : Over.mk (spec (τ : k →+* k)) ⟶ A'.X).left :=
    congrArg (fun z : Over.mk (spec (τ : k →+* k)) ⟶ A'.X => z.left) (MonObj.comp_one g)
  have e2 := h.one (spec (algebraMap k k)) (spec (τ : k →+* k)) (by rw [hid, Category.id_comp])
  have : IsIso (CommRingCat.ofHom (τ : k →+* k)) := τ.toCommRingCatIso.isIso_hom
  exact Over.OverMorphism.ext ((cancel_epi (spec (τ : k →+* k))).1 (e1.trans (e2.trans hy))).symm

theorem formPull (hp : StPull) : StFormPull := by
  intro k _ _ τ A A' x 𝓛 ℓ n n' _ S S' ζ Ψ F c hx hζ hc hτ hF h
  have hi : ∀ a : Fin n → ℚ_[ℓ], (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖(F *ᵥ a) i‖ ≤ 1 := fun a ha =>
    (S'.ker _).1 (hx.eq_one (by rw [← hF a, (S.ker a).2 ha]))
  have hF1 : ∀ i j, ‖F i j‖ ≤ 1 := fun i j => by simpa using hi _ (norm_single j) i
  refine ⟨fun i j => ?_, fun m c₀ a b ha hb hm => ?_⟩
  · have h1 : ∀ l, ‖(Fᵀ * Ψ) i l‖ ≤ 1 := fun l =>
      norm_dot (a := fun r => F r i) (b := fun r => Ψ r l) (fun r => hF1 r i) fun r => h.1 r l
    have h2 : ‖(Fᵀ * Ψ * F) i j‖ ≤ 1 := norm_dot (a := (Fᵀ * Ψ) i) (b := fun l => F l j) h1 fun l => hF1 l j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h2
  · obtain ⟨e, he⟩ := exists_nat _ (norm_dot (hi a ha) (norm_mulVec h.1 (hi b hb))) m
    obtain ⟨d, hd⟩ := exists_nat c hc m
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose] at hm
    have hz : ζ m ^ c₀ = τ (ζ m ^ e) := by
      rw [map_pow, hτ m d hd, ← pow_mul, pow_eq_iff (hζ m).1]
      have eq : (c₀ : ℚ_[ℓ]) - (d * e : ℕ) = -(c * ((F *ᵥ a) ⬝ᵥ Ψ *ᵥ F *ᵥ b) - c₀) +
          (c * ((F *ᵥ a) ⬝ᵥ Ψ *ᵥ F *ᵥ b - e) + (c - d) * e) := by push_cast; ring
      rw [eq]
      refine WeilPairingPoints.norm_add_le (by rwa [norm_neg]) (WeilPairingPoints.norm_add_le ?_ ?_)
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans he
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ e)).trans hd
    rw [hz]
    refine hp k τ A A' x 𝓛 (ℓ ^ m) _ _ _ _ _ hx (p_torsion S ha m) (hF _) (hF _) ?_
    rw [mulVec_smul, mulVec_smul]
    exact h.2 m e _ _ (hi a ha) (hi b hb) he

end AbelianMotives.ClassicalResults₂.Rosati
