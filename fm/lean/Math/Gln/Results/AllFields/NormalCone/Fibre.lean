import Gln.Results.AllFields.NormalCone.ZeroSection

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Conic

variable {Λ : Type} [CommRing Λ] {B F Z : Scheme.{0}}

theorem contract {p : F ⟶ Z} {z : Z ⟶ F} (hz : z ≫ p = 𝟙 Z) {r m : B ⟶ F} {i₀ i₁ : F ⟶ B} (r₀ : i₀ ≫ r = 𝟙 F) (r₁ : i₁ ≫ r = 𝟙 F) (hm : m ≫ p = r ≫ p)
    (m₀ : i₀ ≫ m = p ≫ z) (m₁ : i₁ ≫ m = 𝟙 F) {K : D Λ F} {L : D Λ Z} {φ : DerivedArrowOver p 0 K L} (hφ : φ.IsCartesianOfDegree) (hρ : (DerivedArrowOver.cartesianArrow r K).IsPush) : φ.IsPush := by
  intro k k' hk M
  obtain rfl : k = k' := by omega
  obtain ⟨ζ, hζ⟩ := factor hz hφ (DerivedArrowOver.id L)
  obtain ⟨μ, hμ⟩ := factor hm hφ ((DerivedArrowOver.cartesianArrow r K).comp φ (r ≫ p) 0)
  obtain ⟨σ₀, h₀⟩ := factor r₀ (DerivedArrowOver.cart_isCartesianOfDegree r K) (DerivedArrowOver.id K)
  obtain ⟨σ₁, h₁⟩ := factor r₁ (DerivedArrowOver.cart_isCartesianOfDegree r K) (DerivedArrowOver.id K)
  have w₀ : i₀ ≫ r ≫ p = p := by rw [← Category.assoc, r₀, Category.id_comp]
  have w₁ : i₁ ≫ r ≫ p = p := by rw [← Category.assoc, r₁, Category.id_comp]
  have w : (p ≫ z) ≫ p = p := by rw [Category.assoc, hz, Category.comp_id]
  have k₀ {d : ℤ} {N : D Λ Z} (y : DerivedArrowOver p d K N) : σ₀.comp ((DerivedArrowOver.cartesianArrow r K).comp y (r ≫ p) d) p d w₀ = y := by
    rw [← assoc σ₀ _ y r₀ rfl (Category.id_comp p), h₀, DerivedArrowOver.id_comp]
  have k₁ {d : ℤ} {N : D Λ Z} (y : DerivedArrowOver p d K N) : σ₁.comp ((DerivedArrowOver.cartesianArrow r K).comp y (r ≫ p) d) p d w₁ = y := by
    rw [← assoc σ₁ _ y r₁ rfl (Category.id_comp p), h₁, DerivedArrowOver.id_comp]
  have e₀ : σ₀.comp μ (p ≫ z) 0 m₀ = φ.comp ζ (p ≫ z) 0 rfl := by
    refine (hφ.bij (p ≫ z) p w 0 0 (add_zero 0) K).1 ?_
    change DerivedArrowOver.comp _ φ p 0 w = DerivedArrowOver.comp _ φ p 0 w
    rw [assoc σ₀ μ φ m₀ hm w w₀, hμ, k₀, assoc φ ζ φ rfl hz w (Category.comp_id p), hζ, DerivedArrowOver.comp_id]
  have e₁ : σ₁.comp μ (𝟙 F) 0 m₁ = DerivedArrowOver.id K := by
    refine (hφ.bij (𝟙 F) p (Category.id_comp p) 0 0 (add_zero 0) K).1 ?_
    change DerivedArrowOver.comp _ φ p 0 (Category.id_comp p) = DerivedArrowOver.comp _ φ p 0 (Category.id_comp p)
    rw [assoc σ₁ μ φ m₁ hm _ w₁, hμ, k₁, DerivedArrowOver.id_comp]
  refine bijective_iff_has_inverse.2 ⟨fun y => ζ.comp y (𝟙 Z) k hz, fun ψ => ?_, fun y => ?_⟩
  · change ζ.comp (φ.comp ψ p k) (𝟙 Z) k hz = ψ
    rw [← assoc ζ φ ψ hz _ (Category.comp_id _), hζ, DerivedArrowOver.id_comp]
  · change φ.comp (ζ.comp y (𝟙 Z) k hz) p k = y
    obtain ⟨x, hx⟩ := (hρ.bij p (r ≫ p) rfl k k (zero_add k) M).2 (μ.comp y (r ≫ p) k hm)
    have hx' : (DerivedArrowOver.cartesianArrow r K).comp x (r ≫ p) k = μ.comp y (r ≫ p) k hm := hx
    have a₁ := k₁ x
    rw [hx', ← assoc σ₁ μ y m₁ hm (Category.id_comp p), e₁, DerivedArrowOver.id_comp] at a₁
    rw [← assoc φ ζ y rfl hz w, ← e₀, assoc σ₀ μ y m₀ hm w w₀, ← hx', k₀, a₁]

variable {p : F ⟶ Z} {s t : Γ(F, ⊤)} {K : D Λ F} {L : D Λ Z} {φ : DerivedArrowOver p 0 K L}

theorem cross {l n : ℕ} [Coef Λ l n] [IsQuasiCompactSeparated F] (hl : Inv l F) (h : IsConic p s t 0) (hφ : φ.IsCartesianOfDegree) (hL : Bdd L) : φ.IsPush := by
  obtain ⟨B, r, y, hr, -⟩ := exists_a1 F
  obtain ⟨i₀, r₀, y₀⟩ := gam_A1_ex hr (𝟙 F) 0
  obtain ⟨i₁, r₁, y₁⟩ := gam_A1_ex hr (𝟙 F) 1
  obtain ⟨z, hz, zs, zt⟩ := (h.2 Z (𝟙 Z) 0 0 (by rw [fn_zero, mul_zero])).exists
  obtain ⟨m, hm, ms, mt⟩ := (h.2 B (r ≫ p) (y * fn r s) (y * fn r t) (by rw [mul_mul_mul_comm, ← fn_mul, h.1, fn_zero, fn_zero, fn_zero, mul_zero])).exists
  refine contract hz r₀ r₁ hm (ext h ?_ ?_ ?_) (ext h ?_ ?_ ?_) hφ (hr.isPush hl (DerivedArrowOver.cart_isCartesianOfDegree _ _) (hφ.bdd hL))
  · rw [Category.assoc, hm, ← Category.assoc, r₀, Category.assoc, hz, Category.id_comp, Category.comp_id]
  · rw [gam_fn_comp, gam_fn_comp, ms, zs, fn_mul, y₀, zero_mul, fn_zero]
  · rw [gam_fn_comp, gam_fn_comp, mt, zt, fn_mul, y₀, zero_mul, fn_zero]
  · rw [Category.assoc, hm, ← Category.assoc, r₁]
  · rw [gam_fn_comp, ms, fn_mul, y₁, one_mul, ← gam_fn_comp, r₁]
  · rw [gam_fn_comp, mt, fn_mul, y₁, one_mul, ← gam_fn_comp, r₁]

theorem nilpotent {l n : ℕ} [Coef Λ l n] [IsQuasiCompactSeparated F] (hl : Inv l F) {u : Γ(Z, ⊤)} (h : IsConic p s t u) (hu : ∀ x, x ∉ Z.basicOpen u) (hφ : φ.IsCartesianOfDegree) (hL : Bdd L) : φ.IsPush := by
  obtain ⟨B, r, y, hr, -⟩ := exists_a1 Z
  obtain ⟨i, -, hi, _, ri⟩ := exists_zero hr
  obtain ⟨c, -, hc⟩ := gam_A1_ex hr (𝟙 Z) u
  let k := pullback.snd i c
  have k₀ : fn k u = 0 := by rw [← hc, ← gam_fn_comp, ← pullback.condition, gam_fn_comp, hi, fn_zero]
  have rk (x : Z) : x ∈ Set.range k := by
    rw [Scheme.Pullback.range_snd, ri]
    exact fun hx => hu x (hc ▸ (gam_mem c y x).1 hx)
  have sq := IsPullback.of_hasPullback p k
  have h₀ := bc h sq
  rw [k₀] at h₀
  have : IsQuasiCompactSeparated (pullback p k) := IsQuasiCompactSeparated.of_hom (pullback.fst p k)
  obtain ⟨φ₀, hb⟩ := exists_isBC_cart sq φ
  have a₀ := cross (hl.pull (pullback.fst p k)) h₀ (hb.isCartesian_of_isBaseChange hφ) (hb.c₂.bdd hL)
  have a₁ := a₀.comp (hb.c₂.isPush_closed fun x hx => (hx (rk _)).elim) sq.w.symm (add_zero 0)
  refine DerivedArrowOver.IsPush.of_comp rfl (add_zero 0) (hb.w ▸ a₁) (hb.c₁.isPush_closed fun x hx => (hx ?_).elim)
  rw [Scheme.Pullback.range_fst]
  exact rk _

end Conic

open Conic in
theorem deformFibre : St_Deform → St_Fibre := by
  intro H Λ _ l n _ S O W Z F _ f m D p s i _ i' p' hl hD hi sq K L φ hφ hL
  have := (H.affine f m D p s hD).1
  have : IsAffineHom p' := MorphismProperty.of_isPullback sq this
  refine φ.isPush_of_cover (hφ.bdd hL) fun z => ?_
  obtain ⟨U, _, j, u, hz, ⟨_, hu, -⟩, t, hc⟩ := hD.2 (i z)
  let g := pullback.snd j i
  let c := pullback.fst j i
  have s₁ := IsPullback.of_hasPullback p' g
  have s₂ : IsPullback (pullback.fst p' g ≫ i') (pullback.snd p' g) p (c ≫ j) := by
    rw [pullback.condition]
    exact s₁.paste_horiz sq
  have w : (pullback.fst p' g ≫ i') ≫ p = (pullback.snd p' g ≫ c) ≫ j := s₂.w.trans (Category.assoc _ _ _).symm
  have s₃ : IsPullback (pullback.lift _ _ w) (pullback.snd p' g) (pullback.snd p j) c :=
    IsPullback.of_right (by rwa [pullback.lift_fst]) (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p j)
  have : IsQuasiCompactSeparated U := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated (pullback j i) := IsQuasiCompactSeparated.of_hom c
  have : IsQuasiCompactSeparated (pullback p' g) := IsQuasiCompactSeparated.of_hom (pullback.snd p' g)
  obtain ⟨φ', hb⟩ := exists_isBC_cart s₁ φ
  refine ⟨_, _, g, inferInstance, _, _, _, _, φ', _, _, by rw [Scheme.Pullback.range_snd]; exact hz, hb,
    nilpotent (hl.pull (pullback.snd p' g ≫ c ≫ j)) (bc hc s₃) (fun x hx => ?_) (hb.isCartesian_of_isBaseChange hφ) (hb.c₂.bdd hL)⟩
  have h₁ : c x ∈ ((D 0).comap j).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change j (c x) ∈ (D 0).support
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact hi ⟨_, rfl⟩
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top U⟩) trivial, hu, Scheme.mem_zeroLocus_iff] at h₁
  exact h₁ _ (Ideal.subset_span rfl) ((gam_mem c _ x).2 hx)

end MainClauses.ArithmeticGeometry.Mixed
