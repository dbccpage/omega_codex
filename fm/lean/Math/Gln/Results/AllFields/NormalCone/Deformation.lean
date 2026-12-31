import Gln.Results.AllFields.NormalCone.UniversalProperties

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Deform

variable {S S' O U U' W : Scheme.{0}} {m : ℕ}

def Coord (g : U ⟶ S) (u : Fin m → Γ(U, ⊤)) : Prop := ∃ I : Finset (Fin m), (∀ a ∉ I, IsUnit (u a)) ∧
  ∃ (A : Scheme.{0}) (α : A ⟶ S) (t : I → Γ(A, ⊤)) (φ : U ⟶ A), IsAff α t ∧ φ ≫ α = g ∧ Smooth φ ∧ ∀ a : I, fn φ (t a) = u a

theorem Coord.smooth {g : U ⟶ S} {u : Fin m → Γ(U, ⊤)} (h : Coord g u) : Smooth g := by
  obtain ⟨I, -, A, α, t, φ, hα, rfl, _, -⟩ := h
  have := aff_smooth hα
  infer_instance

theorem Coord.bc {g : U ⟶ S} {u : Fin m → Γ(U, ⊤)} (h : Coord g u) {e : U' ⟶ U} {g' : U' ⟶ S'} {b : S' ⟶ S} (sq : IsPullback e g' g b) :
    Coord g' fun a => fn e (u a) := by
  obtain ⟨I, hI, A, α, t, φ, hα, rfl, hφ, ht⟩ := h
  have w : (e ≫ φ) ≫ α = g' ≫ b := by rw [Category.assoc, sq.w]
  refine ⟨I, fun a ha => unit_fn e (hI a ha), _, pullback.snd α b, _, pullback.lift _ _ w, hα.bc (.of_hasPullback α b), pullback.lift_snd _ _ _, ?_, fun a => ?_⟩
  · refine MorphismProperty.of_isPullback (IsPullback.of_bot ?_ (pullback.lift_fst _ _ w).symm (.of_hasPullback α b)) hφ
    rw [pullback.lift_snd]
    exact sq
  · rw [← comp_fn, pullback.lift_fst, comp_fn, ht]

theorem Coord.conic {g : U ⟶ S} {u : Fin (m + 1) → Γ(U, ⊤)} (h : Coord g u) {p : W ⟶ U} {s t : Γ(W, ⊤)} (hp : IsConic p s t (u 0)) :
    Coord (p ≫ g) fun a : Fin m => fn p (u a.succ) := by
  classical
  obtain ⟨I, hI, A, α, x, φ, hα, rfl, hφ, hx⟩ := h
  let J : Finset (Fin m) := Finset.univ.filter fun a => a.succ ∈ I
  have mem (a : Fin m) : a ∈ J ↔ a.succ ∈ I := by simp [J]
  let σ : J → I := fun a => ⟨a.1.succ, (mem _).mp a.2⟩
  have inj : Function.Injective σ := fun a b e => Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val e))
  refine ⟨J, fun a ha => unit_fn p (hI _ (mt (mem a).mpr ha)), ?_⟩
  by_cases h0 : 0 ∈ I
  · let τ : Option J → I := fun o => o.elim ⟨0, h0⟩ σ
    have bij : Function.Bijective τ := by
      constructor
      · rintro (_ | a) (_ | b) e
        · rfl
        · exact absurd (congrArg Subtype.val e).symm (Fin.succ_ne_zero _)
        · exact absurd (congrArg Subtype.val e) (Fin.succ_ne_zero _)
        · exact congrArg some (inj e)
      · rintro ⟨a, ha⟩
        induction a using Fin.cases with
        | zero => exact ⟨none, rfl⟩
        | succ a => exact ⟨some ⟨a, (mem a).mpr ha⟩, rfl⟩
    obtain ⟨B, β, y, hβ⟩ := exists_isAff S J
    obtain ⟨C, γ, c, hγ⟩ := exists_isAff B Bool
    obtain ⟨μ, m₁, m₂, m₃⟩ := plane (reindex hα (.ofBijective τ bij)) hβ hγ
    have e₀ : fn φ (x ⟨0, h0⟩) = u 0 := hx ⟨0, h0⟩
    obtain ⟨ψ, sq⟩ := conic_sq (u := x ⟨0, h0⟩) m₃ φ (e₀.symm ▸ hp)
    have : Smooth ψ := MorphismProperty.of_isPullback sq.flip hφ
    have := aff_smooth hγ
    refine ⟨B, β, y, ψ ≫ γ, hβ, ?_, inferInstance, fun a => ?_⟩
    · rw [Category.assoc, ← m₁, ← Category.assoc, sq.w, Category.assoc]
    · rw [comp_fn, ← m₂, ← comp_fn, sq.w, comp_fn]
      exact congrArg (fn p) (hx (σ a))
  · have bij : Function.Bijective σ := by
      refine ⟨inj, ?_⟩
      rintro ⟨a, ha⟩
      induction a using Fin.cases with
      | zero => exact absurd ha h0
      | succ a => exact ⟨⟨a, (mem a).mpr ha⟩, rfl⟩
    have := conic_smooth hp (hI 0 h0)
    exact ⟨A, α, _, p ≫ φ, reindex hα (.ofBijective σ bij), Category.assoc _ _ _, inferInstance, fun a => congrArg (fn p) (hx (σ a))⟩

end Deform

open Deform

theorem deform : St_Deform where
  smooth {S O} f m D h := by
    choose U _ j u hx hc using h
    have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    exact IsZariskiLocalAtSource.of_openCover (P := @Smooth) (Scheme.Cover.mkOfCovers O U j (fun x => ⟨x, hx x⟩) fun x => (hc x).1)
      fun x => Coord.smooth (hc x).2.2
  affine {S O W} f m D p s h := by
    choose U _ j u hx hc t ht using h.2
    have : IsZariskiLocalAtTarget @IsAffineHom.{0} := @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
    have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{0} := HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FiniteType)
    let 𝒰 : O.OpenCover := Scheme.Cover.mkOfCovers O U j (fun x => ⟨x, hx x⟩) fun x => (hc x).1
    exact ⟨IsZariskiLocalAtTarget.of_openCover (P := @IsAffineHom) 𝒰 fun x => (conic_affine (ht x)).1,
      IsZariskiLocalAtTarget.of_openCover (P := @LocallyOfFiniteType) 𝒰 fun x => (conic_affine (ht x)).2⟩
  crossing {S O W} f m D p s h w := by
    obtain ⟨U, _, j, u, ⟨y, hy⟩, ⟨_, hD, hc⟩, t, ht⟩ := h.2 (p w)
    have := (conic_affine ht).1
    have : IsAffine (pullback p j) := isAffine_of_isAffineHom (pullback.snd p j)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback w y hy.symm
    refine ⟨pullback p j, this, pullback.fst p j, fun a => fn (pullback.snd p j) (u a.succ), ⟨z, hz⟩, inferInstance, fun a => ?_, ?_⟩
    · rw [← Scheme.IdealSheafData.comap_comp, pullback.condition, Scheme.IdealSheafData.comap_comp]
      exact comap_span _ _ (hD _)
    · rw [pullback.condition_assoc]
      exact Coord.conic hc ht
  bc {S S' O O' W W'} f f' b _ e m D p s p' e' sq sq' h := by
    constructor
    · have := isMultiplicativeGroup_baseChange h.1 ((isPullback_morphismRestrict e' (W.basicOpen s)).paste_vert sq')
      rw [← comp_fn, morphismRestrict_ι, comp_fn] at this
      rw [← Scheme.Hom.preimage_basicOpen_top]
      exact this
    · intro x
      obtain ⟨U, _, j, u, ⟨y, hy⟩, ⟨_, hD, hc⟩, t, ht⟩ := h.2 (e x)
      have : IsAffineHom e := MorphismProperty.of_isPullback sq.flip ‹_›
      have : IsAffineHom (pullback.fst j e) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback j e).flip this
      have : IsAffine (pullback j e) := isAffine_of_isAffineHom (pullback.fst j e)
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
      refine ⟨pullback j e, this, pullback.snd j e, fun a => fn (pullback.fst j e) (u a), ⟨z, hz⟩, ⟨inferInstance, fun a => ?_, ?_⟩, ?_⟩
      · rw [← Scheme.IdealSheafData.comap_comp, ← pullback.condition, Scheme.IdealSheafData.comap_comp]
        exact comap_span _ _ (hD _)
      · exact Coord.bc hc ((IsPullback.of_hasPullback j e).paste_vert sq)
      · have big := (IsPullback.of_hasPullback p' (pullback.snd j e)).paste_horiz sq'
        rw [← pullback.condition] at big
        have w := big.w.trans (Category.assoc _ _ _).symm
        rw [← pullback.lift_fst _ _ w] at big
        have := isConic_baseChange ht (big.of_right (pullback.lift_snd _ _ w) (.of_hasPullback p j))
        rw [← comp_fn, pullback.lift_fst, comp_fn] at this
        exact ⟨_, this⟩

end MainClauses.ArithmeticGeometry.Mixed
