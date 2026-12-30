import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace CurveMapOnFamilies
open IntegerRingLiftMap ConjugatedBlockLift GlobalCurveFamily
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {m : ℕ}

theorem map_alg {A B : Type} [CommRing A] [CommRing B] [Algebra (LocalLiftingRing.OE E) A] [Algebra (LocalLiftingRing.OE E) B]
    (f : A →ₐ[LocalLiftingRing.OE E] B) (Y : Matrix (Fin m) (Fin m) (LocalLiftingRing.OE E)) :
    (Y.map (algebraMap (LocalLiftingRing.OE E) A)).map f = Y.map (algebraMap (LocalLiftingRing.OE E) B) := by
  ext s t; simp

theorem matrix_map_mul_mul {A B : Type} [CommRing A] [CommRing B] [Algebra (LocalLiftingRing.OE E) A] [Algebra (LocalLiftingRing.OE E) B]
    (f : A →ₐ[LocalLiftingRing.OE E] B) (X Y Z : Matrix (Fin m) (Fin m) A) : (X * Y * Z).map f = X.map f * Y.map f * Z.map f := by
  have hm : ∀ M N : Matrix (Fin m) (Fin m) A, (M * N).map f = M.map f * N.map f :=
    fun M N => Matrix.map_mul (f := f.toRingHom)
  rw [hm, hm]

theorem blk_eq {A : Type} [CommRing A] [Algebra (LocalLiftingRing.OE E) A] (Y : GL (Fin m) (LocalLiftingRing.OE E))
    (X M : Matrix (Fin m) (Fin m) A)
    (h : M = (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) A) * X * Y.val.map (algebraMap (LocalLiftingRing.OE E) A)) :
    X = conjOverAlgebra Y M := by
  rw [h, conjOverAlgebra]
  simp only [Matrix.mul_assoc]
  rw [mul_inv_map, Matrix.mul_one, ← Matrix.mul_assoc, mul_inv_map, Matrix.one_mul]

section
variable (D : FramedDeformation.GlobalLiftingData p E m) {Em Tp : Type} (Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp) (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool)
  (Yc : Pd.V → GL (Fin m) (LocalLiftingRing.OE E))

noncomputable def placeBlockFrames : D.PlacesAboveResidueChar₂ → Bool → GL (Fin m) (LocalLiftingRing.OE E) := fun Q b => Yc (eV.symm (Q, b))

variable {D Pd eV Yc}
variable (hOk : D.Ok) (hPv : ∀ v, Pd.P v = (eV v).1.1.1)
  (hρPd : ∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = ((Yc v)⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R) *
    (if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) *
      (Yc v).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R))
include hOk hPv hρPd

omit hρPd in
theorem mem_dgp_of_mem_loc {v : Pd.V} {h : G} (hh : h ∈ loc D.L (Pd.P v)) : h ∈ FramedDeformation.dgp D.F D.T D.c (Sum.inl (eV v).1.1) := by
  rw [hPv] at hh; exact loc_mono _ hOk.cm.le hh

omit hOk hPv in
theorem block_eq_conjOverAlgebra (v : Pd.V) {h : G} (hh : h ∈ loc D.L (Pd.P v)) :
    (if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) =
      conjOverAlgebra (Yc v) (Pd.ρ v h) := blk_eq _ _ _ (hρPd v h hh)

theorem localRep_map_eq_curveFamily {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y₀ : FramedDeformation.OPt D.R₀) (ρv : D.PlacesAboveResidueChar₂ → Bool → G → Matrix (Fin m) (Fin m) B.R)
    (φR : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R)
    (hφR : ∀ w, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w g).map φR = globalFamily D y₀ (placeBlockFrames D Pd eV Yc) ρv w g)
    (v : Pd.V) {h : G} (hh : h ∈ loc D.L (Pd.P v)) : (Pd.ρ v h).map φR = ρv (eV v).1 (eV v).2 h := by
  have e1 := hφR _ h (mem_dgp_of_mem_loc hOk hPv hh)
  rw [globalFamily_above_p] at e1
  have ev : eV.symm ((eV v).1, (eV v).2) = v := by simp
  rw [hρPd v h hh, matrix_map_mul_mul, map_alg, map_alg]
  rcases hb : (eV v).2
  · have e2 : (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂.map φR = conjOverAlgebra (Yc v) (ρv (eV v).1 false h) := by
      have := congrArg Matrix.toBlocks₂₂ e1
      rw [blkFam, Matrix.toBlocks_fromBlocks₂₂, placeBlockFrames, ← hb, ev, hb] at this
      rw [← this]; rfl
    rw [if_neg (by simp), e2, inv_mul_conjOverAlgebra_mul]
  · have e2 : (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁.map φR = conjOverAlgebra (Yc v) (ρv (eV v).1 true h) := by
      have := congrArg Matrix.toBlocks₁₁ e1
      rw [blkFam, Matrix.toBlocks_fromBlocks₁₁, placeBlockFrames, ← hb, ev, hb] at this
      rw [← this]; rfl
    rw [if_pos rfl, e2, inv_mul_conjOverAlgebra_mul]

end

end CurveMapOnFamilies
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace CurveMapSmallness
open IntegerRingLiftMap ConjugatedBlockLift GlobalCurveFamily CurveMapOnFamilies
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {m : ℕ}

theorem map_sub_one_entry_mem_ideal {D : FramedDeformation.GlobalLiftingData p E m} (hOk : D.Ok) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y₀ : FramedDeformation.OPt D.R₀)
    (Yw : D.PlacesAboveResidueChar₂ → Bool → GL (Fin m) (LocalLiftingRing.OE E)) (ρv : D.PlacesAboveResidueChar₂ → Bool → G → Matrix (Fin m) (Fin m) B.R)
    (φR : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R)
    (hφR : ∀ w, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w g).map φR = globalFamily D y₀ Yw ρv w g)
    (I : Ideal B.R) (hI : ∀ Q b, ∀ h ∈ loc D.L Q.1.1, ∀ s t, (ρv Q b h - 1) s t ∈ I) (Q : D.PlacesAboveResidueChar₂) :
    ∀ h ∈ loc D.L Q.1.1, ∀ s t, φR ((D.ρ (Sum.inl Q.1) h - 1) s t) ∈ I := fun h hh s t => by
  have hd : h ∈ FramedDeformation.dgp D.F D.T D.c (Sum.inl Q.1) := loc_mono _ hOk.cm.le hh
  have e := map_sub_one_apply φR.toRingHom (D.ρ (Sum.inl Q.1) h) s t
  have e' : φR ((D.ρ (Sum.inl Q.1) h - 1) s t) = (Matrix.map (D.ρ (Sum.inl Q.1) h) φR - 1) s t := e.symm
  rw [e', hφR _ h hd, globalFamily_above_p, blockFamily_sub_one]
  exact blk_ent _ _ _ (conjOverAlgebra_apply_mem_ideal _ _ _ (hI Q true h hh)) (conjOverAlgebra_apply_mem_ideal _ _ _ (hI Q false h hh)) s t

theorem fromBlocks_diagonal_sub_one {B : Type} [CommRing B] (a d : Matrix (Fin m) (Fin m) B) :
    (Matrix.fromBlocks a 0 0 d : FramedDeformation.BlockMatrix₃ m B) - 1 = Matrix.fromBlocks (a - 1) 0 0 (d - 1) := by
  rw [← Matrix.fromBlocks_one]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem opt_max {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (fd : FiniteDimensional ℚ_[p] E) (y : FramedDeformation.OPt A) {r : A.R}
    (hr : r ∈ maximalIdeal A.R) : y r ∈ maximalIdeal (LocalLiftingRing.OE E) :=
  LocalLiftingRing.A.map_max (A := LocalLiftingRing.integersCompleteLocal E fd) y hr

section
variable {D : FramedDeformation.GlobalLiftingData p E m} {Em Tp : Type} {Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp} {eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool}
  {Yc : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)}
  (hOk : D.Ok) (hPv : ∀ v, Pd.P v = (eV v).1.1.1)
  (hρPd : ∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = ((Yc v)⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R) *
    (if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) *
      (Yc v).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R))
include hOk hPv hρPd

theorem blk_map {C : Type} [CommRing C] [Algebra (LocalLiftingRing.OE E) C] (f : D.R₀.R →ₐ[LocalLiftingRing.OE E] C) (Q : D.PlacesAboveResidueChar₂) (b : Bool)
    {g : G} (hg : g ∈ loc D.F Q.1.1) :
    (if b then (D.ρ (Sum.inl Q.1) g).toBlocks₁₁ else (D.ρ (Sum.inl Q.1) g).toBlocks₂₂).map f =
      conjOverAlgebra (placeBlockFrames D Pd eV Yc Q b) ((Pd.ρ (eV.symm (Q, b)) g).map f) := by
  have hv : eV (eV.symm (Q, b)) = (Q, b) := by simp
  have hgL : g ∈ Gal D.L := hOk.split Q.1.1 Q.1.2 hg
  have hgv : g ∈ loc D.L (Pd.P (eV.symm (Q, b))) := by rw [hPv, hv]; exact ⟨hg.1, hgL⟩
  have := block_eq_conjOverAlgebra hρPd _ hgv
  rw [hv] at this
  dsimp only at this
  rw [this, conjOverAlgebra_map]
  rfl

theorem D_map {C : Type} [CommRing C] [Algebra (LocalLiftingRing.OE E) C] (f : D.R₀.R →ₐ[LocalLiftingRing.OE E] C) (Q : D.PlacesAboveResidueChar₂)
    {g : G} (hg : g ∈ loc D.F Q.1.1) :
    (D.ρ (Sum.inl Q.1) g).map f = Matrix.fromBlocks (conjOverAlgebra (placeBlockFrames D Pd eV Yc Q true) ((Pd.ρ (eV.symm (Q, true)) g).map f)) 0 0
      (conjOverAlgebra (placeBlockFrames D Pd eV Yc Q false) ((Pd.ρ (eV.symm (Q, false)) g).map f)) := by
  have hgL : g ∈ Gal D.L := hOk.split Q.1.1 Q.1.2 hg
  obtain ⟨z1, z2⟩ := (hOk.locR.1 (Sum.inl Q.1)).gh.ev g hg hgL
  have k1 := blk_map hOk hPv hρPd f Q true hg
  have k2 := blk_map hOk hPv hρPd f Q false hg
  simp only [if_true, Bool.false_eq_true, if_false] at k1 k2
  rw [← k1, ← k2]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (D.ρ (Sum.inl Q.1) g), z1, z2]
  rw [Matrix.fromBlocks_map]
  simp

theorem R'_small (y₀ : FramedDeformation.OPt D.R₀)
    (hy : ∀ v, ∀ g ∈ loc D.L (Pd.P v), ∀ s t, ‖((((Pd.ρ v g).map y₀ - 1) s t : LocalLiftingRing.OE E) : Qp p)‖ < 1) :
    ∀ Q : D.PlacesAboveResidueChar₂, ∀ g ∈ loc D.F Q.1.1, ∀ i j, ‖(((D.R' g - 1) i j : LocalLiftingRing.OE E) : Qp p)‖ < 1 := by
  intro Q g hg i j
  have fd := hOk.fd
  have hgL : g ∈ Gal D.L := hOk.split Q.1.1 Q.1.2 hg
  have hv : ∀ b, g ∈ loc D.L (Pd.P (eV.symm (Q, b))) := fun b => by
    rw [hPv, show eV (eV.symm (Q, b)) = (Q, b) by simp]; exact ⟨hg.1, hgL⟩
  have hblk : ∀ b, ∀ s t, ((Pd.ρ (eV.symm (Q, b)) g).map y₀ - 1) s t ∈ maximalIdeal (LocalLiftingRing.OE E) :=
    fun b s t => LocalLiftingRing.mem_lam.2 (hy _ g (hv b) s t)
  have h1 : ((D.ρ (Sum.inl Q.1) g).map y₀ - 1) i j ∈ maximalIdeal (LocalLiftingRing.OE E) := by
    rw [D_map hOk hPv hρPd y₀ Q hg, fromBlocks_diagonal_sub_one, conjOverAlgebra_sub_one, conjOverAlgebra_sub_one]
    exact blk_ent _ _ _ (conjOverAlgebra_apply_mem_ideal _ _ _ (hblk true)) (conjOverAlgebra_apply_mem_ideal _ _ _ (hblk false)) i j
  have h2 : y₀ (D.ρ (Sum.inl Q.1) g i j) - D.R' g i j ∈ maximalIdeal (LocalLiftingRing.OE E) := by
    have := opt_max fd y₀ ((hOk.locR.1 (Sum.inl Q.1)).red g hg i j)
    rwa [map_sub, AlgHom.commutes] at this
  have e : (D.R' g - 1) i j = ((D.ρ (Sum.inl Q.1) g).map y₀ - 1) i j -
      (y₀ (D.ρ (Sum.inl Q.1) g i j) - D.R' g i j) := by
    simp only [Matrix.sub_apply, Matrix.map_apply]; ring
  exact LocalLiftingRing.mem_lam.1 (e ▸ Ideal.sub_mem _ h1 h2)

theorem comp_eq_point_of_map_eq (polarization_condition : ¬ D.pol) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y₀ : FramedDeformation.OPt D.R₀)
    (ρv : D.PlacesAboveResidueChar₂ → Bool → G → Matrix (Fin m) (Fin m) B.R) (φR : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R)
    (hφR : ∀ w, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w g).map φR = globalFamily D y₀ (placeBlockFrames D Pd eV Yc) ρv w g)
    (e : FramedDeformation.OPt B) (y : FramedDeformation.OPt D.R₀)
    (hoff : ∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) → ∀ g ∈ FramedDeformation.dgp D.F D.T D.c w,
      (D.ρ w g).map y₀ = (D.ρ w g).map y)
    (hp : ∀ v, ∀ g ∈ loc D.L (Pd.P v), (ρv (eV v).1 (eV v).2 g).map e = (Pd.ρ v g).map y) :
    e.comp φR = y := by
  have fd := hOk.fd
  refine algHom_ext_of_map_family_eq (A := LocalLiftingRing.integersCompleteLocal E fd) hOk polarization_condition (e.comp φR) y fun w g hg => ?_
  show ((D.ρ w g).map φR).map e = (D.ρ w g).map y
  rw [hφR w g hg]
  by_cases hw : ∃ Q : D.PlacesAboveResidueChar₂, w = Sum.inl Q.1
  · obtain ⟨Q, rfl⟩ := hw
    have hg' : g ∈ loc D.F Q.1.1 := hg
    rw [globalFamily_above_p, D_map hOk hPv hρPd y Q hg', blkFam, Matrix.fromBlocks_map, conjOverAlgebra_map, conjOverAlgebra_map]
    have hv : ∀ b, eV (eV.symm (Q, b)) = (Q, b) := fun b => by simp
    have hgv : ∀ b, g ∈ loc D.L (Pd.P (eV.symm (Q, b))) := fun b => by
      rw [hPv, hv]; exact ⟨hg'.1, hOk.split Q.1.1 Q.1.2 hg'⟩
    have k : ∀ b, (ρv Q b g).map e = (Pd.ρ (eV.symm (Q, b)) g).map y := fun b => by
      have := hp _ g (hgv b); rw [hv] at this; exact this
    rw [k true, k false]
    simp
  · have hw' : ∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1 := fun P hP hp => hw ⟨⟨P, hp⟩, hP⟩
    rw [globalFamily_away_from_p D y₀ _ ρv w hw', ← hoff w hw' g hg]
    ext i j; simp

end

end CurveMapSmallness
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace CurveRingTorsionFree
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem map_mem_spanAlgebraMapPow_mul_maximalIdeal {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (ϖ : LocalLiftingRing.OE E) {x : A.R}
    (hx : x ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 A.R * maximalIdeal A.R) : f x ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R := by
  have h : Ideal.map f (FramedDeformation.spanAlgebraMapPow ϖ 1 A.R * maximalIdeal A.R) ≤ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R := by
    rw [Ideal.map_mul]
    refine Ideal.mul_mono ?_ ?_
    · rw [FramedDeformation.spanAlgebraMapPow, FramedDeformation.spanAlgebraMapPow, Ideal.map_span, Set.image_singleton, map_pow, AlgHom.commutes]
    · rw [Ideal.map_le_iff_le_comap]; intro y hy; exact LocalLiftingRing.A.map_max f hy
  exact h (Ideal.mem_map_of_mem f hx)

theorem p_ne_zero : (p : LocalLiftingRing.OE E) ≠ 0 := fun h => by
  have := congrArg (fun x : LocalLiftingRing.OE E => (x : Qp p)) h
  simp only [SubringClass.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at this
  exact (Fact.out : p.Prime).ne_zero this

theorem eq_zero_of_p_mul_eq_zero₂ (b : LocalLiftingRing.OE E) (h : (p : LocalLiftingRing.OE E) * b = 0) : b = 0 :=
  (mul_eq_zero.1 h).resolve_left p_ne_zero

theorem ext_pt [FiniteDimensional ℚ_[p] E] {m : ℕ} {D : FramedDeformation.GlobalLiftingData p E m} {Em Tp : Type} {Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp}
    {r : ℕ} {ϖ : LocalLiftingRing.OE E} {Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ιR : D.R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R} {σR : Fin r → Rt.R} {Y : Pd.V → ℕ → Rt.R}
    (hU : ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : Fin r → B.R) (yv : Pd.V → ℕ → B.R),
      (∀ b : B.R, (p : B.R) * b = 0 → b = 0) →
      (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, φ ((D.ρ (Sum.inl P.1) h - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ i, σv i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ v i, yv v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) → (∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → yv v i = 0) →
      ∃! w : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, w.comp ιR = φ ∧ (∀ i, w (σR i) = σv i) ∧ ∀ v i, w (Y v i) = yv v i)
    {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (φR : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : Fin r → B.R) (yv : Pd.V → ℕ → B.R)
    (hφ : ∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, φR ((D.ρ (Sum.inl P.1) h - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R)
    (hσ : ∀ i, σv i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R) (hy : ∀ v i, yv v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R)
    (hyz : ∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → yv v i = 0)
    (φ₀ : Rt.R →ₐ[LocalLiftingRing.OE E] B.R) (h₀ : φ₀.comp ιR = φR ∧ (∀ i, φ₀ (σR i) = σv i) ∧ ∀ v i, φ₀ (Y v i) = yv v i)
    (e : FramedDeformation.OPt B) (d : FramedDeformation.OPt Rt) (hd1 : d.comp ιR = e.comp φR) (hd2 : ∀ i, d (σR i) = e (σv i))
    (hd3 : ∀ v i, d (Y v i) = e (yv v i)) : e.comp φ₀ = d := by
  have fd : FiniteDimensional ℚ_[p] E := inferInstance
  refine (hU (LocalLiftingRing.integersCompleteLocal E fd) (e.comp φR) (fun i => e (σv i)) (fun v i => e (yv v i)) eq_zero_of_p_mul_eq_zero₂
    (fun P h hh s t => map_mem_spanAlgebraMapPow_mul_maximalIdeal (B := LocalLiftingRing.integersCompleteLocal E fd) e ϖ (hφ P h hh s t))
    (fun i => map_mem_spanAlgebraMapPow_mul_maximalIdeal (B := LocalLiftingRing.integersCompleteLocal E fd) e ϖ (hσ i))
    (fun v i => map_mem_spanAlgebraMapPow_mul_maximalIdeal (B := LocalLiftingRing.integersCompleteLocal E fd) e ϖ (hy v i))
    (fun v i hi => by rw [hyz v i hi]; exact map_zero e)).unique ⟨?_, fun i => ?_, fun v i => ?_⟩ ⟨hd1, hd2, hd3⟩
  · exact AlgHom.ext fun x => by show e (φ₀ (ιR x)) = e (φR x); rw [← h₀.1]; rfl
  · show e (φ₀ (σR i)) = _; rw [h₀.2.1]
  · show e (φ₀ (Y v i)) = _; rw [h₀.2.2]

end CurveRingTorsionFree
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace CurvePeriodPoint
open IntegerRingLiftMap
variable {p : ℕ} [Fact p.Prime]

theorem periodPoint_at {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb}
    {j : Qb →+* Qp p} (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (g : ℕ) (kB : ℕ → Sg E → ℕ)
    (IsA : Γ p → Prop) (lo hi : Γ p → ℤ) (z : FramedDeformation.OPt A) (ρc : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E))
    (ηc : ℕ → Γ p → (PadicHodge.OE E)ˣ)
    (hρ : ∀ γ ∈ localGaloisComap j k P, ∀ s t, ((z (ρ (res j γ) s t) : LocalLiftingRing.OE E) : Qp p) = ((ρc γ s t : PadicHodge.OE E) : Qp p))
    (hρu : ∀ γ ∈ localGaloisComap j k P, IsUnit (ρc γ).det)
    (hη : ∀ i, ∀ γ ∈ localGaloisComap j k P, ((z ((η i (res j γ) : A.Rˣ) : A.R) : LocalLiftingRing.OE E) : Qp p) =
      (((ηc i γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p))
    (hcurve : ∀ (ρ' : Γ p → GL (Fin m) (PadicHodge.OE E)) (η' : ℕ → Γ p → (PadicHodge.OE E)ˣ),
      (∀ h ∈ localGaloisComap j k P, (ρ' h).val = ρc h) → (∀ i, ∀ h ∈ localGaloisComap j k P, η' i h = ηc i h) →
      (∀ i, 1 ≤ i → i ≤ m → HasPer (localGaloisComap j k P) (twistedExteriorPower₂ i (fun h => (ρ' h).val) (η' i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (kB i)) ∧
        ∀ δ, IsA δ → PhiModuleTheory.T.IsTauDeRham (localGaloisComap j k P) (toL ρ') δ (lo δ) (hi δ)) :
    IsPeriodDeRhamPoint A k P j ρ η g kB IsA lo hi (FramedDeformation.OPt.pt z) := by
  set x' : A.R →+* PadicHodge.OE E := (integerRingComparisonHom E).comp (z : A.R →+* LocalLiftingRing.OE E) with hx'
  set V : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E) := fun γ => (ρ (res j γ)).map x' with hV
  let ρ' : Γ p → GL (Fin m) (PadicHodge.OE E) := fun γ =>
    if h : IsUnit (V γ).det then Matrix.GeneralLinearGroup.mk'' (V γ) h else 1
  let η' : ℕ → Γ p → (PadicHodge.OE E)ˣ := fun i γ => Units.map x'.toMonoidHom (η i (res j γ))
  have hVc : ∀ h ∈ localGaloisComap j k P, V h = ρc h := fun h hh => by
    ext s t; exact hρ h hh s t
  have hρ' : ∀ h ∈ localGaloisComap j k P, (ρ' h).val = ρc h := fun h hh => by
    have hu : IsUnit (V h).det := by rw [hVc h hh]; exact hρu h hh
    simp only [ρ', dif_pos hu]
    exact hVc h hh
  have hη' : ∀ i, ∀ h ∈ localGaloisComap j k P, η' i h = ηc i h := fun i h hh => by
    ext; exact hη i h hh
  obtain ⟨hP, hD⟩ := hcurve ρ' η' hρ' hη'
  refine ⟨E, le_rfl, x', ⟨inferInstance, fun a => rfl⟩, fun o => ?_, fun i hi1 hi2 => ?_, fun δ hδ => ?_⟩
  · show ((z (algebraMap (LocalLiftingRing.OE E) A.R o) : LocalLiftingRing.OE E) : Qp p) = o
    rw [AlgHom.commutes]; rfl
  · rw [inc_rfl]
    refine hasPer_congr (fun h hh => ?_) (hP i hi1 hi2)
    show (((η' i h)⁻¹ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) • cmp i (ρ' h).val = _ • cmp i (V h)
    rw [hρ' h hh, hVc h hh]
  · have e : toL ρ' = mL V := funext fun γ => by
      by_cases hu : IsUnit (V γ).det
      · simp only [toL, mL, ρ', dif_pos hu]
      · simp only [toL, mL, ρ', dif_neg hu, map_one]
    have := hD δ hδ
    rwa [e] at this

end CurvePeriodPoint
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace CurveCharacterValue
open IntegerRingLiftMap
variable {p : ℕ} [Fact p.Prime]

theorem eta_val (hCL : CrystallineCharacterLaws p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {H : Subgroup (Γ p)} {f : ℕ}
    (hRD : RDx H f) {r m i : ℕ} {sc : LocalLiftingRing.OE E} (σR : Fin r → Rt.R) (Yi : Rt.R) (ηi : G → Rt.Rˣ) (resj : Γ p → G)
    (ηe0 : Γ p → (PadicHodge.OE E)ˣ) (Θ : Fin r → Γ p → (PadicHodge.OE E)ˣ) (wΘ : Fin r → LocalLiftingRing.OE E)
    (hηv : ∀ (E' : PadicCoeffField p) (x : Rt.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      (∀ l, ((x (σR l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
      ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ H f u
        (if 1 ≤ i ∧ i ≤ m then ((x (1 + Yi) : PadicHodge.OE E') : Qp p) / ∏ l, ((wΘ l : LocalLiftingRing.OE E) : Qp p) ^ n l else 1) ∧
        ∀ γ ∈ H, ((x ((ηi (resj γ) : Rt.Rˣ) : Rt.R) : PadicHodge.OE E') : Qp p) = (((ηe0 γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
          (∏ l, (((Θ l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) * (((u γ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p))
    (z : FramedDeformation.OPt Rt) (n : Fin r → ℤ) (hσ : ∀ l, ((z (σR l) : LocalLiftingRing.OE E) : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l)
    (hY : 1 ≤ i ∧ i ≤ m → ((z (1 + Yi) : LocalLiftingRing.OE E) : Qp p) = ∏ l, ((wΘ l : LocalLiftingRing.OE E) : Qp p) ^ n l)
    (hw : 1 ≤ i ∧ i ≤ m → ∀ l, ((wΘ l : LocalLiftingRing.OE E) : Qp p) ≠ 0) :
    ∀ γ ∈ H, ((z ((ηi (resj γ) : Rt.Rˣ) : Rt.R) : LocalLiftingRing.OE E) : Qp p) =
      (((ηe0 γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * ∏ l, (((Θ l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l := by
  obtain ⟨u, hu, hx⟩ := hηv E ((integerRingComparisonHom E).comp (z : Rt.R →+* LocalLiftingRing.OE E)) n le_rfl inferInstance
    (fun o => by show ((z (algebraMap (LocalLiftingRing.OE E) Rt.R o) : LocalLiftingRing.OE E) : Qp p) = o; rw [AlgHom.commutes]; rfl) hσ
  have h1 : (if 1 ≤ i ∧ i ≤ m then (((integerRingComparisonHom E).comp (z : Rt.R →+* LocalLiftingRing.OE E) (1 + Yi) : PadicHodge.OE E) : Qp p) /
      ∏ l, ((wΘ l : LocalLiftingRing.OE E) : Qp p) ^ n l else 1) = 1 := by
    split_ifs with hi
    · show ((z (1 + Yi) : LocalLiftingRing.OE E) : Qp p) / _ = 1
      rw [hY hi]
      exact div_self (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hw hi l))
    · rfl
  rw [h1] at hu
  have hu1 := hCL.one E H f u inferInstance hRD hu
  intro γ hγ
  have := hx γ hγ
  rw [hu1 γ hγ, Units.val_one, OneMemClass.coe_one, mul_one] at this
  exact this

theorem det_unit {E : PadicCoeffField p} {m nB : ℕ} (d : Fin nB → (PadicHodge.OE E)ˣ) (blk : Fin m → Fin nB) (M : GL (Fin m) (PadicHodge.OE E)) :
    IsUnit (Matrix.of fun s t => ((d (blk s) : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) * M.val s t).det := by
  have e : (Matrix.of fun s t => ((d (blk s) : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) * M.val s t) =
      Matrix.diagonal (fun s => ((d (blk s) : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)) * M.val := by
    ext s t; simp [Matrix.diagonal_mul]
  have e2 : ∏ s, ((d (blk s) : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) = ((∏ s, d (blk s) : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) :=
    (Units.coe_prod _ _).symm
  rw [e, Matrix.det_mul, Matrix.det_diagonal, e2]
  exact (Units.isUnit _).mul ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit)

end CurveCharacterValue
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace CurveLocalFamily
open IntegerRingLiftMap ConjugatedBlockLift
variable {p : ℕ} [Fact p.Prime]

theorem pt_alg {E : PadicCoeffField p} {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (b : FramedDeformation.OPt B) (x : LocalLiftingRing.OE E) (t : B.R) :
    b (algebraMap (LocalLiftingRing.OE E) B.R x * t) = x * b t := by
  rw [map_mul, AlgHom.commutes]; rfl

theorem norm_lt {E : PadicCoeffField p} {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) (c : ℕ) (k : ℤ) :
    ‖(((k : LocalLiftingRing.OE E) * ϖ ^ (c + 1) : LocalLiftingRing.OE E) : Qp p)‖ < 1 := by
  have h1 : ‖(((k : LocalLiftingRing.OE E) : LocalLiftingRing.OE E) : Qp p)‖ ≤ 1 := LocalLiftingRing.nle _
  have h2 : ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hϖ.1 (by omega)
  push_cast
  rw [norm_mul, norm_pow]
  calc ‖(((k : LocalLiftingRing.OE E) : LocalLiftingRing.OE E) : Qp p)‖ * ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 1)
      ≤ 1 * ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ < 1 := by rw [one_mul]; exact h2

theorem coe_zpow {E : PadicCoeffField p} (u : (PadicHodge.OE E)ˣ) (k : ℤ) :
    (((u ^ k : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = ((u : PadicHodge.OE E) : Qp p) ^ k := by
  have h1 := map_zpow (Units.map (PadicHodge.OE E).val.toRingHom.toMonoidHom) u k
  have h2 := congrArg Units.val h1
  rw [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at h2
  exact h2

theorem local_family_of_congruence {E : PadicCoeffField p} {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb} {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) {m : ℕ}
    {ρ : G → Matrix (Fin m) (Fin m) B.R}
    (h1 : ∀ g ∈ loc k P, ∀ g' ∈ loc k P, ρ (g * g') = ρ g * ρ g') (h2 : ρ 1 = 1)
    (h3 : ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N → ∀ s t,
      (ρ h - 1) s t ∈ maximalIdeal B.R ^ K)
    (h4 : ∀ h ∈ loc k P, ∀ s t, (ρ h - 1) s t ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) B.R ϖ ^ (1 + 1)}) :
    IsResiduallyTrivialLocalFamily k P ρ ∧ ∀ h ∈ loc k P, ∀ s t, (ρ h - 1) s t ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R := by
  have hg : algebraMap (LocalLiftingRing.OE E) B.R ϖ ^ 1 ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R := Ideal.mem_span_singleton_self _
  have hle : Ideal.span {algebraMap (LocalLiftingRing.OE E) B.R ϖ ^ (1 + 1)} ≤ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R := by
    rw [Ideal.span_singleton_le_iff_mem]
    have := Ideal.mul_mem_mul hg (B.lam ϖ hϖ.1)
    rwa [← pow_succ] at this
  have hI : ∀ h ∈ loc k P, ∀ s t, (ρ h - 1) s t ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R :=
    fun h hh s t => hle (h4 h hh s t)
  have hm : FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R ≤ maximalIdeal B.R :=
    Ideal.mul_le_inf.trans inf_le_right
  refine ⟨?_, hI⟩
  unfold IsResiduallyTrivialLocalFamily
  exact ⟨h1, h2, h3, fun h hh s t => hm (hI h hh s t)⟩

theorem val_pt {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {k' : Fld} {P : Ideal Zb} {j : Qb →+* Qp p}
    {m nB a : ℕ} {ρ₀ : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E)} {blk : Fin m → Fin nB}
    {Θ : Fin nB → Γ p → (PadicHodge.OE E)ˣ} {σ : B.R} {ρ : G → Matrix (Fin m) (Fin m) B.R}
    (hval : ∀ (E' : PadicCoeffField p) (x : B.R →+* PadicHodge.OE E') (n : ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      ((x σ : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n → ∀ γ ∈ localGaloisComap j k' P, ∀ s t,
        ((x (ρ (res j γ) s t) : PadicHodge.OE E') : Qp p) =
          (((Θ (blk s) γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n * ((ρ₀ γ s t : PadicHodge.OE E) : Qp p))
    (b : FramedDeformation.OPt B) (n : ℤ) (hb : ((b σ : LocalLiftingRing.OE E) : Qp p) = (p : Qp p) ^ a * n) :
    ∀ γ ∈ localGaloisComap j k' P, ∀ s t, ((b (ρ (res j γ) s t) : LocalLiftingRing.OE E) : Qp p) =
      (((Θ (blk s) γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n * ((ρ₀ γ s t : PadicHodge.OE E) : Qp p) :=
  hval E ((integerRingComparisonHom E).comp (b : B.R →+* LocalLiftingRing.OE E)) n le_rfl inferInstance
    (fun o => by show ((b (algebraMap (LocalLiftingRing.OE E) B.R o) : LocalLiftingRing.OE E) : Qp p) = o; rw [AlgHom.commutes]; rfl) hb

end CurveLocalFamily
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace CurveUnitPowers
open IntegerRingLiftMap CurveLocalFamily
variable {p : ℕ} [Fact p.Prime]

theorem pnorm : ‖(p : Qp p)‖ < 1 := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem w_ne_zero {E : PadicCoeffField p} {a : ℕ} {w : LocalLiftingRing.OE E} (hw : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ w - 1) : ((w : LocalLiftingRing.OE E) : Qp p) ≠ 0 := by
  obtain ⟨q, hq⟩ := hw
  intro h0
  have e := congrArg (fun x : LocalLiftingRing.OE E => (x : Qp p)) hq
  simp only [AddSubgroupClass.coe_sub, OneMemClass.coe_one, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    SubringClass.coe_natCast, h0, zero_sub] at e
  have n1 := congrArg norm e
  rw [norm_neg, norm_one, norm_mul, norm_pow] at n1
  have hq1 : ‖((q : LocalLiftingRing.OE E) : Qp p)‖ ≤ 1 := LocalLiftingRing.nle q
  have hp1 : ‖(p : Qp p)‖ ^ (a + 2) < 1 := pow_lt_one₀ (norm_nonneg _) pnorm (by omega)
  have : ‖(p : Qp p)‖ ^ (a + 2) * ‖((q : LocalLiftingRing.OE E) : Qp p)‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hq1) hp1
  linarith

theorem sig_mem {E : PadicCoeffField p} {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {t : B.R} (ht : t ∈ maximalIdeal B.R) (ϖ x : LocalLiftingRing.OE E) :
    algebraMap (LocalLiftingRing.OE E) B.R (ϖ * x) * t ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R := by
  have e : algebraMap (LocalLiftingRing.OE E) B.R (ϖ * x) * t = algebraMap (LocalLiftingRing.OE E) B.R ϖ ^ 1 * (algebraMap (LocalLiftingRing.OE E) B.R x * t) := by
    rw [map_mul, pow_one, mul_assoc]
  rw [e]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_left _ _ ht)

theorem prod_unit_value_eq_prod_pow (hPC : FractionalUnitPower p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {t : B.R}
    (ht : t ∈ maximalIdeal B.R) {r a c : ℕ} (ϖ sc κ₀ u : LocalLiftingRing.OE E) (n₁ : Fin r → ℕ) (w : Fin r → LocalLiftingRing.OE E)
    (hκ : (p : LocalLiftingRing.OE E) ^ a = sc * κ₀) (hsv : ϖ * u * ϖ ^ (c + 1) = sc)
    (hw : ∀ l, (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ w l - 1) :
    ∃ W : Fin r → B.Rˣ, ((∏ l, W l : B.Rˣ) : B.R) - 1 ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * maximalIdeal B.R ∧
      ∀ (b : FramedDeformation.OPt B) (k : ℤ), b t = (k : LocalLiftingRing.OE E) * ϖ ^ (c + 1) →
        ((b ((∏ l, W l : B.Rˣ) : B.R) : LocalLiftingRing.OE E) : Qp p) = ∏ l, ((w l : LocalLiftingRing.OE E) : Qp p) ^ (k * (n₁ l : ℤ)) := by
  have hex := fun l => hPC E B a (w l) (algebraMap (LocalLiftingRing.OE E) B.R (ϖ * (u * κ₀ * n₁ l)) * t) (hw l)
  choose W hW1 _ hW3 using hex
  refine ⟨W, ?_, fun b k hb => ?_⟩
  · rw [Units.coe_prod]
    refine prod_sub_one_mem _ _ _ fun l _ => ?_
    obtain ⟨q, hq⟩ := hW1 l
    rw [hq]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (sig_mem ht ϖ _))
  · rw [Units.coe_prod, map_prod]
    push_cast
    refine Finset.prod_congr rfl fun l _ => ?_
    refine hW3 l E ((integerRingComparisonHom E).comp (b : B.R →+* LocalLiftingRing.OE E)) (k * n₁ l) le_rfl inferInstance
      (fun o => by show ((b (algebraMap (LocalLiftingRing.OE E) B.R o) : LocalLiftingRing.OE E) : Qp p) = o; rw [AlgHom.commutes]; rfl) ?_
    show ((b (algebraMap (LocalLiftingRing.OE E) B.R (ϖ * (u * κ₀ * n₁ l)) * t) : LocalLiftingRing.OE E) : Qp p) = _
    rw [pt_alg, hb]
    have e : ϖ * (u * κ₀ * (n₁ l : LocalLiftingRing.OE E)) * ((k : LocalLiftingRing.OE E) * ϖ ^ (c + 1)) =
        (p : LocalLiftingRing.OE E) ^ a * ((k : LocalLiftingRing.OE E) * (n₁ l : LocalLiftingRing.OE E)) := by
      rw [hκ, ← hsv]; ring
    rw [e]
    push_cast
    ring

end CurveUnitPowers
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace CurveIdealVanishing
open IntegerRingLiftMap ConjugatedBlockLift GlobalCurveFamily CurveMapOnFamilies CurveMapSmallness CurveLocalFamily CurveRingTorsionFree CurvePeriodPoint CurveCharacterValue CurveUnitPowers
variable {p : ℕ} [Fact p.Prime]

theorem core (hCF : CurveFam p) (hDD : DiscDens p) (hDR : DiscRes p) (hPC : FractionalUnitPower p) (hCL : CrystallineCharacterLaws p)
    (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (D : FramedDeformation.GlobalLiftingData p E m) (Em Tp : Type)
    (Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp) (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) (Yc : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)) (r : ℕ)
    (ϖ sc : LocalLiftingRing.OE E) (a c : ℕ) (g : Pd.V → ℕ) (kB : Pd.V → ℕ → Sg E → ℕ) (IsA : Pd.V → Γ p → Prop)
    (lo hi : Pd.V → Γ p → ℤ) (nB : ℕ) (blk : Pd.V → Fin m → Fin nB) (θ : Pd.V → Fin nB → Γ p → (PadicHodge.OE E)ˣ)
    (ρe : Fin 2 → Pd.V → Γ p → GL (Fin m) (PadicHodge.OE E)) (ηe : Fin 2 → Pd.V → ℕ → Γ p → (PadicHodge.OE E)ˣ)
    (Θ : Pd.V → ℕ → Fin r → Γ p → (PadicHodge.OE E)ˣ) (wΘ : Pd.V → ℕ → Fin r → LocalLiftingRing.OE E) (n₁ : Fin r → ℕ)
    (y₀ y₁ : FramedDeformation.OPt D.R₀)
    (hOk : D.Ok) (polarization_condition : ¬ D.pol) (hϖ : FramedDeformation.Unif ϖ) (hPd : Pd.Ok E) (hk : Pd.k = D.L)
    (hPv : ∀ v, Pd.P v = (eV v).1.1.1)
    (hρPd : ∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = ((Yc v)⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R) *
      (if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) *
        (Yc v).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R))
    (hscd : sc ∣ (p : LocalLiftingRing.OE E) ^ a) (hsc : sc ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E)) (hc : 1 ≤ c)
    (hθ : ∀ v b, ChR (Pd.H v) (θ v b) ∧ ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((θ v b h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1)
    (hρe0 : ∀ v, Rp (Pd.H v) (fun h => (ρe 0 v h).val) ∧ (∀ h ∈ Pd.H v, ∀ s t, (ρe 0 v h).val s t ≠ 0 → blk v s = blk v t) ∧
      ∀ h ∈ Pd.H v, ∀ s t, ‖((((ρe 0 v h).val - 1) s t : PadicHodge.OE E) : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 2))
    (hρe1 : ∀ v, ∀ h ∈ Pd.H v, ∀ s t, (((ρe 1 v h).val s t : PadicHodge.OE E) : Qp p) =
      (((θ v (blk v s) h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p))
    (hwΘ : ∀ v i l, 1 ≤ i → i ≤ m → (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ wΘ v i l - 1)
    (hK : ∃ K : Set ℤ, K.Infinite ∧ ∀ k ∈ K, ∀ v (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : ℕ → Γ p → (PadicHodge.OE E)ˣ),
      (∀ h ∈ Pd.H v, ∀ s t, (((ρ h).val s t : PadicHodge.OE E) : Qp p) =
        ((((θ v (blk v s) h ^ k : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
      (∀ i, ∀ h ∈ Pd.H v, (((η i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
        (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
          ∏ l, ((((Θ v i l h ^ (k * (n₁ l : ℤ)) : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p)) →
      (∀ i, 1 ≤ i → i ≤ m → HasPer (Pd.H v) (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (g v) (kB v i)) ∧
        ∀ δ, IsA v δ → PhiModuleTheory.T.IsTauDeRham (Pd.H v) (toL ρ) δ (lo v δ) (hi v δ))
    (hy : ∀ (e : Fin 2) v, ∀ γ ∈ Pd.H v, ((Pd.ρ v (res (Pd.j v) γ)).map (if e = 0 then y₀ else y₁)).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) =
      (ρe e v γ).val.map (fun o : PadicHodge.OE E => (o : Qp p)))
    (hoff : ∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) → ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w,
      (D.ρ w h).map y₀ = (D.ρ w h).map y₁)
    (Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ιR : D.R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (σR : Fin r → Rt.R) (Y : Pd.V → ℕ → Rt.R)
    (η : Pd.V → ℕ → G → Rt.Rˣ) (dg : Fin 2 → FramedDeformation.OPt Rt) (d₀ : FramedDeformation.OPt Rt) (J₁ : Ideal Rt.R)
    (hYz : ∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → Y v i = 0)
    (hdgσ : ∀ i, dg 0 (σR i) = 0 ∧ dg 1 (σR i) = sc * (n₁ i : LocalLiftingRing.OE E))
    (hdgY : ∀ v i, 1 ≤ i → i ≤ m → dg 0 (Y v i) = 0 ∧ dg 1 (Y v i) = ∏ l, wΘ v i l ^ n₁ l - 1)
    (hdg0 : (dg 0).comp ιR = y₀) (hdg1 : (dg 1).comp ιR = y₁) (hdd : ∀ s x, dg s x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E))
    (hU : ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : Fin r → B.R) (yv : Pd.V → ℕ → B.R),
      (∀ b : B.R, (p : B.R) * b = 0 → b = 0) →
      (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, φ ((D.ρ (Sum.inl P.1) h - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ i, σv i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) →
      (∀ v i, yv v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B.R * IsLocalRing.maximalIdeal B.R) → (∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → yv v i = 0) →
      ∃! w : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, w.comp ιR = φ ∧ (∀ i, w (σR i) = σv i) ∧ ∀ v i, w (Y v i) = yv v i)
    (hηv : ∀ v i (E' : PadicCoeffField p) (x : Rt.R →+* PadicHodge.OE E') (n : Fin r → ℤ), E ≤ E' → FiniteDimensional ℚ_[p] E' → IsIdentityOnIntegers x →
      (∀ l, ((x (σR l) : PadicHodge.OE E') : Qp p) = ((sc : LocalLiftingRing.OE E) : Qp p) * n l) →
      ∃ u : Γ p → (PadicHodge.OE E')ˣ, IsUnramifiedCharWithValue₂ (Pd.H v) (Pd.f v) u
        (if 1 ≤ i ∧ i ≤ m then ((x (1 + Y v i) : PadicHodge.OE E') : Qp p) / ∏ l, ((wΘ v i l : LocalLiftingRing.OE E) : Qp p) ^ n l else 1) ∧ ∀ γ ∈ Pd.H v,
        ((x ((η v i (res (Pd.j v) γ) : Rt.Rˣ) : Rt.R) : PadicHodge.OE E') : Qp p) = (((ηe 0 v i γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
          (∏ l, (((Θ v i l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) * (((u γ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E') : Qp p))
    (hK1 : ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (f : Rt.R →ₐ[LocalLiftingRing.OE E] B.R), IsDomain B.R →
      (∀ b : B.R, b ≠ 0 → ∃ y : PolarisedDeformation.Pt B, y b ≠ 0 ∧ (∀ v, IsPeriodDeRhamPoint Rt D.L (Pd.P v) (Pd.j v) (fun h => (Pd.ρ v h).map ιR) (η v) (g v) (kB v) (IsA v) (lo v) (hi v) (y.comp f))) → J₁ ≤ RingHom.ker f) :
    ∃ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : Rt.R →ₐ[LocalLiftingRing.OE E] B.R) (b b' : FramedDeformation.OPt B), IsDomain B.R ∧ (p : B.R) ≠ 0 ∧
      J₁ ≤ RingHom.ker φ ∧ (∀ x, φ x - algebraMap (LocalLiftingRing.OE E) B.R (d₀ x) ∈ FramedDeformation.spanAlgebraMapPow ϖ c B.R) ∧
      b.comp φ = dg 0 ∧ b'.comp φ = dg 1 := by
  have fd : FiniteDimensional ℚ_[p] E := inferInstance
  obtain ⟨B₀, t, hdisc⟩ := (hDD E).1
  obtain ⟨hdom, hp0, ht, hpts, hdens⟩ := (hDD E).2 B₀ t hdisc
  have htf : ∀ b : B₀.R, (p : B₀.R) * b = 0 → b = 0 := fun b hb => (mul_eq_zero.1 hb).resolve_left hp0
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hsc
  obtain ⟨κ₀, hκ⟩ := hscd
  have hsv : ϖ * u * ϖ ^ (c + 1) = sc := by
    rw [← hu, Algebra.algebraMap_self, RingHom.id_apply]; ring
  have hϖ0 : ϖ ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at hsv
    rw [← hsv, zero_mul] at hκ
    exact p_ne_zero (eq_zero_of_pow_eq_zero hκ)
  set σc : B₀.R := algebraMap (LocalLiftingRing.OE E) B₀.R (ϖ * (u * κ₀)) * t with hσc
  have hσc1 : σc ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) B₀.R ϖ ^ 1} := by
    rw [hσc, map_mul, pow_one, mul_assoc]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hcf := fun v => hCF E B₀ Pd.k (Pd.P v) (Pd.j v) m nB a 1 ϖ (fun h => (ρe 0 v h).val) (blk v) (θ v) σc
    (hPd.ind v) hPd.fd hϖ (hρe0 v).1 (fun b => (hθ v b).1) (hρe0 v).2.1
    (fun h hh s t => ((hρe0 v).2.2 h hh s t).trans (pow_le_pow_of_le_one (norm_nonneg _) hϖ.1.le (by omega)))
    (fun b => (hθ v b).2) hσc1
  choose ρc hc1 hc2 hc3 hc4 hc5 using hcf
  set ρv : D.PlacesAboveResidueChar₂ → Bool → G → Matrix (Fin m) (Fin m) B₀.R := fun Q b => ρc (eV.symm (Q, b)) with hρv
  have hPQ : ∀ Q b, Pd.P (eV.symm (Q, b)) = Q.1.1 := fun Q b => by rw [hPv]; simp
  have hLF' : ∀ Q b, IsResiduallyTrivialLocalFamily D.L Q.1.1 (ρv Q b) ∧
      ∀ h ∈ loc D.L Q.1.1, ∀ s t, (ρv Q b h - 1) s t ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B₀.R * maximalIdeal B₀.R := fun Q b => by
    have := local_family_of_congruence hϖ (hc1 (eV.symm (Q, b))) (hc2 _) (hc3 _) (hc4 _)
    rw [hk, hPQ] at this; exact this
  have hyv0 : ∀ v, ∀ γ ∈ Pd.H v, ∀ s t, ((y₀ (Pd.ρ v (res (Pd.j v) γ) s t) : LocalLiftingRing.OE E) : Qp p) =
      (((ρe 0 v γ).val s t : PadicHodge.OE E) : Qp p) := fun v γ hγ s t => by
    simpa using congrFun (congrFun (hy 0 v γ hγ) s) t
  have hyv1 : ∀ v, ∀ γ ∈ Pd.H v, ∀ s t, ((y₁ (Pd.ρ v (res (Pd.j v) γ) s t) : LocalLiftingRing.OE E) : Qp p) =
      (((ρe 1 v γ).val s t : PadicHodge.OE E) : Qp p) := fun v γ hγ s t => by
    simpa using congrFun (congrFun (hy 1 v γ hγ) s) t
  have hsmall : ∀ v, ∀ g ∈ loc D.L (Pd.P v), ∀ s t, ‖((((Pd.ρ v g).map y₀ - 1) s t : LocalLiftingRing.OE E) : Qp p)‖ < 1 := by
    intro v g hg s t
    rw [← hk] at hg
    obtain ⟨γ, hγ, rfl⟩ := loc_surj (hPd.ind v) Pd.k g hg
    have e2 : ((((Pd.ρ v (res (Pd.j v) γ)).map y₀ - 1) s t : LocalLiftingRing.OE E) : Qp p) =
        ((((ρe 0 v γ).val - 1) s t : PadicHodge.OE E) : Qp p) := by
      by_cases hst : s = t
      · subst hst; simp [Matrix.sub_apply, hyv0 v γ hγ]
      · simp [Matrix.sub_apply, Matrix.one_apply_ne hst, hyv0 v γ hγ]
    rw [e2]
    exact ((hρe0 v).2.2 γ hγ s t).trans_lt (pow_lt_one₀ (norm_nonneg _) hϖ.1 (by omega))
  have hR := R'_small hOk hPv hρPd y₀ hsmall
  obtain ⟨φR, hφR⟩ := exists_algHom_map_eq_globalFamily hOk polarization_condition y₀ (placeBlockFrames D Pd eV Yc) ρv (fun Q b => (hLF' Q b).1) hR
  have hφsub := map_sub_one_entry_mem_ideal hOk y₀ _ ρv φR hφR _ (fun Q b => (hLF' Q b).2)
  have hWex : ∀ v i, ∃ W : Fin r → B₀.Rˣ, (1 ≤ i ∧ i ≤ m) →
      (((∏ l, W l : B₀.Rˣ) : B₀.R) - 1 ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B₀.R * maximalIdeal B₀.R ∧
        ∀ (b : FramedDeformation.OPt B₀) (k : ℤ), b t = (k : LocalLiftingRing.OE E) * ϖ ^ (c + 1) →
          ((b ((∏ l, W l : B₀.Rˣ) : B₀.R) : LocalLiftingRing.OE E) : Qp p) = ∏ l, ((wΘ v i l : LocalLiftingRing.OE E) : Qp p) ^ (k * (n₁ l : ℤ))) :=
    fun v i => by
      by_cases hi : 1 ≤ i ∧ i ≤ m
      · obtain ⟨W, h1, h2⟩ := prod_unit_value_eq_prod_pow hPC ht ϖ sc κ₀ u n₁ (wΘ v i) hκ hsv (fun l => hwΘ v i l hi.1 hi.2)
        exact ⟨W, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨fun _ => 1, fun h => absurd h hi⟩
  choose W hW using hWex
  set σv : Fin r → B₀.R := fun l => algebraMap (LocalLiftingRing.OE E) B₀.R (ϖ * (u * n₁ l)) * t with hσv
  set yv : Pd.V → ℕ → B₀.R := fun v i => if 1 ≤ i ∧ i ≤ m then ((∏ l, W v i l : B₀.Rˣ) : B₀.R) - 1 else 0 with hyv
  have hyvm : ∀ v i, yv v i ∈ FramedDeformation.spanAlgebraMapPow ϖ 1 B₀.R * maximalIdeal B₀.R := fun v i => by
    simp only [hyv]; split_ifs with hi
    exacts [(hW v i hi).1, Submodule.zero_mem _]
  have hyvz : ∀ v i, ¬ (1 ≤ i ∧ i ≤ m) → yv v i = 0 := fun v i hi => by simp only [hyv, if_neg hi]
  obtain ⟨φ₀, hφ₀, -⟩ := hU B₀ φR σv yv htf hφsub (fun l => sig_mem ht ϖ _) hyvm hyvz
  have hbpt : ∀ k : ℤ, ∃ b : FramedDeformation.OPt B₀, b t = (k : LocalLiftingRing.OE E) * ϖ ^ (c + 1) := fun k => hpts _ (norm_lt hϖ c k)
  choose bpt hbpt using hbpt
  have hbσ : ∀ k l, bpt k (σv l) = sc * (n₁ l : LocalLiftingRing.OE E) * k := fun k l => by
    show bpt k (algebraMap (LocalLiftingRing.OE E) B₀.R _ * t) = _
    rw [pt_alg, hbpt, ← hsv]; ring
  have hbσc : ∀ k, ((bpt k σc : LocalLiftingRing.OE E) : Qp p) = (p : Qp p) ^ a * k := fun k => by
    have : bpt k σc = (p : LocalLiftingRing.OE E) ^ a * k := by rw [hσc, pt_alg, hbpt, hκ, ← hsv]; ring
    rw [this]; push_cast; ring
  have hbY : ∀ k v i, 1 ≤ i ∧ i ≤ m → ((bpt k (1 + yv v i) : LocalLiftingRing.OE E) : Qp p) =
      ∏ l, ((wΘ v i l : LocalLiftingRing.OE E) : Qp p) ^ (k * (n₁ l : ℤ)) := fun k v i hi => by
    have e : 1 + yv v i = ((∏ l, W v i l : B₀.Rˣ) : B₀.R) := by simp only [hyv, if_pos hi]; ring
    rw [e]; exact (hW v i hi).2 (bpt k) k (hbpt k)
  have hbYv : ∀ k v i, 1 ≤ i ∧ i ≤ m → ((bpt k (yv v i) : LocalLiftingRing.OE E) : Qp p) =
      ∏ l, ((wΘ v i l : LocalLiftingRing.OE E) : Qp p) ^ (k * (n₁ l : ℤ)) - 1 := fun k v i hi => by
    rw [← hbY k v i hi, map_add, map_one]; push_cast; ring
  have hbρ : ∀ k v, ∀ γ ∈ Pd.H v, ∀ s t, ((bpt k (ρc v (res (Pd.j v) γ) s t) : LocalLiftingRing.OE E) : Qp p) =
      (((θ v (blk v s) γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ k * (((ρe 0 v γ).val s t : PadicHodge.OE E) : Qp p) :=
    fun k v => val_pt (hc5 v) (bpt k) k (hbσc k)
  have hρvv : ∀ v, ρv (eV v).1 (eV v).2 = ρc v := fun v => by simp [hρv]
  have hend : ∀ (k : ℤ) (y : FramedDeformation.OPt D.R₀), (∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) →
      ∀ g ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w g).map y₀ = (D.ρ w g).map y) →
      (∀ v, ∀ γ ∈ Pd.H v, ∀ s t, ((y (Pd.ρ v (res (Pd.j v) γ) s t) : LocalLiftingRing.OE E) : Qp p) =
        (((θ v (blk v s) γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ k * (((ρe 0 v γ).val s t : PadicHodge.OE E) : Qp p)) →
      (bpt k).comp φR = y := fun k y hoff' hyk => by
    refine comp_eq_point_of_map_eq hOk hPv hρPd polarization_condition y₀ ρv φR hφR (bpt k) y hoff' fun v g hg => ?_
    rw [hρvv]
    rw [← hk] at hg
    obtain ⟨γ, hγ, rfl⟩ := loc_surj (hPd.ind v) Pd.k g hg
    ext s t
    exact (hbρ k v γ hγ s t).trans (hyk v γ hγ s t).symm
  have he0 : (bpt 0).comp φR = y₀ := hend 0 y₀ (fun _ _ _ _ => rfl) fun v γ hγ s t => by
    rw [hyv0 v γ hγ s t, zpow_zero, one_mul]
  have he1 : (bpt 1).comp φR = y₁ := hend 1 y₁ hoff fun v γ hγ s t => by
    rw [hyv1 v γ hγ s t, zpow_one, hρe1 v γ hγ s t]
  have hd0 : (bpt 0).comp φ₀ = dg 0 := ext_pt hU φR σv yv hφsub (fun l => sig_mem ht ϖ _) hyvm hyvz φ₀ hφ₀ (bpt 0) (dg 0)
    (by rw [hdg0, he0]) (fun l => by rw [(hdgσ l).1, hbσ]; simp) fun v i => by
      by_cases hi : 1 ≤ i ∧ i ≤ m
      · rw [(hdgY v i hi.1 hi.2).1]
        exact Subtype.ext (by rw [hbYv 0 v i hi]; simp)
      · rw [hYz v i hi, hyvz v i hi, map_zero, map_zero]
  have hd1 : (bpt 1).comp φ₀ = dg 1 := ext_pt hU φR σv yv hφsub (fun l => sig_mem ht ϖ _) hyvm hyvz φ₀ hφ₀ (bpt 1) (dg 1)
    (by rw [hdg1, he1]) (fun l => by rw [(hdgσ l).2, hbσ]; simp) fun v i => by
      by_cases hi : 1 ≤ i ∧ i ≤ m
      · rw [(hdgY v i hi.1 hi.2).2]
        exact Subtype.ext (by rw [hbYv 1 v i hi]; push_cast; simp)
      · rw [hYz v i hi, hyvz v i hi, map_zero, map_zero]
  obtain ⟨K, hKinf, hKx⟩ := hK
  have hX : ∀ k ∈ K, ∀ v, IsPeriodDeRhamPoint Rt D.L (Pd.P v) (Pd.j v) (fun h => (Pd.ρ v h).map ιR) (η v) (g v) (kB v) (IsA v)
      (lo v) (hi v) (FramedDeformation.OPt.pt ((bpt k).comp φ₀)) := by
    intro k hkK v
    rw [← hk]
    refine periodPoint_at (fun h => (Pd.ρ v h).map ιR) (η v) (g v) (kB v) (IsA v) (lo v) (hi v) ((bpt k).comp φ₀)
      (fun γ => Matrix.of fun s t => ((θ v (blk v s) γ ^ k : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) * (ρe 0 v γ).val s t)
      (fun i γ => ηe 0 v i γ * ∏ l, Θ v i l γ ^ (k * (n₁ l : ℤ))) ?_
      (fun γ _ => det_unit (fun b => θ v b γ ^ k) (blk v) (ρe 0 v γ)) ?_ ?_
    · intro γ hγ s t
      have hres : res (Pd.j v) γ ∈ loc D.L (Pd.P v) := hk ▸ hγ
      have e1 : φ₀ (ιR (Pd.ρ v (res (Pd.j v) γ) s t)) = ρc v (res (Pd.j v) γ) s t := by
        have := congrFun (congrFun (localRep_map_eq_curveFamily hOk hPv hρPd y₀ ρv φR hφR v hres) s) t
        rw [hρvv] at this
        rw [← this, ← hφ₀.1]; rfl
      show ((bpt k (φ₀ (ιR (Pd.ρ v (res (Pd.j v) γ) s t))) : LocalLiftingRing.OE E) : Qp p) = _
      rw [e1, hbρ k v γ hγ s t]
      simp only [Matrix.of_apply, MulMemClass.coe_mul, coe_zpow]
    · intro i γ hγ
      have := eta_val hCL (hPd.emb v).rd σR (Y v i) (η v i) (res (Pd.j v)) (ηe 0 v i) (Θ v i) (wΘ v i) (hηv v i)
        ((bpt k).comp φ₀) (fun l => k * (n₁ l : ℤ))
        (fun l => by
          show ((bpt k (φ₀ (σR l)) : LocalLiftingRing.OE E) : Qp p) = _
          rw [hφ₀.2.1, hbσ]; push_cast; ring)
        (fun hi => by
          show ((bpt k (φ₀ (1 + Y v i)) : LocalLiftingRing.OE E) : Qp p) = _
          rw [map_add, map_one, hφ₀.2.2]; exact hbY k v i hi)
        (fun hi l => w_ne_zero (hwΘ v i l hi.1 hi.2)) γ hγ
      rw [this]
      simp only [Units.val_mul, Units.coe_prod, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, coe_zpow]
    · intro ρ' η' hρ' hη'
      refine hKx k hkK v ρ' η' (fun h hh s t => ?_) (fun i h hh => ?_)
      · rw [hρ' h hh]; simp only [Matrix.of_apply, MulMemClass.coe_mul]
      · rw [hη' i h hh]
        simp only [Units.val_mul, Units.coe_prod, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd]
  have hϖc : ϖ ^ (c + 1) ≠ 0 := pow_ne_zero _ hϖ0
  let ks : ℕ → ℤ := fun n => (hKinf.natEmbedding K n : ℤ)
  have hks : ∀ n, ks n ∈ K := fun n => (hKinf.natEmbedding K n).2
  have hinj : Function.Injective fun n => bpt (ks n) t := by
    intro n n' h
    simp only [hbpt] at h
    have h1 := mul_right_cancel₀ hϖc h
    have h2 : ks n = ks n' := by
      have := congrArg (fun x : LocalLiftingRing.OE E => (x : Qp p)) h1
      simp only [SubringClass.coe_intCast] at this
      exact_mod_cast this
    exact (hKinf.natEmbedding K).injective (Subtype.ext h2)
  have hJ : J₁ ≤ RingHom.ker φ₀ := hK1 B₀ φ₀ hdom fun x hx => by
    obtain ⟨n, hn⟩ := hdens (fun n => bpt (ks n)) hinj x hx
    exact ⟨FramedDeformation.OPt.pt (bpt (ks n)), fun h => hn (Subtype.ext h), fun v => hX (ks n) (hks n) v⟩
  obtain ⟨ψ, hψt, hψ⟩ := hDR E B₀ t ϖ c hdisc hϖ
  obtain ⟨b', hb'⟩ := hpts ϖ hϖ.1
  have hup : ∀ e₁ e₂ : FramedDeformation.OPt B₀, e₁ t = e₂ t → e₁ = e₂ := fun e₁ e₂ h =>
    (hdisc.up (LocalLiftingRing.integersCompleteLocal E fd) (fun v => v.elim) (fun _ => e₂ t) (fun _ => opt_max fd e₂ ht)).unique
      ⟨fun v => v.elim, fun _ => h⟩ ⟨fun v => v.elim, fun _ => rfl⟩
  have h0t : bpt 0 t = 0 := by rw [hbpt]; simp
  have e0ψ : (bpt 0).comp ψ = bpt 0 := hup _ _ (by
    show bpt 0 (ψ t) = _; rw [hψt, pt_alg, h0t, mul_zero])
  have e1ψ : b'.comp ψ = bpt 1 := hup _ _ (by
    show b' (ψ t) = _; rw [hψt, pt_alg, hb', hbpt]; push_cast; ring)
  refine ⟨B₀, ψ.comp φ₀, bpt 0, b', hdom, hp0, fun x hx => ?_, fun x => ?_, ?_, ?_⟩
  · have h0 : φ₀ x = 0 := hJ hx
    show ψ (φ₀ x) = 0
    rw [h0, map_zero]
  · have e : (ψ.comp φ₀) x - algebraMap (LocalLiftingRing.OE E) B₀.R (d₀ x) =
        (ψ (φ₀ x) - algebraMap (LocalLiftingRing.OE E) B₀.R (bpt 0 (φ₀ x))) + algebraMap (LocalLiftingRing.OE E) B₀.R (dg 0 x - d₀ x) := by
      rw [← hd0]; simp only [AlgHom.comp_apply, map_sub]; ring
    rw [e]
    refine Ideal.add_mem _ (hψ (bpt 0) h0t (φ₀ x)) ?_
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (hdd 0 x)
    rw [← hq, map_mul]
    exact Ideal.mul_mem_left _ _ (by rw [Algebra.algebraMap_self, RingHom.id_apply, map_pow]; exact Ideal.mem_span_singleton_self _)
  · rw [← AlgHom.comp_assoc, e0ψ, hd0]
  · rw [← AlgHom.comp_assoc, e1ψ, hd1]

end CurveIdealVanishing
end PeriodModule
end
