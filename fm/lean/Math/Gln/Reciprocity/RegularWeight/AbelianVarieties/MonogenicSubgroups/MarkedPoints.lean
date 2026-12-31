import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.TorsionRigidity
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.LocalTheorem
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.GL4Generation
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.IsogenyTransport
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.OrderLemma
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.KernelOrder
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.FirstOrderPoints
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf HasBoundedDenominators)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace MarkedPointsHomExtensionality
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c)

theorem hom_ext_of_marked_points {p : R.P} {g' : ℕ} {Y : AbS c.κ g'} (f f' : Hom (R.u p).X Y)
    (h : ∀ y, Hom.app f _ (R.sp p y) = Hom.app f' _ (R.sp p y)) : f = f' := by
  have key : ∀ (n : ℕ) (x : (R.u p).X.P c.κ), 0 < n → n • x = 0 → Hom.app (f - f') _ x = 0 := by
    intro n x hn hx
    obtain ⟨y, rfl⟩ := R.specializationSurjTorsion p n x hn hx
    rw [Hom.app_sub, h, sub_self]
  have hq : ∃ q : ℕ, q.Prime ∧ (q : c.κ) ≠ 0 := by
    by_cases h2' : (2 : c.κ) = 0
    · refine ⟨3, Nat.prime_three, ?_⟩
      have e3 : ((3 : ℕ) : c.κ) = 2 + 1 := by norm_num
      rw [e3, h2', zero_add]; exact one_ne_zero
    · exact ⟨2, Nat.prime_two, by exact_mod_cast h2'⟩
  obtain ⟨q, hqp, hq0⟩ := hq
  have := _root_.UnitaryShimuraModels.AbelianSchemeRigidity.rigid_tor c.κ _ _ _ _ (f - f') q hqp hq0 fun n x hx =>
    key (q ^ (n + 1)) x (pow_pos hqp.pos _) (by rw [pow_succ', mul_smul, hx, smul_zero])
  exact sub_eq_zero.1 this

theorem comp_eq {p q Q : R.P} {a : c.ι} {g δ : LocalGL₃ (c.v a)} {m : ℕ} {φ : Hom (R.u p).X (R.u q).X}
    {ψ : Hom (R.u q).X (R.u Q).X} {φ₂ : Hom (R.u p).X (R.u Q).X}
    (h1 : ∀ y, Hom.app φ _ (R.sp p ((c.lw a).inc g • y)) = R.sp q (c.L.l ^ m • y))
    (h2 : ∀ y, Hom.app ψ _ (R.sp q ((c.lw a).inc δ • y)) = R.sp Q (c.L.l ^ 1 • y))
    (h3 : ∀ y, Hom.app φ₂ _ (R.sp p ((c.lw a).inc (g * δ) • y)) = R.sp Q (c.L.l ^ (m + 1) • y)) :
    Hom.comp ψ φ = φ₂ := by
  apply hom_ext_of_marked_points R
  intro y
  obtain ⟨z, rfl⟩ : ∃ z, y = (c.lw a).inc (g * δ) • z := ⟨_, (smul_inv_smul _ y).symm⟩
  have hc : c.L.l ^ m • ((c.lw a).inc δ • z) = (c.lw a).inc δ • (c.L.l ^ m • z) :=
    (smul_comm ((c.lw a).inc δ) (c.L.l ^ m) z).symm
  rw [h3, Hom.comp_app, map_mul, mul_smul, h1, hc, h2, ← mul_smul, ← pow_add, add_comm]

theorem comp_comm {p q q₂ P : R.P} {a a' : c.ι} {g : LocalGL₃ (c.v a)} {δ : LocalGL₃ (c.v a')} {m : ℕ}
    {φ : Hom (R.u p).X (R.u q).X} {ψ : Hom (R.u q).X (R.u P).X} {χ : Hom (R.u p).X (R.u q₂).X}
    {φ₃ : Hom (R.u q₂).X (R.u P).X}
    (h1 : ∀ y, Hom.app φ _ (R.sp p ((c.lw a).inc g • y)) = R.sp q (c.L.l ^ m • y))
    (h2 : ∀ y, Hom.app ψ _ (R.sp q ((c.lw a').inc δ • y)) = R.sp P (c.L.l ^ 1 • y))
    (h3 : ∀ y, Hom.app χ _ (R.sp p ((c.lw a').inc δ • y)) = R.sp q₂ (c.L.l ^ 1 • y))
    (h4 : ∀ y, Hom.app φ₃ _ (R.sp q₂ ((c.lw a).inc g • y)) = R.sp P (c.L.l ^ m • y))
    (hc : ∀ y : c.D.V, (c.lw a).inc g • (c.lw a').inc δ • y = (c.lw a').inc δ • (c.lw a).inc g • y) :
    Hom.comp ψ φ = Hom.comp φ₃ χ := by
  apply hom_ext_of_marked_points R
  intro y
  obtain ⟨z, rfl⟩ : ∃ z : c.D.V, y = (c.lw a).inc g • (c.lw a').inc δ • z :=
    ⟨((c.lw a').inc δ)⁻¹ • ((c.lw a).inc g)⁻¹ • y, by rw [smul_inv_smul, smul_inv_smul]⟩
  have s1 : c.L.l ^ m • ((c.lw a').inc δ • z) = (c.lw a').inc δ • (c.L.l ^ m • z) :=
    (smul_comm ((c.lw a').inc δ) (c.L.l ^ m) z).symm
  have s2 : c.L.l ^ 1 • ((c.lw a).inc g • z) = (c.lw a).inc g • (c.L.l ^ 1 • z) :=
    (smul_comm ((c.lw a).inc g) (c.L.l ^ 1) z).symm
  rw [Hom.comp_app, Hom.comp_app, h1, hc, h3, s1, s2, h2, h4, smul_smul, smul_smul, mul_comm]

theorem cancel_red {p q : R.P} {a : c.ι} {g : LocalGL₃ (c.v a)} {m : ℕ} {φ : Hom (R.u p).X (R.u q).X} {g' : ℕ}
    {Y : AbS c.κ g'} (A B : Hom (R.u q).X Y)
    (h1 : ∀ y, Hom.app φ _ (R.sp p ((c.lw a).inc g • y)) = R.sp q (c.L.l ^ m • y))
    (h : Hom.comp A φ = Hom.comp B φ) : A = B := by
  apply hom_ext_of_marked_points R
  intro z
  have hl : ((c.L.l ^ m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero _ c.lne
  have e : z = c.L.l ^ m • ((((c.L.l ^ m : ℕ) : ℚ))⁻¹ • z) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hl]
  rw [e, ← h1, ← Hom.comp_app, h, Hom.comp_app]

theorem bounded_mul_succ {a : c.ι} {g δ : LocalGL₃ (c.v a)} {m : ℕ} (hg : HasBoundedDenominators c.L.l m g) (hδ : HasBoundedDenominators c.L.l 1 δ) :
    HasBoundedDenominators c.L.l (m + 1) (g * δ) := by
  have key : ∀ (s t : ℕ) (A B : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew c.E (c.v a))),
      (∀ i j, Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ s * A i j) ≤ 1) →
      (∀ i j, Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ t * B i j) ≤ 1) →
      ∀ i j, Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ (s + t) * (A * B) i j) ≤ 1 := by
    intro s t A B hA hB i j
    have := UnitarySimilitudeShimura.B1.isIntegralLocalMatrix_mul (a := (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ s • A) (b := (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ t • B)
      (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact hA i j)
      (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact hB i j) i j
    rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, Matrix.smul_apply, smul_eq_mul] at this
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [Units.val_mul]; exact key m 1 _ _ hg.1 hδ.1 i j
  · rw [mul_inv_rev, Units.val_mul, add_comm]
    exact key 1 m _ _ hδ.2 hg.2 i j
theorem v_l_le (a : c.ι) : Valued.v (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ≤ 1 := by
  rw [(c.lw a).deg.2]; exact le_of_lt JumpCoordinateCovering.exp_lt

theorem vertex_matrix_bounded_one (a : c.ι) (b : ℕ) : HasBoundedDenominators c.L.l 1 (c.dl a b) := by
  have hl : (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ≠ 0 := JumpCoordinateCovering.l_ne' (c.lw a).deg
  constructor
  · intro i j
    simp only [AllPlacesAboveLSetting.dl, dlt, diagonalPrimePowers, pow_one]
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq]
      split_ifs
      · simp [v_l_le]
      · rw [zpow_one, map_mul]
        exact mul_le_one' (v_l_le a) (v_l_le a)
    · rw [Matrix.diagonal_apply_ne _ h]; simp
  · intro i j
    simp only [AllPlacesAboveLSetting.dl, dlt, diagonalPrimePowers, pow_one]
    by_cases h : i = j
    · subst h
      show Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) * (Matrix.diagonal fun i : Fin (2 * Rank.r) =>
        (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ (-(if i.val < b then (0 : ℤ) else 1))) i i) ≤ 1
      rw [Matrix.diagonal_apply_eq]
      split_ifs
      · simp [v_l_le]
      · rw [zpow_neg_one, mul_inv_cancel₀ hl, map_one]
    · show Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) * (Matrix.diagonal fun i : Fin (2 * Rank.r) =>
        (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ (-(if i.val < b then (0 : ℤ) else 1))) i j) ≤ 1
      rw [Matrix.diagonal_apply_ne _ h]; simp


end MarkedPointsHomExtensionality
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf IsRed IsPrimaryPointsMarking HasBoundedDenominators SameInv)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace VertexIsogenyReduction

theorem closed_point_eq_of_image_eq {c : Cy} {C : SmallScheme₄} {f : C ⟶ Sp c.O₀} (M : ModelBaseChange₃ c f) (x x' : M.A.SpecialFibrePoints₂) (h : M.uq x = M.uq x') : x = x' :=
  Subtype.ext (M.sq.hom_ext h (by rw [x.2, x'.2]))

theorem red_comp_structure_eq_closed_point {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (y : M.A.Pt) :
    M.uq y.red ≫ X.toXL₀.f = spm c.sκ := by
  show ((spm (residue c.𝒪) ≫ y.1) ≫ M.b) ≫ X.toXL₀.f = _
  rw [Category.assoc, Category.assoc, M.sq.w, ← Category.assoc y.1, y.2, Category.id_comp]
  exact (specMap_comp₂₈ _ _).symm


section homs
variable {c : AllPlacesAboveLSetting} {T : Type} [CommRing T]
theorem linear_hom_comp₂ {u u' u'' : NaiveModuliObject c.i T} {f : Hom u.X u'.X} {g : Hom u'.X u''.X} (hf : IsOrderLinearHom u.ι u'.ι f)
    (hg : IsOrderLinearHom u'.ι u''.ι g) : IsOrderLinearHom u.ι u''.ι (Hom.comp g f) := by
  intro b
  rw [Hom.comp_assoc, hf b, ← Hom.comp_assoc, hg b, Hom.comp_assoc]
theorem mult_comp {u u' u'' : NaiveModuliObject c.i T} {f : Hom u.X u'.X} {g : Hom u'.X u''.X} (hf : IwahoriModel.Mult (pcl u) (pcl u') f 1)
    (hg : IwahoriModel.Mult (pcl u') (pcl u'') g 1) : IwahoriModel.Mult (pcl u) (pcl u'') (Hom.comp g f) 1 := by
  intro S s x y
  rw [Hom.comp_app, Hom.comp_app, hg, hf, one_smul]
theorem lvl_comp {u u' u'' : NaiveModuliObject c.i T} {f : Hom u.X u'.X} {g : Hom u'.X u''.X} {m n : ℕ} (hf : Lvl m u u' f)
    (hg : Lvl n u' u'' g) : Lvl (m * n) u u'' (Hom.comp g f) := by
  refine ⟨fun j => ?_, fun s => ?_⟩
  · rw [Hom.comp_app, hf.1 j, map_nsmul, hg.1 j, mul_smul]
  · rw [Hom.comp_app, hf.2 s, map_nsmul, hg.2 s, mul_smul]
end homs



section sims
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c) {Jf : c.ι → Finset ℕ}

abbrev reductionSystemAt (a : c.ι) : IwahoriModel.ReductionSystem c.κ c.D.g c.L (c.w a) (c.v a) c.i.t where
  P := R.P
  act p g := R.mv p a g
  act_one p := by show R.act p (Pi.mulSingle a 1) = p; rw [Pi.mulSingle_one, R.act_one]
  act_mul p x y := by simp only [GoodReductionInfiniteLevelPoints.mv]; rw [← R.act_mul, ← Pi.mulSingle_mul]
  ob p := toAbelianSchemeWithAction (R.u p)
  c p := pcl (R.u p)
  pol := R.pol
  rk := R.rk
  s₁ p := (R.sp p).comp (c.lw a).ι₁
  s₂ p := (R.sp p).comp (c.lw a).ι₂
  sp₁ p := R.sp₁ p a
  sp₂ p := R.sp₂ p a
  isog p δ r h := (R.isog p a δ r h).imp fun _ h => h.red

def SimBy (a : c.ι) (p p' : R.P) (θ : Hom (R.u p).X (R.u p').X) : Prop := IsIso (Hom.m θ) ∧ IsOrderLinearHom (R.u p).ι (R.u p').ι θ ∧
  IwahoriModel.Mult (pcl (R.u p)) (pcl (R.u p')) θ 1 ∧ Lvl 1 (R.u p) (R.u p') θ ∧
  (∀ y, Hom.app θ _ (R.sp p ((c.lw a).ι₁ y)) = R.sp p' ((c.lw a).ι₁ y) ∧
    Hom.app θ _ (R.sp p ((c.lw a).ι₂ y)) = R.sp p' ((c.lw a).ι₂ y)) ∧
  ∀ a', a' ≠ a → ∀ b, 1 ≤ b → b < 2 * Rank.r → ∀ φ φ', R.Red p a' 1 (c.dl a' b) φ → R.Red p' a' 1 (c.dl a' b) φ' →
    c.L.Eqv (c.w a') (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := toAbelianSchemeWithAction (R.u _)) (Y₂ := toAbelianSchemeWithAction (R.u _)) φ (Hom.comp φ' θ)

theorem sim_iff (a : c.ι) (p p' : R.P) : R.Sim a p p' ↔ ∃ θ, SimBy R a p p' θ := Iff.rfl

theorem l_ne0 (a : c.ι) : (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ≠ 0 := by
  intro h0
  have h := (c.lw a).deg.2
  rw [h0, map_zero] at h
  exact WithZero.coe_ne_zero h.symm

theorem vertex_matrix_zero_mulVec (a : c.ι) (y : VLf (c.v a)) : (c.dl a 0).val.mulVec y = (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) • y := by
  funext i
  simp [AllPlacesAboveLSetting.dl, dlt, diagonalPrimePowers, Matrix.mulVec_diagonal]

theorem lattice_mul_vertex_matrix_zero (a : c.ι) (g : LocalGL₃ (c.v a)) : UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) (g * c.dl a 0) =
    (fun x => (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) • x) '' UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) g := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g.val.mulVec y, ⟨y, hy, rfl⟩, by rw [Units.val_mul, ← Matrix.mulVec_mulVec, vertex_matrix_zero_mulVec, Matrix.mulVec_smul]⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by rw [Units.val_mul, ← Matrix.mulVec_mulVec, vertex_matrix_zero_mulVec, Matrix.mulVec_smul]⟩

theorem sameInv0 (a : c.ι) (W₁ W₂ : Subs (c.v a)) (g g' : LocalGL₃ (c.v a))
    (h : SameInv W₁ W₂ (g * c.dl a 0) (g' * c.dl a 0)) : SameInv W₁ W₂ g g' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl := l_ne0 a
  have finj : Function.Injective (fun x : VLf (c.v a) => (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) • x) := smul_right_injective _ hl
  have hW : (fun x : VLf (c.v a) => (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) • x) '' (W₁ : Set (VLf (c.v a))) = W₁ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact W₁.smul_mem _ hy
    · intro hx
      exact ⟨(c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a))⁻¹ • x, W₁.smul_mem _ hx, smul_inv_smul₀ hl x⟩
  refine ⟨?_, ?_, ?_⟩
  · apply Set.image_injective.2 finj
    rw [Set.image_inter finj, Set.image_inter finj, hW, ← lattice_mul_vertex_matrix_zero, ← lattice_mul_vertex_matrix_zero]
    exact h1
  · have hq : Function.Injective (fun z : VLf (c.v a) ⧸ W₂ => (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) • z) :=
      smul_right_injective _ hl
    apply Set.image_injective.2 hq
    rw [Set.image_image, Set.image_image]
    have e : ∀ S : Set (VLf (c.v a)), (fun y => (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) • W₂.mkQ y) '' S =
        W₂.mkQ '' ((fun x => (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) • x) '' S) := by
      intro S; rw [Set.image_image]; simp only [map_smul]
    rw [e, e, ← lattice_mul_vertex_matrix_zero, ← lattice_mul_vertex_matrix_zero]
    exact h2
  · have hD : Valued.v (c.dl a 0).val.det ≠ 0 := by
      rw [Ne, map_eq_zero]
      have := (Units.map Matrix.detMonoidHom (c.dl a 0)).ne_zero
      simpa using this
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul] at h3
    exact mul_right_cancel₀ hD h3

theorem homInv {T : Type} [CommRing T] {u u' : NaiveModuliObject c.i T} (θ : Hom u.X u'.X) (hθ : IsIso (Hom.m θ)) :
    ∃ θi : Hom u'.X u.X, Hom.comp θi θ = Hom.id _ ∧ Hom.comp θ θi = Hom.id _ := by
  have := hθ
  exact ⟨InversePointMap.inverseHom θ, InversePointMap.inverseHom_comp θ, InversePointMap.comp_inverseHom θ⟩

theorem linear_hom_inv {T : Type} [CommRing T] {u u' : NaiveModuliObject c.i T} {θ : Hom u.X u'.X} {θi : Hom u'.X u.X}
    (h1 : Hom.comp θi θ = Hom.id _) (h2 : Hom.comp θ θi = Hom.id _) (hl : IsOrderLinearHom u.ι u'.ι θ) : IsOrderLinearHom u'.ι u.ι θi := by
  intro b
  calc Hom.comp θi (End.h (u'.ι b)) = Hom.comp θi (Hom.comp (End.h (u'.ι b)) (Hom.comp θ θi)) := by
        rw [h2, Hom.comp_id]
    _ = Hom.comp (Hom.comp θi θ) (Hom.comp (End.h (u.ι b)) θi) := by
        rw [← Hom.comp_assoc (End.h (u'.ι b)), ← hl b, Hom.comp_assoc, Hom.comp_assoc]
    _ = _ := by rw [h1, Hom.id_comp]

set_option maxHeartbeats 1000000 in
theorem isoEx (h : ModuliProblemHypotheses) (hd : DK) (hw : InfiniteLevelSubspacesExist) (hq : FactorizationOfReductionSystem) (a : c.ι) (p p' : R.P) (g g' : LocalGL₃ (c.v a))
    (θ : Hom (R.u p).X (R.u p').X) (hθ : SimBy R a p p' θ) (hb : R.Blk p a)
    (hs0 : SameInv (R.W₁ p a) (R.W₂ p a) g g') (m : ℕ) (hB : HasBoundedDenominators c.L.l m g) (hB' : HasBoundedDenominators c.L.l m g')
    (φ : Hom (R.u p).X (R.u (R.mv p a g)).X)
    (φ' : Hom (R.u p').X (R.u (R.mv p' a g')).X) (hφ : R.Red p a m g φ) (hφ' : R.Red p' a m g' φ') :
    IwahoriModel.IsoBy (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := toAbelianSchemeWithAction (R.u (R.mv p a g))) (Y₂ := toAbelianSchemeWithAction (R.u (R.mv p' a g')))
      (pcl (R.u (R.mv p a g))) (pcl (R.u (R.mv p' a g'))) φ (Hom.comp φ' θ) := by
  have hW := (hw c R).sim a p p' ((sim_iff R a p p').2 ⟨θ, hθ⟩)
  obtain ⟨hθi, hθl, hθm, -, hθs, -⟩ := hθ
  obtain ⟨θi, hi1, hi2⟩ := homInv θ hθi
  have hl0 := IwahoriModel.IsogenyCorrespondence.StrataLocallyClosedEquations.l_zero c.toCy
  have hQp := hd.rsysQ _ _ c.L _ c.κ c.E (c.v a) (c.w a) c.i.t (reductionSystemAt R a) hl0 (c.lw a).deg c.ht p
  have rw1 := fun q => h.rsysW _ _ c.L _ c.κ c.E (c.v a) (c.w a) c.i.t (reductionSystemAt R a) hl0 (c.lw a).deg c.ht q
  obtain ⟨d, hd1⟩ := IwahoriModel.AdelicLattices.AdaptedLatticeKernels.exists_val (c.lw a).deg.2 hB
  have hd2 : Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ (2 * Rank.r * m) * (g'⁻¹).val.det) = WithZero.exp (-(d : ℤ)) := by
    rw [← hd1, map_mul, map_mul, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.v_inv_det, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.v_inv_det, hs0.2.2]
  have S : IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.IsoSq (X₀ := toAbelianSchemeWithAction (R.u p')) (Y₀ := toAbelianSchemeWithAction (R.u (R.mv p' a g'))) (X := toAbelianSchemeWithAction (R.u p))
      (Y := toAbelianSchemeWithAction (R.u (R.mv p' a g'))) θi θ (Hom.id _) (Hom.id _) φ' (Hom.comp φ' θ) :=
    { i1 := hi2, i2 := hi1, j1 := Hom.comp_id _, j2 := Hom.comp_id _, lin := linear_hom_inv hi1 hi2 hθl,
      lin' := fun b => by rw [Hom.comp_id, Hom.id_comp]
      sq := by rw [Hom.comp_assoc, hi2, Hom.comp_id, Hom.id_comp] }
  have hM : IwahoriModel.Mult (pcl (R.u p)) (pcl (R.u (R.mv p' a g'))) (Hom.comp φ' θ) (c.L.l ^ (2 * m)) := by
    intro T s x y
    rw [Hom.comp_app, Hom.comp_app, hφ'.red.atPlace₃.mult, hθm, one_smul]
  have atw2 := S.atPlace₃ c.L hφ'.red.atPlace₃ hM
  have dg2 := S.dg IwahoriModel.degreeAtPlaceCalculus_holds IwahoriModel.divisibilityAtPlaceCalculus_holds c.L (IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.IsoSq.isQ_of_atPlace c.L hφ'.red.atPlace₃) (hφ'.red.dg d hd2).1
  refine hq c.D.O c.D.I c.L c.D.g c.κ hl0 c.E (c.v a) (c.w a) c.i.t (reductionSystemAt R a) (c.lw a).deg p m
    (toAbelianSchemeWithAction (R.u (R.mv p a g))) (toAbelianSchemeWithAction (R.u (R.mv p' a g'))) (pcl (R.u (R.mv p a g))) (pcl (R.u (R.mv p' a g'))) φ
    (Hom.comp φ' θ) d c.ht (R.pol _) (R.pol _) hφ.red.atPlace₃ atw2 ?_ ?_ (hφ.red.dg d hd1).1 dg2 ?_
  · rw [hQp.1]
    have h1 : Module.finrank (DefiniteUnitaryGroup.Ew c.E (c.v a)) ((reductionSystemAt R a).W₂ p) ≤ Rank.r + 1 := hb.1
    exact Nat.pow_le_pow_right c.L.prime.pos (by omega)
  · rw [hQp.2.1]
    have h2 : Rank.r ≤ Module.finrank (DefiniteUnitaryGroup.Ew c.E (c.v a)) ((reductionSystemAt R a).W₁ p) + 1 := hb.2
    exact Nat.pow_le_pow_right c.L.prime.pos (by omega)
  · rintro x (hx | hx)
    · obtain ⟨n, hn, -⟩ := id hx
      obtain ⟨y, -, rfl⟩ := (R.sp₁ p a).surj n x hx hn
      have e : Hom.app θ _ (((R.sp p).comp (c.lw a).ι₁) y) = ((R.sp p').comp (c.lw a).ι₁) y := (hθs y).1
      rw [Hom.comp_app, e, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₁ (S := reductionSystemAt R a) hφ.red ((rw1 (R.mv p a g)).2.1) ((rw1 p).1 g).2,
        IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₁ (S := reductionSystemAt R a) (p := p') hφ'.red ((rw1 (R.mv p' a g')).2.1) ((rw1 p').1 g').2]
      change _ ↔ (R.W₂ p' a).mkQ _ ∈ (R.W₂ p' a).mkQ '' _
      rw [← hW.2, ← hs0.2.1]
      rfl
    · obtain ⟨n, hn, -⟩ := id hx
      obtain ⟨y, -, rfl⟩ := (R.sp₂ p a).surj n x hx hn
      have e : Hom.app θ _ (((R.sp p).comp (c.lw a).ι₂) y) = ((R.sp p').comp (c.lw a).ι₂) y := (hθs y).2
      rw [Hom.comp_app, e, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₂ (S := reductionSystemAt R a) hφ.red ((rw1 (R.mv p a g)).2.2.1),
        IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₂ (S := reductionSystemAt R a) (p := p') hφ'.red ((rw1 (R.mv p' a g')).2.2.1)]
      have hU' := ((rw1 p').1 g').1
      change _ = (R.W₁ p' a).comap _ at hU'
      rw [← hW.1] at hU'
      exact IwahoriModel.AdelicLattices.AdaptedLatticeKernels.dual_same ((rw1 p).1 g).1 hU' hs0.1 _
set_option maxHeartbeats 1000000 in
theorem eqvSame (h : ModuliProblemHypotheses) (hd : DK) (hw : InfiniteLevelSubspacesExist) (hq : FactorizationOfReductionSystem) (a : c.ι) (p p' : R.P) (g g' : LocalGL₃ (c.v a))
    (θ : Hom (R.u p).X (R.u p').X) (hθ : SimBy R a p p' θ) (hb : R.Blk p a) (b : ℕ)
    (hI : SameInv (R.W₁ p a) (R.W₂ p a) (g * c.dl a b) (g' * c.dl a b)) (m : ℕ) (hB : HasBoundedDenominators c.L.l m g)
    (hB' : HasBoundedDenominators c.L.l m g') (φ : Hom (R.u p).X (R.u (R.mv p a g)).X) (φ' : Hom (R.u p').X (R.u (R.mv p' a g')).X)
    (hφ : R.Red p a m g φ) (hφ' : R.Red p' a m g' φ') (η : Hom (R.u (R.mv p a g)).X (R.u (R.mv p' a g')).X)
    (he : Hom.comp η φ = Hom.comp φ' θ)
    (ψ : Hom (R.u (R.mv p a g)).X (R.u (R.mv (R.mv p a g) a (c.dl a b))).X)
    (ψ' : Hom (R.u (R.mv p' a g')).X (R.u (R.mv (R.mv p' a g') a (c.dl a b))).X)
    (hψ : R.Red (R.mv p a g) a 1 (c.dl a b) ψ) (hψ' : R.Red (R.mv p' a g') a 1 (c.dl a b) ψ') :
    c.L.Eqv (c.w a) (X := toAbelianSchemeWithAction (R.u (R.mv p a g))) (Y₁ := toAbelianSchemeWithAction (R.u _)) (Y₂ := toAbelianSchemeWithAction (R.u _)) ψ (Hom.comp ψ' η) := by
  have e1 : R.mv (R.mv p a g) a (c.dl a b) = R.mv p a (g * c.dl a b) := by
    simp only [GoodReductionInfiniteLevelPoints.mv]; rw [← R.act_mul, ← Pi.mulSingle_mul]
  have e2 : R.mv (R.mv p' a g') a (c.dl a b) = R.mv p' a (g' * c.dl a b) := by
    simp only [GoodReductionInfiniteLevelPoints.mv]; rw [← R.act_mul, ← Pi.mulSingle_mul]
  have hB2 := MarkedPointsHomExtensionality.bounded_mul_succ hB (MarkedPointsHomExtensionality.vertex_matrix_bounded_one a b)
  have hB2' := MarkedPointsHomExtensionality.bounded_mul_succ hB' (MarkedPointsHomExtensionality.vertex_matrix_bounded_one a b)
  obtain ⟨φ₂, hφ₂⟩ := R.isog p a (g * c.dl a b) (m + 1) hB2
  obtain ⟨φ₂', hφ₂'⟩ := R.isog p' a (g' * c.dl a b) (m + 1) hB2'
  obtain ⟨η₂, hη₂i, -, -, he₂⟩ := isoEx R h hd hw hq a p p' _ _ θ hθ hb hI (m + 1) hB2 hB2' φ₂ φ₂' hφ₂ hφ₂'
  unfold GoodReductionInfiniteLevelPoints.Red at hψ hψ'
  generalize hQ : R.mv (R.mv p a g) a (c.dl a b) = Q at ψ hψ ⊢
  generalize hQ' : R.mv (R.mv p' a g') a (c.dl a b) = Q' at ψ' hψ' ⊢
  obtain rfl : Q = R.mv p a (g * c.dl a b) := hQ ▸ e1
  obtain rfl : Q' = R.mv p' a (g' * c.dl a b) := hQ' ▸ e2
  have c1 : Hom.comp ψ φ = φ₂ := MarkedPointsHomExtensionality.comp_eq R hφ.pin hψ.pin hφ₂.pin
  have c2 : Hom.comp ψ' φ' = φ₂' := MarkedPointsHomExtensionality.comp_eq R hφ'.pin hψ'.pin hφ₂'.pin
  have key : Hom.comp η₂ ψ = Hom.comp ψ' η := by
    refine MarkedPointsHomExtensionality.cancel_red R _ _ hφ.pin ?_
    simp only [Hom.comp_assoc]
    rw [c1, he₂, he, ← Hom.comp_assoc, c2]
  rw [← key]
  obtain ⟨η₂i, i1, -⟩ := homInv η₂ hη₂i
  refine ⟨IwahoriModel.FrobeniusTypeIsogeny.dvdAt_comp_self (L := c.L) (u := c.w a) (X := toAbelianSchemeWithAction (R.u (R.mv p a g)))
    (Y := toAbelianSchemeWithAction (R.u (R.mv p a (g * c.dl a b)))) (Y₁ := toAbelianSchemeWithAction (R.u (R.mv p' a (g' * c.dl a b)))) ψ η₂, ?_⟩
  have := IwahoriModel.FrobeniusTypeIsogeny.dvdAt_comp_self (L := c.L) (u := c.w a) (X := toAbelianSchemeWithAction (R.u (R.mv p a g)))
    (Y := toAbelianSchemeWithAction (R.u (R.mv p' a (g' * c.dl a b)))) (Y₁ := toAbelianSchemeWithAction (R.u (R.mv p a (g * c.dl a b)))) (Hom.comp η₂ ψ) η₂i
  rwa [← Hom.comp_assoc, i1, Hom.id_comp] at this

set_option maxHeartbeats 1000000 in
theorem eqvOff (a a' : c.ι) (ha : a' ≠ a) (p p' : R.P) (g g' : LocalGL₃ (c.v a))
    (θ : Hom (R.u p).X (R.u p').X) (hθ : SimBy R a p p' θ) (b : ℕ) (hb1 : 1 ≤ b) (hb2 : b < 2 * Rank.r) (m : ℕ)
    (hB : HasBoundedDenominators c.L.l m g) (hB' : HasBoundedDenominators c.L.l m g') (φ : Hom (R.u p).X (R.u (R.mv p a g)).X)
    (φ' : Hom (R.u p').X (R.u (R.mv p' a g')).X)
    (hφ : R.Red p a m g φ) (hφ' : R.Red p' a m g' φ') (η : Hom (R.u (R.mv p a g)).X (R.u (R.mv p' a g')).X)
    (he : Hom.comp η φ = Hom.comp φ' θ)
    (ψ : Hom (R.u (R.mv p a g)).X (R.u (R.mv (R.mv p a g) a' (c.dl a' b))).X)
    (ψ' : Hom (R.u (R.mv p' a g')).X (R.u (R.mv (R.mv p' a g') a' (c.dl a' b))).X)
    (hψ : R.Red (R.mv p a g) a' 1 (c.dl a' b) ψ) (hψ' : R.Red (R.mv p' a g') a' 1 (c.dl a' b) ψ') :
    c.L.Eqv (c.w a') (X := toAbelianSchemeWithAction (R.u (R.mv p a g))) (Y₁ := toAbelianSchemeWithAction (R.u _)) (Y₂ := toAbelianSchemeWithAction (R.u _)) ψ (Hom.comp ψ' η) := by
  have hcm : ∀ (x : LocalGL₃ (c.v a)) (y : LocalGL₃ (c.v a')),
      Pi.mulSingle a x * Pi.mulSingle a' y = (Pi.mulSingle a' y * Pi.mulSingle a x : GG c.v) :=
    fun x y => (Pi.mulSingle_commute (f := fun i => LocalGL₃ (c.v i)) (Ne.symm ha) x y).eq
  have e1 : R.mv (R.mv p a' (c.dl a' b)) a g = R.mv (R.mv p a g) a' (c.dl a' b) := by
    simp only [GoodReductionInfiniteLevelPoints.mv]; rw [← R.act_mul, ← R.act_mul, hcm]
  have e2 : R.mv (R.mv p' a' (c.dl a' b)) a g' = R.mv (R.mv p' a g') a' (c.dl a' b) := by
    simp only [GoodReductionInfiniteLevelPoints.mv]; rw [← R.act_mul, ← R.act_mul, hcm]
  have hc : ∀ (x : LocalGL₃ (c.v a)) (y : c.D.V), (c.lw a).inc x • (c.lw a').inc (c.dl a' b) • y =
      (c.lw a').inc (c.dl a' b) • (c.lw a).inc x • y := fun x y => by
    rw [← mul_smul, ← mul_smul, ← c.inc_one, ← c.inc_one, ← map_mul, ← map_mul, hcm]
  obtain ⟨χ, hχ⟩ := R.isog p a' (c.dl a' b) 1 (MarkedPointsHomExtensionality.vertex_matrix_bounded_one a' b)
  obtain ⟨χ', hχ'⟩ := R.isog p' a' (c.dl a' b) 1 (MarkedPointsHomExtensionality.vertex_matrix_bounded_one a' b)
  obtain ⟨φ₃, hφ₃⟩ := R.isog (R.mv p a' (c.dl a' b)) a g m hB
  obtain ⟨φ₃', hφ₃'⟩ := R.isog (R.mv p' a' (c.dl a' b)) a g' m hB'
  unfold GoodReductionInfiniteLevelPoints.Red at hψ hψ'
  generalize hQ : R.mv (R.mv p a g) a' (c.dl a' b) = Q at ψ hψ ⊢
  generalize hQ' : R.mv (R.mv p' a g') a' (c.dl a' b) = Q' at ψ' hψ' ⊢
  obtain rfl : Q = R.mv (R.mv p a' (c.dl a' b)) a g := hQ ▸ e1.symm
  obtain rfl : Q' = R.mv (R.mv p' a' (c.dl a' b)) a g' := hQ' ▸ e2.symm
  have c3 : Hom.comp ψ φ = Hom.comp φ₃ χ := MarkedPointsHomExtensionality.comp_comm R hφ.pin hψ.pin hχ.pin hφ₃.pin (hc g)
  have c4 : Hom.comp ψ' φ' = Hom.comp φ₃' χ' := MarkedPointsHomExtensionality.comp_comm R hφ'.pin hψ'.pin hχ'.pin hφ₃'.pin (hc g')
  have sep := c.sep a' a ha
  have hq : IwahoriModel.IsLinearQuasiInvertible (X := toAbelianSchemeWithAction (R.u p)) (Y := toAbelianSchemeWithAction (R.u (R.mv p a g))) φ := IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.IsoSq.isQ_of_atPlace c.L hφ.red.atPlace₃
  have E1 := IwahoriModel.FrobeniusTypeIsogeny.eqv_pre (L := c.L) (u := c.w a') (X := toAbelianSchemeWithAction (R.u p))
    (Y := toAbelianSchemeWithAction (R.u (R.mv p a' (c.dl a' b)))) hχ.red.atPlace₃.lin (hφ₃.red.atPlace₃.off (c.w a') sep.1 sep.2)
  have E3 := IwahoriModel.FrobeniusTypeIsogeny.eqv_pre (L := c.L) (u := c.w a') (X := toAbelianSchemeWithAction (R.u p))
    (Y := toAbelianSchemeWithAction (R.u (R.mv p' a' (c.dl a' b)))) (linear_hom_comp₂ hθ.2.1 hχ'.red.atPlace₃.lin)
    (hφ₃'.red.atPlace₃.off (c.w a') sep.1 sep.2)
  have E2 := IwahoriModel.FrobeniusTypeIsogeny.eqv_smul (L := c.L) (n := c.L.l ^ m) (pow_pos c.L.prime.pos _)
    (hθ.2.2.2.2.2 a' ha b hb1 hb2 χ χ' hχ hχ')
  have E : c.L.Eqv (c.w a') (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := toAbelianSchemeWithAction (R.u _)) (Y₂ := toAbelianSchemeWithAction (R.u _)) (Hom.comp ψ φ)
      (Hom.comp (Hom.comp ψ' η) φ) := by
    rw [c3, Hom.comp_assoc, he, ← Hom.comp_assoc, c4, Hom.comp_assoc]
    refine IwahoriModel.FrobeniusTypeIsogeny.eqv_trans E1 (IwahoriModel.FrobeniusTypeIsogeny.eqv_trans ?_ (IwahoriModel.FrobeniusTypeIsogeny.eqv_symm E3))
    simp only [IwahoriModel.SplitPlaceIdempotents.mul, Hom.nsmul_comp, Hom.id_comp]
    exact E2
  exact ⟨(IwahoriModel.OrderActionQuasiInverse.dividesAt_comp_right_iff c.L hq).1 E.1, (IwahoriModel.OrderActionQuasiInverse.dividesAt_comp_right_iff c.L hq).1 E.2⟩

theorem eqvCl (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hw : InfiniteLevelSubspacesExist) (hq : FactorizationOfReductionSystem) (a : c.ι) (p p' : R.P) (g g' : LocalGL₃ (c.v a))
    (θ : Hom (R.u p).X (R.u p').X) (hθ : SimBy R a p p' θ) (hb : R.Blk p a)
    (hI : ∀ b, b = 0 ∨ (a, b) ∈ sJ Jf → SameInv (R.W₁ p a) (R.W₂ p a) (g * c.dl a b) (g' * c.dl a b))
    (m : ℕ) (hB : HasBoundedDenominators c.L.l m g) (hB' : HasBoundedDenominators c.L.l m g') (φ : Hom (R.u p).X (R.u (R.mv p a g)).X)
    (φ' : Hom (R.u p').X (R.u (R.mv p' a g')).X)
    (hφ : R.Red p a m g φ) (hφ' : R.Red p' a m g' φ') (η : Hom (R.u (R.mv p a g)).X (R.u (R.mv p' a g')).X)
    (hη : IsIso (Hom.m η)) (hηl : IsOrderLinearHom (R.u (R.mv p a g)).ι (R.u (R.mv p' a g')).ι η)
    (he : Hom.comp η φ = Hom.comp φ' θ) :
    ∀ x ∈ sJ Jf, ∀ ψ ψ', R.Red (R.mv p a g) x.1 1 (c.dl x.1 x.2) ψ → R.Red (R.mv p' a g') x.1 1 (c.dl x.1 x.2) ψ' →
      c.L.Eqv (c.w x.1) (X := toAbelianSchemeWithAction (R.u (R.mv p a g))) (Y₁ := toAbelianSchemeWithAction (R.u _)) (Y₂ := toAbelianSchemeWithAction (R.u _)) ψ (Hom.comp ψ' η) := by
  intro x hx ψ ψ' hψ hψ'
  obtain ⟨a', b⟩ := x
  by_cases ha : a' = a
  · subst ha
    exact eqvSame R h hd hw hq _ p p' g g' θ hθ hb b (hI b (Or.inr hx)) m hB hB' φ φ' hφ hφ' η he ψ ψ' hψ hψ'
  · exact eqvOff R a a' ha p p' g g' θ hθ b hx.1 hx.2.1 m hB hB' φ φ' hφ hφ' η he ψ ψ' hψ hψ'

end sims

section pts
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c) {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)} {M : ModelBaseChange₃ c.toCy X.toXL₀.f} {pt : R.P → M.A.Pt}

theorem vertex_isogenies_are_reductions (hv : VertexIsogeniesAreReductions) (hJ : OkJ Jf) (hP : R.IsPtM M pt) (p : R.P)
    (K : IsogenyChainsAtPoint X c.sκ (M.uq (pt p).red)) :
    ∃ (θ : Hom (R.u p).X K.u.X) (θi : Hom K.u.X (R.u p).X), Hom.comp θi θ = Hom.id _ ∧ Hom.comp θ θi = Hom.id _ ∧
      IsIso (Hom.m θ) ∧ IsIso (Hom.m θi) ∧ IsOrderLinearHom (R.u p).ι K.u.ι θ ∧ IsOrderLinearHom K.u.ι (R.u p).ι θi ∧
      IwahoriModel.Mult (pcl (R.u p)) (pcl K.u) θ 1 ∧ IwahoriModel.Mult (pcl K.u) (pcl (R.u p)) θi 1 ∧
      Lvl 1 (R.u p) K.u θ ∧ Lvl 1 K.u (R.u p) θi ∧
      ∀ x ∈ sJ Jf, ∃ φ, R.Red p x.1 1 (c.dl x.1 x.2) φ ∧
        c.L.Eqv (c.w x.1) (X := toAbelianSchemeWithAction K.u) (Y₁ := ((K.C x.1).y x.2).Y) (Y₂ := toAbelianSchemeWithAction (R.u (R.mv p x.1 (c.dl x.1 x.2))))
          ((K.C x.1).y x.2).f (Hom.comp φ θi) := by
  obtain ⟨θ, θi, h1, h2, i1, i2, l1, l2, m1, m2, v1, v2, he⟩ := hv c R Jf X M pt hJ hP p K
  refine ⟨θ, θi, h1, h2, i1, i2, l1, l2, m1, m2, v1, v2, fun x hx => ?_⟩
  obtain ⟨φ, hφ, e, -⟩ := he x.1 x.2 hx.2.2
  refine ⟨φ, hφ, ?_⟩
  have := IwahoriModel.FrobeniusTypeIsogeny.eqv_pre (L := c.L) (u := c.w x.1) (X := toAbelianSchemeWithAction K.u) (Y := toAbelianSchemeWithAction (R.u p)) l2 e
  rwa [Hom.comp_assoc, h2, Hom.comp_id] at this

theorem cmp (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hw : InfiniteLevelSubspacesExist) (hq : FactorizationOfReductionSystem) (a : c.ι) (p p' : R.P) (g g' : LocalGL₃ (c.v a)) (hs : R.Sim a p p')
    (hb : R.Blk p a)
    (hI : ∀ b, b = 0 ∨ (a, b) ∈ sJ Jf → SameInv (R.W₁ p a) (R.W₂ p a) (g * c.dl a b) (g' * c.dl a b)) :
    ∃ (η : Hom (R.u (R.mv p a g)).X (R.u (R.mv p' a g')).X) (m : ℕ), IsIso (Hom.m η) ∧
      IsOrderLinearHom (R.u (R.mv p a g)).ι (R.u (R.mv p' a g')).ι η ∧
      IwahoriModel.Mult (pcl (R.u (R.mv p a g))) (pcl (R.u (R.mv p' a g'))) η 1 ∧
      Lvl (c.L.l ^ m) (R.u (R.mv p a g)) (R.u (R.mv p' a g')) (c.L.l ^ m • η) ∧
      ∀ x ∈ sJ Jf, ∀ φ φ', R.Red (R.mv p a g) x.1 1 (c.dl x.1 x.2) φ → R.Red (R.mv p' a g') x.1 1 (c.dl x.1 x.2) φ' →
        c.L.Eqv (c.w x.1) (X := toAbelianSchemeWithAction (R.u (R.mv p a g))) (Y₁ := toAbelianSchemeWithAction (R.u _)) (Y₂ := toAbelianSchemeWithAction (R.u _)) φ (Hom.comp φ' η) := by
  obtain ⟨θ, hθ⟩ := (sim_iff R a p p').1 hs
  obtain ⟨r₁, hr₁⟩ := (h.latT _ (c.v a) c.L.l (c.lw a).deg).1 g
  obtain ⟨r₂, hr₂⟩ := (h.latT _ (c.v a) c.L.l (c.lw a).deg).1 g'
  have hB := hr₁ (max r₁ r₂) (le_max_left _ _)
  have hB' := hr₂ (max r₁ r₂) (le_max_right _ _)
  obtain ⟨φ, hφ⟩ := R.isog p a g _ hB
  obtain ⟨φ', hφ'⟩ := R.isog p' a g' _ hB'
  obtain ⟨η, hηi, hηl, hηm, he⟩ := isoEx R h hd hw hq a p p' g g' θ hθ hb (sameInv0 a _ _ g g' (hI 0 (Or.inl rfl)))
    _ hB hB' φ φ' hφ hφ'
  refine ⟨η, max r₁ r₂, hηi, hηl, hηm, ⟨fun j => ?_, fun s => ?_⟩, eqvCl R h hd hm hw hq a p p' g g' θ hθ hb hI _ hB hB' φ φ' hφ hφ' η hηi hηl he⟩
  · have l1 := hφ.lvl.1 j
    have l2 := hθ.2.2.2.1.1 j
    have l3 := hφ'.lvl.1 j
    have e : Hom.app η _ (Hom.app φ _ (show (R.u p).X.Pt (𝟙 _) from (R.u p).u.P j)) =
        Hom.app φ' _ (Hom.app θ _ (show (R.u p).X.Pt (𝟙 _) from (R.u p).u.P j)) := by
      rw [← Hom.comp_app, ← Hom.comp_app, he]
    rw [l1, l2, one_smul, l3, map_nsmul] at e
    show Hom.app (_ • η) _ (show (R.u (R.mv p a g)).X.Pt (𝟙 _) from _) = _
    rw [Hom.app_nsmul]; exact e
  · have l1 := hφ.lvl.2 s
    have l2 := hθ.2.2.2.1.2 s
    have l3 := hφ'.lvl.2 s
    have e : Hom.app η _ (Hom.app φ _ ((R.u p).Q s)) = Hom.app φ' _ (Hom.app θ _ ((R.u p).Q s)) := by
      rw [← Hom.comp_app, ← Hom.comp_app, he]
    rw [l1, l2, one_smul, l3, map_nsmul] at e
    rw [Hom.app_nsmul]; exact e
end pts

end VertexIsogenyReduction

open VertexIsogenyReduction in
theorem redP_of (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hw : InfiniteLevelSubspacesExist) (hv : VertexIsogeniesAreReductions) (hq : FactorizationOfReductionSystem) : InfiniteLevelPointReductions := by
  intro c R Jf X M pt a hJ hP p p' g g' hs hb hI
  obtain ⟨η, m, hηi, hηl, hηm, hηv, hηe⟩ := cmp R h hd hm hw hq a p p' g g' hs hb hI
  have ex := hm.chainExists c Jf X c.κ c.sκ hJ
  obtain ⟨K⟩ := ex.1 _ (red_comp_structure_eq_closed_point M (pt (R.mv p a g)))
  obtain ⟨K'⟩ := ex.1 _ (red_comp_structure_eq_closed_point M (pt (R.mv p' a g')))
  obtain ⟨θ, θi, -, -, -, hi2, -, hl2, -, hm2, -, hv2, he⟩ := vertex_isogenies_are_reductions R hv hJ hP _ K
  obtain ⟨θ', θi', h1', -, hi1', -, hl1', -, hm1', -, hv1', -, he'⟩ := vertex_isogenies_are_reductions R hv hJ hP _ K'
  have hΘl : IsOrderLinearHom K.u.ι K'.u.ι (Hom.comp θ' (Hom.comp η θi)) := linear_hom_comp₂ (linear_hom_comp₂ hl2 hηl) hl1'
  apply closed_point_eq_of_image_eq M
  refine ex.2.2 _ _ K K' (Hom.comp θ' (Hom.comp η θi)) m ?_ hΘl (mult_comp (mult_comp hm2 hηm) hm1') ?_ ?_
  · simp only [Hom.comp_m]; infer_instance
  · have e : c.L.l ^ m • Hom.comp θ' (Hom.comp η θi) = Hom.comp θ' (Hom.comp (c.L.l ^ m • η) θi) := by
      rw [Hom.nsmul_comp, Hom.comp_nsmul]
    rw [e]
    have := lvl_comp (lvl_comp hv2 hηv) hv1'
    simpa only [one_mul, mul_one] using this
  · intro x hx
    obtain ⟨φ, hφ, e1⟩ := he x hx
    obtain ⟨φ', hφ', e2⟩ := he' x hx
    have eA := IwahoriModel.FrobeniusTypeIsogeny.eqv_pre (L := c.L) (u := c.w x.1) (X := toAbelianSchemeWithAction K.u) (Y := toAbelianSchemeWithAction (R.u (R.mv p a g))) hl2 (hηe x hx φ φ' hφ hφ')
    have eB := IwahoriModel.FrobeniusTypeIsogeny.eqv_pre (L := c.L) (u := c.w x.1) (X := toAbelianSchemeWithAction K.u) (Y := toAbelianSchemeWithAction K'.u) hΘl e2
    have ec : Hom.comp (Hom.comp φ' θi') (Hom.comp θ' (Hom.comp η θi)) = Hom.comp (Hom.comp φ' η) θi := by
      rw [Hom.comp_assoc, ← Hom.comp_assoc θi' θ', h1', Hom.id_comp, Hom.comp_assoc]
    rw [ec] at eB
    exact IwahoriModel.FrobeniusTypeIsogeny.eqv_trans e1 (IwahoriModel.FrobeniusTypeIsogeny.eqv_trans eA (IwahoriModel.FrobeniusTypeIsogeny.eqv_symm eB))

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace MonogenicKernelCase
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem monoEx (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hl : (L.l : T) ∈ maximalIdeal T)
    (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    (h0 : ∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0) :
    ∃ P x₀, IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀ :=
  MonogenicKernelExistence.monoEx K hF hG hS hl Y Z ρ hq hd h0
theorem monoAssoc (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hl : (L.l : T) ∈ maximalIdeal T)
    (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    (h0 : ∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0) (P : T[X]) (x₀ : Y.X.P (AdjoinRoot P))
    (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀) : ∀ δ, IsDifferentialDetAt E w ρ δ → Associated δ (P.coeff 1) :=
  MonogenicAssociated.associated_differentialDet_coeff_one K hF hG hS hl Y Z ρ hq hd h0 P x₀ hP
theorem monoCase (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hl : (L.l : T) ∈ maximalIdeal T)
    (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    (h0 : ∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0) :
    ∃ P x₀, IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀ ∧ ∀ δ, IsDifferentialDetAt E w ρ δ → Associated δ (P.coeff 1) := by
  obtain ⟨P, x₀, hP⟩ := monoEx K hF hG hS hl Y Z ρ hq hd h0
  exact ⟨P, x₀, hP, monoAssoc K hF hG hS hl Y Z ρ hq hd h0 P x₀ hP⟩
end MonogenicKernelCase
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace IntegralPointsDichotomy
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem card_int (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) :
    Nat.card {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z} = L.l := by
  have hc := (hG O W L g Ω T w Y Z ρ hq).1 1 hd
  rw [pow_one] at hc
  have hY := (hS Ω 𝒪 T g Y.X).1
  have hZ := (hS Ω 𝒪 T g Z.X).1
  rw [← hc]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ hY)
    fun z => (PrimaryKernelFunctoriality.kernel_at_place_map_iff L w ρ _ hY.1 hZ.1 z).symm)
theorem split (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) :
    ((∀ z : Y.X.P 𝒪, L.KernelAtPlace w ρ 𝒪 z → AbS.P.map Y.X (IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)) z = 0 → z = 0) ∧
      ∃ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0) ∨
    ∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0 := by
  set red := IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)
  by_cases hc : ∃ z : Y.X.P 𝒪, L.KernelAtPlace w ρ 𝒪 z ∧ AbS.P.map Y.X red z ≠ 0
  · left
    obtain ⟨z₀, hz₀, hr₀⟩ := hc
    refine ⟨fun z hz hr => ?_, _, PrimaryKernelFunctoriality.primaryKernel_map L w ρ red z₀ hz₀, hr₀⟩
    set H := PrimaryKernelSubgroup.primaryKernelAddSubgroup L w ρ (𝒪 : Type)
    have hcard : Nat.card H = L.l := card_int hG hS Y Z ρ hq hd
    have : Fact (Nat.card H).Prime := ⟨hcard ▸ L.prime⟩
    set φ : H →+ Y.X.P (ResidueField 𝒪) := (AbS.P.map Y.X red).comp H.subtype
    rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card φ.ker with hb | ht
    · have : (⟨z, hz⟩ : H) ∈ φ.ker := hr
      rw [hb, AddSubgroup.mem_bot] at this
      exact congrArg Subtype.val this
    · have : (⟨z₀, hz₀⟩ : H) ∈ φ.ker := ht ▸ AddSubgroup.mem_top _
      exact absurd this hr₀
  · right
    push Not at hc
    intro x hx
    obtain ⟨z, hz, rfl⟩ := (hS Ω 𝒪 T g Y.X).2 (L.KernelAtPlace w ρ) (L.l ^ 1) hd x hx
    exact hc z hz
end IntegralPointsDichotomy
theorem stepKernelEtaleOrMonogenic_holds (K : IwahoriModel.LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) : StepKernelEtaleOrMonogenic := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z ρ hq hd
  refine ⟨PrimaryKernelSubgroup.step_dvd_mul_l_of_order_l L hG Ω T w Y Z ρ hq hd, ?_, fun F F' => TangentRankLowerBound.rankLow K hF hl Y Z ρ hq hd F F'⟩
  rcases IntegralPointsDichotomy.split (𝒪 := 𝒪) hG hS Y Z ρ hq hd with ⟨hinj, hne⟩ | h0
  · exact Or.inl ⟨hinj, hne, UnitTangentCase.unitCase K hF hG hS hl Y Z ρ hq hd hinj⟩
  · exact Or.inr ⟨h0, MonogenicKernelCase.monoCase K hF hG hS hl Y Z ρ hq hd h0⟩
end UnitaryVanishing
end
end
