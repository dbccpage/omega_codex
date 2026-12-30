import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.CosetCount
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.LocalTheorem
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.LinearCombination
import Gln.Reciprocity.RegularWeight.Valuations.Determinants.DeterminantValuation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.CorrespondenceCounts
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]
namespace DeltaRotationPoint

section grp
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem dlt_mul_permMatrix_eq_rotG : dlt u l hl Rank.r * localPermutationMatrix₂ u halfRotation = chainRotation u l hl := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [chainRotation, Units.val_mul, Units.val_mul, dlt, lam]
  dsimp only [diagonalPrimePowers]
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, PermutationMatrixParahoric.localPermutationMatrix_val_symm]
  by_cases h : (Equiv.symm halfRotation) a = b
  · rw [if_pos h, mul_one, one_mul]
    have e : a = halfRotation b := by rw [← h]; simp
    have hv := JumpRotation.rot_val b
    rw [← e] at hv
    have := a.2
    have := b.2
    split_ifs at hv ⊢ <;> first | rfl | (exfalso; omega)
  · rw [if_neg h, mul_zero, zero_mul]

theorem rotG_inv_mul_dlt : (chainRotation u l hl)⁻¹ * dlt u l hl Rank.r = (localPermutationMatrix₂ u halfRotation)⁻¹ := by
  rw [← dlt_mul_permMatrix_eq_rotG (hl := hl)]; group

theorem rotG_inv_mul_dlt_mem_KLf : (chainRotation u l hl)⁻¹ * dlt u l hl Rank.r ∈ KLf u := by
  rw [rotG_inv_mul_dlt]; exact inv_mem (PermutationMatrixParahoric.permMatrix_mem_KLf _)
end grp

omit [Rank] in
theorem geo {R : Type} [CommRing R] {X : _root_.UnitaryShimuraModels.SmallScheme₄} (f : X ⟶ _root_.UnitaryShimuraModels.Sp R) (y : X) (h : (f.base y).asIdeal = ⊥) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (s : R →+* Ω) (w : _root_.UnitaryShimuraModels.Sp Ω ⟶ X) (t : _root_.UnitaryShimuraModels.Sp Ω),
      Function.Injective s ∧ w ≫ f = _root_.UnitaryShimuraModels.spm s ∧ w.base t = y := by
  let w : _root_.UnitaryShimuraModels.Sp (AlgebraicClosure (X.residueField y)) ⟶ X :=
    _root_.UnitaryShimuraModels.spm (algebraMap (X.residueField y) (AlgebraicClosure (X.residueField y))) ≫ X.fromSpecResidueField y
  let t : _root_.UnitaryShimuraModels.Sp (AlgebraicClosure (X.residueField y)) := default
  have hw : w.base t = y := by
    simp only [w, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply y _
  let s : R →+* AlgebraicClosure (X.residueField y) := (Spec.preimage (w ≫ f)).hom
  have hs : w ≫ f = _root_.UnitaryShimuraModels.spm s := (Spec.map_preimage (w ≫ f)).symm
  refine ⟨_, inferInstance, inferInstance, s, w, t, ?_, hs, hw⟩
  refine (injective_iff_map_eq_zero s).2 fun r hr => ?_
  have h1 : (f.base (w.base t)).asIdeal = ((_root_.UnitaryShimuraModels.spm s).base t).asIdeal := by
    rw [← Scheme.Hom.comp_apply, hs]
  have h2 : r ∈ ((_root_.UnitaryShimuraModels.spm s).base t).asIdeal := by
    show s r ∈ t.asIdeal
    rw [hr]; exact Ideal.zero_mem _
  rw [← h1, hw, h] at h2
  exact h2

variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)}

theorem rot_K (hm : ModelSchemeHypotheses) (a : c.ι) :
    ((c.lw a).inc (chainRotation (c.v a) c.L.l c.lne))⁻¹ * 1 * (c.lw a).inc (c.dl a Rank.r) ∈ c.i.K := by
  rw [mul_one, ← map_inv, ← map_mul, ← c.inc_one]
  refine ((hm.grpM c).2.2.1 _).2 fun b => ?_
  by_cases hb : b = a
  · subst hb; rw [Pi.mulSingle_eq_same]; exact rotG_inv_mul_dlt_mem_KLf
  · rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _

theorem rot_T (a : c.ι) : chainRotation (c.v a) c.L.l c.lne ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) (2 * Rank.r - Rank.r) := by
  have e : 2 * Rank.r - Rank.r = Rank.r := by omega
  rw [e]; exact PermutationMatrixParahoric.rot_T (c.lw a).deg

theorem pt_eq (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) {X : FlagLevelScheme c S} {X' : FlagLevelScheme c S'} {a : c.ι} {hj : 2 * Rank.r - Rank.r ≤ 2 * Rank.r}
    (γ : HeckeCorrespondenceScheme₃ X X' a (2 * Rank.r - Rank.r) hj (chainRotation (c.v a) c.L.l c.lne)) (hx : (a, Rank.r) ∈ S)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (hs : Function.Injective s)
    (w : _root_.UnitaryShimuraModels.Sp Ω ⟶ γ.C) (hw : w ≫ γ.c₂ ≫ X.toXL₀.f = _root_.UnitaryShimuraModels.spm s) :
    w ≫ γ.m = w ≫ γ.c₂ ≫ X.pr (a, Rank.r) hx := by
  obtain ⟨p, p', hL, -, hP⟩ := γ.surj Ω s w hs hw
  obtain ⟨p'', hP'⟩ := hL.2 _ hx
  have hr := Rank.pos (self := inferInstance)
  have h5 := (h.cjPts c.cx (c.w a) _ (c.J a _ hj) c.E (c.v a) (c.lw a) Ω s (by omega) hj hs _ (rot_T a)).2.2.2.2
    (c.dl a Rank.r) ((hm.grpM c).1 a Rank.r (by omega)).1 _ _ p p' p p'' hP hP'
  rw [← Category.assoc]
  exact h5.2 ⟨1, one_mem _, (h.relCalc _ c.D Ω (s.comp c.s₀)).1 p, rot_K hm a⟩

theorem m_eq (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) {X : FlagLevelScheme c S} {X' : FlagLevelScheme c S'} {a : c.ι} {hj : 2 * Rank.r - Rank.r ≤ 2 * Rank.r}
    (γ : HeckeCorrespondenceScheme₃ X X' a (2 * Rank.r - Rank.r) hj (chainRotation (c.v a) c.L.l c.lne)) (hx : (a, Rank.r) ∈ S) :
    γ.m = γ.c₂ ≫ X.pr (a, Rank.r) hx := by
  have := γ.red
  have : Flat (γ.c₂ ≫ X.toXL₀.f) := γ.flat
  have : IsSeparated c.S.f := by
    have := c.proj.isProper
    rw [← c.jf]; infer_instance
  have : IsSeparated ((c.J a _ hj).c₂ ≫ c.S.f) := by
    have := (c.J a _ hj).fin
    rw [← pullback.lift_snd (c.J a _ hj).c₁ (c.J a _ hj).c₂ (c.J a _ hj).ov, Category.assoc]
    infer_instance
  have e : γ.m ≫ ((c.J a _ hj).c₂ ≫ c.S.f) = (γ.c₂ ≫ X.pr (a, Rank.r) hx) ≫ ((c.J a _ hj).c₂ ≫ c.S.f) := by
    rw [← Category.assoc, γ.m₂]
    simp only [Category.assoc]
    rw [← Category.assoc (X.pr (a, Rank.r) hx), X.toXL₀.ov]
  have dn := ((_root_.UnitaryShimuraModels.clos_holds c.O₀ (FractionRing c.O₀)).2 γ.C _ (γ.c₂ ≫ X.toXL₀.f) _ _
    (IsPullback.of_hasPullback _ (_root_.UnitaryShimuraModels.spm (algebraMap c.O₀ (FractionRing c.O₀))))).2.1
  suffices IsDominant (equalizer.ι γ.m (γ.c₂ ≫ X.pr (a, Rank.r) hx)) from
    ext_of_isDominant_of_isSeparated _ e (equalizer.ι _ _) (equalizer.condition _ _)
  refine ⟨fun z => ?_⟩
  obtain ⟨y, hy, hy₀⟩ := dn z
  refine closure_mono (Set.singleton_subset_iff.2 ?_) (specializes_iff_mem_closure.1 hy)
  obtain ⟨Ω, _, _, s, w, t, hs, hw, ht⟩ := geo (γ.c₂ ≫ X.toXL₀.f) y hy₀
  have : CharZero Ω := charZero_of_injective_ringHom hs
  exact ⟨(equalizer.lift w (pt_eq h hm γ hx s hs w hw)).base t, by
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]; exact ht⟩

end DeltaRotationPoint
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing.TangentKernelRank
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W}
  {κ : Type} [Field κ] {g : ℕ}
theorem chi_self (hl : (L.l : κ) = 0) (E : PlaceEmbeddings L κ) (hu : ∀ u, L.IsUnitAtPlace u (L.e u)) (u : W) : E.χ u (L.e u) = 1 ∧
    ∀ w, w ≠ u → E.χ u (L.e w) = 0 := by
  have h0 : ∀ b : O, E.χ u ((L.l : O) * b) = 0 := fun b => by rw [map_mul, map_natCast, hl, zero_mul]
  have hne : E.χ u (L.e u) ≠ 0 := (E.un u _ (hu u)).ne_zero
  have hoff : ∀ w, w ≠ u → E.χ u (L.e w) = 0 := fun w hw => by
    obtain ⟨b, hb⟩ := L.e_orth u w (Ne.symm hw)
    have := congrArg (E.χ u) hb
    rw [map_mul, h0] at this
    exact (mul_eq_zero.1 this).resolve_left hne
  refine ⟨?_, hoff⟩
  obtain ⟨b, hb⟩ := L.e_sum
  have := congrArg (E.χ u) hb
  rw [map_sum, map_add, map_one, h0, add_zero] at this
  rw [← this, Finset.sum_eq_single u (fun w _ hw => hoff w hw) (by simp)]
theorem dif_eq' {R : Type} [CommRing R] {g' : ℕ} {X : AbS R g} {Y : AbS R g'} (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) :
    dif d d' φ = IwahoriModel.IsogenyCorrespondence.HomDifferentials.dif d d' φ :=
  IwahoriModel.IsogenyCorrespondence.HomDifferentials.dif_eq (Classical.epsilon_spec ⟨_, IwahoriModel.IsogenyCorrespondence.HomDifferentials.dif_spec d d' φ⟩)
variable {E : PlaceEmbeddings L κ} {X Y : AbelianSchemeWithAction O κ g}
def iota (F : Frm E X) (w : W) : (Fin Rank.r → κ) →ₗ[κ] F.d.V := Fintype.linearCombination κ fun i => F.β (w, i)
theorem iota_apply (F : Frm E X) (w : W) (x : Fin Rank.r → κ) : iota F w x = ∑ i, x i • F.β (w, i) :=
  Fintype.linearCombination_apply _ _ _
theorem iota_inj (F : Frm E X) (w : W) : Function.Injective (iota F w) :=
  linearIndependent_iff_injective_fintypeLinearCombination.1
    (F.β.linearIndependent.comp _ fun _ _ h => (Prod.ext_iff.1 h).2)
variable [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
theorem dif_iota (hF : FrCalc) (F : Frm E X) (F' : Frm E Y) (w : W) (φ : Hom X.X Y.X) (hφ : IsOrderLinearHom X.i Y.i φ)
    (x : Fin Rank.r → κ) : dif F.d F'.d φ (iota F w x) = iota F' w (F.mat F' w φ *ᵥ x) := by
  have hform := (((hF O W L g κ E w).1 X Y F F' φ).2.2 hφ).1
  rw [iota_apply, iota_apply, map_sum]
  simp only [map_smul, hform, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
theorem lieW_eq_range_iota (hl : (L.l : κ) = 0) (hu : ∀ u, L.IsUnitAtPlace u (L.e u)) (F : Frm E X) (w : W) :
    L.LieAlgebraPart w X F.d = LinearMap.range (iota F w) := by
  classical
  have hb : ∀ u i, dif F.d F.d (End.h (X.i (L.e w))) (F.β (u, i)) = if u = w then F.β (u, i) else 0 := by
    intro u i
    rw [F.eig]
    split_ifs with h
    · subst h; rw [(chi_self hl E hu u).1, one_smul]
    · rw [(chi_self hl E hu u).2 w (Ne.symm h), zero_smul]
  rw [IwahoriModel.IsogenyCorrespondence.HomDifferentials.liePlaceComponent_eq_range L w X F.d, IwahoriModel.IsogenyCorrespondence.HomDifferentials.dE, ← dif_eq']
  ext v
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨v₀, rfl⟩
    refine ⟨fun i => F.β.repr v₀ (w, i), ?_⟩
    conv_rhs => rw [← F.β.sum_repr v₀]
    rw [iota_apply, map_sum, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hb, if_pos rfl]
    · intro u _ hu'
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hb, if_neg hu', smul_zero]
    · simp
  · rintro ⟨x, rfl⟩
    refine ⟨iota F w x, ?_⟩
    rw [iota_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hb, if_pos rfl]
theorem ker_map (hl : (L.l : κ) = 0) (hu : ∀ u, L.IsUnitAtPlace u (L.e u)) (hF : FrCalc) (F : Frm E X) (F' : Frm E Y) (w : W)
    (φ : Hom X.X Y.X) (hφ : IsOrderLinearHom X.i Y.i φ) :
    Submodule.map (iota F w) (LinearMap.ker (F.mat F' w φ).mulVecLin) = L.TangentKernelAt w X F.d φ := by
  rw [IwahoriModel.IsogenyCorrespondence.HomDifferentials.tangentKernel_eq_inf_ker L w X F.d F'.d φ, lieW_eq_range_iota hl hu, ← dif_eq']
  ext v
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, by rw [dif_iota hF F F' w φ hφ, hx, map_zero]⟩
  · rintro ⟨⟨x, rfl⟩, h⟩
    rw [dif_iota hF F F' w φ hφ] at h
    exact ⟨x, iota_inj F' w (h.trans (map_zero _).symm), rfl⟩
theorem finrank_ker (hl : (L.l : κ) = 0) (hu : ∀ u, L.IsUnitAtPlace u (L.e u)) (hF : FrCalc) (F : Frm E X) (F' : Frm E Y)
    (w : W) (φ : Hom X.X Y.X) (hφ : IsOrderLinearHom X.i Y.i φ) :
    Module.finrank κ (LinearMap.ker (F.mat F' w φ).mulVecLin) = Module.finrank κ (L.TangentKernelAt w X F.d φ) := by
  rw [← ker_map hl hu hF F F' w φ hφ]
  exact (Submodule.equivMapOfInjective _ (iota_inj F w) _).finrank_eq
theorem det_ne (hl : (L.l : κ) = 0) (hu : ∀ u, L.IsUnitAtPlace u (L.e u)) (hF : FrCalc) (F : Frm E X) (F' : Frm E Y)
    (w : W) (φ : Hom X.X Y.X) (hφ : IsOrderLinearHom X.i Y.i φ) :
    (F.mat F' w φ).det ≠ 0 ↔ L.TangentKernelAt w X F.d φ = ⊥ := by
  rw [← ker_map hl hu hF F F' w φ hφ, ← Submodule.map_bot (iota F w),
    (Submodule.map_injective_of_injective (iota_inj F w)).eq_iff, LinearMap.ker_eq_bot', Ne,
    ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · intro h x hx; by_contra hne; exact h ⟨x, hne, hx⟩
  · rintro h ⟨x, hne, hx⟩; exact hne (h x hx)
end UnitaryVanishing.TangentKernelRank
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing.CharacterFrobeniusMap
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
theorem int_pow {p : ℕ} (hp : p.Prime) {T : Type} [CommRing T] (hl : (p : T) = 0) (n : ℤ) : (n : T) ^ p = n := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · exact Subsingleton.elim _ _
  have : CharP T p := (CharP.charP_iff_prime_eq_zero hp).2 hl
  have : Fact p.Prime := ⟨hp⟩
  have := congrArg (ZMod.castHom (dvd_refl p) T) (ZMod.pow_card (n : ZMod p))
  simpa only [map_pow, map_intCast] using this
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W}
theorem placeEmbedding_idempotent_self_and_ne {T : Type} [CommRing T] (hl : (L.l : T) = 0) (E : PlaceEmbeddings L T) (hu : ∀ u, L.IsUnitAtPlace u (L.e u)) (u : W) :
    E.χ u (L.e u) = 1 ∧ ∀ w, w ≠ u → E.χ u (L.e w) = 0 := by
  have h0 : ∀ b : O, E.χ u ((L.l : O) * b) = 0 := fun b => by rw [map_mul, map_natCast, hl, zero_mul]
  have hU : IsUnit (E.χ u (L.e u)) := E.un u _ (hu u)
  have hoff : ∀ w, w ≠ u → E.χ u (L.e w) = 0 := fun w hw => by
    obtain ⟨b, hb⟩ := L.e_orth u w (Ne.symm hw)
    have := congrArg (E.χ u) hb
    rw [map_mul, h0] at this
    exact hU.mul_right_eq_zero.1 this
  refine ⟨?_, hoff⟩
  obtain ⟨b, hb⟩ := L.e_sum
  have := congrArg (E.χ u) hb
  rw [map_sum, map_add, map_one, h0, add_zero] at this
  rw [← this, Finset.sum_eq_single u (fun w _ hw => hoff w hw) (by simp)]
theorem map_frob {T : Type} [CommRing T] (hl : (L.l : T) = 0) (E : PlaceEmbeddings L T) (σ : T →+* T)
    (hσ : ∀ y, σ y = y ^ L.l) (hu : ∀ u, L.IsUnitAtPlace u (L.e u)) : E.map σ = E := by
  have key : ∀ w, σ.comp (E.χ w) = E.χ w := fun w => RingHom.ext fun b => by
    obtain ⟨n, b', hb⟩ := L.split w b
    obtain ⟨h1, -⟩ := placeEmbedding_idempotent_self_and_ne hl E hu w
    have := congrArg (E.χ w) hb
    rw [map_mul, map_add, map_mul, map_mul, h1, mul_one, mul_one, map_intCast, map_natCast, hl, zero_mul,
      add_zero] at this
    rw [RingHom.comp_apply, this, hσ, int_pow L.prime hl]
  rcases E with ⟨χ, un, sep⟩
  simp only [PlaceEmbeddings.map]
  congr 1
  funext w
  exact key w
end UnitaryVanishing.CharacterFrobeniusMap
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
theorem hasseW (K : IwahoriModel.LocalIsogenyCalculus) (nc : IwahoriModel.NilCalc) (hF : FrCalc) : HasseW := by
  intro O _ _ _ _ _ W _ L g w
  refine ⟨?_, ?_⟩
  · intro T _ _ E X hl ⟨F⟩
    have hu : ∀ u, L.IsUnitAtPlace u (L.e u) := fun u => ((K.dv O W L g T).1 u).2.1
    obtain ⟨X₀, ⟨τ₀⟩⟩ := (K.tw O W L g T hl).1 1 X
    have hob : IsActionBaseChange τ₀.σ X X₀ τ₀.gA := ⟨τ₀.bc, τ₀.lin⟩
    obtain ⟨F₁, -, -⟩ := (hF O W L g T E w).2.2 T τ₀.σ X X X₀ X₀ τ₀.gA τ₀.gA hob hob F F
    have hE : E.map τ₀.σ = E := CharacterFrobeniusMap.map_frob hl E τ₀.σ (fun y => by rw [τ₀.hσ, pow_one]) hu
    let F₀ : Frm E X₀ := hE ▸ F₁
    refine ⟨(F₀.mat F w τ₀.V).det, ?_⟩
    intro T' _ _ σ Y Y' a τ ha
    obtain ⟨Y₀, b₀, hb₀⟩ := (K.bc O W L g T T' σ).1 X₀
    obtain ⟨e', he', -, -, hV⟩ := ((K.bc O W L g T T' σ).2 X X₀ X Y Y₀ Y a b₀ a ha hb₀ ha).2.1 hl 1 τ₀ Y' τ
    obtain ⟨G', G, hmat⟩ := (hF O W L g T E w).2.2 T' σ X₀ X Y' Y e' a he' ha F₀ F
    exact ⟨G', G, by rw [hmat τ₀.V τ.V hV w]; exact RingHom.map_det σ _⟩
  · intro κ _ _ E Y Y' τ h hl hR ⟨F, F', hh⟩
    have hu : ∀ u, L.IsUnitAtPlace u (L.e u) := fun u => ((K.dv O W L g κ).1 u).2.1
    have hV : IsOrderLinearHom Y'.i Y.i τ.V := ((K.tw O W L g κ hl).2.2 1 Y Y' τ).2.1.1
    rw [hh, TangentKernelRank.det_ne hl hu hF F F' w τ.V hV]
    exact ((nc O W L g κ hl w Y hR).2.1 Y' τ F.d).2.1.symm
end UnitaryVanishing
end
end
section
open Polynomial Finset
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace EsymmAlphaTelescoping
variable {B : Type} [CommRing B] (l : ℕ) (u : Fin (2 * Rank.r + 1) → B)

def heckeRoot (b : Ixh) : B := (l : B) ^ b.val * u b.succ * Ring.inverse (u b.castSucc)

def esA (j : ℕ) : B := ∑ I ∈ powersetCard j (univ : Finset Ixh), ∏ b ∈ I, heckeRoot l u b

theorem aeval_esymmUPolynomial (hu : ∀ i, IsUnit (u i)) (j : ℕ) :
    MvPolynomial.aeval u (esymmUPolynomial l j) =
      MvPolynomial.aeval u (∏ b : Ixh, (MvPolynomial.X b.castSucc : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ)) * esA l u j := by
  rw [esymmUPolynomial, esA, mul_sum, map_sum]
  refine sum_congr rfl fun I _ => ?_
  simp only [map_mul, map_prod, map_pow, map_natCast, MvPolynomial.aeval_X]
  rw [← prod_mul_prod_compl I (fun b => u b.castSucc), mul_comm (∏ b ∈ I, u b.castSucc), mul_assoc, ← prod_mul_distrib]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun b _ => ?_
  have := Ring.mul_inverse_cancel _ (hu b.castSucc)
  rw [heckeRoot]
  linear_combination (-(l : B) ^ b.val * u b.succ) * this

theorem esA_eq_pow_mul_of_satake_relation (hu : ∀ i, IsUnit (u i)) (t : ℕ → B) (j : ℕ)
    (hs : MvPolynomial.aeval u (esymmUPolynomial l j) =
      (l : B) ^ (j * (j - 1) / 2) * MvPolynomial.aeval u (∏ b : Ixh, (MvPolynomial.X b.castSucc : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ)) * t j) :
    esA l u j = (l : B) ^ (j * (j - 1) / 2) * t j := by
  have hp : IsUnit (MvPolynomial.aeval u (∏ b : Ixh, (MvPolynomial.X b.castSucc : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ))) := by
    rw [map_prod]; exact IsUnit.prod_univ_iff.mpr fun b => by rw [MvPolynomial.aeval_X]; exact hu _
  rw [aeval_esymmUPolynomial l u hu, mul_comm ((l : B) ^ _), mul_assoc] at hs
  exact hp.mul_left_cancel hs

theorem hpoly_eq (t : ℕ → B) (hs : ∀ j ≤ 2 * Rank.r, esA l u j = (l : B) ^ (j * (j - 1) / 2) * t j) :
    UnitarySimilitudeShimura.hpoly (2 * Rank.r) l t = ∏ b : Ixh, (X - C (heckeRoot l u b)) := by
  have := Multiset.prod_X_sub_X_eq_sum_esymm ((univ : Finset Ixh).val.map (heckeRoot l u))
  rw [Multiset.card_map, card_val, card_univ, Fintype.card_fin] at this
  have e : Multiset.map (fun b => X - C (heckeRoot l u b)) (univ : Finset Ixh).val =
      Multiset.map (fun t => X - C t) ((univ : Finset Ixh).val.map (heckeRoot l u)) := by
    rw [Multiset.map_map]; rfl
  rw [Finset.prod_eq_multiset_prod, e, this, UnitarySimilitudeShimura.hpoly]
  refine sum_congr rfl fun j hj => ?_
  rw [Finset.esymm_map_val, ← esA, hs j (by simp at hj; omega), ← C_mul_X_pow_eq_monomial]
  simp only [C_mul, C_pow, C_neg, C_1]
  ring

theorem pres_eq (t : ℕ → B) (h : UnitarySimilitudeShimura.hpoly (2 * Rank.r) l t = ∏ b : Ixh, (X - C (heckeRoot l u b))) :
    MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres (2 * Rank.r) l) = ∏ i : Ixh, ∏ j : Ixh, ((l : B) * heckeRoot l u i - heckeRoot l u j) := by
  nontriviality B
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, h]
  have hm : ∀ i ∈ (univ : Finset Ixh), (X - C (heckeRoot l u i)).Monic := fun i _ => monic_X_sub_C _
  have hd : (∏ i : Ixh, (X - C (heckeRoot l u i))).natDegree = 2 * Rank.r := by
    rw [natDegree_prod_of_monic _ _ hm]; simp
  have hg : ((∏ i : Ixh, (X - C (heckeRoot l u i))).comp (C (l : B) * X)).natDegree ≤ 2 * Rank.r := by
    refine natDegree_comp_le.trans ?_
    rw [hd]
    calc _ ≤ 2 * Rank.r * 1 := Nat.mul_le_mul le_rfl ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = 2 * Rank.r := mul_one _
  conv_lhs => enter [3]; rw [← hd]
  rw [resultant_prod_left _ _ _ _ (by simp) hg]
  refine prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hg, eval_comp]
  simp [eval_prod]

omit [Rank] in
theorem tri (k : ℕ) : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
  have : (k + 1) * (k + 1 - 1) = k * (k - 1) + k * 2 := by
    cases k with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_right _ _ two_pos]

theorem prod_alpha_eq_pow_mul_u (hu : ∀ i, IsUnit (u i)) (h0 : u 0 = 1) (k : ℕ) (hk : k ≤ 2 * Rank.r) :
    ∏ b ∈ (univ : Finset Ixh).filter (fun b => b.val < k), heckeRoot l u b = (l : B) ^ (k * (k - 1) / 2) * u ⟨k, by omega⟩ := by
  induction k with
  | zero =>
    rw [show (univ : Finset Ixh).filter (fun b => b.val < 0) = ∅ from by ext b; simp]
    rw [prod_empty, show (⟨0, _⟩ : Fin (2 * Rank.r + 1)) = 0 from rfl, h0]; simp
  | succ k ih =>
    rw [show (univ : Finset Ixh).filter (fun b => b.val < k + 1) =
      insert ⟨k, by omega⟩ ((univ : Finset Ixh).filter (fun b => b.val < k)) from by
        ext b; simp [Fin.ext_iff]; omega]
    rw [prod_insert (by simp), ih (by omega), heckeRoot, tri, pow_add]
    have := Ring.inverse_mul_cancel _ (hu ⟨k, by omega⟩)
    have e1 : (Fin.castSucc (⟨k, by omega⟩ : Ixh)) = ⟨k, by omega⟩ := rfl
    have e2 : (Fin.succ (⟨k, by omega⟩ : Ixh)) = ⟨k + 1, by omega⟩ := rfl
    rw [e1, e2]
    linear_combination ((l : B) ^ (k * (k - 1) / 2) * (l : B) ^ k * u ⟨k + 1, by omega⟩) * this

theorem esA_top_eq_prod : esA l u (2 * Rank.r) = ∏ b : Ixh, heckeRoot l u b := by
  have hp : powersetCard (2 * Rank.r) (univ : Finset Ixh) = {univ} := by
    have := powersetCard_self (univ : Finset Ixh)
    simpa using this
  rw [esA, hp, sum_singleton]

end EsymmAlphaTelescoping
end UnitaryVanishing
end
end
section
open Finset
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace UOperatorInverseAtPlace
open SubsetMonomialSymmetricIdentity (mA invSym)
open EsymmAlphaTelescoping (heckeRoot esA prod_alpha_eq_pow_mul_u esA_top_eq_prod)

theorem aeval_esymm {B : Type} [CommRing B] (l : ℕ) (u : Fin (2 * Rank.r + 1) → B) (j : ℕ) :
    MvPolynomial.aeval (heckeRoot l u) (MvPolynomial.esymm Ixh ℤ j) = esA l u j := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]; rfl

theorem polynomial_mul_uOperator_eq_pow_mul_pow (l : ℕ) (b : Fin (2 * Rank.r + 1)) : ∃ (e C D v : ℕ) (Q : ℕ → MvPolynomial Ixh ℤ),
    ∀ (B : Type) [CommRing B] (u : Fin (2 * Rank.r + 1) → B) (t : ℕ → B), (∀ i, IsUnit (u i)) → u 0 = 1 →
      (∀ j ≤ 2 * Rank.r, esA l u j = (l : B) ^ (j * (j - 1) / 2) * t j) →
      (l : B) ^ v * (∑ k ∈ range D, MvPolynomial.aeval (fun i : Ixh => (l : B) ^ ((i.val + 1) * (i.val + 1 - 1) / 2) * t (i.val + 1)) (Q k) *
        ((l : B) ^ v * u b) ^ k) * u b = (l : B) ^ e * t (2 * Rank.r) ^ C := by
  have hr := (Rank.pos : 0 < Rank.r)
  obtain ⟨c, D, q, hq⟩ := invSym (2 * Rank.r) b.val (by omega) (by omega)
  refine ⟨(2 * Rank.r) * (2 * Rank.r - 1) / 2 * c, c, D, b.val * (b.val - 1) / 2, q, fun B _ u t hu h0 hs => ?_⟩
  have hφ := congrArg (MvPolynomial.aeval (heckeRoot l u)) hq
  simp only [map_mul, map_sum, map_pow, SubsetMonomialSymmetricIdentity.mA, map_prod, MvPolynomial.aeval_X] at hφ
  rw [prod_alpha_eq_pow_mul_u l u hu h0 b.val (by omega), ← esA_top_eq_prod, hs _ le_rfl] at hφ
  have e1 : ∀ k, MvPolynomial.aeval (heckeRoot l u) (MvPolynomial.aeval (fun i : Ixh => MvPolynomial.esymm Ixh ℤ (i + 1)) (q k)) =
      MvPolynomial.aeval (fun i : Ixh => (l : B) ^ ((i.val + 1) * (i.val + 1 - 1) / 2) * t (i.val + 1)) (q k) := fun k => by
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun f => MvPolynomial.aeval f (q k)) (funext fun i => ?_)
    rw [aeval_esymm, hs _ (by omega)]
  simp only [e1] at hφ
  rw [show (⟨b.val, by omega⟩ : Fin (2 * Rank.r + 1)) = b from rfl] at hφ
  rw [mul_pow, ← pow_mul] at hφ
  rw [← hφ]
  ring

end UOperatorInverseAtPlace
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace EsymmOperatorAtPlace

abbrev esymmAtPlace {ι : Type} (l j : ℕ) (a : ι) : MvPolynomial (UOperatorIndex ι) ℤ :=
  MvPolynomial.rename (fun b => (a, b)) (esymmUPolynomial l j)
abbrev uOperatorProductAtPlace {ι : Type} (a : ι) : MvPolynomial (UOperatorIndex ι) ℤ :=
  MvPolynomial.rename (fun b => (a, b)) (∏ b : Ixh, (MvPolynomial.X b.castSucc : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ))
abbrev Rut (ι : Type) : Type := MvPolynomial (UOperatorIndex ι ⊕ (ι × ℕ)) ℤ
abbrev inU {ι : Type} : MvPolynomial (UOperatorIndex ι) ℤ →ₐ[ℤ] Rut ι := MvPolynomial.rename Sum.inl
abbrev inT {ι : Type} : MvPolynomial (ι × ℕ) ℤ →ₐ[ℤ] Rut ι := MvPolynomial.rename Sum.inr
def satakeRelationGenerators {ι : Type} (l : ℕ) : Set (Rut ι) :=
  {x | ∃ a : ι, x = inU (.X (a, 0)) - 1} ∪
  {x | ∃ (a : ι) (j : ℕ), j ≤ 2 * Rank.r ∧
    x = inU (esymmAtPlace l j a) - ((l : Rut ι) ^ (j * (j - 1) / 2)) * inU (uOperatorProductAtPlace a) * inT (.X (a, j))} ∪
  {x | ∃ (a : ι) (j : ℕ), x = inT (.X (a, j)) - inT (.X (a, min j (2 * Rank.r)))}



theorem prod_pow_sub_one_eq_flg_mul (R : Type) [CommRing R] (l h : ℕ) :
    ∏ i ∈ Finset.Icc 1 h, ((l : R) ^ i - 1) = (fullFlagCount l h : R) * ((l : R) - 1) ^ h := by
  induction h with
  | zero => simp [fullFlagCount]
  | succ h ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih,
      show fullFlagCount l (h + 1) = fullFlagCount l h * ∑ k ∈ Finset.range (h + 1), l ^ k from Finset.prod_range_succ _ _,
      Nat.cast_mul, Nat.cast_sum, ← geom_sum_mul]
    push_cast
    ring

def resultantFactor {T : Type} [CommRing T] (l : ℕ) (t : ℕ → T) : T := MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres (2 * Rank.r) l)

theorem map_resultantFactor {T T' : Type} [CommRing T] [CommRing T'] (φ : T →+* T') (l : ℕ) (t : ℕ → T) :
    φ (resultantFactor l t) = resultantFactor l (φ ∘ t) := by
  simp only [resultantFactor]
  exact MvPolynomial.comp_aeval_apply (φ := φ.toIntAlgHom) (f := t) _

theorem genericHeckeElement_eq_flg_mul_resultantFactor {T : Type} [CommRing T] (l : ℕ) (t : ℕ → T) :
    genericHeckeElement₂ l t = (fullFlagCount l (2 * Rank.r) : T) * ((l : T) - 1) ^ (2 * Rank.r) * resultantFactor l t := by
  rw [genericHeckeElement₂, prod_pow_sub_one_eq_flg_mul]; rfl


open scoped IsMulCommutative in
theorem exAlg {σ Q : Type} [Ring Q] [Algebra ℤ Q] (d : σ → Q) (hd : ∀ i j, d i * d j = d j * d i) :
    ∃ f : MvPolynomial σ ℤ →ₐ[ℤ] Q, ∀ i, f (MvPolynomial.X i) = d i := by
  have hc : ∀ a ∈ Set.range d, ∀ b ∈ Set.range d, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hd i j
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin ℤ hc
  let e : σ → Algebra.adjoin ℤ (Set.range d) := fun i => ⟨d i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  exact ⟨(Algebra.adjoin ℤ (Set.range d)).val.comp (MvPolynomial.aeval e), fun i => by simp [e]⟩

section ev
variable {ι : Type} {S I : Type} [AddCommGroup S] [AddCommGroup I]

theorem mvPolynomial_end_mul_comm {σ M : Type} [AddCommGroup M] (ρ : MvPolynomial σ ℤ →+* Module.End ℤ M) (a b : MvPolynomial σ ℤ) :
    ρ a * ρ b = ρ b * ρ a := by rw [← map_mul, mul_comm, map_mul]

def lcm (g : Module.End ℤ I) : Module.End ℤ (S →ₗ[ℤ] I) where
  toFun φ := g ∘ₗ φ
  map_add' a b := by ext x; simp
  map_smul' c a := by ext x; simp
def rightCompOperator (g : Module.End ℤ S) : Module.End ℤ (S →ₗ[ℤ] I) where
  toFun φ := φ ∘ₗ g
  map_add' a b := by ext x; simp
  map_smul' c a := by ext x; simp

variable (ρU : MvPolynomial (UOperatorIndex ι) ℤ →+* Module.End ℤ I) (ρT : MvPolynomial (ι × ℕ) ℤ →+* Module.End ℤ S)

def leftRightCompositionAction : UOperatorIndex ι ⊕ (ι × ℕ) → Module.End ℤ (S →ₗ[ℤ] I) :=
  Sum.elim (fun g => lcm (ρU (.X g))) (fun t => rightCompOperator (ρT (.X t)))

theorem leftRightCompositionAction_comm (i j : UOperatorIndex ι ⊕ (ι × ℕ)) : leftRightCompositionAction ρU ρT i * leftRightCompositionAction ρU ρT j = leftRightCompositionAction ρU ρT j * leftRightCompositionAction ρU ρT i := by
  rcases i with g | t <;> rcases j with g' | t' <;> refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_ <;>
    simp only [leftRightCompositionAction, Sum.elim_inl, Sum.elim_inr, Module.End.mul_apply, lcm, rightCompOperator, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply]
  · exact congrArg (fun F : Module.End ℤ I => F (φ x)) (mvPolynomial_end_mul_comm ρU (.X g) (.X g'))
  · exact congrArg (fun F : Module.End ℤ S => φ (F x)) (mvPolynomial_end_mul_comm ρT (.X t') (.X t))

end ev

section ev2
variable {ι : Type} {S I : Type} [AddCommGroup S] [AddCommGroup I]
  (ρU : MvPolynomial (UOperatorIndex ι) ℤ →+* Module.End ℤ I) (ρT : MvPolynomial (ι × ℕ) ℤ →+* Module.End ℤ S)
  (f : Rut ι →ₐ[ℤ] Module.End ℤ (S →ₗ[ℤ] I))

theorem evC (c : ℤ) (φ : S →ₗ[ℤ] I) : f (MvPolynomial.C c) φ = c • φ := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rfl

variable {ρU ρT f} (hf : ∀ i, f (.X i) = leftRightCompositionAction ρU ρT i)
include hf

theorem evU (u : MvPolynomial (UOperatorIndex ι) ℤ) (φ : S →ₗ[ℤ] I) : f (inU u) φ = ρU u ∘ₗ φ := by
  induction u using MvPolynomial.induction_on generalizing φ with
  | C a =>
    rw [MvPolynomial.rename_C, evC, show (MvPolynomial.C a : MvPolynomial (UOperatorIndex ι) ℤ) = (a : MvPolynomial _ ℤ) from
      eq_intCast MvPolynomial.C a, map_intCast]
    ext x; simp
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, map_add, LinearMap.add_comp]
  | mul_X p g hp =>
    rw [map_mul, map_mul, Module.End.mul_apply, MvPolynomial.rename_X, hf, hp, map_mul, Module.End.mul_eq_comp,
      LinearMap.comp_assoc]
    rfl

theorem evT (t : MvPolynomial (ι × ℕ) ℤ) (φ : S →ₗ[ℤ] I) : f (inT t) φ = φ ∘ₗ ρT t := by
  induction t using MvPolynomial.induction_on generalizing φ with
  | C a =>
    rw [MvPolynomial.rename_C, evC, show (MvPolynomial.C a : MvPolynomial (ι × ℕ) ℤ) = (a : MvPolynomial _ ℤ) from
      eq_intCast MvPolynomial.C a, map_intCast]
    ext x; simp
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, map_add, LinearMap.comp_add]
  | mul_X p g hp =>
    rw [map_mul, map_mul, Module.End.mul_apply, MvPolynomial.rename_X, hf, hp, mul_comm, map_mul,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
    rfl

end ev2

section ev3
variable {ι : Type} {S I : Type} [AddCommGroup S] [AddCommGroup I]
  {ρU : MvPolynomial (UOperatorIndex ι) ℤ →+* Module.End ℤ I} {ρT : MvPolynomial (ι × ℕ) ℤ →+* Module.End ℤ S}
  {f : Rut ι →ₐ[ℤ] Module.End ℤ (S →ₗ[ℤ] I)} (hf : ∀ i, f (.X i) = leftRightCompositionAction ρU ρT i)
include hf

theorem evJ (l : ℕ) (pl : S →ₗ[ℤ] I) (h0 : ∀ a, ρU (.X (a, 0)) = 1)
    (hsat : ∀ a j, j ≤ 2 * Rank.r → ρU (esymmAtPlace l j a) ∘ₗ pl = (l ^ (j * (j - 1) / 2)) • (ρU (uOperatorProductAtPlace a) ∘ₗ pl ∘ₗ ρT (.X (a, j))))
    (hmin : ∀ a j, ρT (.X (a, j)) = ρT (.X (a, min j (2 * Rank.r))))
    (x : Rut ι) (hx : x ∈ Ideal.span (satakeRelationGenerators (ι := ι) l)) : f x pl = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    rcases h with ((⟨a, rfl⟩ | ⟨a, j, hj, rfl⟩) | ⟨a, j, rfl⟩)
    · rw [map_sub, LinearMap.sub_apply, evU hf, h0, map_one, Module.End.one_apply, Module.End.one_eq_id,
        LinearMap.id_comp, sub_self]
    · rw [map_sub, LinearMap.sub_apply, evU hf, hsat a j hj, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply, evT hf, evU hf, map_pow, map_natCast, ← Nat.cast_pow, Module.End.natCast_apply,
        sub_self]
    · rw [map_sub, LinearMap.sub_apply, evT hf, evT hf, ← hmin, sub_self]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

theorem isUnit_map_prod_X (hu : ∀ g, IsUnit (ρU (.X g))) (s : Finset (UOperatorIndex ι)) : IsUnit (ρU (∏ g ∈ s, .X g)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, map_one]; exact isUnit_one
  | insert g s hg ih => rw [Finset.prod_insert hg, map_mul]; exact (hu g).mul ih

end ev3

end EsymmOperatorAtPlace
end UnitaryVanishing
end
end
section
open Finset
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace RootDifferenceProductAtPlace
open EsymmAlphaTelescoping (heckeRoot esA)
variable {ι : Type} {B : Type} [CommRing B] (l : ℕ)

def vA (u : Fin (2 * Rank.r + 1) → B) : B :=
  ∏ x ∈ (univ : Finset (Ixh × Ixh)).filter (fun x => x.1 ≠ x.2), ((l : B) * heckeRoot l u x.1 - heckeRoot l u x.2)

theorem prod_off (f : Ixh → B) :
    ∏ x ∈ (univ : Finset (Ixh × Ixh)).filter (fun x => x.1 ≠ x.2), f x.1 = (∏ b, f b) ^ (2 * Rank.r - 1) ∧
    ∏ x ∈ (univ : Finset (Ixh × Ixh)).filter (fun x => x.1 ≠ x.2), f x.2 = (∏ b, f b) ^ (2 * Rank.r - 1) := by
  constructor
  · rw [prod_filter, Fintype.prod_prod_type, ← prod_pow]
    refine prod_congr rfl fun b _ => ?_
    rw [← prod_filter]
    show ∏ a ∈ (univ : Finset Ixh).filter (fun a => b ≠ a), f b = _
    rw [prod_const]
    simp [filter_ne, card_erase_of_mem]
  · rw [prod_filter, Fintype.prod_prod_type_right, ← prod_pow]
    refine prod_congr rfl fun c _ => ?_
    rw [← prod_filter]
    show ∏ a ∈ (univ : Finset Ixh).filter (fun a => a ≠ c), f c = _
    rw [prod_const]
    simp [filter_ne', card_erase_of_mem]

theorem rootDifferenceFactor_eq_prod_pow_mul_vA (u : Fin (2 * Rank.r + 1) → B) (hu : ∀ i, IsUnit (u i)) :
    ∏ x ∈ (univ : Finset (Ixh × Ixh)).filter (fun x => x.1 ≠ x.2),
      ((l : B) ^ (x.1.val + 1) * u x.1.succ * u x.2.castSucc - (l : B) ^ x.2.val * u x.2.succ * u x.1.castSucc) =
      (∏ b : Ixh, u b.castSucc) ^ (2 * (2 * Rank.r - 1)) * vA l u := by
  have e : ∀ x : Ixh × Ixh, (l : B) ^ (x.1.val + 1) * u x.1.succ * u x.2.castSucc - (l : B) ^ x.2.val * u x.2.succ * u x.1.castSucc =
      (u x.1.castSucc * u x.2.castSucc) * ((l : B) * heckeRoot l u x.1 - heckeRoot l u x.2) := fun x => by
    have h1 := Ring.mul_inverse_cancel _ (hu x.1.castSucc)
    have h2 := Ring.mul_inverse_cancel _ (hu x.2.castSucc)
    simp only [heckeRoot]
    linear_combination (-(l : B) ^ (x.1.val + 1) * u x.1.succ * u x.2.castSucc) * h1 +
      ((l : B) ^ x.2.val * u x.2.succ * u x.1.castSucc) * h2
  rw [prod_congr rfl fun x _ => e x, prod_mul_distrib, prod_mul_distrib, (prod_off (fun b => u b.castSucc)).1, (prod_off (fun b => u b.castSucc)).2, vA]
  ring

theorem pres_at (u : Fin (2 * Rank.r + 1) → B) :
    ∏ i : Ixh, ∏ j : Ixh, ((l : B) * heckeRoot l u i - heckeRoot l u j) =
      ((l : B) - 1) ^ (2 * Rank.r) * esA l u (2 * Rank.r) * vA l u := by
  rw [← Fintype.prod_prod_type' (f := fun i j => (l : B) * heckeRoot l u i - heckeRoot l u j),
    ← prod_filter_not_mul_prod_filter univ (fun x : Ixh × Ixh => x.1 ≠ x.2), vA, EsymmAlphaTelescoping.esA_top_eq_prod]
  congr 1
  rw [prod_filter, Fintype.prod_prod_type]
  simp only [not_not]
  rw [show ((l : B) - 1) ^ (2 * Rank.r) * ∏ b, heckeRoot l u b = ∏ b : Ixh, (((l : B) - 1) * heckeRoot l u b) by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_ite_eq univ i]
  simp only [mem_univ, if_true]; ring

end RootDifferenceProductAtPlace
end UnitaryVanishing
end
end
section
open Finset
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace PolynomialSplitting
open EsymmOperatorAtPlace (esymmAtPlace uOperatorProductAtPlace resultantFactor Rut inU inT)
open EsymmAlphaTelescoping (heckeRoot esA)

theorem decomp {ι : Type} (Φ : Rut ι) : ∃ (s : ℕ) (r : Fin s → MvPolynomial (UOperatorIndex ι) ℤ) (Pc : Fin s → MvPolynomial (ι × ℕ) ℤ),
    Φ = ∑ i, inU (r i) * _root_.UnitaryVanishing.EsymmOperatorAtPlace.inT (Pc i) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => exact ⟨1, fun _ => MvPolynomial.C a, fun _ => 1, by simp⟩
  | add p q hp hq =>
    obtain ⟨s, r, Pc, rfl⟩ := hp
    obtain ⟨s', r', Pc', rfl⟩ := hq
    refine ⟨s + s', Fin.append r r', Fin.append Pc Pc', ?_⟩
    rw [Fin.sum_univ_add]; simp
  | mul_X p v hp =>
    obtain ⟨s, r, Pc, rfl⟩ := hp
    rcases v with g | t
    · refine ⟨s, fun i => r i * .X g, Pc, ?_⟩
      rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
      rw [map_mul, MvPolynomial.rename_X]; ring
    · refine ⟨s, r, fun i => Pc i * .X t, ?_⟩
      rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
      rw [map_mul (_root_.UnitaryVanishing.EsymmOperatorAtPlace.inT (ι := ι)), MvPolynomial.rename_X]; ring

theorem aeval_split {ι B : Type} [CommRing B] (x : UOperatorIndex ι → B) (y : ι × ℕ → B) (r : MvPolynomial (UOperatorIndex ι) ℤ)
    (P : MvPolynomial (ι × ℕ) ℤ) :
    MvPolynomial.aeval (Sum.elim x y) (inU r * _root_.UnitaryVanishing.EsymmOperatorAtPlace.inT P) = MvPolynomial.aeval x r * MvPolynomial.aeval y P := by
  rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]; rfl

theorem genericHecke_polynomial_identity_single {ι : Type} [Fintype ι] [DecidableEq ι] (l m N : ℕ) (hN : 0 < N) :
    ∃ (e k : ℕ) (Φ : Rut ι),
      ∀ (B : Type) [CommRing B] (x : UOperatorIndex ι → B) (y : ι × ℕ → B), (∀ g, IsUnit (x g)) → (∀ a, x (a, 0) = 1) →
        (∀ a j, j ≤ 2 * Rank.r → MvPolynomial.aeval x (esymmAtPlace l j a) =
          (l : B) ^ (j * (j - 1) / 2) * MvPolynomial.aeval x (uOperatorProductAtPlace a) * y (a, j)) →
        (∀ a j, y (a, j) = y (a, min j (2 * Rank.r))) →
        MvPolynomial.aeval y ((l : MvPolynomial (ι × ℕ) ℤ) ^ e * (∏ a, .X (a, 2 * Rank.r)) ^ k *
          (∏ a, ((l : MvPolynomial (ι × ℕ) ℤ) - 1) ^ (2 * Rank.r) * resultantFactor l fun j => .X (a, j)) *
          (∏ a, _root_.UnitaryVanishing.genericHeckeElement₂ l fun j => .X (a, j)) ^ (N - 1)) =
          MvPolynomial.aeval x ((∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) * MvPolynomial.aeval (Sum.elim x y) Φ := by
  have hr := (Rank.pos : 0 < Rank.r)
  choose eb Cb Db vb Qb hb using fun b : Fin (2 * Rank.r + 1) => UOperatorInverseAtPlace.polynomial_mul_uOperator_eq_pow_mul_pow l b
  let Ψ : ι → Fin (2 * Rank.r + 1) → Rut ι := fun a b => (l : Rut ι) ^ vb b * ∑ k ∈ range (Db b),
      MvPolynomial.aeval (fun i : Ixh => (l : Rut ι) ^ ((i.val + 1) * (i.val + 1 - 1) / 2) *
        MvPolynomial.X (Sum.inr (a, i.val + 1))) (Qb b k) * ((l : Rut ι) ^ vb b * MvPolynomial.X (Sum.inl (a, b))) ^ k
  let M := 2 * (2 * Rank.r - 1) * N
  let Φ1 : Rut ι := (∏ a, ∏ b, Ψ a b) ^ m * (∏ a, ∏ b : Ixh, Ψ a b.castSucc) ^ M
  let E := Fintype.card ι * (m * ∑ b, eb b + M * ∑ b : Ixh, eb b.castSucc)
  let K := m * ∑ b, Cb b + M * ∑ b : Ixh, Cb b.castSucc
  let ch := 2 * Rank.r * (2 * Rank.r - 1) / 2
  let Zc : ι → Rut ι := fun a => ((l : Rut ι) - 1) ^ (2 * Rank.r) * ((l : Rut ι) ^ ch * MvPolynomial.X (Sum.inr (a, 2 * Rank.r)))
  refine ⟨E, K, Φ1 * (∏ a, ((l : Rut ι) - 1) ^ (2 * Rank.r) * Zc a) *
    (∏ a, (fullFlagCount l (2 * Rank.r) : Rut ι) * ((l : Rut ι) - 1) ^ (2 * Rank.r) * Zc a) ^ (N - 1), fun B _ x y hu h0 hs hm => ?_⟩
  have hsa : ∀ a, ∀ j ≤ 2 * Rank.r, esA l (fun i => x (a, i)) j = (l : B) ^ (j * (j - 1) / 2) * y (a, j) := fun a j hj =>
    EsymmAlphaTelescoping.esA_eq_pow_mul_of_satake_relation l _ (fun i => hu _) (fun j => y (a, j)) j (by simpa [MvPolynomial.aeval_rename, Function.comp_def] using hs a j hj)
  have hΨ : ∀ a b, MvPolynomial.aeval (Sum.elim x y) (Ψ a b) * x (a, b) = (l : B) ^ eb b * y (a, 2 * Rank.r) ^ Cb b := fun a b => by
    rw [← hb b B (fun i => x (a, i)) (fun j => y (a, j)) (fun i => hu _) (h0 a) (hsa a)]
    simp only [Ψ, map_mul, map_sum, map_pow, map_natCast, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_X, Sum.elim_inl,
      Sum.elim_inr]
  have hΦ1 : MvPolynomial.aeval (Sum.elim x y) Φ1 * (∏ a, ∏ b, x (a, b)) ^ m * (∏ a, ∏ b : Ixh, x (a, b.castSucc)) ^ M =
      (l : B) ^ E * (∏ a, y (a, 2 * Rank.r)) ^ K := by
    have e1 : MvPolynomial.aeval (Sum.elim x y) Φ1 * (∏ a, ∏ b, x (a, b)) ^ m * (∏ a, ∏ b : Ixh, x (a, b.castSucc)) ^ M =
        (∏ a, ∏ b, (MvPolynomial.aeval (Sum.elim x y) (Ψ a b) * x (a, b))) ^ m *
        (∏ a, ∏ b : Ixh, (MvPolynomial.aeval (Sum.elim x y) (Ψ a b.castSucc) * x (a, b.castSucc))) ^ M := by
      simp only [Φ1, map_mul, map_pow, map_prod, prod_mul_distrib, mul_pow]; ring
    rw [e1]
    simp only [hΨ, prod_mul_distrib, prod_pow_eq_pow_sum, card_univ, prod_pow, sum_const, smul_eq_mul, E, K]
    ring
  have hpv : ∀ a, MvPolynomial.aeval y (resultantFactor l fun j => (MvPolynomial.X (a, j) : MvPolynomial (ι × ℕ) ℤ)) =
      ((l : B) - 1) ^ (2 * Rank.r) * ((l : B) ^ ch * y (a, 2 * Rank.r)) * RootDifferenceProductAtPlace.vA l (fun i => x (a, i)) := fun a => by
    have e2 := EsymmOperatorAtPlace.map_resultantFactor (MvPolynomial.aeval y : MvPolynomial (ι × ℕ) ℤ →ₐ[ℤ] B).toRingHom l (fun j => (MvPolynomial.X (a, j) : MvPolynomial (ι × ℕ) ℤ))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, MvPolynomial.aeval_X] at e2
    rw [e2, EsymmOperatorAtPlace.resultantFactor, EsymmAlphaTelescoping.pres_eq l (fun i => x (a, i)) (fun j => y (a, j)) (EsymmAlphaTelescoping.hpoly_eq l _ _ (hsa a)),
      RootDifferenceProductAtPlace.pres_at, hsa a _ le_rfl]
  have hq : MvPolynomial.aeval x (clearedRootDifferenceProduct ι l) =
      ∏ a, (∏ b : Ixh, x (a, b.castSucc)) ^ (2 * (2 * Rank.r - 1)) * RootDifferenceProductAtPlace.vA l (fun i => x (a, i)) := by
    simp only [clearedRootDifferenceProduct, map_prod, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X]
    exact prod_congr rfl fun a _ => RootDifferenceProductAtPlace.rootDifferenceFactor_eq_prod_pow_mul_vA l (fun i => x (a, i)) (fun i => hu _)
  have hW : MvPolynomial.aeval x (∏ g, (MvPolynomial.X g : MvPolynomial (UOperatorIndex ι) ℤ)) = ∏ a, ∏ b, x (a, b) := by
    rw [map_prod]; simp only [MvPolynomial.aeval_X]; exact Fintype.prod_prod_type _
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, EsymmOperatorAtPlace.genericHeckeElement_eq_flg_mul_resultantFactor, map_mul, map_pow, map_prod, map_natCast, map_sub, map_one,
    MvPolynomial.aeval_X, hpv, hq, hW, Zc, Sum.elim_inr]
  rw [← hΦ1]
  simp only [prod_mul_distrib, prod_pow, mul_pow, M]
  ring

theorem genericHecke_pow_pred_polynomial_identity {ι : Type} [Fintype ι] [DecidableEq ι] (l m N : ℕ) (hN : 0 < N) :
    ∃ (e k s : ℕ) (Pc : Fin s → MvPolynomial (ι × ℕ) ℤ) (r : Fin s → MvPolynomial (UOperatorIndex ι) ℤ),
      ∀ (B : Type) [CommRing B] (x : UOperatorIndex ι → B) (y : ι × ℕ → B), (∀ g, IsUnit (x g)) → (∀ a, x (a, 0) = 1) →
        (∀ a j, j ≤ 2 * Rank.r → MvPolynomial.aeval x (esymmAtPlace l j a) =
          (l : B) ^ (j * (j - 1) / 2) * MvPolynomial.aeval x (uOperatorProductAtPlace a) * y (a, j)) →
        (∀ a j, y (a, j) = y (a, min j (2 * Rank.r))) →
        MvPolynomial.aeval y ((l : MvPolynomial (ι × ℕ) ℤ) ^ e * (∏ a, .X (a, 2 * Rank.r)) ^ k *
          (∏ a, ((l : MvPolynomial (ι × ℕ) ℤ) - 1) ^ (2 * Rank.r) * resultantFactor l fun j => .X (a, j)) *
          (∏ a, _root_.UnitaryVanishing.genericHeckeElement₂ l fun j => .X (a, j)) ^ (N - 1)) =
          ∑ i, MvPolynomial.aeval x (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) * MvPolynomial.aeval y (Pc i) := by
  obtain ⟨e, k, Φ, hΦ⟩ := genericHecke_polynomial_identity_single (ι := ι) l m N hN
  obtain ⟨s, r, Pc, rfl⟩ := _root_.UnitaryVanishing.PolynomialSplitting.decomp Φ
  refine ⟨e, k, s, Pc, r, fun B _ x y hu h0 hs hm => ?_⟩
  rw [hΦ B x y hu h0 hs hm, map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [aeval_split, map_mul, map_mul, map_mul]
  ring

end PolynomialSplitting
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open EsymmOperatorAtPlace (esymmAtPlace uOperatorProductAtPlace resultantFactor)
namespace PolynomialIdentityFlagFactor
theorem genericHecke_polynomial_identity_factored {ι : Type} [Fintype ι] [DecidableEq ι] (l m N : ℕ) (hN : 0 < N) :
    ∃ (e k s : ℕ) (Pc : Fin s → MvPolynomial (ι × ℕ) ℤ) (r : Fin s → MvPolynomial (UOperatorIndex ι) ℤ),
      ∀ (B : Type) [CommRing B] (x : UOperatorIndex ι → B) (y : ι × ℕ → B), (∀ g, IsUnit (x g)) → (∀ a, x (a, 0) = 1) →
        (∀ a j, j ≤ 2 * Rank.r → MvPolynomial.aeval x (esymmAtPlace l j a) =
          (l : B) ^ (j * (j - 1) / 2) * MvPolynomial.aeval x (uOperatorProductAtPlace a) * y (a, j)) →
        (∀ a j, y (a, j) = y (a, min j (2 * Rank.r))) →
        MvPolynomial.aeval y ((l : MvPolynomial (ι × ℕ) ℤ) ^ e * (∏ a, .X (a, 2 * Rank.r)) ^ k *
          (∏ a, ((l : MvPolynomial (ι × ℕ) ℤ) - 1) ^ (2 * Rank.r) * resultantFactor l fun j => .X (a, j)) *
          (∏ a, genericHeckeElement₂ l fun j => .X (a, j)) ^ (N - 1)) =
          ∑ i, MvPolynomial.aeval x (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) * MvPolynomial.aeval y (Pc i) :=
  PolynomialSplitting.genericHecke_pow_pred_polynomial_identity l m N hN


end PolynomialIdentityFlagFactor
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open EsymmOperatorAtPlace (esymmAtPlace uOperatorProductAtPlace resultantFactor genericHeckeElement_eq_flg_mul_resultantFactor Rut inU inT satakeRelationGenerators exAlg leftRightCompositionAction leftRightCompositionAction_comm evU evT evJ isUnit_map_prod_X)
namespace PolynomialAlgebraIdentity
theorem genericHecke_polynomial_identity {ι : Type} [Fintype ι] [DecidableEq ι] (l m N : ℕ) (hN : 0 < N) :
    ∃ (e k s : ℕ) (Pc : Fin s → MvPolynomial (ι × ℕ) ℤ) (r : Fin s → MvPolynomial (UOperatorIndex ι) ℤ)
      (L : MvPolynomial (ι × ℕ) ℤ),
      (l : MvPolynomial (ι × ℕ) ℤ) ^ e * (∏ a, .X (a, 2 * Rank.r)) ^ k * (∏ a, _root_.UnitaryVanishing.genericHeckeElement₂ l fun j => .X (a, j)) ^ N =
        (∏ _a : ι, fullFlagCount l (2 * Rank.r)) • L ∧
      ∀ (B : Type) [CommRing B] (x : UOperatorIndex ι → B) (y : ι × ℕ → B), (∀ g, IsUnit (x g)) → (∀ a, x (a, 0) = 1) →
        (∀ a j, j ≤ 2 * Rank.r → MvPolynomial.aeval x (esymmAtPlace l j a) =
          (l : B) ^ (j * (j - 1) / 2) * MvPolynomial.aeval x (uOperatorProductAtPlace a) * y (a, j)) →
        (∀ a j, y (a, j) = y (a, min j (2 * Rank.r))) →
        MvPolynomial.aeval y L =
          ∑ i, MvPolynomial.aeval x (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) * MvPolynomial.aeval y (Pc i) := by
  obtain ⟨e, k, s, Pc, r, hB⟩ := PolynomialIdentityFlagFactor.genericHecke_polynomial_identity_factored (ι := ι) l m N hN
  refine ⟨e, k, s, Pc, r, _, ?_, hB⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ, genericHeckeElement_eq_flg_mul_resultantFactor, nsmul_eq_mul, Nat.cast_prod, Finset.prod_mul_distrib]
  ring

theorem aeval_X_eq_ringHom {ι B : Type} [CommRing B] (π : Rut ι →+* B) (p : Rut ι) :
    MvPolynomial.aeval (fun i => π (MvPolynomial.X i)) p = π p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [show (MvPolynomial.C a : Rut ι) = (a : Rut ι) from eq_intCast MvPolynomial.C a]
  | add p q hp hq => simp [hp, hq]
  | mul_X p g hp => simp [hp]

theorem fromB {ι : Type} [Fintype ι] [DecidableEq ι] (l m N : ℕ) {s : ℕ} {Pc : Fin s → MvPolynomial (ι × ℕ) ℤ}
    {r : Fin s → MvPolynomial (UOperatorIndex ι) ℤ} {L : MvPolynomial (ι × ℕ) ℤ}
    (hB : ∀ (B : Type) [CommRing B] (x : UOperatorIndex ι → B) (y : ι × ℕ → B), (∀ g, IsUnit (x g)) → (∀ a, x (a, 0) = 1) →
        (∀ a j, j ≤ 2 * Rank.r → MvPolynomial.aeval x (esymmAtPlace l j a) =
          (l : B) ^ (j * (j - 1) / 2) * MvPolynomial.aeval x (uOperatorProductAtPlace a) * y (a, j)) →
        (∀ a j, y (a, j) = y (a, min j (2 * Rank.r))) →
        MvPolynomial.aeval y L =
          ∑ i, MvPolynomial.aeval x (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) * MvPolynomial.aeval y (Pc i))
    (B : Type) [CommRing B] (π : Rut ι →+* B) (hz : ∀ z ∈ satakeRelationGenerators (ι := ι) l, π z = 0)
    (hD : IsUnit (π (inU (∏ g, MvPolynomial.X g)))) :
    π (_root_.UnitaryVanishing.EsymmOperatorAtPlace.inT L - ∑ i, inU (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) * _root_.UnitaryVanishing.EsymmOperatorAtPlace.inT (Pc i)) = 0 := by
  have hU : ∀ u, MvPolynomial.aeval (fun g => π (MvPolynomial.X (Sum.inl g))) u = π (inU u) := fun u => by
    rw [← aeval_X_eq_ringHom π, MvPolynomial.aeval_rename]; rfl
  have hT : ∀ t, MvPolynomial.aeval (fun g => π (MvPolynomial.X (Sum.inr g))) t = π (_root_.UnitaryVanishing.EsymmOperatorAtPlace.inT t) := fun t => by
    rw [← aeval_X_eq_ringHom π, MvPolynomial.aeval_rename]; rfl
  have key := hB B (fun g => π (MvPolynomial.X (Sum.inl g))) (fun g => π (MvPolynomial.X (Sum.inr g)))
    (fun g => by
      refine isUnit_of_mul_isUnit_left (y := π (inU (∏ g' ∈ _root_.Finset.univ.erase g, MvPolynomial.X g'))) ?_
      rw [← map_mul, ← MvPolynomial.rename_X Sum.inl g, ← map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
      exact hD)
    (fun a => by
      have := hz _ (Or.inl (Or.inl ⟨a, rfl⟩))
      rw [map_sub, map_one, sub_eq_zero] at this
      simpa using this)
    (fun a j hj => by
      have := hz _ (Or.inl (Or.inr ⟨a, j, hj, rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      rw [hU, hU, this, map_mul, map_mul, map_pow, map_natCast, MvPolynomial.rename_X])
    (fun a j => by
      have := hz _ (Or.inr ⟨a, j, rfl⟩)
      rw [map_sub, sub_eq_zero] at this
      simpa using this)
  simp only [hU, hT] at key
  rw [map_sub, key, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm

theorem polCore {ι : Type} [Fintype ι] [DecidableEq ι] (l m N : ℕ) (hN : 0 < N) :
    ∃ (e k s K : ℕ) (Pc : Fin s → MvPolynomial (ι × ℕ) ℤ) (r : Fin s → MvPolynomial (UOperatorIndex ι) ℤ)
      (L : MvPolynomial (ι × ℕ) ℤ),
      (l : MvPolynomial (ι × ℕ) ℤ) ^ e * (∏ a, .X (a, 2 * Rank.r)) ^ k * (∏ a, _root_.UnitaryVanishing.genericHeckeElement₂ l fun j => .X (a, j)) ^ N =
        (∏ _a : ι, fullFlagCount l (2 * Rank.r)) • L ∧
      inU (∏ g, .X g) ^ K * (_root_.UnitaryVanishing.EsymmOperatorAtPlace.inT L - ∑ i, inU (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) * _root_.UnitaryVanishing.EsymmOperatorAtPlace.inT (Pc i)) ∈
        _root_.Ideal.span (satakeRelationGenerators (ι := ι) l) := by
  obtain ⟨e, k, s, Pc, r, L, hL, hB⟩ := genericHecke_polynomial_identity (ι := ι) l m N hN
  set J := _root_.Ideal.span (satakeRelationGenerators (ι := ι) l)
  set d := Ideal.Quotient.mk J (inU (∏ g, MvPolynomial.X g))
  have h0 := fromB l m N hB (Localization.Away d) ((algebraMap (Rut ι ⧸ J) (Localization.Away d)).comp (Ideal.Quotient.mk J))
    (fun z hz => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hz), map_zero])
    (IsLocalization.map_units (Localization.Away d) (⟨d, Submonoid.mem_powers d⟩ : Submonoid.powers d))
  rw [RingHom.comp_apply, ← map_zero (algebraMap (Rut ι ⧸ J) (Localization.Away d))] at h0
  obtain ⟨⟨c, K, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers d) h0
  rw [mul_zero] at hc
  change (Ideal.Quotient.mk J (inU (∏ g, MvPolynomial.X g))) ^ K * _ = 0 at hc
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hc
  exact ⟨e, k, s, K, Pc, r, L, hL, hc⟩

theorem algCore {ι : Type} [Fintype ι] [DecidableEq ι] (l m N : ℕ) (hN : 0 < N) :
    ∃ (e k s : ℕ) (Pc : Fin s → MvPolynomial (ι × ℕ) ℤ) (r : Fin s → MvPolynomial (UOperatorIndex ι) ℤ),
    ∀ (S I : Type) [AddCommGroup S] [AddCommGroup I]
      (ρU : MvPolynomial (UOperatorIndex ι) ℤ →+* Module.End ℤ I) (ρT : MvPolynomial (ι × ℕ) ℤ →+* Module.End ℤ S)
      (pu : I →ₗ[ℤ] S) (pl : S →ₗ[ℤ] I),
      (∀ g, IsUnit (ρU (.X g))) → (∀ a, ρU (.X (a, 0)) = 1) →
      pu ∘ₗ pl = (∏ _a : ι, fullFlagCount l (2 * Rank.r)) • _root_.LinearMap.id →
      (∀ a j, j ≤ 2 * Rank.r → ρU (esymmAtPlace l j a) ∘ₗ pl = (l ^ (j * (j - 1) / 2)) • (ρU (uOperatorProductAtPlace a) ∘ₗ pl ∘ₗ ρT (.X (a, j)))) →
      (∀ a j, ρT (.X (a, j)) = ρT (.X (a, min j (2 * Rank.r)))) →
      (∀ r t, ρT t ∘ₗ pu ∘ₗ ρU r ∘ₗ pl = pu ∘ₗ ρU r ∘ₗ pl ∘ₗ ρT t) →
      ρT ((l : MvPolynomial (ι × ℕ) ℤ) ^ e * (∏ a, .X (a, 2 * Rank.r)) ^ k * (∏ a, _root_.UnitaryVanishing.genericHeckeElement₂ l fun j => .X (a, j)) ^ N) =
        ∑ i, ρT (Pc i) ∘ₗ pu ∘ₗ ρU (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) ∘ₗ pl := by
  obtain ⟨e, k, s, K, Pc, r, L, hL, hJ⟩ := polCore (ι := ι) l m N hN
  refine ⟨e, k, s, Pc, r, fun S I _ _ ρU ρT pu pl hu h0 hpp hsat hmin hcom => ?_⟩
  obtain ⟨f, hf⟩ := exAlg (leftRightCompositionAction ρU ρT) (leftRightCompositionAction_comm ρU ρT)
  have h1 := evJ hf l pl h0 hsat hmin _ hJ
  rw [← map_pow, map_mul, Module.End.mul_apply, evU hf] at h1
  have hinj : Function.Injective (ρU ((∏ g, MvPolynomial.X g) ^ K)) := by
    rw [map_pow]
    exact ((Module.End.isUnit_iff _).mp ((isUnit_map_prod_X hf hu _root_.Finset.univ).pow K)).1
  have h2 : f (_root_.UnitaryVanishing.EsymmOperatorAtPlace.inT L - ∑ i, inU (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) * _root_.UnitaryVanishing.EsymmOperatorAtPlace.inT (Pc i)) pl = 0 := by
    refine _root_.LinearMap.ext fun x => hinj ?_
    have := LinearMap.congr_fun h1 x
    simpa using this
  have h3 : pl ∘ₗ ρT L = ∑ i, ρU (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) ∘ₗ pl ∘ₗ ρT (Pc i) := by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, evT hf, map_sum] at h2
    rw [h2, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Module.End.mul_apply, evT hf, evU hf]
  have h4 := hcom 1 L
  rw [map_one, Module.End.one_eq_id, _root_.LinearMap.id_comp, _root_.LinearMap.id_comp] at h4
  rw [hL, map_nsmul]
  calc (∏ _a : ι, fullFlagCount l (2 * Rank.r)) • ρT L = ρT L ∘ₗ pu ∘ₗ pl := by
        rw [hpp, LinearMap.comp_smul, _root_.LinearMap.comp_id]
    _ = pu ∘ₗ pl ∘ₗ ρT L := h4
    _ = ∑ i, pu ∘ₗ ρU (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) ∘ₗ pl ∘ₗ ρT (Pc i) := by
        rw [h3]; ext x; simp [map_sum]
    _ = _ := Finset.sum_congr rfl fun i _ => (hcom _ _).symm

end PolynomialAlgebraIdentity
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
variable [Rank]
namespace LocalFunctionPolynomial

open scoped IsMulCommutative in
theorem exists_alg {Q I : Type} [Ring Q] [Algebra ℤ Q] (d : I → Q) (hd : ∀ i j, d i * d j = d j * d i) :
    ∃ f : MvPolynomial I ℤ →ₐ[ℤ] Q, ∀ i, f (MvPolynomial.X i) = d i := by
  have hc : ∀ a ∈ Set.range d, ∀ b ∈ Set.range d, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hd i j
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin ℤ hc
  let e : I → Algebra.adjoin ℤ (Set.range d) := fun i => ⟨d i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  exact ⟨(Algebra.adjoin ℤ (Set.range d)).val.comp (MvPolynomial.aeval e), fun i => by simp [e]⟩

theorem fs_const {α B : Type} [AddCommGroup B] {s : Set α} (hs : s.Finite) (b : B) :
    ∑ᶠ c ∈ s, b = s.ncard • b := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, Set.ncard_eq_toFinset_card _ hs]

theorem flg_ne_zero (l m : ℕ) : fullFlagCount l m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  exact Nat.pos_iff_ne_zero.1 (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩)

section grp
variable {Γ : Type} [Group Γ] {A : Type} [AddCommGroup A]

def leftTranslateInvariant (H : Subgroup Γ) (y : Γ) : Module.End ℤ (RightInvariantFunctions₄ H A) :=
  AddMonoidHom.toIntLinearMap
  { toFun := fun f => ⟨fun z => f.1 (y * z), fun z k hk => by
      show f.1 (y * (z * k)) = f.1 (y * z)
      rw [← mul_assoc]
      exact f.2 _ k hk⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem leftTranslateInvariant_val (H : Subgroup Γ) (y : Γ) (f : RightInvariantFunctions₄ H A) (z : Γ) : (leftTranslateInvariant (A := A) H y f).1 z = f.1 (y * z) := rfl

theorem doubleCosetOperator_left_translate (H₁ H₂ : Subgroup Γ) (g : Γ) (F : Γ → A) (y z : Γ) :
    doubleCosetOperator₄ H₁ H₂ g (fun w => F (y * w)) z = doubleCosetOperator₄ H₁ H₂ g F (y * z) := by
  simp only [doubleCosetOperator₄, mul_assoc]

theorem doubleCosetOperator_eq_translate_apply_one (H₁ H₂ : Subgroup Γ) (g : Γ) (F : Γ → A) (y : Γ) :
    doubleCosetOperator₄ H₁ H₂ g F y = doubleCosetOperator₄ H₁ H₂ g (fun w => F (y * w)) 1 := by
  simp only [doubleCosetOperator₄, one_mul]

theorem orb_smul {K J : Subgroup Γ} {y c : Γ ⧸ J} (hc : c ∈ MulAction.orbit K y) {k : Γ} (hk : k ∈ K) :
    k • c ∈ MulAction.orbit K y := by
  obtain ⟨k', e⟩ := hc
  refine ⟨⟨k, hk⟩ * k', ?_⟩
  simp only at e ⊢
  rw [← e, mul_smul]
  rfl

theorem rInv_doubleCosetOperator_of_rInv {K J : Subgroup Γ} (g : Γ) {f : Γ → A} (hf : IsRightInvariantUnder J f) : IsRightInvariantUnder K (doubleCosetOperator₄ K J g f) := by
  intro x k hk
  rw [doubleCosetOperator₄, doubleCosetOperator₄]
  refine finsum_mem_eq_of_bijOn (fun c => k • c) ⟨fun c hc => orb_smul hc hk,
    fun a _ b _ h => MulAction.injective k h, fun c hc => ⟨k⁻¹ • c, orb_smul hc (inv_mem hk),
      smul_inv_smul k c⟩⟩ fun c _ => ?_
  obtain ⟨j, hj, e⟩ := UnitarySimilitudeShimura.CC.out_smul (K := J) k c
  rw [e, show x * (k * c.out * j) = x * k * c.out * j by group, hf _ j hj]

def opEnd (H : Subgroup Γ) (g : Γ) (hfin : (MulAction.orbit H (g : Γ ⧸ H)).Finite) : Module.End ℤ (RightInvariantFunctions₄ H A) :=
  AddMonoidHom.toIntLinearMap
  { toFun := fun f => ⟨doubleCosetOperator₄ H H g f.1, rInv_doubleCosetOperator_of_rInv g f.2⟩
    map_zero' := Subtype.ext (funext fun x => by
      show ∑ᶠ c ∈ MulAction.orbit H (g : Γ ⧸ H), (0 : A) = 0
      simp)
    map_add' := fun f f' => Subtype.ext (funext fun x => by
      show ∑ᶠ c ∈ MulAction.orbit H (g : Γ ⧸ H), (f.1 (x * c.out) + f'.1 (x * c.out)) =
        ∑ᶠ c ∈ MulAction.orbit H (g : Γ ⧸ H), f.1 (x * c.out) + ∑ᶠ c ∈ MulAction.orbit H (g : Γ ⧸ H), f'.1 (x * c.out)
      exact finsum_mem_add_distrib hfin) }

theorem opEnd_val (H : Subgroup Γ) (g : Γ) (hfin : (MulAction.orbit H (g : Γ ⧸ H)).Finite) (f : RightInvariantFunctions₄ H A) :
    (opEnd (A := A) H g hfin f).1 = doubleCosetOperator₄ H H g f.1 := rfl

theorem comm_tr (H : Subgroup Γ) (g : Γ) (T : Module.End ℤ (RightInvariantFunctions₄ H A)) (hT : ∀ f, (T f).1 = doubleCosetOperator₄ H H g f.1)
    (y : Γ) : Commute T (leftTranslateInvariant H y) := LinearMap.ext fun f => Subtype.ext (funext fun z => by
  show (T (leftTranslateInvariant (A := A) H y f)).1 z = (T f).1 (y * z)
  rw [hT, hT]
  exact doubleCosetOperator_left_translate H H g f.1 y z)

end grp

section place
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E}
  {l : ℕ} {hl : l ≠ 0} {A : Type} [AddCommGroup A]

theorem mem_prL_iff {S : Set ℕ} {k : GG v} : k ∈ prL v l hl S ↔ ∀ a, k a ∈ ParahoricSubgroup (v a) l hl S := by
  simp [prL, Subgroup.mem_pi]

theorem update_one_mem_prL {S : Set ℕ} {k : GG v} (hk : k ∈ prL v l hl S) (a : ι) :
    Function.update k a 1 ∈ prL v l hl S := by
  rw [mem_prL_iff] at hk ⊢
  intro b
  by_cases h : b = a
  · subst h
    simp only [Function.update_self]
    exact one_mem _
  · rw [Function.update_of_ne h]
    exact hk b

theorem single_mem {S : Set ℕ} (a : ι) {y : LocalGL₃ (v a)} (hy : y ∈ ParahoricSubgroup (v a) l hl S) :
    (Pi.mulSingle a y : GG v) ∈ prL v l hl S := by
  rw [mem_prL_iff]
  intro b
  by_cases h : b = a
  · subst h
    simpa using hy
  · rw [Pi.mulSingle_eq_of_ne h]
    exact one_mem _

theorem mul_single_eq (x k : GG v) (a : ι) (y : LocalGL₃ (v a)) :
    x * k * Pi.mulSingle a y = x * Pi.mulSingle a (k a * y) * Function.update k a 1 := by
  funext b
  by_cases h : b = a
  · subst h
    simp [mul_assoc]
  · simp [Pi.mulSingle_eq_of_ne h, Function.update_of_ne h]

theorem loc_inv {S : Set ℕ} {f : GG v → A} (hf : IsRightInvariantUnder (prL v l hl S) f) (a : ι) (x : GG v) :
    IsRightInvariantUnder (ParahoricSubgroup (v a) l hl S) (fun z => f (x * Pi.mulSingle a z)) := fun y h hh => by
  simp only
  rw [Pi.mulSingle_mul, ← mul_assoc, hf _ _ (single_mem a hh)]

def restrictToPlace {S : Set ℕ} (a : ι) (x : GG v) (f : RightInvariantFunctions₄ (prL v l hl S) A) : RightInvariantFunctions₄ (ParahoricSubgroup (v a) l hl S) A :=
  ⟨fun z : LocalGL₃ (v a) => f.1 (x * (Pi.mulSingle a z : GG v)), loc_inv (f := f.1) f.2 a x⟩

theorem restrictToPlace_val {S : Set ℕ} (a : ι) (x : GG v) (f : RightInvariantFunctions₄ (prL v l hl S) A) (z : LocalGL₃ (v a)) :
    (restrictToPlace a x f).1 z = f.1 (x * Pi.mulSingle a z) := rfl

theorem restrictToPlace_apply_one {S : Set ℕ} (a : ι) (x : GG v) (f : RightInvariantFunctions₄ (prL v l hl S) A) : (restrictToPlace a x f).1 1 = f.1 x := by
  rw [restrictToPlace_val, Pi.mulSingle_one, mul_one]

theorem restrictToPlace_zero {S : Set ℕ} (a : ι) (x : GG v) : restrictToPlace a x (0 : RightInvariantFunctions₄ (prL v l hl S) A) = 0 := rfl

theorem restrictToPlace_add {S : Set ℕ} (a : ι) (x : GG v) (f g : RightInvariantFunctions₄ (prL v l hl S) A) :
    restrictToPlace a x (f + g) = restrictToPlace a x f + restrictToPlace a x g := rfl

theorem restrictToPlace_mul_mulSingle {S : Set ℕ} (a : ι) (x : GG v) (z : LocalGL₃ (v a)) (f : RightInvariantFunctions₄ (prL v l hl S) A) :
    restrictToPlace a (x * Pi.mulSingle a z) f = leftTranslateInvariant (A := A) _ z (restrictToPlace a x f) :=
  Subtype.ext (funext fun w => by
    show f.1 (x * Pi.mulSingle a z * Pi.mulSingle a w) = f.1 (x * Pi.mulSingle a (z * w))
    rw [mul_assoc, ← Pi.mulSingle_mul])

theorem restrictToPlace_mul_of_mem {S : Set ℕ} (a : ι) (x k : GG v) (hk : k ∈ prL v l hl S) (f : RightInvariantFunctions₄ (prL v l hl S) A) :
    restrictToPlace a (x * k) f = leftTranslateInvariant (A := A) _ (k a) (restrictToPlace a x f) :=
  Subtype.ext (funext fun w => by
    show f.1 (x * k * Pi.mulSingle a w) = f.1 (x * Pi.mulSingle a (k a * w))
    rw [mul_single_eq, f.2 _ _ (update_one_mem_prL hk a)])

theorem restrictToPlace_iwahoriOperator (M : HMod v l hl A) (a : ι)
    (ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ (RightInvariantFunctions₄ (IwH (v a) l hl) A))
    (hρ : ∀ j f, (ρ (.X j) f).1 = opU (v a) l hl j.val f.1) (j : Fin (2 * Rank.r + 1)) (x : GG v)
    (f : RightInvariantFunctions₄ (prL v l hl sAll) A) : restrictToPlace a x (M.ρU (.X (a, j)) f) = ρ (.X j) (restrictToPlace a x f) :=
  Subtype.ext (funext fun z => by
    rw [restrictToPlace_val, M.hU, hρ]
    show doubleCosetOperator₄ (IwH (v a) l hl) (IwH (v a) l hl) (lam (v a) l hl j.val)
        (fun y => f.1 (x * Pi.mulSingle a z * Pi.mulSingle a y)) 1 =
      doubleCosetOperator₄ (IwH (v a) l hl) (IwH (v a) l hl) (lam (v a) l hl j.val) (fun w => f.1 (x * Pi.mulSingle a w)) z
    rw [doubleCosetOperator_eq_translate_apply_one _ _ _ _ z]
    congr 1
    funext w
    rw [mul_assoc, ← Pi.mulSingle_mul])

theorem rename_operator_apply_eq_restrictToPlace (M : HMod v l hl A) (a : ι)
    (ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ (RightInvariantFunctions₄ (IwH (v a) l hl) A))
    (hρ : ∀ j f, (ρ (.X j) f).1 = opU (v a) l hl j.val f.1) (p : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ) :
    ∀ (f : RightInvariantFunctions₄ (prL v l hl sAll) A) (x : GG v),
      (M.ρU (MvPolynomial.rename (fun b => (a, b)) p) f).1 x = (ρ p (restrictToPlace a x f)).1 1 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro f x
    rw [MvPolynomial.rename_C, show (MvPolynomial.C c : MvPolynomial (UOperatorIndex ι) ℤ) = (c : MvPolynomial (UOperatorIndex ι) ℤ) from
      eq_intCast _ c, show (MvPolynomial.C c : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ) = (c : MvPolynomial _ ℤ) from
      eq_intCast _ c, map_intCast, map_intCast, Module.End.intCast_apply, Module.End.intCast_apply]
    show c • f.1 x = c • (restrictToPlace a x f).1 1
    rw [restrictToPlace_apply_one]
  | add p q hp hq =>
    intro f x
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, hp, hq]
  | mul_X p j hp =>
    intro f x
    simp only [map_mul, MvPolynomial.rename_X, Module.End.mul_apply]
    rw [hp, restrictToPlace_iwahoriOperator M a ρ hρ]

end place

end LocalFunctionPolynomial
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
variable [Rank]
namespace LocalCardinalityProduct
open LocalFunctionPolynomial

theorem rightInvariantFunctions_nsmul_apply {Γ A : Type} [Group Γ] [AddCommGroup A] {H : Subgroup Γ} (n : ℕ) (Y : RightInvariantFunctions₄ H A) (z : Γ) :
    (n • Y).1 z = n • Y.1 z := rfl

theorem exists_loc (hc : UOperatorsCommute) (hcu : LevelDoubleCosetDecomposition) (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ)
    (hl : l ≠ 0) (hd : DegOne u l) (A : Type) [AddCommGroup A] :
    ∃ ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A),
      ∀ j f, (ρ (.X j) f).1 = opU u l hl j.val f.1 := by
  have hfin : ∀ j : ℕ, (MulAction.orbit (IwH u l hl) ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl)).Finite :=
    fun j => (hcu E u l hl hd sAll).2.1 sAll _
  let d : Fin (2 * Rank.r + 1) → Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A) := fun j => opEnd _ _ (hfin j.val)
  have cd : ∀ i j, d i * d j = d j * d i := fun i j => LinearMap.ext fun f => Subtype.ext (by
    show doubleCosetOperator₄ _ _ (lam u l hl i.val) (doubleCosetOperator₄ _ _ (lam u l hl j.val) f.1) =
      doubleCosetOperator₄ _ _ (lam u l hl j.val) (doubleCosetOperator₄ _ _ (lam u l hl i.val) f.1)
    exact (hc E u l hl hd sAll (Or.inl rfl) A f.1 i.val j.val (Nat.lt_succ_iff.1 i.isLt)
      (Nat.lt_succ_iff.1 j.isLt) f.2).2)
  obtain ⟨φ, hφ⟩ := exists_alg d cd
  exact ⟨φ.toRingHom, fun j f => by
    show (φ (.X j) f).1 = _
    rw [hφ]
    rfl⟩

section place
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E}
  {l : ℕ} {hl : l ≠ 0} {A : Type} [AddCommGroup A]

def extendOperatorFromPlace (a : ι) (W : Module.End ℤ (RightInvariantFunctions₄ (IwH (v a) l hl) A)) (cW : ∀ y, Commute W (leftTranslateInvariant (A := A) _ y)) :
    Module.End ℤ (RightInvariantFunctions₄ (prL v l hl sAll) A) := AddMonoidHom.toIntLinearMap
  { toFun := fun f => ⟨fun x => (W (restrictToPlace a x f)).1 1, fun x k hk => by
      show (W (restrictToPlace a (x * k) f)).1 1 = (W (restrictToPlace a x f)).1 1
      rw [restrictToPlace_mul_of_mem a x k hk, ← Module.End.mul_apply, (cW (k a)).eq, Module.End.mul_apply, leftTranslateInvariant_val, mul_one]
      simpa using (W (restrictToPlace a x f)).2 1 (k a) (mem_prL_iff.1 hk a)⟩
    map_zero' := Subtype.ext (funext fun x => by
      show (W (restrictToPlace a x 0)).1 1 = 0
      rw [restrictToPlace_zero, map_zero]
      rfl)
    map_add' := fun f g => Subtype.ext (funext fun x => by
      show (W (restrictToPlace a x (f + g))).1 1 = (W (restrictToPlace a x f)).1 1 + (W (restrictToPlace a x g)).1 1
      rw [restrictToPlace_add, map_add]
      rfl) }

theorem extendOperatorFromPlace_val (a : ι) (W : Module.End ℤ (RightInvariantFunctions₄ (IwH (v a) l hl) A)) (cW : ∀ y, Commute W (leftTranslateInvariant (A := A) _ y))
    (f : RightInvariantFunctions₄ (prL v l hl sAll) A) (x : GG v) : (extendOperatorFromPlace a W cW f).1 x = (W (restrictToPlace a x f)).1 1 := rfl

theorem restrictToPlace_extendOperatorFromPlace (a : ι) (W : Module.End ℤ (RightInvariantFunctions₄ (IwH (v a) l hl) A)) (cW : ∀ y, Commute W (leftTranslateInvariant (A := A) _ y))
    (f : RightInvariantFunctions₄ (prL v l hl sAll) A) (x : GG v) : restrictToPlace a x (extendOperatorFromPlace a W cW f) = W (restrictToPlace a x f) :=
  Subtype.ext (funext fun z => by
    rw [restrictToPlace_val, extendOperatorFromPlace_val, restrictToPlace_mul_mulSingle, ← Module.End.mul_apply, (cW z).eq, Module.End.mul_apply, leftTranslateInvariant_val, mul_one])

theorem unit_glob (M : HMod v l hl A) (a : ι)
    (ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ (RightInvariantFunctions₄ (IwH (v a) l hl) A))
    (hρ : ∀ j f, (ρ (.X j) f).1 = opU (v a) l hl j.val f.1) (j : Fin (2 * Rank.r + 1))
    (hu : IsUnit (ρ (.X j))) : IsUnit (M.ρU (.X (a, j))) := by
  obtain ⟨w, hw⟩ := hu
  have cX : ∀ y, Commute (ρ (.X j)) (leftTranslateInvariant (A := A) _ y) := comm_tr _ (lam (v a) l hl j.val) _ (hρ j)
  have cW : ∀ y, Commute (↑w⁻¹ : Module.End ℤ (RightInvariantFunctions₄ (IwH (v a) l hl) A)) (leftTranslateInvariant (A := A) _ y) := fun y =>
    (show Commute (w : Module.End ℤ (RightInvariantFunctions₄ (IwH (v a) l hl) A)) (leftTranslateInvariant (A := A) _ y) by rw [hw]; exact cX y).units_inv_left
  refine ⟨⟨M.ρU (.X (a, j)), extendOperatorFromPlace a _ cW, LinearMap.ext fun f => Subtype.ext (funext fun x => ?_),
    LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)⟩, rfl⟩
  · rw [Module.End.mul_apply, Module.End.one_apply, ← restrictToPlace_apply_one a x (M.ρU _ (extendOperatorFromPlace a _ cW f)), restrictToPlace_iwahoriOperator M a ρ hρ,
      restrictToPlace_extendOperatorFromPlace, ← hw, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply, restrictToPlace_apply_one]
  · rw [Module.End.mul_apply, Module.End.one_apply, extendOperatorFromPlace_val, restrictToPlace_iwahoriOperator M a ρ hρ, ← hw, ← Module.End.mul_apply,
      Units.inv_mul, Module.End.one_apply, restrictToPlace_apply_one]

theorem sat_glob (M : HMod v l hl A) (a : ι)
    (ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ (RightInvariantFunctions₄ (IwH (v a) l hl) A))
    (hρ : ∀ j f, (ρ (.X j) f).1 = opU (v a) l hl j.val f.1) (j : ℕ) (hj : j ≤ 2 * Rank.r)
    (hs : ∀ f g : RightInvariantFunctions₄ (IwH (v a) l hl) A, IsRightInvariantUnder (MxH (v a) l hl) f.1 → g.1 = opT (v a) l hl j f.1 →
      ρ (esymmUPolynomial l j) f = l ^ (j * (j - 1) / 2) • ρ (∏ b : Ixh, .X b.castSucc) g) :
    M.ρU (MvPolynomial.rename (fun b => (a, b)) (esymmUPolynomial l j)) ∘ₗ M.pl =
      (l ^ (j * (j - 1) / 2)) • (M.ρU (MvPolynomial.rename (fun b => (a, b))
        (∏ b : Ixh, (MvPolynomial.X b.castSucc : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ))) ∘ₗ
        M.pl ∘ₗ M.ρT (.X (a, j))) := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  have h1 : IsRightInvariantUnder (MxH (v a) l hl) (restrictToPlace a x (M.pl f)).1 := by
    show IsRightInvariantUnder _ (fun z => (M.pl f).1 (x * Pi.mulSingle a z))
    rw [M.hpl]
    exact loc_inv (f := f.1) f.2 a x
  have h2 : (restrictToPlace a x (M.pl (M.ρT (.X (a, j)) f))).1 = opT (v a) l hl j (restrictToPlace a x (M.pl f)).1 := funext fun z => by
    show (M.pl (M.ρT (.X (a, j)) f)).1 (x * Pi.mulSingle a z) =
      doubleCosetOperator₄ (MxH (v a) l hl) (MxH (v a) l hl) (lam (v a) l hl j) (fun w => (M.pl f).1 (x * Pi.mulSingle a w)) z
    rw [M.hpl, M.hT, M.hpl, min_eq_left hj, doubleCosetOperator_eq_translate_apply_one _ _ _ _ z]
    show doubleCosetOperator₄ (MxH (v a) l hl) (MxH (v a) l hl) (lam (v a) l hl j)
        (fun y => f.1 (x * Pi.mulSingle a z * Pi.mulSingle a y)) 1 = _
    congr 1
    funext w
    rw [mul_assoc, ← Pi.mulSingle_mul]
  rw [LinearMap.comp_apply, rename_operator_apply_eq_restrictToPlace M a ρ hρ, hs _ _ h1 h2, LinearMap.smul_apply, rightInvariantFunctions_nsmul_apply, rightInvariantFunctions_nsmul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, rename_operator_apply_eq_restrictToPlace M a ρ hρ]

theorem prL_sAll_le_prL_empty : prL v l hl sAll ≤ prL v l hl ∅ := fun k hk => mem_prL_iff.2 fun a => by
  rw [show ParahoricSubgroup (v a) l hl ∅ = KLf (v a) by simp [ParahoricSubgroup]]
  exact (mem_prL_iff.1 hk a).1

theorem trace_comp_inclusion_eq_ncard_smul (M : HMod v l hl A)
    (hfin : (MulAction.orbit (prL v l hl ∅) ((1 : GG v) : GG v ⧸ prL v l hl sAll)).Finite) :
    M.pu ∘ₗ M.pl = (MulAction.orbit (prL v l hl ∅) ((1 : GG v) : GG v ⧸ prL v l hl sAll)).ncard • LinearMap.id :=
  LinearMap.ext fun f => Subtype.ext (funext fun x => by
    rw [LinearMap.comp_apply, M.hpu, M.hpl, LinearMap.smul_apply, rightInvariantFunctions_nsmul_apply, LinearMap.id_apply, doubleCosetOperator₄,
      finsum_mem_congr rfl (fun c hc => ?_), fs_const hfin]
    obtain ⟨k, rfl⟩ := hc
    have e1 : k • ((1 : GG v) : GG v ⧸ prL v l hl sAll) = (((k : GG v)) : GG v ⧸ prL v l hl sAll) := by
      show (((k : GG v) * 1 : GG v) : GG v ⧸ prL v l hl sAll) = _
      rw [mul_one]
    obtain ⟨j, hj, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := prL v l hl sAll) (k : GG v)
    show f.1 (x * (k • ((1 : GG v) : GG v ⧸ prL v l hl sAll)).out) = f.1 x
    rw [e1, e, ← mul_assoc, f.2 _ _ (prL_sAll_le_prL_empty hj), f.2 _ _ k.2])

theorem card_prod (c : ι → ℕ) (hloc : ∀ a, (MulAction.orbit (ParahoricSubgroup (v a) l hl ∅)
      ((1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)).ncard = c a) :
    (MulAction.orbit (prL v l hl ∅) ((1 : GG v) : GG v ⧸ prL v l hl sAll)).ncard = ∏ a, c a := by
  let Φ : GG v ⧸ prL v l hl sAll → ∀ a, LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll :=
    fun c a => ((c.out a : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)
  have inj : Function.Injective Φ := by
    intro c d h
    have h2 : ((c.out : GG v) : GG v ⧸ prL v l hl sAll) = (d.out : GG v) :=
      QuotientGroup.eq.2 (mem_prL_iff.2 fun a => by
        have := QuotientGroup.eq.1 (congrFun h a)
        simpa using this)
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h2
  have img : Φ '' MulAction.orbit (prL v l hl ∅) ((1 : GG v) : GG v ⧸ prL v l hl sAll) =
      Set.pi Set.univ fun a => MulAction.orbit (ParahoricSubgroup (v a) l hl ∅)
        ((1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll) := by
    refine Set.Subset.antisymm ?_ fun d hd => ?_
    · rintro _ ⟨c, ⟨k, rfl⟩, rfl⟩ a -
      have e1 : k • ((1 : GG v) : GG v ⧸ prL v l hl sAll) = (((k : GG v)) : GG v ⧸ prL v l hl sAll) := by
        show (((k : GG v) * 1 : GG v) : GG v ⧸ prL v l hl sAll) = _
        rw [mul_one]
      obtain ⟨j, hj, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := prL v l hl sAll) (k : GG v)
      refine ⟨⟨(k : GG v) a, mem_prL_iff.1 k.2 a⟩, ?_⟩
      show _ = ((((k • ((1 : GG v) : GG v ⧸ prL v l hl sAll)).out a : LocalGL₃ (v a))) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)
      rw [e1, e, Pi.mul_apply, QuotientGroup.mk_mul_of_mem _ (mem_prL_iff.1 hj a)]
      show ((((k : GG v) a) * 1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll) = _
      rw [mul_one]
    · choose kk hkk using fun a => hd a (Set.mem_univ a)
      let K : GG v := fun a => (kk a : LocalGL₃ (v a))
      refine ⟨(K : GG v ⧸ prL v l hl sAll), ⟨⟨K, mem_prL_iff.2 fun a => (kk a).2⟩, ?_⟩, ?_⟩
      · show ((K * 1 : GG v) : GG v ⧸ prL v l hl sAll) = _
        rw [mul_one]
      · funext a
        obtain ⟨j, hj, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := prL v l hl sAll) K
        show ((((K : GG v ⧸ prL v l hl sAll)).out a : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll) = d a
        rw [e, Pi.mul_apply, QuotientGroup.mk_mul_of_mem _ (mem_prL_iff.1 hj a), ← hkk a]
        show _ = (((kk a : LocalGL₃ (v a)) * 1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)
        rw [mul_one]
  rw [← Set.ncard_image_of_injective _ inj, img, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi _),
    Nat.card_pi]
  exact Finset.prod_congr rfl fun a _ => by rw [Nat.card_coe_set_eq, hloc]

end place

theorem card_loc (hn : IwahoriHeckeGenerationCounts) (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0)
    (hd : DegOne u l) :
    (MulAction.orbit (MxH u l hl) ((1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl)).ncard = fullFlagCount l (2 * Rank.r) := by
  have h := congrFun ((hn E u l hl hd ℤ (fun _ => (1 : ℤ))).2.2 (fun _ _ _ => rfl)).1 1
  change ∑ᶠ c ∈ MulAction.orbit (MxH u l hl) ((1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl), (1 : ℤ) =
    fullFlagCount l (2 * Rank.r) • (1 : ℤ) at h
  have hfin : (MulAction.orbit (MxH u l hl) ((1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl)).Finite := by
    by_contra hinf
    rw [finsum_mem_eq_zero_of_infinite (by rwa [Function.support_const one_ne_zero, Set.inter_univ]),
      nsmul_eq_mul, mul_one] at h
    exact flg_ne_zero _ _ (by exact_mod_cast h.symm)
  rw [fs_const hfin, nsmul_eq_mul, mul_one, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

end LocalCardinalityProduct
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace ProductHeckeRelations₂

open EsymmOperatorAtPlace (esymmAtPlace uOperatorProductAtPlace)

theorem plQ (hcu : LevelDoubleCosetDecomposition) (hc : UOperatorsCommute) (hn : IwahoriHeckeGenerationCounts) (hs : SatakeActionOnSphericalVectors) (hp : SphericalAlgebraCommutative) (E : Type) [Field E] [NumberField E]
    (ι : Type) [Fintype ι]
    [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (hd : ∀ a, DegOne (v a) l)
    (A : Type) [AddCommGroup A] [Module ℚ A] (M : HMod v l hl A) :
    (∀ g, IsUnit (M.ρU (.X g))) ∧ (∀ a, M.ρU (.X (a, 0)) = 1) ∧
    M.pu ∘ₗ M.pl = (∏ _a : ι, fullFlagCount l (2 * Rank.r)) • LinearMap.id ∧
    ∀ a j, j ≤ 2 * Rank.r → M.ρU (esymmAtPlace l j a) ∘ₗ M.pl = (l ^ (j * (j - 1) / 2)) • (M.ρU (uOperatorProductAtPlace a) ∘ₗ M.pl ∘ₗ M.ρT (.X (a, j))) := by
  choose ρ hρ using fun a => LocalCardinalityProduct.exists_loc hc hcu E (v a) l hl (hd a) A
  have hloc : ∀ a, (MulAction.orbit (ParahoricSubgroup (v a) l hl ∅)
      ((1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)).ncard = fullFlagCount l (2 * Rank.r) :=
    fun a => LocalCardinalityProduct.card_loc hn E (v a) l hl (hd a)
  have hcard := LocalCardinalityProduct.card_prod (fun _ => fullFlagCount l (2 * Rank.r)) hloc
  refine ⟨fun g => ?_, fun a => ?_, ?_, fun a j hj => ?_⟩
  · exact LocalCardinalityProduct.unit_glob M g.1 (ρ g.1) (hρ g.1) g.2 ((hs E (v g.1) l hl (hd g.1) A (ρ g.1) (hρ g.1)).1 g.2)
  · refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    rw [M.hU, Module.End.one_apply]
    show opU (v a) l hl 0 (fun y => f.1 (x * Pi.mulSingle a y)) 1 = f.1 x
    rw [((hn E (v a) l hl (hd a) A _).2.1 (LocalFunctionPolynomial.loc_inv (f := f.1) f.2 a x)).2]
    simp
  · have hne : (MulAction.orbit (prL v l hl ∅) ((1 : GG v) : GG v ⧸ prL v l hl sAll)).ncard ≠ 0 := by
      rw [hcard]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => LocalFunctionPolynomial.flg_ne_zero _ _
    rw [LocalCardinalityProduct.trace_comp_inclusion_eq_ncard_smul M (Set.finite_of_ncard_ne_zero hne), hcard]
  · exact LocalCardinalityProduct.sat_glob M a (ρ a) (hρ a) j hj ((hs E (v a) l hl (hd a) A (ρ a) (hρ a)).2 j hj)

end ProductHeckeRelations₂
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace HeckeOperatorIndexTruncation


theorem sphericalOperator_X_eq_min {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E}
    {l : ℕ} {hl : l ≠ 0} {A : Type} [AddCommGroup A] (M : HMod v l hl A) (a : ι) (j : ℕ) :
    M.ρT (.X (a, j)) = M.ρT (.X (a, min j (2 * Rank.r))) := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  rw [M.hT, M.hT, min_eq_left (min_le_right _ _)]

end HeckeOperatorIndexTruncation

theorem hFin (h : LevelDoubleCosetDecomposition) (hc : UOperatorsCommute) (hn : IwahoriHeckeGenerationCounts) (hs : SatakeActionOnSphericalVectors) (hp : SphericalAlgebraCommutative) : HFin := by
  intro E _ _ ι _ _ v l hl hd m N hN
  obtain ⟨e, k, s, Pc, r, hcore⟩ := PolynomialAlgebraIdentity.algCore (ι := ι) l m N hN
  refine ⟨e, k, s, Pc, r, fun A _ M => ?_⟩
  refine DoubleCosetNaturality.sphericalOperator_eq_sum_comp_iwahoriOperator h hp E ι v l hl hd _ s Pc _ (fun A _ _ M => ?_) A M
  obtain ⟨hu, h0, hpp, hsat⟩ := ProductHeckeRelations₂.plQ h hc hn hs hp E ι v l hl hd A M
  exact hcore _ _ M.ρU M.ρT M.pu M.pl hu h0 hpp hsat (HeckeOperatorIndexTruncation.sphericalOperator_X_eq_min M) ((hp E ι v l hl hd A).2 M)

end UnitaryVanishing
end
end
