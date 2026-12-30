import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.EtaleOrMonogenic
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.AdjugateCorankOne
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.KernelOrder
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.OrderLemma
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.MovingMarkings
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SpecialFibre
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.EtaleCountsAlongIsogenies
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PairingsIsogenyAdjoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace SquareZeroExtensionPoints
variable {T : Type} [CommRing T] (J : Ideal T)
def SquareZeroExtension₃ : Type := TrivSqZeroExt T (T ⧸ J)
instance : CommRing (SquareZeroExtension₃ J) := inferInstanceAs (CommRing (TrivSqZeroExt T (T ⧸ J)))
instance : Algebra T (SquareZeroExtension₃ J) := inferInstanceAs (Algebra T (TrivSqZeroExt T (T ⧸ J)))
def squareZeroFst : SquareZeroExtension₃ J →ₐ[T] T := TrivSqZeroExt.fstHom T T (T ⧸ J)
def squareZeroInr (q : T ⧸ J) : SquareZeroExtension₃ J := TrivSqZeroExt.inr q
def squareZeroSnd (c : SquareZeroExtension₃ J) : T ⧸ J := TrivSqZeroExt.snd (R := T) (M := T ⧸ J) c
theorem squareZeroFst_inr (q : T ⧸ J) : squareZeroFst J (squareZeroInr J q) = 0 := rfl
theorem squareZeroSnd_inr (q : T ⧸ J) : squareZeroSnd J (squareZeroInr J q) = q := rfl
theorem ext_A {a b : SquareZeroExtension₃ J} (h1 : squareZeroFst J a = squareZeroFst J b) (h2 : squareZeroSnd J a = squareZeroSnd J b) : a = b :=
  TrivSqZeroExt.ext h1 h2
theorem smul_squareZeroInr (t : T) (q : T ⧸ J) : t • squareZeroInr J q = squareZeroInr J (t • q) := by
  have h1 : (algebraMap T (TrivSqZeroExt T (T ⧸ J)) t) * TrivSqZeroExt.inr q = TrivSqZeroExt.inr (t • q) := by
    rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_mul_inr]
  rw [Algebra.smul_def]
  exact h1
theorem mul_eq_zero_of_squareZeroFst_eq_zero (a b : SquareZeroExtension₃ J) (ha : squareZeroFst J a = 0) (hb : squareZeroFst J b = 0) : a * b = 0 := by
  have h1 : ∀ x y : TrivSqZeroExt T (T ⧸ J), x.fst = 0 → y.fst = 0 → x * y = 0 := fun x y hx hy => by
    ext
    · simp [TrivSqZeroExt.fst_mul, hx]
    · simp [TrivSqZeroExt.snd_mul, hx, hy]
  exact h1 a b ha hb
theorem squareZeroInr_add (a b : T ⧸ J) : squareZeroInr J (a + b) = squareZeroInr J a + squareZeroInr J b := TrivSqZeroExt.inr_add _ _ _
def SquareZeroIdeal : Ideal (SquareZeroExtension₃ J) := RingHom.ker (squareZeroFst J)
theorem mem_squareZeroIdeal_iff (c : SquareZeroExtension₃ J) : c ∈ SquareZeroIdeal J ↔ squareZeroFst J c = 0 := RingHom.mem_ker
theorem Iq_mul_self_eq_bot : SquareZeroIdeal J * SquareZeroIdeal J = ⊥ := by
  rw [eq_bot_iff, Submodule.mul_le]
  intro m hm n hn
  rw [mem_squareZeroIdeal_iff] at hm hn
  rw [Submodule.mem_bot]
  exact mul_eq_zero_of_squareZeroFst_eq_zero J m n hm hn
def iota : (T ⧸ J) →ₗ[T] SquareZeroIdeal J where
  toFun q := ⟨squareZeroInr J q, (mem_squareZeroIdeal_iff J _).2 (squareZeroFst_inr J q)⟩
  map_add' a b := Subtype.ext (squareZeroInr_add J a b)
  map_smul' t a := Subtype.ext (by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
    rw [smul_squareZeroInr])
@[simp] theorem iota_val (q : T ⧸ J) : ((iota J q : SquareZeroIdeal J) : SquareZeroExtension₃ J) = squareZeroInr J q := rfl
theorem eq_iota (c : SquareZeroIdeal J) : c = iota J (squareZeroSnd J c) := by
  apply Subtype.ext
  exact ext_A J (((mem_squareZeroIdeal_iff J c).1 c.2).trans (squareZeroFst_inr J _).symm) rfl
theorem iota_inj {a b : T ⧸ J} (h : iota J a = iota J b) : a = b :=
  congrArg (fun c : SquareZeroIdeal J => squareZeroSnd J c) h
def mt (t : T) : SquareZeroExtension₃ J →ₐ[T] SquareZeroExtension₃ J := TrivSqZeroExt.map (t • LinearMap.id)
theorem mt_inrA_eq_inrA_smul (t : T) (q : T ⧸ J) : mt J t (squareZeroInr J q) = squareZeroInr J (t • q) := by
  exact TrivSqZeroExt.map_inr _ _
end SquareZeroExtensionPoints
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace FirstOrderEigenpoints
open SquareZeroExtensionPoints
variable {T : Type} [CommRing T] (J : Ideal T) {g g' : ℕ} {X : AbS T g} (d : X.Lie) {ι : Type} [Fintype ι]
  (β : Module.Basis ι T d.V)
def pt (q : ι → T ⧸ J) : X.P (SquareZeroExtension₃ J) := ∑ j, d.τ (SquareZeroExtension₃ J) (SquareZeroIdeal J) (Iq_mul_self_eq_bot J) (iota J (q j) ⊗ₜ β j)

theorem tens (v : SquareZeroIdeal J ⊗[T] d.V) : ∃ q : ι → T ⧸ J, v = ∑ j, iota J (q j) ⊗ₜ β j := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c v =>
    refine ⟨fun j => β.repr v j • squareZeroSnd J c, ?_⟩
    conv_lhs => rw [eq_iota J c, ← β.sum_repr v, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← map_smul]
  | add x y hx hy =>
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨q', rfl⟩ := hy
    exact ⟨q + q', by simp [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]⟩

theorem pt_surj (x : X.P (SquareZeroExtension₃ J)) (h : P.map X (Ideal.Quotient.mkₐ T (SquareZeroIdeal J)) x = 0) : ∃ q, x = pt J d β q := by
  obtain ⟨v, rfl⟩ := (d.range (SquareZeroExtension₃ J) (SquareZeroIdeal J) (Iq_mul_self_eq_bot J) x).2 h
  obtain ⟨q, rfl⟩ := tens J d β v
  exact ⟨q, by simp [pt, map_sum]⟩

theorem pt_origin (q : ι → T ⧸ J) : P.map X (Ideal.Quotient.mkₐ T (SquareZeroIdeal J)) (pt J d β q) = 0 := by
  have : pt J d β q = d.τ (SquareZeroExtension₃ J) (SquareZeroIdeal J) (Iq_mul_self_eq_bot J) (∑ j, iota J (q j) ⊗ₜ β j) := by simp [pt, map_sum]
  exact (d.range (SquareZeroExtension₃ J) (SquareZeroIdeal J) (Iq_mul_self_eq_bot J) _).1 ⟨_, this.symm⟩

def coordF [DecidableEq ι] (k : ι) : SquareZeroIdeal J ⊗[T] d.V →ₗ[T] SquareZeroIdeal J :=
  (TensorProduct.rid T (SquareZeroIdeal J)).toLinearMap ∘ₗ (β.coord k).lTensor (SquareZeroIdeal J)

theorem coordF_sum [DecidableEq ι] (q : ι → T ⧸ J) (k : ι) :
    coordF J d β k (∑ j, iota J (q j) ⊗ₜ β j) = iota J (q k) := by
  simp [coordF, map_sum, LinearMap.lTensor_tmul, Finsupp.single_apply]

theorem pt_eq_zero [DecidableEq ι] (q : ι → T ⧸ J) (h : pt J d β q = 0) : q = 0 := by
  have h' : d.τ (SquareZeroExtension₃ J) (SquareZeroIdeal J) (Iq_mul_self_eq_bot J) (∑ j, iota J (q j) ⊗ₜ β j) = 0 := by rw [map_sum]; exact h
  have h0 := d.inj (SquareZeroExtension₃ J) (SquareZeroIdeal J) (Iq_mul_self_eq_bot J) (h'.trans (map_zero _).symm)
  funext k
  have := congrArg (coordF J d β k) h0
  rw [coordF_sum, map_zero] at this
  exact iota_inj J (this.trans (map_zero _).symm)

theorem pt_zero : pt J d β (0 : ι → T ⧸ J) = 0 := by simp [pt]

theorem pt_nsmul (n : ℕ) (q : ι → T ⧸ J) : n • pt J d β q = pt J d β (n • q) := by
  unfold pt
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, map_nsmul (iota J), ← TensorProduct.smul_tmul', map_nsmul]

theorem map_scale_firstOrderPoint (t : T) (q : ι → T ⧸ J) : P.map X (mt J t) (pt J d β q) = pt J d β (t • q) := by
  unfold pt
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact d.nat (SquareZeroExtension₃ J) (SquareZeroExtension₃ J) (mt J t) (SquareZeroIdeal J) (SquareZeroIdeal J) (Iq_mul_self_eq_bot J) (Iq_mul_self_eq_bot J) _ _ (β j) (by rw [iota_val, iota_val, mt_inrA_eq_inrA_smul]; rfl)

theorem app_pt {Y : AbS T g'} (d' : Y.Lie) (φ : Hom X Y) (D : d.V →ₗ[T] d'.V) (hD : Lie.IsDifferentialOf d d' φ D)
    (q : ι → T ⧸ J) :
    Hom.app φ _ (pt J d β q) = ∑ j, d'.τ (SquareZeroExtension₃ J) (SquareZeroIdeal J) (Iq_mul_self_eq_bot J) (iota J (q j) ⊗ₜ D (β j)) := by
  unfold pt
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => hD _ _ _ _ _

theorem app_eig (φ : Hom X X) (D : d.V →ₗ[T] d.V) (hD : Lie.IsDifferentialOf d d φ D) (c : ι → T)
    (hc : ∀ j, D (β j) = c j • β j) (q : ι → T ⧸ J) :
    Hom.app φ _ (pt J d β q) = pt J d β (fun j => c j • q j) := by
  rw [app_pt J d β d φ D hD]
  unfold pt
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← map_smul]
end FirstOrderEigenpoints
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace FirstOrderMatrixAction
open SquareZeroExtensionPoints FirstOrderEigenpoints
variable {T : Type} [CommRing T] (J : Ideal T) {g g' : ℕ} {X : AbS T g} (d : X.Lie) {W : Type} [Fintype W]
  [DecidableEq W] {n : ℕ}
def extendZeroAtPlace (w : W) (q : Fin n → T ⧸ J) : W × Fin n → T ⧸ J := fun p => if p.1 = w then q p.2 else 0
theorem extendZeroAtPlace_self (w : W) (q : Fin n → T ⧸ J) (i : Fin n) : extendZeroAtPlace J w q (w, i) = q i := if_pos rfl
theorem extendZeroAtPlace_ne (w u : W) (hu : u ≠ w) (q : Fin n → T ⧸ J) (i : Fin n) : extendZeroAtPlace J w q (u, i) = 0 := if_neg hu
theorem smul_extendZeroAtPlace (w : W) (t : T) (q : Fin n → T ⧸ J) : t • extendZeroAtPlace J w q = extendZeroAtPlace J w (t • q) := by
  funext p
  simp only [extendZeroAtPlace, Pi.smul_apply]
  split_ifs <;> simp
theorem eq_zero_of_extendZeroAtPlace_eq_zero (w : W) (q : Fin n → T ⧸ J) (h : extendZeroAtPlace J w q = 0) : q = 0 := by
  funext i
  have := congrFun h (w, i)
  rwa [extendZeroAtPlace_self] at this

theorem app_mat {Y : AbS T g'} (d' : Y.Lie) (β : Module.Basis (W × Fin n) T d.V) (β' : Module.Basis (W × Fin n) T d'.V)
    (φ : Hom X Y) (D : d.V →ₗ[T] d'.V) (hD : Lie.IsDifferentialOf d d' φ D) (w : W) (m : Matrix (Fin n) (Fin n) T)
    (hm : ∀ i, D (β (w, i)) = ∑ k, m k i • β' (w, k)) (q : Fin n → T ⧸ J) :
    Hom.app φ _ (pt J d β (extendZeroAtPlace J w q)) = pt J d' β' (extendZeroAtPlace J w (fun k => ∑ i, m k i • q i)) := by
  rw [app_pt J d β d' φ D hD]
  unfold pt
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single w, Finset.sum_eq_single w]
  · simp only [extendZeroAtPlace_self, hm, TensorProduct.tmul_sum, map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul (iota J), TensorProduct.smul_tmul']
  · intro u _ hu
    simp [extendZeroAtPlace_ne J w u hu]
  · simp
  · intro u _ hu
    simp [extendZeroAtPlace_ne J w u hu]
  · simp
end FirstOrderMatrixAction
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial Matrix
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace MonogenicKernelReverse
open SquareZeroExtensionPoints FirstOrderEigenpoints FirstOrderMatrixAction
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {T : Type} [CommRing T] {E : PlaceEmbeddings L T} {w : W}

theorem smul_mk (J : Ideal T) (t s : T) : t • (Ideal.Quotient.mk J s) = Ideal.Quotient.mk J (t * s) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]

theorem mat_vec (J : Ideal T) {n : ℕ} (M : Matrix (Fin n) (Fin n) T) (v : Fin n → T ⧸ J) :
    (fun k => ∑ i, M k i • v i) = (M.map (Ideal.Quotient.mk J)) *ᵥ v := by
  funext k
  simp [mulVec, dotProduct, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

theorem act_pt (hF : FrCalc) (w : W) (J : Ideal T) {Y : AbelianSchemeWithAction O T g} (F : Frm E Y) (b : O) (q : W × Fin Rank.r → T ⧸ J) :
    orderActionOnPoints Y.i b (pt J F.d F.β q) = pt J F.d F.β (fun p => E.χ p.1 b • q p) := by
  have hD := ((hF O W L g T E w).1 Y Y F F (End.h (Y.i b))).1
  exact app_eig J F.d F.β (End.h (Y.i b)) _ hD (fun p => E.χ p.1 b) (fun p => F.eig b p.1 p.2) q

theorem coeff_one_dvd_det (hF : FrCalc) (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) [IsLocalRing T] (P : T[X])
    (x₀ : Y.X.P (AdjoinRoot P)) (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀) (F : Frm E Y) (F' : Frm E Z)
    (hun : ∀ u, u ≠ w → IsUnit (E.χ u (1 - L.e w))) :
    P.coeff 1 ∣ (F.mat F' w ρ).det := by
  classical
  set J := Ideal.span {P.coeff 1}
  have h1 : P.coeff 1 • (1 : T ⧸ J) = 0 := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨h, hh⟩ := (AssociatedOfTorsionEquiv.sqPts (M := T ⧸ J) P hP.zero (1 : T ⧸ J)).2 h1
  let h' : AdjoinRoot P →ₐ[T] SquareZeroExtension₃ J := h
  have hh' : h' (AdjoinRoot.root P) = squareZeroInr J 1 := hh
  set x := AbS.P.map Y.X h' x₀ with hx
  have hKW : L.KernelAtPlace w ρ (SquareZeroExtension₃ J) x := ((hP.rep (SquareZeroExtension₃ J) x).1).2 ⟨h', rfl⟩
  have horig : AbS.P.map Y.X (Ideal.Quotient.mkₐ T (SquareZeroIdeal J)) x = 0 := by
    rw [hx, ← IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.pmap_comp]
    apply ((hP.rep (SquareZeroExtension₃ J ⧸ SquareZeroIdeal J) 0).2.2 _).2
    rw [AlgHom.comp_apply, hh', Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_squareZeroIdeal_iff]
    exact squareZeroFst_inr J 1
  obtain ⟨q, hqx⟩ := pt_surj J F.d F.β x horig
  obtain ⟨h0, n, -, hn⟩ := hKW
  rw [hqx, act_pt hF w J F] at hn
  have hz := pt_eq_zero J F.d F.β _ hn
  have hsupp : q = extendZeroAtPlace J w (fun i => q (w, i)) := by
    funext p
    obtain ⟨u, i⟩ := p
    by_cases hu : u = w
    · subst hu; rw [extendZeroAtPlace_self]
    · rw [extendZeroAtPlace_ne J w u hu]
      have := congrFun hz (u, i)
      simp only [Pi.zero_apply, map_pow] at this
      exact ((hun u hu).pow n).smul_left_cancel.1 (this.trans (smul_zero _).symm)
  set M := F.mat F' w ρ
  have hD := ((hF O W L g T E w).1 Y Z F F' ρ).1
  have hw := ((((hF O W L g T E w).1 Y Z F F' ρ).2.2 hq.1).1)
  rw [hqx, hsupp, app_mat J F.d F'.d F.β F'.β ρ _ hD w M hw] at h0
  have hMq := eq_zero_of_extendZeroAtPlace_eq_zero J w _ (pt_eq_zero J F'.d F'.β _ h0)
  rw [mat_vec] at hMq
  have hδ : M.det • (fun i => q (w, i)) = 0 := by
    have e1 : (M.map (Ideal.Quotient.mk J)).det • (fun i => q (w, i)) =
        (M.map (Ideal.Quotient.mk J)).adjugate *ᵥ ((M.map (Ideal.Quotient.mk J)) *ᵥ (fun i => q (w, i))) := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have edet : (M.map (Ideal.Quotient.mk J)).det = Ideal.Quotient.mk J M.det := by rw [RingHom.map_det]; rfl
    rw [hMq, mulVec_zero, edet] at e1
    funext i
    have := congrFun e1 i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this ⊢
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    exact this
  have hmap : AbS.P.map Y.X (mt J M.det) x = 0 := by
    rw [hqx, map_scale_firstOrderPoint, hsupp, smul_extendZeroAtPlace, hδ]
    have : extendZeroAtPlace J w (0 : Fin Rank.r → T ⧸ J) = 0 := by funext p; simp [extendZeroAtPlace]
    rw [this, pt_zero]
  have hr := ((hP.rep (SquareZeroExtension₃ J) 0).2.2 ((mt J M.det).comp h')).1 (by rw [IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.pmap_comp]; exact hmap)
  rw [AlgHom.comp_apply, hh', mt_inrA_eq_inrA_smul] at hr
  have h2 : M.det • (1 : T ⧸ J) = 0 := congrArg (squareZeroSnd J) hr
  rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at h2
  exact h2
end MonogenicKernelReverse
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial Matrix
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace MonogenicKernelForward
open SquareZeroExtensionPoints FirstOrderEigenpoints FirstOrderMatrixAction MonogenicKernelReverse
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem det_dvd_coeff_one (hF : FrCalc) (hl : (L.l : T) ∈ maximalIdeal T) (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ)
    (P : T[X]) (x₀ : Y.X.P (AdjoinRoot P)) (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀) (F : Frm E Y) (F' : Frm E Z)
    (hδ : (F.mat F' w ρ).det ≠ 0) (hwm : E.χ w (1 - L.e w) ∈ maximalIdeal T) (c : Fin Rank.r → T) (i0 : Fin Rank.r)
    (hc : IsUnit (c i0)) (hMc : ∀ k, (F.mat F' w ρ).det ∣ ∑ i, F.mat F' w ρ k i * c i) :
    (F.mat F' w ρ).det ∣ P.coeff 1 := by
  classical
  set M := F.mat F' w ρ
  set J := Ideal.span {M.det}
  obtain ⟨K, hK⟩ := UpdateColAdjugate.exists_dvd_pow_of_mem_maximalIdeal hδ
  set v : Fin Rank.r → T ⧸ J := fun i => Ideal.Quotient.mk J (c i) with hv
  set x := pt J F.d F.β (extendZeroAtPlace J w v) with hx
  have hD := ((hF O W L g T E w).1 Y Z F F' ρ).1
  have hw := ((((hF O W L g T E w).1 Y Z F F' ρ).2.2 hq.1).1)
  have hmk : ∀ s, M.det ∣ s → Ideal.Quotient.mk J s = 0 := fun s hs =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hs)
  have hzero : extendZeroAtPlace J w (0 : Fin Rank.r → T ⧸ J) = 0 := by funext p; simp [extendZeroAtPlace]
  have hKW : L.KernelAtPlace w ρ (SquareZeroExtension₃ J) x := by
    refine ⟨?_, K, ?_, ?_⟩
    · rw [hx, app_mat J F.d F'.d F.β F'.β ρ _ hD w M hw]
      have : (fun k => ∑ i, M k i • v i) = 0 := by
        funext k
        simp only [hv, smul_mk, Pi.zero_apply]
        rw [← map_sum]
        exact hmk _ (hMc k)
      rw [this, hzero, pt_zero]
    · rw [hx, pt_nsmul]
      have : (L.l ^ K) • extendZeroAtPlace J w v = 0 := by
        funext p
        obtain ⟨u, i⟩ := p
        by_cases hu : u = w
        · rw [hu, Pi.smul_apply, extendZeroAtPlace_self, Pi.zero_apply, hv, ← Nat.cast_smul_eq_nsmul T, smul_mk]
          apply hmk
          exact (by rw [Nat.cast_pow]; exact hK _ hl : M.det ∣ ((L.l ^ K : ℕ) : T)).mul_right _
        · simp [extendZeroAtPlace_ne J w u hu]
      rw [this, pt_zero]
    · rw [hx, act_pt hF w J F]
      have : (fun p : W × Fin Rank.r => E.χ p.1 ((1 - L.e w) ^ K) • extendZeroAtPlace J w v p) = 0 := by
        funext p
        obtain ⟨u, i⟩ := p
        by_cases hu : u = w
        · simp only [hu, extendZeroAtPlace_self, hv, Pi.zero_apply, smul_mk, map_pow]
          apply hmk
          exact (hK _ hwm).mul_right _
        · simp [extendZeroAtPlace_ne J w u hu]
      rw [this, pt_zero]
  obtain ⟨h', hh'⟩ := ((hP.rep (SquareZeroExtension₃ J) x).1).1 hKW
  have hroot : h' (AdjoinRoot.root P) ∈ SquareZeroIdeal J := by
    have e : AbS.P.map Y.X ((Ideal.Quotient.mkₐ T (SquareZeroIdeal J)).comp h') x₀ = 0 := by
      rw [IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.pmap_comp, hh', hx]
      exact pt_origin J F.d F.β _
    have := ((hP.rep (SquareZeroExtension₃ J ⧸ SquareZeroIdeal J) 0).2.2 _).1 e
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  set a := squareZeroSnd J (h' (AdjoinRoot.root P))
  have hra : h' (AdjoinRoot.root P) = squareZeroInr J a :=
    ext_A J (((mem_squareZeroIdeal_iff J _).1 hroot).trans (squareZeroFst_inr J a).symm) rfl
  have hca : P.coeff 1 • a = 0 := (AssociatedOfTorsionEquiv.sqPts (M := T ⧸ J) P hP.zero a).1 ⟨h', hra⟩
  have hr : ((mt J (P.coeff 1)).comp h') (AdjoinRoot.root P) = 0 := by
    rw [AlgHom.comp_apply, hra, mt_inrA_eq_inrA_smul, hca]
    rfl
  have hm := ((hP.rep (SquareZeroExtension₃ J) 0).2.2 _).2 hr
  rw [IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.pmap_comp, hh', hx, map_scale_firstOrderPoint, smul_extendZeroAtPlace] at hm
  have hz := eq_zero_of_extendZeroAtPlace_eq_zero J w _ (pt_eq_zero J F.d F.β _ hm)
  have h3 := congrFun hz i0
  simp only [Pi.smul_apply, hv, smul_mk, Pi.zero_apply] at h3
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h3
  exact hc.dvd_mul_right.1 h3
end MonogenicKernelForward
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace MonogenicAssociated
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T]
  [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem associated_differentialDet_coeff_one (K : LocalIsogenyCalculus) (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hl : (L.l : T) ∈ maximalIdeal T)
    (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    (h0 : ∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0) (P : T[X]) (x₀ : Y.X.P (AdjoinRoot P))
    (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀) : ∀ δ, IsDifferentialDetAt E w ρ δ → Associated δ (P.coeff 1) := by
  rintro δ ⟨F, F', rfl⟩
  classical
  have hl0 : (L.l : ResidueField 𝒪) = 0 := EtaleKernelFrobenius.res_l_zero hl
  have hχ : ∀ u, algebraMap T (ResidueField 𝒪) (E.χ u (L.e u)) = 1 := fun u =>
    EigenvectorRankOverField.chi_e E (algebraMap T (ResidueField 𝒪)) hl0 u
  have hwm : E.χ w (1 - L.e w) ∈ maximalIdeal T := by
    rw [← MonogenicKernelExistence.resZero (𝒪 := 𝒪), map_sub, map_one, map_sub, map_one, hχ, sub_self]
  have hun : ∀ u, u ≠ w → IsUnit (E.χ u (1 - L.e w)) := by
    intro u hu
    obtain ⟨b, hb⟩ := L.e_orth u w hu
    have h1 : algebraMap T (ResidueField 𝒪) (E.χ u (L.e w)) = 0 := by
      have := congrArg (fun z => algebraMap T (ResidueField 𝒪) (E.χ u z)) hb
      simp only [map_mul, map_natCast, hl0, zero_mul, hχ, one_mul] at this
      exact this
    by_contra hn
    have h2 : E.χ u (1 - L.e w) ∈ maximalIdeal T := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hn)
    rw [← MonogenicKernelExistence.resZero (𝒪 := 𝒪), map_sub, map_one, map_sub, map_one, h1, sub_zero] at h2
    exact one_ne_zero h2
  have hδ : (F.mat F' w ρ).det ≠ 0 := by
    obtain ⟨ψ, N, hN, hψ⟩ := hq.2
    have hc := (((hF O W L g T E w).1 Y Z F F' ρ).2.2 hq.1).2.1 Y F ψ
    rw [hψ, ((hF O W L g T E w).1 Y Y F F (Hom.id Y.X)).2.1 N, ((hF O W L g T E w).2.1 Y F).1] at hc
    intro hz
    have h3 := congrArg Matrix.det hc
    rw [det_mul, hz, mul_zero, ← Nat.cast_smul_eq_nsmul T, det_smul, det_one, mul_one] at h3
    have hN' : (N : T) ≠ 0 := by
      intro e
      have := congrArg (algebraMap T Ω) e
      rw [map_natCast, map_zero] at this
      exact hN.ne' (Nat.cast_eq_zero.1 this)
    exact pow_ne_zero _ hN' h3
  have hr := TangentRankLowerBound.rankLow (𝒪 := 𝒪) K hF hl Y Z ρ hq hd F F'
  have hadj := UpdateColAdjugate.adj_ne Rank.pos _ hr
  obtain ⟨i0, j, hij⟩ : ∃ i j, ((F.mat F' w ρ).map (algebraMap T (ResidueField 𝒪))).adjugate i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hadj (Matrix.ext h)
  have e : ((F.mat F' w ρ).map (algebraMap T (ResidueField 𝒪))).adjugate i0 j =
      algebraMap T (ResidueField 𝒪) ((F.mat F' w ρ).adjugate i0 j) := by
    rw [show (F.mat F' w ρ).map (algebraMap T (ResidueField 𝒪)) = (algebraMap T (ResidueField 𝒪)).mapMatrix
      (F.mat F' w ρ) from rfl, ← RingHom.map_adjugate]
    rfl
  have hu : IsUnit ((F.mat F' w ρ).adjugate i0 j) := by
    by_contra hn
    apply hij
    rw [e, MonogenicKernelExistence.resZero]
    exact (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hn)
  have hMc : ∀ k, (F.mat F' w ρ).det ∣ ∑ i, F.mat F' w ρ k i * (F.mat F' w ρ).adjugate i j := by
    intro k
    have := congrFun (congrFun (mul_adjugate (F.mat F' w ρ)) k) j
    rw [mul_apply] at this
    rw [this, Matrix.smul_apply, smul_eq_mul]
    exact Dvd.intro _ rfl
  exact associated_of_dvd_dvd (MonogenicKernelForward.det_dvd_coeff_one hF hl Y Z ρ hq P x₀ hP F F' hδ hwm _ i0 hu hMc)
    (MonogenicKernelReverse.coeff_one_dvd_det hF Y Z ρ hq P x₀ hP F F' hun)
end MonogenicAssociated
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace ConstantKernelLift
section fld
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem inj_step (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {w : W} {X Y Y₁ : AbelianSchemeWithAction O κ g} (f : Hom X.X Y.X) (f₁ : Hom X.X Y₁.X)
    (ρ : Hom Y.X Y₁.X) (b : O) (hb : L.IsUnitAtPlace w b) (hlin : IsOrderLinearHom X.i Y.i f) (f' : Hom Y.X X.X)
    (hf' : Hom.comp f' f = L.mul X (2 * 1)) (hrel : Hom.comp f₁ (End.h (X.i b)) = Hom.comp ρ f)
    (hnE : ¬ ∃ x : X.X.P κ, L.IsPrimaryPoint X w x ∧ Hom.app f₁ _ x = 0 ∧ Hom.app f _ x ≠ 0)
    (z : Y.X.P κ) (hz : L.IsPrimaryPoint Y w z) (h0 : Hom.app ρ _ z = 0) : z = 0 := by
  obtain ⟨y₁, hy₁, e₁⟩ := EtalePointCountMonotone.exists_primary_nsmul_eq Y w z hz
  obtain ⟨y₂, hy₂, e₂⟩ := EtalePointCountMonotone.exists_primary_nsmul_eq Y w y₁ hy₁
  have hq := OrderActionQuasiInverse.q_flip (pow_pos L.prime.pos _) hlin hf'
  have hx : L.IsPrimaryPoint X w (Hom.app f' _ y₂) := PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L hq.1.1 hy₂
  have hfx : Hom.app f _ (Hom.app f' _ y₂) = z := by
    rw [← Hom.comp_app, hq.2, PointsAtPlaceDichotomy.nsmul_id_apply_point, ← e₁, ← e₂, smul_smul, pow_mul, pow_one, pow_two]
  have h1 : Hom.app f₁ _ (orderActionOnPoints X.i b (Hom.app f' _ y₂)) = 0 := by
    show Hom.app f₁ _ (Hom.app (End.h (X.i b)) _ _) = 0
    rw [← Hom.comp_app, hrel, Hom.comp_app, hfx, h0]
  have h2 : Hom.app f _ (orderActionOnPoints X.i b (Hom.app f' _ y₂)) = 0 := by
    by_contra hne
    exact hnE ⟨_, PointsAtPlaceDichotomy.primaryAt_action_schemePoint L hx b, h1, hne⟩
  rw [IsogenyPointLifting.isOrderLinearHom_app hlin, hfx] at h2
  exact PointsAtPlaceDichotomy.unit_inj L K w hb hz h2
theorem onto (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {w : W} {Z Z' Z₁ Z₁' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 Z Z') (τ₁ : L.FrobeniusTwistData₃ 1 Z₁ Z₁')
    (ρ : Hom Z.X Z₁.X) (ρ' : Hom Z'.X Z₁'.X) (hm : τ.Map τ₁ ρ ρ') (hρ : IsOrderLinearHom Z.i Z₁.i ρ)
    (hinj : ∀ z : Z.X.P κ, L.IsPrimaryPoint Z w z → Hom.app ρ _ z = 0 → z = 0) (hcnt : L.l ^ Rank.r ≤ primaryTorsionPointCard L w Z κ)
    (hdg : L.HasKernelDegreeAtPlace w τ₁.V Rank.r) :
    Nat.card {y : Z₁'.X.P κ // L.KernelAtPlace w τ₁.V κ y} = L.l ^ Rank.r ∧ ∀ y : Z₁'.X.P κ, L.KernelAtPlace w τ₁.V κ y →
      ∃ z : Z.X.P κ, L.KernelAtPlace w (L.mul Z 1) κ z ∧ Hom.app ρ' _ (Hom.app τ.F _ z) = y := by
  have hT := (K.tw O W L g κ hl).2.2 1 Z Z' τ
  have hfm := (hT.2.2.2.2.2.2.2 Z₁ Z₁' τ₁).2.2 ρ ρ' hm
  have hT₁ := (K.tw O W L g κ hl).2.2 1 Z₁ Z₁' τ₁
  have hl' : IsOrderLinearHom Z'.i Z₁'.i ρ' := ConstantKernelTransport.tw_lin K hl τ τ₁ hm hρ
  have key : ∀ z : Z.X.P κ, Hom.app ρ' _ (Hom.app τ.F _ z) = Hom.app τ₁.F _ (Hom.app ρ _ z) := fun z => by
    rw [← Hom.comp_app, ← Hom.comp_app, hfm.1]
  let φ : {z : Z.X.P κ // L.KernelAtPlace w (L.mul Z 1) κ z} → {y : Z₁'.X.P κ // L.KernelAtPlace w τ₁.V κ y} := fun z =>
    ⟨Hom.app ρ' _ (Hom.app τ.F _ z.1), by
      refine ⟨?_, PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L hl' (PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L hT.1.1 z.2.2)⟩
      rw [← Hom.comp_app, ← Hom.comp_app, ← hfm.2.1, Hom.comp_app, Hom.comp_app, ← Hom.comp_app τ.V, τ.VF, z.2.1, map_zero]⟩
  have hφ : Function.Injective φ := by
    intro z z' e
    have e' : Hom.app ρ' _ (Hom.app τ.F _ z.1) = Hom.app ρ' _ (Hom.app τ.F _ z'.1) := congrArg Subtype.val e
    rw [key, key] at e'
    have h1 : Hom.app τ₁.F _ (Hom.app ρ _ (z.1 - z'.1)) = 0 := by rw [map_sub, map_sub, e', sub_self]
    have h2 := PointsAtPlaceDichotomy.frob_inj L K hl τ₁ _ h1
    have h3 := hinj _ (PointsAtPlaceDichotomy.primaryAt_sub_schemePoint L z.2.2 z'.2.2) h2
    exact Subtype.ext (sub_eq_zero.mp h3)
  obtain ⟨d⟩ := PointsAtPlaceDichotomy.lie_ex Z₁'.X
  have hfs := K.fs κ g Z₁'.X d (L.KernelAtPlace w τ₁.V) _ hdg
  have := hfs.2.1
  have c1 : Nat.card {z : Z.X.P κ // L.KernelAtPlace w (L.mul Z 1) κ z} ≤ Nat.card {y : Z₁'.X.P κ // L.KernelAtPlace w τ₁.V κ y} :=
    Nat.card_le_card_of_injective φ hφ
  have c0 : primaryTorsionPointCard L w Z κ = Nat.card {z : Z.X.P κ // L.KernelAtPlace w (L.mul Z 1) κ z} := rfl
  have c2 := hfs.2.2.1
  have hb := hφ.bijective_of_nat_card_le (by omega)
  refine ⟨by omega, fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := hb.2 ⟨y, hy⟩
  exact ⟨z.1, z.2, congrArg Subtype.val hz⟩
theorem hom_app_map_algebra {R : Type} [CommRing R] {g' : ℕ} {X : AbS R g} {Y : AbS R g'} (φ : Hom X Y) {T₁ T₂ : Type}
    [CommRing T₁] [Algebra R T₁] [CommRing T₂] [Algebra R T₂] (h : T₁ →ₐ[R] T₂) (x : X.P T₁) :
    Hom.app φ _ (P.map X h x) = P.map Y h (Hom.app φ _ x) := Hom.app_res φ _ _ x
theorem kw_map_algHom {R : Type} [CommRing R] {w : W} {Z Z₁ : AbelianSchemeWithAction O R g} (V : Hom Z.X Z₁.X) {T₁ T₂ : Type}
    [CommRing T₁] [Algebra R T₁] [CommRing T₂] [Algebra R T₂] (h : T₁ →ₐ[R] T₂) {x : Z.X.P T₁}
    (hx : L.KernelAtPlace w V T₁ x) : L.KernelAtPlace w V T₂ (P.map Z.X h x) := by
  obtain ⟨h0, n, h1, h2⟩ := hx
  refine ⟨by rw [hom_app_map_algebra, h0, map_zero], n, by rw [← map_nsmul, h1, map_zero], ?_⟩
  show Hom.app (End.h (Z.i _)) _ (P.map Z.X h x) = 0
  rw [hom_app_map_algebra]
  exact (congrArg (P.map Z.X h) h2).trans (map_zero _)
theorem const_pt (K : IwahoriModel.LocalIsogenyCalculus) {w : W} {Z Z₁ : AbelianSchemeWithAction O κ g} (V : Hom Z.X Z₁.X) (hdg : L.HasKernelDegreeAtPlace w V Rank.r)
    (hc : Nat.card {y : Z.X.P κ // L.KernelAtPlace w V κ y} = L.l ^ Rank.r) (x : Z.X.P (DualNumber κ))
    (hx : L.KernelAtPlace w V _ x) :
    x = P.map Z.X (Algebra.ofId κ _) (P.map Z.X (TrivSqZeroExt.fstHom κ κ κ) x) := by
  obtain ⟨d⟩ := PointsAtPlaceDichotomy.lie_ex Z.X
  have hfs := K.fs κ g Z.X d (L.KernelAtPlace w V) _ hdg
  have hnt := (hfs.2.2.2.1 (FrobeniusKernelOrder.kernelAt_isGrp L Z w V)).mp hc
  have hid : (TrivSqZeroExt.fstHom κ κ κ).comp (Algebra.ofId κ (DualNumber κ)) = AlgHom.id κ κ :=
    AlgHom.ext fun c => by simp
  have hq : P.map Z.X (TrivSqZeroExt.fstHom κ κ κ)
      (x - P.map Z.X (Algebra.ofId κ _) (P.map Z.X (TrivSqZeroExt.fstHom κ κ κ) x)) = 0 := by
    rw [map_sub, ← DerivedPatching.IsogenyCompositionLemmas.pmap_comp, hid, DerivedPatching.IsogenyCompositionLemmas.pmap_id, sub_self]
  obtain ⟨v, hv⟩ := DualNumberDerivations.exists_tau DerivationTangentRank.eps_dn d _ hq
  have hS : L.KernelAtPlace w V _ (x - P.map Z.X (Algebra.ofId κ _) (P.map Z.X (TrivSqZeroExt.fstHom κ κ κ) x)) :=
    (FrobeniusKernelOrder.kernelAt_isGrp L Z w V _).2 _ _ hx (kw_map_algHom V _ (kw_map_algHom V _ hx))
  have h0 : v = 0 := hnt v fun h => by rw [hv] at hS; exact hS
  rw [h0, TensorProduct.tmul_zero, map_zero, sub_eq_zero] at hv
  exact hv
end fld
section lift
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem kill_lift (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {Y Y₁ : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (Da : SquareZeroDeformation L Y)
    (D : SquareZeroDeformation L Y₁) (w : W) (I : Ideal (TrivSqZeroExt κ M)) (ρ : Hom Y.X Y₁.X) (ρ₀' : Hom Da.X₀'.X D.X₀'.X)
    (ρ' : Hom Da.X'.X D.X'.X) (h3 : Da.τ.Map D.τ ρ ρ') (h4 : Hom.m ρ' ≫ D.k = Da.k ≫ Hom.m ρ₀')
    (hkill : Da.KillsConstantKernel₂ w I)
    (hsurj : ∀ y : D.X₀'.X.P κ, L.KernelAtPlace w D.τ₀.V κ y →
      ∃ y₀ : Da.X₀'.X.P κ, L.KernelAtPlace w Da.τ₀.V κ y₀ ∧ Hom.app ρ₀' _ y₀ = y)
    (hconst : ∀ x₁ : D.X₀'.X.P (DualNumber κ), L.KernelAtPlace w D.τ₀.V _ x₁ →
      x₁ = P.map D.X₀'.X (Algebra.ofId κ _) (P.map D.X₀'.X (TrivSqZeroExt.fstHom κ κ κ) x₁)) :
    D.KillsTangentKernel w I := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  have hS : (L.l : TrivSqZeroExt κ M) = 0 := DeformationMap.char_S hl
  intro A _ _ _ _ x x₁ ψ hI hx hK
  have hT := (K.tw O W L g _ hS).2.2 1 Y Da.X' Da.τ
  have e1 := (hT.2.2.2.2.2.2.2 Y₁ D.X' D.τ).2.2 ρ ρ' h3
  obtain ⟨y₀, hy₀, ey⟩ := hsurj _ (kw_map_algHom D.τ₀.V (TrivSqZeroExt.fstHom κ κ κ) hK)
  set y₀A := P.map Da.X₀'.X (Algebra.ofId κ A) y₀ with hy₀A
  have ht : spm (algebraMap (TrivSqZeroExt κ M) A) ≫ spm (inT κ M) = spm (algebraMap κ A) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact (IsScalarTower.algebraMap_eq κ _ A).symm
  have hpb := Da.isBaseChange₂.bc.pb
  let y : Da.X'.X.P A := ⟨hpb.lift y₀A.1 (spm (algebraMap (TrivSqZeroExt κ M) A)) (by rw [y₀A.2, ht]),
    hpb.lift_snd _ _ _⟩
  have hyk : y₀A.1 = y.1 ≫ Da.k := (hpb.lift_fst _ _ _).symm
  have hV : Hom.app Da.τ.V _ y = 0 := hkill A y y₀A hI hyk (kw_map_algHom Da.τ₀.V _ hy₀)
  have hxy : x = Hom.app ρ' _ y := by
    refine UnitaryAlgebraSetting.pt_ext D.isBaseChange₂.bc ?_
    have hc : ψ.comp (Algebra.ofId κ (DualNumber κ)) = Algebra.ofId κ A := AlgHom.ext fun c => by simp
    have e2 : (Hom.app ρ' _ y).1 ≫ D.k = (P.map D.X₀'.X (Algebra.ofId κ A) (Hom.app ρ₀' _ y₀)).1 := by
      rw [← hom_app_map_algebra]
      simp only [Hom.app_val]
      rw [Category.assoc, h4, ← Category.assoc, ← hyk]
    rw [e2, ← hx, hconst x₁ hK, ← DerivedPatching.IsogenyCompositionLemmas.pmap_comp, hc, ey]
  rw [hxy, ← Hom.comp_app, ← e1.2.1, Hom.comp_app, hV, map_zero]
end lift
end ConstantKernelLift
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace EtaleVertexKernel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
def KillsConstantKernel {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (v : ι)
    (l : M →ₗ[κ] κ) (a : ℕ) : Prop :=
  ∀ D : SquareZeroDeformation L ((Φ.C v).y a).Y, D.KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l)
theorem etVert (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK) (hC : SmC)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} [Fintype ι]
    (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ) (ht : ¬ L.l ∣ t) (v : ι)
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps κ (Finset.range Rank.r)) (hX : Cst X c l) (a : ℕ) (ha : a ∈ Φ.J v) (D : SquareZeroDeformation L ((Φ.C v).y a).Y) :
    L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (Φ.w v) D.X₀ κ := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  obtain ⟨DX⟩ := (hD O W L g κ M hl).1 X
  let DY : ∀ a', SquareZeroDeformation L ((Φ.C v).y a').Y := fun a' =>
    if h : a' = a then h ▸ D else Classical.choice ((hD O W L g κ M hl).1 _)
  have hDY : DY a = D := by simp [DY]
  rw [← hDY]
  have h0 := SpecialFibreEtaleStep.et_X hD hl Φ v DX DY K hT hB ht
  refine h0.trans ?_
  obtain ⟨-, hTy⟩ := (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).typ a ha
  obtain ⟨f', hf'⟩ := hTy.qi
  have hq : IsLinearQuasiInvertible ((SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).y a).f :=
    ⟨hTy.lin, f', L.l ^ (2 * 1), pow_pos L.prime.pos _, hf'⟩
  have hR : L.HasHeightAndDimension (DY a).X₀ := ((rk O W L g κ hl DX.X₀).2 (Φ.rk _ _ DX.bc₀)).1 _ _ hq
  have hfin := (K.fs κ g _ (IwahoriModel.PointsAtPlaceDichotomy.lie_ex (DY a).X₀.X).some _ _ (hR (Φ.w v)).1).2.1
  exact EtalePointCountMonotone.et_mono (Φ.w v) _ hTy.lin f' hf' hfin
theorem killTM (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK) (hC : SmC)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} [Fintype ι]
    (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ) (ht : ¬ L.l ∣ t) (v : ι)
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps κ (Finset.range Rank.r)) (hX : Cst X c l) (a : ℕ) (ha : a < Rank.r) (h : KillsConstantKernel Φ v l a) (D : SquareZeroDeformation L ((Φ.C v).y (a + 1)).Y) :
    D.KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  have hJ : Φ.J v = jA := by
    letI := (fsT κ M).toAlgebra
    exact hW.1
  have m1 : a ∈ Φ.J v := by rw [hJ]; exact Finset.mem_range.mpr (by omega)
  have m2 : a + 1 ∈ Φ.J v := by rw [hJ]; exact Finset.mem_range.mpr (by omega)
  obtain ⟨DX⟩ := (hD O W L g κ M hl).1 X
  let DY : ∀ a', SquareZeroDeformation L ((Φ.C v).y a').Y := fun a' =>
    if h : a' = a + 1 then h ▸ D else Classical.choice ((hD O W L g κ M hl).1 _)
  have hDY : DY (a + 1) = D := by simp [DY]
  rw [← hDY]
  obtain ⟨b, ρ, hb, hρ⟩ := (Φ.C v).dv a m1 (a + 1) m2 (by omega)
  have hq : ∀ a' ∈ Φ.J v, IsLinearQuasiInvertible ((Φ.C v).y a').f := fun a' h' =>
    ((K.atPlace₃ O W L g _ (Φ.w v) X _ _ c ((Φ.C v).y a').c ((Φ.C v).y a').c).2 1 _ ((Φ.C v).typ a' h').2.toAtW).1
  have hdv := K.dv O W L g (TrivSqZeroExt κ M)
  have hq2 : IsLinearQuasiInvertible (Hom.comp ρ ((Φ.C v).y a).f) := by
    rw [← hρ]; exact OrderActionQuasiInverse.q_comp (OrderActionQuasiInverse.q_act X ((hdv.1 _).2.2.2.2.1 b hb)) (hq _ m2)
  have hρl : IsOrderLinearHom _ _ ρ := OrderActionQuasiInverse.lin_cancel (hq a m1) hq2.1
  obtain ⟨ρ₀, ρ₀', ρ', h1, h2, h3, h4⟩ := (hD O W L g κ M hl).2 _ _ (DY a) (DY (a + 1)) ρ
  have hl0 : IsOrderLinearHom (DY a).X₀.i (DY (a + 1)).X₀.i ρ₀ := (((K.bc O W L g _ κ (fsT κ M)).2 _ _ _ (DY a).X₀
    (DY (a + 1)).X₀ (DY (a + 1)).X₀ (DY a).e₀ (DY (a + 1)).e₀ (DY (a + 1)).e₀ (DY a).bc₀ (DY (a + 1)).bc₀
    (DY (a + 1)).bc₀).2.2 ρ ρ₀ h1).1 hρl
  obtain ⟨bb, hbb⟩ := bcHom_holds _ κ (fsT κ M) g g X.X DX.X₀.X DX.e₀ _ (DY (a + 1)).X₀.X (DY (a + 1)).e₀ DX.bc₀.bc
    (DY (a + 1)).bc₀.bc
  have t1 := SpecialFibreEtaleStep.specialFibreTargets_f hD hl Φ v DX DY K a
  have t2 := SpecialFibreEtaleStep.specialFibreTargets_f hD hl Φ v DX DY K (a + 1)
  have hrel : Hom.comp (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K (a + 1)).f (End.h (DX.X₀.i b)) =
      Hom.comp ρ₀ (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K a).f := by
    have s1 := (hbb (Hom.comp ((Φ.C v).y (a + 1)).f (End.h (X.i b)))).2
      (Hom.comp (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K (a + 1)).f (End.h (DX.X₀.i b))) (by
        exact (Category.assoc _ _ _).trans ((congrArg (Hom.m (End.h (DX.X₀.i b)) ≫ ·) t2).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.m ((Φ.C v).y (a + 1)).f) (DX.bc₀.lin b)).trans
            (Category.assoc _ _ _)))))
    have s2 := (hbb (Hom.comp ((Φ.C v).y (a + 1)).f (End.h (X.i b)))).2
      (Hom.comp ρ₀ (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K a).f) (by
        exact (Category.assoc _ _ _).trans ((congrArg (Hom.m (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K a).f ≫ ·) h1).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.m ρ) t1).trans ((Category.assoc _ _ _).trans
            (congrArg (DX.e₀ ≫ Hom.m ·) hρ.symm))))))
    exact s1.trans s2.symm
  have hstm : (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).StM κ a (a + 1) := by
    letI := (fsT κ M).toAlgebra
    exact ((hB O W L g (TrivSqZeroExt κ M) κ κ (fsT κ M) (Φ.w v) t (Φ.J v) X c (Φ.C v) DX.X₀ _
      (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K) DX.e₀ _ (RingHom.ext fun _ => rfl)
      (SpecialFibreEtaleStep.specialFibreChain_isBaseChange hD hl Φ v DX DY K)).2 a m1 (a + 1) m2).2.1
      ((hW.2.2.2 a (by omega)).1 (Finset.mem_range.mpr ha))
  have hTC := hT O W L g κ hl (Φ.E.map (fsT κ M)) (Φ.w v) t DX.X₀ _ (Φ.J v)
    (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K) ht (Φ.rk _ _ DX.bc₀)
  have hnE : ¬ (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).StE κ a (a + 1) := fun h => (hTC.1 a m1 m2).1 ⟨h, hstm⟩
  obtain ⟨-, hTy⟩ := (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).typ a m1
  obtain ⟨f', hf'⟩ := hTy.qi
  have hinj := ConstantKernelLift.inj_step K hl _ _ ρ₀ b hb hTy.lin f' hf' hrel hnE
  have hqa : IsLinearQuasiInvertible ((SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).y a).f :=
    ⟨hTy.lin, f', L.l ^ (2 * 1), pow_pos L.prime.pos _, hf'⟩
  have hRX := (rk O W L g κ hl DX.X₀).2 (Φ.rk _ _ DX.bc₀)
  have hRa : L.HasHeightAndDimension (DY a).X₀ := hRX.1 _ _ hqa
  obtain ⟨-, hTy1⟩ := (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).typ (a + 1) m2
  obtain ⟨f₁', hf₁'⟩ := hTy1.qi
  have hRb : L.HasHeightAndDimension (DY (a + 1)).X₀ := hRX.1 _ _ ⟨hTy1.lin, f₁', L.l ^ (2 * 1), pow_pos L.prime.pos _, hf₁'⟩
  have hdg : L.HasKernelDegreeAtPlace (Φ.w v) (DY (a + 1)).τ₀.V Rank.r := by
    have := (((rk O W L g κ hl (DY (a + 1)).X₀).2 hRb).2.2 (Φ.w v) 1 _ (DY (a + 1)).τ₀).2.1
    rwa [mul_one] at this
  have hcX : L.l ^ Rank.r ≤ primaryTorsionPointCard L (Φ.w v) DX.X₀ κ := by
    have hA : ∀ a' ∈ Finset.Ico Rank.r (2 * Rank.r), a' ∈ Φ.J v ∧ a' + 1 ∈ Φ.J v := fun a' h' => by
      rw [Finset.mem_Ico] at h'
      exact ⟨by rw [hJ]; exact Finset.mem_range.mpr (by omega), by rw [hJ]; exact Finset.mem_range.mpr (by omega)⟩
    have := (hTC.2.1 _ hA).1 fun a' h' => by
      refine SpecialFibreEtaleStep.etale_step_specialFibre hD hl Φ v DX DY K hB a' (a' + 1) (hA a' h').1 (hA a' h').2 ?_
      letI := (fsT κ M).toAlgebra
      rw [Finset.mem_Ico] at h'
      exact (hW.2.2.2 a' (by omega)).2 (by simp; omega)
    rwa [Nat.card_Ico, show 2 * Rank.r - Rank.r = Rank.r by omega] at this
  have hfin := (K.fs κ g _ (IwahoriModel.PointsAtPlaceDichotomy.lie_ex (DY a).X₀.X).some _ _ (hRa (Φ.w v)).1).2.1
  have hcnt : L.l ^ Rank.r ≤ primaryTorsionPointCard L (Φ.w v) (DY a).X₀ κ :=
    hcX.trans (EtalePointCountMonotone.et_mono (Φ.w v) _ hTy.lin f' hf' hfin)
  have hon := ConstantKernelLift.onto K hl (DY a).τ₀ (DY (a + 1)).τ₀ ρ₀ ρ₀' h2 hl0 hinj hcnt hdg
  have hTw := (K.tw O W L g κ hl).2.2 1 _ _ (DY a).τ₀
  refine ConstantKernelLift.kill_lift K hl (DY a) (DY (a + 1)) (Φ.w v) (linearFormKerIdeal l) ρ ρ₀' ρ' h3 h4 (h (DY a)) (fun y hy => ?_)
    (fun x₁ hx₁ => ConstantKernelLift.const_pt K _ hdg hon.1 x₁ hx₁)
  obtain ⟨z, hz, ez⟩ := hon.2 y hy
  refine ⟨Hom.app (DY a).τ₀.F _ z, ⟨?_, PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L hTw.1.1 hz.2⟩, ez⟩
  rw [← Hom.comp_app, (DY a).τ₀.VF, hz.1]
theorem stepM (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK) (hC : SmC)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} [Fintype ι]
    (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ) (ht : ¬ L.l ∣ t) (v : ι)
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps κ (Finset.range Rank.r)) (hX : Cst X c l) (a : ℕ) (ha : a < Rank.r) (h : KillsConstantKernel Φ v l a) : KillsConstantKernel Φ v l (a + 1) := by
  intro D
  have := DeformationMap.noeth (κ := κ) (M := M)
  have hJ : Φ.J v = jA := by
    letI := (fsT κ M).toAlgebra
    exact hW.1
  have m2 : a + 1 ∈ Φ.J v := by rw [hJ]; exact Finset.mem_range.mpr (by omega)
  obtain ⟨DX⟩ := (hD O W L g κ M hl).1 X
  have hq : IsLinearQuasiInvertible ((Φ.C v).y (a + 1)).f :=
    ((K.atPlace₃ O W L g _ (Φ.w v) X _ _ c ((Φ.C v).y (a + 1)).c ((Φ.C v).y (a + 1)).c).2 1 _
      ((Φ.C v).typ _ m2).2.toAtW).1
  obtain ⟨f₀, -, -, hf₀, -⟩ := (hD O W L g κ M hl).2 X _ DX D ((Φ.C v).y (a + 1)).f
  have hq₀ : IsLinearQuasiInvertible f₀ :=
    ((((K.bc O W L g _ κ (fsT κ M)).2 X _ _ DX.X₀ _ _ _ _ _ DX.bc₀ D.bc₀ D.bc₀).2.2 _ f₀ hf₀).2.1 hq)
  have hrk : L.HasHeightAndDimension D.X₀ := ((rk O W L g κ hl DX.X₀).2 (Φ.rk _ _ DX.bc₀)).1 _ f₀ hq₀
  exact hK O W L g κ M hl _ D (Φ.w v) (linearFormKerIdeal l) hrk (etVert K rk hF hT hB hD hK hC hl Φ l ht v hW hX _ m2 D)
    (killTM K rk hF hT hB hD hK hC hl Φ l ht v hW hX a ha h D)
theorem det_unit (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK) (hC : SmC)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} [Fintype ι]
    (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ) (ht : ¬ L.l ∣ t) (v : ι)
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps κ (Finset.range Rank.r)) (hX : Cst X c l) (a : ℕ) (ha : Rank.r ≤ a) (ha' : a < 2 * Rank.r) (b : O)
    (ρ : Hom ((Φ.C v).y a).Y.X ((Φ.C v).y (a + 1)).Y.X) (hb : L.IsUnitAtPlace (Φ.w v) b)
    (hρ : Hom.comp ((Φ.C v).y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ ((Φ.C v).y a).f)
    (F : Frm Φ.E ((Φ.C v).y a).Y) (F' : Frm Φ.E ((Φ.C v).y (a + 1)).Y) : IsUnit (F.mat F' (Φ.w v) ρ).det := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  obtain ⟨DX⟩ := (hD O W L g κ M hl).1 X
  let DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y := fun a => Classical.choice ((hD O W L g κ M hl).1 _)
  have hJ : Φ.J v = jA := by
    letI := (fsT κ M).toAlgebra
    exact hW.1
  have m1 : a ∈ Φ.J v := by rw [hJ]; exact Finset.mem_range.mpr (by omega)
  have m2 : a + 1 ∈ Φ.J v := by rw [hJ]; exact Finset.mem_range.mpr (by omega)
  obtain ⟨ρ₀, -, -, h1, -⟩ := (hD O W L g κ M hl).2 _ _ (DY a) (DY (a + 1)) ρ
  obtain ⟨bb, hbb⟩ := bcHom_holds _ κ (fsT κ M) g g X.X DX.X₀.X DX.e₀ _ (DY (a + 1)).X₀.X (DY (a + 1)).e₀ DX.bc₀.bc
    (DY (a + 1)).bc₀.bc
  have t1 := SpecialFibreEtaleStep.specialFibreTargets_f hD hl Φ v DX DY K a
  have t2 := SpecialFibreEtaleStep.specialFibreTargets_f hD hl Φ v DX DY K (a + 1)
  have hrel : Hom.comp (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K (a + 1)).f (End.h (DX.X₀.i b)) =
      Hom.comp ρ₀ (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K a).f := by
    have s1 := (hbb (Hom.comp ((Φ.C v).y (a + 1)).f (End.h (X.i b)))).2
      (Hom.comp (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K (a + 1)).f (End.h (DX.X₀.i b))) (by
        exact (Category.assoc _ _ _).trans ((congrArg (Hom.m (End.h (DX.X₀.i b)) ≫ ·) t2).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.m ((Φ.C v).y (a + 1)).f) (DX.bc₀.lin b)).trans
            (Category.assoc _ _ _)))))
    have s2 := (hbb (Hom.comp ((Φ.C v).y (a + 1)).f (End.h (X.i b)))).2
      (Hom.comp ρ₀ (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K a).f) (by
        exact (Category.assoc _ _ _).trans ((congrArg (Hom.m (SpecialFibreEtaleStep.specialFibreTargets hD hl Φ v DX DY K a).f ≫ ·) h1).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.m ρ) t1).trans ((Category.assoc _ _ _).trans
            (congrArg (DX.e₀ ≫ Hom.m ·) hρ.symm))))))
    exact s1.trans s2.symm
  obtain ⟨G, G', hG⟩ := (hF O W L g (TrivSqZeroExt κ M) Φ.E (Φ.w v)).2.2 κ (fsT κ M) _ _ (DY a).X₀ (DY (a + 1)).X₀
    (DY a).e₀ (DY (a + 1)).e₀ (DY a).bc₀ (DY (a + 1)).bc₀ F F'
  have hste : (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).StE κ a (a + 1) := by
    refine SpecialFibreEtaleStep.etale_step_specialFibre hD hl Φ v DX DY K hB a (a + 1) m1 m2 ?_
    letI := (fsT κ M).toAlgebra
    exact (hW.2.2.2 a (by omega)).2 (by simpa using ha)
  have hTC := hT O W L g κ hl (Φ.E.map (fsT κ M)) (Φ.w v) t DX.X₀ _ (Φ.J v)
    (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K) ht (Φ.rk _ _ DX.bc₀)
  have hs := ((hTC.1 a m1 m2).2.1 b ρ₀ _ hb hrel ⟨G, G', rfl⟩).mpr hste
  have e : (G.mat G' (Φ.w v) ρ₀).det = fsT κ M (F.mat F' (Φ.w v) ρ).det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det (hG ρ ρ₀ h1 _)
  exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr fun h0 => hs (e.trans h0))
theorem etCore (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK) (hC : SmC)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} [Fintype ι]
    (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ) (ht : ¬ L.l ∣ t) (v : ι)
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps κ (Finset.range Rank.r)) (hX : Cst X c l) (a : ℕ) (ha : Rank.r ≤ a) (ha' : a < 2 * Rank.r) (b : O)
    (ρ : Hom ((Φ.C v).y a).Y.X ((Φ.C v).y (a + 1)).Y.X) (hb : L.IsUnitAtPlace (Φ.w v) b)
    (hρ : Hom.comp ((Φ.C v).y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ ((Φ.C v).y a).f)
    (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] (z : ((Φ.C v).y a).Y.X.P A)
    (hz : L.IsPrimaryPoint ((Φ.C v).y a).Y (Φ.w v) z)
    (hred : P.map _ (Ideal.Quotient.mkₐ (TrivSqZeroExt κ M) (Ideal.map (algebraMap _ A) (RingHom.ker (fsT κ M)))) z = 0)
    (h0 : Hom.app ρ _ z = 0) : z = 0 := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  have hS : (L.l : TrivSqZeroExt κ M) = 0 := DeformationMap.char_S hl
  have hJ : Φ.J v = jA := by
    letI := (fsT κ M).toAlgebra
    exact hW.1
  have m1 : a ∈ Φ.J v := by rw [hJ]; exact Finset.mem_range.mpr (by omega)
  have m2 : a + 1 ∈ Φ.J v := by rw [hJ]; exact Finset.mem_range.mpr (by omega)
  obtain ⟨F⟩ := Φ.fr.2 v a m1
  obtain ⟨F'⟩ := Φ.fr.2 v (a + 1) m2
  have hJJ := ConstantKernelTransport.sq_zero (κ := κ) (M := M) A
  obtain ⟨t, rfl⟩ := (F.d.range A _ hJJ z).mpr hred
  have hq : ∀ a' ∈ Φ.J v, IsLinearQuasiInvertible ((Φ.C v).y a').f := fun a' h' =>
    ((K.atPlace₃ O W L g _ (Φ.w v) X _ _ c ((Φ.C v).y a').c ((Φ.C v).y a').c).2 1 _ ((Φ.C v).typ a' h').2.toAtW).1
  have hdv := K.dv O W L g (TrivSqZeroExt κ M)
  have hq2 : IsLinearQuasiInvertible (Hom.comp ρ ((Φ.C v).y a).f) := by
    rw [← hρ]; exact OrderActionQuasiInverse.q_comp (OrderActionQuasiInverse.q_act X ((hdv.1 _).2.2.2.2.1 b hb)) (hq _ m2)
  have hlin := OrderActionQuasiInverse.lin_cancel (hq a m1) hq2.1
  obtain ⟨n, -, hn⟩ := hz
  have hD1 := ((hF O W L g _ Φ.E (Φ.w v)).1 _ _ F F' ρ).1
  have hD2 := ((hF O W L g _ Φ.E (Φ.w v)).1 _ _ F F (End.h (((Φ.C v).y a).Y.i ((1 - L.e (Φ.w v)) ^ n)))).1
  obtain ⟨Q₁, Q₂, hQ⟩ := ConstantKernelTransport.joint_inv hF F F' (Φ.w v) ρ hlin ((1 - L.e (Φ.w v)) ^ n)
    (fun u hu => by rw [map_pow, map_sub, map_one, ConstantKernelTransport.chi_off Φ.E hS hu, sub_zero, one_pow])
    (det_unit K rk hF hT hB hD hK hC hl Φ l ht v hW hX a ha ha' b ρ hb hρ F F')
  have h1 : (dif F.d F'.d ρ).lTensor _ t = 0 :=
    F'.d.inj A _ hJJ (by rw [← ConstantKernelTransport.tau_app _ _ _ _ hD1, h0, map_zero])
  have h2 : (dif F.d F.d (End.h (((Φ.C v).y a).Y.i ((1 - L.e (Φ.w v)) ^ n)))).lTensor _ t = 0 :=
    F.d.inj A _ hJJ (by rw [← ConstantKernelTransport.tau_app _ _ _ _ hD2, map_zero]; exact hn)
  rw [ConstantKernelTransport.lie_zero _ _ _ Q₁ Q₂ hQ t h1 h2, map_zero]
theorem etInj (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK) (hC : SmC)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} [Fintype ι]
    (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ) (ht : ¬ L.l ∣ t) (v : ι)
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps κ (Finset.range Rank.r)) (hX : Cst X c l) (a : ℕ) (ha : Rank.r ≤ a) (ha' : a < 2 * Rank.r) (b : O)
    (ρ : Hom ((Φ.C v).y a).Y.X ((Φ.C v).y (a + 1)).Y.X) (hb : L.IsUnitAtPlace (Φ.w v) b)
    (hρ : Hom.comp ((Φ.C v).y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ ((Φ.C v).y a).f) (D : SquareZeroDeformation L ((Φ.C v).y a).Y)
    (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A] [IsScalarTower κ (TrivSqZeroExt κ M) A]
    (x : D.X'.X.P A) (x₀ : D.X₀'.X.P A) (hx : x₀.1 = x.1 ≫ D.k)
    (hk : L.KernelAtPlace (Φ.w v) D.τ₀.V A x₀) (h0 : Hom.app ρ _ (Hom.app D.τ.V _ x) = 0) : Hom.app D.τ.V _ x = 0 := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  have hS : (L.l : TrivSqZeroExt κ M) = 0 := DeformationMap.char_S hl
  have hTw := (K.tw O W L g _ hS).2.2 1 _ D.X' D.τ
  exact etCore K rk hF hT hB hD hK hC hl Φ l ht v hW hX a ha ha' b ρ hb hρ A _
    (ConstantKernelTransport.primary_hom_app hTw.2.1.1 (ConstantKernelTransport.primary_twist_of_primary_image D _ A x x₀ hx hk.2)) (ConstantKernelTransport.red_zero D A x x₀ hx hk.1) h0
theorem killed_of_etale_step (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK) (hC : SmC)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} [Fintype ι]
    (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ) (ht : ¬ L.l ∣ t) (v : ι)
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps κ (Finset.range Rank.r)) (hX : Cst X c l) (a : ℕ) (ha : Rank.r ≤ a) (ha' : a < 2 * Rank.r) (h : KillsConstantKernel Φ v l (a + 1)) : KillsConstantKernel Φ v l a := by
  intro D
  have := DeformationMap.noeth (κ := κ) (M := M)
  have hJ : Φ.J v = jA := by
    letI := (fsT κ M).toAlgebra
    exact hW.1
  have m1 : a ∈ Φ.J v := by rw [hJ]; exact Finset.mem_range.mpr (by omega)
  have m2 : a + 1 ∈ Φ.J v := by rw [hJ]; exact Finset.mem_range.mpr (by omega)
  obtain ⟨b, ρ, hb, hρ⟩ := (Φ.C v).dv a m1 (a + 1) m2 (by omega)
  have hq : ∀ a' ∈ Φ.J v, IsLinearQuasiInvertible ((Φ.C v).y a').f := fun a' h' =>
    ((K.atPlace₃ O W L g _ (Φ.w v) X _ _ c ((Φ.C v).y a').c ((Φ.C v).y a').c).2 1 _ ((Φ.C v).typ a' h').2.toAtW).1
  have hdv := K.dv O W L g (TrivSqZeroExt κ M)
  have hq2 : IsLinearQuasiInvertible (Hom.comp ρ ((Φ.C v).y a).f) := by
    rw [← hρ]; exact OrderActionQuasiInverse.q_comp (OrderActionQuasiInverse.q_act X ((hdv.1 _).2.2.2.2.1 b hb)) (hq _ m2)
  obtain ⟨DY⟩ := (hD O W L g κ M hl).1 ((Φ.C v).y (a + 1)).Y
  exact ConstantKernelTransport.transport' K hD hl DY D _ _ ρ (OrderActionQuasiInverse.lin_cancel (hq a m1) hq2.1)
    (fun A _ _ _ _ x x₀ hI hx hk h0 =>
      etInj K rk hF hT hB hD hK hC hl Φ l ht v hW hX a ha ha' b ρ hb hρ D A x x₀ hx hk h0) (h DY)
theorem verschiebung_kills_constant_kernel (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK) (hC : SmC)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} [Fintype ι]
    (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ) (ht : ¬ L.l ∣ t) (v : ι)
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps κ (Finset.range Rank.r)) (hX : Cst X c l) (a : ℕ) (ha : a ∈ Φ.J v) : KillsConstantKernel Φ v l a := by
  obtain ⟨DX⟩ := (hD O W L g κ M hl).1 X
  have hXC : DX.KillsConstantKernel₂ (Φ.w v) (linearFormKerIdeal l) := (hC O W L g κ M hl l X c).2.1 DX _ hX
  have up : ∀ a ≤ Rank.r, KillsConstantKernel Φ v l a := by
    intro a
    induction a with
    | zero => exact fun _ D => ConstantKernelTransport.kill_ends K hD hl Φ v DX 0 (Φ.C v).bot (Or.inl rfl) D _ hXC
    | succ n ih => exact fun h => stepM K rk hF hT hB hD hK hC hl Φ l ht v hW hX n (by omega) (ih (by omega))
  have down : ∀ k ≤ Rank.r, KillsConstantKernel Φ v l (2 * Rank.r - k) := by
    intro k
    induction k with
    | zero => exact fun _ D => ConstantKernelTransport.kill_ends K hD hl Φ v DX _ (Φ.C v).top (Or.inr rfl) D _ hXC
    | succ n ih =>
      intro h
      have e : 2 * Rank.r - (n + 1) + 1 = 2 * Rank.r - n := by omega
      have ih' := ih (by omega)
      rw [← e] at ih'
      exact killed_of_etale_step K rk hF hT hB hD hK hC hl Φ l ht v hW hX _ (by omega) (by omega) ih'
  have hJ : Φ.J v = jA := by
    letI := (fsT κ M).toAlgebra
    exact hW.1
  have ha2 : a ≤ 2 * Rank.r := by
    rw [hJ] at ha; have := Finset.mem_range.mp ha; omega
  by_cases h : a ≤ Rank.r
  · exact up a h
  · have := down (2 * Rank.r - a) (by omega)
    rwa [show 2 * Rank.r - (2 * Rank.r - a) = a by omega] at this
end EtaleVertexKernel
open EtaleVertexKernel in
theorem smE (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK) (hC : SmC) :
    SmE := by
  intro O _ _ _ _ _ W _ L g κ _ _ M _ _ _ _ _ hl t X c ι _ Φ l ht hW hX
  refine ⟨hX, fun v a ha => ?_⟩
  obtain ⟨D⟩ := (hD O W L g κ M hl).1 ((Φ.C v).y a).Y
  obtain ⟨DX⟩ := (hD O W L g κ M hl).1 X
  have hXC : ∀ u, DX.KillsConstantKernel₂ u (linearFormKerIdeal l) := fun u => (hC O W L g κ M hl l X c).2.1 DX u hX
  have kw := verschiebung_kills_constant_kernel K rk hF hT hB hD hK hC hl Φ l ht v (hW v) hX a ha D
  refine (hC O W L g κ M hl l _ _).1 t D ht ((Φ.C v).y a).pol fun u => ?_
  by_cases h1 : u = Φ.w v
  · subst h1; exact Or.inl kw
  by_cases h2 : u = L.c (Φ.w v)
  · subst h2; right; rw [L.cc]; exact kw
  exact Or.inl (ConstantKernelTransport.kill_off K hD hl Φ v DX a ha D u h1 h2 _ (hXC u))
end UnitaryVanishing
end
end
