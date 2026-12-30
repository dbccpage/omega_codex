import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.EtaleOrMonogenic
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PrimeOrderDichotomy
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.KernelOrder
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.InfiniteLevelSubspaces
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.IntegralPointLifts
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixOrdinary
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace FrameDeterminantComposite
section det
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {T : Type} [CommRing T] {E : PlaceEmbeddings L T} {w : W}

theorem mat_comp (hF : FrCalc) {X Y Z : AbelianSchemeWithAction O T g} (F : Frm E X) (F' : Frm E Y) (F'' : Frm E Z)
    {φ : Hom X.X Y.X} (hl : IsOrderLinearHom X.i Y.i φ) (ψ : Hom Y.X Z.X) :
    F.mat F'' w (Hom.comp ψ φ) = F'.mat F'' w ψ * F.mat F' w φ :=
  (((hF O W L g T E w).1 X Y F F' φ).2.2 hl).2.1 Z F'' ψ

theorem det_comp (hF : FrCalc) {X Y Z : AbelianSchemeWithAction O T g} (F : Frm E X) (F' : Frm E Y) (F'' : Frm E Z)
    {φ : Hom X.X Y.X} (hl : IsOrderLinearHom X.i Y.i φ) (ψ : Hom Y.X Z.X) :
    (F.mat F'' w (Hom.comp ψ φ)).det = (F'.mat F'' w ψ).det * (F.mat F' w φ).det := by
  rw [mat_comp hF F F' F'' hl ψ, Matrix.det_mul]

theorem mat_id (hF : FrCalc) {X : AbelianSchemeWithAction O T g} (F : Frm E X) : F.mat F w (Hom.id X.X) = 1 :=
  ((hF O W L g T E w).2.1 X F).1

theorem det_act (hF : FrCalc) {X : AbelianSchemeWithAction O T g} (F : Frm E X) (b : O) :
    (F.mat F w (End.h (X.i b))).det = E.χ w b ^ Rank.r := by
  rw [((hF O W L g T E w).2.1 X F).2 b, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

theorem det_nsmul (hF : FrCalc) {X Y : AbelianSchemeWithAction O T g} (F : Frm E X) (F' : Frm E Y) (n : ℕ) (φ : Hom X.X Y.X) :
    (F.mat F' w (n • φ)).det = (n : T) ^ Rank.r * (F.mat F' w φ).det := by
  rw [((hF O W L g T E w).1 X Y F F' φ).2.1 n, ← Nat.cast_smul_eq_nsmul T, Matrix.det_smul, Fintype.card_fin]

theorem det_nsmul_id (hF : FrCalc) {X : AbelianSchemeWithAction O T g} (F : Frm E X) (n : ℕ) :
    (F.mat F w (n • Hom.id X.X)).det = (n : T) ^ Rank.r := by
  rw [det_nsmul hF, mat_id hF, Matrix.det_one, mul_one]

theorem assoc_of (hF : FrCalc) {X Y : AbelianSchemeWithAction O T g} {φ : Hom X.X Y.X} (hl : IsOrderLinearHom X.i Y.i φ) {δ δ' : T}
    (h : IsDifferentialDetAt E w φ δ) (h' : IsDifferentialDetAt E w φ δ') : Associated δ δ' := by
  obtain ⟨F, F', hd⟩ := h
  exact (((hF O W L g T E w).1 X Y F F' φ).2.2 hl).2.2 δ δ' ⟨F, F', hd⟩ h'

theorem act_lin (X : AbelianSchemeWithAction O T g) (b : O) : IsOrderLinearHom X.i X.i (End.h (X.i b)) := fun a =>
  IwahoriModel.OrderActionQuasiInverse.act_comm X.i b a

theorem det_mul_pow_eq_det_mul_det (hF : FrCalc) {X Y₁ Y₂ : AbelianSchemeWithAction O T g} (F : Frm E X) (F₁ : Frm E Y₁) (F₂ : Frm E Y₂)
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (hl : IsOrderLinearHom X.i Y₁.i f₁) {b : O} {ρ : Hom Y₁.X Y₂.X}
    (h : Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f₁) :
    (F.mat F₂ w f₂).det * E.χ w b ^ Rank.r = (F₁.mat F₂ w ρ).det * (F.mat F₁ w f₁).det := by
  rw [← det_act hF F b, ← det_comp hF F F F₂ (act_lin X b), h, det_comp hF F F₁ F₂ hl]

theorem det_ne (hF : FrCalc) [IsDomain T] {X Y : AbelianSchemeWithAction O T g} (F : Frm E X) (F' : Frm E Y)
    {f : Hom X.X Y.X} (hl : IsOrderLinearHom X.i Y.i f) {f' : Hom Y.X X.X} {n : ℕ} (hn : (n : T) ≠ 0)
    (h : Hom.comp f' f = n • Hom.id X.X) : (F.mat F' w f).det ≠ 0 := by
  intro h0
  have := det_comp (w := w) hF F F' F hl f'
  rw [h, det_nsmul_id hF, h0, mul_zero] at this
  exact pow_ne_zero _ hn this
end det
section val
variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T] [Algebra T 𝒪] [Algebra T Ω]
  [IsScalarTower T 𝒪 Ω] [FaithfulSMul T Ω] {v : 𝒪 → ℝ} {l : ℕ}

theorem inj : Function.Injective (algebraMap T 𝒪) := by
  intro x y h
  apply FaithfulSMul.algebraMap_injective T Ω
  rw [IsScalarTower.algebraMap_apply T 𝒪 Ω x, h, ← IsScalarTower.algebraMap_apply]

theorem map_ne {x : T} (hx : x ≠ 0) : algebraMap T 𝒪 x ≠ 0 := fun h =>
  hx (inj (𝒪 := 𝒪) (by rw [h, map_zero]))

theorem cast_ne [CharZero Ω] {n : ℕ} (hn : n ≠ 0) : (n : T) ≠ 0 := fun h => hn (by
  have : ((n : ℕ) : Ω) = 0 := by rw [← map_natCast (algebraMap T Ω), h, map_zero]
  exact_mod_cast this)

theorem v_one (hv : IsNormalisedAddValuation v l) : v 1 = 0 := by
  have := hv.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this; linarith

theorem v_nonneg (hv : IsNormalisedAddValuation v l) {x : 𝒪} (hx : x ≠ 0) : 0 ≤ v x := by
  have := (hv.dvd 1 x one_ne_zero hx).1 (one_dvd x); rw [v_one hv] at this; exact this

theorem v_eq_zero (hv : IsNormalisedAddValuation v l) {x : 𝒪} (hx : x ≠ 0) : v x = 0 ↔ IsUnit x := by
  constructor
  · intro h
    exact isUnit_of_dvd_one ((hv.dvd x 1 hx one_ne_zero).2 (by rw [h, v_one hv]))
  · intro h
    have := (hv.dvd x 1 hx one_ne_zero).1 h.dvd
    rw [v_one hv] at this; linarith [v_nonneg hv hx]

theorem v_assoc (hv : IsNormalisedAddValuation v l) {x y : 𝒪} (hx : x ≠ 0) (h : Associated x y) : v x = v y := by
  have hy : y ≠ 0 := fun h0 => hx (h.eq_zero_iff.2 h0)
  exact le_antisymm ((hv.dvd x y hx hy).1 h.dvd) ((hv.dvd y x hy hx).1 h.symm.dvd)

theorem v_mul (hv : IsNormalisedAddValuation v l) {x y : 𝒪} (hx : x ≠ 0) (hy : y ≠ 0) : v (x * y) = v x + v y := hv.mul x y hx hy

theorem v_pow (hv : IsNormalisedAddValuation v l) (hl : (l : 𝒪) ≠ 0) (k : ℕ) : v ((l : 𝒪) ^ k) = k := by
  induction k with
  | zero => rw [pow_zero, v_one hv]; simp
  | succ k ih => rw [pow_succ, hv.mul _ _ (pow_ne_zero _ hl) hl, ih, hv.one]; push_cast; ring

theorem addValuation_algebraMap_mul (hv : IsNormalisedAddValuation v l) {x y : T} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (algebraMap T 𝒪 (x * y)) = v (algebraMap T 𝒪 x) + v (algebraMap T 𝒪 y) := by
  rw [map_mul]; exact hv.mul _ _ (map_ne hx) (map_ne hy)

theorem addValuation_eq_of_associated (hv : IsNormalisedAddValuation v l) {x y : T} (hx : x ≠ 0) (h : Associated x y) :
    v (algebraMap T 𝒪 x) = v (algebraMap T 𝒪 y) := v_assoc hv (map_ne hx) (h.map (algebraMap T 𝒪))

theorem addValuation_eq_zero_of_isUnit (hv : IsNormalisedAddValuation v l) {x : T} (h : IsUnit x) : v (algebraMap T 𝒪 x) = 0 :=
  (v_eq_zero hv (h.map (algebraMap T 𝒪)).ne_zero).2 (h.map _)

theorem addValuation_algebraMap_nonneg (hv : IsNormalisedAddValuation v l) {x : T} (hx : x ≠ 0) : 0 ≤ v (algebraMap T 𝒪 x) := v_nonneg hv (map_ne hx)
theorem valuation_algebraMap_natCast_pow [CharZero Ω] (hv : IsNormalisedAddValuation v l) (hl : l ≠ 0) (k : ℕ) : v (algebraMap T 𝒪 ((l : T) ^ k)) = k := by
  rw [map_pow, map_natCast]; exact v_pow hv (by rw [← map_natCast (algebraMap T 𝒪)]; exact map_ne (cast_ne (Ω := Ω) hl)) k
end val
end FrameDeterminantComposite
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace SameKernelAssociated
open FrameDeterminantComposite
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {T : Type} [CommRing T] [IsDomain T]
  [IsNoetherianRing T] [IsLocalRing T] [Algebra T Ω] [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem det_dvd_det_of_dvdAt (hF : FrCalc) {X Y₁ Y₂ : AbelianSchemeWithAction O T g} (F : Frm E X) (F₁ : Frm E Y₁) (F₂ : Frm E Y₂)
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (hl : IsOrderLinearHom X.i Y₁.i f₁) (h : L.DividesAtPlace w f₁ f₂) :
    (F.mat F₁ w f₁).det ∣ (F.mat F₂ w f₂).det := by
  obtain ⟨b, ρ, hb, e⟩ := h
  have := det_mul_pow_eq_det_mul_det (w := w) hF F F₁ F₂ hl e
  exact (((E.un w b hb).pow Rank.r).dvd_mul_right).1 ⟨_, by rw [this, mul_comm]⟩

theorem assoc_ker (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) {X Y₁ Y₂ : AbelianSchemeWithAction O T g} (F : Frm E X) (F₁ : Frm E Y₁) (F₂ : Frm E Y₂)
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂)
    (hk : ∀ x : X.X.P Ω, L.IsPrimaryPoint X w x → (Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0)) :
    Associated (F.mat F₁ w f₁).det (F.mat F₂ w f₂).det := by
  have d₁ := (hG O W L g Ω T w X Y₁ f₁ q₁).2 Y₂ f₂ q₂.1 (fun x hx => (hk x hx.2).1 hx.1)
  have d₂ := (hG O W L g Ω T w X Y₂ f₂ q₂).2 Y₁ f₁ q₁.1 (fun x hx => (hk x hx.2).2 hx.1)
  exact associated_of_dvd_dvd (det_dvd_det_of_dvdAt hF F F₁ F₂ q₁.1 d₁) (det_dvd_det_of_dvdAt hF F F₂ F₁ q₂.1 d₂)
end

theorem sameC (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) : StepDegreesEqOfShiftedKernels := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl v t X X' c c' J J' C C' γ δ δ' a b a' b' m m'
    hv hγ hD hD' ha hb ha' hb' hk
  have l0 : L.l ≠ 0 := L.prime.ne_zero
  have qC : ∀ a ∈ J, IsLinearQuasiInvertible (C.y a).f := fun a ha => IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (L := L) (C.typ a ha).2.toAtW
  have qC' : ∀ a ∈ J', IsLinearQuasiInvertible (C'.y a).f := fun a ha => IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (L := L) (C'.typ a ha).2.toAtW
  have nC : ∀ a ∈ J, ∀ δ₀, IsDifferentialDetAt E w (C.y a).f δ₀ → δ₀ ≠ 0 := by
    rintro a ha δ₀ ⟨F₀, F₁, rfl⟩
    obtain ⟨f', e⟩ := (C.typ a ha).2.toAtW.qi
    exact det_ne hF F₀ F₁ (qC a ha).1 (cast_ne (Ω := Ω) (pow_ne_zero _ l0)) e
  have nC' : ∀ a ∈ J', ∀ δ₀, IsDifferentialDetAt E w (C'.y a).f δ₀ → δ₀ ≠ 0 := by
    rintro a ha δ₀ ⟨F₀, F₁, rfl⟩
    obtain ⟨f', e⟩ := (C'.y a).pol |> fun _ => (C'.typ a ha).2.toAtW.qi
    exact det_ne hF F₀ F₁ (qC' a ha).1 (cast_ne (Ω := Ω) (pow_ne_zero _ l0)) e
  have key : ∀ a ∈ J, ∀ a' ∈ J', (∀ x : X.X.P Ω, L.IsPrimaryPoint X w x →
      (Hom.app (C'.y a').f _ (Hom.app γ _ (L.l ^ m' • x)) = 0 ↔ Hom.app (C.y a).f _ (L.l ^ m • x) = 0)) →
      ∀ (F : Frm E X) (G : Frm E X'), v (algebraMap T 𝒪 (δ' a')) + (m' * Rank.r + v (algebraMap T 𝒪 (F.mat G w γ).det)) =
        m * Rank.r + v (algebraMap T 𝒪 (δ a)) := by
    intro a ha a' ha' hx F G
    obtain ⟨F₁, Fa, hFa⟩ := hD a ha
    obtain ⟨G₁, Ga, hGa⟩ := hD' a' ha'
    have q₁ : IsLinearQuasiInvertible (Hom.comp (C'.y a').f (Hom.comp γ (L.mul X m'))) :=
      IwahoriModel.OrderActionQuasiInverse.q_comp (IwahoriModel.OrderActionQuasiInverse.q_comp (IwahoriModel.IsogenyDegreeFrobenius.q_mul (L := L) X m') hγ) (qC' a' ha')
    have q₂ : IsLinearQuasiInvertible (Hom.comp (C.y a).f (L.mul X m)) := IwahoriModel.OrderActionQuasiInverse.q_comp (IwahoriModel.IsogenyDegreeFrobenius.q_mul (L := L) X m) (qC a ha)
    have A := assoc_ker (Ω := Ω) hF hG F Ga Fa q₁ q₂ (fun x hpx => by
      simp only [Hom.comp_app, Hom.app_nsmul_id]; exact hx x hpx)
    have e₁ : Hom.comp γ (L.mul X m') = L.l ^ m' • γ := Hom.comp_nsmul_id γ _
    have e₂ : Hom.comp (C.y a).f (L.mul X m) = L.l ^ m • (C.y a).f := Hom.comp_nsmul_id _ _
    rw [e₁, det_comp hF F G Ga (IwahoriModel.IsogenyAtPlaceCancellation.smul_lin hγ.1 _), det_nsmul hF, e₂, det_nsmul hF] at A
    have h₁ : Associated (G.mat Ga w (C'.y a').f).det (δ' a') := assoc_of hF (qC' a' ha').1 ⟨G, Ga, rfl⟩ ⟨G₁, Ga, hGa⟩
    have h₂ : Associated (F.mat Fa w (C.y a).f).det (δ a) := assoc_of hF (qC a ha).1 ⟨F, Fa, rfl⟩ ⟨F₁, Fa, hFa⟩
    have n₁ := nC' a' ha' _ ⟨G, Ga, rfl⟩
    have n₂ := nC a ha _ ⟨F, Fa, rfl⟩
    have nγ : (F.mat G w γ).det ≠ 0 := by
      obtain ⟨ψ, n, hn, e⟩ := hγ.2
      exact det_ne hF F G hγ.1 (cast_ne (Ω := Ω) hn.ne') e
    have nl : ∀ k, ((L.l : T) ^ k) ≠ 0 := fun k => pow_ne_zero _ (cast_ne (Ω := Ω) l0)
    simp only [Nat.cast_pow, ← pow_mul] at A
    have V := addValuation_eq_of_associated (𝒪 := 𝒪) hv (mul_ne_zero n₁ (mul_ne_zero (nl _) nγ)) A
    rw [addValuation_algebraMap_mul hv n₁ (mul_ne_zero (nl _) nγ), addValuation_algebraMap_mul hv (nl _) nγ,
      addValuation_algebraMap_mul hv (nl _) n₂, addValuation_eq_of_associated hv n₁ h₁, addValuation_eq_of_associated hv n₂ h₂,
      valuation_algebraMap_natCast_pow (Ω := Ω) hv l0, valuation_algebraMap_natCast_pow (Ω := Ω) hv l0] at V
    push_cast at V; linarith
  obtain ⟨F, -, -⟩ := hD a ha
  obtain ⟨G, -, -⟩ := hD' a' ha'
  obtain ⟨F', -, -⟩ := hD b hb
  obtain ⟨G', -, -⟩ := hD' b' hb'
  have ka := key a ha a' ha' (fun x hx => (hk x hx).1) F G
  have kb := key b hb b' hb' (fun x hx => (hk x hx).2) F' G'
  have nγ : ∀ (F : Frm E X) (G : Frm E X'), (F.mat G w γ).det ≠ 0 := fun F G => by
    obtain ⟨ψ, n, hn, e⟩ := hγ.2
    exact det_ne hF F G hγ.1 (cast_ne (Ω := Ω) hn.ne') e
  have eγ := addValuation_eq_of_associated (𝒪 := 𝒪) hv (nγ F G) (assoc_of hF hγ.1 ⟨F, G, rfl⟩ ⟨F', G', rfl⟩)
  linarith
end SameKernelAssociated
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace EtaleStepOfPoint
theorem surj_count {G H : Type} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) (A B : AddSubgroup G) (Q : Set H)
    (hBA : B ≤ A) (hker : ∀ x ∈ A, (φ x = 0 ↔ x ∈ B)) (hmap : ∀ x ∈ A, φ x ∈ Q) [Finite A] (hQ : Q.Finite)
    (hc : Nat.card A = Nat.card B * Nat.card Q) (hB : 0 < Nat.card B) : ∀ y ∈ Q, ∃ x ∈ A, φ x = y := by
  classical
  let ψ : A →+ H := φ.comp A.subtype
  have e1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
  have e2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
  have e3 : Nat.card ψ.ker = Nat.card B := Nat.card_congr
    { toFun := fun x => ⟨x.1.1, (hker _ x.1.2).1 (AddMonoidHom.mem_ker.1 x.2)⟩
      invFun := fun y => ⟨⟨y.1, hBA y.2⟩, AddMonoidHom.mem_ker.2 ((hker _ (hBA y.2)).2 y.2)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [e2, e3] at e1
  have hr : Nat.card ψ.range = Nat.card Q := by
    rw [hc, mul_comm] at e1; exact (Nat.eq_of_mul_eq_mul_right hB e1).symm
  have hsub : (ψ.range : Set H) ⊆ Q := by
    rintro _ ⟨x, rfl⟩; exact hmap x.1 x.2
  have heq : (ψ.range : Set H) = Q := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ hQ
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (hr.symm.trans rfl).le
  intro y hy
  rw [← heq] at hy
  obtain ⟨x, hx⟩ := hy
  exact ⟨x.1, x.2, hx⟩
section
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω]
  [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem primary_map_algHom {Y : AbelianSchemeWithAction O T g} {A A' : Type} [CommRing A] [Algebra T A] [CommRing A'] [Algebra T A']
    (u : A →ₐ[T] A') {x : Y.X.P A} (h : L.IsPrimaryPoint Y w x) : L.IsPrimaryPoint Y w (P.map Y.X u x) := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, by rw [← map_nsmul, h1, map_zero], (UnitaryShimuraModels.Lie.app_map _ u x).trans (by
    have h2' : Hom.app (End.h (Y.i ((1 - L.e w) ^ n))) _ x = 0 := h2
    rw [h2', map_zero])⟩

theorem pr_inv {Y : AbelianSchemeWithAction O T g} {A A' : Type} [CommRing A] [Algebra T A] [CommRing A'] [Algebra T A']
    (u : A →ₐ[T] A') (hi : Function.Injective (P.map Y.X u)) {x : Y.X.P A} (h : L.IsPrimaryPoint Y w (P.map Y.X u x)) :
    L.IsPrimaryPoint Y w x := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, hi (by rw [map_nsmul, h1, map_zero]), hi (by rw [← UnitaryShimuraModels.Lie.app_map]; exact h2.trans (map_zero _).symm)⟩

theorem primary_app_point {Y Z : AbelianSchemeWithAction O T g} {f : Hom Y.X Z.X} (hl : IsOrderLinearHom Y.i Z.i f) {A : Type} [CommRing A] [Algebra T A]
    {x : Y.X.P A} (h : L.IsPrimaryPoint Y w x) : L.IsPrimaryPoint Z w (Hom.app f _ x) := by
  obtain ⟨m, h1, h2⟩ := h
  exact ⟨m, by rw [← map_nsmul, h1, map_zero], by rw [← IwahoriModel.KernelSplittingProjector.app_act hl, h2, map_zero]⟩

def sg {Y : AbelianSchemeWithAction O T g} {Z : AbS T g} (f : Hom Y.X Z) (A : Type) [CommRing A] [Algebra T A] : AddSubgroup (Y.X.P A) where
  carrier := {x | L.KernelAtPlace w f A x}
  zero_mem' := IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L w f A
  add_mem' := fun {x y} hx hy => by
    have h0 : L.KernelAtPlace w f A (0 - y) := ⟨by rw [map_sub, map_zero, hy.1, sub_zero],
      IwahoriModel.PointsAtPlaceDichotomy.primaryAt_sub_schemePoint (L := L) (IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L w f A).2 hy.2⟩
    have : L.KernelAtPlace w f A (x - (0 - y)) := ⟨by rw [map_sub, hx.1, h0.1, sub_zero], IwahoriModel.PointsAtPlaceDichotomy.primaryAt_sub_schemePoint (L := L) hx.2 h0.2⟩
    rwa [zero_sub, sub_neg_eq_add] at this
  neg_mem' := fun {x} hx => by
    have : L.KernelAtPlace w f A (0 - x) := ⟨by rw [map_sub, map_zero, hx.1, sub_zero],
      IwahoriModel.PointsAtPlaceDichotomy.primaryAt_sub_schemePoint (L := L) (IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L w f A).2 hx.2⟩
    rwa [zero_sub] at this

theorem step_pt (K : LocalIsogenyCalculus) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) {X Y₁ Y₂ : AbelianSchemeWithAction O T g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) {d : ℕ} (d₁ : L.HasKernelDegreeAtPlace w f₁ d) (d₂ : L.HasKernelDegreeAtPlace w f₂ (d + 1)) (dv : L.DividesAtPlace w f₁ f₂) {b : O}
    {ρ : Hom Y₁.X Y₂.X} (e : Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f₁) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) :
    (∃ y : Y₁.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ y ∧ y ≠ 0) →
      ∃ x : X.X.P (ResidueField 𝒪), L.IsPrimaryPoint X w x ∧ Hom.app f₂ _ x = 0 ∧ Hom.app f₁ _ x ≠ 0 := by
  classical
  rintro ⟨y, hy, hy0⟩
  have qa := q₁
  have qb := q₂
  have da := d₁
  have db := d₂
  have lb : IsOrderLinearHom X.i Y₂.i f₂ := q₂.1
  have sub : (L.KernelAtPlace w f₁).le (L.KernelAtPlace w f₂) := ((K.dv O W L g T).2.2.2.2.2 w X _ _ _ _ q₁ lb).1.1 dv
  have kρ : ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A), Hom.app f₂ _ x = 0 →
      Hom.app ρ _ (Hom.app f₁ _ x) = 0 := by
    intro A _ _ x hx
    rw [← Hom.comp_app, ← e, Hom.comp_app]
    show Hom.app f₂ _ (orderActionOnPoints X.i b x) = 0
    rw [IwahoriModel.KernelSplittingProjector.app_act lb, hx]; exact map_zero _
  obtain ⟨z, hz, hzr⟩ := (hS Ω 𝒪 T g Y₁.X).2 (L.KernelAtPlace w ρ) (L.l ^ 1) hd y hy
  let gen := IsScalarTower.toAlgHom T 𝒪 Ω
  have hzΩ : L.KernelAtPlace w ρ Ω (P.map _ gen z) := ⟨by rw [UnitaryShimuraModels.Lie.app_map, hz.1, map_zero], primary_map_algHom gen hz.2⟩
  have cb := (hG O W L g Ω T w X Y₂ f₂ qb).1 (d + 1) db
  have ca := (hG O W L g Ω T w X Y₁ f₁ qa).1 d da
  have cr := (hG O W L g Ω T w Y₁ Y₂ ρ hq).1 1 hd
  have lp : 0 < L.l := L.prime.pos
  have : Finite (sg (L := L) (w := w) f₂ Ω) :=
    Nat.finite_of_card_ne_zero (by
      show Nat.card {x // L.KernelAtPlace w f₂ Ω x} ≠ 0
      rw [cb]; positivity)
  have hQ : ({y | L.KernelAtPlace w ρ Ω y} : Set (Y₁.X.P Ω)).Finite :=
    Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero (by
      show Nat.card {y // L.KernelAtPlace w ρ Ω y} ≠ 0
      rw [cr]; positivity))
  obtain ⟨xΩ, hxA, hxy⟩ := surj_count (Hom.app f₁ _) (sg (L := L) (w := w) f₂ Ω)
    (sg (L := L) (w := w) f₁ Ω) {y | L.KernelAtPlace w ρ Ω y} (fun x hx => sub Ω x hx)
    (fun x hx => ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩) (fun x hx => ⟨kρ Ω x hx.1, primary_app_point qa.1 hx.2⟩) hQ
    (by
      show Nat.card {x // L.KernelAtPlace w f₂ Ω x} = Nat.card {x // L.KernelAtPlace w f₁ Ω x} *
        Nat.card {y // L.KernelAtPlace w ρ Ω y}
      rw [cb, ca, cr, pow_succ, pow_one])
    (by
      show 0 < Nat.card {x // L.KernelAtPlace w f₁ Ω x}
      rw [ca]; positivity) _ hzΩ
  have bX := (hS Ω 𝒪 T g X.X).1
  have iY := (hS Ω 𝒪 T g Y₁.X).1.1
  have iYb := (hS Ω 𝒪 T g Y₂.X).1.1
  obtain ⟨x𝒪, rfl⟩ := bX.2 xΩ
  have h1 : Hom.app f₁ _ x𝒪 = z := iY (by rw [← UnitaryShimuraModels.Lie.app_map]; exact hxy)
  have h2 : Hom.app f₂ _ x𝒪 = 0 := iYb (by rw [← UnitaryShimuraModels.Lie.app_map, hxA.1, map_zero])
  have hp : L.IsPrimaryPoint X w x𝒪 := pr_inv gen bX.1 hxA.2
  let red := IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)
  refine ⟨P.map X.X red x𝒪, primary_map_algHom red hp, by rw [UnitaryShimuraModels.Lie.app_map, h2, map_zero], ?_⟩
  rw [UnitaryShimuraModels.Lie.app_map, h1, hzr]; exact hy0

theorem pt_of_step {X Y₁ Y₂ : AbelianSchemeWithAction O T g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    (l₁ : IsOrderLinearHom X.i Y₁.i f₁) (l₂ : IsOrderLinearHom X.i Y₂.i f₂) {b : O}
    {ρ : Hom Y₁.X Y₂.X} (e : Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f₁) :
    (∃ x : X.X.P (ResidueField 𝒪), L.IsPrimaryPoint X w x ∧ Hom.app f₂ _ x = 0 ∧ Hom.app f₁ _ x ≠ 0) →
      ∃ y : Y₁.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ y ∧ y ≠ 0 := by
  rintro ⟨x, hpx, h2, h1⟩
  refine ⟨Hom.app f₁ _ x, ⟨?_, primary_app_point l₁ hpx⟩, h1⟩
  rw [← Hom.comp_app, ← e, Hom.comp_app]
  show Hom.app f₂ _ (orderActionOnPoints X.i b x) = 0
  rw [IwahoriModel.KernelSplittingProjector.app_act l₂, h2]; exact map_zero _

theorem etaleStep_of_exists_kernel_point (K : LocalIsogenyCalculus) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) {t : ℕ} {X : AbelianSchemeWithAction O T g} {c : Cl.Pic X.X.A}
    (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ}
    (ha : a < 2 * Rank.r) {b : O} {ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X} (_hb : L.IsUnitAtPlace w b)
    (e : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) :
    (∃ x : (C.y a).Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0) → C.StE (ResidueField 𝒪) a (a + 1) := by
  have m0 : a ∈ (jA : Finset ℕ) := Finset.mem_range.2 (by omega)
  have m1 : a + 1 ∈ (jA : Finset ℕ) := Finset.mem_range.2 (by omega)
  have da : L.HasKernelDegreeAtPlace w (C.y a).f a := by
    have := (C.typ a m0).2.dg; rwa [Nat.sub_sub_self (by omega)] at this
  have db : L.HasKernelDegreeAtPlace w (C.y (a + 1)).f (a + 1) := by
    have := (C.typ _ m1).2.dg; rwa [Nat.sub_sub_self (by omega)] at this
  exact step_pt K hG hS (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (L := L) (C.typ a m0).2.toAtW)
    (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (L := L) (C.typ _ m1).2.toAtW) da db (C.dv a m0 (a + 1) m1 (Nat.le_succ a)) e hq hd
end
end EtaleStepOfPoint
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace StepTypeDeterminantCriterion
open FrameDeterminantComposite SameKernelAssociated
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω]
  [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω] {E : PlaceEmbeddings L T} {w : W}

theorem unit_iff_pt (hM : StepKernelEtaleOrMonogenic) (hl : (L.l : T) ∈ maximalIdeal T) {Y Z : AbelianSchemeWithAction O T g} (F : Frm E Y) (F' : Frm E Z)
    {ρ : Hom Y.X Z.X} (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) :
    IsUnit (F.mat F' w ρ).det ↔ ∃ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0 := by
  rcases (hM O W L g Ω 𝒪 T E w hl Y Z ρ hq hd).2.1 with ⟨-, hx, hu⟩ | ⟨hn, P, x₀, hP, ha⟩
  · exact ⟨fun _ => hx, fun _ => hu _ ⟨F, F', rfl⟩⟩
  · constructor
    · intro hu
      exfalso
      have h1 := ((ha _ ⟨F, F', rfl⟩).isUnit_iff).1 hu
      exact (IsLocalRing.mem_maximalIdeal _).1 (hP.low 1 L.prime.one_lt) h1
    · rintro ⟨x, hx, hne⟩
      exact absurd (hn x hx) hne

theorem exists_kernel_point_iff_etaleStep (K : LocalIsogenyCalculus) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) {t : ℕ} {X : AbelianSchemeWithAction O T g} {c : Cl.Pic X.X.A} (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ}
    (ha : a < 2 * Rank.r) {b : O} {ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X} (hb : L.IsUnitAtPlace w b)
    (e : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1) :
    (∃ x : (C.y a).Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0) ↔ C.StE (ResidueField 𝒪) a (a + 1) := by
  have ha1 : a ∈ (jA : Finset ℕ) := Finset.mem_range.2 (by omega)
  have lin : IsOrderLinearHom X.i (C.y a).Y.i (C.y a).f := (C.typ a ha1).2.toAtW.lin
  constructor
  · exact EtaleStepOfPoint.etaleStep_of_exists_kernel_point K hG hS C ha hb e hq hd
  · rintro ⟨x, hpx, h1, h0⟩
    refine ⟨Hom.app (C.y a).f _ x, ⟨?_, ?_⟩, h0⟩
    · have l1 : IsOrderLinearHom X.i (C.y (a + 1)).Y.i (C.y (a + 1)).f :=
        (C.typ (a + 1) (Finset.mem_range.2 (by omega))).2.toAtW.lin
      rw [← Hom.comp_app, ← e, Hom.comp_app]
      show Hom.app (C.y (a + 1)).f _ (orderActionOnPoints X.i b x) = 0
      rw [IwahoriModel.KernelSplittingProjector.app_act l1, h1]; exact map_zero _
    · obtain ⟨m, h1m, h2m⟩ := hpx
      exact ⟨m, by rw [← map_nsmul, h1m, map_zero], by rw [← IwahoriModel.KernelSplittingProjector.app_act lin, h2m, map_zero]⟩

theorem dual_iff (K : LocalIsogenyCalculus) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) (hD : StepDetEqProdValuations)
    (hSS : StepDegreeOneIffFrobeniusKills) (hV : StepHasNonzeroResiduePoint) (hl : (L.l : T) ∈ maximalIdeal T) {t : ℕ} (ht : ¬ L.l ∣ t) {X : AbelianSchemeWithAction O T g}
    {c : Cl.Pic X.X.A} (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (ha : a < 2 * Rank.r) {b : O}
    {ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X} (hb : L.IsUnitAtPlace w b)
    (e : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    {b' : O} {ρc : Hom (C.y (a + 1)).Y.X (C.y a).Y.X} (hb' : L.IsUnitAtPlace (L.c w) b')
    (e' : Hom.comp (C.y a).f (End.h (X.i b')) = Hom.comp ρc (C.y (a + 1)).f) (hqc : IsLinearQuasiInvertible ρc)
    (hdc : L.HasKernelDegreeAtPlace (L.c w) ρc 1) (F : Frm E (C.y a).Y) (F' : Frm E (C.y (a + 1)).Y) :
    (L.l : T) ∣ (F.mat F' w ρ).det ↔ ∃ y : (C.y (a + 1)).Y.X.P (ResidueField 𝒪), L.KernelAtPlace (L.c w) ρc _ y ∧ y ≠ 0 := by
  exact DualIsogenyDivisibility.dual_main K hA hSS hV hl ht C ha hb e hq hd hb' e' hqc hdc F F'

theorem dvd_det_iff_multiplicativeStep (K : LocalIsogenyCalculus) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) (hD : StepDetEqProdValuations)
    (hSS : StepDegreeOneIffFrobeniusKills) (hV : StepHasNonzeroResiduePoint) (hl : (L.l : T) ∈ maximalIdeal T) {t : ℕ} (ht : ¬ L.l ∣ t) {X : AbelianSchemeWithAction O T g}
    {c : Cl.Pic X.X.A} (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (ha : a < 2 * Rank.r) {b : O}
    {ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X} (hb : L.IsUnitAtPlace w b)
    (e : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hq : IsLinearQuasiInvertible ρ) (hd : L.HasKernelDegreeAtPlace w ρ 1)
    (F : Frm E (C.y a).Y) (F' : Frm E (C.y (a + 1)).Y) :
    (L.l : T) ∣ (F.mat F' w ρ).det ↔ C.StM (ResidueField 𝒪) a (a + 1) := by
  have m0 : a ∈ (jA : Finset ℕ) := Finset.mem_range.2 (by omega)
  have m1 : a + 1 ∈ (jA : Finset ℕ) := Finset.mem_range.2 (by omega)
  have qa : IsLinearQuasiInvertible (C.y a).f := IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (L := L) (C.typ a m0).2.toAtW
  have qb : IsLinearQuasiInvertible (C.y (a + 1)).f := IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (L := L) (C.typ _ m1).2.toAtW
  have dv' : L.DividesAtPlace (L.c w) (C.y (a + 1)).f (C.y a).f :=
    ((hA O W L g T w t X c (C.y a) (C.y (a + 1)) ht C.pol (C.typ a m0).2.toAtW (C.typ _ m1).2.toAtW).1).1
      (C.dv a m0 (a + 1) m1 (Nat.le_succ a))
  have da : L.HasKernelDegreeAtPlace (L.c w) (C.y a).f (2 * Rank.r + (2 * Rank.r - (a + 1)) + 1) := by
    have := (C.typ a m0).2.dgc
    rwa [show 2 * Rank.r + (2 * Rank.r - (a + 1)) + 1 = 2 * Rank.r + (2 * Rank.r - a) by omega]
  have db : L.HasKernelDegreeAtPlace (L.c w) (C.y (a + 1)).f (2 * Rank.r + (2 * Rank.r - (a + 1))) := (C.typ _ m1).2.dgc
  have dv'' := dv'
  obtain ⟨b', ρc, hb', e'⟩ := dv'
  have qx := IwahoriModel.OrderActionQuasiInverse.q_act (R := T) X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L (L.c w) hb')
  have qρ : IsLinearQuasiInvertible ρc := IwahoriModel.OrderActionQuasiInverse.q_cancel qb (by rw [← e']; exact IwahoriModel.OrderActionQuasiInverse.q_comp qx qa)
  have hd1 : L.HasKernelDegreeAtPlace (L.c w) ρc 1 := by
    obtain ⟨d, hd⟩ := (K.dg O W L g T (L.c w) (C.y (a + 1)).Y (C.y a).Y (C.y a).Y ρc qρ).1
    have c1 := (K.dg O W L g T (L.c w) X (C.y (a + 1)).Y (C.y a).Y (C.y (a + 1)).f qb).2.2.1 ρc _ d qρ db hd
    have c2 := (K.dg O W L g T (L.c w) X X (C.y a).Y (End.h (X.i b')) qx).2.2.1 (C.y a).f 0 _
      qa ((K.dg O W L g T (L.c w) X X X (End.h (X.i b')) qx).2.2.2.2.2 b' hb') da
    rw [e'] at c2
    have := (K.dg O W L g T (L.c w) X (C.y a).Y X (Hom.comp ρc (C.y (a + 1)).f)
      (IwahoriModel.OrderActionQuasiInverse.q_comp qb qρ)).2.1 _ _ c1 c2
    have hd' : d = 1 := by omega
    rwa [hd'] at hd
  rw [dual_iff (𝒪 := 𝒪) K hF hA hG hS hM hD hSS hV hl ht C ha hb e hq hd hb' e' qρ hd1 F F']
  exact ⟨EtaleStepOfPoint.step_pt (w := L.c w) K hG hS qb qa db da dv'' e' qρ hd1,
    EtaleStepOfPoint.pt_of_step (w := L.c w) qb.1 qa.1 e'⟩
end
end StepTypeDeterminantCriterion
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
open FrameDeterminantComposite SameKernelAssociated StepTypeDeterminantCriterion

theorem degC (K : IwahoriModel.LocalIsogenyCalculus) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal) (hG : KernelsOnGeometricGenericFibre) (hS : IntegralPointsReduction) (hM : StepKernelEtaleOrMonogenic) (hD : StepDetEqProdValuations)
    (hSS : StepDegreeOneIffFrobeniusKills) (hV : StepHasNonzeroResiduePoint) : FullChainDegrees := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl v t X c C δ hv ht hfr hDet
  have l0 : L.l ≠ 0 := L.prime.ne_zero
  have lT : (L.l : T) ≠ 0 := cast_ne (Ω := Ω) l0
  have mem : ∀ a ≤ 2 * Rank.r, a ∈ (jA : Finset ℕ) := fun a h => Finset.mem_range.2 (by omega)
  have qC : ∀ a (h : a ≤ 2 * Rank.r), IsLinearQuasiInvertible (C.y a).f := fun a h =>
    IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (L := L) (C.typ a (mem a h)).2.toAtW
  have nC : ∀ a (h : a ≤ 2 * Rank.r), ∀ δ₀, IsDifferentialDetAt E w (C.y a).f δ₀ → δ₀ ≠ 0 := by
    rintro a h δ₀ ⟨F₀, F₁, rfl⟩
    obtain ⟨f', e⟩ := (C.typ a (mem a h)).2.toAtW.qi
    exact det_ne hF F₀ F₁ (qC a h).1 (cast_ne (Ω := Ω) (pow_ne_zero _ l0)) e
  have dgC : ∀ a ≤ 2 * Rank.r, L.HasKernelDegreeAtPlace w (C.y a).f a := fun a h => by
    have := (C.typ a (mem a h)).2.dg; rwa [Nat.sub_sub_self h] at this
  have nδ : ∀ a ∈ (jA : Finset ℕ), δ a ≠ 0 := fun a ha =>
    nC a (by have := Finset.mem_range.1 ha; omega) _ (hDet a ha)
  have nδ' : ∀ a ≤ 2 * Rank.r, δ a ≠ 0 := fun a h => nδ a (mem a h)
  refine ⟨nδ, ?_, ?_, ?_⟩
  · obtain ⟨F, F0, h0⟩ := hDet 0 (mem 0 (Nat.zero_le _))
    have dv := ((K.dg O W L g T w X (C.y 0).Y X (C.y 0).f (qC 0 (Nat.zero_le _))).2.2.2.2.1).1 (dgC 0 (Nat.zero_le _))
    have := det_dvd_det_of_dvdAt hF F F0 F (qC 0 (Nat.zero_le _)).1 dv
    rw [mat_id hF, Matrix.det_one, ← h0] at this
    exact addValuation_eq_zero_of_isUnit hv (isUnit_of_dvd_one this)
  · have h2 : 2 * Rank.r ≤ 2 * Rank.r := le_refl _
    obtain ⟨F, F2, h0⟩ := hDet _ (mem _ h2)
    have dg := K.dg O W L g T w X (C.y (2 * Rank.r)).Y X (C.y (2 * Rank.r)).f (qC _ h2)
    have d1 : L.DividesAtPlace w (C.y (2 * Rank.r)).f (L.mul X 1) := (C.typ _ (mem _ h2)).2.dv
    have d2 := (dg.2.2.2.1 (L.mul X 1) _ _ (IwahoriModel.IsogenyDegreeFrobenius.q_mul (L := L) X 1) (dgC _ h2) C.hgt d1).2 rfl
    have u1 := det_dvd_det_of_dvdAt hF F F2 F (qC _ h2).1 d1
    have u2 := det_dvd_det_of_dvdAt hF F F F2 (IwahoriModel.IsogenyDegreeFrobenius.lin_mul (L := L) X 1) d2
    rw [det_nsmul_id hF] at u1 u2
    rw [← h0] at u1 u2
    have A : Associated (δ (2 * Rank.r)) ((L.l : T) ^ Rank.r) := by
      have := associated_of_dvd_dvd u1 u2; simpa using this
    rw [addValuation_eq_of_associated hv (nδ' _ h2) A, valuation_algebraMap_natCast_pow (Ω := Ω) hv l0]
  · intro a ha
    have h1 : a ≤ 2 * Rank.r := ha.le
    have h2 : a + 1 ≤ 2 * Rank.r := ha
    obtain ⟨b, ρ, hb, e⟩ := C.dv a (mem a h1) (a + 1) (mem _ h2) (Nat.le_succ a)
    obtain ⟨F, Fa, ha0⟩ := hDet a (mem a h1)
    obtain ⟨F', Fb, hb0⟩ := hDet (a + 1) (mem _ h2)
    have qb := IwahoriModel.OrderActionQuasiInverse.q_act (R := T) X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L w hb)
    have qρ : IsLinearQuasiInvertible ρ := IwahoriModel.OrderActionQuasiInverse.q_cancel (qC a h1) (by rw [← e]; exact IwahoriModel.OrderActionQuasiInverse.q_comp qb (qC _ h2))
    have hd1 : L.HasKernelDegreeAtPlace w ρ 1 := by
      obtain ⟨d, hd⟩ := (K.dg O W L g T w (C.y a).Y (C.y (a + 1)).Y (C.y (a + 1)).Y ρ qρ).1
      have c1 := (K.dg O W L g T w X (C.y a).Y (C.y (a + 1)).Y (C.y a).f (qC a h1)).2.2.1 ρ a d qρ (dgC a h1) hd
      have c2 := (K.dg O W L g T w X X (C.y (a + 1)).Y (End.h (X.i b)) qb).2.2.1 (C.y (a + 1)).f 0 (a + 1)
        (qC _ h2) ((K.dg O W L g T w X X X (End.h (X.i b)) qb).2.2.2.2.2 b hb) (dgC _ h2)
      rw [e] at c2
      have := (K.dg O W L g T w X (C.y (a + 1)).Y X (Hom.comp ρ (C.y a).f)
        (IwahoriModel.OrderActionQuasiInverse.q_comp (qC a h1) qρ)).2.1 _ _ c1 c2
      have hd' : d = 1 := by omega
      rwa [hd'] at hd
    have E1 := det_mul_pow_eq_det_mul_det (w := w) hF F Fa Fb (qC a h1).1 e
    have As : Associated (F.mat Fb w (C.y (a + 1)).f).det (δ (a + 1)) :=
      assoc_of hF (qC _ h2).1 ⟨F, Fb, rfl⟩ ⟨F', Fb, hb0⟩
    rw [← ha0] at E1
    have nA : (F.mat Fb w (C.y (a + 1)).f).det ≠ 0 := nC _ h2 _ ⟨F, Fb, rfl⟩
    have uχ := (E.un w b hb).pow Rank.r
    have nρ : (Fa.mat Fb w ρ).det ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at E1; exact mul_ne_zero nA uχ.ne_zero E1
    have V : v (algebraMap T 𝒪 (δ (a + 1))) = v (algebraMap T 𝒪 (Fa.mat Fb w ρ).det) + v (algebraMap T 𝒪 (δ a)) := by
      have := congrArg (fun x => v (algebraMap T 𝒪 x)) E1
      rw [addValuation_algebraMap_mul hv nA uχ.ne_zero, addValuation_eq_zero_of_isUnit hv uχ, addValuation_algebraMap_mul hv nρ (nδ' a h1), addValuation_eq_of_associated hv nA As] at this
      linarith
    have v0 := addValuation_algebraMap_nonneg (𝒪 := 𝒪) hv nρ
    have dl : (Fa.mat Fb w ρ).det ∣ (L.l : T) := (hD O W L g Ω 𝒪 T E w hl _ _ Fa Fb ρ qρ hd1).2.2.2
    have v1 : v (algebraMap T 𝒪 (Fa.mat Fb w ρ).det) ≤ 1 := by
      have := (hv.dvd _ _ (map_ne nρ) (map_ne lT)).1 (map_dvd _ dl)
      rwa [map_natCast, hv.one] at this
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [← exists_kernel_point_iff_etaleStep K hG hS C ha hb e qρ hd1, ← unit_iff_pt hM hl Fa Fb qρ hd1, ← isUnit_map_iff (algebraMap T 𝒪),
        ← v_eq_zero hv (map_ne nρ), V]
      constructor <;> intro h <;> linarith
    · rw [← dvd_det_iff_multiplicativeStep K hF hA hG hS hM hD hSS hV hl ht C ha hb e qρ hd1 Fa Fb, V]
      constructor
      · intro h
        have h' : v (algebraMap T 𝒪 (Fa.mat Fb w ρ).det) = 1 := by linarith
        obtain ⟨u, hu⟩ := dl
        have hz := (hv.dvd _ _ (map_ne lT) (map_ne nρ)).2 (by rw [map_natCast, hv.one, h'])
        rw [map_natCast] at hz
        obtain ⟨z, hz⟩ := hz
        have hu' := congrArg (algebraMap T 𝒪) hu
        rw [map_mul, map_natCast, hz, mul_assoc] at hu'
        have l𝒪 : (L.l : 𝒪) ≠ 0 := by rw [← map_natCast (algebraMap T 𝒪)]; exact map_ne lT
        have h1' : (algebraMap T 𝒪 u) * z = 1 := by
          have := mul_left_cancel₀ l𝒪 (hu'.symm.trans (mul_one _).symm)
          rwa [mul_comm] at this
        have uu : IsUnit u := (isUnit_map_iff (algebraMap T 𝒪) u).1 (isUnit_iff_exists_inv.2 ⟨z, h1'⟩)
        exact ⟨↑uu.unit⁻¹, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
      · intro h
        have := (hv.dvd _ _ (map_ne lT) (map_ne nρ)).1 (map_dvd _ h)
        rw [map_natCast, hv.one] at this
        linarith

theorem sameC (hF : FrCalc) (hG : KernelsOnGeometricGenericFibre) : StepDegreesEqOfShiftedKernels := SameKernelAssociated.sameC hF hG
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing.MultiplicativeStepInjective
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ}
theorem kill_of_tan (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (w : W) (Y' Z' Y : AbelianSchemeWithAction O κ g) (ρ' : Hom Y'.X Z'.X) (hρ' : IsLinearQuasiInvertible ρ')
    (hdg : L.HasKernelDegreeAtPlace w ρ' 1) (V : Hom Y'.X Y.X) (hV : IsOrderLinearHom Y'.i Y.i V) (d : Y'.X.Lie) (v : d.V) (hv : v ≠ 0)
    (h1 : v ∈ L.TangentKernelAt w Y' d ρ') (h2 : v ∈ L.TangentKernelAt w Y' d V) : L.DividesAtPlace w ρ' V := by
  have hdv := K.dv O W L g κ
  have hG : (L.KernelAtPlace w ρ').IsGrp := IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp (L := L) Y' w ρ'
  have hS1G : ((L.KernelAtPlace w ρ').ker V).IsGrp := IwahoriModel.FrobeniusKernelOrder.ker_grp hG V
  obtain ⟨n', hn', hOrd'⟩ := (K.fs κ g Y'.X d (L.KernelAtPlace w ρ') (L.l ^ 1) hdg).1 g Y.X V
  obtain ⟨X₁, ⟨τ₁⟩⟩ := (K.tw O W L g κ hl).1 1 Y'
  have hT1 := ((K.dz O W L g κ hl w Y' X₁ τ₁ d).2.1 Z' ρ' hρ'.1).1
  have hT2 := ((K.dz O W L g κ hl w Y' X₁ τ₁ d).2.1 Y V hV).1
  have ht1 := (hT1 v).1 h1
  have ht2 := (hT2 v).1 h2
  have htan : TanIn d ((L.KernelAtPlace w ρ').ker V) v := fun h => ⟨ht1 h, (ht2 h).1⟩
  have hli : LinearIndependent κ ![v] := linearIndependent_unique_iff.2 (by simpa using hv)
  have hlow := IwahoriModel.ModuliPoints.tangent_lower_bound_holds κ L.l g n' 1 Y'.X d _ ![v] L.prime hl hS1G hOrd' hli
    (fun i => by fin_cases i; exact htan)
  have hn : n' = L.l ^ 1 := le_antisymm hn' hlow
  subst hn
  obtain ⟨ψ, N, hNpos, hψ⟩ := hρ'.2
  have hkill : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : Y'.X.P T), (L.KernelAtPlace w ρ').ker V T x →
      N • x = 0 ∧ ∀ b, (L.KernelAtPlace w ρ').ker V T (orderActionOnPoints Y'.i b x) := by
    intro T _ _ x hx
    refine ⟨?_, fun b => ⟨⟨?_, IwahoriModel.EtaleTwistKernel.primaryAt_action (L := L) hx.1.2 b⟩, ?_⟩⟩
    · have := congrArg (fun φ => Hom.app φ _ x) hψ
      simp only [Hom.comp_app, hx.1.1, map_zero, Hom.app_nsmul, Hom.app_id] at this
      exact this.symm
    · rw [IwahoriModel.KernelSplittingProjector.app_act hρ'.1 b x, hx.1.1]; simp [orderActionOnPoints]
    · rw [IwahoriModel.KernelSplittingProjector.app_act hV b x, hx.2]; simp [orderActionOnPoints]
  obtain ⟨Y₁, π, π', hπl, hπ', hker⟩ := K.qt O g κ Y' ((L.KernelAtPlace w ρ').ker V) (L.l ^ 1) N hS1G hOrd' hNpos hkill
  have hπQ : IsLinearQuasiInvertible π := ⟨hπl, π', N, hNpos, hπ'⟩
  have hKW : L.KernelAtPlace w π = (L.KernelAtPlace w ρ').ker V := by
    funext T i1 i2 x
    exact propext ⟨fun h => (hker T x).1 h.1, fun h => ⟨(hker T x).2 h, h.1.2⟩⟩
  have hπdg : L.HasKernelDegreeAtPlace w π 1 := by
    unfold SplitPlaceIdempotents.HasKernelDegreeAtPlace; rw [hKW]; exact hOrd'
  have hDv : L.DividesAtPlace w π ρ' :=
    (hdv.2.2.2.2.2 w Y' Y₁ Z' π ρ' hπQ hρ'.1).1.2 fun T _ _ x hx => ⟨((hker T x).1 hx.1).1.1, hx.2⟩
  have hDv' := ((K.dg O W L g κ w Y' Y₁ Z' π hπQ).2.2.2.1 ρ' 1 1 hρ' hπdg hdg hDv).2 rfl
  have hle := IwahoriModel.OrderActionQuasiInverse.kernelAt_le_of_dividesAt L hπl hDv'
  exact (hdv.2.2.2.2.2 w Y' Z' Y ρ' V hρ' hV).1.2 fun T _ _ x hx =>
    have h := hle T x hx
    ⟨((hker T x).1 h.1).2, h.2⟩
variable {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}
theorem mult_inj (K : IwahoriModel.LocalIsogenyCalculus) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal)
    (hl : (L.l : κ) = 0) (E : PlaceEmbeddings L κ) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (b : O) (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X)
    (F : Frm E (C.y a).Y) (ht : ¬ L.l ∣ t) (ha : a ∈ J) (ha' : a + 1 ∈ J) (hb : L.IsUnitAtPlace w b)
    (hc : Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hM : C.StM κ a (a + 1))
    (Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 (C.y a).Y Y') (Z' : AbelianSchemeWithAction O κ g) (τ' : L.FrobeniusTwistData₃ 1 (C.y (a + 1)).Y Z')
    (ρ' : Hom Y'.X Z'.X) (G : Frm E Y') (G' : Frm E Z') (x : Fin Rank.r → κ) (hm : τ.Map τ' ρ ρ')
    (h1 : G.mat G' w ρ' *ᵥ x = 0) (h2 : G.mat F w τ.V *ᵥ x = 0) : x = 0 := by
  by_contra hx
  have hu : ∀ u, L.IsUnitAtPlace u (L.e u) := fun u => ((K.dv O W L g κ).1 u).2.1
  have hdv := K.dv O W L g κ
  obtain ⟨hρ, hdg, -⟩ := StepDegreeTangentBound.chain_step_isogeny_degree K C b ρ ha ha' hb hc
  have e : τ'.σ = τ.σ := RingHom.ext fun y => by rw [τ.hσ, τ'.hσ]
  have hY : IsActionBaseChange τ.σ (C.y a).Y Y' τ.gA := ⟨τ.bc, τ.lin⟩
  have hZ : IsActionBaseChange τ.σ (C.y (a + 1)).Y Z' τ'.gA := ⟨e ▸ τ'.bc, τ'.lin⟩
  have hbc := ((K.bc O W L g κ κ τ.σ).2 (C.y a).Y (C.y (a + 1)).Y (C.y (a + 1)).Y Y' Z' Z' τ.gA τ'.gA τ'.gA
    hY hZ hZ).2.2 ρ ρ' hm
  have hρ' : IsLinearQuasiInvertible ρ' := hbc.2.1 hρ
  have hdg' : L.HasKernelDegreeAtPlace w ρ' 1 := by simpa using hbc.2.2.2.1 w _ inferInstance hdg
  have hTw := (K.tw O W L g κ hl).2.2 1 _ Y' τ
  have hVl : IsOrderLinearHom Y'.i (C.y a).Y.i τ.V := hTw.2.1.1
  have hk1 : x ∈ LinearMap.ker (G.mat G' w ρ').mulVecLin := by simpa using h1
  have hk2 : x ∈ LinearMap.ker (G.mat F w τ.V).mulVecLin := by simpa using h2
  have hv1 := TangentKernelRank.ker_map hl hu hF G G' w ρ' hρ'.1 ▸ Submodule.mem_map_of_mem hk1
  have hv2 := TangentKernelRank.ker_map hl hu hF G F w τ.V hVl ▸ Submodule.mem_map_of_mem hk2
  have hv0 : TangentKernelRank.iota G w x ≠ 0 := fun h0 => hx (TangentKernelRank.iota_inj G w (h0.trans (map_zero _).symm))
  have hD := kill_of_tan K hl w Y' Z' (C.y a).Y ρ' hρ' hdg' τ.V hVl G.d _ hv0 hv1 hv2
  have hQ : ∀ a ∈ J, IsLinearQuasiInvertible (C.y a).f := fun a ha =>
    ((K.atPlace₃ O W L g κ w X (C.y a).Y X c (C.y a).c c).2 1 _ (C.typ a ha).2.toAtW).1
  have hFaQ : IsLinearQuasiInvertible (Hom.comp τ.F (C.y a).f) := hdv.2.2.1 _ _ _ _ _ (hQ a ha) hTw.1
  have hTw' := (K.tw O W L g κ hl).2.2 1 _ Z' τ'
  have hgQ : IsLinearQuasiInvertible (Hom.comp τ'.F (C.y (a + 1)).f) := hdv.2.2.1 _ _ _ _ _ (hQ (a + 1) ha') hTw'.1
  have hP := IwahoriModel.OrderActionQuasiInverse.dividesAt_comp_right L hFaQ.1 hD
  have hmap := ((hTw.2.2.2.2.2.2.2 (C.y (a + 1)).Y Z' τ').2.2 ρ ρ' hm).1
  have eV : Hom.comp τ.V (Hom.comp τ.F (C.y a).f) = L.l ^ 1 • (C.y a).f := by
    rw [← Hom.comp_assoc, τ.VF, SplitPlaceIdempotents.mul, Hom.nsmul_id_comp]
  have eR : Hom.comp ρ' (Hom.comp τ.F (C.y a).f) =
      Hom.comp (Hom.comp τ'.F (C.y (a + 1)).f) (End.h (X.i b)) := by
    rw [← Hom.comp_assoc, ← hmap, Hom.comp_assoc, ← hc, Hom.comp_assoc]
  rw [eV, eR] at hP
  have hstep : L.DividesAtPlace w (Hom.comp τ'.F (C.y (a + 1)).f)
      (Hom.comp (Hom.comp τ'.F (C.y (a + 1)).f) (End.h (X.i b))) :=
    ⟨1, End.h (Z'.i b), (hdv.1 w).1, by rw [IwahoriModel.OrderActionQuasiInverse.act_one, Hom.comp_id, hgQ.1 b]⟩
  have hP' := IwahoriModel.OrderActionQuasiInverse.dividesAt_trans L hstep hP
  rw [pow_one] at hP'
  have hAtc : ∀ a ∈ J, L.AtW (L.c w) 1 c (C.y a).c (C.y a).f := fun a ha =>
    ((K.atPlace₃ O W L g κ w X (C.y a).Y X c (C.y a).c c).2 1 _ (C.typ a ha).2.toAtW).2.1
  have hAd := (hA O W L g κ (L.c w) t X c (C.y (a + 1)) (C.y a) ht C.pol (hAtc (a + 1) ha') (hAtc a ha)).2 hl Z' τ'
  rw [L.cc] at hAd
  have hDc := hAd.2 hP'
  obtain ⟨x₀, hPr, hfa, hfa1⟩ := hM
  have hle := IwahoriModel.OrderActionQuasiInverse.kernelAt_le_of_dividesAt L hgQ.1 hDc
  have h0 := (hle κ x₀ ⟨hfa, hPr⟩).1
  rw [Hom.comp_app] at h0
  exact hfa1 (IwahoriModel.EtaleTwistKernel.frob_inj (L := L) τ' h0)
end UnitaryVanishing.MultiplicativeStepInjective
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing.ChainConjugatePlaceBound
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryCusps.KernelPointGroupAtPlace
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ}
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}

theorem card_kernelPointGroup_step_conj (K : IwahoriModel.LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (ht : ¬ L.l ∣ t) (C : IsogenyChainAtPlace L w t X c J) (b : ℕ) (hb : b ∈ J)
    (hb1 : b + 1 ∈ J) : kernelPointGroup L (L.c w) (C.y (b + 1)).f ≤ kernelPointGroup L (L.c w) (C.y b).f ∧
    (C.StM κ b (b + 1) → L.l * Nat.card (kernelPointGroup L (L.c w) (C.y (b + 1)).f) ≤ Nat.card (kernelPointGroup L (L.c w) (C.y b).f)) := by
  have hle : kernelPointGroup L (L.c w) (C.y (b + 1)).f ≤ kernelPointGroup L (L.c w) (C.y b).f :=
    kernelPointGroup_le_of_divides (C.typ b hb).2.lin (chain_divides_conj hA ht C b hb (b + 1) hb1 (Nat.le_succ b))
  refine ⟨hle, fun hM => ?_⟩
  have : Finite (kernelPointGroup L (L.c w) (C.y b).f) := finite_kernelPointGroup_conj K C b hb
  obtain ⟨x, hp, h0, h1⟩ := hM
  refine card_lt L.prime (fun x hx => ?_) (lt_of_le_of_ne hle fun e => h1 ?_) le_rfl
  · obtain ⟨n, h, -⟩ := hx.2; exact ⟨n, h⟩
  · have : x ∈ kernelPointGroup L (L.c w) (C.y b).f := ⟨h0, hp⟩
    rw [← e] at this
    exact this.1

theorem card_kernelPointGroup_chain_conj (K : IwahoriModel.LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (ht : ¬ L.l ∣ t) (C : IsogenyChainAtPlace L w t X c J) (I : Finset ℕ)
    (hI : ∀ b ∈ I, C.StM κ b (b + 1)) (m : ℕ) : ∀ n, (∀ b ≤ n, m + b ∈ J) →
    L.l ^ (I.filter (fun b => m ≤ b ∧ b < m + n)).card * Nat.card (kernelPointGroup L (L.c w) (C.y (m + n)).f) ≤
      Nat.card (kernelPointGroup L (L.c w) (C.y m).f) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [show I.filter (fun b => m ≤ b ∧ b < m + 0) = ∅ from Finset.filter_false_of_mem fun b _ h => by omega]
    simp
  | succ n ih =>
    intro hJ
    have ih := ih fun b hb => hJ b (by omega)
    have hbJ : m + n ∈ J := hJ n (by omega)
    have hb1J : m + n + 1 ∈ J := hJ (n + 1) le_rfl
    have : Finite (kernelPointGroup L (L.c w) (C.y (m + n)).f) := finite_kernelPointGroup_conj K C _ hbJ
    obtain ⟨hle, hst⟩ := card_kernelPointGroup_step_conj K hA ht C (m + n) hbJ hb1J
    by_cases hm : m + n ∈ I
    · have e : I.filter (fun b => m ≤ b ∧ b < m + (n + 1)) = insert (m + n) (I.filter (fun b => m ≤ b ∧ b < m + n)) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨h1, h2, h3⟩
          rcases Nat.lt_or_ge b (m + n) with h | h
          · exact Or.inr ⟨h1, h2, h⟩
          · exact Or.inl (by omega)
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨hm, by omega, by omega⟩
          · exact ⟨h1, h2, by omega⟩
      rw [e, Finset.card_insert_of_notMem (by simp), pow_succ]
      have h2 := hst (hI _ hm)
      rw [show m + (n + 1) = m + n + 1 by omega]
      calc L.l ^ _ * L.l * Nat.card (kernelPointGroup L (L.c w) (C.y (m + n + 1)).f)
          = L.l ^ (I.filter (fun b => m ≤ b ∧ b < m + n)).card * (L.l * Nat.card (kernelPointGroup L (L.c w) (C.y (m + n + 1)).f)) := by ring
        _ ≤ L.l ^ (I.filter (fun b => m ≤ b ∧ b < m + n)).card * Nat.card (kernelPointGroup L (L.c w) (C.y (m + n)).f) :=
          Nat.mul_le_mul_left _ h2
        _ ≤ _ := ih
    · have e : I.filter (fun b => m ≤ b ∧ b < m + (n + 1)) = I.filter (fun b => m ≤ b ∧ b < m + n) := by
        ext b; simp only [Finset.mem_filter]; constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          rcases Nat.lt_or_ge b (m + n) with h | h
          · exact h
          · exact absurd (show b = m + n by omega ▸ h1) hm
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
      rw [e, show m + (n + 1) = m + n + 1 by omega]
      exact (Nat.mul_le_mul_left _ (AddSubgroup.card_le_of_le hle)).trans ih
theorem frobenius_comp_dvdAt_of_ne_conj (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha : a ∈ J) (ha' : a + 2 ∈ J)
    (Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 (C.y a).Y Y') (v : W) (hv : v ≠ L.c w) :
    L.DividesAtPlace v (Hom.comp τ.F (C.y a).f) (L.l • (C.y (a + 2)).f) := by
  have h1 : L.DividesAtPlace v (Hom.comp τ.F (C.y a).f) (L.l • (C.y a).f) := by
    refine ⟨1, τ.V, PlacesAboveResidueChar.unitAt_one₂ L v, ?_⟩
    rw [OrderActionQuasiInverse.act_one, Hom.comp_id, ← Hom.comp_assoc, τ.VF]
    unfold SplitPlaceIdempotents.mul
    rw [pow_one, UnitaryShimuraModels.LevelGroupActionPolarization.comp_nsmul_left, Hom.id_comp]
  have h2 : L.DividesAtPlace v (C.y a).f (C.y (a + 2)).f := by
    by_cases hw : v = w
    · subst hw; exact C.dv a ha (a + 2) ha' (by omega)
    · exact OrderActionQuasiInverse.dividesAt_trans L ((C.typ a ha).2.off v hw hv).1 ((C.typ (a + 2) ha').2.off v hw hv).2
  exact OrderActionQuasiInverse.dividesAt_trans L h1 ((OrderActionQuasiInverse.dividesAt_nsmul_iff L (IsogenyAtPlaceCancellation.l_pos L)).2 h2)

theorem mu_ex (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ)
    (ha : a ∈ J) (ha' : a + 2 ∈ J) (hR : L.HasHeightAndDimension X) (Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 (C.y a).Y Y')
    (H : L.DividesAtPlace (L.c w) (Hom.comp τ.F (C.y a).f) (L.l • (C.y (a + 2)).f)) :
    ∃ μ : Hom Y'.X (C.y (a + 2)).Y.X, Hom.comp μ (Hom.comp τ.F (C.y a).f) = L.l • (C.y (a + 2)).f ∧
      L.HasKernelDegreeAtPlace (L.c w) μ (Rank.r - 2) := by
  have qa := chain_hasQuasiInverse K C a ha
  have q2 := chain_hasQuasiInverse K C (a + 2) ha'
  have qF : IsLinearQuasiInvertible τ.F := ((K.tw O W L g κ hl).2.2 1 _ _ τ).1
  have hf1 : IsLinearQuasiInvertible (Hom.comp τ.F (C.y a).f) := OrderActionQuasiInverse.q_comp qa qF
  have hall : ∀ v, L.DividesAtPlace v (Hom.comp τ.F (C.y a).f) (L.l • (C.y (a + 2)).f) := fun v => by
    by_cases hv : v = L.c w
    · subst hv; exact H
    · exact frobenius_comp_dvdAt_of_ne_conj C a ha ha' Y' τ v hv
  obtain ⟨fa', hfa'⟩ := (C.typ a ha).2.qi
  have hf' : Hom.comp (Hom.comp fa' τ.V) (Hom.comp τ.F (C.y a).f) = L.mul X 3 := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc τ.V, τ.VF]
    unfold SplitPlaceIdempotents.mul
    rw [pow_one, UnitaryShimuraModels.LevelGroupActionPolarization.comp_nsmul_left, Hom.id_comp, UnitaryShimuraModels.LevelGroupActionPolarization.comp_nsmul_right, hfa']
    unfold SplitPlaceIdempotents.mul
    rw [smul_smul]; congr 1; ring
  obtain ⟨μ, hμ⟩ := OrderActionQuasiInverse.factor_all L hf1.1 hf' hall
  refine ⟨μ, hμ, ?_⟩
  have hRa : L.HasHeightAndDimension (C.y a).Y := ((rk O W L g κ hl X).2 hR).1 _ _ qa
  have hR2 : L.HasHeightAndDimension (C.y (a + 2)).Y := ((rk O W L g κ hl X).2 hR).1 _ _ q2
  have dga := (C.typ a ha).2.dgc
  have dg2 := (C.typ (a + 2) ha').2.dgc
  have dF : L.HasKernelDegreeAtPlace (L.c w) τ.F Rank.r := (hRa (L.c w)).2 Y' τ
  have dM : L.HasKernelDegreeAtPlace (L.c w) (L.mul (C.y (a + 2)).Y 1) (2 * Rank.r) := (hR2 (L.c w)).1
  have d1 := (K.dg O W L g κ (L.c w) X (C.y a).Y Y' (C.y a).f qa).2.2.1 τ.F _ _ qF dga dF
  have e2 : L.l • (C.y (a + 2)).f = Hom.comp (L.mul (C.y (a + 2)).Y 1) (C.y (a + 2)).f := by
    unfold SplitPlaceIdempotents.mul; rw [pow_one, UnitaryShimuraModels.LevelGroupActionPolarization.comp_nsmul_left, Hom.id_comp]
  have qM : IsLinearQuasiInvertible (L.mul (C.y (a + 2)).Y 1) := IsogenyDegreeFrobenius.q_mul L (C.y (a + 2)).Y 1
  have q2' : IsLinearQuasiInvertible (L.l • (C.y (a + 2)).f) := e2 ▸ OrderActionQuasiInverse.q_comp q2 qM
  have d2 := (K.dg O W L g κ (L.c w) X (C.y (a + 2)).Y (C.y (a + 2)).Y (C.y (a + 2)).f q2).2.2.1 _ _ _ qM dg2 dM
  rw [← e2] at d2
  have qμ : IsLinearQuasiInvertible μ := OrderActionQuasiInverse.q_cancel hf1 (hμ ▸ q2')
  obtain ⟨d, hd⟩ := (K.dg O W L g κ (L.c w) Y' (C.y (a + 2)).Y (C.y (a + 2)).Y μ qμ).1
  have d3 := (K.dg O W L g κ (L.c w) X Y' (C.y (a + 2)).Y _ hf1).2.2.1 μ _ _ qμ d1 hd
  rw [hμ] at d3
  have e3 := (K.dg O W L g κ (L.c w) X (C.y (a + 2)).Y (C.y (a + 2)).Y _ q2').2.1 _ _ d3 d2
  have h1 := (C.typ a ha).1
  have h2 := (C.typ (a + 2) ha').1
  have : d = Rank.r - 2 := by omega
  rw [← this]; exact hd


theorem card_P (K : IwahoriModel.LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (ha' : a + 2 ∈ J)
    [Finite {x // L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x}] :
    Nat.card {x // L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x} =
      primaryTorsionPointCard L (L.c w) X κ * Nat.card (kernelPointGroup L (L.c w) (C.y (a + 2)).f) := by
  let φ : X.X.P κ →+ X.X.P κ := { toFun := fun x => L.l • x, map_zero' := smul_zero _, map_add' := smul_add _ }
  obtain ⟨r2, e2, h2⟩ := ModuliPoints.OrdinaryEtalePointCount.cnt φ (fun x => L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x)
    ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).1 (fun x y hx hy => ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).2 x y hx hy)
  have : Finite {y // L.KernelAtPlace (L.c w) (C.y (a + 2)).f κ y} := finite_kernelPointGroup_conj K C (a + 2) ha'
  have hmap : ∀ x, L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x → L.KernelAtPlace (L.c w) (C.y (a + 2)).f κ (φ x) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · show Hom.app _ _ (L.l • x) = 0
      rw [map_nsmul, ← UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul]; exact hx.1
    · have := PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L (IsogenyAtPlaceCancellation.mul_lin L X 1) hx.2
      rwa [UnitaryCusps.KernelPointGroupAtPlace.app_mul, pow_one] at this
  have hsurj : ∀ y, L.KernelAtPlace (L.c w) (C.y (a + 2)).f κ y → ∃ x, L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x ∧ φ x = y := by
    intro y hy
    obtain ⟨f2', hf2'⟩ := (C.typ (a + 2) ha').2.qi
    have hy2 : L.KernelAtPlace (L.c w) (L.mul X 2) κ y := ⟨by rw [show (2 : ℕ) = 2 * 1 from rfl, ← hf2', Hom.comp_app, hy.1, map_zero], hy.2⟩
    obtain ⟨z, hz, ez⟩ := ModuliPoints.OrdinarityUnderIsogeny.lift_pt L K hy2
    rw [UnitaryCusps.KernelPointGroupAtPlace.app_mul, pow_one] at ez
    refine ⟨z, ⟨?_, hz.2⟩, ez⟩
    rw [UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul, ← map_nsmul, ez]; exact hy.1
  have r2e := (h2 _ hmap).2 hsurj
  have c0 : Nat.card {x // L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x ∧ φ x = 0} = primaryTorsionPointCard L (L.c w) X κ := by
    unfold primaryTorsionPointCard
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun h => ⟨?_, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, ?_⟩⟩)
    · rw [UnitaryCusps.KernelPointGroupAtPlace.app_mul, pow_one]; exact h.2
    · have h1 := h.1
      rw [UnitaryCusps.KernelPointGroupAtPlace.app_mul, pow_one] at h1
      rw [UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul, ← map_nsmul, h1, map_zero]
    · have h1 := h.1
      rw [UnitaryCusps.KernelPointGroupAtPlace.app_mul, pow_one] at h1
      exact h1
  rw [e2, c0, r2e]
  rfl

theorem card_P_le (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ)
    (ha : a ∈ J) (ha' : a + 2 ∈ J) (hR : L.HasHeightAndDimension X) (Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 (C.y a).Y Y')
    (H : L.DividesAtPlace (L.c w) (Hom.comp τ.F (C.y a).f) (L.l • (C.y (a + 2)).f))
    [Finite {x // L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x}] :
    Nat.card {x // L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x} ≤
      Nat.card (kernelPointGroup L (L.c w) (C.y a).f) * L.l ^ (Rank.r - 2) := by
  obtain ⟨μ, hμ, hdμ⟩ := mu_ex K rk hl C a ha ha' hR Y' τ H
  have qa := chain_hasQuasiInverse K C a ha
  have qF : IsLinearQuasiInvertible τ.F := ((K.tw O W L g κ hl).2.2 1 _ _ τ).1
  have hf1 : IsLinearQuasiInvertible (Hom.comp τ.F (C.y a).f) := OrderActionQuasiInverse.q_comp qa qF
  have FS := K.fs κ g Y'.X (Classical.choice (PointsAtPlaceDichotomy.lie_ex Y'.X)) (L.KernelAtPlace (L.c w) μ) _ hdμ
  have : Finite {y // L.KernelAtPlace (L.c w) μ κ y} := FS.2.1
  have hμc : Nat.card {y // L.KernelAtPlace (L.c w) μ κ y} ≤ L.l ^ (Rank.r - 2) := FS.2.2.1
  have : Finite (kernelPointGroup L (L.c w) (C.y a).f) := finite_kernelPointGroup_conj K C a ha
  obtain ⟨r1, e1, h1⟩ := ModuliPoints.OrdinaryEtalePointCount.cnt (Hom.app (Hom.comp τ.F (C.y a).f) _)
    (fun x => L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x)
    ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).1 (fun x y hx hy => ((ModuliPoints.OrdinaryEtalePointCount.isGrp_kernelAt L _ _) κ).2 x y hx hy)
  have hr1 : r1 ≤ Nat.card {y // L.KernelAtPlace (L.c w) μ κ y} := (h1 (fun y => L.KernelAtPlace (L.c w) μ κ y) fun x hx =>
    ⟨by rw [← Hom.comp_app, hμ]; exact hx.1, PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L hf1.1 hx.2⟩).1
  have hinj := (_root_.IwahoriModel.SG.HasseMatrixOrdinary.frob_bij τ.hσ (by rw [pow_one]; exact L.prime) τ.bc τ.frob).1
  have hc0 : Nat.card {x // L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x ∧
      Hom.app (Hom.comp τ.F (C.y a).f) (spm (algebraMap κ κ)) x = 0} ≤ Nat.card (kernelPointGroup L (L.c w) (C.y a).f) := by
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1, ?_, x.2.1.2⟩)
      fun x y e => Subtype.ext (by have := congrArg Subtype.val e; simpa using this)
    have h : Hom.app τ.F (spm (algebraMap κ κ)) (Hom.app (C.y a).f (spm (algebraMap κ κ)) x.1) =
        Hom.app τ.F (spm (algebraMap κ κ)) 0 := by rw [map_zero, ← Hom.comp_app]; exact x.2.2
    exact hinj h
  rw [e1]
  exact Nat.mul_le_mul hc0 (hr1.trans hμc)


theorem chain_bd (K : IwahoriModel.LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (I : Finset ℕ) (ht : ¬ L.l ∣ t)
    (hR : L.HasHeightAndDimension X) (hW : C.WdP κ a I) :
    L.l ^ (Rank.r - 1) * Nat.card (kernelPointGroup L (L.c w) (C.y a).f) ≤
      primaryTorsionPointCard L (L.c w) X κ * Nat.card (kernelPointGroup L (L.c w) (C.y (a + 2)).f) := by
  obtain ⟨hJ, h2, hsub, hna, hna1, hcard, hst⟩ := hW
  have mem : ∀ b, b ≤ 2 * Rank.r → b ≠ a + 1 → b ∈ J := fun b h1 h2 => by
    rw [hJ]; exact Finset.mem_erase.2 ⟨h2, Finset.mem_range.2 (by omega)⟩
  have hIS : ∀ b ∈ I, C.StM κ b (b + 1) := fun b hb => by
    have hb2 := Finset.mem_range.1 (hsub hb)
    exact (hst b hb2 (fun e => hna (e ▸ hb)) (fun e => hna1 (e ▸ hb))).1 hb
  have k1 := card_kernelPointGroup_chain_conj K hA ht C I hIS 0 a (fun b hb => mem _ (by omega) (by omega))
  have k2 := card_kernelPointGroup_chain_conj K hA ht C I hIS (a + 2) (2 * Rank.r - (a + 2)) (fun b hb => mem _ (by omega) (by omega))
  rw [zero_add] at k1
  rw [show a + 2 + (2 * Rank.r - (a + 2)) = 2 * Rank.r by omega] at k2
  set k₁ := (I.filter (fun b => 0 ≤ b ∧ b < a)).card with hk₁
  set k₂ := (I.filter (fun b => a + 2 ≤ b ∧ b < 2 * Rank.r)).card with hk₂
  have hk : k₁ + k₂ = Rank.r - 1 := by
    have e : I.filter (fun b => 0 ≤ b ∧ b < a) ∪ I.filter (fun b => a + 2 ≤ b ∧ b < 2 * Rank.r) = I := by
      ext b; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro hb
        have hb2 := Finset.mem_range.1 (hsub hb)
        have h3 : b ≠ a := fun e => hna (e ▸ hb)
        have h4 : b ≠ a + 1 := fun e => hna1 (e ▸ hb)
        by_cases hl : b < a
        · exact Or.inl ⟨hb, by omega, hl⟩
        · exact Or.inr ⟨hb, by omega, hb2⟩
    have hd : Disjoint (I.filter (fun b => 0 ≤ b ∧ b < a)) (I.filter (fun b => a + 2 ≤ b ∧ b < 2 * Rank.r)) :=
      Finset.disjoint_filter.2 fun b _ h1 h2 => by omega
    have := Finset.card_union_of_disjoint hd
    rw [e] at this
    omega
  have : Finite (kernelPointGroup L (L.c w) (C.y (2 * Rank.r)).f) := finite_kernelPointGroup_conj K C _ C.top
  have hM : Nat.card (kernelPointGroup L (L.c w) (L.mul X 1)) ≤ Nat.card (kernelPointGroup L (L.c w) (C.y (2 * Rank.r)).f) :=
    AddSubgroup.card_le_of_le (kernelPointGroup_le_of_divides (C.typ _ C.top).2.lin (chain_divides_mul K hA ht C))
  have hE : Nat.card (kernelPointGroup L (L.c w) (L.mul X 1)) = primaryTorsionPointCard L (L.c w) X κ := rfl
  have : Finite {x // L.KernelAtPlace (L.c w) (L.mul X 2) κ x} := ModuliPoints.OrdinarityUnderIsogeny.finite_kernelAt_points L K (IsogenyDegreeFrobenius.q_mul L X 2) (L.c w)
  have h0 : Nat.card (kernelPointGroup L (L.c w) (C.y 0).f) ≤ primaryTorsionPointCard L (L.c w) X κ ^ 2 := by
    obtain ⟨f0', hf0'⟩ := (C.typ 0 C.bot).2.qi
    have e := ModuliPoints.OrdinarityUnderIsogeny.card_kernelAt_mul_pow L K hR (L.c w) 1
    calc Nat.card (kernelPointGroup L (L.c w) (C.y 0).f) ≤ Nat.card {x // L.KernelAtPlace (L.c w) (L.mul X 2) κ x} := by
          refine Nat.card_le_card_of_injective (fun x => ⟨x.1, ?_, x.2.2⟩)
            fun x y e => Subtype.ext (by have := congrArg Subtype.val e; simpa using this)
          rw [show (2 : ℕ) = 2 * 1 from rfl, ← hf0', Hom.comp_app, x.2.1, map_zero]
      _ = primaryTorsionPointCard L (L.c w) X κ ^ 2 := e
  have : Finite (kernelPointGroup L (L.c w) (C.y a).f) := finite_kernelPointGroup_conj K C a (mem a (by omega) (by omega))
  calc L.l ^ (Rank.r - 1) * Nat.card (kernelPointGroup L (L.c w) (C.y a).f)
      = L.l ^ k₂ * (L.l ^ k₁ * Nat.card (kernelPointGroup L (L.c w) (C.y a).f)) := by rw [← hk, pow_add]; ring
    _ ≤ L.l ^ k₂ * primaryTorsionPointCard L (L.c w) X κ ^ 2 := Nat.mul_le_mul_left _ (k1.trans h0)
    _ = primaryTorsionPointCard L (L.c w) X κ * (L.l ^ k₂ * primaryTorsionPointCard L (L.c w) X κ) := by ring
    _ ≤ primaryTorsionPointCard L (L.c w) X κ * (L.l ^ k₂ * Nat.card (kernelPointGroup L (L.c w) (C.y (2 * Rank.r)).f)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE ▸ hM))
    _ ≤ _ := Nat.mul_le_mul_left _ k2

theorem not_frobenius_comp_dvdAt_conj (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hA : ConjugatePlaceDvdReversal) (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ)
    (I : Finset ℕ) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) (ha : a ∈ J) (ha' : a + 2 ∈ J) (hW : C.WdP κ a I)
    (hr : 2 ≤ Rank.r) (Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 (C.y a).Y Y') :
    ¬ L.DividesAtPlace (L.c w) (Hom.comp τ.F (C.y a).f) (L.l • (C.y (a + 2)).f) := by
  intro H
  have q2 := chain_hasQuasiInverse K C (a + 2) ha'
  have e2 : L.l • (C.y (a + 2)).f = Hom.comp (L.mul (C.y (a + 2)).Y 1) (C.y (a + 2)).f := by
    unfold SplitPlaceIdempotents.mul; rw [pow_one, UnitaryShimuraModels.LevelGroupActionPolarization.comp_nsmul_left, Hom.id_comp]
  have q2' : IsLinearQuasiInvertible (L.l • (C.y (a + 2)).f) := e2 ▸ OrderActionQuasiInverse.q_comp q2 (IsogenyDegreeFrobenius.q_mul L (C.y (a + 2)).Y 1)
  have : Finite {x // L.KernelAtPlace (L.c w) (L.l • (C.y (a + 2)).f) κ x} := ModuliPoints.OrdinarityUnderIsogeny.finite_kernelAt_points L K q2' (L.c w)
  have hP := card_P K C a ha'
  have hle := card_P_le K rk hl C a ha ha' hR Y' τ H
  have hch := chain_bd K hA C a I ht hR hW
  have : Finite (kernelPointGroup L (L.c w) (C.y a).f) := finite_kernelPointGroup_conj K C a ha
  have hpos : 0 < Nat.card (kernelPointGroup L (L.c w) (C.y a).f) := Nat.card_pos
  have h1 : L.l ^ (Rank.r - 1) * Nat.card (kernelPointGroup L (L.c w) (C.y a).f) ≤
      L.l ^ (Rank.r - 2) * Nat.card (kernelPointGroup L (L.c w) (C.y a).f) := by
    rw [mul_comm (L.l ^ (Rank.r - 2))]; exact hch.trans (hP ▸ hle)
  have h2 := Nat.le_of_mul_le_mul_right h1 hpos
  have h3 : L.l ^ (Rank.r - 2) < L.l ^ (Rank.r - 1) := Nat.pow_lt_pow_right L.prime.one_lt (by omega)
  omega

end UnitaryVanishing.ChainConjugatePlaceBound
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing.BlockConjugatePlaceBound
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ}
theorem kill_gen (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (w : W) (Y' Z' Y : AbelianSchemeWithAction O κ g) (ρ' : Hom Y'.X Z'.X) (hρ' : IsLinearQuasiInvertible ρ')
    (n : ℕ) (hdg : L.HasKernelDegreeAtPlace w ρ' n) (V : Hom Y'.X Y.X) (hV : IsOrderLinearHom Y'.i Y.i V) (d : Y'.X.Lie) (b : Fin n → d.V)
    (hb : LinearIndependent κ b) (h1 : ∀ i, b i ∈ L.TangentKernelAt w Y' d ρ') (h2 : ∀ i, b i ∈ L.TangentKernelAt w Y' d V) :
    L.DividesAtPlace w ρ' V := by
  have hdv := K.dv O W L g κ
  have hG : (L.KernelAtPlace w ρ').IsGrp := IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp (L := L) Y' w ρ'
  have hS1G : ((L.KernelAtPlace w ρ').ker V).IsGrp := IwahoriModel.FrobeniusKernelOrder.ker_grp hG V
  obtain ⟨n', hn', hOrd'⟩ := (K.fs κ g Y'.X d (L.KernelAtPlace w ρ') (L.l ^ n) hdg).1 g Y.X V
  obtain ⟨X₁, ⟨τ₁⟩⟩ := (K.tw O W L g κ hl).1 1 Y'
  have hT1 := ((K.dz O W L g κ hl w Y' X₁ τ₁ d).2.1 Z' ρ' hρ'.1).1
  have hT2 := ((K.dz O W L g κ hl w Y' X₁ τ₁ d).2.1 Y V hV).1
  have htan : ∀ i, TanIn d ((L.KernelAtPlace w ρ').ker V) (b i) := fun i h => ⟨(hT1 _).1 (h1 i) h, ((hT2 _).1 (h2 i) h).1⟩
  have hlow := IwahoriModel.ModuliPoints.tangent_lower_bound_holds κ L.l g n' n Y'.X d _ b L.prime hl hS1G hOrd' hb htan
  have hn : n' = L.l ^ n := le_antisymm hn' hlow
  subst hn
  obtain ⟨ψ, N, hNpos, hψ⟩ := hρ'.2
  have hkill : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : Y'.X.P T), (L.KernelAtPlace w ρ').ker V T x →
      N • x = 0 ∧ ∀ b, (L.KernelAtPlace w ρ').ker V T (orderActionOnPoints Y'.i b x) := by
    intro T _ _ x hx
    refine ⟨?_, fun b => ⟨⟨?_, IwahoriModel.EtaleTwistKernel.primaryAt_action (L := L) hx.1.2 b⟩, ?_⟩⟩
    · have := congrArg (fun φ => Hom.app φ _ x) hψ
      simp only [Hom.comp_app, hx.1.1, map_zero, Hom.app_nsmul, Hom.app_id] at this
      exact this.symm
    · rw [IwahoriModel.KernelSplittingProjector.app_act hρ'.1 b x, hx.1.1]; simp [orderActionOnPoints]
    · rw [IwahoriModel.KernelSplittingProjector.app_act hV b x, hx.2]; simp [orderActionOnPoints]
  obtain ⟨Y₁, π, π', hπl, hπ', hker⟩ := K.qt O g κ Y' ((L.KernelAtPlace w ρ').ker V) (L.l ^ n) N hS1G hOrd' hNpos hkill
  have hπQ : IsLinearQuasiInvertible π := ⟨hπl, π', N, hNpos, hπ'⟩
  have hKW : L.KernelAtPlace w π = (L.KernelAtPlace w ρ').ker V := by
    funext T i1 i2 x
    exact propext ⟨fun h => (hker T x).1 h.1, fun h => ⟨(hker T x).2 h, h.1.2⟩⟩
  have hπdg : L.HasKernelDegreeAtPlace w π n := by
    unfold SplitPlaceIdempotents.HasKernelDegreeAtPlace; rw [hKW]; exact hOrd'
  have hDv : L.DividesAtPlace w π ρ' :=
    (hdv.2.2.2.2.2 w Y' Y₁ Z' π ρ' hπQ hρ'.1).1.2 fun T _ _ x hx => ⟨((hker T x).1 hx.1).1.1, hx.2⟩
  have hDv' := ((K.dg O W L g κ w Y' Y₁ Z' π hπQ).2.2.2.1 ρ' n n hρ' hπdg hdg hDv).2 rfl
  have hle := IwahoriModel.OrderActionQuasiInverse.kernelAt_le_of_dividesAt L hπl hDv'
  exact (hdv.2.2.2.2.2 w Y' Z' Y ρ' V hρ' hV).1.2 fun T _ _ x hx =>
    have h := hle T x hx
    ⟨((hker T x).1 h.1).2, h.2⟩
variable {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}
theorem frobenius_comp_not_dvdAt_conj_block (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (nc : IwahoriModel.NilCalc) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal) (hT : StepTypeClassification)
    (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (I : Finset ℕ) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) (ha : a ∈ J)
    (ha' : a + 2 ∈ J) (hW : C.WdP κ a I) (hr : 2 ≤ Rank.r) (Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 (C.y a).Y Y') :
    ¬ L.DividesAtPlace (L.c w) (Hom.comp τ.F (C.y a).f) (L.l • (C.y (a + 2)).f) :=
  ChainConjugatePlaceBound.not_frobenius_comp_dvdAt_conj K rk hA hl C a I ht hR ha ha' hW hr Y' τ
theorem block_le (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (nc : IwahoriModel.NilCalc) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal) (hT : StepTypeClassification)
    (hl : (L.l : κ) = 0) (C : IsogenyChainAtPlace L w t X c J) (a : ℕ) (b : O) (ρ : Hom (C.y a).Y.X (C.y (a + 2)).Y.X)
    (d : (C.y a).Y.X.Lie) (I : Finset ℕ) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) (ha : a ∈ J) (ha' : a + 2 ∈ J)
    (hb : L.IsUnitAtPlace w b) (hc : Hom.comp (C.y (a + 2)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) (hW : C.WdP κ a I) :
    Module.finrank κ (L.TangentKernelAt w (C.y a).Y d ρ) ≤ 1 := by
  have hdv := K.dv O W L g κ
  obtain ⟨hρ, hdg, -⟩ := StepDegreeTangentBound.chain_step_isogeny_degree K C b ρ ha ha' hb hc
  have hdg2 : L.HasKernelDegreeAtPlace w ρ 2 := by simpa using hdg
  obtain ⟨Y', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 1 (C.y a).Y
  have hQ : ∀ a ∈ J, IsLinearQuasiInvertible (C.y a).f := fun a ha =>
    ((K.atPlace₃ O W L g κ w X (C.y a).Y X c (C.y a).c c).2 1 _ (C.typ a ha).2.toAtW).1
  have hRa : L.HasHeightAndDimension (C.y a).Y := ((rk O W L g κ hl X).2 hR).1 _ _ (hQ a ha)
  have hLie : Module.finrank κ (L.LieAlgebraPart w (C.y a).Y d) = Rank.r :=
    ((rk O W L g κ hl (C.y a).Y).1 d (fun u => (hRa u).1)).2 hRa w
  have hsub : L.TangentKernelAt w (C.y a).Y d ρ ≤ L.LieAlgebraPart w (C.y a).Y d := inf_le_left
  rcases Nat.lt_or_ge Rank.r 2 with hr | hr
  · have := Submodule.finrank_mono hsub
    omega
  · by_contra hcon
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := κ) (M := L.TangentKernelAt w (C.y a).Y d ρ) (n := 2)
      (not_le.1 hcon)
    have hDz := K.dz O W L g κ hl w (C.y a).Y Y' τ d
    have hFl : IsOrderLinearHom (C.y a).Y.i Y'.i τ.F := ((K.tw O W L g κ hl).2.2 1 _ Y' τ).1.1
    have hTF : L.TangentKernelAt w (C.y a).Y d τ.F = L.LieAlgebraPart w (C.y a).Y d :=
      (hDz.2.1 Y' τ.F hFl).2.1 (IwahoriModel.OrderActionQuasiInverse.dividesAt_refl L w τ.F)
    have hD := kill_gen K hl w (C.y a).Y (C.y (a + 2)).Y Y' ρ hρ 2 hdg2 τ.F hFl d (fun i => (f i : d.V))
      (hf.map' _ (Submodule.ker_subtype _)) (fun i => (f i).2) (fun i => hTF ▸ hsub (f i).2)
    have hP := IwahoriModel.OrderActionQuasiInverse.dividesAt_comp_right L (hQ a ha).1 hD
    rw [← hc] at hP
    have hstep : L.DividesAtPlace w (C.y (a + 2)).f (Hom.comp (C.y (a + 2)).f (End.h (X.i b))) :=
      ⟨1, End.h ((C.y (a + 2)).Y.i b), (hdv.1 w).1, by rw [IwahoriModel.OrderActionQuasiInverse.act_one, Hom.comp_id, (hQ (a + 2) ha').1 b]⟩
    have hP' := IwahoriModel.OrderActionQuasiInverse.dividesAt_trans L hstep hP
    have hAt : ∀ a ∈ J, L.AtW w 1 c (C.y a).c (C.y a).f := fun a ha => (C.typ a ha).2.toAtW
    have hAd := (hA O W L g κ w t X c (C.y a) (C.y (a + 2)) ht C.pol (hAt a ha) (hAt (a + 2) ha')).2 hl Y' τ
    exact frobenius_comp_not_dvdAt_conj_block K rk nc hF hA hT hl C a I ht hR ha ha' hW hr Y' τ (hAd.1 hP')
end UnitaryVanishing.BlockConjugatePlaceBound
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
theorem stepCorankLeOne_of_frames (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (nc : IwahoriModel.NilCalc) (hF : FrCalc) (hA : ConjugatePlaceDvdReversal) (hT : StepTypeClassification) : StepCorankLeOne := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl E w t X c J C a a' b ρ F F' ht hR ha ha' hb hc hcase
  have hu : ∀ u, L.IsUnitAtPlace u (L.e u) := fun u => ((K.dv O W L g κ).1 u).2.1
  obtain ⟨hρ, hdg, -⟩ := StepDegreeTangentBound.chain_step_isogeny_degree K C b ρ ha ha' hb hc
  refine ⟨?_, fun h1 hM => ?_⟩
  · rw [TangentKernelRank.finrank_ker hl hu hF F F' w ρ hρ.1]
    rcases hcase with h1 | ⟨I, hI, h2⟩
    · subst h1
      exact StepDegreeTangentBound.tan_le K hl w _ _ F.d ρ hρ.1 _ hdg (by omega)
    · subst h2
      exact BlockConjugatePlaceBound.block_le K rk nc hF hA hT hl C a b ρ F.d I ht hR ha ha' hb hc hI
  · subst h1
    intro Y' τ Z' τ' ρ' G G' x hm hx1 hx2
    exact MultiplicativeStepInjective.mult_inj K hF hA hl E C a b ρ F ht ha ha' hb hc hM Y' τ Z' τ' ρ' G G' x hm hx1 hx2
end UnitaryVanishing
end
end
