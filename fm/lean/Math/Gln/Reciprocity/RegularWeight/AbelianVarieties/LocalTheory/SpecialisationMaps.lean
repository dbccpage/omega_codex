import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace ReductionSubspaceTransport
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord)
open _root_.UnitaryShimuraModels.AbS DegreeOnePlaceValuation AdaptedIntegralMatrices DiagonalLatticeDivisibility TorsionPointCardinality
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem localGL_val_mul_inv_val (δ : LocalGL₃ u) : δ.val * δ⁻¹.val = 1 := δ.mul_inv
theorem gl_im (δ : LocalGL₃ u) : δ⁻¹.val * δ.val = 1 := δ.inv_mul

theorem perp_comap {M M' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} (h : M * M' = 1) (C : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)) :
    perp (C.comap M.mulVecLin) = (perp C).comap M'ᵀ.mulVecLin := by
  have h2 : M' * M = 1 := mul_eq_one_comm.1 h
  ext y
  constructor
  · intro hy c hc
    have e := hy (M' *ᵥ c) (by
      show M *ᵥ (M' *ᵥ c) ∈ C
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]; exact hc)
    rw [dot_mulVec] at e
    exact e
  · intro hy z hz
    have e := hy (M *ᵥ z) hz
    have e2 : y ⬝ᵥ z = y ⬝ᵥ (M' *ᵥ (M *ᵥ z)) := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [e2, dot_mulVec]
    exact e

theorem perp_anti {U U' : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} (h : U ≤ U') : perp U' ≤ perp U :=
  fun _ hy z hz => hy z (h hz)

variable {l : ℕ}

theorem pow_inv_smul (hd : DegOne u l) (r : ℕ) (z : VLf u) : (l ^ r : ℕ) • (((l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ • z) = z := by
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (l_ne hd)) _

theorem conn_comap {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (hd : DegOne u l) (s : VLf u →+ A) (s' : VLf u →+ A')
    (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) (f : A →+ A') {r q : ℕ} (h : ∀ y, f (s (M *ᵥ y)) = l ^ r • s' y)
    (hk : ∀ x, f x = 0 → l ^ q • x = 0) : conn s' = (conn s).comap M.mulVecLin := by
  ext y
  constructor
  · intro hy a
    have h1 : f (s (M *ᵥ ((((l : DefiniteUnitaryGroup.Ew E u) ^ q)⁻¹ * a) • y))) = 0 := by
      rw [h, show s' ((((l : DefiniteUnitaryGroup.Ew E u) ^ q)⁻¹ * a) • y) = 0 from hy _, smul_zero]
    have h2 := hk _ h1
    rw [← map_nsmul, Matrix.mulVec_smul, mul_smul, pow_inv_smul hd] at h2
    exact h2
  · intro hy a
    have hy' : ∀ b : DefiniteUnitaryGroup.Ew E u, s (b • (M *ᵥ y)) = 0 := hy
    have h1 : l ^ r • s' ((((l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ * a) • y) = 0 := by
      rw [← h, Matrix.mulVec_smul, hy', map_zero]
    rw [← map_nsmul, mul_smul, pow_inv_smul hd] at h1
    exact h1

variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem exists_ker_eq_smul_add_integral (hd : DegOne u L.l) {w : W} {X : AbelianSchemeWithAction O κ g} {s : VLf u →+ X.X.P κ} (h : IsPrimaryPointsMarking L w X s) (y : VLf u)
    (hy : s y = 0) : ∃ y', s y' = 0 ∧ ∃ z, IsIntegralLocalVector z ∧ y = L.l • y' + z := by
  have e := pow_inv_smul hd 1 y
  have hx : L.l ^ 1 • s (((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • y) = 0 := by rw [← map_nsmul, e, hy]
  obtain ⟨y₂, h2, h3⟩ := h.surj 1 _ (h.pr _) hx
  refine ⟨((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • y - y₂, by rw [map_sub, h3, sub_self], L.l ^ 1 • y₂, h2, ?_⟩
  simp only [pow_one] at e ⊢
  rw [smul_sub, e, sub_add_cancel]

theorem marking_eq_zero_iff_connected_add_integral (hd : DegOne u L.l) {w : W} {X : AbelianSchemeWithAction O κ g} {s : VLf u →+ X.X.P κ} (h : IsPrimaryPointsMarking L w X s) (y : VLf u) :
    s y = 0 ↔ ∃ a ∈ conn s, IsIntegralLocalVector (y - a) :=
  ker_eq hd L.prime s h.int (exists_ker_eq_smul_add_integral L hd h) y

theorem torsion_card_kernelAt_mul_eq_pow_card_compl (hd : DegOne u L.l) {w : W} {X : AbelianSchemeWithAction O κ g} {s : VLf u →+ X.X.P κ} (h : IsPrimaryPointsMarking L w X s)
    {B B' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin (2 * Rank.r))} (ha : Adapted (conn s) B B' I) :
    Nat.card {x : X.X.P κ // L.KernelAtPlace w (L.mul X 1) κ x} = L.l ^ Iᶜ.card :=
  tor_card hd L.prime ha h.int (marking_eq_zero_iff_connected_add_integral L hd h)
    (fun y hy => ⟨by rw [Hom.app_nsmul_id, ← map_nsmul, h.int _ hy], h.pr y⟩)
    (fun x hx => h.surj 1 x hx.2 (by rw [← Hom.app_nsmul_id]; exact hx.1))

theorem rho_rel (hd : DegOne u L.l) {X Y : AbelianSchemeWithAction O κ g} {s : VLf u →+ X.X.P κ} {s' : VLf u →+ Y.X.P κ}
    {M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {φ : Hom X.X Y.X} {ρ : Hom Y.X X.X} {r : ℕ} {b : O}
    (h : ∀ y, Hom.app φ _ (s (M *ᵥ y)) = L.l ^ r • s' y)
    (e : Hom.comp (L.mul X r) (End.h (X.i b)) = Hom.comp ρ φ) (y : VLf u) :
    Hom.app ρ _ (s' y) = orderActionOnPoints X.i b (s (M *ᵥ y)) := by
  have e1 := pow_inv_smul hd r y
  have h1 : s' y = L.l ^ r • s' (((L.l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ • y) := by rw [← map_nsmul, e1]
  rw [h1, ← h, ← Hom.comp_app, ← e, Hom.comp_app, Hom.app_nsmul_id]
  show L.l ^ r • orderActionOnPoints X.i b _ = _
  simp only [orderActionOnPoints]
  rw [← map_nsmul, ← map_nsmul, ← Matrix.mulVec_smul, e1]

variable {w : W} {t : ℕ} {L}

theorem act_sub (lat : LatticesOfHeckeType) (hd : DegOne u L.l) (S : ReductionSystem κ g L w u t) (p : S.P) (δ : LocalGL₃ u) :
    S.W₁ (S.act p δ) = (S.W₁ p).comap δ.val.mulVecLin ∧ S.W₂ (S.act p δ) = (S.W₂ p).comap δ.val.mulVecLin := by
  obtain ⟨r, hr⟩ := (lat E u L.l hd).1 δ
  obtain ⟨φ, hR⟩ := S.isog p δ r (hr r le_rfl)
  obtain ⟨ψ, hψ⟩ := hR.atPlace₃.qi
  have hk : ∀ x : (S.ob p).X.P κ, Hom.app φ (spm (algebraMap κ κ)) x = 0 → L.l ^ (2 * r) • x = 0 := fun x hx => by
    have := congrArg (fun q => Hom.app q (spm (algebraMap κ κ)) x) hψ
    simp only [Hom.comp_app, hx, map_zero, SplitPlaceIdempotents.mul, Hom.app_nsmul_id] at this
    exact this.symm
  have c1 := conn_comap hd (S.s₁ p) (S.s₁ (S.act p δ)) δ.val (Hom.app φ (spm (algebraMap κ κ))) hR.h₁ hk
  have c2 := conn_comap hd (S.s₂ p) (S.s₂ (S.act p δ)) (δ⁻¹.val)ᵀ (Hom.app φ (spm (algebraMap κ κ))) hR.h₂ hk
  have e : (δ⁻¹.val)ᵀ * δ.valᵀ = 1 := by rw [← Matrix.transpose_mul, localGL_val_mul_inv_val, Matrix.transpose_one]
  refine ⟨?_, c1⟩
  show perp (conn (S.s₂ (S.act p δ))) = (perp (conn (S.s₂ p))).comap δ.val.mulVecLin
  rw [c2, perp_comap e, Matrix.transpose_transpose]

variable {U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} {B B' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin (2 * Rank.r))}

theorem gl_comap (hd : DegOne u l) (h : Adapted U B B' I) (n : ℕ) : U.comap (glDiag hd h.m1 I n).val.mulVecLin = U := by
  ext y
  rw [Submodule.mem_comap, h.mem, h.mem]
  refine forall₂_congr fun i hi => ?_
  rw [Matrix.mulVecLin_apply, gl_apply hd h I n y i]
  simp only [primePowerDiagonal, hi, if_false, mul_eq_zero]
  simp [pow_ne_zero _ (l_ne hd), l_ne hd]

theorem gl_tr (hd : DegOne u l) (h : Adapted U B B' I) (n : ℕ) {y : VLf u} (hy : y ∈ perp U) :
    ((glDiag hd h.m1 I n)⁻¹.val)ᵀ *ᵥ y = ((l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • y := by
  have hne : (l : DefiniteUnitaryGroup.Ew E u) ^ n ≠ 0 := pow_ne_zero _ (l_ne hd)
  have hT : (glDiag hd h.m1 I n).valᵀ *ᵥ y = ((l : DefiniteUnitaryGroup.Ew E u) ^ n) • y := by
    have h1 : Matrix.diagonal (primePowerDiagonal (u := u) l I n) *ᵥ (Bᵀ *ᵥ y) = ((l : DefiniteUnitaryGroup.Ew E u) ^ n) • (Bᵀ *ᵥ y) := by
      funext i
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ I
      · rw [(h.perp.mem y).1 hy i (by simpa using hi)]; simp
      · simp [primePowerDiagonal, hi]
    rw [gl_val, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h.m1,
      Matrix.transpose_one, Matrix.one_mulVec]
  rw [eq_inv_smul_iff₀ hne, ← Matrix.mulVec_smul, ← hT, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, localGL_val_mul_inv_val,
    Matrix.transpose_one, Matrix.one_mulVec]

end ReductionSubspaceTransport
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace ReductionSubspaceInclusion
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord)
open _root_.UnitaryShimuraModels.AbS DegreeOnePlaceValuation AdaptedIntegralMatrices DiagonalLatticeDivisibility TorsionPointCardinality ReductionSubspaceTransport PlacesAboveResidueChar OrderActionQuasiInverse IsogenyDegreeFrobenius
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {w : W} {t : ℕ}

theorem int_vc {l n : ℕ} (hd : DegOne u l) {U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} {B B' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)}
    {I : Finset (Fin (2 * Rank.r))} (h : Adapted U B B' I) (a : (Iᶜ : Finset (Fin (2 * Rank.r))) → Fin (l ^ n)) :
    IsIntegralLocalVector ((glDiag hd h.m1 I n).val *ᵥ (B *ᵥ primePowerFractionVector l n I a)) := by
  rw [← mulVec_cancel h ((glDiag hd h.m1 I n).val *ᵥ (B *ᵥ primePowerFractionVector l n I a))]
  refine int_mulVec h.ib fun i => ?_
  rw [gl_apply hd h I n, mulVec_cancel' h]
  by_cases hi : i ∈ I
  · rw [vc_not a (by simpa using hi)]; simp
  · have hI : i ∈ Iᶜ := by simpa using hi
    have hl0 : (l : DefiniteUnitaryGroup.Ew E u) ^ n ≠ 0 := pow_ne_zero _ (l_ne hd)
    rw [vc_mem a hI, mul_comm]
    simp only [primePowerDiagonal, hi, if_false]
    rw [div_mul_cancel₀ _ hl0]
    exact v_le_one_nat _

theorem key_perp (K : LocalIsogenyCalculus) (lat : LatticesOfHeckeType) (rkc : RkCalc) (hl : (L.l : κ) = 0) (hd : DegOne u L.l)
    (S : ReductionSystem κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) {B B' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin (2 * Rank.r))}
    (h : Adapted (S.W₂ p) B B' I) (n : ℕ) {y : VLf u} (hy : y ∈ perp (S.W₂ p)) (hi : IsIntegralLocalVector y) :
    S.s₂ p (((L.l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • y) = 0 := by
  obtain ⟨φ, hR⟩ := S.isog p (glDiag hd h.m1 I n) n (hasBoundedDenominators_glDiag hd h I n)
  obtain ⟨b, ρ, hb, e⟩ := hR.dv (gl_int hd h I n)
  have hφ : IsLinearQuasiInvertible φ := IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace hR.atPlace₃
  have hρ : IsLinearQuasiInvertible ρ := q_cancel hφ (by rw [← e]; exact q_comp (q_act _ (ne_zero_of_unitAt L w hb)) (q_mul L _ n))
  have rel₁ := rho_rel L hd hR.h₁ e
  have hc4 : Iᶜ.card ≤ 2 * Rank.r := by simpa using Finset.card_le_univ Iᶜ
  have hle : n * Iᶜ.card ≤ 2 * Rank.r * n := by rw [mul_comm]; exact Nat.mul_le_mul_right n hc4
  have hval : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * n) * (glDiag hd h.m1 I n)⁻¹.val.det) =
      WithZero.exp (-((2 * Rank.r * n - n * Iᶜ.card : ℕ) : ℤ)) := by
    rw [gl_inv_det hd h I n, ← pow_sub₀ _ (l_ne hd) hle, v_pow_l hd]
  have hdg := (hR.dg _ hval).1
  obtain ⟨d₀, hd₀⟩ := exists_degreeAt₂ L K w ρ hρ
  obtain ⟨X₃, ⟨τ₃⟩⟩ := (K.tw O W L g κ hl).1 n (S.ob p)
  have hm := (((rkc O W L g κ hl (S.ob p)).2 (S.rk p)).2.2 w n X₃ τ₃).2.2
  have hsq := degreeAt_add_eq_of_square L K w hφ hρ (q_act _ (ne_zero_of_unitAt L w hb)) (q_mul L _ n) e.symm hdg hd₀
    (IsogenyDegreeAtPlace.degreeAt_zero_of_unitAt L w _ hb) hm
  have hd₁ : d₀ = n * Iᶜ.card := by omega
  subst hd₁
  have hW : S.W₂ (S.act p (glDiag hd h.m1 I n)) = S.W₂ p := by
    rw [(act_sub lat hd S p _).2]; exact gl_comap hd h n
  have h' : Adapted (conn (S.s₁ (S.act p (glDiag hd h.m1 I n)))) B B' I := by
    have := h
    rw [← hW] at this
    exact this
  obtain ⟨dd⟩ := (UnitaryShimuraModels.lieEx_holds κ g (S.ob (S.act p (glDiag hd h.m1 I n))).X).1
  have fin := (K.fs κ g _ dd (L.KernelAtPlace w ρ) _ hd₀).2.1
  let f : ((Iᶜ : Finset (Fin (2 * Rank.r))) → Fin (L.l ^ n)) → {x // L.KernelAtPlace w ρ κ x} := fun a =>
    ⟨S.s₁ _ (B *ᵥ primePowerFractionVector L.l n I a), by
      refine ⟨?_, (S.sp₁ _).pr _⟩
      rw [rel₁, (S.sp₁ p).int _ (int_vc hd h a)]
      exact map_zero _⟩
  have hf : Function.Injective f := fun a b e =>
    cnt_inj hd L.prime h' (marking_eq_zero_iff_connected_add_integral L hd (S.sp₁ _)) n (congrArg Subtype.val e)
  have hcard : L.l ^ (n * Iᶜ.card) ≤ Nat.card {x // L.KernelAtPlace w ρ κ x} := by
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_eq_fintype_card (α := _ → _), Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul] at this
  have hkill : ∀ x, L.KernelAtPlace w ρ κ x → L.l ^ n • x = 0 := fun x hx => by
    obtain ⟨N, hN, -⟩ := id hx.2
    obtain ⟨y', -, rfl⟩ := (S.sp₁ _).surj N x hx.2 hN
    have h0 := hx.1
    rw [rel₁] at h0
    have h1 := EtaleTwistKernel.eq_zero_of_unitAt_of_primaryAt L hb ((S.sp₁ p).pr _) h0
    rw [← hR.h₁, h1, map_zero]
  have hy₁ : ((L.l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • y ∈ perp (S.W₂ p) := (perp _).smul_mem _ hy
  have e₁ := gl_tr hd h n hy₁
  have hφ0 : Hom.app φ _ (S.s₂ p (((L.l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • (((L.l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • y))) = 0 := by
    rw [← e₁, hR.h₂, ← map_nsmul, pow_inv_smul hd n y]
    exact (S.sp₂ _).int y hi
  have := EtaleTwistKernel.pow_smul_eq_zero_of_mem_ker_conj_place L K hl ht (S.pol p) hR.atPlace₃ hb e hd₀ hcard hkill ((S.sp₂ p).pr _) hφ0
  rw [← map_nsmul, pow_inv_smul hd n] at this
  exact this
theorem inv_pow_smul {l : ℕ} (hd : DegOne u l) (r : ℕ) (z : VLf u) : ((l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ • ((l ^ r : ℕ) • z) = z := by
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast
  exact inv_mul_cancel_left₀ (pow_ne_zero _ (l_ne hd)) _

theorem w_le (K : LocalIsogenyCalculus) (lat : LatticesOfHeckeType) (rkc : RkCalc) (hl : (L.l : κ) = 0) (hd : DegOne u L.l)
    (S : ReductionSystem κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) : S.W₁ p ≤ S.W₂ p := by
  obtain ⟨B, B', I, h⟩ := exists_adapted (S.W₂ p)
  have h1 : perp (S.W₂ p) ≤ conn (S.s₂ p) := fun y hy a => by
    obtain ⟨N, hN⟩ := clear hd (a • y)
    have hm : (L.l ^ N : ℕ) • (a • y) ∈ perp (S.W₂ p) := nsmul_mem ((perp _).smul_mem _ hy) _
    have := key_perp K lat rkc hl hd S ht p h N hm hN
    rwa [inv_pow_smul hd] at this
  have h2 := perp_anti h1
  rwa [perp_perp] at h2

theorem ord_two (K : LocalIsogenyCalculus) (rkc : RkCalc) (nil : NilCalc) (hl : (L.l : κ) = 0) (hd : DegOne u L.l)
    (S : ReductionSystem κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) (ho : L.IsOrdinaryAtPlace₂ w (S.ob p)) :
    Rank.r ≤ Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) := by
  obtain ⟨B, B', I, h⟩ := exists_adapted (S.W₁ p)
  rw [h.finrank]
  obtain ⟨φ, hR⟩ := S.isog p (glDiag hd h.m1 Iᶜ 1)⁻¹ 1 (hasBoundedDenominators_inv (hasBoundedDenominators_glDiag hd h Iᶜ 1))
  have hGi : ((glDiag hd h.m1 Iᶜ 1)⁻¹)⁻¹ = glDiag hd h.m1 Iᶜ 1 := inv_inv _
  obtain ⟨b, ρ, hb, e⟩ := hR.divisorCondition (by rw [hGi]; exact gl_int hd h Iᶜ 1)
  have hval : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * 1) * ((glDiag hd h.m1 Iᶜ 1)⁻¹)⁻¹.val.det) =
      WithZero.exp (-((2 * Rank.r * 1 + I.card : ℕ) : ℤ)) := by
    rw [hGi, gl_det hd h Iᶜ 1, compl_compl, one_mul, ← pow_add, v_pow_l hd]
  refine KernelTangentVectors.two_le L K hl rkc nil ht (S.pol p) (S.pol _) (S.rk p) (S.rk _) hR.atPlace₃ hb e (hR.dg _ hval).1 ?_ ho
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (S.sp₂ _).surj 1 x hx.2 (by rw [← Hom.app_nsmul_id]; exact hx.1)
  rw [rho_rel L hd hR.h₂ e]
  suffices hs : S.s₂ p ((((glDiag hd h.m1 Iᶜ 1)⁻¹)⁻¹.val)ᵀ *ᵥ y) = 0 by rw [hs]; exact map_zero _
  rw [hGi]
  let v : VLf u := Bᵀ *ᵥ y
  let w₁ : VLf u := fun i => if i ∈ I then primePowerDiagonal L.l Iᶜ 1 i * v i else 0
  let w₂ : VLf u := fun i => if i ∈ I then 0 else primePowerDiagonal L.l Iᶜ 1 i * v i
  have hw : Matrix.diagonal (primePowerDiagonal (u := u) L.l Iᶜ 1) *ᵥ v = w₁ + w₂ := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ I <;> simp [w₁, w₂, hi]
  have hG : (glDiag hd h.m1 Iᶜ 1).valᵀ *ᵥ y = B'ᵀ *ᵥ w₁ + B'ᵀ *ᵥ w₂ := by
    rw [gl_val, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_add]
  have h1 : IsIntegralLocalVector (B'ᵀ *ᵥ w₁) := int_mulVec h.perp.ib fun i => by
    by_cases hi : i ∈ I
    · have hi' : i ∉ Iᶜ := by simpa using hi
      have e₂ : w₁ i = (Bᵀ *ᵥ ((L.l ^ 1 : ℕ) • y)) i := by
        rw [Matrix.mulVec_smul, Pi.smul_apply, nsmul_eq_mul]
        simp [w₁, hi, primePowerDiagonal, v]
      rw [e₂]
      exact int_mulVec h.perp.ib' hy i
    · simp [w₁, hi]
  have h2 : B'ᵀ *ᵥ w₂ ∈ conn (S.s₂ p) := by
    have e₂ : perp (S.W₁ p) = conn (S.s₂ p) := perp_perp _
    rw [← e₂, h.perp.mem]
    intro i hi
    rw [mulVec_cancel' h.perp]
    have hi' : i ∈ I := by simpa using hi
    simp [w₂, hi']
  rw [hG, map_add, (S.sp₂ p).int _ h1, zero_add]
  simpa using h2 1
end ReductionSubspaceInclusion
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace DualReductionSystem
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord)
open _root_.UnitaryShimuraModels.AbS DegreeOnePlaceValuation AdaptedIntegralMatrices DiagonalLatticeDivisibility TorsionPointCardinality ReductionSubspaceTransport ReductionSubspaceInclusion
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

def inverseTranspose₈ (δ : LocalGL₃ u) : LocalGL₃ u where
  val := (δ⁻¹.val)ᵀ
  inv := δ.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, localGL_val_mul_inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, gl_im, Matrix.transpose_one]

theorem inverseTranspose_one : inverseTranspose₈ (1 : LocalGL₃ u) = 1 := Units.ext (by simp [inverseTranspose₈])

theorem inverseTranspose_mul (a b : LocalGL₃ u) : inverseTranspose₈ (a * b) = inverseTranspose₈ a * inverseTranspose₈ b := Units.ext (by
  show (((a * b)⁻¹).val)ᵀ = (a⁻¹.val)ᵀ * (b⁻¹.val)ᵀ
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

theorem int_det {A : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} (hA : IsIntegralLocalMatrix A) : Valued.v A.det ≤ 1 := by
  let A' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (u.adicCompletionIntegers E) := fun i j => ⟨A i j, hA i j⟩
  have e : A = (u.adicCompletionIntegers E).subtype.mapMatrix A' := by ext i j; rfl
  rw [e, ← RingHom.map_det]
  exact v_coe _

theorem degree_dual_place_complementary {l r a : ℕ} (hd : DegOne u l) {δ : LocalGL₃ u} (hB : HasBoundedDenominators l r δ)
    (ha : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ⁻¹.val.det) = WithZero.exp (-(a : ℤ))) :
    a ≤ 4 * Rank.r * r ∧ Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ.val.det) = WithZero.exp (-((4 * Rank.r * r - a : ℕ) : ℤ)) := by
  have hdet : δ⁻¹.val.det * δ.val.det = 1 := by rw [← Matrix.det_mul, gl_im, Matrix.det_one]
  have hp : ((l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ⁻¹.val.det) * ((l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ.val.det) =
      (l : DefiniteUnitaryGroup.Ew E u) ^ (4 * Rank.r * r) := by
    rw [mul_mul_mul_comm, hdet, mul_one, ← pow_add]; congr 1; ring
  have hv := congrArg Valued.v hp
  rw [map_mul, ha, v_pow_l hd] at hv
  have h1 : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ.val.det) ≤ 1 := by
    have e : (l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ.val.det = (((l : DefiniteUnitaryGroup.Ew E u) ^ r) • δ.val).det := by
      rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm r]
    rw [e]
    exact int_det fun i j => hB.1 i j
  have h0 : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ.val.det) ≠ 0 := fun h => by
    rw [h, mul_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have e2 := WithZero.exp_log h0
  rw [← e2, ← WithZero.exp_add, WithZero.exp_inj] at hv
  rw [← e2, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  have hle : a ≤ 4 * Rank.r * r := by
    push_cast at hv
    have e4 : ((4 * Rank.r : ℕ) : ℤ) * (r : ℤ) = 4 * (Rank.r : ℤ) * (r : ℤ) := by push_cast; ring
    omega
  refine ⟨hle, ?_⟩
  rw [← e2]
  congr 1
  push_cast [Nat.cast_sub hle] at hv ⊢
  omega

variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {w : W} {t : ℕ}

def symSys (hd : DegOne u L.l) (S : ReductionSystem κ g L w u t) : ReductionSystem κ g L (L.c w) u t where
  P := S.P
  act := fun p δ => S.act p (inverseTranspose₈ δ)
  act_one := fun p => by rw [inverseTranspose_one, S.act_one]
  act_mul := fun p a b => by rw [inverseTranspose_mul, S.act_mul]
  ob := S.ob
  c := S.c
  pol := S.pol
  rk := S.rk
  s₁ := S.s₂
  s₂ := S.s₁
  sp₁ := S.sp₂
  sp₂ := fun p => by rw [L.cc]; exact S.sp₁ p
  isog := fun p δ r hB => by
    obtain ⟨φ, h⟩ := S.isog p (inverseTranspose₈ δ) r ⟨fun i j => hB.2 j i, fun i j => hB.1 j i⟩
    refine ⟨φ, ⟨IsogenyAtPlaceCancellation.atPlace_conj h.atPlace₃, fun y => ?_, h.h₁, fun hi => h.divisorCondition fun i j => hi j i,
      fun hi => by rw [L.cc]; exact h.dv fun i j => hi j i, fun a ha => ?_⟩⟩
    · have := h.h₂ y
      have e : ((inverseTranspose₈ δ)⁻¹.val)ᵀ = δ.val := Matrix.transpose_transpose _
      rwa [e] at this
    · obtain ⟨hle, hv⟩ := degree_dual_place_complementary hd hB ha
      have e : ((inverseTranspose₈ δ)⁻¹.val).det = δ.val.det := Matrix.det_transpose _
      rw [← e] at hv
      have H := h.dg _ hv
      have H2 := H.2
      rw [Nat.sub_sub_self hle] at H2
      refine ⟨H2, ?_⟩
      rw [L.cc]
      exact H.1

end DualReductionSystem

open AdaptedIntegralMatrices ReductionSubspaceTransport ReductionSubspaceInclusion DualReductionSystem in
theorem reductionSystemSubspaces_of_localIsogenyCalculus (K : LocalIsogenyCalculus) (rkc : RkCalc) (nil : NilCalc) (lat : LatticesOfHeckeType) : ReductionSystemSubspaces := by
  intro O _ _ _ _ _ W _ L g κ _ _ E _ _ u w t S hl hd ht p
  obtain ⟨B, B', I, h⟩ := exists_adapted (S.W₂ p)
  obtain ⟨C, C', J, h'⟩ := exists_adapted (S.W₁ p)
  have c₁ := torsion_card_kernelAt_mul_eq_pow_card_compl L hd (S.sp₁ p) h
  have hp2 : perp (S.W₁ p) = conn (S.s₂ p) := perp_perp _
  have h'' : Adapted (conn (S.s₂ p)) C'ᵀ Cᵀ Jᶜ := hp2 ▸ h'.perp
  have c₂ := torsion_card_kernelAt_mul_eq_pow_card_compl L hd (S.sp₂ p) h''
  rw [compl_compl] at c₂
  have inj := Nat.pow_right_injective L.prime.two_le
  have n₁ : Iᶜ.card ≤ Rank.r := by
    obtain ⟨e, he, h3⟩ := (nil O W L g κ hl w (S.ob p) (S.rk p)).2.2.1
    rw [c₁] at h3
    rw [inj h3]; exact he
  have n₂ : J.card ≤ Rank.r := by
    obtain ⟨e, he, h3⟩ := (nil O W L g κ hl (L.c w) (S.ob p) (S.rk p)).2.2.1
    rw [c₂] at h3
    rw [inj h3]; exact he
  have f₁ := h.finrank
  have f₂ := h'.finrank
  have hI : I.card + Iᶜ.card = 2 * Rank.r := by simp
  have o₁ : L.IsOrdinaryAtPlace₂ w (S.ob p) ↔ Iᶜ.card = Rank.r := by
    unfold SplitPlaceIdempotents.IsOrdinaryAtPlace₂
    rw [c₁]
    exact ⟨fun e => inj e, fun e => by rw [e]⟩
  have o₂ : L.IsOrdinaryAtPlace₂ (L.c w) (S.ob p) ↔ J.card = Rank.r := by
    unfold SplitPlaceIdempotents.IsOrdinaryAtPlace₂
    rw [c₂]
    exact ⟨fun e => inj e, fun e => by rw [e]⟩
  have hA : L.IsOrdinaryAtPlace₂ w (S.ob p) → L.IsOrdinaryAtPlace₂ (L.c w) (S.ob p) := fun ho => by
    have := ord_two K rkc nil hl hd S ht p ho
    rw [f₂] at this
    exact o₂.2 (by omega)
  have hB : L.IsOrdinaryAtPlace₂ (L.c w) (S.ob p) → L.IsOrdinaryAtPlace₂ w (S.ob p) := fun ho => by
    have := ord_two K rkc nil hl hd (symSys hd S) ht p ho
    have e : Module.finrank (DefiniteUnitaryGroup.Ew E u) ((symSys hd S).W₁ p) = Iᶜ.card := h.perp.finrank
    rw [e] at this
    exact o₁.2 (by omega)
  have hle := w_le K lat rkc hl hd S ht p
  refine ⟨fun δ => act_sub lat hd S p δ, fun y => marking_eq_zero_iff_connected_add_integral L hd (S.sp₁ p) y, fun y => marking_eq_zero_iff_connected_add_integral L hd (S.sp₂ p) y,
    ⟨hA, hB⟩, fun ho => ?_, fun ho => ⟨hle, ?_, ?_⟩⟩
  · have a1 := o₁.1 ho
    have a2 := o₂.1 (hA ho)
    exact ⟨Submodule.eq_of_le_of_finrank_eq hle (by omega), by omega⟩
  · have a2 : J.card ≠ Rank.r := fun e => ho (hB (o₂.2 e))
    omega
  · have a1 : Iᶜ.card ≠ Rank.r := fun e => ho (o₁.2 e)
    omega

end IwahoriModel
end
end
