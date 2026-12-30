import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PrimeOrderDichotomy
import Gln.Reciprocity.RegularWeight.Valuations.Determinants.DeterminantValuation
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SpecialFibre
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.IsogenyTransport
import Gln.Reciprocity.RegularWeight.Lattices.Flags.FlagAdaptedLatticeBasis
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace EtalePointCountMonotone
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
def prS (L : SplitPlaceIdempotents O W) (X : AbelianSchemeWithAction O κ g) (w : W) : AddSubgroup (X.X.P κ) where
  carrier := {x | L.IsPrimaryPoint X w x}
  zero_mem' := IwahoriModel.PointsAtPlaceDichotomy.primaryAt_zero L X w
  add_mem' := fun {x y} hx hy => by
    have := IwahoriModel.PointsAtPlaceDichotomy.primaryAt_sub_schemePoint L hx (IwahoriModel.PointsAtPlaceDichotomy.primaryAt_sub_schemePoint L (IwahoriModel.PointsAtPlaceDichotomy.primaryAt_zero L X w) hy)
    rwa [zero_sub, sub_neg_eq_add] at this
  neg_mem' := fun {x} hx => by
    have := IwahoriModel.PointsAtPlaceDichotomy.primaryAt_sub_schemePoint L (IwahoriModel.PointsAtPlaceDichotomy.primaryAt_zero L X w) hx
    rwa [zero_sub] at this
theorem fix_pt {X : AbelianSchemeWithAction O κ g} {t : O} {x : X.X.P κ} (h : orderActionOnPoints X.i t x = 0) (m : ℕ) :
    orderActionOnPoints X.i ((1 - t) ^ m) x = x := by
  have h1 : orderActionOnPoints X.i (1 - t) x = x := by
    have := IwahoriModel.OrderActionQuasiInverse.pt_add X.i (1 - t) t x
    rwa [sub_add_cancel, IwahoriModel.OrderActionQuasiInverse.pt_one, h, add_zero, eq_comm] at this
  induction m with
  | zero => rw [pow_zero, IwahoriModel.OrderActionQuasiInverse.pt_one]
  | succ m ih => rw [pow_succ, IwahoriModel.OrderActionQuasiInverse.pt_mul, h1, ih]
theorem act_smul {X : AbelianSchemeWithAction O κ g} (b : O) (n : ℕ) (x : X.X.P κ) : orderActionOnPoints X.i b (n • x) = n • orderActionOnPoints X.i b x := by
  rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, map_nsmul, ← IsogenyPointLifting.orderActionOnPoints_eq_actHom]
theorem act_zero' {X : AbelianSchemeWithAction O κ g} (b : O) : orderActionOnPoints X.i b (0 : X.X.P κ) = 0 := by
  rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, map_zero]
theorem exists_primary_nsmul_eq (X : AbelianSchemeWithAction O κ g) (w : W) (x : X.X.P κ) (hx : L.IsPrimaryPoint X w x) : ∃ y ∈ prS L X w, L.l • y = x := by
  obtain ⟨z, hz⟩ := IwahoriModel.PointsAtPlaceDichotomy.pt_surj (L.mul X 1) (IwahoriModel.OrderActionQuasiInverse.quasiInvertible_nsmul_id (pow_pos L.prime.pos 1)) x
  rw [IwahoriModel.PointsAtPlaceDichotomy.nsmul_id_apply_point, pow_one] at hz
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨d, hd⟩ := IwahoriModel.PlacesAboveResidueChar.idem_dvd L w
  have hs : L.e w * (∑ j ∈ Finset.range n, (1 - L.e w) ^ j) = 1 - (1 - L.e w) ^ n := by
    have := geom_sum_mul (1 - L.e w) n
    linear_combination (-1 : O) * this
  have hz' : L.l ^ (n + 1) • z = 0 := by rw [pow_succ, mul_smul, hz, h1]
  refine ⟨orderActionOnPoints X.i ((∑ j ∈ Finset.range n, (1 - L.e w) ^ j) ^ (n + 1) * L.e w ^ (n + 1)) z, ⟨n + 1, ?_, ?_⟩, ?_⟩
  · rw [← act_smul, hz', act_zero']
  · rw [← IwahoriModel.OrderActionQuasiInverse.pt_mul]
    have e1 : (1 - L.e w) ^ (n + 1) * ((∑ j ∈ Finset.range n, (1 - L.e w) ^ j) ^ (n + 1) * L.e w ^ (n + 1)) =
        ((∑ j ∈ Finset.range n, (1 - L.e w) ^ j) * d) ^ (n + 1) * ((L.l ^ (n + 1) : ℕ) : O) := by
      rw [show (1 - L.e w) ^ (n + 1) * ((∑ j ∈ Finset.range n, (1 - L.e w) ^ j) ^ (n + 1) * L.e w ^ (n + 1)) =
        (∑ j ∈ Finset.range n, (1 - L.e w) ^ j) ^ (n + 1) * (L.e w ^ (n + 1) * (1 - L.e w) ^ (n + 1)) by ring,
        ← mul_pow, hd, mul_pow, mul_pow]
      push_cast; ring
    rw [e1]; exact IwahoriModel.OrderActionQuasiInverse.pt_kill X.i _ _ z hz'
  · rw [← act_smul, hz, ← mul_pow, mul_comm, hs]
    exact fix_pt h2 _
theorem primaryTorsionPointCard_eq_card (X : AbelianSchemeWithAction O κ g) (w : W) : primaryTorsionPointCard L w X κ = Nat.card (PrimePowerTorsionCount.powTorsionWithin (prS L X w) L.l 1) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  show (Hom.app (L.mul X 1) _ x = 0 ∧ L.IsPrimaryPoint X w x) ↔ (L.IsPrimaryPoint X w x ∧ L.l ^ 1 • x = 0)
  rw [IwahoriModel.PointsAtPlaceDichotomy.nsmul_id_apply_point]; exact and_comm
theorem et_mono {X Y : AbelianSchemeWithAction O κ g} (w : W) (f : Hom X.X Y.X) (hf : IsOrderLinearHom X.i Y.i f) (f' : Hom Y.X X.X)
    (he : Hom.comp f' f = L.mul X 2) (hY : Finite {y : Y.X.P κ // L.KernelAtPlace w (L.mul Y 1) κ y}) :
    primaryTorsionPointCard L w X κ ≤ primaryTorsionPointCard L w Y κ := by
  rw [primaryTorsionPointCard_eq_card, primaryTorsionPointCard_eq_card]
  refine PrimePowerTorsionCount.cnt_le (fun x hx => exists_primary_nsmul_eq X w x hx) (fun x hx => exists_primary_nsmul_eq Y w x hx) (Hom.app f _)
    (fun x hx => IwahoriModel.PointsAtPlaceDichotomy.primaryAt_map_of_orderLinear L hf hx) (Hom.app f' _) (fun x => ?_) ?_
  · rw [← Hom.comp_app, he, IwahoriModel.PointsAtPlaceDichotomy.nsmul_id_apply_point]
  · refine @Finite.of_equiv _ _ hY (Equiv.subtypeEquivRight (p := fun y => L.KernelAtPlace w (L.mul Y 1) κ y) fun y => ?_)
    show (Hom.app (L.mul Y 1) _ y = 0 ∧ L.IsPrimaryPoint Y w y) ↔ (L.IsPrimaryPoint Y w y ∧ L.l ^ 1 • y = 0)
    rw [IwahoriModel.PointsAtPlaceDichotomy.nsmul_id_apply_point]; exact and_comm
end
end EtalePointCountMonotone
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
namespace FibreEtaleCount
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem fib_et (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hT : StepTypeClassification) (hB : StepTypeBaseChange) (hD : DeformationDataExists) (hK : SmK)
    (hC : SmC) (hO : StepCorankLeOne) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) :
    L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (Φ.w v) DX.X₀ κ ∧ ∀ a ∈ Φ.J v, L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (Φ.w v) (DY a).X₀ κ := by
  have h0 := SpecialFibreEtaleStep.et_X hD hl Φ v DX DY K hT hB ht
  refine ⟨h0, fun a ha => h0.trans ?_⟩
  obtain ⟨-, hTy⟩ := (SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).typ a ha
  obtain ⟨f', hf'⟩ := hTy.qi
  have hq : IsLinearQuasiInvertible ((SpecialFibreEtaleStep.chain0 hD hl Φ v DX DY K).y a).f :=
    ⟨hTy.lin, f', L.l ^ (2 * 1), pow_pos L.prime.pos _, hf'⟩
  have hR : L.HasHeightAndDimension (DY a).X₀ := ((rk O W L g κ hl DX.X₀).2 (Φ.rk _ _ DX.bc₀)).1 _ _ hq
  have hfin := (K.fs κ g _ (IwahoriModel.PointsAtPlaceDichotomy.lie_ex (DY a).X₀.X).some _ _ (hR (Φ.w v)).1).2.1
  exact EtalePointCountMonotone.et_mono (Φ.w v) _ hTy.lin f' hf' hfin
end
end FibreEtaleCount
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace DualNumberIdealAndGroupGenerators
section
variable {κ : Type} [Field κ] {g : ℕ}
abbrev DualNumberEpsIdeal₂ (κ : Type) [Field κ] : Ideal (DualNumber κ) := Ideal.span {DualNumber.eps}
theorem dualNumberEpsIdeal_mul_self : DualNumberEpsIdeal₂ κ * DualNumberEpsIdeal₂ κ = ⊥ := by
  rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
def epsInIdeal (κ : Type) [Field κ] : DualNumberEpsIdeal₂ κ := ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩
def tv {X : AbS κ g} (d : X.Lie) (v : d.V) : X.P (DualNumber κ) := d.τ _ (DualNumberEpsIdeal₂ κ) dualNumberEpsIdeal_mul_self (epsInIdeal κ ⊗ₜ v)
theorem tangentPoint_add {X : AbS κ g} (d : X.Lie) (v v' : d.V) : tv d (v + v') = tv d v + tv d v' := by
  rw [tv, TensorProduct.tmul_add, map_add]; rfl
theorem tangentPoint_zero {X : AbS κ g} (d : X.Lie) : tv d 0 = 0 := by
  rw [tv, TensorProduct.tmul_zero, map_zero]
def scale₃ (c : κ) : DualNumber κ →ₐ[κ] DualNumber κ := TrivSqZeroExt.map (c • LinearMap.id)
theorem scale_eps (c : κ) : scale₃ c DualNumber.eps = c • DualNumber.eps :=
  TrivSqZeroExt.ext
    (by simp only [scale₃, TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_zero])
    (by simp only [scale₃, TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_smul, DualNumber.snd_eps, LinearMap.smul_apply,
      LinearMap.id_apply])
theorem tangentPoint_smul {X : AbS κ g} (d : X.Lie) (c : κ) (v : d.V) : P.map X (scale₃ c) (tv d v) = tv d (c • v) := by
  have h := d.nat _ _ (scale₃ c) (DualNumberEpsIdeal₂ κ) (DualNumberEpsIdeal₂ κ) dualNumberEpsIdeal_mul_self dualNumberEpsIdeal_mul_self (epsInIdeal κ) (c • epsInIdeal κ) v
    (by rw [show ((epsInIdeal κ : DualNumberEpsIdeal₂ κ) : DualNumber κ) = DualNumber.eps from rfl, scale_eps]; rfl)
  rw [tv, h, tv, ← TensorProduct.smul_tmul]
abbrev iota (κ : Type) [Field κ] : κ →ₐ[κ] DualNumber κ := Algebra.ofId κ (DualNumber κ)
abbrev proj (κ : Type) [Field κ] : DualNumber κ →ₐ[κ] κ := TrivSqZeroExt.fstHom κ κ κ
theorem mk_comp : ((Ideal.Quotient.mkₐ κ (DualNumberEpsIdeal₂ κ)).comp ((iota κ).comp (proj κ))) = Ideal.Quotient.mkₐ κ (DualNumberEpsIdeal₂ κ) := by
  apply DualNumber.algHom_ext
  simp only [AlgHom.comp_apply]
  rw [show proj κ DualNumber.eps = 0 from rfl, map_zero, map_zero, eq_comm,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _
theorem tensor_eps {V : Type} [AddCommGroup V] [Module κ V] (z : DualNumberEpsIdeal₂ κ ⊗[κ] V) : ∃ v, z = epsInIdeal κ ⊗ₜ v := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [TensorProduct.tmul_zero]⟩
  | tmul a v =>
    refine ⟨(a : DualNumber κ).snd • v, ?_⟩
    rw [← TensorProduct.smul_tmul]
    congr 1
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 a.2
    apply Subtype.ext
    show (a : DualNumber κ) = (a : DualNumber κ).snd • DualNumber.eps
    have hf : (a : DualNumber κ).fst = 0 := by
      rw [← ht, TrivSqZeroExt.fst_mul]; exact mul_zero _
    exact TrivSqZeroExt.ext (by rw [hf]; exact (smul_zero _).symm)
      (by show (a : DualNumber κ).snd = (a : DualNumber κ).snd • (1 : κ); rw [smul_eq_mul, mul_one])
  | add x y hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨v', rfl⟩ := hy
    exact ⟨v + v', by rw [TensorProduct.tmul_add]⟩
theorem decomp {X : AbS κ g} (d : X.Lie) (x₁ : X.P (DualNumber κ)) :
    ∃ v, x₁ = P.map X (iota κ) (P.map X (proj κ) x₁) + tv d v := by
  obtain ⟨z, hz⟩ := (d.range _ (DualNumberEpsIdeal₂ κ) dualNumberEpsIdeal_mul_self (x₁ - P.map X (iota κ) (P.map X (proj κ) x₁))).2 (by
    rw [map_sub, ← TangentAnnihilationCoordinates.map_comp, ← TangentAnnihilationCoordinates.map_comp, AlgHom.comp_assoc, mk_comp, sub_self])
  obtain ⟨v, rfl⟩ := tensor_eps z
  exact ⟨v, by rw [tv, hz, add_sub_cancel]⟩
theorem gens_ex' (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G] [Module (ZMod p) G]
    [Module.Finite (ZMod p) G] [Fintype G] :
    ∃ (e : ℕ) (b : Fin e → G), Nat.card G = p ^ e ∧ ∀ S : AddSubgroup G, (∀ i, b i ∈ S) → ∀ x, x ∈ S := by
  let bH : Module.Basis (Fin (Module.finrank (ZMod p) G)) (ZMod p) G := Module.finBasis _ _
  refine ⟨_, bH, ?_, fun S hS x => ?_⟩
  · rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  · let S' : Submodule (ZMod p) G :=
      { carrier := S
        zero_mem' := S.zero_mem
        add_mem' := fun hx hy => S.add_mem hx hy
        smul_mem' := fun c y hy => by
          show c • y ∈ S
          rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
          exact S.nsmul_mem hy _ }
    have htop : S' = ⊤ := by
      rw [eq_top_iff, ← bH.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hS i
    have : x ∈ S' := htop ▸ Submodule.mem_top
    exact this
theorem gens_ex (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G] [Finite G] (hk : ∀ x : G, p • x = 0) :
    ∃ (e : ℕ) (b : Fin e → G), Nat.card G = p ^ e ∧ ∀ S : AddSubgroup G, (∀ i, b i ∈ S) → ∀ x, x ∈ S := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI inst : Module (ZMod p) G := AddCommGroup.zmodModule hk
  exact @gens_ex' _ p _ G _ inst (@Module.Finite.of_finite (ZMod p) G _ _ inst _) (Fintype.ofFinite _)
end
end DualNumberIdealAndGroupGenerators
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel DualNumberIdealAndGroupGenerators CyclicChainProduct
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] {M : Type}
  [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
def inM (m : M) : RingHom.ker (fsT κ M) := ⟨TrivSqZeroExt.inr m, rfl⟩
def IsVerschiebungTangentCoord {E : PlaceEmbeddings L (TrivSqZeroExt κ M)} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (F : Frm E X) (w : W)
    (y : D.X₀'.X.P κ) (m : Fin Rank.r → M) : Prop :=
  ∃ x : D.X'.X.P (TrivSqZeroExt κ M), x.1 ≫ D.k = (AbS.P.map D.X₀'.X (Algebra.ofId κ (TrivSqZeroExt κ M)) y).1 ∧
    Hom.app D.τ.V _ x = F.d.τ (TrivSqZeroExt κ M) (RingHom.ker (fsT κ M)) UniversalTangentRing.ker_sq (∑ i, inM (m i) ⊗ₜ F.β (w, i))
end
def PointParameters : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M]
  [Module κᵐᵒᵖ M] [IsCentralScalar κ M] [Module.Finite κ M], (L.l : κ) = 0 → ∀ (E : PlaceEmbeddings L (TrivSqZeroExt κ M)) (w : W)
  (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (F : Frm E X),
  (∀ y, L.KernelAtPlace w D.τ₀.V κ y → ∃ m, IsVerschiebungTangentCoord D F w y m) ∧ (∀ y m m', IsVerschiebungTangentCoord D F w y m → IsVerschiebungTangentCoord D F w y m' → m = m') ∧
  (∀ y y' m m', IsVerschiebungTangentCoord D F w y m → IsVerschiebungTangentCoord D F w y' m' → IsVerschiebungTangentCoord D F w (y + y') (m + m')) ∧
  (∀ y m (l : M →ₗ[κ] κ), IsVerschiebungTangentCoord D F w y m → (∀ i, l (m i) = 0) → SpecialFibreTangentEquiv.Gd D (linearFormKerIdeal l) (AbS.P.map D.X₀'.X (iota κ) y)) ∧
  ∀ (Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D' : SquareZeroDeformation L Y) (F' : Frm E Y) (ρ : Hom X.X Y.X) (ρ₀' : Hom D.X₀'.X D'.X₀'.X)
    (ρ' : Hom D.X'.X D'.X'.X), IsOrderLinearHom X.i Y.i ρ → D.τ.Map D'.τ ρ ρ' → Hom.m ρ' ≫ D'.k = D.k ≫ Hom.m ρ₀' →
    ∀ y m, IsVerschiebungTangentCoord D F w y m → IsVerschiebungTangentCoord D' F' w (Hom.app ρ₀' _ y) (mvN ((F.mat F' w ρ).map (fsT κ M)) m)
def XiG : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M]
  [Module κᵐᵒᵖ M] [IsCentralScalar κ M] [Module.Finite κ M], (L.l : κ) = 0 → ∀ (w : W) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g)
  (D : SquareZeroDeformation L X) (d : D.X₀'.X.Lie), L.HasHeightAndDimension D.X₀ →
  (∃ G : Finset (D.X₀'.X.P κ), G.card + Module.finrank κ (L.TangentKernelAt w D.X₀' d D.τ₀.V) ≤ Rank.r ∧
    (∀ y ∈ G, L.KernelAtPlace w D.τ₀.V κ y) ∧ ∀ y, L.KernelAtPlace w D.τ₀.V κ y → y ∈ AddSubgroup.closure (G : Set (D.X₀'.X.P κ))) ∧
  (L.KernelAtPlace w D.τ₀.V).IsGrp ∧
  (∀ (Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D' : SquareZeroDeformation L Y) (ρ₀ : Hom D.X₀.X D'.X₀.X) (ρ₀' : Hom D.X₀'.X D'.X₀'.X),
    IsOrderLinearHom D.X₀.i D'.X₀.i ρ₀ → D.τ₀.Map D'.τ₀ ρ₀ ρ₀' → ∀ y, L.KernelAtPlace w D.τ₀.V κ y → L.KernelAtPlace w D'.τ₀.V κ (Hom.app ρ₀' _ y)) ∧
  ∀ I : Ideal (TrivSqZeroExt κ M), (∀ y, L.KernelAtPlace w D.τ₀.V κ y → SpecialFibreTangentEquiv.Gd D I (AbS.P.map D.X₀'.X (iota κ) y)) →
    (∀ v ∈ L.TangentKernelAt w D.X₀' d D.τ₀.V, SpecialFibreTangentEquiv.Gd D I (tv d v)) → D.KillsTangentKernel w I
def XiT : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M]
  [Module κᵐᵒᵖ M] [IsCentralScalar κ M] [Module.Finite κ M], (L.l : κ) = 0 → ∀ (E : PlaceEmbeddings L (TrivSqZeroExt κ M)) (w : W)
  (p : ℕ) [Fact p.Prime] [CharP κ p], p = L.l →
  ∃ (F₀ : ∀ (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X), Frm E X → Frm (E.map (fsT κ M)) D.X₀)
    (G₀ : ∀ (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X), Frm E X → Frm (E.map (fsT κ M)) D.X₀')
    (B : ∀ (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (_ : SquareZeroDeformation L X), Frm E X → Matrix (Fin Rank.r) (Fin Rank.r) (TrivSqZeroExt κ M)),
    (∀ X Y (D : SquareZeroDeformation L X) (D' : SquareZeroDeformation L Y) (F : Frm E X) (F' : Frm E Y) (ρ : Hom X.X Y.X) (ρ₀ : Hom D.X₀.X D'.X₀.X)
      (ρ₀' : Hom D.X₀'.X D'.X₀'.X) (ρ' : Hom D.X'.X D'.X'.X), IsOrderLinearHom X.i Y.i ρ → Hom.m ρ₀ ≫ D'.e₀ = D.e₀ ≫ Hom.m ρ →
      D.τ₀.Map D'.τ₀ ρ₀ ρ₀' → D.τ.Map D'.τ ρ ρ' → Hom.m ρ' ≫ D'.k = D.k ≫ Hom.m ρ₀' →
      IsOrderLinearHom D.X₀.i D'.X₀.i ρ₀ ∧
      (G₀ X D F).mat (G₀ Y D' F') w ρ₀' = ((F.mat F' w ρ).map (fsT κ M)).map (frobenius κ p) ∧
      F.mat F' w ρ * B X D F = B Y D' F' * (((F.mat F' w ρ).map (fsT κ M)).map (frobenius κ p)).map (inT κ M)) ∧
    ∀ X (D : SquareZeroDeformation L X) (F : Frm E X), (∀ (Y' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (τ : L.FrobeniusTwistData₃ 1 X Y') δ, IsDifferentialDetAt E w τ.V δ →
        Associated δ (B X D F).det) ∧
      (B X D F).map TrivSqZeroExt.fst = (G₀ X D F).mat (F₀ X D F) w D.τ₀.V ∧
      Module.finrank κ (L.TangentKernelAt w D.X₀' (G₀ X D F).d D.τ₀.V) =
        Module.finrank κ (LinearMap.ker ((B X D F).map TrivSqZeroExt.fst).mulVecLin) ∧
      ∀ l : M →ₗ[κ] κ, (∀ z : Fin Rank.r → κ, (B X D F).map TrivSqZeroExt.fst *ᵥ z = 0 → ∀ k,
          l (∑ i, z i • (B X D F k i).snd) = 0) →
        ∀ v ∈ L.TangentKernelAt w D.X₀' (G₀ X D F).d D.τ₀.V, SpecialFibreTangentEquiv.Gd D (linearFormKerIdeal l) (tv (G₀ X D F).d v)
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel DualNumberIdealAndGroupGenerators CyclicChainProduct CyclicProductLinearAlgebra ParametrizationGenerators
namespace TangentParametrization
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
def ptG (hG : XiG) (hl : (L.l : κ) = 0) (w : W) {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (d : D.X₀'.X.Lie)
    (hR : L.HasHeightAndDimension D.X₀) : AddSubgroup (D.X₀'.X.P κ) where
  carrier := {y | L.KernelAtPlace w D.τ₀.V κ y}
  zero_mem' := ((hG O W L g κ M hl w X D d hR).2.1 κ).1
  add_mem' {a b} ha hb := by
    have h := (hG O W L g κ M hl w X D d hR).2.1 κ
    have := h.2 _ _ ha (h.2 _ _ h.1 hb)
    rwa [zero_sub, sub_neg_eq_add] at this
  neg_mem' {a} ha := by
    have h := (hG O W L g κ M hl w X D d hR).2.1 κ
    have := h.2 _ _ h.1 ha
    rwa [zero_sub] at this
theorem exists_addMonoidHom_tangentCoord (hP : PointParameters) (hl : (L.l : κ) = 0) (E : PlaceEmbeddings L (TrivSqZeroExt κ M)) (w : W) {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
    (D : SquareZeroDeformation L X) (F : Frm E X) (S : AddSubgroup (D.X₀'.X.P κ)) (hS : ∀ y ∈ S, L.KernelAtPlace w D.τ₀.V κ y) :
    ∃ f : S →+ (Fin Rank.r → M), ∀ y : S, IsVerschiebungTangentCoord D F w y.1 (f y) := by
  obtain ⟨h1, h2, h3, -⟩ := hP O W L g κ M hl E w X D F
  choose m hm using fun y : S => h1 y.1 (hS y.1 y.2)
  exact ⟨AddMonoidHom.mk' m fun a b => h2 _ _ _ (hm (a + b)) (h3 _ _ _ _ (hm a) (hm b)), hm⟩
theorem rk_of (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hD : DeformationDataExists) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
    {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (v : ι) (Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g)
    (hY : Y = X ∨ ∃ a ∈ Φ.J v, Y = ((Φ.C v).y a).Y) (D : SquareZeroDeformation L Y) : L.HasHeightAndDimension D.X₀ := by
  rcases hY with rfl | ⟨a, ha, rfl⟩
  · exact Φ.rk _ _ D.bc₀
  obtain ⟨DX⟩ := (hD O W L g κ M hl).1 X
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  have : IsNoetherianRing (TrivSqZeroExt κ M) := isNoetherian_of_tower κ inferInstance
  have hq : IsLinearQuasiInvertible ((Φ.C v).y a).f :=
    ((K.atPlace₃ O W L g _ (Φ.w v) X _ _ c ((Φ.C v).y a).c ((Φ.C v).y a).c).2 1 _ ((Φ.C v).typ a ha).2.toAtW).1
  obtain ⟨f₀, -, -, hf₀, -⟩ := (hD O W L g κ M hl).2 X _ DX D ((Φ.C v).y a).f
  have hq₀ : IsLinearQuasiInvertible f₀ :=
    ((((K.bc O W L g _ κ (fsT κ M)).2 X _ _ DX.X₀ _ _ _ _ _ DX.bc₀ D.bc₀ D.bc₀).2.2 _ f₀ hf₀).2.1 hq)
  exact ((rk O W L g κ hl DX.X₀).2 (Φ.rk _ _ DX.bc₀)).1 _ f₀ hq₀
theorem core (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hD : DeformationDataExists) (hP : PointParameters) (hG : XiG) (hT : XiT) (hl : (L.l : κ) = 0)
    (p : ℕ) [Fact p.Prime] [CharP κ p] (hp : p = L.l)
    {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (v : ι) (C : Cyc Φ v) :
    ∃ (B : ℕ → Matrix (Fin Rank.r) (Fin Rank.r) (TrivSqZeroExt κ M)),
      (∀ b < C.h, C.d b * (B b).map TrivSqZeroExt.fst =
        (B ((b + 1) % C.h)).map TrivSqZeroExt.fst * (C.d b).map (frobenius κ p)) ∧
      (∀ b < C.h, C.Mul b → ∀ x, (C.d b).map (frobenius κ p) *ᵥ x = 0 → (B b).map TrivSqZeroExt.fst *ᵥ x = 0 → x = 0) ∧
      (∀ b (Y' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (τ : L.FrobeniusTwistData₃ 1 (C.Y b) Y') δ, IsDifferentialDetAt Φ.E (Φ.w v) τ.V δ → Associated δ (B b).det) ∧
      ∀ ρ : ℕ → Fin Rank.r → κ, (∀ b < C.h, ∀ z, C.d b *ᵥ z = 0 → ρ b ⬝ᵥ z = 0 → z = 0) →
        ∃ s₀ : ℕ → Finset M, (∀ b < C.h, (s₀ b).card +
            Module.finrank κ (LinearMap.ker ((B b).map TrivSqZeroExt.fst).mulVecLin) ≤ Rank.r) ∧
          ∀ s : Set M, (∀ b < C.h, ρ b = 0 ∨ ((s₀ b : Set M) ⊆ s ∧
            ∀ z, (B b).map TrivSqZeroExt.fst *ᵥ z = 0 → covectorApply (ρ b) (xiL (B b) z) ∈ Submodule.span κ s)) →
          ∀ l : M →ₗ[κ] κ, (∀ m ∈ s, l m = 0) → ∀ b < C.h, ∀ D' : SquareZeroDeformation L (C.Y b), D'.KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) := by
  classical
  obtain ⟨F₀, G₀, B, hst, hob⟩ := hT O W L g κ M hl Φ.E (Φ.w v) p hp
  have hD1 := fun b => (hD O W L g κ M hl).1 (C.Y b)
  let D : ∀ b, SquareZeroDeformation L (C.Y b) := fun b => (hD1 b).some
  choose f₀ f₀' f' e₀ m₀ m₁ e₁ using fun b =>
    (hD O W L g κ M hl).2 (C.Y b) (C.Y ((b + 1) % C.h)) (D b) (D ((b + 1) % C.h)) (C.ρ b)
  have st := fun b (hb : b < C.h) => hst _ _ (D b) (D ((b + 1) % C.h)) (C.F b) (C.F ((b + 1) % C.h)) (C.ρ b) (f₀ b) (f₀' b)
    (f' b) (C.quasiIsogenyStep b hb).1 (e₀ b) (m₀ b) (m₁ b) (e₁ b)
  let B' : ℕ → Matrix (Fin Rank.r) (Fin Rank.r) (TrivSqZeroExt κ M) := fun b => B (C.Y b) (D b) (C.F b)
  have hfst : ∀ b < C.h, C.d b * (B' b).map TrivSqZeroExt.fst =
      (B' ((b + 1) % C.h)).map TrivSqZeroExt.fst * (C.d b).map (frobenius κ p) := fun b hb =>
    step_fst _ _ _ _ (st b hb).2.2
  refine ⟨B', hfst, fun b hb hM x h1 h2 => ?_, fun b => (hob _ (D b) (C.F b)).1, fun ρ hρ => ?_⟩
  · refine hM (D b) (D ((b + 1) % C.h)) (f₀ b) (f₀' b) (F₀ _ (D b) (C.F b)) (G₀ _ (D b) (C.F b)) (G₀ _ (D _) (C.F _)) x
      (e₀ b) (m₀ b) ?_ ?_
    · rw [(st b hb).2.1]; exact h1
    · rw [← (hob _ (D b) (C.F b)).2.1]; exact h2
  have hpos : ∀ b, b < C.h → (b + 1) % C.h < C.h := fun b hb => Nat.mod_lt _ (by omega)
  have hR : ∀ b < C.h, ∀ D' : SquareZeroDeformation L (C.Y b), L.HasHeightAndDimension D'.X₀ := fun b hb => rk_of K rk hD hl Φ v _ (C.back b hb)
  let S : ∀ b, AddSubgroup ((D b).X₀'.X.P κ) := fun b =>
    if hb : b < C.h then ptG hG hl (Φ.w v) (D b) (G₀ _ (D b) (C.F b)).d (hR b hb _) else ⊥
  have hS : ∀ b (hb : b < C.h) y, y ∈ S b ↔ L.KernelAtPlace (Φ.w v) (D b).τ₀.V κ y := fun b hb y => by
    simp only [S, dif_pos hb]; rfl
  have hS0 : ∀ b, ¬ b < C.h → S b = ⊥ := fun b hb => by simp only [S, dif_neg hb]
  have hx0 : ∀ b, ∃ f : S b →+ (Fin Rank.r → M), b < C.h → ∀ y : S b, IsVerschiebungTangentCoord (D b) (C.F b) (Φ.w v) y.1 (f y) := fun b => by
    by_cases hb : b < C.h
    · obtain ⟨f, hf⟩ := exists_addMonoidHom_tangentCoord hP hl Φ.E (Φ.w v) (D b) (C.F b) (S b) fun y hy => (hS b hb y).1 hy
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose ξ₀ hξ₀ using hx0
  let Z : ℕ → Submodule κ (Fin Rank.r → κ) := fun b => LinearMap.ker ((B' b).map TrivSqZeroExt.fst).mulVecLin
  have hZ : ∀ b z, z ∈ Z b ↔ (B' b).map TrivSqZeroExt.fst *ᵥ z = 0 := fun b z => Iff.rfl
  let ξ : ∀ b, S b × Z b →+ (Fin Rank.r → M) := fun b =>
    (ξ₀ b).coprod ((xiL (B' b)).toAddMonoidHom.comp (Z b).subtype.toAddMonoidHom)
  have hξ : ∀ b (y : S b × Z b), ξ b y = ξ₀ b y.1 + xiL (B' b) y.2.1 := fun b y => rfl
  have hφ : ∀ b, ∃ φ : S b × Z b →+ S ((b + 1) % C.h) × Z ((b + 1) % C.h), b < C.h →
      ∀ y, ξ ((b + 1) % C.h) (φ y) = mvN (C.d b) (ξ b y) := fun b => by
    by_cases hb : b < C.h
    swap
    · exact ⟨0, fun h => absurd h hb⟩
    have k1 : ∀ y : S b, Hom.app (f₀' b) _ y.1 ∈ S ((b + 1) % C.h) := fun y => (hS _ (hpos b hb) _).2
      ((hG O W L g κ M hl (Φ.w v) _ (D b) (G₀ _ (D b) (C.F b)).d (hR b hb _)).2.2.1 _ (D _) (f₀ b) (f₀' b) (st b hb).1 (m₀ b)
        y.1 ((hS b hb _).1 y.2))
    have k2 : ∀ z : Z b, (C.d b).map (frobenius κ p) *ᵥ z.1 ∈ Z ((b + 1) % C.h) := fun z => by
      rw [hZ, Matrix.mulVec_mulVec, ← hfst b hb, ← Matrix.mulVec_mulVec, (hZ b _).1 z.2, Matrix.mulVec_zero]
    let φ₁ : S b →+ S ((b + 1) % C.h) := AddMonoidHom.mk' (fun y => ⟨_, k1 y⟩) fun a a' => Subtype.ext (map_add _ _ _)
    let φ₂ : Z b →+ Z ((b + 1) % C.h) := AddMonoidHom.mk' (fun z => ⟨_, k2 z⟩) fun a a' =>
      Subtype.ext (Matrix.mulVec_add ((C.d b).map (frobenius κ p)) a.1 a'.1)
    refine ⟨φ₁.prodMap φ₂, fun _ y => ?_⟩
    rw [hξ, hξ, mulVecModule_add]
    congr 1
    · exact (hP O W L g κ M hl Φ.E (Φ.w v) _ (D _) (C.F _)).2.1 _ _ _ (hξ₀ _ (hpos b hb) (φ₁ y.1))
        ((hP O W L g κ M hl Φ.E (Φ.w v) _ (D b) (C.F b)).2.2.2.2 _ (D _) (C.F _) (C.ρ b) (f₀' b) (f' b) (C.quasiIsogenyStep b hb).1
          (m₁ b) (e₁ b) _ _ (hξ₀ b hb y.1))
    · exact step_snd _ _ _ _ (st b hb).2.2 _ y.2.2
  choose φ hφ using hφ
  have hs0 : ∀ b, ∃ s₀ : Finset M, b < C.h → s₀.card + Module.finrank κ (Z b) ≤ Rank.r ∧
      ∀ y : S b, covectorApply (ρ b) (ξ₀ b y) ∈ Submodule.span κ (s₀ : Set M) := fun b => by
    by_cases hb : b < C.h
    swap
    · exact ⟨∅, fun h => absurd h hb⟩
    obtain ⟨G, hc, hm, hcl⟩ := (hG O W L g κ M hl (Φ.w v) _ (D b) (G₀ _ (D b) (C.F b)).d (hR b hb _)).1
    obtain ⟨s₀, h1, h2⟩ := mem_span_closure (κ := κ) (S b) ((cvL (ρ b)).toAddMonoidHom.comp (ξ₀ b)) G
      (fun y hy => (hS b hb y).2 (hm y hy)) fun y hy => hcl y ((hS b hb y).1 hy)
    rw [(hob _ (D b) (C.F b)).2.2.1] at hc
    exact ⟨s₀, fun _ => ⟨(Nat.add_le_add_right h1 _).trans hc, fun y => by rw [← cvL_eq_covectorApply]; exact h2 y⟩⟩
  choose s₀ hs₀ using hs0
  refine ⟨s₀, fun b hb => (hs₀ b hb).1, fun s hs l hl' b hb D' => ?_⟩
  have key := par_gen C.h (fun b => S b × Z b) φ ξ C.d (fun b hb => hφ b hb) C.hz ρ hρ s (fun b hb y => by
    rcases hs b hb with h0 | ⟨h1, h2⟩
    · rw [h0]; simp [covectorApply]
    · rw [hξ, ← cvL_eq_covectorApply, map_add, cvL_eq_covectorApply, cvL_eq_covectorApply]
      exact Submodule.add_mem _ (Submodule.span_mono h1 ((hs₀ b hb).2 y.1)) (h2 _ y.2.2)) l hl' b hb
  obtain ⟨i₀, i₀', i', a₀, n₀, n₁, a₁⟩ := (hD O W L g κ M hl).2 (C.Y b) (C.Y b) D' (D b) (Hom.id _)
  have lid : IsOrderLinearHom (C.Y b).i (C.Y b).i (Hom.id _) := fun a => by rw [Hom.comp_id, Hom.id_comp]
  have hid : (C.F b).mat (C.F b) (Φ.w v) (Hom.id _) = 1 := ((hF O W L g _ Φ.E (Φ.w v)).2.1 _ (C.F b)).1
  obtain ⟨t1, -, t3⟩ := hst _ _ D' (D b) (C.F b) (C.F b) (Hom.id _) i₀ i₀' i' lid a₀ n₀ n₁ a₁
  have hB : B _ D' (C.F b) = B' b := by
    rw [hid, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at t3
    exact t3
  have gD := hG O W L g κ M hl (Φ.w v) _ D' (G₀ _ D' (C.F b)).d (hR b hb D')
  have pD := hP O W L g κ M hl Φ.E (Φ.w v) _ D' (C.F b)
  refine gD.2.2.2 _ (fun y hy => ?_) ((hob _ D' (C.F b)).2.2.2 l fun z hz k => ?_)
  · obtain ⟨m, hm⟩ := pD.1 y hy
    refine pD.2.2.2.1 y m l hm fun i => ?_
    have h1 := pD.2.2.2.2 _ (D b) (C.F b) (Hom.id _) i₀' i' lid n₁ a₁ y m hm
    rw [hid, Matrix.map_one _ (map_zero _) (map_one _), mulVecModule_one] at h1
    have hy' := (hS b hb _).2 (gD.2.2.1 _ (D b) i₀ i₀' t1 n₀ y hy)
    have h2 := (hP O W L g κ M hl Φ.E (Φ.w v) _ (D b) (C.F b)).2.1 _ _ _ h1 (hξ₀ b hb ⟨_, hy'⟩)
    have h3 := key (⟨_, hy'⟩, 0) i
    rw [hξ] at h3
    simpa [h2] using h3
  · rw [hB] at hz ⊢
    have h3 := key (0, ⟨z, hz⟩) k
    rw [hξ] at h3
    simpa [xiL_apply_eq_sum_snd] using h3
theorem charP_of (hl : (L.l : κ) = 0) : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 hl
theorem finish {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} {Φ : Fam L t X c ι} {v : ι} (C : Cyc Φ v)
    (I : Ideal (TrivSqZeroExt κ M)) (h : ∀ b < C.h, ∀ D' : SquareZeroDeformation L (C.Y b), D'.KillsTangentKernel (Φ.w v) I) (DX : SquareZeroDeformation L X)
    (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) : DX.KillsTangentKernel (Φ.w v) I ∧ ∀ a ∈ Φ.J v, (DY a).KillsTangentKernel (Φ.w v) I := by
  have key : ∀ (Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g), (∃ b < C.h, C.Y b = Y) → ∀ D' : SquareZeroDeformation L Y, D'.KillsTangentKernel (Φ.w v) I := by
    rintro Y ⟨b, hb, rfl⟩
    exact h b hb
  exact ⟨key X C.covX DX, fun a ha => key _ (C.covY a ha) (DY a)⟩
theorem exists_finset_killsTangentKernel (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hD : DeformationDataExists) (hP : PointParameters) (hG : XiG) (hT : XiT) (hC : CycEx)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) :
    ∃ s : Finset M, s.card ≤ Rank.r ^ 2 ∧ ∀ l : M →ₗ[κ] κ, (∀ m ∈ s, l m = 0) →
      DX.KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) ∧ ∀ a ∈ Φ.J v, (DY a).KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) := by
  classical
  have : Fact L.l.Prime := ⟨L.prime⟩
  have := charP_of hl
  obtain ⟨C⟩ := (hC O W L g κ M hl t X c ι Φ v ht).1
  obtain ⟨B, -, -, -, h⟩ := core K rk hF hD hP hG hT hl L.l rfl Φ v C
  have hc : ∀ b, ∃ ρ : Fin Rank.r → κ, (b ∉ C.K → ρ = 0) ∧ (b < C.h → ∀ z, C.d b *ᵥ z = 0 → ρ ⬝ᵥ z = 0 → z = 0) := fun b => by
    by_cases hb : b < C.h ∧ b ∈ C.K
    · obtain ⟨ρ, hρ⟩ := exists_cov (C.d b) (C.hk b hb.1)
      exact ⟨ρ, fun h => absurd hb.2 h, fun _ => hρ⟩
    · exact ⟨0, fun _ => rfl, fun h z hz _ => C.hK b h (fun h' => hb ⟨h, h'⟩) z hz⟩
  choose ρ hρ0 hρ using hc
  obtain ⟨s₀, h1, h2⟩ := h ρ hρ
  choose s₁ k1 k2 using fun b => mem_span_sub ((cvL (ρ b)).comp ((xiL (B b)).comp
    (LinearMap.ker ((B b).map TrivSqZeroExt.fst).mulVecLin).subtype))
  let s : Finset M := (C.K.filter (· < C.h)).biUnion fun b => s₀ b ∪ s₁ b
  refine ⟨s, ?_, fun l hl' => finish C _ (h2 s (fun b hb => ?_) l hl') DX DY⟩
  · calc s.card ≤ ∑ b ∈ C.K.filter (· < C.h), (s₀ b ∪ s₁ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ C.K.filter (· < C.h), Rank.r := Finset.sum_le_sum fun b hb =>
        (Finset.card_union_le _ _).trans ((Nat.add_le_add_left (k1 b) _).trans (h1 b (Finset.mem_filter.1 hb).2))
      _ ≤ Rank.r ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul, sq]
        exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans C.card)
  · by_cases hK : b ∈ C.K
    · have sub : s₀ b ∪ s₁ b ⊆ s := Finset.subset_biUnion_of_mem (fun b => s₀ b ∪ s₁ b) (Finset.mem_filter.2 ⟨hK, hb⟩)
      refine Or.inr ⟨Finset.coe_subset.2 (Finset.subset_union_left.trans sub), fun z hz => ?_⟩
      rw [← cvL_eq_covectorApply]
      exact Submodule.span_mono (Finset.coe_subset.2 (Finset.subset_union_right.trans sub)) (k2 b ⟨z, hz⟩)
    · exact Or.inl (hρ0 b hK)
theorem parZ (K : IwahoriModel.LocalIsogenyCalculus) (rk : IwahoriModel.RkCalc) (hF : FrCalc) (hD : DeformationDataExists) (hP : PointParameters) (hG : XiG) (hT : XiT) (hC : CycEx) (hZ : CovZ)
    (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A}
    {ι : Type} (Φ : Fam L t X c ι) (ht : ¬ L.l ∣ t) (v : ι) (i : ℕ) (I : Finset ℕ)
    (Y' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (τ : L.FrobeniusTwistData₃ 1 ((Φ.C v).y i).Y Y')
    (hW : letI := (fsT κ M).toAlgebra; (Φ.C v).WdP κ i I) (h0 : IsDifferentialDetAt Φ.E (Φ.w v) τ.V 0)
    (DX : SquareZeroDeformation L X) (DY : ∀ a, SquareZeroDeformation L ((Φ.C v).y a).Y) :
    ∃ s : Finset M, s.card + 1 ≤ Rank.r ^ 2 ∧ ∀ l : M →ₗ[κ] κ, (∀ m ∈ s, l m = 0) →
      DX.KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) ∧ ∀ a ∈ Φ.J v, (DY a).KillsTangentKernel (Φ.w v) (linearFormKerIdeal l) := by
  classical
  have : Fact L.l.Prime := ⟨L.prime⟩
  have := charP_of hl
  obtain ⟨C, b₀, hb₀, hK₀, hY, hM⟩ := (hC O W L g κ M hl t X c ι Φ v ht).2 i I hW
  obtain ⟨B, e1, e2, e3, h⟩ := core K rk hF hD hP hG hT hl L.l rfl Φ v C
  have hdet : (B b₀).det = 0 := by
    have key : ∀ (Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g), C.Y b₀ = Y → ∀ (τ : L.FrobeniusTwistData₃ 1 Y Y'), IsDifferentialDetAt Φ.E (Φ.w v) τ.V 0 → (B b₀).det = 0 := by
      rintro Y rfl τ h0
      exact (associated_zero_iff_eq_zero _).1 (e3 b₀ Y' τ 0 h0).symm
    exact key _ hY τ h0
  obtain ⟨z1, ρ₀, z2, z3⟩ := hZ κ M Rank.r C.h L.l C.d (fun b => (B b).map TrivSqZeroExt.fst) b₀ (B b₀) hb₀ e1 C.hz
    (fun b hb hne x h1 h2 => by
      by_cases hK : b ∈ C.K
      · exact e2 b hb (hM b hK hb hne) x h1 h2
      · exact frob_inj L.l (C.d b) (C.hK b hb hK) x h1) (C.hk b₀ hb₀) rfl hdet
  have hc : ∀ b, ∃ ρ : Fin Rank.r → κ, (b ∉ C.K → ρ = 0) ∧ (b = b₀ → ρ = ρ₀) ∧
      (b < C.h → ∀ z, C.d b *ᵥ z = 0 → ρ ⬝ᵥ z = 0 → z = 0) := fun b => by
    by_cases e : b = b₀
    · subst e
      exact ⟨ρ₀, fun h => absurd hK₀ h, fun _ => rfl, fun _ => z2⟩
    by_cases hb : b < C.h ∧ b ∈ C.K
    · obtain ⟨ρ, hρ⟩ := exists_cov (C.d b) (C.hk b hb.1)
      exact ⟨ρ, fun h => absurd hb.2 h, fun h => absurd h e, fun _ => hρ⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd h e, fun h z hz _ => C.hK b h (fun h' => hb ⟨h, h'⟩) z hz⟩
  choose ρ hρ0 hρ1 hρ using hc
  obtain ⟨s₀, h1, h2⟩ := h ρ hρ
  choose s₁ k1 k2 using fun b => mem_span_sub ((cvL (ρ b)).comp ((xiL (B b)).comp
    (LinearMap.ker ((B b).map TrivSqZeroExt.fst).mulVecLin).subtype))
  let K' := (C.K.filter (· < C.h)).erase b₀
  let s : Finset M := s₀ b₀ ∪ K'.biUnion fun b => s₀ b ∪ s₁ b
  refine ⟨s, ?_, fun l hl' => finish C _ (h2 s (fun b hb => ?_) l hl') DX DY⟩
  · have c1 : (K'.biUnion fun b => s₀ b ∪ s₁ b).card ≤ K'.card * Rank.r :=
      calc _ ≤ ∑ b ∈ K', (s₀ b ∪ s₁ b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ K', Rank.r := Finset.sum_le_sum fun b hb =>
          (Finset.card_union_le _ _).trans ((Nat.add_le_add_left (k1 b) _).trans
            (h1 b (Finset.mem_filter.1 (Finset.mem_of_mem_erase hb)).2))
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have c2 : K'.card + 1 ≤ Rank.r := by
      rw [Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hK₀, hb₀⟩)]
      exact (Finset.card_filter_le _ _).trans C.card
    have c3 : (s₀ b₀).card + 1 ≤ Rank.r := by have := h1 b₀ hb₀; rw [z1] at this; exact this
    have c4 := Finset.card_union_le (s₀ b₀) (K'.biUnion fun b => s₀ b ∪ s₁ b)
    have c5 : (K'.card + 1) * Rank.r ≤ Rank.r * Rank.r := Nat.mul_le_mul_right _ c2
    show (s₀ b₀ ∪ K'.biUnion fun b => s₀ b ∪ s₁ b).card + 1 ≤ _
    rw [sq]
    rw [add_mul, one_mul] at c5
    omega
  · by_cases e : b = b₀
    · subst e
      refine Or.inr ⟨Finset.coe_subset.2 Finset.subset_union_left, fun z hz => ?_⟩
      rw [hρ1 b rfl, show xiL (B b) z = fun k => ∑ i, z i • (B b k i).snd from rfl, z3 z hz]
      exact Submodule.zero_mem _
    by_cases hK : b ∈ C.K
    · have sub : s₀ b ∪ s₁ b ⊆ s := (Finset.subset_biUnion_of_mem (fun b => s₀ b ∪ s₁ b)
        (Finset.mem_erase.2 ⟨e, Finset.mem_filter.2 ⟨hK, hb⟩⟩)).trans Finset.subset_union_right
      refine Or.inr ⟨Finset.coe_subset.2 (Finset.subset_union_left.trans sub), fun z hz => ?_⟩
      rw [← cvL_eq_covectorApply]
      exact Submodule.span_mono (Finset.coe_subset.2 (Finset.subset_union_right.trans sub)) (k2 b ⟨z, hz⟩)
    · exact Or.inl (hρ0 b hK)
end TangentParametrization
end UnitaryVanishing
end
end
