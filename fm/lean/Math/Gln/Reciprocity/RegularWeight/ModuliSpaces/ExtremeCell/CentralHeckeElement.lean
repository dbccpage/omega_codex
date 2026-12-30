import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.IsogenyKernelClosed
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.FiniteEtale
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.AmbientModelCovering
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.BijectiveOnTorsion
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.ChainTypeLocal
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
namespace PrimeToLValuationEquiv
open scoped Matrix

section
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem nat_vle (n : ℕ) : Valued.v (n : DefiniteUnitaryGroup.Ew E u) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (Valuation.map_add_le _ ih (by rw [map_one])).trans le_rfl

theorem valued_natCast_eq_one {l M : ℕ} (hd : DegOne u l) (hl : l.Prime) (hM : ¬ l ∣ M) : Valued.v (M : DefiniteUnitaryGroup.Ew E u) = 1 := by
  have hco : Nat.Coprime M l := (Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hM)
  obtain ⟨b, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hl.one_lt
  obtain ⟨k, he⟩ : ∃ k, M * b = 1 + l * k := ⟨M * b / l, by have := Nat.div_add_mod (M * b) l; rw [hb.2] at this; omega⟩
  have hex : WithZero.exp (-1 : ℤ) < 1 := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
  have hlt : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) * (k : DefiniteUnitaryGroup.Ew E u)) < 1 := by
    rw [map_mul, hd.2]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (nat_vle _)) hex
  have h1 : Valued.v ((M : DefiniteUnitaryGroup.Ew E u) * (b : DefiniteUnitaryGroup.Ew E u)) = 1 := by
    have : ((M : DefiniteUnitaryGroup.Ew E u) * (b : DefiniteUnitaryGroup.Ew E u)) = 1 + (l : DefiniteUnitaryGroup.Ew E u) * (k : DefiniteUnitaryGroup.Ew E u) := by
      have := congrArg (fun n : ℕ => (n : DefiniteUnitaryGroup.Ew E u)) he
      push_cast at this; exact this
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  rw [map_mul] at h1
  have hM1 := nat_vle (u := u) M
  have hb1 := nat_vle (u := u) b
  by_contra hne
  have hlt' : Valued.v (M : DefiniteUnitaryGroup.Ew E u) < 1 := lt_of_le_of_ne hM1 hne
  have : Valued.v (M : DefiniteUnitaryGroup.Ew E u) * Valued.v (b : DefiniteUnitaryGroup.Ew E u) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' hb1) hlt'
  rw [h1] at this; exact lt_irrefl _ this

theorem lat_scal {N : ℕ} (g : UnitarySimilitudeShimura.GLw u N) (a : DefiniteUnitaryGroup.Ew E u) (ha : Valued.v a ≤ 1) {y : Fin N → DefiniteUnitaryGroup.Ew E u}
    (hy : y ∈ UnitarySimilitudeShimura.lat u N g) : a • y ∈ UnitarySimilitudeShimura.lat u N g := by
  obtain ⟨y₀, h₀, rfl⟩ := hy
  refine ⟨a • y₀, fun i => ?_, by rw [Matrix.mulVec_smul]⟩
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_one' ha (h₀ i)
end

open UnitaryVanishing (AllPlacesAboveLSetting LocalGroupProperties) in
theorem inv_scal (hG : LocalGroupProperties) (c : AllPlacesAboveLSetting) (δ : c.D.G) (hcomm : ∀ v g, Commute δ ((c.lw v).inc g)) {M : ℕ}
    (hM : ¬ c.L.l ∣ M) (hΛ : ∀ y ∈ c.D.Λ, M • δ⁻¹ • y ∈ c.D.Λ) (a : c.ι) :
    ∃ t : DefiniteUnitaryGroup.Ew c.E (c.v a), Valued.v t ≤ 1 ∧ ∀ y, δ⁻¹ • (c.lw a).ι₁ y = (c.lw a).ι₁ (t • y) := by
  have hcw : ∀ g, (c.lw a).cw ((c.lw a).inc g) = g := fun g => by
    have := (hG c).2.1 (Pi.mulSingle a g) a
    rwa [c.inc_one, Pi.mulSingle_eq_same] at this
  have hC : (c.lw a).cw δ⁻¹ ∈ Subgroup.center (LocalGL₃ (c.v a)) := Subgroup.mem_center_iff.2 fun g => by
    have h := ((hcomm a g).inv_left).map (c.lw a).cw
    rw [hcw] at h
    exact h.eq.symm
  obtain ⟨t, ht⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hC
  have hact : ∀ y, δ⁻¹ • (c.lw a).ι₁ y = (c.lw a).ι₁ (t • y) := fun y => by
    rw [(c.lw a).cw₁, ← ht]
    congr 1
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  refine ⟨t, ?_, hact⟩
  have i₀ : Fin (2 * Rank.r) := ⟨0, by have := Rank.pos; omega⟩
  have hmem : ∀ y : VLf (c.v a), (c.lw a).ι₁ y ∈ c.D.Λ ↔ IsIntegralLocalVector y := fun y => by
    have := (c.lw a).mem y 0 0 (zero_mem _)
    simp only [map_zero, add_zero] at this
    rw [this]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i => by simp, zero_mem _⟩⟩
  have h1 : (c.lw a).ι₁ (Pi.single i₀ 1) ∈ c.D.Λ := (hmem _).2 fun i => by
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  have h2 := hΛ _ h1
  rw [hact, ← map_nsmul, hmem] at h2
  have h3 := h2 i₀
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, nsmul_eq_mul, map_mul] at h3
  rw [valued_natCast_eq_one (c.lw a).deg c.L.prime hM, one_mul] at h3
  exact h3

open UnitaryVanishing (AllPlacesAboveLSetting LocalGroupProperties) in
theorem inv_scal₂ (hG : LocalGroupProperties) (c : AllPlacesAboveLSetting) (δ : c.D.G) (hcomm : ∀ v g, Commute δ ((c.lw v).inc g)) {M : ℕ}
    (hM : ¬ c.L.l ∣ M) (hΛ : ∀ y ∈ c.D.Λ, M • δ⁻¹ • y ∈ c.D.Λ) (a : c.ι) :
    ∃ t : DefiniteUnitaryGroup.Ew c.E (c.v a), Valued.v t ≤ 1 ∧ ∀ y, δ⁻¹ • (c.lw a).ι₂ y = (c.lw a).ι₂ (t • y) := by
  have hcw : ∀ g, (c.lw a).cw ((c.lw a).inc g) = g := fun g => by
    have := (hG c).2.1 (Pi.mulSingle a g) a
    rwa [c.inc_one, Pi.mulSingle_eq_same] at this
  have hC : (c.lw a).cw δ⁻¹ ∈ Subgroup.center (LocalGL₃ (c.v a)) := Subgroup.mem_center_iff.2 fun g => by
    have h := ((hcomm a g).inv_left).map (c.lw a).cw
    rw [hcw] at h
    exact h.eq.symm
  obtain ⟨s₂, hs₂⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 (Subgroup.inv_mem _ hC)
  obtain ⟨ν, hν⟩ := (c.lw a).cw₂ δ⁻¹
  have hact : ∀ y, δ⁻¹ • (c.lw a).ι₂ y = (c.lw a).ι₂ ((ν * s₂) • y) := fun y => by
    rw [hν, ← hs₂]
    congr 1
    funext i
    simp [Matrix.scalar_apply, mul_assoc]
  refine ⟨ν * s₂, ?_, hact⟩
  have i₀ : Fin (2 * Rank.r) := ⟨0, by have := Rank.pos; omega⟩
  have hmem : ∀ y : VLf (c.v a), (c.lw a).ι₂ y ∈ c.D.Λ ↔ IsIntegralLocalVector y := fun y => by
    have := (c.lw a).mem 0 y 0 (zero_mem _)
    simp only [map_zero, zero_add, add_zero] at this
    rw [this]
    exact ⟨fun h => h.2.1, fun h => ⟨fun i => by simp, h, zero_mem _⟩⟩
  have h1 : (c.lw a).ι₂ (Pi.single i₀ 1) ∈ c.D.Λ := (hmem _).2 fun i => by
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  have h2 := hΛ _ h1
  rw [hact, ← map_nsmul, hmem] at h2
  have h3 := h2 i₀
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, nsmul_eq_mul, map_mul] at h3
  rw [valued_natCast_eq_one (c.lw a).deg c.L.prime hM, one_mul] at h3
  rw [map_mul]; exact h3

end PrimeToLValuationEquiv
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace PrimeToLValuationEquiv
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ)
open scoped Matrix
open IwahoriModel.SG (Lev NaiveModuliObject InfiniteLevelPoint Rel)
open _root_.UnitaryShimuraModels.AbS (Hom)

variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

theorem step_kernel_map_at_place (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (m : Y'.C ⟶ Y.C)
    (hX : W.IsHeckeTranslateMap Y Y' δ m) (hcomm : ∀ v g, Commute δ ((W.lw v).inc g)) {M : ℕ} (hM : ¬ W.b.L.l ∣ M)
    (hΛ : ∀ y ∈ W.b.D.Λ, M • δ⁻¹ • y ∈ W.b.D.Λ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : W.b.O₀ →+* Ω) (hs : Function.Injective s)
    (z : Sp Ω ⟶ Y'.C) (hz : z ≫ Y'.toXL₀.f = specMapOfRingHom₂ s) (u' : NaiveModuliObject i' Ω) (hu' : (W.cz X' J').cx.IsObjectAtPoint s (z ≫ Y'.π) u')
    (zm : Sp Ω ⟶ Y.C) (hzm : z ≫ m = zm) (u : NaiveModuliObject i Ω) (hu : (W.cz X J).cx.IsObjectAtPoint s (zm ≫ Y.π) u) (mm : ℕ) (ψ : Hom u'.X u.X)
    (hgen : ∀ (p : InfiniteLevelPoint W.b.D (s.comp W.b.s₀)) (q : InfiniteLevelPoint W.b.D (s.comp W.b.s₀)) (θ : Hom p.X u'.X) (θq : Hom q.X u.X),
      Rel δ p q → IwahoriModel.SG.IsLevelImageBy i' p u' θ → IwahoriModel.SG.IsLevelImageBy i q u θq →
      ∀ y, Hom.app ψ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θq _ (q.μ.η (mm • y)))
    (e : ι) (n : ℕ) (hn : (e, n) ∈ sJ Jf) (u₁' : NaiveModuliObject i' Ω) (φ' : Hom u'.X u₁'.X)
    (R' : ((W.cz X' J').SubgroupSchemeAtPlace e n).Rep s (z ≫ Y'.pr (e, n) hn) u' u₁' φ') (u₁ : NaiveModuliObject i Ω) (φ : Hom u.X u₁.X)
    (R : ((W.cz X J).SubgroupSchemeAtPlace e n).Rep s (zm ≫ Y.pr (e, n) hn) u u₁ φ) (x : u'.X.P Ω)
    (hx : W.b.L.KernelAtPlace (W.w e) (X := IwahoriModel.IsogenyCorrespondence.toAbelianSchemeWithAction u') φ' Ω x) : Hom.app φ _ (Hom.app ψ _ x) = 0 := by
  subst hzm
  obtain ⟨P, ⟨u₀, ⟨θ₀, hθ₀⟩, h₀⟩, hpts⟩ := Y'.surj Ω s z hs hz
  obtain ⟨θ, hθ⟩ := IwahoriModel.SG.IsogenyThroughLevelPoints.isLevelImageBy_of_iso hθ₀ (UnitaryVanishing.KernelDivisibilityAtPoints.iso_at hRK.objAt hu' h₀)
  obtain ⟨Q, hPQ⟩ := IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.rel_ex (c := (W.cz X' J').cx) (s := s) P δ
  obtain ⟨⟨v₀, ⟨κ₀, hκ₀⟩, k₀⟩, hqts⟩ := hX Ω s z P Q hs ⟨⟨u₀, ⟨θ₀, hθ₀⟩, h₀⟩, hpts⟩ hPQ
  obtain ⟨κ, hκ⟩ := IwahoriModel.SG.IsogenyThroughLevelPoints.isLevelImageBy_of_iso hκ₀ (UnitaryVanishing.KernelDivisibilityAtPoints.iso_at hRK.objAt hu k₀)
  have hb1 : 1 ≤ n ∧ n < 2 * Rank.r := ⟨hn.1, hn.2.1⟩
  have K₁ := ((hKer (W.cz X' J') e _ ((W.cz X' J').SubgroupSchemeAtPlace e n) Ω s _ u' u₁' φ' P θ (by omega) (Nat.sub_le _ _) hs R' hθ
    ((W.cz X' J').dl e n) ((hG (W.cz X' J')).1 e n (by omega)).1).1).1 (hpts (e, n) hn)
  have K₂ := ((hKer (W.cz X J) e _ ((W.cz X J).SubgroupSchemeAtPlace e n) Ω s _ u u₁ φ Q κ (by omega) (Nat.sub_le _ _) hs R hκ
    ((W.cz X J).dl e n) ((hG (W.cz X J)).1 e n (by omega)).1).1).1 (hqts (e, n) hn)
  obtain ⟨k, hk, -⟩ := hx.2
  obtain ⟨y, rfl⟩ := UnitaryVanishing.TorsionMarkingLocal.gRead_char P θ hθ e x ⟨_, pow_pos W.b.L.prime.pos k, hk⟩ hx.2
  have hy := (K₁ y).1 hx.1
  obtain ⟨t, ht, hact⟩ := inv_scal hG (W.cz X' J') δ hcomm hM hΛ e
  have e1 : (W.lw e).ι₁ y = δ • (W.lw e).ι₁ (t • y) := by
    rw [← hact, smul_inv_smul]
  rw [UnitaryVanishing.TorsionMarkingLocal.gRead_apply, e1, hgen P Q θ κ hPQ hθ hκ, ← map_nsmul]
  refine (K₂ _).2 ?_
  have : (W.b.L.l : DefiniteUnitaryGroup.Ew W.E (W.v e)) • (mm • t • y) = ((mm : DefiniteUnitaryGroup.Ew W.E (W.v e)) * t) • ((W.b.L.l : DefiniteUnitaryGroup.Ew W.E (W.v e)) • y) := by
    rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew W.E (W.v e)), smul_smul, smul_smul, smul_smul]
    ring_nf
  rw [this]
  exact lat_scal _ _ (by rw [map_mul]; exact mul_le_one' (nat_vle _) ht) hy

theorem intV_smul_of_valuation_le_one {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {a : DefiniteUnitaryGroup.Ew E v} (ha : Valued.v a ≤ 1)
    {y : VLf v} (hy : IsIntegralLocalVector y) : IsIntegralLocalVector (a • y) := fun i => by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_one' ha (hy i)

open UnitaryVanishing.TorsionMarkingLocal in
theorem read_two {c : AllPlacesAboveLSetting} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : c.O₀ →+* Ω} {u : NaiveModuliObject c.i Ω}
    (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X) (hp : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ) (a : c.ι)
    (x : u.X.P Ω) (ht : IsTors x) (h : c.L.IsPrimaryPoint (objectWithAction u) (c.L.c (c.w a)) x) :
    ∃ y, x = Hom.app θ _ (p.μ.η ((c.lw a).ι₂ y)) := by
  have : IsIso (Hom.m θ) := hp.1
  obtain ⟨x', rfl⟩ := _root_.UnitaryShimuraModels.Lvc.app_surj θ _ x
  have ht' : IsTors x' := by
    obtain ⟨n, hn, hx⟩ := ht
    exact ⟨n, hn, th_inj p θ hp (by rw [map_nsmul, hx])⟩
  have h2 : ∀ b (x : p.X.P Ω), Hom.app θ _ (_root_.UnitaryShimuraModels.orderActionOnPoints p.i b x) = _root_.UnitaryShimuraModels.orderActionOnPoints u.ι b (Hom.app θ _ x) :=
    fun b x => IwahoriModel.KernelSplittingProjector.app_act (X := p.toPObj.ob) (Y := objectWithAction u) hp.2.1 b x
  have hx' : c.L.IsPrimaryPoint p.toPObj.ob (c.L.c (c.w a)) x' :=
    primary_of_primary_map c.L (X := p.toPObj.ob) (Y := objectWithAction u) (Hom.app θ _) (fun m x _ => map_nsmul _ _ _)
      (fun b x _ => h2 b x) (fun x _ h => th_inj p θ hp h) ht' h
  obtain ⟨y, rfl⟩ := IwahoriModel.DivisibilityDegreeOnPoints.char_two (c.lw a) p hx'
  exact ⟨y, rfl⟩

theorem step_kernel_map_at_conj_place (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (m : Y'.C ⟶ Y.C)
    (hX : W.IsHeckeTranslateMap Y Y' δ m) (hcomm : ∀ v g, Commute δ ((W.lw v).inc g)) {M : ℕ} (hM : ¬ W.b.L.l ∣ M)
    (hΛ : ∀ y ∈ W.b.D.Λ, M • δ⁻¹ • y ∈ W.b.D.Λ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : W.b.O₀ →+* Ω) (hs : Function.Injective s)
    (z : Sp Ω ⟶ Y'.C) (hz : z ≫ Y'.toXL₀.f = specMapOfRingHom₂ s) (u' : NaiveModuliObject i' Ω) (hu' : (W.cz X' J').cx.IsObjectAtPoint s (z ≫ Y'.π) u')
    (zm : Sp Ω ⟶ Y.C) (hzm : z ≫ m = zm) (u : NaiveModuliObject i Ω) (hu : (W.cz X J).cx.IsObjectAtPoint s (zm ≫ Y.π) u) (mm : ℕ) (ψ : Hom u'.X u.X)
    (hgen : ∀ (p : InfiniteLevelPoint W.b.D (s.comp W.b.s₀)) (q : InfiniteLevelPoint W.b.D (s.comp W.b.s₀)) (θ : Hom p.X u'.X) (θq : Hom q.X u.X),
      Rel δ p q → IwahoriModel.SG.IsLevelImageBy i' p u' θ → IwahoriModel.SG.IsLevelImageBy i q u θq →
      ∀ y, Hom.app ψ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θq _ (q.μ.η (mm • y)))
    (e : ι) (n : ℕ) (hn : (e, n) ∈ sJ Jf) (u₁' : NaiveModuliObject i' Ω) (φ' : Hom u'.X u₁'.X)
    (R' : ((W.cz X' J').SubgroupSchemeAtPlace e n).Rep s (z ≫ Y'.pr (e, n) hn) u' u₁' φ') (u₁ : NaiveModuliObject i Ω) (φ : Hom u.X u₁.X)
    (R : ((W.cz X J).SubgroupSchemeAtPlace e n).Rep s (zm ≫ Y.pr (e, n) hn) u u₁ φ) (x : u'.X.P Ω)
    (hx : W.b.L.KernelAtPlace (W.b.L.c (W.w e)) (X := IwahoriModel.IsogenyCorrespondence.toAbelianSchemeWithAction u') φ' Ω x) : Hom.app φ _ (Hom.app ψ _ x) = 0 := by
  subst hzm
  obtain ⟨P, ⟨u₀, ⟨θ₀, hθ₀⟩, h₀⟩, hpts⟩ := Y'.surj Ω s z hs hz
  obtain ⟨θ, hθ⟩ := IwahoriModel.SG.IsogenyThroughLevelPoints.isLevelImageBy_of_iso hθ₀ (UnitaryVanishing.KernelDivisibilityAtPoints.iso_at hRK.objAt hu' h₀)
  obtain ⟨Q, hPQ⟩ := IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.rel_ex (c := (W.cz X' J').cx) (s := s) P δ
  obtain ⟨⟨v₀, ⟨κ₀, hκ₀⟩, k₀⟩, hqts⟩ := hX Ω s z P Q hs ⟨⟨u₀, ⟨θ₀, hθ₀⟩, h₀⟩, hpts⟩ hPQ
  obtain ⟨κ, hκ⟩ := IwahoriModel.SG.IsogenyThroughLevelPoints.isLevelImageBy_of_iso hκ₀ (UnitaryVanishing.KernelDivisibilityAtPoints.iso_at hRK.objAt hu k₀)
  have hb1 : 1 ≤ n ∧ n < 2 * Rank.r := ⟨hn.1, hn.2.1⟩
  obtain ⟨P₂, hP₂⟩ := hpts (e, n) hn
  obtain ⟨Q₂, hQ₂⟩ := hqts (e, n) hn
  obtain ⟨θ₂, hθ₂, K₁⟩ := (hKer (W.cz X' J') e _ ((W.cz X' J').SubgroupSchemeAtPlace e n) Ω s _ u' u₁' φ' P θ (by omega) (Nat.sub_le _ _)
    hs R' hθ ((W.cz X' J').dl e n) ((hG (W.cz X' J')).1 e n (by omega)).1).2 P₂ hP₂
  obtain ⟨κ₂, hκ₂, K₂⟩ := (hKer (W.cz X J) e _ ((W.cz X J).SubgroupSchemeAtPlace e n) Ω s _ u u₁ φ Q κ (by omega) (Nat.sub_le _ _)
    hs R hκ ((W.cz X J).dl e n) ((hG (W.cz X J)).1 e n (by omega)).1).2 Q₂ hQ₂
  obtain ⟨k, hk, -⟩ := hx.2
  obtain ⟨y, rfl⟩ := read_two (c := W.cz X' J') P θ hθ e x ⟨_, pow_pos W.b.L.prime.pos k, hk⟩ hx.2
  set g := (W.cz X' J').dl e n with hg
  have e2 : ∀ y' : VLf (W.v e), (W.lw e).ι₂ y' = (W.lw e).inc g • (W.lw e).ι₂ (g.valᵀ *ᵥ y') := fun y' => by
    have := (W.lw e).inc₂ g⁻¹ y'
    rw [inv_inv] at this
    rw [← this, map_inv, smul_inv_smul]
  have hy : IsIntegralLocalVector (W.b.L.l • (g.valᵀ *ᵥ y)) := by
    have h0 := hx.1
    rw [e2, K₁, ← map_nsmul] at h0
    exact (IwahoriModel.DivisibilityDegreeOnPoints.eta_two (W.lw e) P₂ _).1 (UnitaryVanishing.TorsionMarkingLocal.th_inj (c := W.cz X' J') P₂ θ₂ hθ₂ h0)
  obtain ⟨t, ht, hact⟩ := inv_scal₂ hG (W.cz X' J') δ hcomm hM hΛ e
  have e1 : (W.lw e).ι₂ y = δ • (W.lw e).ι₂ (t • y) := by
    rw [← hact, smul_inv_smul]
  rw [e1, hgen P Q θ κ hPQ hθ hκ, ← map_nsmul, e2, K₂, ← map_nsmul,
    (IwahoriModel.DivisibilityDegreeOnPoints.eta_two (W.lw e) Q₂ _).2, map_zero]
  have : W.b.L.l • (g.valᵀ *ᵥ (mm • t • y)) = ((mm : DefiniteUnitaryGroup.Ew W.E (W.v e)) * t) • (W.b.L.l • (g.valᵀ *ᵥ y)) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew W.E (W.v e)) mm,
      ← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew W.E (W.v e)) W.b.L.l, smul_smul, smul_smul,
      ← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew W.E (W.v e)) W.b.L.l, smul_smul]
    congr 1; ring
  rw [this]
  exact intV_smul_of_valuation_le_one (by rw [map_mul]; exact mul_le_one' (nat_vle _) ht) hy

end PrimeToLValuationEquiv
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace PrimeToLValuationEquiv
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ IsogenyChainsAtPoint)
open IwahoriModel.SG (Lev)
open IwahoriModel.IsogenyCorrespondence (toAbelianSchemeWithAction)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)

section
variable {T A : Type} [CommRing T] [Field A] [Algebra T A] {g : ℕ}

theorem baseChange_point_app {X Z : _root_.UnitaryShimuraModels.AbS T g} {X' Z' : _root_.UnitaryShimuraModels.AbS A g} {gX : X'.A ⟶ X.A} {gZ : Z'.A ⟶ Z.A}
    (bX : X'.P A →+ X.P A) (hbX : ∀ x, (bX x).1 = x.1 ≫ gX) (bZ : Z'.P A →+ Z.P A) (hbZ : ∀ x, (bZ x).1 = x.1 ≫ gZ)
    (f : Hom X Z) (f' : Hom X' Z') (hf : Hom.m f' ≫ gZ = gX ≫ Hom.m f) (x : X'.P A) :
    bZ (Hom.app f' _ x) = Hom.app f _ (bX x) :=
  Subtype.ext (by rw [hbZ, Hom.app_val, Hom.app_val, hbX, Category.assoc, hf, Category.assoc])

theorem primary_of_baseChange {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : IwahoriModel.SplitPlaceIdempotents O W) (w : W)
    {X : IwahoriModel.AbelianSchemeWithAction O T g} {X' : IwahoriModel.AbelianSchemeWithAction O A g} {a : X'.X.A ⟶ X.X.A}
    (lin : ∀ b, Hom.m (_root_.UnitaryShimuraModels.AbS.End.h (X'.i b)) ≫ a = a ≫ Hom.m (_root_.UnitaryShimuraModels.AbS.End.h (X.i b)))
    (b : X'.X.P A →+ X.X.P A) (hb : ∀ x, (b x).1 = x.1 ≫ a) (hinj : Function.Injective b) (x : X'.X.P A)
    (h : L.IsPrimaryPoint X w (b x)) : L.IsPrimaryPoint X' w x := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, hinj (by rw [map_nsmul, h1, map_zero]), hinj ?_⟩
  have := baseChange_point_app b hb b hb _ _ (lin ((1 - L.e w) ^ n)) x
  show b (Hom.app _ _ x) = b 0
  rw [this, map_zero]; exact h2
end

variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

theorem pts_mid' (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
    (m : Y'.C ⟶ Y.C) (hJ : UnitaryVanishing.OkJ Jf) (hH : W.IsHeckeMapPrimeToL X X' δ a) (hX : W.IsHeckeTranslateMap Y Y' δ m)
    {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] (s : W.b.O₀ →+* T) (hs : Function.Injective s)
    (z : Sp T ⟶ Y'.C)
    (hzf : z ≫ Y'.toXL₀.f = specMapOfRingHom₂ s) (KT' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s z) (KT : IsogenyChainsAtPoint (c := W.cz X J) Y s (z ≫ m))
    (mm : ℕ) (ψ : Hom KT'.u.X KT.u.X) (hgen : IsogenyEquivTransfer.GenCl W.b.s₀ s δ mm KT'.u KT.u ψ) (e : ι) (n : ℕ)
    (hn : n ∈ Jf e) (hn1 : 1 ≤ n) (hn2 : n < 2 * Rank.r)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra T Ω] [FaithfulSMul T Ω] :
    (∀ x : (toAbelianSchemeWithAction KT'.u).X.P Ω, W.b.L.KernelAtPlace (W.w e) ((KT'.C e).y n).f Ω x →
      Hom.app (Hom.comp ((KT.C e).y n).f ψ) _ x = 0) ∧
    ∀ x : (toAbelianSchemeWithAction KT'.u).X.P Ω, W.b.L.KernelAtPlace (W.b.L.c (W.w e)) ((KT'.C e).y n).f Ω x →
      Hom.app (Hom.comp ((KT.C e).y n).f ψ) _ x = 0 := by
  have hσ : Function.Injective (algebraMap T Ω) := (faithfulSMul_iff_algebraMap_injective T Ω).1 inferInstance
  have hσs : Function.Injective ((algebraMap T Ω).comp s) := hσ.comp hs
  obtain ⟨K', e', hn', hc'⟩ := (hCh (W.cz X' J') Jf Y' T s hJ).2.1 z KT' Ω (algebraMap T Ω)
  obtain ⟨K, eK, hnK, hcK⟩ := (hCh (W.cz X J) Jf Y T s hJ).2.1 (z ≫ m) KT Ω (algebraMap T Ω)
  obtain ⟨ea', hea'⟩ := hc' e
  obtain ⟨eaK, heaK⟩ := hcK e
  obtain ⟨bψ, hbψ⟩ := _root_.UnitaryShimuraModels.bcHom_holds T Ω (algebraMap T Ω) _ _ KT'.u.X K'.u.X e' KT.u.X K.u.X eK hn'.1 hnK.1
  have eψ : Hom.m (bψ ψ) ≫ eK = e' ≫ Hom.m ψ := (hbψ ψ).1
  have ob : IwahoriModel.SG.ObjectBaseChange₂ := IwahoriModel.SG.objectBaseChange_of_hom_baseChange _root_.UnitaryShimuraModels.bcEx_holds _root_.UnitaryShimuraModels.bcHom_holds
  have hgenΩ : ∀ (p q : IwahoriModel.SG.InfiniteLevelPoint W.b.D (((algebraMap T Ω).comp s).comp W.b.s₀)) (θ : Hom p.X K'.u.X)
      (θq : Hom q.X K.u.X), IwahoriModel.SG.Rel δ p q → IwahoriModel.SG.IsLevelImageBy i' p K'.u θ → IwahoriModel.SG.IsLevelImageBy i q K.u θq →
      ∀ y, Hom.app (bψ ψ) _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θq _ (q.μ.η (mm • y)) :=
    fun p q θ θq hr h1 h2 y => IwahoriModel.IsogenyChartGluing.charZero_condition_baseChange _root_.UnitaryShimuraModels.bcHom_holds ob hgen hσs hn' hnK eψ hr h1 h2 y
  have hmem : (e, n) ∈ sJ Jf := ⟨hn1, hn2, hn⟩
  obtain ⟨u₁', φ', hp₁', R', hy'⟩ := K'.rep (e, n) hmem
  obtain ⟨u₁, φ, hp₁, R, hy⟩ := K.rep (e, n) hmem
  have st' := hea'.2.2 n hn
  have stK := heaK.2.2 n hn
  obtain ⟨b', hb'i, hb'⟩ := UnitaryVanishing.TorsionBijectiveMaps.exists_baseChange_points_bijective hn'.1
  obtain ⟨bK, -, hbK⟩ := UnitaryVanishing.TorsionBijectiveMaps.exists_baseChange_points_bijective hnK.1
  obtain ⟨bt', hbt'i, hbt'⟩ := UnitaryVanishing.TorsionBijectiveMaps.exists_baseChange_points_bijective st'.1.bc
  obtain ⟨btK, hbtKi, hbtK⟩ := UnitaryVanishing.TorsionBijectiveMaps.exists_baseChange_points_bijective stK.1.bc
  have hz : (specMapOfRingHom₂ (algebraMap T Ω) ≫ z) ≫ Y'.toXL₀.f = specMapOfRingHom₂ ((algebraMap T Ω).comp s) := by
    rw [Category.assoc, hzf]; exact (_root_.UnitaryShimuraModels.SpecialisationMapLemmas.specMap_comp₂₄ _ _).symm
  have down : ∀ x' : K'.u.X.P Ω, Hom.app ((KT'.C e).y n).f _ (b' x') = 0 → Hom.app φ' _ x' = 0 := fun x' h0 => by
    have c1 := baseChange_point_app b' hb' bt' hbt' _ _ st'.2.2 x'
    rw [← c1, ← map_zero bt'] at h0
    have h1 := hbt'i.1 h0
    rw [hy'] at h1
    exact h1
  have up : ∀ x' : K'.u.X.P Ω, Hom.app φ _ (Hom.app (bψ ψ) _ x') = 0 →
      Hom.app (Hom.comp ((KT.C e).y n).f ψ) _ (b' x') = 0 := fun x' h0 => by
    have c1 := baseChange_point_app bK hbK btK hbtK _ _ stK.2.2 (Hom.app (bψ ψ) _ x')
    have c2 := baseChange_point_app b' hb' bK hbK ψ (bψ ψ) eψ x'
    rw [Hom.comp_app, ← c2, ← c1]
    have : Hom.app ((K.C e).y n).f _ (Hom.app (bψ ψ) _ x') = 0 := by rw [hy]; exact h0
    rw [this, map_zero]
  have hl := st'.1.lin
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨x', rfl⟩ := hb'i.2 x
    refine up x' (step_kernel_map_at_place hRK hKer hG W Y Y' δ m hX hH.comm hH.int.choose_spec.1
      (fun y hy => (hH.int.choose_spec.2 y hy).2) _ hσs _ hz K'.u K'.hu _ (Category.assoc _ _ _) K.u K.hu mm
      (bψ ψ) hgenΩ e n hmem u₁' φ' R' u₁ φ R x' ⟨down x' hx.1, ?_⟩)
    exact primary_of_baseChange (X := toAbelianSchemeWithAction KT'.u) (X' := toAbelianSchemeWithAction K'.u) W.b.L _ hn'.2.1 b' hb' hb'i.1 x' hx.2
  · obtain ⟨x', rfl⟩ := hb'i.2 x
    refine up x' (step_kernel_map_at_conj_place hRK hKer hG W Y Y' δ m hX hH.comm hH.int.choose_spec.1
      (fun y hy => (hH.int.choose_spec.2 y hy).2) _ hσs _ hz K'.u K'.hu _ (Category.assoc _ _ _) K.u K.hu mm
      (bψ ψ) hgenΩ e n hmem u₁' φ' R' u₁ φ R x' ⟨down x' hx.1, ?_⟩)
    exact primary_of_baseChange (X := toAbelianSchemeWithAction KT'.u) (X' := toAbelianSchemeWithAction K'.u) W.b.L _ hn'.2.1 b' hb' hb'i.1 x' hx.2

end PrimeToLValuationEquiv
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace PrimeToLValuationEquiv
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ IsogenyChainsAtPoint)
open IwahoriModel.SG (Lev)
open IwahoriModel.IsogenyCorrespondence (toAbelianSchemeWithAction)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)

variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

theorem pts_mid (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist)
    (hLE : UnitaryVanishing.LevelModelsExist) (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hCJ : HeckeCorrCompatPrimeToL)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
    (m : Y'.C ⟶ Y.C) (hJ : UnitaryVanishing.OkJ Jf) (hH : W.IsHeckeMapPrimeToL X X' δ a)
    (hm : m ≫ Y.π = Y'.π ≫ a) (hX : W.IsHeckeTranslateMap Y Y' δ m)
    {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] (s : W.b.O₀ →+* T) (hs : Function.Injective s)
    (z : Sp T ⟶ Y'.C)
    (hzf : z ≫ Y'.toXL₀.f = specMapOfRingHom₂ s) (KT' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s z) (KT : IsogenyChainsAtPoint (c := W.cz X J) Y s (z ≫ m))
    (mm N : ℕ) (ψ : Hom KT'.u.X KT.u.X) (χ : Hom KT.u.X KT'.u.X) (hmm : ¬ W.b.L.l ∣ mm) (hN : ¬ W.b.L.l ∣ N)
    (hN0 : 0 < N)
    (hψ : IsOrderLinearHom KT'.u.ι KT.u.ι ψ) (hχ : IsOrderLinearHom KT.u.ι KT'.u.ι χ) (hχψ : Hom.comp χ ψ = N • Hom.id _)
    (hψχ : Hom.comp ψ χ = N • Hom.id _) (hgen : IsogenyEquivTransfer.GenCl W.b.s₀ s δ mm KT'.u KT.u ψ) (e : ι) (n : ℕ) (hn : n ∈ Jf e) (hn1 : 1 ≤ n) (hn2 : n < 2 * Rank.r)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra T Ω] [FaithfulSMul T Ω] :
    (∀ x : (toAbelianSchemeWithAction KT'.u).X.P Ω, W.b.L.KernelAtPlace (W.w e) ((KT'.C e).y n).f Ω x →
      Hom.app (Hom.comp ((KT.C e).y n).f ψ) _ x = 0) ∧
    ∀ x : (toAbelianSchemeWithAction KT'.u).X.P Ω, W.b.L.KernelAtPlace (W.b.L.c (W.w e)) ((KT'.C e).y n).f Ω x →
      Hom.app (Hom.comp ((KT.C e).y n).f ψ) _ x = 0 :=
  pts_mid' hRK hKer hG hCh W Y Y' δ a m hJ hH hX s hs z hzf KT' KT mm ψ hgen e n hn hn1 hn2 Ω

theorem core_mid (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist)
    (hLE : UnitaryVanishing.LevelModelsExist) (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hCJ : HeckeCorrCompatPrimeToL)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
    (m : Y'.C ⟶ Y.C) (hJ : UnitaryVanishing.OkJ Jf) (hH : W.IsHeckeMapPrimeToL X X' δ a)
    (hm : m ≫ Y.π = Y'.π ≫ a) (hX : W.IsHeckeTranslateMap Y Y' δ m)
    {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] (s : W.b.O₀ →+* T) (hs : Function.Injective s)
    (z : Sp T ⟶ Y'.C)
    (hzf : z ≫ Y'.toXL₀.f = specMapOfRingHom₂ s) (KT' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s z) (KT : IsogenyChainsAtPoint (c := W.cz X J) Y s (z ≫ m))
    (mm N : ℕ) (ψ : Hom KT'.u.X KT.u.X) (χ : Hom KT.u.X KT'.u.X) (hmm : ¬ W.b.L.l ∣ mm) (hN : ¬ W.b.L.l ∣ N)
    (hN0 : 0 < N)
    (hψ : IsOrderLinearHom KT'.u.ι KT.u.ι ψ) (hχ : IsOrderLinearHom KT.u.ι KT'.u.ι χ) (hχψ : Hom.comp χ ψ = N • Hom.id _)
    (hψχ : Hom.comp ψ χ = N • Hom.id _) (hgen : IsogenyEquivTransfer.GenCl W.b.s₀ s δ mm KT'.u KT.u ψ) (e : ι) (n : ℕ) (hn : n ∈ Jf e) (hn1 : 1 ≤ n) (hn2 : n < 2 * Rank.r) :
    W.b.L.Eqv (W.w e) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) := by
  have hK := hRK.basicHypotheses
  have hdv := hK.dv _ _ W.b.L W.b.D.g T
  have qψ : IsLinearQuasiInvertible (X := toAbelianSchemeWithAction KT'.u) (Y := toAbelianSchemeWithAction KT.u) ψ := ⟨hψ, χ, N, hN0, hχψ⟩
  have qf' := isQ_chain_map_of_mem (KT'.C e) n hn
  have qf := isQ_chain_map_of_mem (KT.C e) n hn
  have qc := hdv.2.2.1 (toAbelianSchemeWithAction KT'.u) (toAbelianSchemeWithAction KT.u) _ ψ _ qψ qf
  have : CharZero T := charZero_of_injective_ringHom hs
  have hinj : Function.Injective (algebraMap T (AlgebraicClosure (FractionRing T))) := by
    rw [IsScalarTower.algebraMap_eq T (FractionRing T) (AlgebraicClosure (FractionRing T))]
    exact (algebraMap (FractionRing T) _).injective.comp (IsFractionRing.injective T _)
  have : FaithfulSMul T (AlgebraicClosure (FractionRing T)) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : CharZero (AlgebraicClosure (FractionRing T)) := charZero_of_injective_ringHom hinj
  have dψ : ∀ u, W.b.L.HasKernelDegreeAtPlace (X := toAbelianSchemeWithAction KT'.u) u ψ 0 := fun u =>
    ((hK.dg _ _ W.b.L W.b.D.g T u (toAbelianSchemeWithAction KT'.u) (toAbelianSchemeWithAction KT.u) (toAbelianSchemeWithAction KT'.u) ψ qψ).2.2.2.2.1).2
      ⟨(N : _), χ, (hdv.1 u).2.2.2.2.2.1 N hN, by rw [IwahoriModel.OrderActionQuasiInverse.act_nat, hχψ, Hom.id_comp]⟩
  have key : ∀ u d, W.b.L.HasKernelDegreeAtPlace u ((KT'.C e).y n).f d → W.b.L.HasKernelDegreeAtPlace u ((KT.C e).y n).f d →
      (∀ x : (toAbelianSchemeWithAction KT'.u).X.P (AlgebraicClosure (FractionRing T)), W.b.L.KernelAtPlace u ((KT'.C e).y n).f _ x →
        Hom.app (Hom.comp ((KT.C e).y n).f ψ) _ x = 0) →
      W.b.L.Eqv u ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) := fun u d h1 h2 hx => by
    have dv1 := (hDK.genK _ _ W.b.L W.b.D.g (AlgebraicClosure (FractionRing T)) T u _ _ _ qf').2 _
      (Hom.comp ((KT.C e).y n).f ψ) qc.1 hx
    have dc := (hK.dg _ _ W.b.L W.b.D.g T u (toAbelianSchemeWithAction KT'.u) (toAbelianSchemeWithAction KT.u) _ ψ qψ).2.2.1 _ 0 d qf (dψ u) h2
    rw [zero_add] at dc
    exact ⟨dv1, ((hK.dg _ _ W.b.L W.b.D.g T u (toAbelianSchemeWithAction KT'.u) _ _ ((KT'.C e).y n).f qf').2.2.2.1 _ d d qc h1 dc
      dv1).2 rfl⟩
  obtain ⟨pw, pc⟩ := pts_mid hRK hDK hKer hG hCh hLE hPts hCJ W Y Y' δ a m hJ hH hm hX s hs z hzf KT' KT mm N ψ χ hmm
    hN hN0 hψ hχ hχψ hψχ hgen e n hn hn1 hn2 (AlgebraicClosure (FractionRing T))
  exact ⟨key _ _ ((KT'.C e).typ n hn).2.dg ((KT.C e).typ n hn).2.dg pw,
    key _ _ ((KT'.C e).typ n hn).2.dgc ((KT.C e).typ n hn).2.dgc pc⟩

end PrimeToLValuationEquiv
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace PrimeToLValuationEquiv
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ IsogenyChainsAtPoint)
open IwahoriModel.SG (Lev)
open IwahoriModel.IsogenyCorrespondence (toAbelianSchemeWithAction)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)

variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

theorem core_T (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist)
    (hLE : UnitaryVanishing.LevelModelsExist) (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hCJ : HeckeCorrCompatPrimeToL)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
    (m : Y'.C ⟶ Y.C) (hJ : UnitaryVanishing.OkJ Jf) (hH : W.IsHeckeMapPrimeToL X X' δ a)
    (hm : m ≫ Y.π = Y'.π ≫ a) (hX : W.IsHeckeTranslateMap Y Y' δ m)
    {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] (s : W.b.O₀ →+* T) (hs : Function.Injective s)
    (z : Sp T ⟶ Y'.C)
    (hzf : z ≫ Y'.toXL₀.f = specMapOfRingHom₂ s) (KT' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s z) (KT : IsogenyChainsAtPoint (c := W.cz X J) Y s (z ≫ m))
    (mm N : ℕ) (ψ : Hom KT'.u.X KT.u.X) (χ : Hom KT.u.X KT'.u.X) (hmm : ¬ W.b.L.l ∣ mm) (hN : ¬ W.b.L.l ∣ N)
    (hN0 : 0 < N)
    (hψ : IsOrderLinearHom KT'.u.ι KT.u.ι ψ) (hχ : IsOrderLinearHom KT.u.ι KT'.u.ι χ) (hχψ : Hom.comp χ ψ = N • Hom.id _)
    (hψχ : Hom.comp ψ χ = N • Hom.id _) (hgen : IsogenyEquivTransfer.GenCl W.b.s₀ s δ mm KT'.u KT.u ψ) (e : ι) :
    ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) := by
  intro n hn
  have hK := hRK.basicHypotheses
  have qψ : IsLinearQuasiInvertible (X := toAbelianSchemeWithAction KT'.u) (Y := toAbelianSchemeWithAction KT.u) ψ := ⟨hψ, χ, N, hN0, hχψ⟩
  have qf' := isQ_chain_map_of_mem (KT'.C e) n hn
  have qf := isQ_chain_map_of_mem (KT.C e) n hn
  have hle := ((KT'.C e).typ n hn).1
  have H' := hRK.height _ _ W.b.L W.b.D.g T (W.b.L.c (W.w e)) (toAbelianSchemeWithAction KT'.u) W.b.D.g_pos W.b.D.rk
  have H := hRK.height _ _ W.b.L W.b.D.g T (W.b.L.c (W.w e)) (toAbelianSchemeWithAction KT.u) W.b.D.g_pos W.b.D.rk
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have a1 : W.b.L.Eqv (W.w e) ((KT'.C e).y 0).f (W.b.L.mul (toAbelianSchemeWithAction KT'.u) 0) := eqv_0w (KT'.C e) hK hn
    have a2 : W.b.L.Eqv (W.w e) ((KT.C e).y 0).f (W.b.L.mul (toAbelianSchemeWithAction KT.u) 0) := eqv_0w (KT.C e) hK hn
    have a3 : W.b.L.Eqv (W.b.L.c (W.w e)) ((KT'.C e).y 0).f (W.b.L.mul (toAbelianSchemeWithAction KT'.u) 2) := eqv_0c (KT'.C e) hK H' hn
    have a4 : W.b.L.Eqv (W.b.L.c (W.w e)) ((KT.C e).y 0).f (W.b.L.mul (toAbelianSchemeWithAction KT.u) 2) := eqv_0c (KT.C e) hK H hn
    exact ⟨eqv_mul (X' := toAbelianSchemeWithAction KT'.u) (X := toAbelianSchemeWithAction KT.u) hK _ _ _ ψ χ N hN hχψ 0 qf' qf qψ a1 a2, eqv_mul (X' := toAbelianSchemeWithAction KT'.u) (X := toAbelianSchemeWithAction KT.u) hK _ _ _ ψ χ N hN hχψ 2 qf' qf qψ a3 a4⟩
  rcases hle.lt_or_eq with hn2 | rfl
  · exact core_mid hRK hDK hKer hG hCh hLE hPts hCJ W Y Y' δ a m hJ hH hm hX s hs z hzf KT' KT mm N ψ χ hmm hN hN0
      hψ hχ hχψ hψχ hgen e n hn hn1 hn2
  · have t' : ¬ W.b.L.l ∣ i'.t := (W.cz X' J').ht
    have t : ¬ W.b.L.l ∣ i.t := (W.cz X J).ht
    have a1 : W.b.L.Eqv (W.w e) ((KT'.C e).y (2 * Rank.r)).f (W.b.L.mul (toAbelianSchemeWithAction KT'.u) 1) := eqv_rw (KT'.C e) hK hn
    have a2 : W.b.L.Eqv (W.w e) ((KT.C e).y (2 * Rank.r)).f (W.b.L.mul (toAbelianSchemeWithAction KT.u) 1) := eqv_rw (KT.C e) hK hn
    have a3 : W.b.L.Eqv (W.b.L.c (W.w e)) ((KT'.C e).y (2 * Rank.r)).f (W.b.L.mul (toAbelianSchemeWithAction KT'.u) 1) :=
      eqv_rc (KT'.C e) hK t' hn
    have a4 : W.b.L.Eqv (W.b.L.c (W.w e)) ((KT.C e).y (2 * Rank.r)).f (W.b.L.mul (toAbelianSchemeWithAction KT.u) 1) :=
      eqv_rc (KT.C e) hK t hn
    exact ⟨eqv_mul (X' := toAbelianSchemeWithAction KT'.u) (X := toAbelianSchemeWithAction KT.u) hK _ _ _ ψ χ N hN hχψ 1 qf' qf qψ a1 a2, eqv_mul (X' := toAbelianSchemeWithAction KT'.u) (X := toAbelianSchemeWithAction KT.u) hK _ _ _ ψ χ N hN hχψ 1 qf' qf qψ a3 a4⟩

end PrimeToLValuationEquiv
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace IsogenyEquivTransfer
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ IsogenyChainsAtPoint)
open IwahoriModel.SG (Lev)
open IwahoriModel.IsogenyCorrespondence (toAbelianSchemeWithAction)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)

section Eq
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {V : Type} [Fintype V]
  {L : SplitPlaceIdempotents O V} {g : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem hom_assoc {g₁ g₂ g₃ g₄ : ℕ} {A₁ : _root_.UnitaryShimuraModels.AbS R g₁} {A₂ : _root_.UnitaryShimuraModels.AbS R g₂} {A₃ : _root_.UnitaryShimuraModels.AbS R g₃}
    {A₄ : _root_.UnitaryShimuraModels.AbS R g₄} (f₃ : Hom A₃ A₄) (f₂ : Hom A₂ A₃) (f₁ : Hom A₁ A₂) :
    Hom.comp (Hom.comp f₃ f₂) f₁ = Hom.comp f₃ (Hom.comp f₂ f₁) :=
  Hom.ext' (by simp only [Hom.comp_m, Category.assoc])

theorem eqv_trans (hK : LocalIsogenyCalculus) {w : V} {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X)
    (f₃ : Hom X.X Y₃.X) (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) (q₃ : IsLinearQuasiInvertible f₃) (h₁ : L.Eqv w f₁ f₂) (h₂ : L.Eqv w f₂ f₃) :
    L.Eqv w f₁ f₃ := by
  have D := fun (Y Y' : AbelianSchemeWithAction O R g) (a : Hom X.X Y.X) (b : Hom X.X Y'.X) (qa : IsLinearQuasiInvertible a) (qb : IsLinearQuasiInvertible b) =>
    ((hK.dv O V L g R).2.2.2.2.2 w X Y Y' a b qa qb.1).1
  refine ⟨(D _ _ f₁ f₃ q₁ q₃).2 ?_, (D _ _ f₃ f₁ q₃ q₁).2 ?_⟩
  · exact fun T _ _ x hx => ((D _ _ f₂ f₃ q₂ q₃).1 h₂.1) T x (((D _ _ f₁ f₂ q₁ q₂).1 h₁.1) T x hx)
  · exact fun T _ _ x hx => ((D _ _ f₂ f₁ q₂ q₁).1 h₁.2) T x (((D _ _ f₃ f₂ q₃ q₂).1 h₂.2) T x hx)

theorem eqv_pre (hK : LocalIsogenyCalculus) {w : V} {Z X Y₁ Y₂ : AbelianSchemeWithAction O R g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) (h : Hom Z.X X.X)
    (qh : IsLinearQuasiInvertible h) (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) (e : L.Eqv w f₁ f₂) : L.Eqv w (Hom.comp f₁ h) (Hom.comp f₂ h) :=
  ⟨(((hK.dv O V L g R).2.2.2.2.2 w X Y₁ Y₂ f₁ f₂ q₁ q₂.1).2.1 Z h qh).2 e.1,
    (((hK.dv O V L g R).2.2.2.2.2 w X Y₂ Y₁ f₂ f₁ q₂ q₁.1).2.1 Z h qh).2 e.2⟩

theorem isQ_comp (hK : LocalIsogenyCalculus) (L₀ : SplitPlaceIdempotents O V) {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (q : IsLinearQuasiInvertible f) (q' : IsLinearQuasiInvertible f') :
    IsLinearQuasiInvertible (Hom.comp f' f) := (hK.dv O V L₀ g R).2.2.1 X Y Z f f' q q'

theorem isQ_of_comp_eq_id {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X X.X} (hl : IsOrderLinearHom X.i Y.i f) (h : Hom.comp f' f = Hom.id _) :
    IsLinearQuasiInvertible f := ⟨hl, f', 1, one_pos, by rw [h, one_smul]⟩

theorem eqv_chain (hK : LocalIsogenyCalculus) {w : V} {X' X'' X₂ X Y' Y'' Y₂ Y : AbelianSchemeWithAction O R g} (f' : Hom X'.X Y'.X) (f'' : Hom X''.X Y''.X)
    (f₂ : Hom X₂.X Y₂.X) (f : Hom X.X Y.X) (θa : Hom X'.X X''.X) (ψ₀ : Hom X''.X X₂.X) (θb : Hom X₂.X X.X)
    (q' : IsLinearQuasiInvertible f') (q'' : IsLinearQuasiInvertible f'') (q₂ : IsLinearQuasiInvertible f₂) (q : IsLinearQuasiInvertible f) (qa : IsLinearQuasiInvertible θa) (qψ : IsLinearQuasiInvertible ψ₀) (qb : IsLinearQuasiInvertible θb)
    (E1 : L.Eqv w f' (Hom.comp f'' θa)) (E2 : L.Eqv w f'' (Hom.comp f₂ ψ₀)) (E3 : L.Eqv w f₂ (Hom.comp f θb)) :
    L.Eqv w f' (Hom.comp f (Hom.comp θb (Hom.comp ψ₀ θa))) := by
  have i1 := isQ_comp hK L qa q''
  have i2 := isQ_comp hK L qψ q₂
  have iψa := isQ_comp hK L qa qψ
  have i3 := isQ_comp hK L iψa q₂
  have ifb := isQ_comp hK L qb q
  have i4 := isQ_comp hK L iψa ifb
  have e2 := eqv_pre hK f'' (Hom.comp f₂ ψ₀) θa qa q'' i2 E2
  rw [hom_assoc] at e2
  have e3 := eqv_pre hK f₂ (Hom.comp f θb) (Hom.comp ψ₀ θa) iψa q₂ ifb E3
  have t := eqv_trans hK _ _ _ q' i1 i3 E1 e2
  have t2 := eqv_trans hK _ _ _ q' i3 i4 t e3
  rwa [hom_assoc] at t2

theorem comp_conj_eq_nsmul_id {g₁ : ℕ} {A₁ A₂ A₃ A₄ : _root_.UnitaryShimuraModels.AbS R g₁} (θb : Hom A₃ A₄) (θb' : Hom A₄ A₃) (ψ₀ : Hom A₂ A₃)
    (χ₀ : Hom A₃ A₂) (θa : Hom A₁ A₂) (θa' : Hom A₂ A₁) (N : ℕ) (ea : Hom.comp θa θa' = Hom.id _)
    (c : Hom.comp ψ₀ χ₀ = N • Hom.id _) (eb : Hom.comp θb θb' = Hom.id _) :
    Hom.comp (Hom.comp θb (Hom.comp ψ₀ θa)) (Hom.comp θa' (Hom.comp χ₀ θb')) = N • Hom.id _ := by
  have : Hom.comp (Hom.comp θb (Hom.comp ψ₀ θa)) (Hom.comp θa' (Hom.comp χ₀ θb')) =
      Hom.comp θb (Hom.comp (Hom.comp (Hom.comp ψ₀ (Hom.comp θa θa')) χ₀) θb') :=
    Hom.ext' (by simp only [Hom.comp_m, Category.assoc])
  rw [this, ea, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.comp_id, c, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.comp_nsmul_left, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.id_comp,
    _root_.UnitaryShimuraModels.LevelGroupActionPolarization.comp_nsmul_right, eb]
end Eq

theorem step_q {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {Y : FlagLevelScheme c (sJ Jf)} {T : Type} [CommRing T] {s : c.O₀ →+* T}
    {z : Sp T ⟶ Y.C} (K₀ : IsogenyChainsAtPoint Y s z) (e : c.ι) (n : ℕ) (hn : n ∈ Jf e) : IsLinearQuasiInvertible ((K₀.C e).y n).f := by
  have hf := ((K₀.C e).typ n hn).2.toAtW
  exact ⟨hf.lin, by obtain ⟨f₀, h0⟩ := hf.qi; exact ⟨f₀, _, pow_pos c.L.prime.pos _, h0⟩⟩

theorem chain_iso (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hCh : UnitaryVanishing.IsogenyChainsExist) {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} (hJ : UnitaryVanishing.OkJ Jf)
    (Y : FlagLevelScheme c (sJ Jf)) (x : Sp c.κ ⟶ Y.C) (K₁ K₂ : IsogenyChainsAtPoint Y c.sκ x) :
    ∃ (θ : Hom K₁.u.X K₂.u.X) (θ' : Hom K₂.u.X K₁.u.X), IsOrderLinearHom K₁.u.ι K₂.u.ι θ ∧ IsOrderLinearHom K₂.u.ι K₁.u.ι θ' ∧
      Hom.comp θ' θ = Hom.id _ ∧ Hom.comp θ θ' = Hom.id _ ∧ ∀ a, ∀ n ∈ Jf a,
        c.L.Eqv (c.w a) ((K₁.C a).y n).f (Hom.comp ((K₂.C a).y n).f θ) ∧
        c.L.Eqv (c.L.c (c.w a)) ((K₁.C a).y n).f (Hom.comp ((K₂.C a).y n).f θ) :=
  CellChainIso.chain_iso_of hRK hJ Y x K₁ K₂

variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

theorem core_T (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist)
    (hLE : UnitaryVanishing.LevelModelsExist) (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hCJ : HeckeCorrCompatPrimeToL)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
    (m : Y'.C ⟶ Y.C) (hJ : UnitaryVanishing.OkJ Jf) (hH : W.IsHeckeMapPrimeToL X X' δ a)
    (hm : m ≫ Y.π = Y'.π ≫ a) (hX : W.IsHeckeTranslateMap Y Y' δ m)
    {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] (s : W.b.O₀ →+* T) (hs : Function.Injective s)
    (z : Sp T ⟶ Y'.C)
    (hzf : z ≫ Y'.toXL₀.f = specMapOfRingHom₂ s) (KT' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s z) (KT : IsogenyChainsAtPoint (c := W.cz X J) Y s (z ≫ m))
    (mm N : ℕ) (ψ : Hom KT'.u.X KT.u.X) (χ : Hom KT.u.X KT'.u.X) (hmm : ¬ W.b.L.l ∣ mm) (hN : ¬ W.b.L.l ∣ N)
    (hN0 : 0 < N)
    (hψ : IsOrderLinearHom KT'.u.ι KT.u.ι ψ) (hχ : IsOrderLinearHom KT.u.ι KT'.u.ι χ) (hχψ : Hom.comp χ ψ = N • Hom.id _)
    (hψχ : Hom.comp ψ χ = N • Hom.id _) (hgen : GenCl W.b.s₀ s δ mm KT'.u KT.u ψ) (e : ι) :
    ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) :=
  PrimeToLValuationEquiv.core_T hRK hDK hKer hG hCh hLE hPts hCJ W Y Y' δ a m hJ hH hm hX s hs z hzf KT' KT mm N ψ χ hmm hN hN0 hψ hχ
    hχψ hψχ hgen e

theorem chains_baseChange_closedPoint₂ (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist)
    (hLE : UnitaryVanishing.LevelModelsExist) (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hCJ : HeckeCorrCompatPrimeToL)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
    (m : Y'.C ⟶ Y.C) (hJ : UnitaryVanishing.OkJ Jf) (hH : W.IsHeckeMapPrimeToL X X' δ a)
    (hm : m ≫ Y.π = Y'.π ≫ a) (hX : W.IsHeckeTranslateMap Y Y' δ m)
    (x : Sp X'.cy.κ ⟶ Y'.C) (hx : x ≫ Y'.toXL₀.f = specMapOfRingHom₂ X'.cy.sκ)
    {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] (ρ : T →+* X'.cy.𝒪) (s : W.b.O₀ →+* T)
    (z : Sp T ⟶ Y'.C) (hρl : IsLocalHom ρ) (hρs : ρ.comp s = X'.cy.r) (hzx : specMapOfRingHom₂ ((residue X'.cy.𝒪).comp ρ) ≫ z = x)
    (hzf : z ≫ Y'.toXL₀.f = specMapOfRingHom₂ s) (KT' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s z) (KT : IsogenyChainsAtPoint (c := W.cz X J) Y s (z ≫ m))
    (N : ℕ) (ψ : Hom KT'.u.X KT.u.X) (χ : Hom KT.u.X KT'.u.X) (hN : ¬ W.b.L.l ∣ N)
    (hψ : IsOrderLinearHom KT'.u.ι KT.u.ι ψ) (hχ : IsOrderLinearHom KT.u.ι KT'.u.ι χ) (hχψ : Hom.comp χ ψ = N • Hom.id _)
    (hψχ : Hom.comp ψ χ = N • Hom.id _) (e : ι) (hT : ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ))
    :
    ∃ (K' : IsogenyChainsAtPoint (c := W.cz X' J') Y' X'.cy.sκ x) (K : IsogenyChainsAtPoint (c := W.cz X J) Y X.cy.sκ (x ≫ m))
      (ψ : Hom (toAbelianSchemeWithAction K'.u).X (toAbelianSchemeWithAction K.u).X) (χ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X) (N : ℕ), ¬ W.b.L.l ∣ N ∧
      IsOrderLinearHom (toAbelianSchemeWithAction K'.u).i (toAbelianSchemeWithAction K.u).i ψ ∧ IsOrderLinearHom (toAbelianSchemeWithAction K.u).i (toAbelianSchemeWithAction K'.u).i χ ∧
      Hom.comp ψ χ = N • Hom.id _ ∧ Hom.comp χ ψ = N • Hom.id _ ∧
      ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ) :=
  chains_baseChange_closedPoint hCh W Y Y' m hJ x ρ s z hρs hzx KT' KT N ψ χ hN hψ hχ hχψ hψχ e hT

theorem desc_k (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist)
    (hLE : UnitaryVanishing.LevelModelsExist) (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hCJ : HeckeCorrCompatPrimeToL)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
    (m : Y'.C ⟶ Y.C) (hJ : UnitaryVanishing.OkJ Jf) (hH : W.IsHeckeMapPrimeToL X X' δ a)
    (hm : m ≫ Y.π = Y'.π ≫ a) (hX : W.IsHeckeTranslateMap Y Y' δ m)
    (x : Sp X'.cy.κ ⟶ Y'.C) (hx : x ≫ Y'.toXL₀.f = specMapOfRingHom₂ X'.cy.sκ)
    {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] (ρ : T →+* X'.cy.𝒪) (s : W.b.O₀ →+* T)
    (z : Sp T ⟶ Y'.C) (hρl : IsLocalHom ρ) (hρs : ρ.comp s = X'.cy.r) (hzx : specMapOfRingHom₂ ((residue X'.cy.𝒪).comp ρ) ≫ z = x)
    (hzf : z ≫ Y'.toXL₀.f = specMapOfRingHom₂ s) (KT' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s z) (KT : IsogenyChainsAtPoint (c := W.cz X J) Y s (z ≫ m))
    (N : ℕ) (ψ : Hom KT'.u.X KT.u.X) (χ : Hom KT.u.X KT'.u.X) (hN : ¬ W.b.L.l ∣ N)
    (hψ : IsOrderLinearHom KT'.u.ι KT.u.ι ψ) (hχ : IsOrderLinearHom KT.u.ι KT'.u.ι χ) (hχψ : Hom.comp χ ψ = N • Hom.id _)
    (hψχ : Hom.comp ψ χ = N • Hom.id _) (e : ι) (hT : ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ))
    (K' : IsogenyChainsAtPoint (c := W.cz X' J') Y' X'.cy.sκ x) (K : IsogenyChainsAtPoint (c := W.cz X J) Y X.cy.sκ (x ≫ m)) :
    ∃ (ψ : Hom (toAbelianSchemeWithAction K'.u).X (toAbelianSchemeWithAction K.u).X) (χ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X) (N : ℕ), ¬ W.b.L.l ∣ N ∧
      IsOrderLinearHom (toAbelianSchemeWithAction K'.u).i (toAbelianSchemeWithAction K.u).i ψ ∧ IsOrderLinearHom (toAbelianSchemeWithAction K.u).i (toAbelianSchemeWithAction K'.u).i χ ∧
      Hom.comp ψ χ = N • Hom.id _ ∧ Hom.comp χ ψ = N • Hom.id _ ∧
      ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ) := by
  obtain ⟨K'', K₂, ψ₀, χ₀, N₀, hN₀, l₁, l₂, c₁, c₂, hE⟩ := chains_baseChange_closedPoint₂ hRK hDK hKer hG hCh hLE hPts hCJ W Y Y' δ a m hJ hH
    hm hX x hx ρ s z hρl hρs hzx hzf KT' KT N ψ χ hN hψ hχ hχψ hψχ e hT
  obtain ⟨θa, θa', la, la', ea, ea', hEa⟩ := chain_iso hRK hDK hCh hJ Y' x K' K''
  obtain ⟨θb, θb', lb, lb', eb, eb', hEb⟩ := chain_iso hRK hDK hCh hJ Y (x ≫ m) K₂ K
  have hK := hRK.basicHypotheses
  have hN0 : 0 < N₀ := Nat.pos_of_ne_zero fun h => hN₀ (h ▸ dvd_zero _)
  have qa : IsLinearQuasiInvertible (X := toAbelianSchemeWithAction K'.u) (Y := toAbelianSchemeWithAction K''.u) θa := isQ_of_comp_eq_id la ea
  have qa' : IsLinearQuasiInvertible (X := toAbelianSchemeWithAction K''.u) (Y := toAbelianSchemeWithAction K'.u) θa' := isQ_of_comp_eq_id la' ea'
  have qb : IsLinearQuasiInvertible (X := toAbelianSchemeWithAction K₂.u) (Y := toAbelianSchemeWithAction K.u) θb := isQ_of_comp_eq_id lb eb
  have qb' : IsLinearQuasiInvertible (X := toAbelianSchemeWithAction K.u) (Y := toAbelianSchemeWithAction K₂.u) θb' := isQ_of_comp_eq_id lb' eb'
  have qψ : IsLinearQuasiInvertible (X := toAbelianSchemeWithAction K''.u) (Y := toAbelianSchemeWithAction K₂.u) ψ₀ := ⟨l₁, χ₀, N₀, hN0, c₂⟩
  have qχ : IsLinearQuasiInvertible (X := toAbelianSchemeWithAction K₂.u) (Y := toAbelianSchemeWithAction K''.u) χ₀ := ⟨l₂, ψ₀, N₀, hN0, c₁⟩
  have o1 := (isQ_comp hK W.b.L (isQ_comp hK W.b.L qa qψ) qb).1
  have o2 := (isQ_comp hK W.b.L (isQ_comp hK W.b.L qb' qχ) qa').1
  have s1 := comp_conj_eq_nsmul_id θb θb' ψ₀ χ₀ θa θa' N₀ ea' c₁ eb'
  have s2 := comp_conj_eq_nsmul_id θa' θa χ₀ ψ₀ θb' θb N₀ eb c₂ ea
  refine ⟨Hom.comp θb (Hom.comp ψ₀ θa), Hom.comp θa' (Hom.comp χ₀ θb'), N₀, hN₀, o1, o2, s1, s2, fun n hn => ?_⟩
  have q' := step_q K' e n hn
  have q'' := step_q K'' e n hn
  have q₂ := step_q K₂ e n hn
  have q := step_q K e n hn
  have E1 := hEa e n hn
  have E2 := hE n hn
  have E3 := hEb e n hn
  exact ⟨eqv_chain (L := W.b.L) (w := W.w e) hK ((K'.C e).y n).f ((K''.C e).y n).f ((K₂.C e).y n).f ((K.C e).y n).f
      θa ψ₀ θb q' q'' q₂ q qa qψ qb E1.1 E2.1 E3.1,
    eqv_chain (L := W.b.L) (w := W.b.L.c (W.w e)) hK ((K'.C e).y n).f ((K''.C e).y n).f ((K₂.C e).y n).f
      ((K.C e).y n).f θa ψ₀ θb q' q'' q₂ q qa qψ qb E1.2 E2.2 E3.2⟩

end IsogenyEquivTransfer
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace IsogenyEquivTransfer
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ HasStepTypesAtClosedPoint IsogenyChainsAtPoint)
open IwahoriModel.SG (Lev)
open IwahoriModel.IsogenyCorrespondence (toAbelianSchemeWithAction)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)
variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

section Ker
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {V : Type} [Fintype V]
  {L : SplitPlaceIdempotents O V} {g : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem ker_eqv (hK : LocalIsogenyCalculus) {w : V} {X Y₁ Y₂ : AbelianSchemeWithAction O R g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) (q₁ : IsLinearQuasiInvertible f₁)
    (q₂ : IsLinearQuasiInvertible f₂) (h : L.Eqv w f₁ f₂) (A : Type) [CommRing A] [Algebra R A] (x : X.X.P A) (hx : L.IsPrimaryPoint X w x) :
    Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0 :=
  ⟨fun h0 => ((((hK.dv O V L g R).2.2.2.2.2 w X Y₁ Y₂ f₁ f₂ q₁ q₂.1).1.1 h.1) A x ⟨h0, hx⟩).1,
    fun h0 => ((((hK.dv O V L g R).2.2.2.2.2 w X Y₂ Y₁ f₂ f₁ q₂ q₁.1).1.1 h.2) A x ⟨h0, hx⟩).1⟩

theorem ker_pull (hK : LocalIsogenyCalculus) {w u : V} {X' X Y' Y : AbelianSchemeWithAction O R g} {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {d : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    (f' : Hom X'.X Y'.X) (f : Hom X.X Y.X) (ψ : Hom X'.X X.X) (χ : Hom X.X X'.X) (N : ℕ) (hN : 0 < N)
    (hψ : IsOrderLinearHom X'.i X.i ψ) (hχψ : Hom.comp χ ψ = N • Hom.id _) (q' : IsLinearQuasiInvertible f') (hf : L.AtW u 1 c d f)
    (h : L.Eqv w f' (Hom.comp f ψ)) (A : Type) [CommRing A] [Algebra R A] (x : X'.X.P A) (hx : L.IsPrimaryPoint X' w x) :
    Hom.app f' _ x = 0 ↔ Hom.app f _ (Hom.app ψ _ x) = 0 := by
  have qf : IsLinearQuasiInvertible f := ⟨hf.lin, by obtain ⟨f₀, h0⟩ := hf.qi; exact ⟨f₀, L.l ^ (2 * 1), pow_pos L.prime.pos _, h0⟩⟩
  have qc : IsLinearQuasiInvertible (Hom.comp f ψ) := (hK.dv O V L g R).2.2.1 X' X Y ψ f ⟨hψ, χ, N, hN, hχψ⟩ qf
  rw [ker_eqv hK f' _ q' qc h A x hx, Hom.comp_app]

end Ker

theorem psi_ex (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist) (hDv : UnitaryVanishing.IntegralPointFromDVR)
    (hLE : UnitaryVanishing.LevelModelsExist) (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hCJ : HeckeCorrCompatPrimeToL) (hHk : SG.HomBaseChangeLift.HeckeMapAffineIsogeny)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
    (m : Y'.C ⟶ Y.C) (A : ι → Finset ℕ × Finset ℕ) (hJ : UnitaryVanishing.OkJ Jf)
    (hA : ∀ v, ∀ b ∈ (A v).1 ∪ (A v).2, b ∈ Jf v ∧ b + 1 ∈ Jf v) (hH : W.IsHeckeMapPrimeToL X X' δ a)
    (hm : m ≫ Y.π = Y'.π ≫ a) (hX : W.IsHeckeTranslateMap Y Y' δ m) (x : Sp X'.cy.κ ⟶ Y'.C)
    (hx : x ≫ Y'.toXL₀.f = specMapOfRingHom₂ X'.cy.sκ)
    (K' : IsogenyChainsAtPoint (c := W.cz X' J') Y' X'.cy.sκ x) (K : IsogenyChainsAtPoint (c := W.cz X J) Y X.cy.sκ (x ≫ m)) (e : ι) :
    ∃ (ψ : Hom (toAbelianSchemeWithAction K'.u).X (toAbelianSchemeWithAction K.u).X) (χ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X) (N : ℕ), ¬ W.b.L.l ∣ N ∧
      _root_.UnitaryShimuraModels.IsOrderLinearHom (toAbelianSchemeWithAction K'.u).i (toAbelianSchemeWithAction K.u).i ψ ∧ _root_.UnitaryShimuraModels.IsOrderLinearHom (toAbelianSchemeWithAction K.u).i (toAbelianSchemeWithAction K'.u).i χ ∧
      Hom.comp ψ χ = N • Hom.id _ ∧ Hom.comp χ ψ = N • Hom.id _ ∧
      (∀ b ∈ (A e).2, ∀ n, n = b ∨ n = b + 1 →
        W.b.L.Eqv (W.w e) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ)) ∧
      (∀ b ∈ (A e).1, ∀ n, n = b ∨ n = b + 1 →
        W.b.L.Eqv (W.b.L.c (W.w e)) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ)) := by
  obtain ⟨T, _, _, _, ρ, s, z, hρl, -, hρs, hzx, hzf⟩ := exists_lift_closedPoint_dvr hDv Y' x hx
  obtain ⟨KT'⟩ := (hCh (W.cz X' J') Jf Y' T s hJ).1 z hzf
  have hzf2 : (z ≫ m) ≫ Y.toXL₀.f = specMapOfRingHom₂ s := by
    show (z ≫ m) ≫ Y.π ≫ X.S.f = _
    rw [Category.assoc, reassoc_of% hm, hH.hk.1]; exact hzf
  obtain ⟨KT⟩ := (hCh (W.cz X J) Jf Y T s hJ).1 (z ≫ m) hzf2
  obtain ⟨mm, N, ψ, χ, hmm, hN, hN0, hψ, hχ, hχψ, hψχ, hgen⟩ := isog_T hHk W hH s (z ≫ Y'.π) KT'.u KT.u KT'.hu (by
    have h := KT.hu; simp only [IsogenyCorrespondence.Cx.IsObjectAtPoint, Category.assoc] at h ⊢; rw [← reassoc_of% hm]; exact h)
  have hs : Function.Injective s := by
    have h := X'.cy.rinj; rw [← hρs, RingHom.coe_comp] at h; exact Function.Injective.of_comp h
  have hT := core_T hRK hDK hKer hG hCh hLE hPts hCJ W Y Y' δ a m hJ hH hm hX s hs z hzf KT' KT mm N ψ χ hmm hN hN0 hψ hχ
    hχψ hψχ hgen e
  obtain ⟨ψ', χ', N', h1, h2, h3, h4, h5, h6⟩ := desc_k hRK hDK hKer hG hCh hLE hPts hCJ W Y Y' δ a m hJ hH hm hX x hx
    ρ s z hρl hρs hzx hzf KT' KT N ψ χ hN hψ hχ hχψ hψχ e hT K' K
  have mem : ∀ b ∈ (A e).1 ∪ (A e).2, ∀ n, n = b ∨ n = b + 1 → n ∈ Jf e := fun b hb n hn =>
    hn.elim (fun h => h ▸ (hA e b hb).1) (fun h => h ▸ (hA e b hb).2)
  exact ⟨ψ', χ', N', h1, h2, h3, h4, h5, fun b hb n hn => (h6 n (mem b (Finset.mem_union_right _ hb) n hn)).1,
    fun b hb n hn => (h6 n (mem b (Finset.mem_union_left _ hb) n hn)).2⟩

theorem tr_of (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist) (hDv : UnitaryVanishing.IntegralPointFromDVR)
    (hLE : UnitaryVanishing.LevelModelsExist) (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hCJ : HeckeCorrCompatPrimeToL) (hHk : SG.HomBaseChangeLift.HeckeMapAffineIsogeny)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X)
    (m : Y'.C ⟶ Y.C) (A : ι → Finset ℕ × Finset ℕ) (hJ : UnitaryVanishing.OkJ Jf)
    (hA : ∀ v, ∀ b ∈ (A v).1 ∪ (A v).2, b ∈ Jf v ∧ b + 1 ∈ Jf v) (hH : W.IsHeckeMapPrimeToL X X' δ a)
    (hm : m ≫ Y.π = Y'.π ≫ a) (hX : W.IsHeckeTranslateMap Y Y' δ m) (x : Sp X'.cy.κ ⟶ Y'.C)
    (hx : x ≫ Y'.toXL₀.f = specMapOfRingHom₂ X'.cy.sκ)
    : StepTr W Y Y' A m x := by
  intro K' K e
  have qy : ∀ (K₀ : IsogenyChainsAtPoint (c := W.cz X' J') Y' X'.cy.sκ x) e n, n ∈ Jf e → IsLinearQuasiInvertible ((K₀.C e).y n).f := fun K₀ e n hn =>
    have hf := ((K₀.C e).typ n hn).2.toAtW
    ⟨hf.lin, by obtain ⟨f₀, h0⟩ := hf.qi; exact ⟨f₀, _, pow_pos W.b.L.prime.pos _, h0⟩⟩
  obtain ⟨ψ, χ, N, hN, hψ, hχ, hψχ, hχψ, hE, hM⟩ :=
    psi_ex hRK hDK hKer hG hCh hDv hLE hPts hCJ hHk W Y Y' δ a m A hJ hA hH hm hX x hx K' K e
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => hN (h ▸ dvd_zero _)
  exact ⟨fun b h1 => stM_tr (K.C e) (K'.C e) ψ _ b (b + 1) (fun y hy => primary_map_of_oLinear ψ hψ y hy)
      (fun y hy => primary_surjective_of_coprime_degree W.b.L.prime ψ χ N hN hχ hψχ y hy) (fun n hn y hy => ker_pull hRK.basicHypotheses _ _ ψ χ N hN0 hψ hχψ
        (qy K' e n (hn.elim (fun h => h ▸ (hA e b (Finset.mem_union_left _ h1)).1)
          (fun h => h ▸ (hA e b (Finset.mem_union_left _ h1)).2)))
        (((K.C e).typ n (hn.elim (fun h => h ▸ (hA e b (Finset.mem_union_left _ h1)).1)
          (fun h => h ▸ (hA e b (Finset.mem_union_left _ h1)).2))).2.toAtW) (hM b h1 n hn) _ y hy),
    fun b h2 => etaleStep_transfer (K.C e) (K'.C e) ψ _ b (b + 1) (fun y hy => primary_map_of_oLinear ψ hψ y hy)
      (fun y hy => primary_surjective_of_coprime_degree W.b.L.prime ψ χ N hN hχ hψχ y hy) (fun n hn y hy => ker_pull hRK.basicHypotheses _ _ ψ χ N hN0 hψ hχψ
        (qy K' e n (hn.elim (fun h => h ▸ (hA e b (Finset.mem_union_right _ h2)).1)
          (fun h => h ▸ (hA e b (Finset.mem_union_right _ h2)).2)))
        (((K.C e).typ n (hn.elim (fun h => h ▸ (hA e b (Finset.mem_union_right _ h2)).1)
          (fun h => h ▸ (hA e b (Finset.mem_union_right _ h2)).2))).2.toAtW) (hE b h2 n hn) _ y hy)⟩

end IsogenyEquivTransfer
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel

theorem step_types_preserved (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hDK : UnitaryVanishing.DK) (hKer : UnitaryVanishing.KerPt) (hG : UnitaryVanishing.LocalGroupProperties) (hCh : UnitaryVanishing.IsogenyChainsExist) (hDv : UnitaryVanishing.IntegralPointFromDVR)
    (hLE : UnitaryVanishing.LevelModelsExist) (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hCJ : HeckeCorrCompatPrimeToL) (hHk : SG.HomBaseChangeLift.HeckeMapAffineIsogeny) : StepTypesPreserved := by
  intro p ι _ Φ W i i' X X' J J' Jf Y Y' δ a m A hJ hA hH hm hX x hx
  exact IsogenyEquivTransfer.hasType_iff_of_stepTransfer hCh W Y Y' A m x hJ hx (IsogenyEquivTransfer.over_m W Y Y' δ a m hH hm x hx)
    (IsogenyEquivTransfer.tr_of hRK hDK hKer hG hCh hDv hLE hPts hCJ hHk W Y Y' δ a m A hJ hA hH hm hX x hx)

end IwahoriModel
end
end
