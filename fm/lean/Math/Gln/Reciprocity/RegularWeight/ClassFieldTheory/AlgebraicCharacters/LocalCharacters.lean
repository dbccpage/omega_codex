import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
section

open scoped NumberField Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge ClassFieldsTheory.LA

noncomputable section
namespace DeRhamReciprocity.F.RankOneUnitsFromValues
variable {p : ℕ} [Fact p.Prime]

def unitOfValue (f : Γ p → Qp p) (g : Γ p) : (Qp p)ˣ := if h : f g = 0 then 1 else Units.mk0 (f g) h

theorem coe_unitOfValue {f : Γ p → Qp p} {g : Γ p} (h : f g ≠ 0) : ((unitOfValue f g : (Qp p)ˣ) : Qp p) = f g := by
  simp [unitOfValue, h]

theorem m1_ext {R : Type} [CommRing R] {M N : Matrix (Fin 1) (Fin 1) R} (h : M 0 0 = N 0 0) : M = N := by
  ext i k; fin_cases i; fin_cases k; exact h

theorem diag_rank_one_entry (χ : Γ p → (Qp p)ˣ) (g : Γ p) : (dgL (fun _ : Fin 1 => χ) g).val 0 0 = χ g := by
  simp [dgL]

theorem congr_on (H : Subgroup (Γ p)) (ho : IsOpen (H : Set (Γ p))) {n : ℕ} {ρ ρ' : LRep p n}
    (e : ∀ g ∈ H, ρ' g = ρ g) : (Crys H ρ → Crys H ρ') ∧ (DeR H ρ → DeR H ρ') ∧
    (IsHodgeTateLocal H ρ → ∀ γ M, HasHT H ρ γ M ↔ HasHT H ρ' γ M) := by
  obtain ⟨a, -, c, d, -⟩ := (local_admissibility_laws p).res n H H ρ ρ' 1 1 ho (fun g hg => by simpa using hg)
    fun g hg => by simp [e g hg]
  exact ⟨a, c, fun h γ M => by simpa using (d h).2 γ M⟩

theorem isRepL_on {H : Subgroup (Γ p)} {n : ℕ} {ρ ρ' : LRep p n} (e : ∀ g ∈ H, ρ' g = ρ g)
    (h : IsRepL H ρ) : IsRepL H ρ' :=
  ⟨h.1, fun a ha b hb => by rw [e _ (H.mul_mem ha hb), e a ha, e b hb, h.2.1 a ha b hb],
    h.2.2.congr fun g hg => by simp [e g hg]⟩

theorem act_rank_one_apply (χ : Γ p → (Qp p)ˣ) (g : Γ p) (W : Matrix (Fin 1) (Fin 1) (Qp p ⊗[ℤ_[p]] Bcris p)) :
    act σB (dgL fun _ : Fin 1 => χ) g W 0 0 = algebraMap (Qp p) _ (χ g : Qp p) * algClosureTensorMap (σB g) (W 0 0) := by
  simp [act, dgL, Matrix.mul_apply]

theorem adm_prod {ι : Type} (s : Finset ι) (H : Subgroup (Γ p)) (δ : ι → Γ p) (m : ι → ℕ) (c : Γ p → Qp p)
    (w : (LocalCoefficients.Gal.TT p)ˣ) (hw : ∀ g ∈ H, LocalCoefficients.Gal.sg g w.val = c g • w.val)
    (h0 : ∀ g ∈ H, ∏ i ∈ s, δ i (c g) ^ m i ≠ 0) :
    Adm σB H (dgL fun _ : Fin 1 => unitOfValue fun g => (∏ i ∈ s, δ i (c g) ^ m i)⁻¹) := by
  let U : (LocalCoefficients.Gal.TT p)ˣ := ∏ i ∈ s, Units.map (LocalCoefficients.Gal.dT (δ i)).toMonoidHom w ^ m i
  have hU : (U : LocalCoefficients.Gal.TT p) = ∏ i ∈ s, LocalCoefficients.Gal.dT (δ i) w.val ^ m i := by simp [U]
  refine ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom U, fun g hg => m1_ext ?_⟩
  rw [act_rank_one_apply, coe_unitOfValue (inv_ne_zero (h0 g hg))]
  have t : algClosureTensorMap (σB g) (∏ i ∈ s, LocalCoefficients.Gal.dT (δ i) w.val ^ m i) =
      algebraMap (Qp p) _ (∏ i ∈ s, δ i (c g) ^ m i) * ∏ i ∈ s, LocalCoefficients.Gal.dT (δ i) w.val ^ m i := by
    rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, ← mul_pow, LocalCoefficients.Gal.tmap_dT_comm, show algClosureTensorMap (σB g) w.val = _ from hw g hg,
      LocalCoefficients.Gal.dT_smul_eq_semilinear, Algebra.smul_def]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, hU]
  rw [t, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (h0 g hg), map_one, one_mul]

theorem per_pow {φ : Γ p → Qp p} (h : Per φ) (n : ℕ) : Per fun g => φ g ^ n := by
  induction n with
  | zero => simpa using per_one
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem gal_apply_cyclotomicCharacter (γ g : Γ p) : γ (ClassFieldsTheory.LA.ep g) = ClassFieldsTheory.LA.ep g := by
  show γ (epsL g : Qp p) = epsL g
  simp only [epsL, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), AlgEquiv.commutes]

theorem integral_of_rank_one {H : Subgroup (Γ p)} {ρ : LRep p 1} (hr : IsRepL H ρ) : IsIntegralRepOn H ρ := by
  obtain ⟨X, hX⟩ := (trans p).lat 1 H ρ hr
  intro g hg i k
  fin_cases i; fin_cases k
  have hx : X.val 0 0 * X⁻¹.val 0 0 = 1 := by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) (Qp p) => M 0 0) (Units.mul_inv X)
    simpa [Matrix.mul_apply] using this
  have e : (X * ρ g * X⁻¹).val 0 0 = (ρ g).val 0 0 := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
    linear_combination (ρ g).val 0 0 * hx
  simpa [e] using hX g hg 0 0

end RankOneUnitsFromValues
end DeRhamReciprocity.F
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA PadicHodge

noncomputable section
namespace DeRhamReciprocity.F.CharacterPowersCrystalline
variable {p : ℕ} [Fact p.Prime] {x : Pt} {j : Qb →+* Ql p} {e : x.K →+* Ql p}

theorem eq_localReciprocity_on_inertia {π : x.Kˣ} {ψ : Γ p → x.K}
    (rc : ∀ γ (w : x.W), (w : G) = res j γ → ψ γ = weilReciprocityMap x w * π ^ deg x.k x.P w) :
    ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w := fun γ w a b => by
  rw [rc γ w a, ((weil.ker x w w.2).1).2 b, zpow_zero, mul_one]

theorem character_pow₃ {H : Subgroup (Γ p)} {φ : Γ p → Qp p} (c : ClassFieldsTheory.LA.Ch H φ) (n : ℕ) :
    ClassFieldsTheory.LA.Ch H fun g => φ g ^ n := by
  induction n with
  | zero => simpa using (⟨by simp, by simp, continuousOn_const⟩ : ClassFieldsTheory.LA.Ch H fun _ => (1 : Qp p))
  | succ n ih => simpa [pow_succ] using ih.mul' c

theorem isRep_rankOne_units_of_character {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {φ : Γ p → Qp p} (c : ClassFieldsTheory.LA.Ch H φ) :
    IsRepL H (dgL fun _ : Fin 1 => RankOneUnitsFromValues.unitOfValue φ) :=
  isLocalRep_diagonal_iff.2 ⟨ho, fun _ => ⟨fun a ha b hb => Units.ext (by
      rw [Units.val_mul, RankOneUnitsFromValues.coe_unitOfValue (c.ne (H.mul_mem ha hb)), RankOneUnitsFromValues.coe_unitOfValue (c.ne ha),
        RankOneUnitsFromValues.coe_unitOfValue (c.ne hb), c.mul a ha b hb]),
    c.cont.congr fun g hg => RankOneUnitsFromValues.coe_unitOfValue (c.ne hg)⟩⟩

section chr
variable [Fintype (Γ p ⧸ localGaloisComap j x.k x.P)] (b : Γ p ⧸ localGaloisComap j x.k x.P → ℤ)

def Mx : ℕ := ∑ q, (b q).natAbs
def mm (q : Γ p ⧸ localGaloisComap j x.k x.P) : ℕ := (b q + Mx b).toNat

theorem natCast_mm_eq_add_Mx (q : Γ p ⧸ localGaloisComap j x.k x.P) : (mm b q : ℤ) = b q + Mx b := by
  have : (b q).natAbs ≤ Mx b := Finset.single_le_sum (f := fun q => (b q).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ q)
  have : 0 ≤ b q + Mx b := by omega
  simp [mm, Int.toNat_of_nonneg this]

variable (e) (ψ : Γ p → x.K)
def fv (g : Γ p) : Qp p := ∏ q, (Quotient.out q : Γ p) (e (ψ g)) ^ mm b q
def cv (g : Γ p) : Qp p := ClassFieldsTheory.LA.ep g ^ Mx b * (fv e b ψ g)⁻¹


section lt
variable {e} {ψ : Γ p → x.K} (h : T.Emb x j e) (c : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ))
include h c

theorem fv_ne_zero {g : Γ p} (hg : g ∈ localGaloisComap j x.k x.P) : fv e b ψ g ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q _ => pow_ne_zero _ ((c.gal _).ne hg)

theorem characterValue_ne_zero₄ {g : Γ p} (hg : g ∈ localGaloisComap j x.k x.P) : cv e b ψ g ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (epsL g).ne_zero) (inv_ne_zero (fv_ne_zero b h c hg))

theorem ch_locH_fv : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) (fv e b ψ) :=
  isContinuousCharacterOn_prod _ _ fun q _ => character_pow₃ (c.gal _) _

theorem crys (w : (LocalCoefficients.Gal.TT p)ˣ) (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g w.val = e (ψ g) • w.val) :
    Crys (localGaloisComap j x.k x.P) (dgL fun _ : Fin 1 => RankOneUnitsFromValues.unitOfValue (cv e b ψ)) := by
  have o := ClassFieldsTheory.LA.opH h
  have c0 : Crys (localGaloisComap j x.k x.P) (dgL fun _ : Fin 1 => RankOneUnitsFromValues.unitOfValue fun g => (fv e b ψ g)⁻¹) :=
    ⟨isRep_rankOne_units_of_character o (ch_locH_fv b h c).inv, RankOneUnitsFromValues.adm_prod Finset.univ _ (fun q => Quotient.out q) (mm b)
      (fun g => e (ψ g)) w w2 fun g hg => fv_ne_zero b h c hg⟩
  refine ((local_admissibility_laws p).twist 1 _ _ _ (Mx b : ℤ) fun g hg => RankOneUnitsFromValues.m1_ext ?_).1 c0
  rw [RankOneUnitsFromValues.diag_rank_one_entry, Matrix.smul_apply, RankOneUnitsFromValues.diag_rank_one_entry, RankOneUnitsFromValues.coe_unitOfValue (characterValue_ne_zero₄ b h c hg),
    RankOneUnitsFromValues.coe_unitOfValue (inv_ne_zero (fv_ne_zero b h c hg)), zpow_natCast, Units.val_pow_eq_pow_val, smul_eq_mul]
  rfl

end lt
end chr
end CharacterPowersCrystalline
end DeRhamReciprocity.F
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA PadicHodge

noncomputable section
namespace DeRhamReciprocity.F.LocalCharacterHodgeTate
open CharacterPowersCrystalline
variable {p : ℕ} [Fact p.Prime] {x : Pt} {j : Qb →+* Ql p} {e : x.K →+* Ql p}

theorem key {F : Type} [Field F] (u v Pp W : F) (M m0 : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) (hP : Pp ≠ 0) :
    (u ^ M * (v ^ m0 * Pp)⁻¹ * W) ^ 2 * (((u * v⁻¹) ^ 2)⁻¹) ^ m0 * Pp ^ 2 =
      W ^ 2 * u ^ (2 * M) * (u ^ (2 * m0))⁻¹ := by
  have k : u ^ (m0 * 2) * u⁻¹ ^ (m0 * 2) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  field_simp
  linear_combination (u ^ (M * 2) * W ^ 2 * v ^ (m0 * 2)) * k

variable [Fintype (Γ p ⧸ localGaloisComap j x.k x.P)] (b : Γ p ⧸ localGaloisComap j x.k x.P → ℤ) {ψ : Γ p → x.K}
  (h : T.Emb x j e) (c : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ))

theorem mem_iff (γ : Γ p) (q : Γ p ⧸ localGaloisComap j x.k x.P) :
    γ⁻¹ * Quotient.out q ∈ localGaloisComap j x.k x.P ↔ q = QuotientGroup.mk γ := by
  rw [← QuotientGroup.eq]
  have e1 : (QuotientGroup.mk (Quotient.out q) : Γ p ⧸ localGaloisComap j x.k x.P) = q := Quotient.out_eq q
  rw [e1, eq_comm]

theorem galois_characterValue (γ g : Γ p) : γ⁻¹ (cv e b ψ g) =
    ClassFieldsTheory.LA.ep g ^ Mx b * (∏ q, ((γ⁻¹ * Quotient.out q) (e (ψ g))) ^ mm b q)⁻¹ := by
  simp only [cv, fv, map_mul, map_pow, map_inv₀, map_prod, RankOneUnitsFromValues.gal_apply_cyclotomicCharacter, AlgEquiv.mul_apply]

include h c in
theorem ht (w : (LocalCoefficients.Gal.TT p)ˣ) (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g w.val = e (ψ g) • w.val)
    (rc : ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w) (γ : Γ p) :
    HasHT (localGaloisComap j x.k x.P) (dgL fun _ : Fin 1 => RankOneUnitsFromValues.unitOfValue (cv e b ψ)) γ {b (QuotientGroup.mk γ)} := by
  have o := ClassFieldsTheory.LA.opH h
  have cr := crys b h c w w2
  have htl := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ cr)
  obtain ⟨M, m1, m2⟩ := htl.2 γ
  obtain ⟨i, hi, P⟩ := per_ht o m2 m1
  obtain ⟨i', rfl⟩ := Multiset.card_eq_one.1 m1
  obtain rfl := Multiset.mem_singleton.1 hi
  suffices hb : i = b (QuotientGroup.mk γ) by rwa [hb] at m2
  set q0 : Γ p ⧸ localGaloisComap j x.k x.P := QuotientGroup.mk γ
  have fix0 : ∀ a, (γ⁻¹ * Quotient.out q0) (e a) = e a := (mem_decompositionSubgroup_iff_fixes h).1 ((mem_iff γ q0).2 rfl)
  have A : ∀ q ∈ Finset.univ.erase q0, Per fun g => ((γ⁻¹ * Quotient.out q) (e (ψ g))) ^ (2 * mm b q) :=
    fun q hq => RankOneUnitsFromValues.per_pow (per_tau classFieldTheory_of_reciprocity h c rc _ fun k =>
      Finset.ne_of_mem_erase hq ((mem_iff γ q).1 ((mem_decompositionSubgroup_iff_fixes h).2 k))) _
  have B := RankOneUnitsFromValues.per_pow (per_eps classFieldTheory_of_reciprocity h c rc).inv (mm b q0)
  have C := ((RankOneUnitsFromValues.per_pow P 2).mul B).mul (per_prod _ _ A)
  have D : Per fun g => ClassFieldsTheory.LA.ep g ^ (i * 2 + ((2 * Mx b : ℕ) : ℤ) - ((2 * mm b q0 : ℕ) : ℤ)) :=
    C.congr ((ev_open o).mono fun g hg => ?_)
  · have e1 := LocalCoefficients.Gal.eq_zero_of_per_ep_zpow D
    have e2 := natCast_mm_eq_add_Mx b q0
    push_cast at e1 e2
    omega
  have u0 : ClassFieldsTheory.LA.ep g ≠ 0 := (epsL g).ne_zero
  have v0 : e (ψ g) ≠ 0 := c.ne hg
  have P0 : ∏ q ∈ Finset.univ.erase q0, ((γ⁻¹ * Quotient.out q) (e (ψ g))) ^ mm b q ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q _ => pow_ne_zero _ ((c.gal _).ne hg)
  have p2 : ∏ q ∈ Finset.univ.erase q0, ((γ⁻¹ * Quotient.out q) (e (ψ g))) ^ (2 * mm b q) =
      (∏ q ∈ Finset.univ.erase q0, ((γ⁻¹ * Quotient.out q) (e (ψ g))) ^ mm b q) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun q _ => by rw [← pow_mul, mul_comm]
  beta_reduce
  rw [RankOneUnitsFromValues.diag_rank_one_entry, RankOneUnitsFromValues.coe_unitOfValue (characterValue_ne_zero₄ b h c hg), galois_characterValue,
    ← Finset.mul_prod_erase Finset.univ (fun q => ((γ⁻¹ * Quotient.out q) (e (ψ g))) ^ mm b q) (Finset.mem_univ q0),
    fix0, p2, zpow_sub₀ u0, zpow_add₀ u0, zpow_mul, zpow_natCast, zpow_natCast, zpow_two]
  rw [← sq]
  exact key _ _ _ _ _ _ u0 v0 P0

end LocalCharacterHodgeTate
end DeRhamReciprocity.F
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA PadicHodge

noncomputable section
namespace DeRhamReciprocity.F.AlgebraicCharacterPurity.GaloisCharacterFromLocal
namespace CharacterDeterminantCosetWeight
variable {p : ℕ} [Fact p.Prime]

theorem c1_det (σ : Rep 1 (Ol p)) : PolarisedDeformation.c1 (fun g => Matrix.GeneralLinearGroup.det (σ g)) = σ := by
  funext g; ext i k; fin_cases i; fin_cases k; simp [PolarisedDeformation.c1, TensorProductLifting.dg]

theorem wt_coset (K : Fld) (P : Ideal Zb) {j : Qb →+* Ql p} (a : (Qb →+* Ql p) → ℤ)
    (ha : ∀ j, ∀ g ∈ Gal K, a (j.comp (g : Qb →+* Qb)) = a j) (γ h : Γ p) (hh : h ∈ localGaloisComap j K P) :
    a (((γ * h : Γ p) : Qp p →+* Qp p).comp j) = a ((γ : Qp p →+* Qp p).comp j) := by
  have e : ((γ * h : Γ p) : Qp p →+* Qp p).comp j =
      ((γ : Qp p →+* Qp p).comp j).comp ((res j h : G) : Qb →+* Qb) := by
    ext y; simp [res_spec]
  rw [e, ha _ _ hh.2]

end CharacterDeterminantCosetWeight

open CharacterDeterminantCosetWeight in
theorem locCh_holds : LocalCrystallineCharacterExists := by
  intro p _ K P a fd hm hp ha
  obtain ⟨j, hj⟩ := (trans p).ex P hm hp
  let x := ptP K fd P hm
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := x) hj
  obtain ⟨π, ψ, f, w, c, rc, -, -, w2⟩ := LocalCoefficients.Gal.lt_char he
  have o := ClassFieldsTheory.LA.opH he
  have : Finite (Γ p ⧸ localGaloisComap j x.k x.P) := Subgroup.quotient_finite_of_isOpen _ o
  have := Fintype.ofFinite (Γ p ⧸ localGaloisComap j x.k x.P)
  let b : Γ p ⧸ localGaloisComap j x.k x.P → ℤ := fun q => a (((Quotient.out q : Γ p) : Qp p →+* Qp p).comp j)
  have rcI := CharacterPowersCrystalline.eq_localReciprocity_on_inertia rc
  have cr := CharacterPowersCrystalline.crys b he c w w2
  have hb : ∀ γ : Γ p, b (QuotientGroup.mk γ) = a ((γ : Qp p →+* Qp p).comp j) := fun γ => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (localGaloisComap j x.k x.P) γ
    simp only [b]
    rw [hh]
    exact wt_coset K P a ha γ h h.2
  obtain ⟨σ, hσ⟩ := (trans p).push 1 P j (localGaloisComap j x.k x.P) _ hj cr.1 (RankOneUnitsFromValues.integral_of_rank_one cr.1)
  have cg := RankOneUnitsFromValues.congr_on _ o hσ
  have crσ : Crys (localGaloisComap j K P) (localPullbackRep j σ) := cg.1 cr
  have htl := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ cr)
  refine ⟨fun g => Matrix.GeneralLinearGroup.det (σ g), ?_, ?_, ?_⟩ <;> rw [c1_det]
  · exact ((trans p).rep 1 P j K σ hj fd).2 crσ.1
  · exact cris_one (local_admissibility_laws p) hj fd crσ
  · exact deRham_of_one_embedding (local_admissibility_laws p) hj fd ((local_admissibility_laws p).cris_dR _ _ _ crσ) fun γ => by
      rw [← hb γ]
      exact (cg.2.2 htl γ _).1 (LocalCharacterHodgeTate.ht b he c w w2 rcI γ)

end GaloisCharacterFromLocal
end DeRhamReciprocity.F.AlgebraicCharacterPurity

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.HeckePolynomialRoots₂
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

theorem semisimple_of_irreducible₆ {H : Subgroup G} {r : Rep n (Ql p)} (h : Irr H r) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r := by
  intro V hV
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun g _ v _ => Submodule.mem_top, isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, Matrix.mulVec_zero], isCompl_top_bot⟩

theorem root_inv {F : Type} [Field F] {M : GL (Fin n) F} {α : F} (h : M.val.charpoly.IsRoot α) :
    α ≠ 0 ∧ (M⁻¹).val.charpoly.IsRoot α⁻¹ := by
  have hs : α ∈ spectrum F (M : Matrix (Fin n) (Fin n) F) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 h
  have h0 : α ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_notMem_iff F).2 M.isUnit hs
  refine ⟨h0, ?_⟩
  have := (spectrum.inv_mem_iff (r := Units.mk0 α h0) (a := M)).1 hs
  exact Matrix.mem_spectrum_iff_isRoot_charpoly.1 (by simpa using this)

theorem gen_inv {K : Fld} {r : Rep n (Ol p)} (h : IsHom (Gal K) r) {φ : G} (hφ : φ ∈ Gal K) :
    gen r φ⁻¹ = (gen r φ)⁻¹ := by
  have h1 : r 1 = 1 := by
    have := h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have h2 : r φ⁻¹ = (r φ)⁻¹ := by
    have := h φ⁻¹ (inv_mem hφ) φ hφ
    rw [inv_mul_cancel, h1] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  simp only [gen, h2, map_inv]

theorem root_hp {F : Type} [Field F] (j : F →+* ℂ) {f : F[X]} {c : ℂ} {S : Multiset ℂ}
    (hf : f.map j = (S.map fun a => X - C (c * a)).prod) {β : F} (hb : f.IsRoot β) : ∃ s ∈ S, j β = c * s := by
  have := Polynomial.IsRoot.map (f := j) hb
  rw [hf, Polynomial.IsRoot, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at this
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 this
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hx
  refine ⟨s, hs, ?_⟩
  simpa [sub_eq_zero] using e
end DeRhamReciprocity.F.HeckePolynomialRoots₂
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.AlgebraicityRamanujanBound
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.HeckePolynomialRoots₂
variable {p n : ℕ} [Fact p.Prime]

theorem alg {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {π : Cusp K (Fin n)}
    (A : Aut K ι e μ r π) (hn : 0 < n) (u : π.Unitary) : RegularReciprocity.World.Alg {RegularReciprocity.ofUnitaryCuspForm π hn u} e := by
  intro φ z hz
  simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at hz
  have e1 : ι.toRingHom.comp (ι.symm.toRingHom.comp φ) = φ := by ext x; simp
  have h := A.inf (ι.symm.toRingHom.comp φ)
  rw [e1] at h
  change z ∈ π.inf (rsC K φ) at hz
  rw [h] at hz
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨a, rfl⟩

theorem ram (w : AutomorphicTransferInputs₂) {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    {π : Cusp K (Fin n)} (A : Aut K ι e μ r π) (hn : 0 < n) {P : Ideal Zb} (hP : P.IsMaximal) (sp : Sph π P) :
    ∀ z ∈ AutomorphicTensorProduct.sat (π.loc (pt K P hP).v), ‖z‖ = 1 := by
  obtain ⟨u, cm, -⟩ := A.conjSelfDual₂
  have R := (w.laws.ram K ⟨inferInstance, Or.inr cm⟩ (RegularReciprocity.ofUnitaryCuspForm π hn u) e (alg A hn u)).1 P hP sp
  intro z hz
  refine R z ?_
  show z ∈ dite _ _ _
  rw [dif_pos hP]
  exact hz
end DeRhamReciprocity.F.AlgebraicityRamanujanBound
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.SingleRootArgument
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.HeckePolynomialRoots₂ DeRhamReciprocity.F.AlgebraicityRamanujanBound
variable {p n : ℕ} [Fact p.Prime]

theorem part1 (w : AutomorphicTransferInputs₂) (g0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (ra : RegularAlgebraicPotUnramified.RegularAlgebraicOfAutomorphic) {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ}
    {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {π : Cusp K (Fin n)} (hn : 0 < n) (fd : Fd K) (A : Aut K ι (AutomorphyLifting.E.hf n) μ r π)
    (ir : Irr (Gal K) (gen r)) {P : Ideal Zb} (hP : P.IsMaximal) (pP : (p : Zb) ∉ P) (sp : Sph π P) :
    Unram K P r ∧ IsPotentiallyUnramifiedPure ι K P r := by
  have C := (g0 p n K ι π hn fd A.conjSelfDual₂ (ra p n ι K μ r π hn fd A)).2 r A.att (semisimple_of_irreducible₆ ir)
  have Fr := (C.2 P hP pP).1 sp
  have rm := ram w A hn hP sp
  have key : ∀ φ, IsFrob K P φ → ∀ α, (gen r φ).val.charpoly.IsRoot α →
      ‖ι α‖ = ‖(GaloisComparison.qq K P : ℂ) ^ ((AutomorphyLifting.E.hf n : ℂ) / 2)‖⁻¹ := by
    intro φ hφ α ha
    have hF := Fr.2 φ hφ
    rw [gen_inv A.att.1.1 hφ.1] at hF
    obtain ⟨a0, hi⟩ := root_inv ha
    obtain ⟨s, hs, e⟩ := root_hp ι.toRingHom hF hi
    have e2 : ‖ι α‖⁻¹ = ‖(GaloisComparison.qq K P : ℂ) ^ ((AutomorphyLifting.E.hf n : ℂ) / 2)‖ := by
      rw [← norm_inv, ← map_inv₀]
      change ‖ι.toRingHom α⁻¹‖ = _
      rw [e, norm_mul, rm s hs, mul_one]
    rw [← e2, inv_inv]
  exact ⟨Fr.1, K, le_rfl, inferInstance, Fr.1, fun φ hφ α β ha hb => by rw [key φ hφ α ha, key φ hφ β hb]⟩

theorem one_root {F : Type} [Field F] {M : Matrix (Fin 1) (Fin 1) F} {α : F} (h : M.charpoly.IsRoot α) : α = M 0 0 := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_one] at h
  simpa [sub_eq_zero] using h

theorem part2 (pu : RegularAlgebraicPotUnramified.CharacterPotentiallyUnramified) {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {e : ℤ}
    {μ : HodgeTateWeightFamily p} {r : Rep 1 (Ol p)} {π : Cusp K (Fin 1)} (A : Aut K ι e μ r π) {P : Ideal Zb} (hP : P.IsMaximal)
    (pP : (p : Zb) ∉ P) : IsPotentiallyUnramifiedPure ι K P r := by
  obtain ⟨N, hN, fN, u⟩ := pu p K r P inferInstance A.att.1 hP pP
  exact ⟨N, hN, fN, u, fun φ _ α β ha hb => by rw [one_root ha, one_root hb]⟩
end DeRhamReciprocity.F.SingleRootArgument
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.LocalCompatibilityAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem localTransferImplication_of (ra : RegularAlgebraicPotUnramified.RegularAlgebraicOfAutomorphic) (pu : RegularAlgebraicPotUnramified.CharacterPotentiallyUnramified) : LocalTransferImplication := by
  intro w _ _ g0 p n _ ι K _ e μ r π hn fd A ir P hP pP
  refine ⟨fun he sp => ?_, fun h1 => ?_⟩
  · subst he
    exact SingleRootArgument.part1 w g0 ra hn fd A ir hP pP sp
  · subst h1
    exact SingleRootArgument.part2 pu A hP pP

theorem locZ_of (ra : RegularAlgebraicPotUnramified.RegularAlgebraicOfAutomorphic) (pu : RegularAlgebraicPotUnramified.CharacterPotentiallyUnramified) : AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → AutomorphyLifting.E.GaloisRepresentationExistsEveryRank → SphericalLocalCompatibility₂ :=
  fun w g a g0 => localTransferImplication_of ra pu w g a g0
end DeRhamReciprocity.F.LocalCompatibilityAssembly
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.RegularAlgebraicProof
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem lift_emb (K : Fld) (τ : K →+* ℂ) : ∃ φ : Qb →+* ℂ, rsC K φ = τ := by
  let _ : Algebra K ℂ := τ.toAlgebra
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let ψ : Qb →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨ψ.toRingHom, ?_⟩
  ext x
  exact ψ.commutes x

theorem step_lt (L : List ℤ) (hS : L.Pairwise (· ≥ ·)) (hN : L.Nodup) (k : ℕ) (hk : k + 1 < L.length) :
    L.getD (k + 1) 0 + 1 ≤ L.getD k 0 := by
  have hk' : k < L.length := by omega
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
  have h1 : L[k] ≥ L[k + 1] := List.pairwise_iff_getElem.1 hS k (k + 1) hk' hk (by omega)
  have h2 : L[k] ≠ L[k + 1] := by
    intro h
    have := (List.Nodup.getElem_inj_iff hN).1 h
    omega
  omega

theorem anti (L : List ℤ) (hS : L.Pairwise (· ≥ ·)) (hN : L.Nodup) (i i' : ℕ) (h : i ≤ i')
    (hl : i' < L.length) : L.getD i' 0 + i' ≤ L.getD i 0 + i := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h1 := step_lt L hS hN m hl
    have h2 := ih (by omega)
    push_cast
    linarith

theorem main_eq {p n : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p}
    {r : Rep n (Ol p)} {π : Cusp K (Fin n)} (hn : 0 < n) (A : Aut K ι (AutomorphyLifting.E.hf n) μ r π) (φ : Qb →+* ℂ) :
    let j : Qb →+* Ql p := ι.symm.toRingHom.comp φ
    let L : List ℤ := (μ j).sort (· ≥ ·)
    L.length = n ∧ L.Pairwise (· ≥ ·) ∧ L.Nodup ∧
    π.inf (rsC K φ) = Finset.univ.val.map fun i : Fin n =>
      -(((L.getD i 0 + (i : ℤ) - ((n : ℤ) - 1) : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB n i) := by
  intro j L
  have hreg := A.reg j
  have hL : L.length = n := by rw [Multiset.length_sort]; exact hreg.2
  have hN : L.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact hreg.1
  refine ⟨hL, Multiset.pairwise_sort _ _, hN, ?_⟩
  have hinf := A.inf j
  have e1 : ι.toRingHom.comp j = φ := by ext x; simp [j]
  rw [e1] at hinf
  rw [hinf, ← Multiset.sort_eq (μ j) (· ≥ ·), Fin.univ_val_map, Multiset.map_coe]
  congr 1
  apply List.ext_getElem
  · simp [L, hL]
  · intro k h1 h2
    have hk : k < L.length := by simpa only [List.length_map] using h1
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ hk]
    have h1n : 1 ≤ n := hn
    simp only [AutomorphyLifting.E.hf, AutomorphicRepresentationsGL.rhoB]
    push_cast [Nat.cast_sub h1n]
    ring

theorem regular_algebraic_of_automorphic : DeRhamReciprocity.F.RegularAlgebraicPotUnramified.RegularAlgebraicOfAutomorphic := by
  intro p n _ ι K _ μ r π hn _ A
  choose φ hφ using fun τ : K →+* ℂ => lift_emb K τ
  refine ⟨fun τ i => ((μ (ι.symm.toRingHom.comp (φ τ))).sort (· ≥ ·)).getD i 0 + (i : ℤ) - ((n : ℤ) - 1),
    fun τ => ?_⟩
  obtain ⟨hL, hS, hN, he⟩ := main_eq hn A (φ τ)
  rw [hφ τ] at he
  refine ⟨?_, he⟩
  intro i i' hii
  have := anti _ hS hN i i' hii (by rw [hL]; exact i'.2)
  simp only
  linarith

end DeRhamReciprocity.F.RegularAlgebraicProof
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.RankOnePotUnramified
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem matrix_fin_one_mul_apply {R : Type} [CommRing R] (A B : Matrix (Fin 1) (Fin 1) R) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply]

theorem matrix_fin_one_pow_apply {R : Type} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) (k : ℕ) : (A ^ k) 0 0 = A 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, matrix_fin_one_mul_apply, ih, pow_succ]

theorem gl_fin_one_apply_ne_zero {R : Type} [Field R] (A : GL (Fin 1) R) : A.val 0 0 ≠ 0 := by
  intro h
  have h1 : ((A * A⁻¹ : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) 0 0 = 1 := by simp
  rw [Units.val_mul, matrix_fin_one_mul_apply, h, zero_mul] at h1
  exact zero_ne_one h1

theorem root_of_rel {R : Type} [Field R] {A B : GL (Fin 1) R} {q : ℕ} (hq : 1 ≤ q) (E : A * B = B ^ q * A) :
    B.val 0 0 ^ (q - 1) = 1 := by
  have h := congrArg (fun M : GL (Fin 1) R => M.val 0 0) E
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, matrix_fin_one_mul_apply, matrix_fin_one_pow_apply] at h
  have h2 : B.val 0 0 = B.val 0 0 ^ q := mul_left_cancel₀ (gl_fin_one_apply_ne_zero A) (by rw [h, mul_comm])
  rw [← Nat.sub_add_cancel hq, pow_succ] at h2
  have h3 : 1 * B.val 0 0 = B.val 0 0 ^ (q - 1) * B.val 0 0 := by rw [one_mul]; exact h2
  exact (mul_right_cancel₀ (gl_fin_one_apply_ne_zero B) h3).symm

theorem roots_far {F : Type} [NormedField F] {m : ℕ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : F, z ^ m = 1 → z ≠ 1 → δ ≤ ‖z - 1‖ := by
  let S := (Polynomial.nthRootsFinset m (1 : F)).erase 1
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS (fun z => ‖z - 1‖), (Finset.lt_inf'_iff hS).2 fun z hz =>
      norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hz)), fun z hz h1 => ?_⟩
    exact Finset.inf'_le _ (Finset.mem_erase.2 ⟨h1, (Polynomial.mem_nthRootsFinset hm _).2 hz⟩)
  · exact ⟨1, one_pos, fun z hz h1 =>
      (hS ⟨z, Finset.mem_erase.2 ⟨h1, (Polynomial.mem_nthRootsFinset hm _).2 hz⟩⟩).elim⟩

theorem gen_one_rep {p : ℕ} [Fact p.Prime] (g : G) : gen (1 : AutomorphyLiftingStatement.Rep 1 (Ol p)) g = 1 := by
  simp [gen]

theorem character_potentially_unramified : DeRhamReciprocity.F.RegularAlgebraicPotUnramified.CharacterPotentiallyUnramified := by
  intro p _ K r P hK hr hP hpP
  have hPi : P.IsMaximal := hP
  obtain ⟨N0, f0, h0⟩ := LocalLiftingRing.B.near' hr (ε := 1 / 2) (by norm_num)
  have f1 : FiniteDimensional ℚ ↥(K ⊔ N0) := AutomorphyLiftingStatement.fd_sup hK f0
  have nf1 := CharactersWithLocalConditions.nf (K ⊔ N0)
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob (K ⊔ N0) P
  have hloc : AutomorphyLiftingStatement.loc (K ⊔ N0) P ≤ CharactersWithLocalConditions.Gal K := fun g hg => CharactersWithLocalConditions.Gal_anti le_sup_left hg.2
  have hr1 : IsRep (AutomorphyLiftingStatement.loc (K ⊔ N0) P) r :=
    ⟨fun a ha b hb => hr.1 a (hloc ha) b (hloc hb), hr.2.mono fun _ hx => hloc hx⟩
  have hred : ∀ g ∈ AutomorphyLiftingStatement.loc (K ⊔ N0) P, red r g = 1 := by
    intro g hg
    have hle := h0 g (hloc hg) (CharactersWithLocalConditions.Gal_anti le_sup_right hg.2)
    have e : red r g = red (1 : AutomorphyLiftingStatement.Rep 1 (Ol p)) g := LocalLiftingRing.B.red_iff.2 fun i j => by
      rw [gen_one_rep, Units.val_one]
      have := hle i j
      linarith
    rw [e]
    simp [red]
  have hfin : Finite (𝓞 ↥(K ⊔ N0) ⧸ P.under (𝓞 ↥(K ⊔ N0))) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (CharactersWithLocalConditions.under_ne_bot (K ⊔ N0) P)
  have hq : 1 < GaloisComparison.qq (K ⊔ N0) P := Finite.one_lt_card
  have key : ∀ τ ∈ Ine P ⊓ CharactersWithLocalConditions.Gal (K ⊔ N0), (gen r τ).val 0 0 ^ (GaloisComparison.qq (K ⊔ N0) P - 1) = 1 :=
    fun τ hτ => root_of_rel hq.le (LocalLiftingRing.B.tameRel f1 hP hpP hφ hr1 hred hτ)
  obtain ⟨δ, hδ, hδS⟩ := roots_far (F := Ql p) (m := GaloisComparison.qq (K ⊔ N0) P - 1) (by omega)
  obtain ⟨N2, f2, h2⟩ := LocalLiftingRing.B.near' hr (ε := δ / 2) (by positivity)
  refine ⟨K ⊔ N0 ⊔ N2, le_sup_left.trans le_sup_left, AutomorphyLiftingStatement.fd_sup f1 f2, fun g hg => ?_⟩
  have g1 : g ∈ CharactersWithLocalConditions.Gal (K ⊔ N0) := CharactersWithLocalConditions.Gal_anti le_sup_left hg.2
  have g2 : g ∈ CharactersWithLocalConditions.Gal N2 := CharactersWithLocalConditions.Gal_anti le_sup_right hg.2
  have gK : g ∈ CharactersWithLocalConditions.Gal K := CharactersWithLocalConditions.Gal_anti le_sup_left g1
  have a1 := key g ⟨hg.1, g1⟩
  have a2 := h2 g gK g2 0 0
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at a2
  have hx : (gen r g).val 0 0 = 1 := by
    by_contra hne
    have := hδS _ a1 hne
    linarith
  apply AutomorphyLiftingStatement.gen_inj
  rw [map_one]
  change gen r g = 1
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, hx]
  simp

end DeRhamReciprocity.F.RankOnePotUnramified
end
end
section

namespace DeRhamReciprocity.F.RegularAlgebraicPotUnramified

theorem regularAlgebraicOfAutomorphic_holds : RegularAlgebraicOfAutomorphic := DeRhamReciprocity.F.RegularAlgebraicProof.regular_algebraic_of_automorphic

theorem characterPotentiallyUnramified_holds : CharacterPotentiallyUnramified := DeRhamReciprocity.F.RankOnePotUnramified.character_potentially_unramified

end DeRhamReciprocity.F.RegularAlgebraicPotUnramified

end
section

namespace DeRhamReciprocity.F
theorem localTransferImplication_holds : LocalTransferImplication := LocalCompatibilityAssembly.localTransferImplication_of RegularAlgebraicPotUnramified.regularAlgebraicOfAutomorphic_holds RegularAlgebraicPotUnramified.characterPotentiallyUnramified_holds
theorem locZ_from : AutomorphicTransferInputs₂ → BrG → AutomorphicNotionsComparison → AutomorphyLifting.E.GaloisRepresentationExistsEveryRank → DeRhamReciprocity.SphericalLocalCompatibility₂ := LocalCompatibilityAssembly.locZ_of RegularAlgebraicPotUnramified.regularAlgebraicOfAutomorphic_holds RegularAlgebraicPotUnramified.characterPotentiallyUnramified_holds
end DeRhamReciprocity.F
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements.ConjugateTraces
open DeRhamReciprocity.F

theorem galSup {M X : Fld} {h : G} (hh : h ∈ CharactersWithLocalConditions.Gal (M ⊔ X)) : h ∈ CharactersWithLocalConditions.Gal M := by
  unfold CharactersWithLocalConditions.Gal at hh ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hh ⊢
  exact fun y hy => hh y (le_sup_left (a := M) (b := X) hy)

theorem trConj {p : ℕ} [Fact p.Prime] {H : Subgroup G} {A : Rep 2 (Ol p)} (hA : IsHom H A) {x m : G} (hx : x ∈ H)
    (hm : m ∈ H) : (gen A (m⁻¹ * x * m)).val.trace = (gen A x).val.trace := by
  have h1 : A 1 = 1 := by
    have e := hA 1 H.one_mem 1 H.one_mem
    rw [mul_one] at e
    exact left_eq_mul.mp e
  have hinv : A m⁻¹ = (A m)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← hA _ (H.inv_mem hm) _ hm, inv_mul_cancel, h1]
  have hc : A (m⁻¹ * x * m) = (A m)⁻¹ * A x * A m := by
    rw [hA _ (H.mul_mem (H.inv_mem hm) hx) _ hm, hA _ (H.inv_mem hm) _ hx, hinv]
  simp only [gen, hc, map_mul, map_inv]
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem trace_conj_eq_of_coset {p : ℕ} [Fact p.Prime] {L M : Fld} {t u g : G} {B : Rep 2 (Ol p)} (hLM : GalOver L M)
    (hB : IsHom (CharactersWithLocalConditions.Gal M) B) (ht : t ∈ CharactersWithLocalConditions.Gal L) (hu : u ∈ CharactersWithLocalConditions.Gal M) (hg : g ∈ CharactersWithLocalConditions.Gal M) :
    (gen (cjR (t * u) B) g).val.trace = (gen (cjR t B) g).val.trace := by
  have e : (t * u)⁻¹ * g * (t * u) = u⁻¹ * (t⁻¹ * g * t) * u := by group
  have hc : t⁻¹ * g * t ∈ CharactersWithLocalConditions.Gal M := by
    have := hLM.2 t⁻¹ ((CharactersWithLocalConditions.Gal L).inv_mem ht) g hg
    rwa [inv_inv] at this
  show (gen B ((t * u)⁻¹ * g * (t * u))).val.trace = (gen B (t⁻¹ * g * t)).val.trace
  rw [e]
  exact trConj hB hc hu

theorem tauCj {p : ℕ} [Fact p.Prime] {L M : Fld} {t u g : G} {B : Rep 2 (Ol p)} (hLM : GalOver L M)
    (hB : IsHom (CharactersWithLocalConditions.Gal M) B) (ht : t ∈ CharactersWithLocalConditions.Gal L) (hu : u ∈ CharactersWithLocalConditions.Gal M) (hg : g ∈ CharactersWithLocalConditions.Gal M) :
    tau (cjR (t * u) B) g = tau (cjR t B) g := by
  unfold tau
  rw [trace_conj_eq_of_coset hLM hB ht hu hg, trace_conj_eq_of_coset hLM hB ht hu ((CharactersWithLocalConditions.Gal M).inv_mem hg)]

end DeRhamReciprocity.F.BlockFamilyStatements.ConjugateTraces

namespace DeRhamReciprocity.F.BlockFamilyStatements
open DeRhamReciprocity.F ConjugateTraces

theorem sepCj_holds : ConjugateSeparationPersists := by
  intro p _ L M L' s s' m m' A A' hLM hs hs' hm hm' hA hA' hL' hS N hN
  obtain ⟨h, hh, h4, hne⟩ := hS (L' ⊔ N) inferInstance
  have hh' : h ∈ CharactersWithLocalConditions.Gal (M ⊔ L' ⊔ N) := by rwa [sup_assoc]
  have hhM : h ∈ CharactersWithLocalConditions.Gal M := galSup hh
  refine ⟨h, hh', ?_, ?_⟩
  · rwa [tauCj hLM hA.1 hs hm hhM]
  · rwa [tauCj hLM hA.1 hs hm hhM, tauCj hLM hA'.1 hs' hm' hhM]

end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CurveTowerCMGalois
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem galCM_holds : GalCM := fun _ _ hK hK' h => PolarisedDeformation.hu.cm_key hK hK' h

theorem automorphicRegularAlgebraic_holds : AutomorphicRegularAlgebraic := by
  intro p _ K _ ι μ r π A
  have A' : Aut K ι (AutomorphyLifting.E.hf 2) μ r π := by simpa [AutomorphyLifting.E.hf] using A
  choose φ hφ using fun τ : K →+* ℂ => DeRhamReciprocity.F.RegularAlgebraicProof.lift_emb K τ
  refine ⟨fun τ i => ((μ (ι.symm.toRingHom.comp (φ τ))).sort (· ≥ ·)).getD i 0 + (i : ℤ) - ((2 : ℤ) - 1),
    fun τ => ?_⟩
  obtain ⟨hL, hS, hN, he⟩ := DeRhamReciprocity.F.RegularAlgebraicProof.main_eq (n := 2) (by norm_num) A' (φ τ)
  rw [hφ τ] at he
  refine ⟨?_, he⟩
  intro i i' hii
  have := DeRhamReciprocity.F.RegularAlgebraicProof.anti _ hS hN i i' hii (by rw [hL]; exact i'.2)
  simp only
  linarith

end DeRhamReciprocity.F.CurveTowerCMGalois

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockInductionStep
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements DeRhamReciprocity.F.BlockFamilyStatements.GaloisCompositumLemmas DeRhamReciprocity.F.CurveTowerCMGalois DeRhamReciprocity.F.CurveTowerCMGalois.ConjugatorFamiliesInTowers DeRhamReciprocity.F.CurveTowerCMGalois.FiniteWitness DeRhamReciprocity.F.UnipotentSeparation

theorem yStepZ_of (h1 : BlkUp) (h2 : ExistsAdditionalBlockUniformWitness) (h3 : ConjugateSeparationPersists) : YStepZ := by
  intro p s _ ι L M Yv _ _ I _ σ B₀ U w a b Y πY Un an bn B₁ Φ' hL hMu hM hLM hkM hTw hσ hp hspl hB hS hDv hUn hUd hab
    hsum hW hYv hMY hΦ
  obtain ⟨Z, hZ, hYZ, hup⟩ := h1 p s ι L M Yv B₀ U w a b Y πY hL hM hLM hYv hMY hB
  obtain ⟨L', iL', iML', σ', Yn, πn, hT, hF', hFM, hD, hR, hσσ, htow, hBn, hΦn, hSn, hSo⟩ :=
    h2 p s ι L M Z I σ B₀ U w a b Y πY Un an bn B₁ Φ' hL hMu hM hLM hkM hTw hσ hp hspl hB hS hDv hUn hUd hab hsum hW hZ
      (hMY.trans hYZ) hΦ
  obtain ⟨πY', hB'⟩ := hup L' iML' hT hF' hFM hD
  refine ⟨L', iL', iML', σ', Yn, πn, πY', hT, hF', hFM, disj_mono hYZ hD, hR, hσσ, htow, hB', hBn, hΦn, ?_⟩
  intro i i' t t' hne
  cases t with
  | none =>
    cases t' with
    | none => exact hSn i i' (fun h => hne (by subst h; rfl))
    | some t' => exact (hSo i i' t').1
  | some t =>
    cases t' with
    | none => exact (hSo i' i t).2
    | some t' =>
      have key := h3 p L M L' (σ i) (σ i') ((σ i)⁻¹ * σ' i) ((σ i')⁻¹ * σ' i') (Y t) (Y t') hLM (hσ.1 i) (hσ.1 i')
        (hσσ i) (hσσ i') (hB t).aut.att.1 (hB t').aut.att.1 inferInstance
        (hS i i' t t' (fun h => hne (by cases h; rfl)))
      simp only [mul_inv_cancel_left] at key
      exact key

theorem yStep_of_Z (hS : YStepZ) (h1 : IrreducibleBigWitness) : RankTwoBlockExtension := by
  intro p s _ ι L M Yv _ _ I _ σ B₀ U w a b Y πY Un an bn hL hMu hM hLM hkM hTw hσ hp hspl hB hS' hDv hUn hUd hab
    hsum hW hYv hMY
  obtain ⟨L', iL', iML', σ', Yn, πn, πY', hT, hF', hFM, hD, hR, hσσ, htow, hB', hBn, -, hSep⟩ :=
    hS p s ι L M Yv I σ B₀ U w a b Y πY Un an bn ∅ (fun F r => Irr (Gal F) (gen r) ∧ HasBigAdjointImage F r) hL hMu hM hLM hkM hTw
      hσ hp hspl hB hS' hDv hUn hUd hab hsum hW hYv hMY (fun K _ μ E πE hC _ => h1 p s ι L M K B₀ Un Y μ E πE hC)
  exact ⟨L', iL', iML', σ', Yn, πn, πY', hT, hF', hFM, hD, hR, hσσ, htow, hB', hBn, hSep⟩

theorem yStepZ_final (hK : AvoidFieldsAndWitnesses) (hFr : FrattiniAvoidFieldKeepsJointImage) (hW : W2I) (hAP : AutPol) (hB : BlkUp) (hC : CurveTowerSplit) (hNe : WNe) (h1 : IrreducibleBigWitness)
    (h2 : WPl) (hSp : RankTwoBlockProperties) (hIw : IwahoriUnipotentBigImage) (hPu : PurityAwayFromP.PurityFromAutomorphyOffP) : YStepZ :=
  yStepZ_of hB (existsAdditionalBlockUniformWitness_of hK hFr hW hAP hC hNe finitelyManyPlaceOrbits_holds nZc_holds h1 h2 hSp hIw automorphicRegularAlgebraic_holds galCM_holds hPu) sepCj_holds

end DeRhamReciprocity.F.BlockInductionStep
end
end
