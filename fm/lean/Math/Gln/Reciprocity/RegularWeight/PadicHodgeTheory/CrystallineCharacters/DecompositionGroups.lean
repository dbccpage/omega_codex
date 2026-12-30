import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.Transport
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA PadicHodge Filter Topology
set_option linter.unusedSectionVars false

noncomputable section
namespace PeriodModule
namespace OpenSubgroupDecompositionGroup
variable {l : ℕ} [Fact l.Prime]

theorem setup (H : Subgroup (Γ l)) (hH : IsOpen (H : Set (Γ l))) :
    ∃ (x : Pt) (j : Qb →+* Ql l) (e : x.K →+* Ql l), T.Emb x j e ∧ localGaloisComap j x.k x.P = H := by
  obtain ⟨j⟩ : Nonempty (Qb →+* Ql l) := ⟨(IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql l)).toRingHom⟩
  obtain ⟨P, hm, -, hj⟩ := (trans l).ind j
  obtain ⟨k, -, fd, hk⟩ := exact_fld hj (⊥ : Fld) H hH
  have top : localGaloisComap j (⊥ : Fld) P = ⊤ :=
    TameTaylorWilesSystems.Fr.localSubgroup_eq_top (fun g _ => by rw [Gal, IntermediateField.fixingSubgroup_bot]; trivial) hj
  let x := ptP k fd P hm
  obtain ⟨e, he⟩ := exists_emb (y := x) hj
  exact ⟨x, j, e, he, hk.trans (by rw [top, top_inf_eq])⟩

variable {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}

theorem lubinTate_eq_reciprocity_on_inertia {π : x.Kˣ} {ψ : Γ l → x.K} (rc : ∀ γ (w : x.W), (w : G) = res j γ → ψ γ = weilReciprocityMap x w * π ^ deg x.k x.P w) :
    ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w := fun γ w a b => by
  rw [rc γ w a, ((weil.ker x w w.2).1).2 b, zpow_zero, mul_one]

theorem htC (h : T.Emb x j e) {ψ : Γ l → x.K} (c : Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ))
    (rc : ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w) (δ₀ δ : Γ l)
    {ρ : LRep l 1} (hρ : IsHodgeTateLocal (localGaloisComap j x.k x.P) ρ) (hv : ∀ g ∈ localGaloisComap j x.k x.P, (ρ g).val 0 0 = δ₀ (e (ψ g))) :
    HasHT (localGaloisComap j x.k x.P) ρ δ {if ∀ a, (δ⁻¹ * δ₀) (e a) = e a then -1 else 0} := by
  have o := opH h
  obtain ⟨M, m1, m2⟩ := hρ.2 δ
  obtain ⟨i, hi, P⟩ := per_ht o m2 m1
  obtain ⟨i', rfl⟩ := Multiset.card_eq_one.1 m1
  obtain rfl := Multiset.mem_singleton.1 hi
  replace P : _root_.ClassFieldsTheory.LA.Per fun g => (δ⁻¹ * δ₀) (e (ψ g)) * ep g ^ i :=
    P.congr ((ev_open o).mono fun g m => by rw [hv g m]; rfl)
  convert m2
  split_ifs with k
  · have := LocalCoefficients.Gal.eq_zero_of_per_ep_zpow (i := 2 + 2 * i) (((per_eps ClassFieldsTheory.classFieldTheory_of_reciprocity h c rc).mul (P.mul P)).congr ((ev_open o).mono fun g m => by
      have := c.ne m
      have n : ep g ≠ 0 := (epsL g).ne_zero
      simp only [k, zpow_add₀ n, two_mul]
      field_simp))
    omega
  · exact (LocalCoefficients.Gal.eq_zero_of_per_ep_zpow (((per_tau ClassFieldsTheory.classFieldTheory_of_reciprocity h c rc _ k).inv.mul P).congr ((ev_open o).mono fun g m =>
      inv_mul_cancel_left₀ ((c.gal _).ne m) _))).symm

end OpenSubgroupDecompositionGroup
end PeriodModule

end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge Filter Topology
set_option linter.unusedSectionVars false

noncomputable section
namespace PeriodModule
namespace CrystallineCharacterPower
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}

theorem character_map_pow₂ {H : Subgroup (Γ l)} {φ : Γ l → Qp l} (c : ClassFieldsTheory.LA.Ch H φ) {g : Γ l} (hg : g ∈ H) (n : ℕ) :
    φ (g ^ n) = φ g ^ n := by
  induction n with
  | zero => simpa using c.one
  | succ n ih => rw [pow_succ, c.mul _ (pow_mem hg n) _ hg, ih, pow_succ]

theorem nrm_one {H : Subgroup (Γ l)} (ho : IsOpen (H : Set (Γ l))) {φ : Γ l → Qp l} (c : ClassFieldsTheory.LA.Ch H φ) {g : Γ l}
    (hg : g ∈ H) : ‖φ g‖ = 1 := by
  obtain ⟨ρ, r1, r2⟩ := c.rep ho
  obtain ⟨X, hX⟩ := exists_lat r1
  have le : ∀ g ∈ H, ‖φ g‖ ≤ 1 := fun g hg => by
    have e1 : (X * ρ g * X⁻¹).val = Matrix.scalar (Fin 1) (φ g) := by
      rw [Units.val_mul, Units.val_mul, r2 g hg,
        ← (Matrix.scalar_commute (φ g) (fun _ => Commute.all _ _) X.val).eq, mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, mul_one]
    have := hX g hg 0 0
    rwa [e1, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at this
  have m : φ g * φ g⁻¹ = 1 := by rw [← c.mul _ hg _ (inv_mem hg), mul_inv_cancel, c.one]
  have a := le g hg
  have b := le _ (inv_mem hg)
  have : ‖φ g‖ * ‖φ g⁻¹‖ = 1 := by rw [← norm_mul, m]; simp
  nlinarith [norm_nonneg (φ g), norm_nonneg (φ g⁻¹)]

theorem near {H : Subgroup (Γ l)} (ho : IsOpen (H : Set (Γ l))) {φ : Γ l → Qp l} (c : ClassFieldsTheory.LA.Ch H φ) {r : ℝ}
    (hr : 0 < r) : ∃ U : Subgroup (Γ l), IsOpen (U : Set (Γ l)) ∧ ∀ g ∈ U, g ∈ H ∧ ‖φ g - 1‖ < r := by
  have t := c.tend ho
  have ev : ∀ᶠ g in 𝓝 (1 : Γ l), g ∈ H ∧ ‖φ g - 1‖ < r :=
    (ClassFieldsTheory.LA.ev_open ho).and (t.eventually (Metric.ball_mem_nhds 1 hr) |>.mono fun g hg => by
      rwa [dist_eq_norm] at hg)
  exact ClassFieldsTheory.LA.ex_open ev

theorem expo {H : Subgroup (Γ l)} (ho : IsOpen (H : Set (Γ l))) {φ : Γ l → Qp l} (c : ClassFieldsTheory.LA.Ch H φ) {r : ℝ}
    (hr : 0 < r) : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ H, ‖φ g ^ n - 1‖ < r := by
  obtain ⟨U, uo, hu⟩ := near ho c hr
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨U.isClosed_of_isOpen uo, uo⟩ U.one_mem
  have : N.toSubgroup.FiniteIndex := N.toOpenSubgroup.finiteIndex_of_finite_quotient
  refine ⟨N.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g hg => ?_⟩
  have m : g ^ N.toSubgroup.index ∈ N.toSubgroup := Subgroup.pow_index_mem _ g
  rw [← character_map_pow₂ c hg]
  exact (hu _ (hN m)).2

section chi
variable (h : T.Emb x j e) {ψ : Γ l → x.K} (c : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ)) {E : PadicCoeffField l}
  (hB : Big (localGaloisComap j x.k x.P) E)
include h c hB

theorem chi_hf (δ₀ : Γ l) : ∀ g ∈ localGaloisComap j x.k x.P, δ₀ (e (ψ g)) ∈ E ∧ ‖δ₀ (e (ψ g))‖ = 1 := fun g hg =>
  ⟨hB _ (fun _ hh => (mem_decompositionSubgroup_iff_fixes h).1 hh _) δ₀, by rw [norm_gal]; exact nrm_one (ClassFieldsTheory.LA.opH h) c hg⟩

def chi (δ₀ : Γ l) : Γ l → (OE E)ˣ := IntegralUnitCharacter.mkU _ (fun g => δ₀ (e (ψ g))) (chi_hf h c hB δ₀)

theorem chi_val (δ₀ : Γ l) {g : Γ l} (hg : g ∈ localGaloisComap j x.k x.P) :
    ((chi h c hB δ₀ g : OE E) : Qp l) = δ₀ (e (ψ g)) := IntegralUnitCharacter.mkUnit_val₂ _ hg

theorem chi_mul (δ₀ : Γ l) {a b : Γ l} (ha : a ∈ localGaloisComap j x.k x.P) (hb : b ∈ localGaloisComap j x.k x.P) :
    chi h c hB δ₀ (a * b) = chi h c hB δ₀ a * chi h c hB δ₀ b :=
  IntegralUnitCharacter.mkUnit_mul _ (fun a ha b hb => by simp only [c.mul a ha b hb, map_mul]) ha hb

theorem chi_one (δ₀ : Γ l) : chi h c hB δ₀ 1 = 1 :=
  IntegralUnitCharacter.mkUnit_one _ (by simp only [c.one, map_one])

theorem chi_rep (δ₀ : Γ l) : IsRepL (localGaloisComap j x.k x.P) (chL (chi h c hB δ₀)) :=
  isLocalRep_diagonal_iff.2 ⟨ClassFieldsTheory.LA.opH h, fun _ => ⟨fun a ha b hb => by rw [chi_mul h c hB δ₀ ha hb, map_mul],
    (c.gal δ₀).cont.congr fun g hg => chi_val h c hB δ₀ hg⟩⟩

end chi

section chi2
variable (h : T.Emb x j e) {ψ : Γ l → x.K} (c : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ)) {E : PadicCoeffField l}
  (hB : Big (localGaloisComap j x.k x.P) E)
include h c hB

theorem chi_adm (δ₀ : Γ l) (w : (LocalCoefficients.Gal.TT l)ˣ)
    (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g w.val = e (ψ g) • w.val) :
    Adm σB (localGaloisComap j x.k x.P) (chL (chi h c hB δ₀)⁻¹) := by
  refine ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom (Units.map (LocalCoefficients.Gal.dT δ₀).toMonoidHom w),
    fun g hg => CharacterGroupOperations.m1_ext ?_⟩
  rw [CharacterGroupOperations.act_00]
  have hv : ((((chi h c hB δ₀)⁻¹ g : (OE E)ˣ) : OE E) : Qp l) = (δ₀ (e (ψ g)))⁻¹ := by
    rw [Pi.inv_apply, CharacterGroupOperations.coe_inv, chi_val h c hB δ₀ hg]
  have ne : δ₀ (e (ψ g)) ≠ 0 := (c.gal δ₀).ne hg
  simp only [Units.coe_map, hv]
  change _ * algClosureTensorMap (σB g) (LocalCoefficients.Gal.dT δ₀ w.val) = LocalCoefficients.Gal.dT δ₀ w.val
  rw [LocalCoefficients.Gal.tmap_dT_comm, show algClosureTensorMap (σB g) w.val = _ from w2 g hg, LocalCoefficients.Gal.dT_smul_eq_semilinear, ← Algebra.smul_def,
    inv_smul_smul₀ ne]

theorem chi_crys (δ₀ : Γ l) (w : (LocalCoefficients.Gal.TT l)ˣ)
    (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g w.val = e (ψ g) • w.val) :
    Crys (localGaloisComap j x.k x.P) (chL (chi h c hB δ₀)) :=
  ⟨chi_rep h c hB δ₀, by simpa using CharacterGroupOperations.adm_inv _ _ (chi_adm h c hB δ₀ w w2)⟩

theorem dbs_chi_weight_ite (hD : PhiModuleTheory.T.DeRhamBasisLaws l) (δ₀ : Γ l) (w : (LocalCoefficients.Gal.TT l)ˣ)
    (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g w.val = e (ψ g) • w.val)
    (rc : ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w) (δ : Γ l) :
    PhiModuleTheory.T.DBs (chL (chi h c hB δ₀)) δ ![if ∀ a, (δ⁻¹ * δ₀) (e a) = e a then -1 else 0] := by
  have cr := chi_crys h c hB δ₀ w w2
  have dr := (local_admissibility_laws l).cris_dR _ _ _ cr
  have ht := OpenSubgroupDecompositionGroup.htC h c rc δ₀ δ ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ dr) fun g hg => by
    rw [CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq, chi_val h c hB δ₀ hg]
  obtain ⟨v, hv⟩ := ((hD.dR 1 _ _).1 dr).2 δ
  have hs := PadicHodge.W.HasWeightEigenbasis₂.has (hD.hb _ _ _ _ hv) cr.1
  have m : Finset.univ.val.map v = {v 0} := by simp
  have k1 := hs (v 0)
  have k2 := ht (v 0)
  rw [m, Multiset.count_singleton_self] at k1
  rw [← k1] at k2
  have k3 : v 0 = if ∀ a, (δ⁻¹ * δ₀) (e a) = e a then -1 else 0 := by
    by_contra ne
    rw [Multiset.count_singleton, if_neg ne] at k2
    omega
  convert hv using 1
  funext i; fin_cases i; exact k3.symm

end chi2

end CrystallineCharacterPower
end PeriodModule

end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge Filter Topology
set_option linter.unusedSectionVars false

noncomputable section
namespace PeriodModule
namespace PrescribedWeightCharacter
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}

theorem gal_sub (δ : Γ l) (a : Qp l) : ‖δ a - 1‖ = ‖a - 1‖ := by
  rw [show δ a - 1 = δ (a - 1) by rw [map_sub, map_one], norm_gal]

theorem cond_iff (h : T.Emb x j e) (δ₀ δ : Γ l) :
    (∀ a : Qp l, (∀ g ∈ localGaloisComap j x.k x.P, g a = a) → δ a = δ₀ a) ↔ ∀ u, (δ⁻¹ * δ₀) (e u) = e u := by
  constructor
  · intro hc u
    have := hc _ fun g hg => (mem_decompositionSubgroup_iff_fixes h).1 hg u
    rw [AlgEquiv.mul_apply, ← this, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · intro hk a ha
    have := ha _ ((mem_decompositionSubgroup_iff_fixes h).2 hk)
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
    exact (δ.symm_apply_eq.1 this).symm

section main
variable (h : T.Emb x j e) {ψ : Γ l → x.K} (c : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ)) {E : PadicCoeffField l}
  (hB : Big (localGaloisComap j x.k x.P) E)
include h c hB

theorem character_inv_pow_val (δ₀ : Γ l) (n : ℕ) {g : Γ l} (hg : g ∈ localGaloisComap j x.k x.P) :
    (((((CrystallineCharacterPower.chi h c hB δ₀)⁻¹ ^ n) g : (OE E)ˣ) : OE E) : Qp l) = ((δ₀ (e (ψ g)))⁻¹) ^ n := by
  simp only [Pi.pow_apply, Pi.inv_apply, Units.val_pow_eq_pow_val, Subalgebra.coe_pow, CharacterGroupOperations.coe_inv,
    CrystallineCharacterPower.chi_val h c hB δ₀ hg]

end main

theorem crystallineCharOneEmbedding_of_laws (hD : PhiModuleTheory.T.DeRhamBasisLaws l) : CrystallineCharOneEmbedding l := by
  intro E _ H hH hB
  obtain ⟨x, j, e, h, rfl⟩ := OpenSubgroupDecompositionGroup.setup H hH
  obtain ⟨π, ψ, f, w, c, rc, -, -, w2⟩ := LocalCoefficients.Gal.lt_char h
  have rc' := OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia rc
  have o := ClassFieldsTheory.LA.opH h
  obtain ⟨n, npos, hn⟩ := CrystallineCharacterPower.expo o c (pow_pos (norm_p_padicComplex_pos (p := l)) 2)
  refine ⟨E, n, le_rfl, inferInstance, npos, fun δ₀ => ⟨(CrystallineCharacterPower.chi h c hB δ₀)⁻¹ ^ n, ?_, ?_, ?_, fun δ => ?_⟩⟩
  · exact IntegralUnitCharacter.crys_pow _ o _
      ⟨CharacterGroupOperations.isRepL_inv _ _ (CrystallineCharacterPower.chi_rep h c hB δ₀), CrystallineCharacterPower.chi_adm h c hB δ₀ w w2⟩ n
  · refine IntegralUnitCharacter.isContinuousRep_of_continuous_char _ o _ (by simp [CrystallineCharacterPower.chi_one h c hB δ₀]) (fun a ha b hb => by
      simp only [Pi.pow_apply, Pi.inv_apply, CrystallineCharacterPower.chi_mul h c hB δ₀ ha hb, mul_inv, mul_pow]) fun k => ?_
    obtain ⟨U, uo, hu⟩ := CrystallineCharacterPower.near o c (pow_pos (norm_p_padicComplex_pos (p := l)) k)
    refine ⟨U, uo, fun g hg gH => ?_⟩
    have y1 := (CrystallineCharacterPower.chi_hf h c hB δ₀ g gH).2
    rw [character_inv_pow_val h c hB δ₀ n gH]
    refine (IntegralUnitCharacter.nrm_pow (by rw [norm_inv, y1, inv_one]) n).trans ?_
    rw [IntegralUnitCharacter.nrm_inv y1, gal_sub]
    exact (hu g hg).2.le
  · intro g gH
    have y1 := (CrystallineCharacterPower.chi_hf h c hB δ₀ g gH).2
    refine (p_pow_dvd_integers_iff_norm_le E 2 _).2 ?_
    push_cast
    rw [character_inv_pow_val h c hB δ₀ n gH, inv_pow, IntegralUnitCharacter.nrm_inv (by rw [norm_pow, y1, one_pow]), ← map_pow, gal_sub]
    exact (hn g gH).le
  · have := IntegralUnitCharacter.deRhamBasis_char_pow _ δ _ (CharacterGroupOperations.deRhamBasis_char_inv _ δ _ (CrystallineCharacterPower.dbs_chi_weight_ite h c hB hD δ₀ w w2 rc' δ)) n
    convert this using 3
    by_cases k : ∀ u, (δ⁻¹ * δ₀) (e u) = e u
    · rw [if_pos ((cond_iff h δ₀ δ).2 k), if_pos k]; ring
    · rw [if_neg (fun a => k ((cond_iff h δ₀ δ).1 a)), if_neg k]; ring

end PrescribedWeightCharacter

theorem crystallineCharOneEmbedding_of_deRhamLaws (p : ℕ) [Fact p.Prime] (hD : PhiModuleTheory.T.DeRhamBasisLaws p) : CrystallineCharOneEmbedding p := PrescribedWeightCharacter.crystallineCharOneEmbedding_of_laws hD

end PeriodModule

end
end
