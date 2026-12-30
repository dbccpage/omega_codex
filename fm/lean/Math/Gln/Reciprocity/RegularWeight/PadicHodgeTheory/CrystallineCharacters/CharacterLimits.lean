import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace NearTrivialCharacterContinuity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem continuousOn_of_close_to_one {H : Subgroup (Γ p)} {φ : Γ p → Qp p} (hm : ∀ a ∈ H, ∀ b ∈ H, φ (a * b) = φ a * φ b)
    (h1 : ∀ g ∈ H, ‖φ g‖ ≤ 1)
    (hc : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → ‖φ g - 1‖ ≤ ‖(p : Qp p)‖ ^ k) :
    ContinuousOn φ H := by
  intro h hh
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (PrincipalUnitRoots.norm_p_lt_one₃ (p := p))
  obtain ⟨U, hU, hcU⟩ := hc k
  have ho : IsOpen {x : Γ p | h⁻¹ * x ∈ U} := hU.preimage (continuous_const.mul continuous_id)
  have hmem : {x : Γ p | h⁻¹ * x ∈ U} ∈ 𝓝 h := ho.mem_nhds (by simp [U.one_mem])
  filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with x hx hxH
  have hu : h⁻¹ * x ∈ H := H.mul_mem (H.inv_mem hh) hxH
  have e : φ x = φ h * φ (h⁻¹ * x) := by rw [← hm h hh _ hu, mul_inv_cancel_left]
  rw [dist_eq_norm, e, show φ h * φ (h⁻¹ * x) - φ h = φ h * (φ (h⁻¹ * x) - 1) by ring, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h1 h hh)) ((hcU _ hx hu).trans_lt hk)

theorem frobeniusMatrix_scalar_pow {H : Subgroup (Γ p)} {ρ : LRep p 1} {f : ℕ} {a : Qp p}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) a)) (t : ℕ) : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ (f * t) (Matrix.scalar (Fin 1) (a ^ t)) := by
  obtain ⟨W, e, f₁⟩ := h
  refine ⟨W, e, CharacterGroupOperations.m1_ext ?_⟩
  have a₁ := congrFun (congrFun f₁ 0) 0
  simp only [Matrix.map_apply, CharacterGroupOperations.m1_mul, CharacterGroupOperations.scalar_fin_one_apply] at a₁ ⊢
  rw [Function.iterate_mul]
  induction t with
  | zero => simp [← Algebra.TensorProduct.one_def]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, CharacterGroupOperations.iter_mul, a₁, ← AlgHom.coe_pow, AlgHom.commutes, pow_succ, map_mul]
    ring

theorem frobeniusMatrix_scalar_unique (hL : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ρ : LRep p 1} {f : ℕ}
    (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) {a b : Qp p} (ha : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) a))
    (hb : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) b)) : a = b := by
  obtain ⟨X, hX⟩ := hL.uniq 1 H ρ f _ _ hH hf ha hb
  have e := congrFun (congrFun hX 0) 0
  simp only [CharacterGroupOperations.m1_mul, CharacterGroupOperations.scalar_fin_one_apply] at e
  have hX0 : X.val 0 0 ≠ 0 := by
    intro h0
    have := congrFun (congrFun X.mul_inv 0) 0
    rw [CharacterGroupOperations.m1_mul, h0, zero_mul] at this
    simp at this
  exact (mul_right_cancel₀ hX0 (e.trans (mul_comm _ _))).symm

end
end NearTrivialCharacterContinuity
end PeriodModule

namespace PeriodModule
namespace NearTrivialCharacterContinuity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dbs_weight_zero_of_unramified {H : Subgroup (Γ p)} {ρ : LRep p 1} (hc : Crys H ρ)
    (hT : ∀ γ, HasHT H ρ γ (Multiset.replicate 1 0)) (δ : Γ p) : PhiModuleTheory.T.DBs ρ δ ![0] := by
  obtain ⟨-, hw⟩ := ((PhiModuleTheory.T.deRhamBasis_laws p).dR 1 H ρ).1 (PadicHodge.W.deRham_of_crystalline hc)
  obtain ⟨w, hdb⟩ := hw δ
  have hH := ((PhiModuleTheory.T.deRhamBasis_laws p).hb 1 ρ δ w hdb).has hc.1
  have e := hH.uniq (hT δ)
  have w0 : w 0 = 0 := by simpa using e
  convert hdb using 1
  funext i; fin_cases i; simp [w0]

end
end NearTrivialCharacterContinuity
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace UnramifiedPowerCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots PadicExponentPower

abbrev adjoinSingleField (c : Qp p) : PadicCoeffField p := IntermediateField.adjoin ℚ_[p] {c}

def unramifiedCharValue (c : Qp p) (g : Γ p) : Qp p := padicPower c (UnramifiedAdditiveCharacter.nu g)

section
variable {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖)
include hc

theorem unramifiedCharValue_mul (a b : Γ p) : unramifiedCharValue c (a * b) = unramifiedCharValue c a * unramifiedCharValue c b := by
  simp only [unramifiedCharValue, UnramifiedAdditiveCharacter.nu_mul, padicPower_add hc]

theorem unramifiedCharValue_one : unramifiedCharValue c 1 = 1 := by
  have h : UnramifiedAdditiveCharacter.nu (1 : Γ p) = 0 := by
    have := UnramifiedAdditiveCharacter.nu_mul (p := p) 1 1
    rw [mul_one] at this
    linear_combination -this
  rw [unramifiedCharValue, h, padicPower_zero hc]

theorem unramifiedCharValue_inertia {g : Γ p} (hg : Deg g 0 0) : unramifiedCharValue c g = 1 := by rw [unramifiedCharValue, UnramifiedAdditiveCharacter.nu_in hg, padicPower_zero hc]

theorem norm_unramifiedCharValue (g : Γ p) : ‖unramifiedCharValue c g‖ = 1 := norm_padicPower hc _

theorem norm_unramifiedCharValue_sub_one_le (g : Γ p) : ‖unramifiedCharValue c g - 1‖ ≤ ‖c - 1‖ := norm_padicPower_sub_one_le hc _

theorem unramifiedCharValue_mem_adjoin (g : Γ p) : unramifiedCharValue c g ∈ IntermediateField.adjoin ℚ_[p] {c} := padicPower_mem_adjoin hc _

theorem unramifiedCharValue_frobenius {g : Γ p} {f : ℕ} (hg : Deg g 0 f) : unramifiedCharValue c g = (c ^ f)⁻¹ := by
  rw [unramifiedCharValue, UnramifiedPowerFrobenius.nu_frob hg, padicPower_neg hc, padicPower_natCast hc]

theorem exists_open_norm_unramifiedCharValue_sub_one_le (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, ‖unramifiedCharValue c g - 1‖ ≤ ‖(p : Qp p)‖ ^ k := by
  obtain ⟨U, hU, h⟩ := UnramifiedAdditiveCharacter.exists_open_subgroup_pow_dvd_nu (p := p) k
  refine ⟨U, hU, fun g hg => norm_zpwr_sub_one_le hc ?_⟩
  obtain ⟨z, hz⟩ := h g hg
  rw [hz, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem unramifiedCharValue_mem_and_norm : ∀ g ∈ (⊤ : Subgroup (Γ p)),
    unramifiedCharValue c g ∈ (adjoinSingleField c) ∧ ‖unramifiedCharValue c g‖ = 1 :=
  fun g _ => ⟨unramifiedCharValue_mem_adjoin hc g, norm_unramifiedCharValue hc g⟩

def unramifiedCharUnit : Γ p → (OE (adjoinSingleField c))ˣ := IntegralUnitCharacter.mkU ⊤ (unramifiedCharValue c) (unramifiedCharValue_mem_and_norm hc)

theorem unramifiedCharUnit_val (g : Γ p) : (((unramifiedCharUnit hc g : (OE (adjoinSingleField c))ˣ) : OE (adjoinSingleField c)) : Qp p) =
    unramifiedCharValue c g := IntegralUnitCharacter.mkUnit_val₂ (unramifiedCharValue_mem_and_norm hc) (Subgroup.mem_top g)

theorem unramifiedCharUnit_pow_val (t : ℕ) (g : Γ p) :
    ((((unramifiedCharUnit hc ^ t) g : (OE (adjoinSingleField c))ˣ) : OE (adjoinSingleField c)) : Qp p) = unramifiedCharValue c g ^ t := by
  rw [Pi.pow_apply, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, unramifiedCharUnit_val]

end
end
end UnramifiedPowerCharacter
end PeriodModule

namespace PeriodModule
namespace UnramifiedPowerCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots PadicExponentPower

theorem isCrystallineCharacter_pow_weight_zero {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} (hH : IsOpen (H : Set (Γ p))) {ψ : Γ p → (OE E)ˣ} {a : Qp p}
    (h : CharacterGroupOperations.IsCrystallineCharacter₂ H f ψ a 0) (n : ℕ) : CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ ^ n) (a ^ n) 0 := by
  induction n with
  | zero => simpa using CharacterGroupOperations.isCrystallineCharacter_one (E := E) H f hH
  | succ n ih =>
    have := CharacterGroupOperations.isCrystallineCharacter_mul ih h
    rwa [add_zero, ← pow_succ, ← pow_succ] at this

theorem m1_scal (A : Matrix (Fin 1) (Fin 1) (Qp p)) : A = Matrix.scalar (Fin 1) (A 0 0) :=
  CharacterGroupOperations.m1_ext (by rw [CharacterGroupOperations.scalar_fin_one_apply])

section
variable {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖)
include hc

theorem isRep_unramifiedCharUnit {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) : IsRepL H (chL (unramifiedCharUnit hc)) := by
  refine isLocalRep_diagonal_iff.2 ⟨hH, fun _ => ⟨fun a _ b _ => Units.ext ?_, ?_⟩⟩
  · simp only [Units.coe_map, Units.val_mul]
    change (((unramifiedCharUnit hc (a * b) : (OE (adjoinSingleField c))ˣ) : OE (adjoinSingleField c)) : Qp p) =
      (((unramifiedCharUnit hc a : (OE (adjoinSingleField c))ˣ) : OE (adjoinSingleField c)) : Qp p) * (((unramifiedCharUnit hc b : (OE (adjoinSingleField c))ˣ) : OE (adjoinSingleField c)) : Qp p)
    rw [unramifiedCharUnit_val, unramifiedCharUnit_val, unramifiedCharUnit_val, unramifiedCharValue_mul hc]
  · refine (NearTrivialCharacterContinuity.continuousOn_of_close_to_one (fun a _ b _ => unramifiedCharValue_mul hc a b) (fun g _ => (norm_unramifiedCharValue hc g).le) fun k => ?_).congr
      fun g _ => ?_
    · obtain ⟨U, hU, h⟩ := exists_open_norm_unramifiedCharValue_sub_one_le hc k
      exact ⟨U, hU, fun g hg _ => h g hg⟩
    · change (((unramifiedCharUnit hc g : (OE (adjoinSingleField c))ˣ) : OE (adjoinSingleField c)) : Qp p) = _
      rw [unramifiedCharUnit_val]

theorem unramifiedCharUnit_unramified (H : Subgroup (Γ p)) : ∀ g ∈ H, Deg g 0 0 → chL (unramifiedCharUnit hc) g = 1 := fun g _ hd => by
  refine Units.ext ?_
  rw [CharacterGroupOperations.charRep_val, unramifiedCharUnit_val, unramifiedCharValue_inertia hc hd]
  simp

end
end
end UnramifiedPowerCharacter
end PeriodModule

namespace PeriodModule
namespace UnramifiedPowerCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots PadicExponentPower

theorem unr_chr (hL : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f t : ℕ}
    (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hf' : EichlerShimuraIwahori.ResidueFieldDegreeDivides H (f * t)) {g₀ : Γ p} (hg₀ : g₀ ∈ H) (hd : Deg g₀ 0 (f * t))
    {c : Qp p} {N : ℕ} (hN : 1 ≤ N) (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖ ^ (f * t * N)) :
    ∃ (E₁ : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E₁) (χ : Γ p → (OE E₁)ˣ), CharacterGroupOperations.IsCrystallineCharacter₂ H f χ c 0 ∧
      Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((χ h : (OE E₁)ˣ) : OE E₁)) ∧
      ∀ g ∈ H, ‖(((χ g : (OE E₁)ˣ) : OE E₁) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ N := by
  have f0 : 0 < f * t := hf'.1
  have hpN : ‖(p : Qp p)‖ ^ (f * t * N) < 1 := pow_lt_one₀ (norm_nonneg _) norm_p_lt_one₃ (by positivity)
  have c1 : ‖c‖ = 1 := nrm_eq (hc.trans_lt hpN)
  obtain ⟨c₁, e₁, n₁⟩ := root_near c⁻¹ f0
  rw [IntegralUnitCharacter.nrm_inv c1] at n₁
  have hc₁ : ‖c₁ - 1‖ ≤ ‖(p : Qp p)‖ ^ N := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) f0.ne').1 ?_
    rw [← pow_mul, mul_comm N]; exact n₁.trans hc
  have hc₁' : ‖c₁ - 1‖ ≤ ‖(p : Qp p)‖ :=
    hc₁.trans ((pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one₃.le hN).trans_eq (pow_one _))
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ_[p]) (Algebra.IsIntegral.isIntegral c₁)
  have rep := isRep_unramifiedCharUnit hc₁' hH
  have unr := unramifiedCharUnit_unramified hc₁' H
  have cr := PadicHodge.crystalline_weight_zero_of_unramified p 1 H _ rep unr
  obtain ⟨A, hA⟩ := hL.ex 1 H _ f hf cr.1
  rw [m1_scal A] at hA
  have hU := hL.unr 1 H _ (f * t) g₀ hf' rep unr hg₀ hd
  rw [m1_scal (chL (unramifiedCharUnit hc₁') g₀).val, CharacterGroupOperations.charRep_val] at hU
  simp only [Matrix.diagonal_apply_eq] at hU
  rw [unramifiedCharUnit_val, unramifiedCharValue_frobenius hc₁' hd, e₁, inv_inv] at hU
  have ea : A 0 0 ^ t = c := NearTrivialCharacterContinuity.frobeniusMatrix_scalar_unique hL hH hf' (NearTrivialCharacterContinuity.frobeniusMatrix_scalar_pow hA t) hU
  have ch : CharacterGroupOperations.IsCrystallineCharacter₂ H f (unramifiedCharUnit hc₁') (A 0 0) 0 := ⟨cr.1, hA, fun δ => by simpa using NearTrivialCharacterContinuity.dbs_weight_zero_of_unramified cr.1 cr.2 δ⟩
  have near : ∀ g, ‖unramifiedCharValue c₁ g ^ t - 1‖ ≤ ‖unramifiedCharValue c₁ g - 1‖ := fun g => IntegralUnitCharacter.nrm_pow (norm_unramifiedCharValue hc₁' g).le t
  refine ⟨adjoinSingleField c₁, this, unramifiedCharUnit hc₁' ^ t, ea ▸ isCrystallineCharacter_pow_weight_zero hH ch t, ?_, fun g _ => ?_⟩
  · refine IntegralUnitCharacter.isContinuousRep_of_continuous_char H hH _ (Units.ext (Subtype.ext ?_)) (fun a _ b _ => Units.ext (Subtype.ext ?_)) fun k => ?_
    · rw [unramifiedCharUnit_pow_val, unramifiedCharValue_one hc₁', one_pow]; rfl
    · rw [Units.val_mul, Subalgebra.coe_mul, unramifiedCharUnit_pow_val, unramifiedCharUnit_pow_val, unramifiedCharUnit_pow_val, unramifiedCharValue_mul hc₁', mul_pow]
    · obtain ⟨U, hU, h⟩ := exists_open_norm_unramifiedCharValue_sub_one_le hc₁' k
      refine ⟨U, hU, fun g hg _ => ?_⟩
      rw [unramifiedCharUnit_pow_val, ← npQ]
      exact (near g).trans (h g hg)
  · rw [unramifiedCharUnit_pow_val]
    exact (near g).trans ((norm_unramifiedCharValue_sub_one_le hc₁' g).trans hc₁)

end
end UnramifiedPowerCharacter
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace FrobeniusSlopePoint
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem frob_near {u : Qp p} (hu : ‖u‖ ≤ 1) : ∃ n, 0 < n ∧ ‖u ^ p ^ n - u‖ < 1 := by
  obtain ⟨y, hy⟩ := untilt_surj (p := p) ⟨u, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩
  obtain ⟨r, ⟨n, n0, hn⟩, hr⟩ := exists_residue_rep_tiltNorm_sub_lt_one y
  refine ⟨n, n0, ?_⟩
  have h1 := (tiltNorm_sub_lt_one_iff_untilt _ _).1 hr
  have ey : ((y.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = (u : ℂ_[p]) := by rw [hy]
  have er : ((r.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) ^ p ^ n = ((r.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) := by
    conv_rhs => rw [← hn]
    rw [map_pow]; push_cast; rfl
  rw [ey] at h1
  have hb : ‖((r.untilt : PadicComplexIntegers₃ p) : ℂ_[p])‖ ≤ 1 := tiltNorm_le_one₃ _
  have ha : ‖(u : ℂ_[p])‖ ≤ 1 := by rwa [PadicComplex.norm_extends]
  have c1 := UnramifiedPowerFrobenius.norm_pow_sub_pow_lt_one₅ ha hb h1 (p ^ n)
  rw [er] at c1
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c1 (show ‖((r.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) - u‖ < 1 by
    rw [norm_sub_rev]; exact h1))
  rw [show (u : ℂ_[p]) ^ p ^ n - ((r.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) + (((r.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) - u) =
    (u : ℂ_[p]) ^ p ^ n - u by ring] at this
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow, ← PadicComplex.coe_eq]
  exact this

theorem unit_pow {u : Qp p} (hu : ‖u‖ = 1) : ∃ j, 0 < j ∧ ‖u ^ j - 1‖ < 1 := by
  obtain ⟨n, n0, h⟩ := frob_near hu.le
  have hp : 1 < p ^ n := Nat.one_lt_pow n0.ne' (Fact.out : p.Prime).one_lt
  refine ⟨p ^ n - 1, by omega, ?_⟩
  have e : u ^ p ^ n - u = u * (u ^ (p ^ n - 1) - 1) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.le]
  rwa [e, norm_mul, hu, one_mul] at h

def fixedFieldEmbedding (H : Subgroup (Γ p)) (δ : Γ p) : IntermediateField.fixedField H →ₐ[ℚ_[p]] Qp p :=
  δ.toAlgHom.comp (IntermediateField.fixedField H).val

theorem sameEmbedding_iff_fixedFieldEmbedding_eq (H : Subgroup (Γ p)) (δ δ' : Γ p) : Classicality.SameFixedFieldEmbedding H δ δ' ↔ fixedFieldEmbedding H δ = fixedFieldEmbedding H δ' :=
  ⟨fun h => AlgHom.ext fun x => h x.1 ((IntermediateField.mem_fixedField_iff _ _).1 x.2),
    fun h a ha => congrArg (fun φ => φ ⟨a, (IntermediateField.mem_fixedField_iff _ _).2 ha⟩) h⟩

theorem fixedFieldEmbedding_surjective (H : Subgroup (Γ p)) (τ : IntermediateField.fixedField H →ₐ[ℚ_[p]] Qp p) :
    ∃ γ : Γ p, fixedFieldEmbedding H γ = τ := by
  let γ : Γ p := AlgEquiv.ofBijective (τ.liftNormal (Qp p)) (AlgHom.normal_bijective _ _ _ _)
  exact ⟨γ, AlgHom.ext fun x => τ.liftNormal_commutes (Qp p) x⟩

theorem card_T {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {T : Finset (Γ p)}
    (rep : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ') :
    T.card = Module.finrank ℚ_[p] (IntermediateField.fixedField H) := by
  classical
  have := PadicHodge.fin_fixed H hH
  have inj : Set.InjOn (fixedFieldEmbedding H) T := fun a ha b hb e =>
    (rep a).unique ⟨ha, (sameEmbedding_iff_fixedFieldEmbedding_eq H a a).2 rfl⟩ ⟨hb, (sameEmbedding_iff_fixedFieldEmbedding_eq H a b).2 e⟩
  have surj : T.image (fixedFieldEmbedding H) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun τ => ?_
    obtain ⟨γ, rfl⟩ := fixedFieldEmbedding_surjective H τ
    obtain ⟨δ', ⟨hδ', hs⟩, -⟩ := rep γ
    exact Finset.mem_image.2 ⟨δ', hδ', ((sameEmbedding_iff_fixedFieldEmbedding_eq H γ δ').1 hs).symm⟩
  rw [← Finset.card_image_of_injOn inj, surj, Finset.card_univ]
  convert AlgHom.card ℚ_[p] (IntermediateField.fixedField H) (Qp p)

end
end FrobeniusSlopePoint
end PeriodModule

namespace PeriodModule
namespace FrobeniusSlopePoint
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fix_eq {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    (IntermediateField.fixedField H).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩

open scoped Classical in
theorem slope_pt (hS : EichlerShimuraIwahori.Slope1 p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    {ρ : LRep p 1} (hc : Crys H ρ) {x : Qp p} (hx : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) x)) (M : ℕ) (δ₀ : Γ p)
    (hd : ∀ δ, PhiModuleTheory.T.DBs ρ δ ![if (∀ a : Qp p, (∀ h ∈ H, h a = a) → δ a = δ₀ a) then (M : ℤ) else 0]) :
    ‖x‖ ^ Module.finrank ℚ_[p] (IntermediateField.fixedField H) = ‖(p : Qp p)‖ ^ (f * M) := by
  classical
  have := PadicHodge.fin_fixed H hH
  have hK := fix_eq hH
  have hc' := hc
  rw [← hK] at hf hc' hx
  have key := hS (IntermediateField.fixedField H) ρ f x
    (fun τ => if τ = fixedFieldEmbedding H δ₀ then (M : ℤ) else 0) hf hc' hx fun γ => ?_
  · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at key
    rw [key, ← Nat.cast_mul, zpow_natCast]
  · have hh := ((PhiModuleTheory.T.deRhamBasis_laws p).hb 1 ρ γ _ (hd γ)).has hc'.1
    have e : (∀ a : Qp p, (∀ h ∈ H, h a = a) → γ a = δ₀ a) ↔ γ.toAlgHom.comp (IntermediateField.fixedField H).val =
        fixedFieldEmbedding H δ₀ := sameEmbedding_iff_fixedFieldEmbedding_eq H γ δ₀
    convert hh using 1
    simp only [e]
    rfl

end
end FrobeniusSlopePoint
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace UnitValueMap
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev unitValue {E : PadicCoeffField p} (u : (OE E)ˣ) : Qp p := ((u : OE E) : Qp p)

theorem norm_uval_eq_one {E : PadicCoeffField p} (u : (OE E)ˣ) : ‖unitValue u‖ = 1 := by
  have h1 : ‖unitValue u‖ ≤ 1 := (u : OE E).2.2
  have h2 : ‖unitValue u⁻¹‖ ≤ 1 := ((u⁻¹ : (OE E)ˣ) : OE E).2.2
  have e : unitValue u * unitValue u⁻¹ = 1 := by
    simp only [unitValue]; rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  have e' := congrArg norm e
  rw [norm_mul, norm_one] at e'
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hlt h2
  linarith

theorem unitValue_mul {E : PadicCoeffField p} (u v : (OE E)ˣ) : unitValue (u * v) = unitValue u * unitValue v := rfl

theorem unitValue_pow {E : PadicCoeffField p} (u : (OE E)ˣ) (n : ℕ) : unitValue (u ^ n) = unitValue u ^ n := by
  simp only [unitValue, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]

theorem unitValue_zpow {E : PadicCoeffField p} (u : (OE E)ˣ) (n : ℤ) : unitValue (u ^ n) = unitValue u ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, unitValue_pow]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← unitValue_pow]; exact CharacterGroupOperations.coe_inv _

theorem integerRing_mono₂ {E₁ E₂ : PadicCoeffField p} (h : E₁ ≤ E₂) : OE E₁ ≤ OE E₂ := fun _ hx => ⟨h hx.1, hx.2⟩

def extendCharacterValues {E₁ E₂ : PadicCoeffField p} (h : E₁ ≤ E₂) (ψ : Γ p → (OE E₁)ˣ) (g : Γ p) : (OE E₂)ˣ :=
  Units.map (Subalgebra.inclusion (integerRing_mono₂ h)).toMonoidHom (ψ g)

theorem unitValue_extendCharacterValues {E₁ E₂ : PadicCoeffField p} (h : E₁ ≤ E₂) (ψ : Γ p → (OE E₁)ˣ) (g : Γ p) : unitValue (extendCharacterValues h ψ g) = unitValue (ψ g) := rfl

theorem charRep_extendCharacterValues {E₁ E₂ : PadicCoeffField p} (h : E₁ ≤ E₂) (ψ : Γ p → (OE E₁)ˣ) : chL (extendCharacterValues h ψ) = chL ψ := by
  funext g; refine Units.ext ?_
  rw [CharacterGroupOperations.charRep_val, CharacterGroupOperations.charRep_val]; rfl

theorem isCrystallineCharacter_extendCharacterValues {E₁ E₂ : PadicCoeffField p} (h : E₁ ≤ E₂) {ψ : Γ p → (OE E₁)ˣ} {H : Subgroup (Γ p)} {f : ℕ} {c : Qp p}
    {w : Γ p → ℤ} (hc : CharacterGroupOperations.IsCrystallineCharacter₂ H f ψ c w) : CharacterGroupOperations.IsCrystallineCharacter₂ H f (extendCharacterValues h ψ) c w := by
  unfold CharacterGroupOperations.IsCrystallineCharacter₂; rw [charRep_extendCharacterValues]; exact hc

section
variable {E : PadicCoeffField p} {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ}
  (hr : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ h : (OE E)ˣ) : OE E)))
include hr

theorem exists_open_norm_unitValue_sub_one_le (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, g ∈ H → ‖unitValue (ψ g) - 1‖ ≤ ‖(p : Qp p)‖ ^ k := by
  obtain ⟨U, hU, h⟩ := hr.cts k
  refine ⟨U, hU, fun g hg gH => ?_⟩
  have := (p_pow_dvd_integers_iff_norm_le E k _).1 (h g hg gH 0 0)
  simpa [Matrix.sub_apply, npQ] using this

theorem unitValue_char_mul {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) : unitValue (ψ (a * b)) = unitValue (ψ a) * unitValue (ψ b) := by
  have := congrFun (congrFun (hr.mul a ha b hb) 0) 0
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
  simp only [unitValue, this, Subalgebra.coe_mul]

theorem unitValue_char_one : unitValue (ψ 1) = 1 := by
  have := congrFun (congrFun hr.one 0) 0
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
  simp only [unitValue, this, OneMemClass.coe_one]

end

theorem isContinuousRep_of_norm_sub_one_le {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {φ : Γ p → (OE E)ˣ}
    (h1 : unitValue (φ 1) = 1) (hm : ∀ a ∈ H, ∀ b ∈ H, unitValue (φ (a * b)) = unitValue (φ a) * unitValue (φ b))
    (hc : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → ‖unitValue (φ g) - 1‖ ≤ ‖(p : Qp p)‖ ^ k) :
    Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((φ h : (OE E)ˣ) : OE E)) :=
  IntegralUnitCharacter.isContinuousRep_of_continuous_char H hH φ (Units.ext (Subtype.ext h1)) (fun a ha b hb => Units.ext (Subtype.ext (hm a ha b hb)))
    fun k => (hc k).imp fun U hU => ⟨hU.1, fun g hg gH => by rw [← npQ]; exact hU.2 g hg gH⟩

theorem residueDegree_of_frobenius {H : Subgroup (Γ p)} {g : Γ p} (hg : g ∈ H) {f : ℕ} (f0 : 0 < f) (hd : Deg g 0 f) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f :=
  ⟨f0, fun x hx hn => by
    have := hd x hn
    rwa [hx g hg, pow_zero, pow_one] at this⟩

end
end UnitValueMap
end PeriodModule

namespace PeriodModule
namespace UnitValueMap
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isCrystallineCharacter_pow {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} (hH : IsOpen (H : Set (Γ p))) {ψ : Γ p → (OE E)ˣ} {c : Qp p}
    {w : Γ p → ℤ} (h : CharacterGroupOperations.IsCrystallineCharacter₂ H f ψ c w) (m : ℕ) :
    CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ ^ m) (c ^ m) (fun δ => (m : ℤ) * w δ) := by
  induction m with
  | zero =>
    convert CharacterGroupOperations.isCrystallineCharacter_one (E := E) H f hH using 2 <;> simp
  | succ m ih =>
    convert CharacterGroupOperations.isCrystallineCharacter_mul ih h using 2
    all_goals first | exact pow_succ _ _ | (simp only [Pi.add_apply]; push_cast; ring)

theorem isCrystallineCharacter_zpow {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} (hH : IsOpen (H : Set (Γ p))) {ψ : Γ p → (OE E)ˣ} {c : Qp p}
    {w : Γ p → ℤ} (h : CharacterGroupOperations.IsCrystallineCharacter₂ H f ψ c w) (n : ℤ) :
    CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ ^ n) (c ^ n) (fun δ => n * w δ) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa only [zpow_natCast] using isCrystallineCharacter_pow hH h m
  · convert CharacterGroupOperations.isCrystallineCharacter_inv (isCrystallineCharacter_pow hH h m) using 2
    all_goals first | rw [zpow_neg, zpow_natCast] | simp

end
end UnitValueMap
end PeriodModule

namespace PeriodModule
namespace UnitValueMap
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots

def unitValueHom (E : PadicCoeffField p) : (OE E)ˣ →* Qp p := (Units.coeHom (Qp p)).comp (Units.map (OE E).val.toMonoidHom)

theorem unitValueHom_apply {E : PadicCoeffField p} (u : (OE E)ˣ) : unitValueHom E u = unitValue u := rfl

theorem uval_prod_zpow {E : PadicCoeffField p} {ι : Type} (s : Finset ι) (ψ : ι → Γ p → (OE E)ˣ) (n : ι → ℤ) (g : Γ p) :
    unitValue ((∏ i ∈ s, ψ i ^ n i) g) = ∏ i ∈ s, unitValue (ψ i g) ^ n i := by
  rw [Finset.prod_apply, ← unitValueHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unitValueHom_apply, Pi.pow_apply, unitValue_zpow]

section
variable {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
include hH

theorem isContinuousRep_char_one : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => (((1 : Γ p → (OE E)ˣ) h : (OE E)ˣ) : OE E)) :=
  isContinuousRep_of_norm_sub_one_le hH rfl (fun a _ b _ => by simp [unitValue]) fun k => ⟨⊤, isOpen_univ, fun g _ _ => by simp [unitValue]⟩

theorem isContinuousRep_char_mul {ψ₁ ψ₂ : Γ p → (OE E)ˣ}
    (h₁ : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ₁ h : (OE E)ˣ) : OE E)))
    (h₂ : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ₂ h : (OE E)ˣ) : OE E))) :
    Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => (((ψ₁ * ψ₂) h : (OE E)ˣ) : OE E)) := by
  refine isContinuousRep_of_norm_sub_one_le hH ?_ (fun a ha b hb => ?_) fun k => ?_
  · rw [Pi.mul_apply, unitValue_mul, unitValue_char_one h₁, unitValue_char_one h₂, one_mul]
  · simp only [Pi.mul_apply, unitValue_mul, unitValue_char_mul h₁ ha hb, unitValue_char_mul h₂ ha hb]; ring
  · obtain ⟨U₁, o₁, n₁⟩ := exists_open_norm_unitValue_sub_one_le h₁ (k + 1)
    obtain ⟨U₂, o₂, n₂⟩ := exists_open_norm_unitValue_sub_one_le h₂ (k + 1)
    refine ⟨U₁ ⊓ U₂, o₁.inter o₂, fun g hg gH => ?_⟩
    rw [Pi.mul_apply, unitValue_mul]
    refine (mul_near (n₁ g hg.1 gH) (n₂ g hg.2 gH) (pow_lt_one₀ (norm_nonneg _) norm_p_lt_one₃ k.succ_ne_zero)).trans ?_
    exact pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one₃.le k.le_succ

theorem isContinuousRep_char_zpow {ψ : Γ p → (OE E)ˣ} (h : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ h : (OE E)ˣ) : OE E)))
    (n : ℤ) : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => (((ψ ^ n) h : (OE E)ˣ) : OE E)) := by
  refine isContinuousRep_of_norm_sub_one_le hH ?_ (fun a ha b hb => ?_) fun k => ?_
  · rw [Pi.pow_apply, unitValue_zpow, unitValue_char_one h, one_zpow]
  · simp only [Pi.pow_apply, unitValue_zpow, unitValue_char_mul h ha hb, mul_zpow]
  · obtain ⟨U, o, n₁⟩ := exists_open_norm_unitValue_sub_one_le h (k + 1)
    refine ⟨U, o, fun g hg gH => ?_⟩
    rw [Pi.pow_apply, unitValue_zpow]
    exact (zpow_near ((n₁ g hg gH).trans_lt (pow_lt_one₀ (norm_nonneg _) norm_p_lt_one₃ k.succ_ne_zero)) n).trans
      ((n₁ g hg gH).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one₃.le k.le_succ))

theorem isContinuousRep_char_prod {ι : Type} (s : Finset ι) {ψ : ι → Γ p → (OE E)ˣ} (n : ι → ℤ)
    (h : ∀ i, Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ i h : (OE E)ˣ) : OE E))) :
    Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => (((∏ i ∈ s, ψ i ^ n i) h : (OE E)ˣ) : OE E)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isContinuousRep_char_one (E := E) hH
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isContinuousRep_char_mul hH (isContinuousRep_char_zpow hH (h i) (n i)) ih

theorem isContinuousRep_extendCharacterValues {E₂ : PadicCoeffField p} (hle : E ≤ E₂) {ψ : Γ p → (OE E)ˣ}
    (h : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ h : (OE E)ˣ) : OE E))) :
    Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((extendCharacterValues hle ψ h : (OE E₂)ˣ) : OE E₂)) :=
  isContinuousRep_of_norm_sub_one_le hH (by rw [unitValue_extendCharacterValues]; exact unitValue_char_one h) (fun a ha b hb => by simp only [unitValue_extendCharacterValues]; exact unitValue_char_mul h ha hb)
    fun k => (exists_open_norm_unitValue_sub_one_le h k).imp fun U hU => ⟨hU.1, fun g hg gH => by rw [unitValue_extendCharacterValues]; exact hU.2 g hg gH⟩

end
end
end UnitValueMap
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace CharacterLimitData
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots UnitValueMap

open scoped Classical in
theorem setup (hL : EichlerShimuraIwahori.Laws p) (hS : EichlerShimuraIwahori.Slope1 p) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p))
    (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) (hB : PeriodModule.Big H E) (hD : Classicality.EmbeddingRepresentatives H f T π) :
    ∃ (E₀ : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E₀) (M₀ J : ℕ) (ψ : Γ p → Γ p → (OE E₀)ˣ) (x : Γ p → Qp p),
      E ≤ E₀ ∧ 0 < M₀ ∧ 0 < J ∧
      (∀ δ, CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ δ) (x δ) (fun δ' => if Classicality.SameFixedFieldEmbedding H δ' δ then (M₀ : ℤ) else 0)) ∧
      (∀ δ, Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ δ h : (OE E₀)ˣ) : OE E₀))) ∧
      (∀ δ, ∀ h ∈ H, ‖unitValue (ψ δ h) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) ∧
      (∀ δ ∈ T, π δ ≠ 0 ∧ ‖(x δ / π δ ^ M₀) ^ J - 1‖ < 1) := by
  have hH := hD.op
  have hRD := hD.rd.1
  obtain ⟨E₀, M₀, hEE₀, fd₀, M₀pos, hψ⟩ := PeriodModule.crystallineCharOneEmbedding_of_deRhamLaws p (PhiModuleTheory.T.deRhamBasis_laws p) E H hH hB
  choose ψ hψ using hψ
  have hx : ∀ δ, ∃ x : Qp p, EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (ψ δ)) f (Matrix.scalar (Fin 1) x) := fun δ => by
    obtain ⟨A, hA⟩ := hL.ex 1 H _ f hRD (hψ δ).1
    exact ⟨A 0 0, UnramifiedPowerCharacter.m1_scal A ▸ hA⟩
  choose x hx using hx
  have hcard := FrobeniusSlopePoint.card_T hH hD.rep
  obtain ⟨δ₁, hδ₁, -⟩ := hD.rep 1
  have Tne : 0 < T.card := Finset.card_pos.2 ⟨δ₁, hδ₁.1⟩
  have nπ : ∀ δ ∈ T, 0 < ‖π δ‖ := fun δ hδ => by
    have h2 := hD.abs δ hδ
    by_contra h0
    have : ‖π δ‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, zero_pow Tne.ne'] at h2
    exact (pow_pos (PrincipalUnitRoots.norm_p_pos₃ (p := p)) f).ne' h2.symm
  have nx : ∀ δ ∈ T, ‖x δ‖ = ‖π δ‖ ^ M₀ := fun δ hδ => by
    have h1 := FrobeniusSlopePoint.slope_pt hS hH hRD (hψ δ).1 (hx δ) M₀ δ (hψ δ).2.2.2
    have h2 := hD.abs δ hδ
    rw [← hcard] at h1
    refine (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) Tne.ne').1 ?_
    rw [h1, pow_mul, ← h2]; ring
  have nu : ∀ δ ∈ T, ‖x δ / π δ ^ M₀‖ = 1 := fun δ hδ => by
    rw [norm_div, norm_pow, nx δ hδ, div_self (pow_pos (nπ δ hδ) _).ne']
  have hj : ∀ δ ∈ T, ∃ j, 0 < j ∧ ‖(x δ / π δ ^ M₀) ^ j - 1‖ < 1 := fun δ hδ => FrobeniusSlopePoint.unit_pow (nu δ hδ)
  choose! j hj0 hj using hj
  refine ⟨E₀, fd₀, M₀, ∏ δ ∈ T, j δ, ψ, x, hEE₀, M₀pos, Finset.prod_pos hj0,
    fun δ => ⟨(hψ δ).1, hx δ, (hψ δ).2.2.2⟩, fun δ => (hψ δ).2.1, fun δ h hh => ?_, fun δ hδ => ⟨?_, ?_⟩⟩
  · have := (p_pow_dvd_integers_iff_norm_le E₀ 2 _).1 ((hψ δ).2.2.1 h hh)
    simpa [npQ] using this
  · exact norm_pos_iff.1 (nπ δ hδ)
  · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem j hδ
    rw [hm, pow_mul]
    exact (IntegralUnitCharacter.nrm_pow (by rw [norm_pow, nu δ hδ, one_pow]) m).trans_lt (hj δ hδ)

end
end CharacterLimitData
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace CharacterLimitStep
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots UnitValueMap

theorem zpow_natCast_mul_mul (a : Qp p) (m₁ m₂ : ℕ) (z : ℤ) : a ^ (((m₁ * m₂ : ℕ) : ℤ) * z) = ((a ^ m₁) ^ m₂) ^ z := by
  rw [← pow_mul, zpow_mul, zpow_natCast]

theorem norm_pow_pow_zpow_sub_one_le {a : Qp p} (ha : ‖a - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) (J k : ℕ) (z : ℤ) :
    ‖((a ^ J) ^ p ^ k) ^ z - 1‖ ≤ ‖(p : Qp p)‖ ^ k := by
  have h1 : ‖a - 1‖ ≤ ‖(p : Qp p)‖ :=
    ha.trans (pow_le_of_le_one (norm_nonneg _) norm_p_lt_one₃.le two_ne_zero)
  have h2 : ‖a ^ J - 1‖ ≤ ‖(p : Qp p)‖ := (IntegralUnitCharacter.nrm_pow (nrm_le (h1.trans norm_p_lt_one₃.le)) J).trans h1
  have h3 : ‖(a ^ J) ^ p ^ k - 1‖ ≤ ‖(p : Qp p)‖ ^ k :=
    (norm_pow_p_pow_sub_one_le_of_le_norm_p h2 k).trans (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (h2.trans norm_p_lt_one₃.le))
  have h4 : ‖(a ^ J) ^ p ^ k - 1‖ < 1 :=
    ((norm_pow_p_pow_sub_one_le_of_le_norm_p h2 k).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm_p_lt_one₃.le))).trans_lt
      (h2.trans_lt norm_p_lt_one₃)
  exact (zpow_near h4 z).trans h3

end
end CharacterLimitStep
end PeriodModule

namespace PeriodModule
namespace CharacterLimitStep
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots UnitValueMap

open scoped Classical in
theorem step (hL : EichlerShimuraIwahori.Laws p) {E E₀ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₀] {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) {f t : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p}
    (rep : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ') (hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hRD' : EichlerShimuraIwahori.ResidueFieldDegreeDivides H (f * t)) {g₀ : Γ p}
    (hg₀ : g₀ ∈ H) (hd : Deg g₀ 0 (f * t)) {M₀ J : ℕ} {ψ : Γ p → Γ p → (OE E₀)ˣ} {x : Γ p → Qp p}
    (hEE₀ : E ≤ E₀) (chr : ∀ δ, CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ δ) (x δ) (fun δ' => if Classicality.SameFixedFieldEmbedding H δ' δ then (M₀ : ℤ) else 0))
    (rpψ : ∀ δ, Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ δ h : (OE E₀)ˣ) : OE E₀)))
    (nψ : ∀ δ, ∀ h ∈ H, ‖unitValue (ψ δ h) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) (πne : ∀ δ ∈ T, π δ ≠ 0)
    {η : Γ p → (OE E)ˣ} {A : Qp p} {e s : Γ p → ℤ} {N k : ℕ} (hC : Classicality.IsCrystallineCharacter H f η A e)
    (hs : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → s δ = s δ') (hk : f * t * (N + 1) ≤ k)
    (hv : ∀ δ ∈ T, ‖((x δ / π δ ^ M₀) ^ J) ^ p ^ k - 1‖ ≤ ‖(p : Qp p)‖ ^ (f * t * (N + 1)))
    {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖ ^ (f * t * (N + 1))) :
    ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (η' : Γ p → (OE E')ˣ), E ≤ E' ∧
      Classicality.IsCrystallineCharacter H f η' (A * c * ∏ δ ∈ T, π δ ^ ((M₀ * J * p ^ k : ℕ) * s δ))
        (fun δ => e δ + (M₀ * J : ℕ) * p ^ k * s δ) ∧
      ∀ h ∈ H, ‖(((η' h : (OE E')ˣ) : OE E') : Qp p) - (((η h : (OE E)ˣ) : OE E) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ N := by
  have ft0 : 0 < f * t := hRD'.1
  set r := ‖(p : Qp p)‖ ^ (f * t * (N + 1)) with hr_def
  have r0 : 0 ≤ r := pow_nonneg (norm_nonneg _) _
  have r1 : r < 1 := pow_lt_one₀ (norm_nonneg _) norm_p_lt_one₃ (by positivity)
  set n : Γ p → ℤ := fun δ => ((J * p ^ k : ℕ) : ℤ) * s δ with hn
  set u : Γ p → Qp p := fun δ => x δ / π δ ^ M₀ with hu
  set V := ∏ δ ∈ T, u δ ^ n δ with hV
  have nV : ‖V - 1‖ ≤ r := prod_near T _ (fun δ hδ => by
    simp only [hn, zpow_natCast_mul_mul]
    exact (zpow_near ((hv δ hδ).trans_lt r1) _).trans (hv δ hδ)) r0 r1
  have V1 : ‖V‖ = 1 := nrm_eq (nV.trans_lt r1)
  have V0 : V ≠ 0 := norm_ne_zero_iff.1 (by rw [V1]; exact one_ne_zero)
  have hc' : ‖c * V⁻¹ - 1‖ ≤ ‖(p : Qp p)‖ ^ (f * t * (N + 1)) :=
    mul_near hc (by rw [IntegralUnitCharacter.nrm_inv V1]; exact nV) r1
  obtain ⟨E₁, fd₁, χ, hχ, rpχ, nχ⟩ := UnramifiedPowerCharacter.unr_chr hL hH hRD hRD' hg₀ hd (N := N + 1) (by omega) hc'
  have hΨ := CharacterGroupOperations.isCrystallineCharacter_prod H f hH (fun δ => ψ δ ^ n δ) (fun δ => x δ ^ n δ)
    (fun δ δ' => n δ * (if Classicality.SameFixedFieldEmbedding H δ' δ then (M₀ : ℤ) else 0)) (fun δ => isCrystallineCharacter_zpow hH (chr δ) (n δ)) T
  beta_reduce at hΨ
  have fdE : FiniteDimensional ℚ_[p] (E₀ ⊔ E₁ : PadicCoeffField p) := inferInstance
  have h₀ : E₀ ≤ E₀ ⊔ E₁ := le_sup_left
  have h₁ : E₁ ≤ E₀ ⊔ E₁ := le_sup_right
  have hE : E ≤ E₀ ⊔ E₁ := hEE₀.trans h₀
  have chη : CharacterGroupOperations.IsCrystallineCharacter₂ H f η A e := ⟨hC.2.1, hC.2.2.1, hC.2.2.2⟩
  have tot := CharacterGroupOperations.isCrystallineCharacter_mul (CharacterGroupOperations.isCrystallineCharacter_mul (isCrystallineCharacter_extendCharacterValues hE chη) (isCrystallineCharacter_extendCharacterValues h₀ hΨ)) (isCrystallineCharacter_extendCharacterValues h₁ hχ)
  have ex : ∀ δ ∈ T, x δ ^ n δ = u δ ^ n δ * π δ ^ (((M₀ * J * p ^ k : ℕ) : ℤ) * s δ) := fun δ hδ => by
    have : x δ = u δ * π δ ^ M₀ := (div_mul_cancel₀ _ (pow_ne_zero _ (πne δ hδ))).symm
    rw [this, mul_zpow, ← zpow_natCast (π δ) M₀, ← zpow_mul]
    congr 2; simp only [hn]; push_cast; ring
  have ev : A * (∏ δ ∈ T, x δ ^ n δ) * (c * V⁻¹) =
      A * c * ∏ δ ∈ T, π δ ^ (((M₀ * J * p ^ k : ℕ) : ℤ) * s δ) := by
    rw [Finset.prod_congr rfl ex, Finset.prod_mul_distrib, ← hV]
    have : V * V⁻¹ = 1 := mul_inv_cancel₀ V0
    linear_combination (A * c * ∏ δ ∈ T, π δ ^ (((M₀ * J * p ^ k : ℕ) : ℤ) * s δ)) * this
  have wt : (e + (∑ δ ∈ T, fun δ' => n δ * (if Classicality.SameFixedFieldEmbedding H δ' δ then (M₀ : ℤ) else 0)) + 0) =
      fun δ => e δ + (M₀ * J : ℕ) * p ^ k * s δ := by
    funext δ'
    obtain ⟨r', ⟨hr', hsr⟩, huq⟩ := rep δ'
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, add_zero, Finset.sum_apply,
      Finset.sum_eq_single_of_mem r' hr' (fun b hb hne => by rw [if_neg (fun h => hne (huq b ⟨hb, h⟩)), mul_zero]),
      if_pos hsr, hs δ' r' hsr]
    simp only [hn]; push_cast; ring
  rw [ev, wt] at tot
  refine ⟨E₀ ⊔ E₁, fdE, extendCharacterValues hE η * extendCharacterValues h₀ (∏ δ ∈ T, ψ δ ^ n δ) * extendCharacterValues h₁ χ, hE,
    ⟨isContinuousRep_char_mul hH (isContinuousRep_char_mul hH (isContinuousRep_extendCharacterValues hH hE hC.1) (isContinuousRep_extendCharacterValues hH h₀ (isContinuousRep_char_prod hH T n rpψ))) (isContinuousRep_extendCharacterValues hH h₁ rpχ),
      tot.1, tot.2.1, tot.2.2⟩, fun h hh => ?_⟩
  have e1 : unitValue ((extendCharacterValues hE η * extendCharacterValues h₀ (∏ δ ∈ T, ψ δ ^ n δ) * extendCharacterValues h₁ χ) h) =
      unitValue (η h) * (unitValue ((∏ δ ∈ T, ψ δ ^ n δ) h) * unitValue (χ h)) := by
    change unitValue (extendCharacterValues hE η h * extendCharacterValues h₀ _ h * extendCharacterValues h₁ χ h) = _
    rw [unitValue_mul, unitValue_mul, unitValue_extendCharacterValues, unitValue_extendCharacterValues, unitValue_extendCharacterValues, mul_assoc]
  change ‖unitValue ((extendCharacterValues hE η * extendCharacterValues h₀ (∏ δ ∈ T, ψ δ ^ n δ) * extendCharacterValues h₁ χ) h) - unitValue (η h)‖ ≤ _
  rw [e1, uval_prod_zpow]
  rw [show ∀ a b : Qp p, a * b - a = a * (b - 1) from fun a b => by ring, norm_mul, norm_uval_eq_one, one_mul]
  have r'1 : ‖(p : Qp p)‖ ^ (N + 1) < 1 := pow_lt_one₀ (norm_nonneg _) norm_p_lt_one₃ N.succ_ne_zero
  have kN : N + 1 ≤ k := le_trans (Nat.le_mul_of_pos_left _ ft0) hk
  have bΨ : ‖∏ δ ∈ T, unitValue (ψ δ h) ^ n δ - 1‖ ≤ ‖(p : Qp p)‖ ^ (N + 1) :=
    prod_near T _ (fun δ _ => by
      simp only [hn, zpow_natCast_mul_mul]
      exact (norm_pow_pow_zpow_sub_one_le (nψ δ h hh) J k (s δ)).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one₃.le kN))
      (pow_nonneg (norm_nonneg _) _) r'1
  exact (mul_near bΨ (nχ h hh) r'1).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one₃.le N.le_succ)

end
end CharacterLimitStep
end PeriodModule

namespace PeriodModule

theorem etaLim (p : ℕ) [Fact p.Prime] (hL : EichlerShimuraIwahori.Laws p) (hS : EichlerShimuraIwahori.Slope1 p) : Classicality.T.EtaLim p := by
  intro E _ H f T π hB hD
  have hH := hD.op
  have hRD := hD.rd.1
  obtain ⟨E₀, fd₀, M₀, J, ψ, x, hEE₀, M₀pos, J0, chr, rpψ, nψ, hT⟩ := CharacterLimitData.setup hL hS E H f T π hB hD
  obtain ⟨g₀, hg₀, f', f'0, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hH
  have hRD' := UnitValueMap.residueDegree_of_frobenius hg₀ f'0 hd
  obtain ⟨t, rfl⟩ := hD.rd.2 f' hRD'
  refine ⟨M₀ * J, Nat.mul_pos M₀pos J0, fun η A e s N hC hs => ?_⟩
  have hk : ∀ δ ∈ T, ∃ k₀, ∀ k ≥ k₀,
      ‖((x δ / π δ ^ M₀) ^ J) ^ p ^ k - 1‖ ≤ ‖(p : Qp p)‖ ^ (f * t * (N + 1)) :=
    fun δ hδ => PrincipalUnitRoots.eventually_norm_pow_p_pow_sub_one_le (hT δ hδ).2 _
  choose! kk hkk using hk
  refine ⟨max (f * t * (N + 1)) (T.sup kk), fun k hk c hc => ?_⟩
  have hc' : ‖c - 1‖ ≤ ‖(p : Qp p)‖ ^ (f * t * (N + 1)) :=
    hc.trans (pow_le_pow_of_le_one (norm_nonneg _) PrincipalUnitRoots.norm_p_lt_one₃.le (le_max_left _ _))
  obtain ⟨E', fd', η', hE, hcr, hn⟩ := CharacterLimitStep.step hL hH hD.rep hRD hRD' hg₀ hd hEE₀ chr rpψ nψ
    (fun δ hδ => (hT δ hδ).1) hC hs ((le_max_left _ _).trans hk)
    (fun δ hδ => hkk δ hδ k ((Finset.le_sup hδ).trans ((le_max_right _ _).trans hk))) hc'
  exact ⟨E', fd', η', hE, hcr, hn⟩

end PeriodModule
end
