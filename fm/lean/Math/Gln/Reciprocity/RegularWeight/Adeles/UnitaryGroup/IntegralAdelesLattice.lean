import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ForgetLevel
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace IntegralAdeleLattice
variable (F) in
def locInt (p : Pl F) : Subring (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := (p.adicCompletionIntegers F).toSubring.comap (AutomorphicRepresentationsGL.ev p)
variable (F) in
def intAd : Subring (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⨅ p, locInt F p
theorem mem_locInt {p : Pl F} {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} : x ∈ locInt F p ↔ ‖AutomorphicRepresentationsGL.ev p x‖ ≤ 1 := SymplecticTransfer.mem_int_iff _
theorem mem_intAd {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} : x ∈ intAd F ↔ ∀ p, ‖AutomorphicRepresentationsGL.ev p x‖ ≤ 1 := by
  simp only [intAd, Subring.mem_iInf, mem_locInt]
theorem mem_intAd' {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} : x ∈ intAd F ↔ ∀ p, Valued.v (x p) ≤ 1 := by
  simp only [intAd, Subring.mem_iInf]; rfl
theorem norm_nat_le (p : Pl F) (a : ℕ) : ‖(a : Fv F p)‖ ≤ 1 := by
  have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := p) (a : 𝓞 F)
  simpa using this
theorem ev_nat (p : Pl F) (a : ℕ) : AutomorphicRepresentationsGL.ev p (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = (a : Fv F p) := map_natCast _ _
theorem nat_mem (a : ℕ) : (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ intAd F := natCast_mem _ a
theorem star_norm (p : Pl F) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ‖AutomorphicRepresentationsGL.ev (UnitaryLift.cP p) (star x)‖ = ‖AutomorphicRepresentationsGL.ev p x‖ := by
  have hv : Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP p) (star x)) = Valued.v (AutomorphicRepresentationsGL.ev p x) := (UnitaryLift.cA F).val x p
  by_cases hx : AutomorphicRepresentationsGL.ev p x = 0
  · rw [hx, map_zero] at hv
    rw [hx, norm_zero, (Valuation.zero_iff Valued.v).1 hv, norm_zero]
  · have e := (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 hx)).symm
    rw [SymplecticTransfer.norm_of_val p e, SymplecticTransfer.norm_of_val (UnitaryLift.cP p) (hv.trans e), UnitaryConverseTheorem.qv_conjPlace₂]
theorem star_mem {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : x ∈ intAd F) : star x ∈ intAd F := by
  rw [mem_intAd] at *
  intro u
  obtain ⟨w, rfl⟩ : ∃ w, u = UnitaryLift.cP w := ⟨UnitaryLift.cP u, (AutomorphyLiftingStatement.cPl_cPl u).symm⟩
  rw [star_norm]; exact h w
theorem exists_small (T : Finset (Pl F)) (r : Pl F → ℝ) (hr : ∀ p, 0 < r p) :
    ∃ a : ℕ, 0 < a ∧ ∀ p ∈ T, ‖(a : Fv F p)‖ ≤ r p := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert v T hv ih =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨b, hb0, hb, hb1⟩ : ∃ b : ℕ, 0 < b ∧ ‖(b : Fv F v)‖ ≤ r v ∧ True := by
      have hm : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem _
      have h1 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) _).2 hm
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1
      obtain ⟨k, hk⟩ := (h2.eventually (ge_mem_nhds (hr v))).exists
      refine ⟨Ideal.absNorm v.asIdeal ^ k, pow_pos (Nat.pos_of_ne_zero ?_) _, ?_, trivial⟩
      · exact (Ideal.absNorm_eq_zero_iff.not.2 (v.ne_bot))
      · simpa using hk
    refine ⟨a * b, mul_pos ha hb0, fun p hp => ?_⟩
    push_cast
    rw [norm_mul]
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le _ _)).trans hb
    · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_nat_le _ _)).trans (h p hp)
theorem exists_clear {C : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (hC : IsCompact C) :
    ∃ a : ℕ, 0 < a ∧ ∀ x ∈ C, (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x ∈ intAd F := by
  classical
  obtain ⟨T, hT⟩ := AutomorphicRepresentationsGL.exists_subset_integralOutside_of_isCompact hC
  have hb : ∀ p : Pl F, ∃ R : ℝ, 0 < R ∧ ∀ x ∈ C, ‖AutomorphicRepresentationsGL.ev p x‖ ≤ R := fun p => by
    obtain ⟨R, hR⟩ := (hC.image (AutomorphicRepresentationsGL.ev_cont p)).isBounded.exists_norm_le
    exact ⟨max R 1, by positivity, fun x hx => (hR _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  choose R hR0 hR using hb
  obtain ⟨a, ha, h⟩ := exists_small T (fun p => (R p)⁻¹) fun p => inv_pos.2 (hR0 p)
  refine ⟨a, ha, fun x hx => mem_intAd.2 fun p => ?_⟩
  rw [map_mul, norm_mul, ev_nat]
  by_cases hp : p ∈ T
  · calc _ ≤ (R p)⁻¹ * R p := mul_le_mul (h p hp) (hR p x hx) (norm_nonneg _) (inv_pos.2 (hR0 p)).le
      _ = 1 := inv_mul_cancel₀ (hR0 p).ne'
  · exact mul_le_one₀ (norm_nat_le _ _) (norm_nonneg _) (hT hx p hp)
theorem mulVec_mem {ι : Type} [Fintype ι] {A : Type} [CommRing A] (R : Subring A) {M : Matrix ι ι A} {v : ι → A}
    (hM : ∀ i j, M i j ∈ R) (hv : ∀ i, v i ∈ R) (i : ι) : (M *ᵥ v) i ∈ R :=
  Subring.sum_mem _ fun j _ => R.mul_mem (hM i j) (hv j)
theorem mul_mem' {ι : Type} [Fintype ι] {A : Type} [CommRing A] (R : Subring A) {M N : Matrix ι ι A}
    (hM : ∀ i j, M i j ∈ R) (hN : ∀ i j, N i j ∈ R) (i j : ι) : (M * N) i j ∈ R :=
  Subring.sum_mem _ fun l _ => R.mul_mem (hM i l) (hN l j)
theorem splitHermitianForm_apply_mem_subring {A : Type} [CommRing A] (R : Subring A) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) : UnitaryLift.EvenFormMatrix Rank.r A i j ∈ R := by
  rcases i with i | i <;> rcases j with j | j <;> simp only [UnitaryLift.EvenFormMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, one_apply]
  all_goals (try split_ifs)
  all_goals first | exact R.one_mem | exact R.zero_mem
abbrev AdVec (F : Type) [Field F] [NumberField F] : Type := UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F
def inLat (c : UnitaryPELSetting F) (v : AdVec F) : Prop := c.eV.symm v ∈ c.D.Λ
def inStd (v : AdVec F) : Prop := ∀ i, v i ∈ intAd F
theorem lattice_cmp (c : UnitaryPELSetting F) : ∃ a : ℕ, 0 < a ∧ (∀ v, inLat c v → inStd (a • v)) ∧ ∀ b, inStd b → inLat c (a • b) := by
  have hC : IsCompact ((⋃ i, (fun v : AdVec F => v i) '' (c.eV '' (c.D.Λ : Set c.D.V))) ∪ {algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ}) :=
    (isCompact_iUnion fun i => c.Λ_cpt.image (continuous_apply i)).union isCompact_singleton
  obtain ⟨a, ha, h⟩ := exists_clear hC
  have hL : ∀ y ∈ c.D.Λ, ∀ i, (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * c.eV y i ∈ intAd F := fun y hy i =>
    h _ (.inl (Set.mem_iUnion.2 ⟨i, _, ⟨y, hy, rfl⟩, rfl⟩))
  have hξ : (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ ∈ intAd F := h _ (.inr rfl)
  refine ⟨a * a, mul_pos ha ha, fun v hv i => ?_, fun b hb => ?_⟩
  · have e := hL _ hv i
    rw [c.eV.apply_symm_apply] at e
    have e' : ((a * a) • v) i = (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * v i) := by
      simp [nsmul_eq_mul, mul_assoc]
    rw [e']
    exact (intAd F).mul_mem (nat_mem a) e
  · refine (c.D.perf _).2 fun y' hy' => ?_
    rw [c.ψ_eq, c.eV.apply_symm_apply]
    refine c.χ_int _ fun p => ?_
    refine mem_intAd'.1 ?_ p
    have e1 : star ((a * a) • b) = ((a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * a) • star b := by
      funext i; simp [nsmul_eq_mul, Pi.star_apply]
    have e2 : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ * (star ((a * a) • b) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ c.eV y')) =
        ((a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ) *
          (star b ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ ((a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • c.eV y'))) := by
      rw [e1, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [e2]
    refine (intAd F).mul_mem hξ (Subring.sum_mem _ fun i _ => (intAd F).mul_mem (star_mem (hb i)) ?_)
    exact mulVec_mem _ (splitHermitianForm_apply_mem_subring _) (fun i => hL y' hy' i) i
end IntegralAdeleLattice
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace LevelSubgroupConjugation
open AdelicSimilitudeCharacter IntegralAdeleLattice
section dat
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k}
variable (D) in
def principalLevelMaxThree (n : ℕ) : IwahoriModel.SG.Lev D := ⟨max n 3, 4, 0, 1, Fin.elim0, le_max_right _ _, le_rfl, one_pos, fun s => s.elim0⟩
theorem nsmul_cancel {n : ℕ} (hn : 0 < n) {x y : D.V} (h : n • x = n • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ n] at h
  exact smul_right_injective D.V (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0) h
def difOf (δ : D.G) : D.V →+ D.V := DistribSMul.toAddMonoidHom D.V δ - AddMonoidHom.id D.V
theorem dif_apply (δ : D.G) (y : D.V) : difOf δ y = δ • y - y := rfl
theorem mem_levelGroup_iff_stabilises_and_congr (i : IwahoriModel.SG.Lev D) (hr : i.r = 0) (hn : 0 < i.n) (δ : D.G) : δ ∈ i.K ↔
    (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ ∀ y ∈ D.Λ, ∃ z ∈ D.Λ, δ • y - y = i.n • z := by
  have hn0 : (i.n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : ∀ j, i.n • ((i.n : ℚ)⁻¹ • D.e j) = D.e j := fun j => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ⟨h1, fun y hy => ?_⟩
    obtain ⟨cc, z, hz, rfl⟩ := D.e_span i.n y hn hy
    refine ⟨∑ j, cc j • difOf δ ((i.n : ℚ)⁻¹ • D.e j) + difOf δ z,
      add_mem (sum_mem fun j _ => zsmul_mem (h2 j) _) (sub_mem ((h1 z).2 hz) hz), ?_⟩
    rw [← dif_apply, map_add, map_sum, map_nsmul, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [map_zsmul, ← ht j, map_nsmul]
    rw [smul_comm]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j => ?_, fun s => (Fin.cast hr s).elim0⟩
    obtain ⟨z, hz, e⟩ := h2 _ (D.e_mem j)
    have : difOf δ ((i.n : ℚ)⁻¹ • D.e j) = z := nsmul_cancel hn (by
      rw [← map_nsmul, ht, dif_apply, e])
    rw [← dif_apply, this]; exact hz
theorem conj_cond (n : ℕ) (κ δ : D.G) (hκ : ∀ y, κ • y ∈ D.Λ ↔ y ∈ D.Λ)
    (hδ : (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ ∀ y ∈ D.Λ, ∃ z ∈ D.Λ, δ • y - y = n • z) :
    (∀ y, (κ * δ * κ⁻¹) • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ ∀ y ∈ D.Λ, ∃ z ∈ D.Λ, (κ * δ * κ⁻¹) • y - y = n • z := by
  have hi : ∀ y, κ⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by rw [← hκ (κ⁻¹ • y), smul_inv_smul]
  refine ⟨fun y => by rw [mul_smul, mul_smul, hκ, hδ.1, hi], fun y hy => ?_⟩
  obtain ⟨z, hz, e⟩ := hδ.2 _ ((hi y).2 hy)
  refine ⟨κ • z, (hκ z).2 hz, ?_⟩
  have e2 : κ • (n • z) = n • κ • z := map_nsmul (DistribSMul.toAddMonoidHom D.V κ) n z
  rw [← e2, ← e, smul_sub, smul_inv_smul, mul_smul, mul_smul]
end dat
theorem inLat_add {c : UnitaryPELSetting F} {v v' : AdVec F} (h : inLat c v) (h' : inLat c v') : inLat c (v + v') := by
  unfold inLat at *; rw [map_add]; exact add_mem h h'
theorem inLat_nsmul {c : UnitaryPELSetting F} {v : AdVec F} (n : ℕ) (h : inLat c v) : inLat c (n • v) := by
  unfold inLat at *; rw [map_nsmul]; exact nsmul_mem h n
def StabilisesLattice (c : UnitaryPELSetting F) (g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : Prop := ∀ v, inLat c (g *ᵥ v) ↔ inLat c v
def IsOneModOnLattice (c : UnitaryPELSetting F) (n : ℕ) (g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : Prop :=
  ∀ v, inLat c v → ∃ z, inLat c z ∧ g *ᵥ v - v = n • z
theorem act_symm (c : UnitaryPELSetting F) (x : GUa F) (v : AdVec F) :
    c.eV.symm (x.1.val *ᵥ v) = c.eG.symm x • c.eV.symm v := by
  rw [AddEquiv.symm_apply_eq, c.groupEquiv_smul]; simp
theorem Kof_iff (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (hr : i.r = 0) (hn : 0 < i.n) (x : GUa F) :
    x ∈ kLevel c i ↔ StabilisesLattice c x.1.val ∧ IsOneModOnLattice c i.n x.1.val := by
  have e : x ∈ kLevel c i ↔ c.eG.symm x ∈ i.K := by
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      have : c.eG.symm (c.eG.toMonoidHom δ) = δ := c.eG.symm_apply_apply δ
      rw [this]; exact hδ
    · intro h
      exact ⟨_, h, c.eG.apply_symm_apply x⟩
  rw [e, mem_levelGroup_iff_stabilises_and_congr i hr hn]
  refine and_congr ⟨fun h v => ?_, fun h y => ?_⟩ ⟨fun h v hv => ?_, fun h y hy => ?_⟩
  · unfold inLat; rw [act_symm]; exact h _
  · have := h (c.eV y)
    unfold inLat at this
    rwa [act_symm, c.eV.symm_apply_apply] at this
  · obtain ⟨z, hz, e⟩ := h _ hv
    refine ⟨c.eV z, by unfold inLat; simpa using hz, ?_⟩
    rw [← map_nsmul, ← e, map_sub, ← act_symm, c.eV.apply_symm_apply, c.eV.apply_symm_apply]
  · obtain ⟨z, hz, e⟩ := h (c.eV y) (by unfold inLat; simpa using hy)
    refine ⟨c.eV.symm z, hz, ?_⟩
    have := congrArg c.eV.symm e
    rwa [map_sub, act_symm, c.eV.symm_apply_apply, map_nsmul] at this
theorem Stb_of {c : UnitaryPELSetting F} {n : ℕ} {g g' : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (h : IsOneModOnLattice c n g) (h' : IsOneModOnLattice c n g')
    (e : g' * g = 1) : StabilisesLattice c g := by
  have key : ∀ {g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}, IsOneModOnLattice c n g → ∀ v, inLat c v → inLat c (g *ᵥ v) := fun {g} h v hv => by
    obtain ⟨z, hz, e⟩ := h v hv
    rw [sub_eq_iff_eq_add.1 e]
    exact inLat_add (inLat_nsmul n hz) hv
  refine fun v => ⟨fun hv => ?_, key h v⟩
  have := key h' _ hv
  rwa [mulVec_mulVec, e, one_mulVec] at this
theorem nat_unit {a : ℕ} (ha : 0 < a) : IsUnit (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  have : IsUnit (a : F) := (isUnit_iff_ne_zero.2 (by exact_mod_cast ha.ne'))
  simpa using this.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
theorem isOneModOnLattice_of_eq_one_add_smul {c : UnitaryPELSetting F} {a n : ℕ} (hB : ∀ v, inLat c v → inStd (a • v)) (hL : ∀ b, inStd b → inLat c (a • b))
    {g M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (hM : ∀ i j, M i j ∈ intAd F) (hg : g = 1 + (a * a * n) • M) : IsOneModOnLattice c n g := by
  intro v hv
  refine ⟨a • (M *ᵥ (a • v)), hL _ (fun i => mulVec_mem _ hM (hB v hv) i), ?_⟩
  rw [hg, add_mulVec, one_mulVec, add_sub_cancel_left, smul_mulVec, mulVec_smul, smul_smul, smul_smul]
  congr 1; ring
theorem exists_eq_one_add_smul_of_isOneModOnLattice {c : UnitaryPELSetting F} {a N : ℕ} (ha : 0 < a) (hB : ∀ v, inLat c v → inStd (a • v)) (hL : ∀ b, inStd b → inLat c (a • b))
    {g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (h : IsOneModOnLattice c (a * a * N) g) :
    ∃ M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F), (∀ i j, M i j ∈ intAd F) ∧ g = 1 + N • M := by
  classical
  have hb : ∀ j : UnitaryLift.EvenUnitaryIndex Rank.r, inStd (Pi.single j 1 : AdVec F) := fun j i => by
    by_cases e : i = j
    · subst e; simpa using (intAd F).one_mem
    · simpa [Pi.single_apply, e] using (intAd F).zero_mem
  choose z hz e using fun j => h _ (hL _ (hb j))
  refine ⟨Matrix.of fun i j => (a • z j) i, fun i j => hB _ (hz j) i, ?_⟩
  refine Matrix.ext fun i j => ?_
  have t1 : (g *ᵥ (a • (Pi.single j 1 : AdVec F))) i = a * g i j := by
    rw [mulVec_smul, Pi.smul_apply, mulVec_single_one, nsmul_eq_mul]; rfl
  have t2 : (a • (Pi.single j 1 : AdVec F)) i = a * (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j := by
    rw [Pi.smul_apply, nsmul_eq_mul, one_apply, Pi.single_apply]
  have e1 := congrFun (e j) i
  rw [Pi.sub_apply, t1, t2, Pi.smul_apply, nsmul_eq_mul] at e1
  apply (nat_unit ha).mul_left_cancel
  have e3 : (1 + N • (Matrix.of fun i j => (a • z j) i : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) i j =
      (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j + (N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * z j i) := by
    rw [Matrix.add_apply, Matrix.smul_apply, of_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  rw [e3]
  push_cast at e1
  linear_combination e1
theorem stabilisesLattice_iff (c : UnitaryPELSetting F) (x : GUa F) : StabilisesLattice c x.1.val ↔ ∀ y, c.eG.symm x • y ∈ c.D.Λ ↔ y ∈ c.D.Λ := by
  refine ⟨fun h y => ?_, fun h v => ?_⟩
  · have := h (c.eV y)
    unfold inLat at this
    rwa [act_symm, c.eV.symm_apply_apply] at this
  · unfold inLat; rw [act_symm]; exact h _
theorem Kof_mem (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (x : GUa F) : x ∈ kLevel c i ↔ c.eG.symm x ∈ i.K := by
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    have : c.eG.symm (c.eG.toMonoidHom δ) = δ := c.eG.symm_apply_apply δ
    rw [this]; exact hδ
  · intro h
    exact ⟨_, h, c.eG.apply_symm_apply x⟩
theorem Kof_conj (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (hr : i.r = 0) (hn : 0 < i.n) (k x : GUa F) (hk : StabilisesLattice c k.1.val)
    (hx : x ∈ kLevel c i) : k * x * k⁻¹ ∈ kLevel c i := by
  rw [Kof_mem] at *
  rw [mem_levelGroup_iff_stabilises_and_congr i hr hn] at *
  rw [map_mul, map_mul, map_inv]
  exact conj_cond _ _ _ ((stabilisesLattice_iff c k).1 hk) hx
end LevelSubgroupConjugation
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AdelicLatticeRationalPoints
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation
def pSet (c : UnitaryPELSetting F) (x : GUa F) : Set (AdVec F) := {w | inLat c ((x⁻¹ : GUa F).1.val *ᵥ w)}
variable {c : UnitaryPELSetting F} {x : GUa F}
theorem mem_lat {y : UnitaryLift.EvenUnitaryIndex Rank.r → F} : y ∈ rationalLatticeSet c x ↔ rationalToAdelicVector y ∈ pSet c x := Iff.rfl
theorem inLat_iff {v : AdVec F} : inLat c v ↔ v ∈ c.eV '' (c.D.Λ : Set c.D.V) :=
  ⟨fun h => ⟨_, h, c.eV.apply_symm_apply v⟩, by
    rintro ⟨y, hy, rfl⟩
    unfold inLat; simpa using hy⟩
theorem xi_x (x : GUa F) : (x⁻¹ : GUa F).1.val * x.1.val = 1 := by
  rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
theorem x_xi (x : GUa F) : x.1.val * (x⁻¹ : GUa F).1.val = 1 := by
  rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
theorem pSet_open : IsOpen (pSet c x) := by
  have : pSet c x = (fun w => (x⁻¹ : GUa F).1.val *ᵥ w) ⁻¹' (c.eV '' (c.D.Λ : Set c.D.V)) := by
    ext w; exact inLat_iff
  rw [this]
  exact c.Λ_open.preimage (Continuous.matrix_mulVec continuous_const continuous_id)
theorem pSet_compact : IsCompact (pSet c x) := by
  have : pSet c x = (fun w => x.1.val *ᵥ w) '' (c.eV '' (c.D.Λ : Set c.D.V)) := by
    ext w
    constructor
    · intro h
      exact ⟨_, inLat_iff.1 h, by simp [mulVec_mulVec, x_xi]⟩
    · rintro ⟨v, hv, rfl⟩
      show inLat c _
      rw [mulVec_mulVec, xi_x, one_mulVec]
      exact inLat_iff.2 hv
  rw [this]
  exact c.Λ_cpt.image (Continuous.matrix_mulVec continuous_const continuous_id)
theorem denseRange_rationalVector : DenseRange (rationalToAdelicVector (F := F)) :=
  DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles
theorem rationalVector_add₂ (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : rationalToAdelicVector (y + y') = rationalToAdelicVector y + rationalToAdelicVector y' := by
  funext i; simp [rationalToAdelicVector]
theorem rationalVector_sub₂ (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : rationalToAdelicVector (y - y') = rationalToAdelicVector y - rationalToAdelicVector y' := by
  funext i; simp [rationalToAdelicVector]
theorem rationalVector_nsmul (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : rationalToAdelicVector (n • y) = n • rationalToAdelicVector y := by
  funext i; simp [rationalToAdelicVector]
theorem rationalVector_mulVec (g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    rationalToAdelicVector (g *ᵥ y) = g.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ rationalToAdelicVector y := by
  funext i; exact RingHom.map_mulVec _ g y i
theorem nsmul_inj {n : ℕ} (hn : 0 < n) {v v' : AdVec F} (h : n • v = n • v') : v = v' := by
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  exact (nat_unit hn).mul_left_cancel this
theorem mv_conj {A : Type} [CommRing A] {Xi Xv G K : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A} (h1 : Xv * Xi = 1) (h2 : Xi * Xv = 1)
    (e : G * Xv = Xv * K) (w : UnitaryLift.EvenUnitaryIndex Rank.r → A) : Xi *ᵥ (G *ᵥ w) = K *ᵥ (Xi *ᵥ w) := by
  have : Xi * G = K * Xi := by
    calc Xi * G = Xi * (G * (Xv * Xi)) := by rw [h1, Matrix.mul_one]
      _ = Xi * (G * Xv) * Xi := by simp only [Matrix.mul_assoc]
      _ = (Xi * Xv) * K * Xi := by rw [e]; simp only [Matrix.mul_assoc]
      _ = K * Xi := by rw [h2, Matrix.one_mul]
  rw [mulVec_mulVec, mulVec_mulVec, this]
def rationalLatticeSubmodule (c : UnitaryPELSetting F) (x : GUa F) : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex Rank.r → F) where
  carrier := rationalLatticeSet c x
  zero_mem' := by
    show inLat c _
    have : rationalToAdelicVector (0 : UnitaryLift.EvenUnitaryIndex Rank.r → F) = 0 := by funext i; simp [rationalToAdelicVector]
    rw [this, mulVec_zero]
    unfold inLat; simp
  add_mem' := fun {a b} ha hb => by
    show inLat c _
    rw [rationalVector_add₂, mulVec_add]
    exact inLat_add ha hb
  smul_mem' := fun a y hy => by
    show inLat c _
    obtain ⟨b, rfl⟩ := c.eO.surjective a
    have e : rationalToAdelicVector ((c.eO b) • y) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.eO b : F) • rationalToAdelicVector y := by
      funext i
      simp [rationalToAdelicVector, Algebra.smul_def]
    rw [e, mulVec_smul]
    unfold inLat
    have e2 := c.eV_lin b (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y))
    rw [c.eV.apply_symm_apply] at e2
    rw [← e2, c.eV.symm_apply_apply]
    exact c.D.Λ.smul_mem b hy
theorem mem_span {y : UnitaryLift.EvenUnitaryIndex Rank.r → F} : y ∈ Submodule.span (𝓞 F) (rationalLatticeSet c x) ↔ y ∈ rationalLatticeSet c x := by
  have : Submodule.span (𝓞 F) (rationalLatticeSet c x) = rationalLatticeSubmodule c x := Submodule.span_eq (rationalLatticeSubmodule c x)
  rw [this]; rfl
theorem ext_cong (g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (m : ℕ) (h : ∀ y ∈ rationalLatticeSet c x, ∃ y' ∈ rationalLatticeSet c x, g *ᵥ y - y = m • y')
    {w : AdVec F} (hw : w ∈ pSet c x) : ∃ z ∈ pSet c x, g.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ w - w = m • z := by
  have hcl : IsClosed ((fun z : AdVec F => m • z) '' pSet c x) :=
    (pSet_compact.image (continuous_const_smul m)).isClosed
  have hT : IsClosed {w : AdVec F | g.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ w - w ∈ (fun z : AdVec F => m • z) '' pSet c x} :=
    hcl.preimage ((Continuous.matrix_mulVec continuous_const continuous_id).sub continuous_id)
  have hs : pSet c x ∩ Set.range rationalToAdelicVector ⊆ {w : AdVec F | g.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ w - w ∈ (fun z : AdVec F => m • z) '' pSet c x} := by
    rintro _ ⟨h1, y, rfl⟩
    obtain ⟨y', hy', e⟩ := h y h1
    refine ⟨rationalToAdelicVector y', hy', ?_⟩
    show m • rationalToAdelicVector y' = _
    rw [← rationalVector_nsmul, ← e, rationalVector_sub₂, rationalVector_mulVec]
  obtain ⟨z, hz, e⟩ := hT.closure_subset_iff.2 hs (denseRange_rationalVector.open_subset_closure_inter pSet_open hw)
  exact ⟨z, hz, e.symm⟩
end AdelicLatticeRationalPoints
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AdelicLatticeRationalPoints
open AdelicSimilitudeCharacter RationalLevelSimilitude IntegralAdeleLattice LevelSubgroupConjugation
variable {c : UnitaryPELSetting F} {x : GUa F}
theorem star_conj (a : F) : star a = UnitaryCusps.cmConjugation F a := rfl
theorem uni_iff (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) : UnitaryCusps.IsUni g ↔ g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * g.val = UnitaryLift.EvenFormMatrix Rank.r F := by
  have e : (g.val.map (UnitaryCusps.cmConjugation F))ᵀ = g.valᴴ := by
    ext i j; simp [star_conj]
  unfold UnitaryCusps.IsUni
  rw [e]; rfl
theorem uni_core {i : IwahoriModel.SG.Lev c.D} {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hγ : γ ∈ GUq F) {k : GUa F} (hk : k ∈ kLevel c i)
    (e : rationalToAdelicGL₂ γ * x.1 = x.1 * k.1) : UnitaryCusps.IsUni γ := by
  obtain ⟨r, h0, hr⟩ := id hγ
  have e1 : adelicSimilitude (iotaMap ⟨γ, hγ⟩) = qUnit r h0.ne' := adelicSimilitude_eq _ _ (rat_sim γ r hr)
  have e2 : iotaMap ⟨γ, hγ⟩ * x = x * k := Subtype.ext e
  have e3 := congrArg adelicSimilitude e2
  rw [map_mul, map_mul, mul_comm, e1, mul_left_cancel_iff] at e3
  have e4 := level_rat c i k hk r h0 e3.symm
  subst e4
  exact (uni_iff γ).2 (by simpa using hr)
theorem lev_core {i : IwahoriModel.SG.Lev c.D} (hr : i.r = 0) (hn : 0 < i.n) {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} {k : GUa F} (hk : k ∈ kLevel c i)
    (e : rationalToAdelicGL₂ γ * x.1 = x.1 * k.1) {y : UnitaryLift.EvenUnitaryIndex Rank.r → F} (hy : y ∈ rationalLatticeSet c x) :
    ∃ y' ∈ rationalLatticeSet c x, γ.val *ᵥ y - y = i.n • y' := by
  have hC := ((Kof_iff c i hr hn k).1 hk).2
  obtain ⟨z, hz, ez⟩ := hC _ hy
  have hn' : (i.n : F) ≠ 0 := by exact_mod_cast hn.ne'
  have e0 : i.n • ((i.n : F)⁻¹ • (γ.val *ᵥ y - y)) = γ.val *ᵥ y - y := by
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have eM : γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.1.val = x.1.val * k.1.val := congrArg Units.val e
  refine ⟨_, ?_, e0.symm⟩
  have e1 : (x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector ((i.n : F)⁻¹ • (γ.val *ᵥ y - y)) = z := by
    apply nsmul_inj hn
    rw [← mulVec_smul, ← rationalVector_nsmul, e0, rationalVector_sub₂, rationalVector_mulVec, mulVec_sub, mv_conj (x_xi x) (xi_x x) eM]
    exact ez
  show inLat c _
  rw [e1]; exact hz
theorem stab_of {k : GUa F} (hs : adelicSimilitude k = 1) (h : ∀ v, inLat c v → inLat c (k.1.val *ᵥ v)) : StabilisesLattice c k.1.val := by
  refine fun v => ⟨fun hv => ?_, h v⟩
  have hv' : c.eG.symm k • c.eV.symm v ∈ c.D.Λ := by
    rw [← act_symm]; exact hv
  refine (c.D.perf _).2 fun y' hy' => ?_
  have hy2 : c.eG.symm k • y' ∈ c.D.Λ := by
    have := h (c.eV y') (by unfold inLat; simpa using hy')
    unfold inLat at this
    rwa [act_symm, c.eV.symm_apply_apply] at this
  have e := psi_sim c (c.eG.symm k) (c.eV.symm v) y'
  rw [c.eG.apply_symm_apply, hs, (c.D.perf _).1 hv' _ hy2] at e
  rw [c.ψ_eq]
  simpa using e.symm
theorem cong_core {i : IwahoriModel.SG.Lev c.D} (hr : i.r = 0) (hn : 0 < i.n) {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hu : UnitaryCusps.IsUni γ)
    (h : ∀ y ∈ rationalLatticeSet c x, ∃ y' ∈ rationalLatticeSet c x, γ.val *ᵥ y - y = i.n • y') :
    γ ∈ GUq F ∧ ∃ k ∈ kLevel c i, rationalToAdelicGL₂ γ * x.1 = x.1 * k.1 := by
  have hU := (uni_iff γ).1 hu
  have hγ : γ ∈ GUq F := ⟨1, one_pos, by simpa using hU⟩
  refine ⟨hγ, x⁻¹ * iotaMap ⟨γ, hγ⟩ * x, ?_, ?_⟩
  · have s1 : adelicSimilitude (iotaMap ⟨γ, hγ⟩) = 1 := adelicSimilitude_eq _ _ (by
      have := rat_sim γ 1 (by simpa using hU)
      show (γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = _
      simpa using this)
    have hs : adelicSimilitude (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x) = 1 := by
      rw [map_mul, map_mul, s1, map_inv]; simp
    have eM : γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.1.val = x.1.val * (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x : GUa F).1.val := by
      have : (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x : GUa F).1.val = (x⁻¹ : GUa F).1.val * γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.1.val := rfl
      rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, x_xi, Matrix.one_mul]
    have hC : IsOneModOnLattice c i.n (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x : GUa F).1.val := fun v hv => by
      have hw : x.1.val *ᵥ v ∈ pSet c x := by
        show inLat c _
        rwa [mulVec_mulVec, xi_x, one_mulVec]
      obtain ⟨z, hz, e⟩ := ext_cong γ.val i.n h hw
      refine ⟨_, hz, ?_⟩
      have t : (x⁻¹ : GUa F).1.val *ᵥ (x.1.val *ᵥ v) = v := by rw [mulVec_mulVec, xi_x, one_mulVec]
      have e2 := congrArg (fun u => (x⁻¹ : GUa F).1.val *ᵥ u) e
      rwa [mulVec_sub, mv_conj (x_xi x) (xi_x x) eM, mulVec_smul, t] at e2
    refine (Kof_iff c i hr hn _).2 ⟨stab_of hs fun v hv => ?_, hC⟩
    obtain ⟨z, hz, e⟩ := hC v hv
    rw [sub_eq_iff_eq_add.1 e]
    exact inLat_add (inLat_nsmul _ hz) hv
  · have : (x * (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x) : GUa F) = iotaMap ⟨γ, hγ⟩ * x := by group
    exact (congrArg Subtype.val this).symm
theorem int_of_mem {t : F} (h : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) t ∈ intAd F) : t ∈ (algebraMap (𝓞 F) F).range := by
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F t fun v => ?_
  have := mem_intAd'.1 h v
  rwa [show (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) t) v = (t : v.adicCompletion F) from rfl,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this
theorem fg_core (c : UnitaryPELSetting F) (x : GUa F) : (Submodule.span (𝓞 F) (rationalLatticeSet c x)).FG := by
  have hC : IsCompact (⋃ i, (fun v : AdVec F => v i) '' pSet c x) :=
    isCompact_iUnion fun i => pSet_compact.image (continuous_apply i)
  obtain ⟨b, hb, h⟩ := exists_clear hC
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb.ne'
  let φ : (UnitaryLift.EvenUnitaryIndex Rank.r → 𝓞 F) →ₗ[𝓞 F] (UnitaryLift.EvenUnitaryIndex Rank.r → F) :=
    { toFun := fun o i => (b : F)⁻¹ * (o i : F)
      map_add' := fun o o' => by funext i; simp [mul_add]
      map_smul' := fun a o => by
        funext i
        simp [Algebra.smul_def, mul_left_comm] }
  have hle : Submodule.span (𝓞 F) (rationalLatticeSet c x) ≤ LinearMap.range φ := by
    refine Submodule.span_le.2 fun y hy => ?_
    have hi : ∀ i, ∃ o : 𝓞 F, algebraMap (𝓞 F) F o = (b : F) * y i := fun i => by
      refine int_of_mem ?_
      have := h _ (Set.mem_iUnion.2 ⟨i, _, mem_lat.1 hy, rfl⟩)
      simpa [rationalToAdelicVector] using this
    choose o ho using hi
    refine ⟨o, funext fun i => ?_⟩
    show (b : F)⁻¹ * algebraMap (𝓞 F) F (o i) = y i
    rw [ho, inv_mul_cancel_left₀ hb']
  rw [← Submodule.map_comap_eq_of_le hle]
  exact (IsNoetherian.noetherian _).map φ
theorem span_core (c : UnitaryPELSetting F) (x : GUa F) : Submodule.span F (Submodule.span (𝓞 F) (rationalLatticeSet c x) : Set (UnitaryLift.EvenUnitaryIndex Rank.r → F)) = ⊤ := by
  obtain ⟨a, ha, -, hL⟩ := lattice_cmp c
  refine eq_top_iff.2 fun y _ => ?_
  have hC : IsCompact (Set.range ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y)) := (Set.finite_range _).isCompact
  obtain ⟨b, hb, h⟩ := exists_clear hC
  have hm : (a * b) • y ∈ rationalLatticeSet c x := by
    show inLat c _
    have e : (x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector ((a * b) • y) = a • b • ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y) := by
      rw [rationalVector_nsmul, mulVec_smul, mul_smul]
    rw [e]
    refine hL _ fun i => ?_
    simpa using h _ ⟨i, rfl⟩
  have hn : ((a * b : ℕ) : F) ≠ 0 := by exact_mod_cast (mul_pos ha hb).ne'
  have e : y = ((a * b : ℕ) : F)⁻¹ • ((a * b) • y) := by
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span hm))
end AdelicLatticeRationalPoints
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel
open AdelicLatticeRationalPoints in
theorem stabiliserIsCongruence_holds : StabiliserIsCongruence := by
  intro F _ _ _ c i x _ hn hr
  have hn0 : 0 < i.n := by omega
  refine ⟨?_, fg_core c x, span_core c x, by omega, by omega, ?_, i.n, hn0, ?_⟩
  · rintro γ ⟨hγ, k, hk, e⟩
    exact uni_core hγ hk e
  · rintro γ ⟨-, k, hk, e⟩ v hv
    obtain ⟨y, hy, e'⟩ := lev_core hr hn0 hk e (mem_span.1 hv)
    exact ⟨y, mem_span.2 hy, e'⟩
  · intro γ hu h
    obtain ⟨h1, k, hk, e⟩ := cong_core hr hn0 hu fun y hy => by
      obtain ⟨y', hy', e'⟩ := h y (Submodule.subset_span hy)
      exact ⟨y', mem_span.1 hy', e'⟩
    exact ⟨h1, k, hk, e⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace LocalLevelFiniteIndex
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation
def locAt (p : Pl F) : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GL (Fin (2 * Rank.r)) (Fv F p) := IwahoriModel.VH.reindexGL₃.toMonoidHom.comp (ArithmeticGroupCohomology.localComponentGL p)
theorem loc_val (p : Pl F) (x : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (i j : Fin (2 * Rank.r)) :
    (locAt p x).val i j = AutomorphicRepresentationsGL.ev p (x.val (IwahoriModel.VH.ix4.symm i) (IwahoriModel.VH.ix4.symm j)) := rfl
theorem one_ev (p : Pl F) (i j : Fin (2 * Rank.r)) : (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F p)) i j =
    AutomorphicRepresentationsGL.ev p ((1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (IwahoriModel.VH.ix4.symm i) (IwahoriModel.VH.ix4.symm j)) := by
  by_cases e : i = j
  · subst e; simp
  · have : IwahoriModel.VH.ix4.symm i ≠ IwahoriModel.VH.ix4.symm j := fun h => e (IwahoriModel.VH.ix4.symm.injective h)
    simp [one_apply_ne e, one_apply_ne this]
def natExponentAt (N : ℕ) (p : Pl F) : ℕ := sInf {m | (SymplecticTransfer.qv p)⁻¹ ^ m ≤ ‖(N : Fv F p)‖}
theorem norm_pos' {N : ℕ} (hN : 0 < N) (p : Pl F) : 0 < ‖(N : Fv F p)‖ :=
  norm_pos_iff.2 (by exact_mod_cast hN.ne')
theorem exN_spec {N : ℕ} (hN : 0 < N) (p : Pl F) : (SymplecticTransfer.qv p)⁻¹ ^ natExponentAt N p ≤ ‖(N : Fv F p)‖ := by
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (SymplecticTransfer.inv_residueCard_pos₂ p).le (SymplecticTransfer.inv_residueCard_lt_one₂ p)
  obtain ⟨k, hk⟩ := (h2.eventually (ge_mem_nhds (norm_pos' hN p))).exists
  exact Nat.sInf_mem (s := {m | (SymplecticTransfer.qv p)⁻¹ ^ m ≤ ‖(N : Fv F p)‖}) ⟨k, hk⟩
theorem exN_zero {N : ℕ} {p : Pl F} (h : ‖(N : Fv F p)‖ = 1) : natExponentAt N p = 0 :=
  Nat.sInf_eq_zero.2 (.inl (by simp [h]))
theorem norm_one_of_not_mem {N : ℕ} {p : Pl F} (h : (N : 𝓞 F) ∉ p.asIdeal) : ‖(N : Fv F p)‖ = 1 := by
  have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := p) (N : 𝓞 F)
  have h2 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := p) (N : 𝓞 F)).not.2 h
  have : ‖toV p ((N : 𝓞 F) : F)‖ = 1 := le_antisymm h1 (not_lt.1 h2)
  simpa using this
theorem exN_finite {N : ℕ} (hN : 0 < N) : {p : Pl F | natExponentAt N p ≠ 0}.Finite := by
  have h0 : (N : 𝓞 F) ≠ 0 := by exact_mod_cast hN.ne'
  refine (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 F)}) (by simpa using h0)).subset fun p hp => ?_
  by_contra hn
  refine hp (exN_zero (norm_one_of_not_mem fun hm => hn ?_))
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hm)
theorem cong_loc {N : ℕ} {x : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
    (hM : ∀ i j, M i j ∈ intAd F) (hx : x.val = 1 + N • M) (p : Pl F) (m : ℕ)
    (h : ‖(N : Fv F p)‖ ≤ (SymplecticTransfer.qv p)⁻¹ ^ m) : SymplecticTransfer.Cong p m (locAt p x).val := fun i j => by
  rw [Matrix.sub_apply, loc_val, one_ev, ← map_sub, hx, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply,
    nsmul_eq_mul, map_mul, norm_mul, ev_nat]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_intAd.1 (hM _ _) p)).trans h
theorem cong_glob {N : ℕ} (hN : 0 < N) {x : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
    (h : ∀ p, SymplecticTransfer.Cong p (natExponentAt N p) (locAt p x).val) :
    ∃ M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F), (∀ i j, M i j ∈ intAd F) ∧ x.val = 1 + N • M := by
  obtain ⟨u, hu⟩ := nat_unit (F := F) hN
  refine ⟨((u⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • (x.val - 1), fun i j => mem_intAd.2 fun p => ?_, ?_⟩
  · have e1 : AutomorphicRepresentationsGL.ev p ((u⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (N : Fv F p) = 1 := by
      rw [← ev_nat, ← hu, ← map_mul, Units.inv_mul, map_one]
    have e2 : ‖AutomorphicRepresentationsGL.ev p ((u⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F)‖ * ‖(N : Fv F p)‖ = 1 := by
      rw [← norm_mul, e1, norm_one]
    have e3 := h p (IwahoriModel.VH.ix4 i) (IwahoriModel.VH.ix4 j)
    rw [Matrix.sub_apply, loc_val, one_ev, ← map_sub, IwahoriModel.VH.ix4.symm_apply_apply, IwahoriModel.VH.ix4.symm_apply_apply] at e3
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul, ← e2, Matrix.sub_apply]
    exact mul_le_mul_of_nonneg_left (e3.trans (exN_spec hN p)) (norm_nonneg _)
  · have e : (N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((u⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = 1 := by rw [← hu]; exact Units.mul_inv u
    rw [← Nat.cast_smul_eq_nsmul (AutomorphicRepresentationsGL.FiniteAdeles₄ F) N, smul_smul, e, one_smul, add_sub_cancel]
theorem mem_prod {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {u : IwahoriModel.VH.UUa F} :
    u ∈ IwahoriModel.VH.unitaryProductLevel₂ J ↔ ∀ w, locAt w u.1 ∈ J w := by
  simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf]; rfl
theorem fin_index (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (m : Pl F → ℕ) (hJ : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
    (hm : {w | m w ≠ 0}.Finite) :
    ((IwahoriModel.VH.unitaryProductLevel₂ fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m w)).subgroupOf (IwahoriModel.VH.unitaryProductLevel₂ J)).FiniteIndex := by
  classical
  let cw : ∀ w, IwahoriModel.VH.unitaryProductLevel₂ J →* SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := fun w =>
    ((IwahoriModel.VH.unitaryLocalComponent w).comp (IwahoriModel.VH.unitaryProductLevel₂ J).subtype).codRestrict _ fun u => hJ w (mem_prod.1 u.2 w)
  let S : Pl F → Subgroup (IwahoriModel.VH.unitaryProductLevel₂ J) := fun w => ((SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m w)).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).comap (cw w)
  have hS : ∀ w, (S w).FiniteIndex := fun w => ⟨by
    rw [Subgroup.index_comap]
    show (Subgroup.subgroupOf _ _).index ≠ 0
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  have h1 : (⨅ w ∈ hm.toFinset, S w).FiniteIndex := Subgroup.finiteIndex_iInf' _ fun w _ => hS w
  refine Subgroup.finiteIndex_of_le (H := ⨅ w ∈ hm.toFinset, S w) fun u hu => ?_
  refine Subgroup.mem_subgroupOf.2 (mem_prod.2 fun w => ?_)
  by_cases hw : w ∈ hm.toFinset
  · have := (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu w) hw)
    exact this
  · have h0 : m w = 0 := by simpa using hw
    rw [h0, SymplecticTransfer.principalCongruenceSubgroupGL_zero]
    exact hJ w (mem_prod.1 u.2 w)
end LocalLevelFiniteIndex
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace PrincipalLevelCofinal
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation LocalLevelFiniteIndex
def principalLevel (c : UnitaryPELSetting F) (n : ℕ) : Subgroup (GUa F) := kLevel c (principalLevelMaxThree c.D n)
theorem mem_principalLevel_iff (c : UnitaryPELSetting F) (n : ℕ) (x : GUa F) : x ∈ principalLevel c n ↔ StabilisesLattice c x.1.val ∧ IsOneModOnLattice c (max n 3) x.1.val :=
  Kof_iff c (principalLevelMaxThree c.D n) rfl (lt_of_lt_of_le (by norm_num) (le_max_right n 3)) x
theorem in_level {c : UnitaryPELSetting F} {a n : ℕ} (ha : 0 < a) (hn : 0 < n) (hB : ∀ v, inLat c v → inStd (a • v))
    (hL : ∀ b, inStd b → inLat c (a • b)) {m : Pl F → ℕ} {u : IwahoriModel.VH.UUa F}
    (hu : u ∈ IwahoriModel.VH.unitaryProductLevel₂ fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m w)) (hm : ∀ w, natExponentAt (a * a * n) w ≤ m w) :
    StabilisesLattice c u.1.val ∧ IsOneModOnLattice c n u.1.val := by
  have key : ∀ u ∈ IwahoriModel.VH.unitaryProductLevel₂ (fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m w)), IsOneModOnLattice c n (u : IwahoriModel.VH.UUa F).1.val := fun u hu => by
    obtain ⟨M, hM, hx⟩ := cong_glob (N := a * a * n) (by positivity) (x := u.1)
      fun p => ((mem_prod.1 hu p).1).mono (hm p)
    exact isOneModOnLattice_of_eq_one_add_smul hB hL hM hx
  refine ⟨Stb_of (key u hu) (key u⁻¹ (inv_mem hu)) ?_, key u hu⟩
  exact u.1.inv_mul
theorem of_level {c : UnitaryPELSetting F} {a N : ℕ} (ha : 0 < a) (hn : 3 ≤ a * a * N) (hB : ∀ v, inLat c v → inStd (a • v))
    (hL : ∀ b, inStd b → inLat c (a • b)) {x : GUa F} (hx : x ∈ principalLevel c (a * a * N)) (p : Pl F) (m : ℕ)
    (h : ‖(N : Fv F p)‖ ≤ (SymplecticTransfer.qv p)⁻¹ ^ m) : locAt p x.1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL p (Fin (2 * Rank.r)) m := by
  have key : ∀ y ∈ principalLevel c (a * a * N), SymplecticTransfer.Cong p m (locAt p (y : GUa F).1).val := fun y hy => by
    have h1 := ((mem_principalLevel_iff c _ y).1 hy).2
    rw [max_eq_left hn] at h1
    obtain ⟨M, hM, hy'⟩ := exists_eq_one_add_smul_of_isOneModOnLattice ha hB hL h1
    exact cong_loc hM hy' p m h
  refine ⟨key x hx, ?_⟩
  have := key x⁻¹ (inv_mem hx)
  rwa [Subgroup.coe_inv, map_inv] at this
theorem cof_ex (c : UnitaryPELSetting F) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (m₀ : ℕ) (hJ : ArithmeticGroupCohomology.IsLev J) (hm₀ : 0 < m₀) :
    ∃ (J' : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (n : ℕ), ArithmeticGroupCohomology.IsLev J' ∧ 0 < n ∧ m₀ ∣ n ∧
      IwahoriModel.VH.unitaryProductLevel₂ J' ≤ IwahoriModel.VH.unitaryProductLevel₂ J ∧ (∀ k ∈ IwahoriModel.VH.unitaryProductLevel₂ J, ∀ x ∈ IwahoriModel.VH.unitaryProductLevel₂ J', k * x * k⁻¹ ∈ IwahoriModel.VH.unitaryProductLevel₂ J') ∧
      ((IwahoriModel.VH.unitaryProductLevel₂ J').subgroupOf (IwahoriModel.VH.unitaryProductLevel₂ J)).FiniteIndex ∧ (principalLevel c n).comap epsMap ≤ IwahoriModel.VH.unitaryProductLevel₂ J' ∧
      (∀ k ∈ IwahoriModel.VH.unitaryProductLevel₂ J', ∀ x ∈ (principalLevel c n).comap epsMap, k * x * k⁻¹ ∈ (principalLevel c n).comap epsMap) ∧
      (((principalLevel c n).comap epsMap).subgroupOf (IwahoriModel.VH.unitaryProductLevel₂ J')).FiniteIndex := by
  classical
  obtain ⟨a, ha, hB, hL⟩ := lattice_cmp c
  have hmJ : ∀ w, ∃ q, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) q ≤ J w ∧ (J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) → q = 0) := fun w => by
    by_cases e : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
    · exact ⟨0, by rw [SymplecticTransfer.principalCongruenceSubgroupGL_zero, e], fun _ => rfl⟩
    · obtain ⟨q, hq⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL ((hJ.1 w).1.mem_nhds (one_mem (J w)))
      exact ⟨q, hq, fun h => absurd h e⟩
  choose mJ hmJ1 hmJ2 using hmJ
  let m' : Pl F → ℕ := fun w => max (mJ w) (natExponentAt (a * a) w)
  have hm' : {w | m' w ≠ 0}.Finite := (hJ.2.union (exN_finite (N := a * a) (by positivity))).subset fun w hw => by
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hw (by simp [m', hn.2, hmJ2 w hn.1])
  obtain ⟨P, hP, hPn⟩ := exists_small hm'.toFinset (fun w => (SymplecticTransfer.qv w)⁻¹ ^ m' w) fun w => pow_pos (SymplecticTransfer.inv_residueCard_pos₂ w) _
  have hNn : ∀ w, ‖((3 * m₀ * P : ℕ) : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m' w := fun w => by
    by_cases hw : w ∈ hm'.toFinset
    · rw [Nat.cast_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le _ _)).trans (hPn w hw)
    · have : m' w = 0 := by simpa using hw
      rw [this, pow_zero]; exact norm_nat_le _ _
  have hn3 : 3 ≤ a * a * (3 * m₀ * P) := by
    have : 1 ≤ a * a * m₀ * P := Nat.succ_le_of_lt (by positivity)
    nlinarith
  have hn0 : 0 < a * a * (3 * m₀ * P) := by omega
  have hle : ∀ (m : Pl F → ℕ), (∀ w, m' w ≤ m w) → ∀ u ∈ IwahoriModel.VH.unitaryProductLevel₂ (fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m w)),
      u ∈ IwahoriModel.VH.unitaryProductLevel₂ (fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m' w)) := fun m h u hu =>
    mem_prod.2 fun w => SymplecticTransfer.principalCongruenceSubgroupGL_anti (h w) (mem_prod.1 hu w)
  have hcom : ∀ u : IwahoriModel.VH.UUa F, u ∈ (principalLevel c (a * a * (3 * m₀ * P))).comap epsMap ↔
      StabilisesLattice c u.1.val ∧ IsOneModOnLattice c (a * a * (3 * m₀ * P)) u.1.val := fun u => by
    have := mem_principalLevel_iff c (a * a * (3 * m₀ * P)) (epsMap u)
    rw [max_eq_left hn3] at this
    exact this
  refine ⟨fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m' w), a * a * (3 * m₀ * P),
    ⟨fun w => ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _⟩, hm'.subset fun w hw h0 => hw (by
      show SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m' w) = _
      rw [h0, SymplecticTransfer.principalCongruenceSubgroupGL_zero])⟩, hn0, ⟨3 * P * a * a / 1 * 1, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; ring
  · intro u hu
    exact mem_prod.2 fun w => hmJ1 w (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_left _ _) (mem_prod.1 hu w))
  · intro k hk x hx
    refine mem_prod.2 fun w => ?_
    have := SymplecticTransfer.principalCongruenceSubgroupGL_conj ((hJ.1 w).2 (mem_prod.1 hk w)) (mem_prod.1 hx w)
    rw [← map_inv, ← map_mul, ← map_mul] at this
    exact this
  · exact fin_index J m' (fun w => (hJ.1 w).2) hm'
  · intro u hu
    exact mem_prod.2 fun w => of_level ha hn3 hB hL hu w _ (hNn w)
  · intro k hk x hx
    have h1 := in_level (n := 1) ha one_pos hB hL hk fun w => by
      rw [mul_one]; exact le_max_right _ _
    have := Kof_conj c (principalLevelMaxThree c.D (a * a * (3 * m₀ * P))) rfl (lt_of_lt_of_le (by norm_num) (le_max_right _ 3))
      (epsMap k) (epsMap x) h1.1 hx
    rw [← map_inv, ← map_mul, ← map_mul] at this
    exact this
  · let m'' : Pl F → ℕ := fun w => max (m' w) (natExponentAt (a * a * (a * a * (3 * m₀ * P))) w)
    have h2 : {w | m'' w ≠ 0}.Finite := (hm'.union (exN_finite (N := a * a * (a * a * (3 * m₀ * P))) (by positivity))).subset
      fun w hw => by
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
        exact hw (by simp [m'', hn.2, hn.1])
    have h3 := fin_index (fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m' w)) m'' (fun w => SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _) h2
    refine Subgroup.finiteIndex_of_le (H := (IwahoriModel.VH.unitaryProductLevel₂ fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) (m'' w)).subgroupOf _)
      (Subgroup.subgroupOf_mono _ fun u hu => ?_)
    exact (hcom u).2 (in_level ha hn0 hB hL hu fun w => le_max_right _ _)
end PrincipalLevelCofinal
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace LocalIntegralityGoodPlaces
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation LocalLevelFiniteIndex PrincipalLevelCofinal
theorem norm_star_nat (w : Pl F) (t : ℕ) : ‖(t : Fv F (UnitaryLift.cP w))‖ = ‖(t : Fv F w)‖ := by
  have := star_norm w (t : AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  rwa [star_natCast, ev_nat, ev_nat] at this
theorem mem_locInt' {p : Pl F} {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} : x ∈ locInt F p ↔ Valued.v (AutomorphicRepresentationsGL.ev p x) ≤ 1 := Iff.rfl
def SuppAt (w : Pl F) (z : AdVec F) : Prop := ∀ p, p ≠ w → p ≠ UnitaryLift.cP w → ∀ i, AutomorphicRepresentationsGL.ev p (z i) = 0
theorem div_supp {w : Pl F} {z : AdVec F} (hz : inStd z) (hs : SuppAt w z) {t : ℕ} (ht : 0 < t) (h1 : ‖(t : Fv F w)‖ = 1) :
    ∃ z', inStd z' ∧ z = t • z' := by
  obtain ⟨u, hu⟩ := nat_unit (F := F) ht
  have e : (t : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((u⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = 1 := by rw [← hu]; exact Units.mul_inv u
  have hn : ∀ p, ‖AutomorphicRepresentationsGL.ev p ((u⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F)‖ * ‖(t : Fv F p)‖ = 1 := fun p => by
    rw [← norm_mul, ← ev_nat, ← map_mul, mul_comm, e, map_one, norm_one]
  refine ⟨((u⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • z, fun i => mem_intAd.2 fun p => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul]
    by_cases hp : p = w ∨ p = UnitaryLift.cP w
    · have h2 : ‖(t : Fv F p)‖ = 1 := by
        rcases hp with rfl | rfl
        · exact h1
        · rw [norm_star_nat, h1]
      have h3 := hn p
      rw [h2, mul_one] at h3
      rw [h3, one_mul]; exact mem_intAd.1 (hz i) p
    · push Not at hp
      rw [hs p hp.1 hp.2 i]; simp
  · rw [← Nat.cast_smul_eq_nsmul (AutomorphicRepresentationsGL.FiniteAdeles₄ F) t, smul_smul, e, one_smul]
structure Good (c : UnitaryPELSetting F) (a n : ℕ) (w : Pl F) : Prop where
  a0 : 0 < a
  n0 : 0 < n
  hB : ∀ v, inLat c v → inStd (a • v)
  hL : ∀ b, inStd b → inLat c (a • b)
  un : ‖((a * n : ℕ) : Fv F w)‖ = 1
variable {c : UnitaryPELSetting F} {a n : ℕ} {w : Pl F}
theorem Good.norm_a (h : Good c a n w) : ‖(a : Fv F w)‖ = 1 := by
  have h1 := h.un
  rw [Nat.cast_mul, norm_mul] at h1
  have h2 := norm_nat_le w a
  have h3 := norm_nat_le w n
  nlinarith [norm_nonneg (a : Fv F w), norm_nonneg (n : Fv F w)]
theorem Good.norm_a' (h : Good c a n w) : ‖(a : Fv F (UnitaryLift.cP w))‖ = 1 := by rw [norm_star_nat, h.norm_a]
theorem Good.exists_inLat_eq_nsmul_of_suppAt (h : Good c a n w) {z : AdVec F} (hz : inStd z) (hs : SuppAt w z) : ∃ y, inLat c y ∧ z = n • y := by
  obtain ⟨z', h1, h2⟩ := div_supp hz hs (mul_pos h.a0 h.n0) h.un
  refine ⟨a • z', h.hL _ h1, ?_⟩
  rw [h2, smul_smul, mul_comm]
theorem Good.apply_mem_locInt_of_inLat (h : Good c a n w) {p : Pl F} (hp : ‖(a : Fv F p)‖ = 1) {v : AdVec F} (hv : inLat c v) (i : UnitaryLift.EvenUnitaryIndex Rank.r) :
    v i ∈ locInt F p := by
  have := mem_intAd.1 (h.hB v hv i) p
  rw [Pi.smul_apply, nsmul_eq_mul, map_mul, norm_mul, ev_nat, hp, one_mul] at this
  exact mem_locInt.2 this
theorem Good.isOneModOnLattice_of_integral_of_eq_one_away (h : Good c a n w) {g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (h1 : ∀ i j, g i j ∈ locInt F w)
    (h2 : ∀ i j, g i j ∈ locInt F (UnitaryLift.cP w))
    (h3 : ∀ p, p ≠ w → p ≠ UnitaryLift.cP w → ∀ i j, AutomorphicRepresentationsGL.ev p ((g - 1) i j) = 0) : IsOneModOnLattice c n g := by
  intro v hv
  have hs : SuppAt w (g *ᵥ v - v) := fun p hp hp' i => by
    have e : (g *ᵥ v - v) i = ((g - 1) *ᵥ v) i := by rw [sub_mulVec, one_mulVec]
    rw [e]
    show AutomorphicRepresentationsGL.ev p (∑ j, (g - 1) i j * v j) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, h3 p hp hp' i j, zero_mul]
  have hi : inStd (g *ᵥ v - v) := fun i => mem_intAd.2 fun p => by
    by_cases hp : p = w ∨ p = UnitaryLift.cP w
    · refine mem_locInt.1 ?_
      rcases hp with rfl | rfl
      · exact sub_mem (mulVec_mem _ h1 (h.apply_mem_locInt_of_inLat h.norm_a hv) i) (h.apply_mem_locInt_of_inLat h.norm_a hv i)
      · exact sub_mem (mulVec_mem _ h2 (h.apply_mem_locInt_of_inLat h.norm_a' hv) i) (h.apply_mem_locInt_of_inLat h.norm_a' hv i)
    · push Not at hp
      rw [hs p hp.1 hp.2 i]; simp
  exact h.exists_inLat_eq_nsmul_of_suppAt hi hs
theorem Good.int_of (h : Good c a n w) {g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (hg : StabilisesLattice c g) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) :
    g i j ∈ locInt F w := by
  classical
  let e : AutomorphicRepresentationsGL.FiniteAdeles₄ F := AutomorphicRepresentationsGL.upd w 0 1
  have he : ∀ p, ‖AutomorphicRepresentationsGL.ev p e‖ ≤ 1 := fun p => by
    by_cases hp : p = w
    · subst hp; simp [e, AutomorphicRepresentationsGL.ev_update_self]
    · simp [e, AutomorphicRepresentationsGL.ev_update_ne hp]
  have hew : AutomorphicRepresentationsGL.ev w e = 1 := AutomorphicRepresentationsGL.ev_update_self _ _ _
  let v : AdVec F := Pi.single j e
  have hb : inStd v := fun s => mem_intAd.2 fun p => by
    by_cases hs : s = j
    · subst hs; simpa [v] using he p
    · simp [v, Pi.single_apply, hs]
  have hs : SuppAt w v := fun p hp _ s => by
    by_cases hs : s = j
    · subst hs; simp [v, e, AutomorphicRepresentationsGL.ev_update_ne hp]
    · simp [v, Pi.single_apply, hs]
  have hv : inLat c v := by
    obtain ⟨y, hy, e'⟩ := (show Good c a 1 w from ⟨h.a0, one_pos, h.hB, h.hL, by
      simpa using h.norm_a⟩).exists_inLat_eq_nsmul_of_suppAt hb hs
    rw [e', one_smul]; exact hy
  have h1 := h.apply_mem_locInt_of_inLat h.norm_a ((hg v).2 hv) i
  have e2 : (g *ᵥ v) i = g i j * e := by
    simp [v, mulVec, dotProduct, Pi.single_apply]
  rw [e2, mem_locInt, map_mul, hew, mul_one] at h1
  exact mem_locInt.2 h1
end LocalIntegralityGoodPlaces
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (ProdAt)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace LocalProductDecomposition
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation LocalLevelFiniteIndex PrincipalLevelCofinal LocalIntegralityGoodPlaces
theorem loc_int_iff (p : Pl F) (x : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    (∀ i j, x.val i j ∈ locInt F p) ↔ UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (locAt p x).val := by
  constructor
  · intro h i j
    exact mem_locInt'.1 (h _ _)
  · intro h i j
    have := h (IwahoriModel.VH.ix4 i) (IwahoriModel.VH.ix4 j)
    rw [loc_val] at this
    simp only [Equiv.symm_apply_apply] at this
    exact mem_locInt'.2 this
theorem conj_int (u : IwahoriModel.VH.UUa F) (p : Pl F) (h : ∀ i j, u.1.val i j ∈ locInt F p) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (u⁻¹).1.val i j ∈ locInt F (UnitaryLift.cP p) := by
  have hu : u.1.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := u.2
  have e : (u⁻¹).1.val = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, UnitaryLift.evenFormMatrix_mul_self]
  rw [e]
  refine mul_mem' _ (mul_mem' _ (splitHermitianForm_apply_mem_subring _) fun i j => ?_) (splitHermitianForm_apply_mem_subring _) i j
  rw [conjTranspose_apply, mem_locInt, star_norm]
  exact mem_locInt.1 (h j i)
theorem comm_of_loc {A B : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
    (h : ∀ p : Pl F, ArithmeticGroupCohomology.localComponentGL p A * ArithmeticGroupCohomology.localComponentGL p B = ArithmeticGroupCohomology.localComponentGL p B * ArithmeticGroupCohomology.localComponentGL p A) : A * B = B * A := by
  refine Units.ext (Matrix.ext fun i l => AutomorphicRepresentationsGL.ext_ev fun p => ?_)
  have := congrArg (fun g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F p) => g.val i l) (h p)
  simp only [← map_mul] at this
  exact this
theorem ev_one (p : Pl F) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) : AutomorphicRepresentationsGL.ev p ((1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j) =
    (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F p)) i j := by
  by_cases e : i = j
  · subst e; simp
  · simp [one_apply_ne e]
theorem star_one (i j : UnitaryLift.EvenUnitaryIndex Rank.r) : star ((1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) j i) =
    (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j := by
  by_cases e : i = j
  · subst e; simp
  · simp [one_apply_ne e, one_apply_ne (Ne.symm e)]
theorem scalar_conj (w : Pl F) (y : GUa F) (h : ArithmeticGroupCohomology.localComponentGL w y.1 = 1) :
    ∃ s : Fv F (UnitaryLift.cP w), (ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP w) y.1).val = s • 1 := by
  let f : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+* Fv F (UnitaryLift.cP w) := AutomorphicRepresentationsGL.ev (UnitaryLift.cP w)
  have h1 : y.1.valᴴ.map f = 1 := by
    refine Matrix.ext fun i j => ?_
    have hij : AutomorphicRepresentationsGL.ev w (y.1.val j i) = (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F w)) j i :=
      congrArg (fun g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F w) => g.val j i) h
    have h2 : AutomorphicRepresentationsGL.ev w (y.1.val j i - (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) j i) = 0 := by
      rw [map_sub, hij, ev_one, sub_self]
    have h3 := star_norm w (y.1.val j i - (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) j i)
    rw [h2, norm_zero, norm_eq_zero, star_sub, star_one, map_sub, sub_eq_zero] at h3
    rw [Matrix.map_apply, conjTranspose_apply]
    exact h3.trans (ev_one _ _ _)
  have e := congrArg (fun M => M.map f) (AdelicSimilitudeCharacter.adelicSimilitude_spec y)
  have hS : (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).map f = UnitaryLift.EvenFormMatrix Rank.r (Fv F (UnitaryLift.cP w)) := by simp [UnitaryLift.EvenFormMatrix, fromBlocks_map]
  have sq : UnitaryLift.EvenFormMatrix Rank.r (Fv F (UnitaryLift.cP w)) * UnitaryLift.EvenFormMatrix Rank.r (Fv F (UnitaryLift.cP w)) = 1 := by simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply]
  simp only [Matrix.map_mul, h1, hS, Matrix.one_mul] at e
  refine ⟨f ((adelicSimilitude y : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F), ?_⟩
  have e2 : ((y.1.val.map f) : Matrix _ _ _) = UnitaryLift.EvenFormMatrix Rank.r (Fv F (UnitaryLift.cP w)) * (UnitaryLift.EvenFormMatrix Rank.r (Fv F (UnitaryLift.cP w)) * y.1.val.map f) := by
    rw [← Matrix.mul_assoc, sq, Matrix.one_mul]
  have e3 : (((adelicSimilitude y : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).map f =
      f ((adelicSimilitude y : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix Rank.r (Fv F (UnitaryLift.cP w)) := by
    rw [← hS]; ext i j; simp
  rw [e3] at e
  show y.1.val.map f = _
  rw [e2, e, Matrix.mul_smul, sq]
variable {c : UnitaryPELSetting F} {a n : ℕ} {w : Pl F}
theorem prodAt_principalLevel_of_good (hG : Good c a (max n 3) w) (jl : GL (Fin (2 * Rank.r)) (Fv F w) →* IwahoriModel.VH.UUa F) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w jl) :
    ProdAt (epsMap.comp jl) (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) (principalLevel c n) := by
  have hself : ∀ g, locAt w (jl g).1 = g := hj.self
  have int1 : ∀ g ∈ UnitarySimilitudeShimura.KOs w (2 * Rank.r), ∀ i j, (jl g).1.val i j ∈ locInt F w := fun g hg =>
    (loc_int_iff w _).2 (by rw [hself]; exact ((UnitarySimilitudeShimura.B1.mem_integralGL₂ w (2 * Rank.r)).1 hg).1)
  have int2 : ∀ g ∈ UnitarySimilitudeShimura.KOs w (2 * Rank.r), ∀ i j, (jl g).1.val i j ∈ locInt F (UnitaryLift.cP w) := fun g hg i j => by
    have := conj_int (jl g⁻¹) w (int1 _ (inv_mem hg)) i j
    rwa [map_inv, inv_inv] at this
  have oth : ∀ g p, p ≠ w → p ≠ UnitaryLift.cP w → ∀ i j,
      AutomorphicRepresentationsGL.ev p (((jl g).1.val - (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) i j) = 0 := fun g p hp hp' i j => by
    have e0 : locAt p (jl g).1 = 1 := hj.other g p hp hp'
    have e1 := loc_val p (jl g).1 (IwahoriModel.VH.ix4 i) (IwahoriModel.VH.ix4 j)
    rw [e0, Units.val_one, one_ev, IwahoriModel.VH.ix4.symm_apply_apply, IwahoriModel.VH.ix4.symm_apply_apply] at e1
    rw [Matrix.sub_apply, map_sub, ← e1, sub_self]
  have key : ∀ g ∈ UnitarySimilitudeShimura.KOs w (2 * Rank.r), IsOneModOnLattice c (max n 3) (jl g).1.val := fun g hg =>
    hG.isOneModOnLattice_of_integral_of_eq_one_away (int1 g hg) (int2 g hg) (oth g)
  have inv1 : ∀ x ∈ principalLevel c n, ∀ i j, (x : GUa F).1.val i j ∈ locInt F w := fun x hx i j =>
    hG.int_of ((mem_principalLevel_iff c n x).1 hx).1 i j
  have mkO : ∀ x ∈ principalLevel c n, locAt w (x : GUa F).1 ∈ UnitarySimilitudeShimura.KOs w (2 * Rank.r) := fun x hx => by
    refine (UnitarySimilitudeShimura.B1.mem_integralGL₂ w (2 * Rank.r)).2 ⟨(loc_int_iff w _).1 (inv1 x hx), ?_⟩
    rw [← map_inv]
    exact (loc_int_iff w _).1 (inv1 x⁻¹ (inv_mem hx))
  refine ⟨fun g => ⟨fun hx => ?_, fun hg => ?_⟩, fun x hx => ?_⟩
  · have := mkO (epsMap (jl g)) hx
    rwa [show locAt w (epsMap (jl g)).1 = g from hself g] at this
  · refine (mem_principalLevel_iff c n _).2 ⟨Stb_of (key g hg) (key g⁻¹ (inv_mem hg)) ?_, key g hg⟩
    rw [map_inv]
    exact (jl g).1.inv_mul
  · refine ⟨_, mkO x hx, fun g => Subtype.ext (comm_of_loc fun p => ?_)⟩
    set k := locAt w x.1 with hk
    set y : GUa F := x * (epsMap (jl k))⁻¹ with hy
    have hyw : ArithmeticGroupCohomology.localComponentGL w y.1 = 1 := by
      have e : locAt w y.1 = 1 := by
        show locAt w (x.1 * ((jl k).1)⁻¹) = 1
        rw [map_mul, map_inv, hself, ← hk, mul_inv_cancel]
      exact IwahoriModel.VH.reindexGL₃.injective (e.trans (map_one _).symm)
    by_cases h1 : p = w
    · subst h1
      show ArithmeticGroupCohomology.localComponentGL p y.1 * _ = _ * ArithmeticGroupCohomology.localComponentGL p y.1
      rw [hyw, one_mul, mul_one]
    by_cases h2 : p = UnitaryLift.cP w
    · subst h2
      obtain ⟨s, hs⟩ := scalar_conj w y hyw
      show ArithmeticGroupCohomology.localComponentGL _ y.1 * _ = _ * ArithmeticGroupCohomology.localComponentGL _ y.1
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · have e : ArithmeticGroupCohomology.localComponentGL p (jl g).1 = 1 := IwahoriModel.VH.reindexGL₃.injective ((hj.other g p h1 h2).trans (map_one _).symm)
      show _ * ArithmeticGroupCohomology.localComponentGL p (jl g).1 = ArithmeticGroupCohomology.localComponentGL p (jl g).1 * _
      rw [e, one_mul, mul_one]
theorem norm_unit {l t : ℕ} (hl : l.Prime) (hd : ¬ l ∣ t) (w : Pl F) (hw : (l : 𝓞 F) ∈ w.asIdeal) :
    ‖(t : Fv F w)‖ = 1 := by
  refine norm_one_of_not_mem fun ht => ?_
  have hc : IsCoprime (l : ℤ) (t : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hd)
  obtain ⟨x, y, e⟩ := hc
  have e' : (x : 𝓞 F) * (l : 𝓞 F) + (y : 𝓞 F) * (t : 𝓞 F) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 F) e
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ add_mem (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ ht)))
theorem prodAt_principalLevel_almost_all_primes (c : UnitaryPELSetting F) (n : ℕ) : ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ (w : Pl F)
    (j : GL (Fin (2 * Rank.r)) (Fv F w) →* IwahoriModel.VH.UUa F), (l : 𝓞 F) ∈ w.asIdeal → UnitaryLift.cP w ≠ w → IwahoriModel.VH.IsLocalUnitaryEmbedding w j →
    ProdAt (epsMap.comp j) (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) (principalLevel c n) := by
  obtain ⟨a, ha, hB, hL⟩ := lattice_cmp c
  have h0 : 0 < max n 3 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨(a * max n 3).primeFactors, fun l hl hb w j hw _ hj => prodAt_principalLevel_of_good ⟨ha, h0, hB, hL, ?_⟩ j hj⟩
  refine norm_unit hl (fun hd => hb ?_) w hw
  exact Nat.mem_primeFactors.2 ⟨hl, hd, (mul_pos ha h0).ne'⟩
end LocalProductDecomposition
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace LevelSubgroupEquality
open AdelicSimilitudeCharacter LevelSubgroupConjugation PrincipalLevelCofinal
theorem levelGroup_eq_of_level_eq {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} (i i' : IwahoriModel.SG.Lev D) (hr : i.r = 0)
    (hr' : i'.r = 0) (hn : 0 < i.n) (e : i.n = i'.n) : i.K = i'.K :=
  Subgroup.ext fun δ => by rw [mem_levelGroup_iff_stabilises_and_congr i hr hn, mem_levelGroup_iff_stabilises_and_congr i' hr' (e ▸ hn), e]
end LevelSubgroupEquality
open AdelicSimilitudeCharacter PrincipalLevelCofinal in
def unitarySimilitudeGroupData (c : UnitaryPELSetting F) : UnitarySimilitudeGroupData₂ F where
  Γ := GUq F
  𝒢 := GUa F
  ι := iotaMap
  e := eMap
  ε := epsMap
  e_inj := eMap_inj
  ε_inj := epsMap_inj
  nrm := range_normal
  sq := sq_eq
  K := principalLevel c
  rat := fun _ γ k hk h => RationalLevelSimilitude.rat_level c _ γ k hk h
  cof := fun J m hJ hm => cof_ex c J m hJ hm
  prd := fun n _ => LocalProductDecomposition.prodAt_principalLevel_almost_all_primes c n
open AdelicSimilitudeCharacter PrincipalLevelCofinal LevelSubgroupConjugation in
theorem exists_groups_map_eq_levelGroup (c : UnitaryPELSetting F) : ∃ (g : UnitarySimilitudeGroupData₂ F) (e𝒢 : g.𝒢 ≃* GUa F) (eΓ : g.Γ ≃* GUq F),
    (∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₂ (eΓ γ).1, h⟩) ∧
    ∀ (n t : ℕ) (hn : 4 * Rank.r + 10 ≤ n) (ht : 4 ≤ t), (g.K n).map e𝒢.toMonoidHom = Kof c (principalLevelOfType c.D n t (by omega) ht) := by
  refine ⟨unitarySimilitudeGroupData c, MulEquiv.refl _, MulEquiv.refl _, fun γ => ⟨rat_mem γ, rfl⟩, fun n t hn ht => ?_⟩
  have e : (principalLevelMaxThree c.D n).K = (principalLevelOfType c.D n t (by omega) ht).K :=
    LevelSubgroupEquality.levelGroup_eq_of_level_eq _ _ rfl rfl (lt_of_lt_of_le (by norm_num) (le_max_right n 3)) (max_eq_left (by omega))
  show Subgroup.map _ (Subgroup.map c.eG.toMonoidHom (principalLevelMaxThree c.D n).K) = Subgroup.map c.eG.toMonoidHom _
  rw [e]
  exact Subgroup.map_id _
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel
namespace HeckeMapsEtale
open _root_.IwahoriModel.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem fix_tors (i : Lev D) (M : ℕ) (hM : 0 < M) {a : D.G} (ha : a ∈ (i.full M hM).K) {y : D.V}
    (hy : M • y ∈ D.Λ) : a • y - y ∈ D.Λ := by
  obtain ⟨c, z, hz, e⟩ := D.e_span M (M • y) hM hy
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinv : ∀ v : D.V, (M : ℚ)⁻¹ • (M • v) = v := fun v => by
    rw [← Nat.cast_smul_eq_nsmul ℚ M, smul_smul, inv_mul_cancel₀ hM', one_smul]
  have e' : y = ∑ j, c j • ((M : ℚ)⁻¹ • D.e j) + z := by
    have := congrArg (fun v => (M : ℚ)⁻¹ • v) e
    simp only [hinv, smul_add, Finset.smul_sum] at this
    rw [this]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hfix : ∀ j, a • ((M : ℚ)⁻¹ • D.e j) - (M : ℚ)⁻¹ • D.e j ∈ D.Λ := fun j => by
    have := ha.2.2 (Fin.natAdd i.r j)
    simpa [Lev.full, Fin.append_right] using this
  have hz' : a • z - z ∈ D.Λ := D.Λ.sub_mem ((ha.1 z).2 hz) hz
  have e2 : a • y - y = ∑ j, c j • (a • ((M : ℚ)⁻¹ • D.e j) - (M : ℚ)⁻¹ • D.e j) + (a • z - z) := by
    conv_lhs => rw [e']
    rw [smul_add, Finset.smul_sum]
    simp only [smul_comm a (c _), smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e2]
  exact D.Λ.add_mem (D.Λ.sum_mem fun j _ => zsmul_mem (hfix j) (c j)) hz'

theorem conj_lvl (i : Lev D) (δ : D.G) : ∃ (M : ℕ) (hM : 0 < M), ∀ a ∈ (i.full M hM).K,
    a ∈ i.K ∧ δ⁻¹ * a * δ ∈ i.K := by
  obtain ⟨n₁, h₁, H₁⟩ := D.G_commensurable δ
  obtain ⟨n₂, h₂, H₂⟩ := D.G_commensurable δ⁻¹
  have hn : 0 < i.n := by have := i.hn; omega
  have hR : 0 < i.n * i.m := Nat.mul_pos hn i.hm
  have hM : 0 < i.n * i.m * n₁ * n₂ := Nat.mul_pos (Nat.mul_pos hR h₁) h₂
  refine ⟨_, hM, fun a ha => ⟨⟨ha.1, ha.2.1, fun s => ?_⟩, ?_⟩⟩
  · have := ha.2.2 (Fin.castAdd _ s)
    simpa [Lev.full] using this
  have hn₂ : (n₂ : ℚ) ≠ 0 := by exact_mod_cast h₂.ne'
  have key : ∀ a ∈ (i.full _ hM).K, ∀ y : D.V, (i.n * i.m) • y ∈ D.Λ → (δ⁻¹ * a * δ) • y - y ∈ D.Λ := by
    intro a ha y hy
    let w : D.V := (n₂ : ℚ)⁻¹ • (δ • y)
    have hw : n₂ • w = δ • y := by
      rw [← Nat.cast_smul_eq_nsmul ℚ n₂, smul_smul, mul_inv_cancel₀ hn₂, one_smul]
    have hMw : (i.n * i.m * n₁ * n₂) • w ∈ D.Λ := by
      rw [mul_smul, hw, mul_comm (i.n * i.m) n₁, mul_smul, smul_comm (i.n * i.m) δ y]
      exact H₁ _ hy
    have h1 := fix_tors i _ hM ha hMw
    have e1 : n₂ • δ⁻¹ • (a • w - w) = δ⁻¹ • (a • (n₂ • w) - n₂ • w) := by
      rw [smul_comm n₂ δ⁻¹, smul_sub n₂, smul_comm n₂ a]
    have e2 : (δ⁻¹ * a * δ) • y - y = n₂ • δ⁻¹ • (a • w - w) := by
      rw [e1, hw, smul_sub, inv_smul_smul, mul_smul, mul_smul]
    rw [e2]
    exact H₂ _ h1
  have sub : ∀ a ∈ (i.full _ hM).K, ∀ y ∈ D.Λ, (δ⁻¹ * a * δ) • y ∈ D.Λ := fun a ha y hy => by
    have := D.Λ.add_mem (key a ha y (nsmul_mem hy _)) hy
    rwa [sub_add_cancel] at this
  refine ⟨fun y => ⟨fun h => ?_, sub a ha y⟩, fun j => key a ha _ ?_, fun s => key a ha _ ?_⟩
  · have h2 := sub a⁻¹ ((i.full _ hM).K.inv_mem ha) _ h
    have e : (δ⁻¹ * a⁻¹ * δ) • (δ⁻¹ * a * δ) • y = y := by
      simp [mul_smul]
    rwa [e] at h2
  · have hn' : (i.n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : i.n • (i.n : ℚ)⁻¹ • D.e j = D.e j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ i.n, smul_smul, mul_inv_cancel₀ hn', one_smul]
    rw [mul_comm, mul_smul, e]
    exact nsmul_mem (D.e_mem j) _
  · rw [mul_comm, mul_smul, smul_comm]
    exact nsmul_mem (i.hx s) _

def HeckeMapEtale : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (s₀ : 𝓞 k →+* ℂ)
  (S : Sh i s₀) (S' : Sh i' s₀), Function.Injective s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : ℂ) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ Etale a ∧
    ∀ (p p' : InfiniteLevelPoint D s₀) (u : NaiveModuliObject i' ℂ) (u' : NaiveModuliObject i ℂ) (x : Sp ℂ ⟶ S'.X), Rel δ p p' → IsImageAtLevel i' p u → IsImageAtLevel i p' u' →
      x ≫ S'.c = S'.pt (RingHom.id ℂ) u → x ≫ a ≫ S.c = S.pt (RingHom.id ℂ) u'

theorem bound (δ : D.G) : ∃ M : ℕ, 0 < M ∧ IsUnit (M : ℂ) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ := by
  obtain ⟨n₁, h₁, H₁⟩ := D.G_commensurable δ
  obtain ⟨n₂, h₂, H₂⟩ := D.G_commensurable δ⁻¹
  refine ⟨n₂ * n₁, Nat.mul_pos h₂ h₁, isUnit_iff_ne_zero.2 (by exact_mod_cast (Nat.mul_pos h₂ h₁).ne'),
    fun y hy => ⟨?_, ?_⟩⟩
  · rw [mul_smul]; exact nsmul_mem (H₁ y hy) _
  · rw [mul_comm, mul_smul]; exact nsmul_mem (H₂ y hy) _

theorem step (se : ShEx) (hm : HeckeMapEtale) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) {s₀ : 𝓞 k →+* ℂ}
    (hs : Function.Injective s₀) {i : Lev D} (S : Sh i s₀) {p p' : InfiniteLevelPoint D s₀} {o o' : NaiveModuliObject i ℂ} {δ : D.G}
    (hr : Rel δ p p') (hL : IsImageAtLevel i p o) (hL' : IsImageAtLevel i p' o') {x x' : Sp ℂ ⟶ S.X}
    (hx : x ≫ S.c = S.pt (RingHom.id ℂ) o) (hx' : x' ≫ S.c = S.pt (RingHom.id ℂ) o') (d : ℕ)
    (hd : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d x) : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d x' := by
  obtain ⟨M, hM, hK⟩ := conj_lvl i δ
  obtain ⟨S₂⟩ := HeckeLevelMaps.nonempty_shimuraVarietyModel se hs (i.full M hM)
  obtain ⟨a₁, ha₁, ea₁, pa₁⟩ := hm k D i (i.full M hM) 1 s₀ S S₂ hs (fun a ha => by simpa using (hK a ha).1)
    (bound 1)
  obtain ⟨a₂, ha₂, ea₂, pa₂⟩ := hm k D i (i.full M hM) δ s₀ S S₂ hs (fun a ha => (hK a ha).2) (bound δ)
  obtain ⟨o₂, y, hL₂, hy⟩ := HeckeLevelMaps.lift S₂ hs lc en (RingHom.id ℂ) p
  have c1 : y ≫ a₁ ≫ S.c = S.pt (RingHom.id ℂ) o :=
    pa₁ p p o₂ o y ((rc k D ℂ _).1 p) hL₂ hL hy
  have c2 : y ≫ a₂ ≫ S.c = S.pt (RingHom.id ℂ) o' := pa₂ p p' o₂ o' y hr hL₂ hL' hy
  have := HeckeLevelMaps.mono_c S
  have e1 : x = y ≫ a₁ := (cancel_mono S.c).1 (by rw [hx, Category.assoc, c1])
  have e2 : x' = y ≫ a₂ := (cancel_mono S.c).1 (by rw [hx', Category.assoc, c2])
  have := (HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S).2
  rw [e1] at hd
  rw [e2]
  exact _root_.UnitaryShimuraModels.LevelGroupFixedPoints.isSmoothOfDimAt_transfer a₁ a₂ ha₁ ha₂ y d hd

end HeckeMapsEtale
end IwahoriModel
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel
structure SmoothnessHypotheses : Prop where
  se : IwahoriModel.SG.ShEx
  hm : HeckeMapsEtale.HeckeMapEtale
  lc : IwahoriModel.SG.LevelStructureCalculus
  en : IwahoriModel.SG.Entry
  rc : IwahoriModel.SG.RelCalc
  ue : ComplexPointsUniformised
  us : UniformisationSurjective
  ui : UnIff
  uh : UniformisationHolomorphicLift
namespace SmoothnessAlongAction
open _root_.IwahoriModel.SG
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (H : SmoothnessHypotheses) {c : UnitaryPELSetting F} {i : Lev c.D}
  (S : Sh i c.sC)
include H

omit H in
theorem specMap_id_complex : EtaleCohomologyTheory.specMapOfRingHom₂ (RingHom.id ℂ) = 𝟙 (EtaleCohomologyTheory.Sp ℂ) := by simp [EtaleCohomologyTheory.specMapOfRingHom₂]

theorem ex {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (x : GUa F) : ∃ y, PtOf c i S Z x y := by
  obtain ⟨p, hp⟩ := H.us F c Z x hZ
  obtain ⟨o, y, hL, hy⟩ := HeckeLevelMaps.lift S c.sC_inj H.lc H.en (RingHom.id ℂ) p
  exact ⟨y, (HeckeLevelMaps.ovr S (RingHom.id ℂ) o y hy).trans specMap_id_complex, p, o, hL, hp, hy⟩

theorem surj (hU : UnitaryLift.Unr F) (y : EtaleCohomologyTheory.Sp ℂ ⟶ S.X) (hy : y ≫ S.f = 𝟙 _) :
    ∃ Z x, UnitaryCusps.IsNeg Z ∧ PtOf c i S Z x y := by
  obtain ⟨o, p, e, hL⟩ := HeckeLevelMaps.pts S c.sC_inj H.lc (RingHom.id ℂ) y (hy.trans specMap_id_complex.symm)
  obtain ⟨Z, x, hZ, hu⟩ := H.ue F c p hU
  exact ⟨Z, x, hZ, hy, p, o, hL, hu, e.symm⟩

theorem same_iff {Z Z' : UnitaryCusps.InfiniteFrame F} {x x' : GUa F} {y y' : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hZ : UnitaryCusps.IsNeg Z)
    (hZ' : UnitaryCusps.IsNeg Z') (h : PtOf c i S Z x y) (h' : PtOf c i S Z' x' y') :
    y = y' ↔ ∃ a ∈ i.K, ∃ γ ∈ GUq F, (∃ g : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct g ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) g) ∧
      x'.1 = rationalToAdelicGL₂ γ * x.1 * (c.eG a).1 := by
  obtain ⟨-, p, o, hL, hu, hy⟩ := h
  obtain ⟨-, p', o', hL', hu', hy'⟩ := h'
  have hc := (H.lc c.k c.D ℂ _ i (HeckeLevelMaps.isUnit_map_discriminant c.sC_inj (RingHom.id ℂ))).2.2 p p' o o' hL hL'
  have := HeckeLevelMaps.mono_c S
  constructor
  · rintro rfl
    obtain ⟨a, ha, hr⟩ := hc.1 ((S.pt_iff (RingHom.id ℂ) o o').1 (hy.symm.trans hy'))
    exact ⟨a, ha, (H.ui F c p p' Z Z' x x' a hZ hZ' hu hu').1 hr⟩
  · rintro ⟨a, ha, hr⟩
    have hi := hc.2 ⟨a, ha, (H.ui F c p p' Z Z' x x' a hZ hZ' hu hu').2 hr⟩
    exact (cancel_mono S.c).1 (by rw [hy, hy', (S.pt_iff (RingHom.id ℂ) o o').2 hi])

theorem sm {Z Z' : UnitaryCusps.InfiniteFrame F} {x x' : GUa F} {y y' : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hZ : UnitaryCusps.IsNeg Z)
    (hZ' : UnitaryCusps.IsNeg Z') (h : PtOf c i S Z x y) (h' : PtOf c i S Z' x' y') (δ : c.D.G) (γ : GUq F)
    (g : UnitaryCusps.PlacewiseMatrix F) (hg : UnitaryCusps.placeDetProduct g ≠ 0) (e : Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.1.val Z) g)
    (ex : x'.1 = rationalToAdelicGL₂ γ.1 * x.1 * (c.eG δ).1) (d : ℕ) (hd : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y) :
    _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y' := by
  obtain ⟨-, p, o, hL, hu, hy⟩ := h
  obtain ⟨-, p', o', hL', hu', hy'⟩ := h'
  have hr := (H.ui F c p p' Z Z' x x' δ hZ hZ' hu hu').2 ⟨γ.1, γ.2, ⟨g, hg, e⟩, ex⟩
  exact HeckeMapsEtale.step H.se H.hm H.lc H.en H.rc c.sC_inj S hr hL hL' hy hy' d hd

theorem smoothAt_iff_of_rational_translate {Z Z' : UnitaryCusps.InfiniteFrame F} {x x' : GUa F} {y y' : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hZ : UnitaryCusps.IsNeg Z)
    (hZ' : UnitaryCusps.IsNeg Z') (h : PtOf c i S Z x y) (h' : PtOf c i S Z' x' y') (δ : c.D.G) (γ : GUq F)
    (g : UnitaryCusps.PlacewiseMatrix F) (hg : UnitaryCusps.placeDetProduct g ≠ 0) (e : Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.1.val Z) g)
    (ex : x'.1 = rationalToAdelicGL₂ γ.1 * x.1 * (c.eG δ).1) (d : ℕ) :
    _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y ↔ _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y' := by
  obtain ⟨-, p, o, hL, hu, hy⟩ := h
  obtain ⟨-, p', o', hL', hu', hy'⟩ := h'
  have hr := (H.ui F c p p' Z Z' x x' δ hZ hZ' hu hu').2 ⟨γ.1, γ.2, ⟨g, hg, e⟩, ex⟩
  have hr' := (H.rc c.k c.D ℂ c.sC).2.2.1 δ p p' hr
  exact ⟨HeckeMapsEtale.step H.se H.hm H.lc H.en H.rc c.sC_inj S hr hL hL' hy hy' d,
    HeckeMapsEtale.step H.se H.hm H.lc H.en H.rc c.sC_inj S hr' hL' hL hy' hy d⟩

end SmoothnessAlongAction
end IwahoriModel
end
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace CongruenceSubgroupLevel
open AdelicSimilitudeCharacter LevelSubgroupConjugation
variable {c : UnitaryPELSetting F}
def levelWithoutTorsionPoints (i : IwahoriModel.SG.Lev c.D) : IwahoriModel.SG.Lev c.D :=
  ⟨i.n, i.t, 0, i.m, Fin.elim0, i.hn, i.ht, i.hm, fun s => s.elim0⟩
def fullProductLevel (i : IwahoriModel.SG.Lev c.D) : IwahoriModel.SG.Lev c.D :=
  ⟨i.n * i.m, i.t, 0, i.m, Fin.elim0, i.hn.trans (Nat.le_mul_of_pos_right _ i.hm), i.ht, i.hm, fun s => s.elim0⟩
theorem levelGroup_le_levelWithoutTorsionPoints (i : IwahoriModel.SG.Lev c.D) : i.K ≤ (levelWithoutTorsionPoints i).K := fun _ h => ⟨h.1, h.2.1, fun s => s.elim0⟩
theorem nsmul_cancel {V : Type*} [AddCommGroup V] [Module ℚ V] {m : ℕ} (hm : 0 < m) {a b : V} (h : m • a = m • b) :
    a = b := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ m] at h
  exact smul_right_injective _ hm' h
theorem fullProductLevel_levelGroup_le (i : IwahoriModel.SG.Lev c.D) (hn : 0 < i.n) : (fullProductLevel i).K ≤ i.K := by
  intro δ h
  have hp : 0 < (fullProductLevel i).n := Nat.mul_pos hn i.hm
  have h' := (mem_levelGroup_iff_stabilises_and_congr (fullProductLevel i) rfl hp δ).1 h
  refine ⟨h.1, fun j => ?_, fun s => ?_⟩
  · have hw : i.m • (((i.n * i.m : ℕ) : ℚ)⁻¹ • c.D.e j) = (i.n : ℚ)⁻¹ • c.D.e j := by
      have h0 : (i.m : ℚ) ≠ 0 := by exact_mod_cast i.hm.ne'
      have h1 : (i.n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      congr 1
      push_cast
      field_simp
    rw [← hw, smul_comm, ← smul_sub]
    exact nsmul_mem (h.2.1 j) _
  · obtain ⟨z, hz, e⟩ := h'.2 _ (i.hx s)
    have : δ • i.x s - i.x s = i.n • z := by
      refine nsmul_cancel i.hm ?_
      rw [smul_sub, smul_comm i.m δ, e]
      show (i.n * i.m) • z = _
      rw [mul_comm, mul_smul]
    rw [this]
    exact nsmul_mem hz _
end CongruenceSubgroupLevel
open AdelicLatticeRationalPoints CongruenceSubgroupLevel in
theorem arith_stabiliser_at_level : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (x : GUa F),
    UnitaryLift.Unr F → 4 * Rank.r + 10 ≤ i.n → UnitaryCusps.Arith (arithmeticStabilizer c i x) (rationalLatticeModule c x) i.n := by
  intro F _ _ _ c i x _ hn
  have hn0 : 0 < i.n := by omega
  refine ⟨?_, fg_core c x, span_core c x, by omega, by omega, ?_, i.n * i.m, Nat.mul_pos hn0 i.hm, ?_⟩
  · rintro γ ⟨hγ, k, hk, e⟩
    exact uni_core hγ hk e
  · rintro γ ⟨-, k, hk, e⟩ v hv
    obtain ⟨y, hy, e'⟩ := lev_core (i := levelWithoutTorsionPoints i) rfl hn0
      (show k ∈ AdelicSimilitudeCharacter.kLevel c (levelWithoutTorsionPoints i) from Subgroup.map_mono (levelGroup_le_levelWithoutTorsionPoints i) hk) e (mem_span.1 hv)
    exact ⟨y, mem_span.2 hy, e'⟩
  · intro γ hu h
    obtain ⟨h1, k, hk, e⟩ := cong_core (i := fullProductLevel i) rfl (Nat.mul_pos hn0 i.hm) hu fun y hy => by
      obtain ⟨y', hy', e'⟩ := h y (Submodule.subset_span hy)
      exact ⟨y', mem_span.1 hy', e'⟩
    exact ⟨h1, k, Subgroup.map_mono (fullProductLevel_levelGroup_le i hn0) hk, e⟩
end IwahoriModel
end
end
