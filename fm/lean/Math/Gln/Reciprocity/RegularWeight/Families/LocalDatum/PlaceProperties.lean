import Gln.Reciprocity.RegularWeight.Families.LocalDatum.ResidueFieldSize
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugateDecompositionGroups
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.PlaceStatements
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.ResidueDegree
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace ChangeOfWeight

theorem placeLocalFacts_holds : T.PlaceLocalFieldTheory := by
  intro l _ E _ L _ _ m LA pa κa D cx hD hL hloc hcx
  refine ⟨fun P hP hl => (PadicHodge.trans l).ex P hP hl, CompletionEmbedding.residueDegree_of_residueFieldCard residueFieldCard_holds l E L LA pa κa hloc, embeddingExtendsToCompletion_holds l E L LA pa κa hloc,
    CompletionEmbedding.repFHolds l E L m LA pa κa D cx hD hL hloc hcx, fun v => ?_⟩
  rw [residueFieldCard_holds l L _ _ LA pa κa hloc v]
  exact NonPolarizableAndCovers.GaloisLinearExtension.exists_residueCard_eq_prime_pow (pa v) ((hloc.mem (pa v)).2 ⟨v, rfl⟩)

end ChangeOfWeight
end
end
section

open PadicHodge
open scoped Matrix Classical

noncomputable section
namespace ChangeOfWeight
namespace FrobeniusCharacterBlock
variable {p : ℕ} [Fact p.Prime]

theorem coe_natpow {E : PadicCoeffField p} (k : ℕ) : (((p : OE E) ^ k : OE E) : Qp p) = (p : Qp p) ^ k := by
  simp

theorem dvd_of_norm {E : PadicCoeffField p} {x : OE E} {k : ℕ} (h : ‖(x : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k) : (p : OE E) ^ k ∣ x := by
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpk : (p : Qp p) ^ k ≠ 0 := pow_ne_zero _ hp
  have hmem : (x : Qp p) / (p : Qp p) ^ k ∈ E := by
    refine div_mem x.2.1 (pow_mem ?_ _)
    exact_mod_cast E.algebraMap_mem (p : ℚ_[p])
  have hn : ‖(x : Qp p) / (p : Qp p) ^ k‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ h (pow_nonneg (norm_nonneg _) _)
  refine ⟨⟨(x : Qp p) / (p : Qp p) ^ k, hmem, hn⟩, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, coe_natpow]
  show (x : Qp p) = (p : Qp p) ^ k * ((x : Qp p) / (p : Qp p) ^ k)
  field_simp

def HasIntegralEntries (H : Subgroup (Γ p)) (E : PadicCoeffField p) {n : ℕ} (ρ : LRep p n) : Prop :=
  ∀ g ∈ H, ∀ s t, ((ρ g).val s t ∈ E ∧ ‖(ρ g).val s t‖ ≤ 1) ∧ (((ρ g)⁻¹).val s t ∈ E ∧ ‖((ρ g)⁻¹).val s t‖ ≤ 1)

def integralMatrixOfEntries (E : PadicCoeffField p) {n : ℕ} (M : Matrix (Fin n) (Fin n) (Qp p)) (hM : ∀ s t, M s t ∈ E ∧ ‖M s t‖ ≤ 1) :
    Matrix (Fin n) (Fin n) (OE E) := Matrix.of fun s t => ⟨M s t, (hM s t).1, (hM s t).2⟩

theorem integralMatrixOfEntries_map (E : PadicCoeffField p) {n : ℕ} (M : Matrix (Fin n) (Fin n) (Qp p)) (hM : ∀ s t, M s t ∈ E ∧ ‖M s t‖ ≤ 1) :
    (integralMatrixOfEntries E M hM).map (OE E).val = M := by
  ext s t; rfl

theorem map_inj (E : PadicCoeffField p) {n : ℕ} {A B : Matrix (Fin n) (Fin n) (OE E)} (h : A.map (OE E).val = B.map (OE E).val) :
    A = B := by
  ext s t
  exact congrFun (congrFun h s) t

theorem map_mul' (E : PadicCoeffField p) {n : ℕ} (A B : Matrix (Fin n) (Fin n) (OE E)) :
    (A * B).map (OE E).val = A.map (OE E).val * B.map (OE E).val :=
  Matrix.map_mul (f := (OE E).val.toRingHom)

theorem map_one' (E : PadicCoeffField p) {n : ℕ} : (1 : Matrix (Fin n) (Fin n) (OE E)).map (OE E).val = 1 :=
  Matrix.map_one _ (by simp) (by simp)

def integralFormGL (H : Subgroup (Γ p)) (E : PadicCoeffField p) {n : ℕ} (ρ : LRep p n) (hρ : HasIntegralEntries H E ρ) (g : Γ p) : GL (Fin n) (OE E) :=
  if hg : g ∈ H then
    { val := integralMatrixOfEntries E (ρ g).val fun s t => (hρ g hg s t).1
      inv := integralMatrixOfEntries E ((ρ g)⁻¹).val fun s t => (hρ g hg s t).2
      val_inv := map_inj E (by rw [map_mul', integralMatrixOfEntries_map, integralMatrixOfEntries_map, map_one', Units.mul_inv])
      inv_val := map_inj E (by rw [map_mul', integralMatrixOfEntries_map, integralMatrixOfEntries_map, map_one', Units.inv_mul]) }
  else 1

theorem integralFormGL_map {H : Subgroup (Γ p)} {E : PadicCoeffField p} {n : ℕ} {ρ : LRep p n} (hρ : HasIntegralEntries H E ρ) {g : Γ p} (hg : g ∈ H) :
    (integralFormGL H E ρ hρ g).val.map (OE E).val = (ρ g).val := by
  simp only [integralFormGL, hg, dite_true]
  exact integralMatrixOfEntries_map E _ _

theorem toL_integralFormGL {H : Subgroup (Γ p)} {E : PadicCoeffField p} {n : ℕ} {ρ : LRep p n} (hρ : HasIntegralEntries H E ρ) {g : Γ p} (hg : g ∈ H) :
    toL (integralFormGL H E ρ hρ) g = ρ g := by
  refine Units.ext ?_
  show (integralFormGL H E ρ hρ g).val.map (OE E).val.toRingHom = _
  exact integralFormGL_map hρ hg

end FrobeniusCharacterBlock
end ChangeOfWeight
end
end
section

open PadicHodge
open scoped Matrix Classical

noncomputable section
namespace ChangeOfWeight
namespace FrobeniusCharacterBlock
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

def Hyp (S : SemistableCompatibility.WeightChangeStepData p n₀ m) (H : Subgroup (Γ p)) (C : Fin n₀ → LRep p m) : Prop :=
  (∀ a, IsRepL H (C a) ∧ IsIntegralRepOn H (C a)) ∧ (∀ a, IsRepL H (SemistableCompatibility.ch1 (S.χ a)) ∧ IsIntegralRepOn H (SemistableCompatibility.ch1 (S.χ a))) ∧
    ∀ a, IsRepL H (SemistableCompatibility.ch1 (S.θ a)) ∧ IsIntegralRepOn H (SemistableCompatibility.ch1 (S.θ a))

theorem hyp_of {S : SemistableCompatibility.WeightChangeStepData p n₀ m} {H : Subgroup (Γ p)} {C : Fin n₀ → LRep p m} {c : ℕ} (h : S.Ok H C c) :
    Hyp S H C :=
  ⟨h.repC, h.repχ, fun a => ⟨(h.th a).1.1.1, (h.th a).1.2.1⟩⟩

theorem sumCharTensor_apply (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) (g : Γ p) (l l' : Fin (n₀ * m)) :
    (SemistableCompatibility.sumCharTensor χ C g).val l l' =
      if (finProdFinEquiv.symm l).1 = (finProdFinEquiv.symm l').1 then
        (χ (finProdFinEquiv.symm l).1 g : Qp p) *
          (C (finProdFinEquiv.symm l).1 g).val (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm l').2
      else 0 := by
  simp [SemistableCompatibility.sumCharTensor, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]

theorem sumCharTensor_mul {H : Subgroup (Γ p)} (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m)
    (hχ : ∀ j, ∀ a ∈ H, ∀ b ∈ H, χ j (a * b) = χ j a * χ j b)
    (hC : ∀ j, ∀ a ∈ H, ∀ b ∈ H, C j (a * b) = C j a * C j b) :
    ∀ a ∈ H, ∀ b ∈ H, SemistableCompatibility.sumCharTensor χ C (a * b) = SemistableCompatibility.sumCharTensor χ C a * SemistableCompatibility.sumCharTensor χ C b := by
  intro a ha b hb
  unfold SemistableCompatibility.sumCharTensor
  rw [← map_mul, ← map_mul]
  congr 1
  congr 1
  funext j
  simp only [Pi.mul_apply]
  rw [hχ j a ha b hb, hC j a ha b hb, map_mul]
  have hc : Commute (Units.map (Matrix.scalar (Fin m) : Qp p →+* Matrix (Fin m) (Fin m) (Qp p)).toMonoidHom (χ j b))
      (C j a) := by
    refine Units.ext ?_
    simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
  generalize Units.map (Matrix.scalar (Fin m) : Qp p →+* Matrix (Fin m) (Fin m) (Qp p)).toMonoidHom (χ j b) = B at hc ⊢
  generalize C j a = A at hc ⊢
  rw [mul_assoc, mul_assoc, ← mul_assoc B, hc.eq, mul_assoc]

theorem continuousOn_sumCharTensor {H : Subgroup (Γ p)} (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m)
    (hχ : ∀ j, ContinuousOn (fun g => (χ j g : Qp p)) H)
    (hC : ∀ j, ContinuousOn (fun g => (C j g).val) H) :
    ContinuousOn (fun g => (SemistableCompatibility.sumCharTensor χ C g).val) H := by
  refine continuousOn_pi.2 fun l => continuousOn_pi.2 fun l' => ?_
  simp only [sumCharTensor_apply]
  split_ifs
  · refine (hχ _).mul ?_
    exact (continuous_apply _ |>.comp (continuous_apply _)).comp_continuousOn (hC _)
  · exact continuousOn_const

section
variable {S : SemistableCompatibility.WeightChangeStepData p n₀ m} {H : Subgroup (Γ p)} {C : Fin n₀ → LRep p m}

theorem chr_mul {ψ : Γ p → (Qp p)ˣ} (h : IsRepL H (SemistableCompatibility.ch1 ψ)) : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b :=
  ((isLocalRep_diagonal_iff.1 h).2 0).1

theorem chr_cont {ψ : Γ p → (Qp p)ˣ} (h : IsRepL H (SemistableCompatibility.ch1 ψ)) : ContinuousOn (fun g => (ψ g : Qp p)) H :=
  ((isLocalRep_diagonal_iff.1 h).2 0).2

theorem chr_norm {ψ : Γ p → (Qp p)ˣ} (h : IsIntegralRepOn H (SemistableCompatibility.ch1 ψ)) {g : Γ p} (hg : g ∈ H) : ‖(ψ g : Qp p)‖ ≤ 1 := by
  simpa [dgL] using h g hg 0 0

theorem chi_mul (hy : Hyp S H C) (k : ℕ) (j : Fin n₀) : ∀ a ∈ H, ∀ b ∈ H, S.chi k j (a * b) = S.chi k j a * S.chi k j b := by
  intro a ha b hb
  simp only [SemistableCompatibility.WeightChangeStepData.chi]
  rw [chr_mul (hy.2.1 j).1 a ha b hb, chr_mul (hy.2.2 j).1 a ha b hb, mul_pow]
  exact mul_mul_mul_comm _ _ _ _

theorem chi_cont (hy : Hyp S H C) (k : ℕ) (j : Fin n₀) : ContinuousOn (fun g => (S.chi k j g : Qp p)) H := by
  simp only [SemistableCompatibility.WeightChangeStepData.chi, Units.val_mul, Units.val_pow_eq_pow_val]
  exact (chr_cont (hy.2.1 j).1).mul ((chr_cont (hy.2.2 j).1).pow k)

theorem chi_norm (hy : Hyp S H C) (k : ℕ) (j : Fin n₀) {g : Γ p} (hg : g ∈ H) : ‖(S.chi k j g : Qp p)‖ ≤ 1 := by
  simp only [SemistableCompatibility.WeightChangeStepData.chi, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow]
  exact mul_le_one₀ (chr_norm (hy.2.1 j).2 hg) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (chr_norm (hy.2.2 j).2 hg))

theorem pt_mul (hy : Hyp S H C) (k : ℕ) : ∀ a ∈ H, ∀ b ∈ H, S.pt C k (a * b) = S.pt C k a * S.pt C k b :=
  sumCharTensor_mul (S.chi k) C (chi_mul hy k) fun j => (hy.1 j).1.2.1

theorem pt_one (hy : Hyp S H C) (k : ℕ) : S.pt C k 1 = 1 := by
  have := pt_mul hy k 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem pt_inv (hy : Hyp S H C) (k : ℕ) {g : Γ p} (hg : g ∈ H) : S.pt C k g⁻¹ = (S.pt C k g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← pt_mul hy k g hg _ (H.inv_mem hg), mul_inv_cancel, pt_one hy k]

theorem pt_cont (hy : Hyp S H C) (k : ℕ) : ContinuousOn (fun g => (S.pt C k g).val) H :=
  continuousOn_sumCharTensor (S.chi k) C (chi_cont hy k) fun j => (hy.1 j).1.2.2

theorem pt_norm (hy : Hyp S H C) (k : ℕ) {g : Γ p} (hg : g ∈ H) (s t : Fin (n₀ * m)) :
    ‖(S.pt C k g).val s t‖ ≤ 1 := by
  simp only [SemistableCompatibility.WeightChangeStepData.pt, sumCharTensor_apply]
  split_ifs
  · rw [norm_mul]
    exact mul_le_one₀ (chi_norm hy k _ hg) (norm_nonneg _) ((hy.1 _).2 g hg _ _)
  · simp

theorem pt_fld (hy : Hyp S H C) (hH : IsOpen (H : Set (Γ p))) (k : ℕ) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, ∀ s t, (S.pt C k g).val s t ∈ E :=
  SemistableCompatibility.FiniteFieldOfDefinition.fld_of hH (fun a ha b hb => by rw [pt_mul hy k a ha b hb, Units.val_mul]) (pt_cont hy k)

theorem hasIntegralEntries_pt (hy : Hyp S H C) (k : ℕ) {E : PadicCoeffField p} (hE : ∀ g ∈ H, ∀ s t, (S.pt C k g).val s t ∈ E) :
    HasIntegralEntries H E (S.pt C k) := by
  intro g hg s t
  refine ⟨⟨hE g hg s t, pt_norm hy k hg s t⟩, ?_⟩
  rw [← pt_inv hy k hg]
  exact ⟨hE _ (H.inv_mem hg) s t, pt_norm hy k (H.inv_mem hg) s t⟩

end
end FrobeniusCharacterBlock
end ChangeOfWeight
end
end
section

open PadicHodge Topology Filter
open scoped Matrix Classical

noncomputable section
namespace ChangeOfWeight
namespace FrobeniusCharacterBlock
variable {p : ℕ} [Fact p.Prime]

theorem integralFormGL_sub {H : Subgroup (Γ p)} {E : PadicCoeffField p} {n : ℕ} {ρ : LRep p n} (hρ : HasIntegralEntries H E ρ) {g : Γ p} (hg : g ∈ H)
    (s t : Fin n) : ((((integralFormGL H E ρ hρ g).val - 1) s t : OE E) : Qp p) = ((ρ g).val - 1) s t := by
  have e := congrFun (congrFun (integralFormGL_map hρ hg) s) t
  have e' : (((integralFormGL H E ρ hρ g).val s t : OE E) : Qp p) = (ρ g).val s t := e
  rw [Matrix.sub_apply, Subalgebra.coe_sub, e', Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem integralFormGL_dvd {H : Subgroup (Γ p)} {E : PadicCoeffField p} {n : ℕ} {ρ : LRep p n} (hρ : HasIntegralEntries H E ρ) {g : Γ p} (hg : g ∈ H)
    {k : ℕ} (h : ∀ s t, ‖((ρ g).val - 1) s t‖ ≤ ‖(p : Qp p)‖ ^ k) (s t : Fin n) :
    (p : OE E) ^ k ∣ ((integralFormGL H E ρ hρ g).val - 1) s t :=
  dvd_of_norm (by rw [integralFormGL_sub hρ hg]; exact h s t)

theorem near_mat {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {n : ℕ} {ρ : LRep p n}
    (hc : ContinuousOn (fun g => (ρ g).val) H) (h1 : ρ 1 = 1) (k : ℕ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ s t, ‖((ρ g).val - 1) s t‖ ≤ ‖(p : Qp p)‖ ^ k := by
  have t := (hc.continuousAt (hH.mem_nhds H.one_mem)).tendsto
  simp only [h1, Units.val_one] at t
  have hr : (0 : ℝ) < ‖(p : Qp p)‖ ^ k :=
    pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) k
  have ev : ∀ᶠ g in 𝓝 (1 : Γ p), ∀ s t, ‖((ρ g).val - 1) s t‖ ≤ ‖(p : Qp p)‖ ^ k := by
    rw [eventually_all]; intro s
    rw [eventually_all]; intro u
    have ts : Tendsto (fun g => (ρ g).val s u) (𝓝 1) (𝓝 ((1 : Matrix (Fin n) (Fin n) (Qp p)) s u)) :=
      (((continuous_apply u).comp (continuous_apply s)).continuousAt.tendsto.comp t :)
    filter_upwards [ts.eventually (Metric.closedBall_mem_nhds _ hr)] with g hg
    simpa [dist_eq_norm, Matrix.sub_apply] using hg
  exact ClassFieldsTheory.LA.ex_open ev

theorem rp_integralFormGL {H H' : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hH' : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H)
    {E : PadicCoeffField p} {n : ℕ} {ρ : LRep p n} (hρ : HasIntegralEntries H E ρ) (hc : ContinuousOn (fun g => (ρ g).val) H) (h1 : ρ 1 = 1)
    (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) :
    PeriodModule.Rp H' (fun g => (integralFormGL H E ρ hρ g).val) where
  op := hH'
  one := map_inj E (by rw [integralFormGL_map hρ H.one_mem, h1, Units.val_one, map_one'])
  mul a ha b hb := map_inj E (by
    rw [integralFormGL_map hρ (H.mul_mem (hle ha) (hle hb)), map_mul', integralFormGL_map hρ (hle ha), integralFormGL_map hρ (hle hb),
      hm a (hle ha) b (hle hb), Units.val_mul])
  cts k := by
    obtain ⟨U, hU, hu⟩ := near_mat hH hc h1 k
    exact ⟨U, hU, fun g hg gH s t => integralFormGL_dvd hρ (hle gH) (hu g hg) s t⟩

end FrobeniusCharacterBlock
end ChangeOfWeight
end
end
section

open PadicHodge
open scoped Matrix Classical

noncomputable section
namespace ChangeOfWeight
namespace FrobeniusCharacterBlock
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem prod_blk (S : SemistableCompatibility.WeightChangeStepData p n₀ m) (i : ℕ) (F : Fin n₀ → Qp p) :
    (∏ l : Fin (n₀ * m), if l.val < i then F (S.blk l) else 1) = ∏ a, F a ^ S.cnt i a := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
    ← Finset.prod_fiberwise (Finset.univ.filter fun l : Fin (n₀ * m) => l.val < i) S.blk]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => F a) (fun l hl => by rw [(Finset.mem_filter.1 hl).2]),
    Finset.prod_const, SemistableCompatibility.WeightChangeStepData.cnt, Finset.filter_filter]

theorem frob_eq (S : SemistableCompatibility.WeightChangeStepData p n₀ m) (k f i : ℕ) :
    (∏ l : Fin (n₀ * m), if l.val < i then S.twistedFrobeniusEigenvalue k l ^ f else 1) =
      (∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) ^ f *
        ∏ a, (S.bθ a ^ f) ^ ((k * S.cnt i a : ℕ) : ℤ) := by
  have e1 : ∀ l : Fin (n₀ * m), (if l.val < i then S.twistedFrobeniusEigenvalue k l ^ f else 1) =
      (if l.val < i then S.β l else 1) ^ f * (if l.val < i then (S.bθ (S.blk l) ^ k) ^ f else 1) := by
    intro l; split_ifs <;> simp [SemistableCompatibility.WeightChangeStepData.twistedFrobeniusEigenvalue, mul_pow]
  rw [Finset.prod_congr rfl fun l _ => e1 l, Finset.prod_mul_distrib, Finset.prod_pow,
    prod_blk S i fun a => (S.bθ a ^ k) ^ f]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [zpow_natCast, ← pow_mul, ← pow_mul, ← pow_mul]
  ring_nf

theorem ew_add_sum_eq_ewt (S : SemistableCompatibility.WeightChangeStepData p n₀ m) (k i : ℕ) :
    S.ew i + ∑ a, ((k * S.cnt i a : ℕ) : ℤ) • S.dθ a = S.shiftedStepWeight k i := by
  funext δ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, SemistableCompatibility.WeightChangeStepData.shiftedStepWeight, Finset.mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem crys_prod (hL : PeriodModule.CrystallineCharacterLaws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {ι : Type} (s : Finset ι)
    {η : Γ p → (OE E)ˣ} {A : Qp p} {e : Γ p → ℤ} (hη : Classicality.IsCrystallineCharacter H f η A e)
    {ψ : ι → Γ p → (OE E)ˣ} {B : ι → Qp p} {d : ι → Γ p → ℤ} (hψ : ∀ a ∈ s, Classicality.IsCrystallineCharacter H f (ψ a) (B a) (d a))
    (n : ι → ℤ) :
    Classicality.IsCrystallineCharacter H f (η * ∏ a ∈ s, ψ a ^ n a) (A * ∏ a ∈ s, B a ^ n a) (e + ∑ a ∈ s, n a • d a) := by
  induction s using Finset.induction_on with
  | empty => simpa using hη
  | insert b s hb ih =>
    have ih' := ih fun a ha => hψ a (Finset.mem_insert_of_mem ha)
    have hb' := hL.zpow _ _ _ _ _ _ (n b) (hψ b (Finset.mem_insert_self b s))
    have := hL.mul _ _ _ _ _ _ _ _ _ ih' hb'
    rw [Finset.prod_insert hb, Finset.prod_insert hb, Finset.sum_insert hb]
    convert this using 1
    · rw [mul_assoc, mul_comm (ψ b ^ n b)]
    · ring
    · abel

end FrobeniusCharacterBlock
end ChangeOfWeight
end
end
