import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.IntegralPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.CoefficientExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.AlgebraicInvariants
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace RefinedPointConjugation₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem conj_eq {H : Subgroup (Γ p)} {β : GL (Fin N) (Qp p)} {r r' : LRep p N}
    (hc : ∀ h ∈ H, (r' h).val * β.val = β.val * (r h).val) : ∀ h ∈ H, r' h = β * r h * β⁻¹ := by
  intro h hh
  apply Units.ext
  have e := hc h hh
  simp only [Units.val_mul]
  rw [← e, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

theorem crys_conj {H : Subgroup (Γ p)} {β : GL (Fin N) (Qp p)} {r r' : LRep p N} (hH : IsOpen (H : Set (Γ p)))
    (hc : ∀ h ∈ H, (r' h).val * β.val = β.val * (r h).val) : Crys H r → Crys H r' :=
  ((PadicHodge.local_admissibility_laws p).res N H H r r' β 1 hH (fun g hg => by simpa using hg)
    (fun g hg => by simpa using conj_eq hc g hg)).1

theorem deRhamBasis_of_conj {H : Subgroup (Γ p)} {β : GL (Fin N) (Qp p)} {r r' : LRep p N} (hH : IsOpen (H : Set (Γ p)))
    (hc : ∀ h ∈ H, (r' h).val * β.val = β.val * (r h).val) (hr : IsRepL H r) (δ : Γ p) (w : Fin N → ℤ) :
    PhiModuleTheory.T.DBs r δ w → PhiModuleTheory.T.DBs r' δ w := by
  intro hd
  exact (PhiModuleTheory.T.deRhamBasis_laws p).res N H r r' β 1 δ w hH (fun g hg => by simpa using conj_eq hc g hg) ⟨H, hr⟩
    (by simpa using hd)

theorem map_algebraMap_mul_map {X : Matrix (Fin N) (Fin N) (Qp p)} {W : Matrix (Fin N) (Fin N) (EichlerShimuraIwahori.BQ p)}
    (F : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) :
    (X.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * W).map F = X.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * W.map F := by
  calc (X.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * W).map F
      = (X.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * W).map (F : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p) := rfl
    _ = (X.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).map (F : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p) * W.map (F : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p) :=
        Matrix.map_mul
    _ = _ := by
        congr 1
        ext a b
        simp only [Matrix.map_apply]
        exact F.commutes _

theorem gl_map_val (β : GL (Fin N) (Qp p)) :
    (Matrix.GeneralLinearGroup.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) β).val = β.val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) :=
  rfl

theorem frobeniusMatrix_of_conj {H : Subgroup (Γ p)} {β : GL (Fin N) (Qp p)} {r r' : LRep p N}
    (hc : ∀ h ∈ H, (r' h).val * β.val = β.val * (r h).val) (f : ℕ) (A : Matrix (Fin N) (Fin N) (Qp p)) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H r f A → EichlerShimuraIwahori.HasFrobeniusMatrix H r' f A := by
  rintro ⟨W, hW, hφ⟩
  refine ⟨Matrix.GeneralLinearGroup.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) β * W, fun g hg => ?_, ?_⟩
  · have e := hW g hg
    have e2 := hc g hg
    simp only [act, Units.val_mul, gl_map_val] at e ⊢
    rw [map_algebraMap_mul_map (algClosureTensorMap (σB g)), ← mul_assoc, ← Matrix.map_mul, e2, Matrix.map_mul, mul_assoc, e]
  · simp only [Units.val_mul, gl_map_val]
    rw [← AlgHom.coe_pow, map_algebraMap_mul_map, AlgHom.coe_pow, hφ, mul_assoc]

theorem exists_fld (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (β : GL (Fin N) (Qp p)) :
    ∃ E' : PadicCoeffField p, FiniteDimensional ℚ_[p] E' ∧ E ≤ E' ∧ ∀ s t, β.val s t ∈ E' ∧ (β⁻¹).val s t ∈ E' := by
  let S : Set (Qp p) := Set.range (fun q : Fin N × Fin N => β.val q.1 q.2) ∪
    Set.range (fun q : Fin N × Fin N => (β⁻¹).val q.1 q.2)
  have hS : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨E ⊔ IntermediateField.adjoin ℚ_[p] S, IntermediateField.finiteDimensional_sup _ _, le_sup_left,
    fun s t => ⟨?_, ?_⟩⟩
  · exact (le_sup_right : IntermediateField.adjoin ℚ_[p] S ≤ _)
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨(s, t), rfl⟩))
  · exact (le_sup_right : IntermediateField.adjoin ℚ_[p] S ≤ _)
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨(s, t), rfl⟩))

theorem conj_mem {E : PadicCoeffField p} {X Y M : Matrix (Fin N) (Fin N) (Qp p)} (hX : ∀ s t, X s t ∈ E)
    (hY : ∀ s t, Y s t ∈ E) (hM : ∀ s t, M s t ∈ E) (s t : Fin N) : (X * M * Y) s t ∈ E := by
  simp only [Matrix.mul_apply]
  exact sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (hX _ _) (hM _ _)) (hY _ _)

theorem one_of_rep {H : Subgroup (Γ p)} {r : LRep p N} (hm : ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b) :
    r 1 = 1 := by
  have e := hm 1 H.one_mem 1 H.one_mem
  rw [one_mul] at e
  exact mul_left_cancel (a := r 1) (by rw [← e, mul_one])

theorem inv_of_rep {H : Subgroup (Γ p)} {r : LRep p N} (hm : ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b)
    {g : Γ p} (hg : g ∈ H) : (r g)⁻¹ = r g⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← hm g hg _ (H.inv_mem hg), mul_inv_cancel, one_of_rep hm])

theorem repF_conj {H : Subgroup (Γ p)} {β : GL (Fin N) (Qp p)} {r r' : LRep p N}
    (hc : ∀ h ∈ H, (r' h).val * β.val = β.val * (r h).val) (hi : ∀ h ∈ H, ∀ s t, ‖(r' h).val s t‖ ≤ 1)
    (hr' : IsRepL H r') : Classicality.IsIntegralRepOverFiniteExt H r → Classicality.IsIntegralRepOverFiniteExt H r' := by
  rintro ⟨_, _, E, hE, hmem⟩
  obtain ⟨E', hE', hle, hβ⟩ := exists_fld E β
  refine ⟨hr', fun g hg s t => ⟨hi g hg s t, ?_⟩, E', hE', fun g hg s t => ?_⟩
  · rw [inv_of_rep hr'.2.1 hg]
    exact hi _ (H.inv_mem hg) s t
  · rw [conj_eq hc g hg]
    exact conj_mem (fun a b => (hβ a b).1) (fun a b => (hβ a b).2) (fun a b => hle (hmem g hg a b)) s t

theorem refPt_conj {H : Subgroup (Γ p)} {β : GL (Fin N) (Qp p)} {r r' : LRep p N} (hH : IsOpen (H : Set (Γ p)))
    (hc : ∀ h ∈ H, (r' h).val * β.val = β.val * (r h).val) (hi : ∀ h ∈ H, ∀ s t, ‖(r' h).val s t‖ ≤ 1)
    {f : ℕ} {W : Γ p → Fin N → ℤ} {α : Fin N → Qp p} : Classicality.IsRefinedCrystallinePoint H f W α r → Classicality.IsRefinedCrystallinePoint H f W α r' := by
  rintro ⟨hF, hC, hD, hα, A, hA, hP⟩
  have hC' := crys_conj hH hc hC
  exact ⟨repF_conj hc hi hC'.1 hF, hC', fun δ => ⟨(hD δ).1, deRhamBasis_of_conj hH hc hC.1 δ _ (hD δ).2⟩, hα, A,
    frobeniusMatrix_of_conj hc f A hA, hP⟩

end
end RefinedPointConjugation₂
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge Filter

namespace PeriodModule
namespace LimitPointConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem norm_conj_le (B C X : Matrix (Fin N) (Fin N) (Qp p)) {ε : ℝ} (hX : ∀ i j, ‖X i j‖ ≤ ε) (a b : Fin N) :
    ‖(B * X * C) a b‖ ≤ (∑ a', ∑ b', ∑ i, ∑ j, ‖B a' i‖ * ‖C j b'‖) * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hX a a)
  have h1 : ‖(B * X * C) a b‖ ≤ (∑ i, ∑ j, ‖B a i‖ * ‖C j b‖) * ε := by
    simp only [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    calc ‖∑ i, B a i * X i j‖ * ‖C j b‖ ≤ (∑ i, ‖B a i‖ * ε) * ‖C j b‖ := by
          refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
            (norm_nonneg _)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hX i j) (norm_nonneg _)
      _ = ∑ i, ‖B a i‖ * ‖C j b‖ * ε := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, ‖B a i‖ * ‖C j b‖) * ε := by rw [Finset.sum_mul]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hε)
  have e1 : (∑ i, ∑ j, ‖B a i‖ * ‖C j b‖) ≤ ∑ b', ∑ i, ∑ j, ‖B a i‖ * ‖C j b'‖ :=
    Finset.single_le_sum (f := fun b' => ∑ i, ∑ j, ‖B a i‖ * ‖C j b'‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.mem_univ b)
  refine e1.trans ?_
  exact Finset.single_le_sum (f := fun a' => ∑ b', ∑ i, ∑ j, ‖B a' i‖ * ‖C j b'‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.mem_univ a)

theorem limPts_conj {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {β : GL (Fin N) (Qp p)} {f : ℕ}
    {T : Finset (Γ p)} {π : Γ p → Qp p} {m M : ℕ} {V V' : Γ p → Matrix (Fin N) (Fin N) (Qp p)}
    {w s : Γ p → Fin N → ℤ} {A : ℕ → Qp p} (hc : ∀ h ∈ H, V' h * β.val = β.val * V h)
    (hi : ∀ h ∈ H, ∀ a b, ‖V' h a b‖ ≤ 1) :
    Classicality.LimPts H f T π m M V w s A → Classicality.LimPts H f T π m M V' w s A := by
  rintro ⟨r, k, α, hk, hR, hU, hA⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ a', ∑ b', ∑ i, ∑ j, ‖β.val a' i‖ * ‖(β⁻¹).val j b'‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hV : ∀ h ∈ H, V' h = β.val * V h * (β⁻¹).val := fun h hh => by
    rw [← hc h hh, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hU' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g ∈ H, ∀ a b,
      ‖(β.val * (r n g).val * (β⁻¹).val) a b - V' g a b‖ ≤ ε := by
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hU (ε / (K + 1)) (by positivity))
    refine eventually_atTop.2 ⟨n₁, fun n hn1 g hg a b => ?_⟩
    have hn := hn₁ n hn1
    rw [hV g hg, ← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine (norm_conj_le _ _ _ (hn g hg) a b).trans ?_
    rw [← hK, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hU' 1 one_pos)
  refine ⟨fun n g => β * r (n + n₀) g * β⁻¹, fun n => k (n + n₀), fun n => α (n + n₀),
    (tendsto_add_atTop_iff_nat n₀).2 hk, fun n => ?_, fun ε hε => ?_, fun i hi' => ?_⟩
  · refine RefinedPointConjugation₂.refPt_conj hH (β := β) (r := r (n + n₀))
      (fun h _ => by rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]) (fun h hh a b => ?_) (hR _)
    have e := hn₀ (n + n₀) (by omega) h hh a b
    simp only [Units.val_mul]
    calc ‖(β.val * (r (n + n₀) h).val * (β⁻¹).val) a b‖
        = ‖((β.val * (r (n + n₀) h).val * (β⁻¹).val) a b - V' h a b) + V' h a b‖ := by rw [sub_add_cancel]
      _ ≤ max ‖(β.val * (r (n + n₀) h).val * (β⁻¹).val) a b - V' h a b‖ ‖V' h a b‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le e (hi h hh a b)
  · obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hU' ε hε)
    exact eventually_atTop.2 ⟨n₁, fun n hn g hg a b => by
      simpa only [Units.val_mul] using hn₁ (n + n₀) (by omega) g hg a b⟩
  · exact (tendsto_add_atTop_iff_nat n₀).2 (hA i hi')

end
end LimitPointConjugation

theorem refConj (p : ℕ) [Fact p.Prime] : RefinedPointFrameIndependent p := by
  intro H f N β hH
  exact ⟨fun W α r r' hc hi => RefinedPointConjugation₂.refPt_conj hH hc hi,
    fun T π m M V V' w s A hc hi => LimitPointConjugation.limPts_conj hH hc hi⟩
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace IntegralRepConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem val_unit_matrix_eq_map {E' : PadicCoeffField p} {m : ℕ} (V : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E')) {g : Γ p}
    (hu : IsUnit (V g).det) : (mL V g).val = (V g).map (PadicHodge.OE E').val := by
  simp only [mL, dif_pos hu]
  rfl

theorem isRepL_conj {N : ℕ} {H : Subgroup (Γ p)} {β : GL (Fin N) (Qp p)} {r r' : LRep p N}
    (hc : ∀ h ∈ H, (r' h).val * β.val = β.val * (r h).val) (hr : IsRepL H r) : IsRepL H r' := by
  obtain ⟨hH, hm, hcont⟩ := hr
  refine ⟨hH, fun a ha b hb => ?_, ?_⟩
  · rw [RefinedPointConjugation₂.conj_eq hc a ha, RefinedPointConjugation₂.conj_eq hc b hb, RefinedPointConjugation₂.conj_eq hc _ (H.mul_mem ha hb), hm a ha b hb]
    group
  · have e : Set.EqOn (fun g => β.val * (r g).val * (β⁻¹).val) (fun g => (r' g).val) H := fun g hg => by
      simp only
      rw [RefinedPointConjugation₂.conj_eq hc g hg]
      simp [Units.val_mul]
    exact ((continuousOn_const.mul hcont).mul continuousOn_const).congr e.symm

theorem scale_ex {N : ℕ} (β : GL (Fin N) (Qp p)) :
    ∃ c : ℕ, ∀ s t, ‖(p : Qp p) ^ c * β.val s t‖ ≤ 1 ∧ ‖(p : Qp p) ^ c * (β⁻¹).val s t‖ ≤ 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ s, ∑ t, (‖β.val s t‖ + ‖(β⁻¹).val s t‖) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hp1 : ‖(p : Qp p)‖ < 1 := by
    rw [show (p : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) by simp, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (K + 1) by positivity) hp1
  have hle : ∀ s t, ‖β.val s t‖ + ‖(β⁻¹).val s t‖ ≤ K := fun s t => by
    rw [hK]
    exact (Finset.single_le_sum (f := fun t => ‖β.val s t‖ + ‖(β⁻¹).val s t‖) (fun _ _ => by positivity)
      (Finset.mem_univ t)).trans (Finset.single_le_sum (f := fun s => ∑ t, (‖β.val s t‖ + ‖(β⁻¹).val s t‖))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ s))
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ K → ‖(p : Qp p)‖ ^ c * a ≤ 1 := fun a ha haK => by
    have h1 : ‖(p : Qp p)‖ ^ c * (K + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hc
    nlinarith [pow_nonneg (norm_nonneg (p : Qp p)) c]
  refine ⟨c, fun s t => ⟨?_, ?_⟩⟩ <;> rw [norm_mul, norm_pow]
  · exact key _ (norm_nonneg _) (le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hle s t))
  · exact key _ (norm_nonneg _) (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hle s t))

section int
variable {E' : PadicCoeffField p} {N : ℕ}

def toO (M : Matrix (Fin N) (Fin N) (Qp p)) (hM : ∀ s t, M s t ∈ E' ∧ ‖M s t‖ ≤ 1) :
    Matrix (Fin N) (Fin N) (PadicHodge.OE E') := fun s t => ⟨M s t, hM s t⟩

theorem toIntegralMatrix_map_val (M : Matrix (Fin N) (Fin N) (Qp p)) (hM : ∀ s t, M s t ∈ E' ∧ ‖M s t‖ ≤ 1) :
    (toO M hM).map (PadicHodge.OE E').val = M := rfl

theorem inv_rel (β : GL (Fin N) (Qp p)) (c : ℕ) (B Bi : Matrix (Fin N) (Fin N) (PadicHodge.OE E'))
    (hB : B.map (PadicHodge.OE E').val = (p : Qp p) ^ c • β.val) (hBi : Bi.map (PadicHodge.OE E').val = (p : Qp p) ^ c • (β⁻¹).val) :
    Bi * B = ((p : PadicHodge.OE E') ^ (2 * c)) • (1 : Matrix (Fin N) (Fin N) (PadicHodge.OE E')) := by
  apply Matrix.map_injective (f := (PadicHodge.OE E').val) Subtype.val_injective
  calc (Bi * B).map (PadicHodge.OE E').val = Bi.map (PadicHodge.OE E').val * B.map (PadicHodge.OE E').val :=
        Matrix.map_mul (f := ((PadicHodge.OE E').val : PadicHodge.OE E' →+* Qp p))
    _ = ((p : Qp p) ^ c • (β⁻¹).val) * ((p : Qp p) ^ c • β.val) := by rw [hB, hBi]
    _ = ((p : Qp p) ^ c * (p : Qp p) ^ c) • ((β⁻¹).val * β.val) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((p : Qp p) ^ (2 * c)) • (1 : Matrix (Fin N) (Fin N) (Qp p)) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, ← pow_add, two_mul]
    _ = (((p : PadicHodge.OE E') ^ (2 * c)) • (1 : Matrix (Fin N) (Fin N) (PadicHodge.OE E'))).map (PadicHodge.OE E').val := by
        ext s t
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp

end int

end
end IntegralRepConjugation
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace WedgePeriodConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem wdg_mul_compound_of_intertwine {R : Type} [CommRing R] {m : ℕ} (i : ℕ) {H : Subgroup (Γ p)} {ρ₂ ρ₃ : Γ p → Matrix (Fin m) (Fin m) R}
    {η₂ η₃ : Γ p → Rˣ} (B : Matrix (Fin m) (Fin m) R) (hρ : ∀ h ∈ H, ρ₃ h * B = B * ρ₂ h)
    (hη : ∀ h ∈ H, η₃ h = η₂ h) : ∀ h ∈ H, twistedExteriorPower₂ i ρ₃ η₃ h * cmp i B = cmp i B * twistedExteriorPower₂ i ρ₂ η₂ h := by
  intro h hh
  simp only [twistedExteriorPower₂]
  rw [hη h hh, Matrix.smul_mul, Matrix.mul_smul, ← CauchyBinetCompoundMatrix.cmp_mul, ← CauchyBinetCompoundMatrix.cmp_mul, hρ h hh]

theorem wedgeTwist_map {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (i : ℕ) (f : R →+* S)
    (ρ : Γ p → Matrix (Fin m) (Fin m) R) (η : Γ p → Rˣ) (h : Γ p) :
    (twistedExteriorPower₂ i ρ η h).map f = twistedExteriorPower₂ i (fun γ => (ρ γ).map f) (fun γ => Units.map f.toMonoidHom (η γ)) h := by
  unfold twistedExteriorPower₂
  rw [CompoundMinorVanishing.cmp_map]
  ext s u
  simp [Matrix.map_apply, Matrix.smul_apply]

theorem hasPer_conj {E E₃ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (hE : E ≤ E₃) {H : Subgroup (Γ p)} {m i g : ℕ}
    {k : Sg E → ℕ} {V₂ V₃ : Γ p → Matrix (Sub m i) (Sub m i) (OE E₃)} (B Bi : Matrix (Fin m) (Fin m) (OE E₃))
    (e : ℕ) (hinv : Bi * B = ((p : OE E₃) ^ e) • (1 : Matrix (Fin m) (Fin m) (OE E₃)))
    (hrel : ∀ h ∈ H, V₃ h * cmp i B = cmp i B * V₂ h) {x : Sub m i → BmaxPlusWithCoefficients p (OE E₃)}
    (hx : Per H V₂ (inc hE) g k x) (hx0 : x ≠ 0) : HasPer H V₃ (inc hE) g k :=
  ⟨_, PeriodIntertwinerTransport.per_mul _ hrel hx, PeriodIntertwinerTransport.mulVec_ne (cmp i B) (cmp i Bi) (e * i)
    (by rw [← CauchyBinetCompoundMatrix.cmp_mul, hinv, CompoundMinorVanishing.cmp_smul, CompoundMinorVanishing.cmp_one, ← pow_mul]) hx0⟩

end
end WedgePeriodConjugation
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace RepresentationUnitDet
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem unit_det {R S : Type} [CommRing R] [CommRing S] {m : ℕ} {L : Subgroup G} {ρ : G → Matrix (Fin m) (Fin m) R}
    (hm : ∀ a ∈ L, ∀ b ∈ L, ρ (a * b) = ρ a * ρ b) (h1 : ρ 1 = 1) (x : R →+* S) {a : G} (ha : a ∈ L) :
    IsUnit ((ρ a).map x).det := by
  have e : (ρ a).map x * (ρ a⁻¹).map x = 1 := by
    rw [← Matrix.map_mul, ← hm a ha a⁻¹ (L.inv_mem ha), mul_inv_cancel, h1, Matrix.map_one x (map_zero x) (map_one x)]
  exact Matrix.isUnit_det_of_right_inverse e

end
end RepresentationUnitDet

theorem xConj (p : ℕ) [Fact p.Prime] : RefinedPointConjugationInvariance p := by
  intro E _ m g A A' k P j ρ ρ' η η' kB IsA lo hi y y' β _ _ hρm hρ1 hρ'm hρ'1 hc hη hX
  obtain ⟨E₁, hE₁, x₁, ⟨hfd₁, hv₁⟩, ho₁, hper₁, hdr₁⟩ := hX
  have := hfd₁
  obtain ⟨E₂, x₂, -, ⟨hfd₂, hv₂⟩, -⟩ := finPtEx p E A' y'
  have := hfd₂
  obtain ⟨E₃, hfd₃, h123, hβ⟩ := RefinedPointConjugation₂.exists_fld (E₁ ⊔ E₂) β
  have := hfd₃
  have h13 : E₁ ≤ E₃ := le_sup_left.trans h123
  have hy' : ∀ a, y' a ∈ E₃ := fun a => h123 ((le_sup_right : E₂ ≤ E₁ ⊔ E₂) (hv₂ a ▸ (x₂ a).2.1))
  obtain ⟨c, hcβ⟩ := IntegralRepConjugation.scale_ex β
  have hpc : (p : Qp p) ^ c ∈ E₃ := pow_mem (natCast_mem E₃ p) c
  let B := IntegralRepConjugation.toO ((p : Qp p) ^ c • β.val) (E' := E₃) fun s t =>
    ⟨mul_mem hpc (hβ s t).1, (hcβ s t).1⟩
  let Bi := IntegralRepConjugation.toO ((p : Qp p) ^ c • (β⁻¹).val) (E' := E₃) fun s t =>
    ⟨mul_mem hpc (hβ s t).2, (hcβ s t).2⟩
  have hinv := IntegralRepConjugation.inv_rel β c B Bi rfl rfl
  let x₃ := IntegralPointValues.pointToIntegers A' y' E₃ hy'
  have hres : ∀ h ∈ localGaloisComap j k P, res j h ∈ loc k P := fun h hh => hh
  have hmy' : ∀ a, ((ρ' a).map x₃).map (PadicHodge.OE E₃).val = (ρ' a).map y' := fun a => by ext; rfl
  have hmy : ∀ a, ((ρ a).map x₁).map (PadicHodge.OE E₁).val = (ρ a).map y := fun a => by ext; exact hv₁ _
  refine ⟨E₃, hE₁.trans h13, x₃, ⟨hfd₃, fun a => rfl⟩, fun o => y'.commutes o, fun i hi1 hi2 => ?_,
    fun δ hδ => ?_⟩
  · obtain ⟨z, hz, hz0⟩ := hper₁ i hi1 hi2
    have hz2 := WedgePeriodBaseChange.per_map (integers_isCoefficientRing E₁) (integers_isCoefficientRing E₃) (inc h13) (fun _ _ => rfl) hz
    rw [show (inc h13).comp (inc hE₁) = inc (hE₁.trans h13) from AlgHom.ext fun _ => rfl] at hz2
    refine WedgePeriodConjugation.hasPer_conj (hE₁.trans h13) B Bi (2 * c) hinv (fun h hh => ?_) hz2 (ExactOrderDescent.baseChangePeriodVector_ne_zero h13 hz0)
    erw [WedgePeriodConjugation.wedgeTwist_map i ((inc h13 : OE E₁ →ₐ[ℤ_[p]] OE E₃) : OE E₁ →+* OE E₃)]
    refine WedgePeriodConjugation.wdg_mul_compound_of_intertwine i B (fun h hh => ?_) (fun h hh => ?_) h hh
    · apply Matrix.map_injective (f := (PadicHodge.OE E₃).val) Subtype.val_injective
      have key : (ρ' (res j h)).map y' * ((p : Qp p) ^ c • β.val) = ((p : Qp p) ^ c • β.val) * (ρ (res j h)).map y := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hc _ (hres h hh)]
      ext s t
      have e := congrFun (congrFun key s) t
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
      simpa [CoefficientInclusion.inc_val, hv₁, IntegralPointValues.pointToIntegers_val, IntegralRepConjugation.toO, B, x₃] using e
    · apply Units.ext
      apply Subtype.ext
      change y' ((η' i (res j h) : A'.Rˣ) : A'.R) = ((x₁ ((η i (res j h) : A.Rˣ) : A.R) : PadicHodge.OE E₁) : Qp p)
      rw [hv₁, hη i hi1 hi2 _ (hres h hh)]
  · obtain ⟨hrep, w, hw, hdb⟩ := hdr₁ δ hδ
    have rel : ∀ h ∈ localGaloisComap j k P, (mL (fun γ => (ρ' (res j γ)).map x₃) h).val * β.val =
        β.val * (mL (fun γ => (ρ (res j γ)).map x₁) h).val := fun h hh => by
      rw [IntegralRepConjugation.val_unit_matrix_eq_map _ (RepresentationUnitDet.unit_det hρ'm hρ'1 x₃ (hres h hh)),
        IntegralRepConjugation.val_unit_matrix_eq_map _ (RepresentationUnitDet.unit_det hρm hρ1 x₁ (hres h hh)), hmy', hmy]
      exact hc _ (hres h hh)
    exact ⟨IntegralRepConjugation.isRepL_conj rel hrep, w, hw, RefinedPointConjugation₂.deRhamBasis_of_conj hrep.1 rel hrep δ w hdb⟩

end PeriodModule
end
section

open scoped TensorProduct
open PadicHodge Polynomial PeriodModule.SemistableToCrystallineMap PeriodModule.WedgeCrystallineVector

namespace PeriodModule
namespace TwistedInvariantFixed
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inv_N {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {y : BstTensorQpBar p}
    (hy : ∀ g ∈ U, algClosureTensorMap (σS g) y = y) : nMon y = 0 := by
  have h1 : ∀ g ∈ U, Z.σX g (Z.ΨX y) = Z.ΨX y := fun g hg => by rw [← Z.ΨX_σ, hy g hg]
  have e := Z.X_inv hU h1
  apply SemistableCompatibility.BstInvariantsAlgebraic.psi_inj
  rw [map_zero, Z.ΨX_N, e, derivative_C, neg_zero]

theorem inv_fix (hX : EichlerShimuraIwahori.FixPhi p) {U : Subgroup (Γ p)} {f : ℕ} (hU : IsOpen (U : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides U f)
    {y : BstTensorQpBar p} (hy : ∀ g ∈ U, algClosureTensorMap (σS g) y = y) : (algClosureTensorMap φS ^ f) y = y := by
  have ey := eq_inCris_of_monodromy_eq_zero (inv_N hU hy)
  have hz : ∀ g ∈ U, coeffTensorMap (Qp p) (σB g) (bstToBcris y) = bstToBcris y := fun g hg => inCris_injective (by
    change inCris (algClosureTensorMap (σB g) (bstToBcris y)) = _
    rw [inCris_galois, ← ey, hy g hg])
  have := (hX U f hU hR).1 _ hz
  rw [ey, ← inCris_frobenius_iterate]
  congr 1
  rw [AlgHom.coe_pow]
  exact this

theorem tw_fix (hX : EichlerShimuraIwahori.FixPhi p) {U : Subgroup (Γ p)} {f : ℕ} (hU : IsOpen (U : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides U f)
    {τ : BstTensorQpBar p} (hτ : IsUnit τ) (κ : Γ p → BstTensorQpBar p) (hτσ : ∀ g ∈ U, algClosureTensorMap (σS g) τ = κ g * τ)
    (hτφ : (algClosureTensorMap φS ^ f) τ = (p : BstTensorQpBar p) ^ f * τ) (d : ℕ) {y : BstTensorQpBar p}
    (hy : ∀ g ∈ U, algClosureTensorMap (σS g) y = κ g ^ d * y) : (algClosureTensorMap φS ^ f) y = (p : BstTensorQpBar p) ^ (f * d) * y := by
  set z := y * ((hτ.unit⁻¹ : (BstTensorQpBar p)ˣ) : BstTensorQpBar p) ^ d with hz
  have ez : z * τ ^ d = y := by
    rw [hz, mul_assoc, ← mul_pow, hτ.val_inv_mul, one_pow, mul_one]
  have hzi : ∀ g ∈ U, algClosureTensorMap (σS g) z = z := fun g hg => by
    have hu : IsUnit (algClosureTensorMap (σS g) τ ^ d) := (hτ.map (algClosureTensorMap (σS g))).pow d
    refine hu.mul_left_cancel ?_
    have h1 := hy g hg
    rw [← ez, map_mul, map_pow] at h1
    rw [mul_comm, h1, hτσ g hg]
    ring
  have fz := inv_fix hX hU hR hzi
  rw [← ez, map_mul, map_pow, fz, hτφ]
  ring

end
end TwistedInvariantFixed
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodEmbeddingFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

theorem galoisAction_bcris_one (x : Bcris p) : σB 1 x = x :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := (σB (1 : Γ p)).toRingHom)
    (k := RingHom.id _) (RingHom.ext fun z => by
      change extB (good_σ 1) (cB z) = cB z
      rw [extendBcris_acrisToBcris]
      exact congrArg cB (C_ext acris_eq_zero_of_p_mul_eq_zero₂ (fun _ => C_haus) (eA (good_σ (1 : Γ p))).toRingHom (RingHom.id _)
        (fun y => by simp [eA_aC_eq_aC_map, σA_one]) z))) x

theorem tensorGaloisAction_one₂ (y : EichlerShimuraIwahori.BQ p) : algClosureTensorMap (σB (1 : Γ p)) y = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [algClosureTensorMap, galoisAction_bcris_one]
  | add a b h h' => simp only [map_add, h, h']

theorem tmap_galois_mul (g h : Γ p) (y : EichlerShimuraIwahori.BQ p) : algClosureTensorMap (σB (g * h)) y = algClosureTensorMap (σB g) (algClosureTensorMap (σB h) y) :=
  PadicHodge.W.algClosureTensorMap_mul galois_bcris_mul g h y

theorem tmap_galois_cmap_frobenius (g : Γ p) (y : EichlerShimuraIwahori.BQ p) :
    algClosureTensorMap (σB g) (coeffTensorMap (Qp p) (φB (p := p)) y) = coeffTensorMap (Qp p) (φB (p := p)) (algClosureTensorMap (σB g) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [algClosureTensorMap, coeffTensorMap, galois_frobenius_comm_bcris]
  | add a b h h' => simp only [map_add, h, h']

theorem tensorGaloisAction_frobenius_pow (g : Γ p) (k : ℕ) (y : EichlerShimuraIwahori.BQ p) :
    algClosureTensorMap (σB g) ((coeffTensorMap (Qp p) (φB (p := p)) ^ k) y) = (coeffTensorMap (Qp p) (φB (p := p)) ^ k) (algClosureTensorMap (σB g) y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ, AlgHom.mul_apply, ih, tmap_galois_cmap_frobenius, AlgHom.mul_apply]

def actV (V : Γ p → Matrix ι ι (Qp p)) (g : Γ p) (x : ι → EichlerShimuraIwahori.BQ p) : ι → EichlerShimuraIwahori.BQ p :=
  (V g).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ fun s => algClosureTensorMap (σB g) (x s)

def frobeniusPowVec (k : ℕ) (x : ι → EichlerShimuraIwahori.BQ p) : ι → EichlerShimuraIwahori.BQ p := fun s => (coeffTensorMap (Qp p) (φB (p := p)) ^ k) (x s)

variable {V : Γ p → Matrix ι ι (Qp p)}

theorem vectorAction_mul {H : Subgroup (Γ p)} (hV : ∀ a ∈ H, ∀ b ∈ H, V (a * b) = V a * V b) {a b : Γ p} (ha : a ∈ H)
    (hb : b ∈ H) (x : ι → EichlerShimuraIwahori.BQ p) : actV V (a * b) x = actV V a (actV V b x) := by
  unfold actV
  rw [hV a ha b hb, Matrix.map_mul, ← Matrix.mulVec_mulVec]
  congr 1
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes, tmap_galois_mul]

theorem vectorAction_one [DecidableEq ι] (h1 : V 1 = 1) (x : ι → EichlerShimuraIwahori.BQ p) : actV V 1 x = x := by
  unfold actV
  rw [h1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  funext s
  exact tensorGaloisAction_one₂ _

theorem vectorAction_frobeniusPowVec (g : Γ p) (k : ℕ) (x : ι → EichlerShimuraIwahori.BQ p) : actV V g (frobeniusPowVec k x) = frobeniusPowVec k (actV V g x) := by
  unfold actV frobeniusPowVec
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes, tensorGaloisAction_frobenius_pow]

theorem vectorAction_smul₂ (g : Γ p) (c : EichlerShimuraIwahori.BQ p) (x : ι → EichlerShimuraIwahori.BQ p) : actV V g (c • x) = algClosureTensorMap (σB g) c • actV V g x := by
  unfold actV
  rw [← Matrix.mulVec_smul]
  congr 1
  funext s
  simp [map_mul]

theorem vectorAction_sum {κ : Type} (g : Γ p) (S : Finset κ) (x : κ → ι → EichlerShimuraIwahori.BQ p) :
    actV V g (∑ k ∈ S, x k) = ∑ k ∈ S, actV V g (x k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    unfold actV
    simp only [Finset.sum_empty, Pi.zero_apply, map_zero]
    exact Matrix.mulVec_zero _
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold actV
    rw [← Matrix.mulVec_add]
    congr 1
    funext s
    simp [map_add]

omit [Fintype ι] in
theorem frobeniusPowVec_add (k l : ℕ) (x : ι → EichlerShimuraIwahori.BQ p) : frobeniusPowVec (k + l) x = frobeniusPowVec k (frobeniusPowVec l x) := by
  unfold frobeniusPowVec; funext s; rw [pow_add, AlgHom.mul_apply]

omit [Fintype ι] in
theorem frobeniusPowVec_smul (k : ℕ) (c : EichlerShimuraIwahori.BQ p) (x : ι → EichlerShimuraIwahori.BQ p) :
    frobeniusPowVec k (c • x) = (coeffTensorMap (Qp p) (φB (p := p)) ^ k) c • frobeniusPowVec k x := by
  unfold frobeniusPowVec; funext s; simp [map_mul]

omit [Fintype ι] in
theorem frobeniusPowVec_sum {κ : Type} (k : ℕ) (S : Finset κ) (x : κ → ι → EichlerShimuraIwahori.BQ p) :
    frobeniusPowVec k (∑ j ∈ S, x j) = ∑ j ∈ S, frobeniusPowVec k (x j) := by
  unfold frobeniusPowVec; funext s; simp [map_sum]

def iAinf : Ainf p →+* EichlerShimuraIwahori.BQ p :=
  (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p) (B := Bcris p)).toRingHom.comp
    ((cB (p := p)).toRingHom.comp (aC (p := p)).toRingHom)

theorem iAinf_apply (a : Ainf p) : iAinf a = (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (aC a) := rfl

theorem galoisAction_iAinf (g : Γ p) (a : Ainf p) : algClosureTensorMap (σB g) (iAinf a) = iAinf (σA g a) := by
  simp [iAinf_apply, algClosureTensorMap, σB, extendBcris_acrisToBcris, eA_aC_eq_aC_map]

theorem frobenius_iAinf (a : Ainf p) : coeffTensorMap (Qp p) (φB (p := p)) (iAinf a) = iAinf (φA a) := by
  simp [iAinf_apply, coeffTensorMap, φB, extendBcris_acrisToBcris, eA_aC_eq_aC_map]

theorem frobenius_pow_iAinf (k : ℕ) (a : Ainf p) : (coeffTensorMap (Qp p) (φB (p := p)) ^ k) (iAinf a) = iAinf (φA^[k] a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [pow_succ, AlgHom.mul_apply, frobenius_iAinf, ih, Function.iterate_succ_apply]

end
end PeriodEmbeddingFrobenius
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W

namespace PeriodModule
namespace FrobeniusAveraging
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
open PeriodEmbeddingFrobenius

def frobeniusOrbitSum (f n : ℕ) (c : EichlerShimuraIwahori.BQ p) (v : ι → EichlerShimuraIwahori.BQ p) : ι → EichlerShimuraIwahori.BQ p :=
  ∑ j ∈ Finset.range n, frobeniusPowVec (f * j) (c • v)

omit [Fintype ι] in
theorem sum_frobeniusPowVec_shift {f n : ℕ} {w : ι → EichlerShimuraIwahori.BQ p} (hw : frobeniusPowVec (f * n) w = w) :
    ∑ j ∈ Finset.range n, frobeniusPowVec (f * (j + 1)) w = ∑ j ∈ Finset.range n, frobeniusPowVec (f * j) w := by
  have e1 := Finset.sum_range_succ' (fun j => frobeniusPowVec (f * j) w) n
  have e2 := Finset.sum_range_succ (fun j => frobeniusPowVec (f * j) w) n
  simp only [Nat.mul_zero] at e1
  rw [hw] at e2
  rw [show frobeniusPowVec 0 w = w from funext fun s => by simp [frobeniusPowVec]] at e1
  exact add_right_cancel (e1.symm.trans e2)

omit [Fintype ι] in
theorem phi_avg {f n : ℕ} {c : EichlerShimuraIwahori.BQ p} {v : ι → EichlerShimuraIwahori.BQ p} (h : frobeniusPowVec (f * n) (c • v) = c • v) :
    frobeniusPowVec f (frobeniusOrbitSum f n c v) = frobeniusOrbitSum f n c v := by
  unfold frobeniusOrbitSum
  rw [frobeniusPowVec_sum]
  rw [← sum_frobeniusPowVec_shift h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← frobeniusPowVec_add, mul_add, mul_one, add_comm]

omit [Fintype ι] in
theorem iter_avg {f n : ℕ} {c : EichlerShimuraIwahori.BQ p} {v : ι → EichlerShimuraIwahori.BQ p} (h : frobeniusPowVec (f * n) (c • v) = c • v) (k : ℕ) :
    frobeniusPowVec (f * k) (frobeniusOrbitSum f n c v) = frobeniusOrbitSum f n c v := by
  induction k with
  | zero => funext s; simp [frobeniusPowVec]
  | succ k ih => rw [mul_add, mul_one, add_comm, frobeniusPowVec_add, ih, phi_avg h]

theorem act_avg {V : Γ p → Matrix ι ι (Qp p)} (g : Γ p) (f n k : ℕ) (c : EichlerShimuraIwahori.BQ p) (v : ι → EichlerShimuraIwahori.BQ p)
    (h : actV V g (c • v) = frobeniusPowVec (f * k) (c • v)) : actV V g (frobeniusOrbitSum f n c v) = frobeniusPowVec (f * k) (frobeniusOrbitSum f n c v) := by
  unfold frobeniusOrbitSum
  rw [vectorAction_sum, frobeniusPowVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vectorAction_frobeniusPowVec, h, ← frobeniusPowVec_add, ← frobeniusPowVec_add, add_comm]

omit [Fintype ι] in
theorem kill {f n : ℕ} (n0 : 0 < n) {r : Fl p} (hr : IsFrobeniusPeriodic r)
    (hd : ∀ a b, a < b → b < n → r ^ p ^ (f * a) ≠ r ^ p ^ (f * b)) {v : ι → EichlerShimuraIwahori.BQ p}
    (h : ∀ k < n, frobeniusOrbitSum f n (iAinf (tm r) ^ k) v = 0) : v = 0 := by
  funext s
  let vals : ℕ → EichlerShimuraIwahori.BQ p := fun j => iAinf (tm (r ^ p ^ (f * j)))
  let z : ℕ → EichlerShimuraIwahori.BQ p := fun j => frobeniusPowVec (f * j) v s
  let M : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p) := Matrix.transpose (Matrix.vandermonde fun j : Fin n => vals j)
  have hM : M *ᵥ (fun j : Fin n => z j) = 0 := by
    funext k
    have e := congrFun (h k k.2) s
    unfold frobeniusOrbitSum at e
    rw [Finset.sum_apply, Pi.zero_apply] at e
    rw [Pi.zero_apply, ← e]
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => vals j ^ (k : ℕ) * z j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [vals, z, frobeniusPowVec_smul, Pi.smul_apply, smul_eq_mul, map_pow, frobenius_pow_iAinf, TeichmullerIterateVanishing.iterate_frobenius_teichmuller, ← pow_mul]
  have hFb : ∀ j : ℕ, IsFrobeniusPeriodic (r ^ p ^ (f * j)) := fun j => by
    obtain ⟨n, hn, e⟩ := hr; exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, e]⟩
  have hdet : IsUnit M.det := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun a _ => ?_
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun b hb => ?_
    have hab : (a : ℕ) < b := Fin.lt_def.1 (Finset.mem_Ioi.1 hb)
    simp only [vals]
    rw [← map_sub]
    exact (TeichmullerIterateVanishing.unit_diff (hFb b) (hFb a) (hd a b hab b.2).symm).map _
  have hz : (fun j : Fin n => z j) = 0 := by
    rw [← Matrix.one_mulVec (fun j : Fin n => z j), ← Matrix.nonsing_inv_mul M hdet, ← Matrix.mulVec_mulVec, hM,
      Matrix.mulVec_zero]
  have h0 := congrFun hz ⟨0, n0⟩
  simpa [z, frobeniusPowVec] using h0

end
end FrobeniusAveraging
end PeriodModule
end
