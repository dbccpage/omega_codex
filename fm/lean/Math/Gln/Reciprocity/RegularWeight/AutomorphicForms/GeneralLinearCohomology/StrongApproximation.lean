import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
noncomputable section
namespace AutomorphicCohomology
namespace StrongApproximationBound
variable {E : Type} [Field E] [NumberField E]
theorem ev_alg' (w : Pl E) (x : E) : AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) = toV w x := rfl
theorem approx (C : ℕ) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (hC : C ≠ 0) :
    ∃ q : E, ∀ w, ‖AutomorphicRepresentationsGL.ev w (y - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) q)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (C : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖ := by
  have hC' : (C : E) ≠ 0 := Nat.cast_ne_zero.2 hC
  let c : AutomorphicRepresentationsGL.FiniteAdeles₄ E := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((C : E)⁻¹)
  let s : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := (fun z => c * (y - z)) ⁻¹' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  have ho : IsOpen s := AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul (continuous_const.sub continuous_id))
  have hne : s.Nonempty := ⟨y, by simp [s, (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem]⟩
  obtain ⟨q, hq⟩ := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.exists_mem_open ho hne
  refine ⟨q, fun w => ?_⟩
  have h1 := AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 hq w
  rw [map_mul, norm_mul] at h1
  have ec : ‖AutomorphicRepresentationsGL.ev w c‖ = ‖toV w (C : E)‖⁻¹ := by simp [c, ev_alg', map_inv₀, norm_inv]
  have e : (C : AutomorphicRepresentationsGL.FiniteAdeles₄ E) = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (C : E) := by simp
  have hp : 0 < ‖toV w (C : E)‖ := norm_pos_iff.2 ((map_ne_zero _).2 hC')
  rw [ec] at h1
  rw [e, ev_alg']
  have h2 : ‖AutomorphicRepresentationsGL.ev w (y - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) q)‖ ≤ ‖toV w (C : E)‖ := by
    have := mul_le_mul_of_nonneg_left h1 hp.le
    rwa [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_one] at this
  exact h2
theorem integ (x : E) : (∀ w : Pl E, ‖AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)‖ ≤ 1) ↔ x ∈ (algebraMap (𝓞 E) E).range := by
  constructor
  · intro h
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    have := (SymplecticTransfer.mem_int_iff _).2 (h v)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, ev_alg', AdelicSymplecticBasics.toV] at this
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := v) x]
    exact this
  · rintro ⟨a, rfl⟩ w
    exact SymplecticTransfer.norm_toCompletion_integer_le_one a
end StrongApproximationBound
end AutomorphicCohomology
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
noncomputable section
namespace AutomorphicCohomology
namespace DenominatorNormBounds
variable {E : Type} [Field E] [NumberField E]
theorem natNorm_le (w : Pl E) (n : ℕ) : ‖(n : Fv E w)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ n
theorem natNorm_pos (w : Pl E) {n : ℕ} (h : n ≠ 0) : 0 < ‖(n : Fv E w)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h)
theorem nat_of_int (d : 𝓞 E) (hd : d ≠ 0) : ∃ n : ℕ, n ≠ 0 ∧ ∀ w : Pl E, ‖(n : Fv E w)‖ ≤ ‖toV w (d : E)‖ := by
  refine ⟨Ideal.absNorm (Ideal.span {d}), ?_, fun w => ?_⟩
  · rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hd
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {d}))
    have e : (Ideal.absNorm (Ideal.span {d}) : Fv E w) = toV w ((c : E)) * toV w (d : E) := by
      rw [← map_mul]
      have h' : (c : E) * (d : E) = ((Ideal.absNorm (Ideal.span {d}) : ℕ) : E) := by
        have := congrArg (fun z : 𝓞 E => (z : E)) hc
        simpa using this
      rw [h', map_natCast]
    rw [e, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one c)
theorem den_one (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ∃ n : ℕ, n ≠ 0 ∧ ∀ w, ‖(n : Fv E w) * AutomorphicRepresentationsGL.ev w x‖ ≤ 1 := by
  obtain ⟨d, hd0, hd⟩ := SymplecticTransfer.IteratedFiniteDifferences.exists_den (fun v => AutomorphicRepresentationsGL.ev v x) (AutomorphicRepresentationsGL.ev_int x)
  obtain ⟨n, hn0, hn⟩ := nat_of_int d hd0
  refine ⟨n, hn0, fun w => ?_⟩
  rw [norm_mul]
  have := hd w
  rw [norm_mul] at this
  exact (mul_le_mul_of_nonneg_right (hn w) (norm_nonneg _)).trans this
theorem den_fin {κ : Type} [Fintype κ] (f : κ → AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ∃ n : ℕ, n ≠ 0 ∧ ∀ k w, ‖(n : Fv E w) * AutomorphicRepresentationsGL.ev w (f k)‖ ≤ 1 := by
  classical
  choose n hn0 hn using fun k => den_one (f k)
  refine ⟨∏ k, n k, Finset.prod_ne_zero_iff.2 fun k _ => hn0 k, fun k w => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ k)]
  push_cast
  rw [mul_comm (n k : Fv E w), mul_assoc, norm_mul]
  refine mul_le_one₀ ?_ (norm_nonneg _) (hn k w)
  rw [← Nat.cast_prod]; exact natNorm_le w _
theorem small (T : Finset (Pl E)) (m : Pl E → ℕ) : ∃ n : ℕ, n ≠ 0 ∧ ∀ w ∈ T, ‖(n : Fv E w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := by
  classical
  have hq : ∀ w : Pl E, ‖((Ideal.absNorm w.asIdeal : ℕ) : Fv E w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
    intro w
    have h1 : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 E) ∈ w.asIdeal := Ideal.absNorm_mem _
    have h2 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) _).2 h1
    rw [SymplecticTransfer.norm_lt_one_iff] at h2
    simpa using h2
  have hne : ∀ w : Pl E, Ideal.absNorm w.asIdeal ≠ 0 := fun w => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  refine ⟨∏ w ∈ T, Ideal.absNorm w.asIdeal ^ m w, Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (hne w), fun w hw => ?_⟩
  rw [← Finset.mul_prod_erase T _ hw]
  push_cast
  rw [norm_mul, norm_pow]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans (pow_le_pow_left₀ (norm_nonneg _) (hq w) _)
  have := natNorm_le w (∏ x ∈ T.erase w, Ideal.absNorm x.asIdeal ^ m x)
  push_cast at this
  exact this
end DenominatorNormBounds
end AutomorphicCohomology
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
open ArithmeticGroupCohomology (localComponentGL)
noncomputable section
namespace AutomorphicCohomology
namespace UnipotentEntryBounds
variable {E : Type} [Field E] [NumberField E] {a b : ℕ}
theorem inv_bd {d x : ℝ} (hd : 0 < d) (h : d * x ≤ 1) : x ≤ d⁻¹ := by
  calc x = d⁻¹ * (d * x) := by field_simp
    _ ≤ d⁻¹ * 1 := by gcongr
    _ = d⁻¹ := mul_one _
theorem norm_nG_sub_one_entry_le (w : Pl E) (Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) {r : ℝ} (hr : 0 ≤ r)
    (hY : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Y i j)‖ ≤ r) (i j : Fin (a + b)) : ‖((localComponentGL w (UnipotentRadicalStructureProof.nG Y)).val - 1) i j‖ ≤ r := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j <;> simp [UnipotentRadicalStructureProof.nG, ArithmeticGroupCohomology.localComponentGL, Matrix.sub_apply, Matrix.one_apply, h, hr]
  · have hne : Fin.castAdd b i ≠ Fin.natAdd a j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa [UnipotentRadicalStructureProof.nG, ArithmeticGroupCohomology.localComponentGL, Matrix.sub_apply, Matrix.one_apply, AutomorphicRepresentationsGL.ev, hne] using hY i j
  · have hne : Fin.natAdd a i ≠ Fin.castAdd b j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [UnipotentRadicalStructureProof.nG, ArithmeticGroupCohomology.localComponentGL, Matrix.sub_apply, Matrix.one_apply, hr, hne]
  · by_cases h : i = j <;> simp [UnipotentRadicalStructureProof.nG, ArithmeticGroupCohomology.localComponentGL, Matrix.sub_apply, Matrix.one_apply, h, hr]
theorem nG_sub_one_castAdd_natAdd (w : Pl E) (Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (i : Fin a) (j : Fin b) :
    ((localComponentGL w (UnipotentRadicalStructureProof.nG Y)).val - 1) (Fin.castAdd b i) (Fin.natAdd a j) = AutomorphicRepresentationsGL.ev w (Y i j) := by
  have hne : Fin.castAdd b i ≠ Fin.natAdd a j := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [UnipotentRadicalStructureProof.nG, ArithmeticGroupCohomology.localComponentGL, Matrix.sub_apply, Matrix.one_apply, hne, AutomorphicRepresentationsGL.ev]
end UnipotentEntryBounds
end AutomorphicCohomology
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
open ArithmeticGroupCohomology (localComponentGL)
noncomputable section
namespace AutomorphicCohomology
namespace ConjugateLevelMembership
open DenominatorNormBounds UnipotentEntryBounds
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ}
theorem conj_eq (w : Pl E) (g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (n : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) :
    (localComponentGL w (g⁻¹ * n * g).1).val = (localComponentGL w g.1⁻¹).val * (localComponentGL w n.1).val * (localComponentGL w g.1).val := by
  simp [map_mul, Units.val_mul]
theorem inv_mul_one (w : Pl E) (G : GL (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : (localComponentGL w G⁻¹).val * (localComponentGL w G).val = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
theorem mul_inv_one (w : Pl E) (G : GL (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : (localComponentGL w G).val * (localComponentGL w G⁻¹).val = 1 := by
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
theorem unipotentBlock_inv (Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    ((⟨UnipotentRadicalStructureProof.nG Y, UnipotentRadicalStructureProof.nG_mem_parJ₂ Y⟩ : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a))⁻¹ = ⟨UnipotentRadicalStructureProof.nG (-Y), UnipotentRadicalStructureProof.nG_mem_parJ₂ (-Y)⟩ :=
  Subtype.ext (Units.ext rfl)
theorem key_in (w : Pl E) (G : GL (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (Z : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) {d s : ℝ} (hd : 0 < d)
    (hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G.val i j)‖ ≤ d⁻¹) (hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((G⁻¹).val i j)‖ ≤ d⁻¹) (hs : 0 ≤ s)
    (hZ : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ ≤ d * d * s) (i j : Fin (a + b)) :
    ‖((localComponentGL w G⁻¹).val * (localComponentGL w (UnipotentRadicalStructureProof.nG Z)).val * (localComponentGL w G).val - 1) i j‖ ≤ s := by
  have e : (localComponentGL w G⁻¹).val * (localComponentGL w (UnipotentRadicalStructureProof.nG Z)).val * (localComponentGL w G).val - 1 =
      (localComponentGL w G⁻¹).val * ((localComponentGL w (UnipotentRadicalStructureProof.nG Z)).val - 1) * (localComponentGL w G).val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, inv_mul_one]
  have hdi : 0 ≤ d⁻¹ := (inv_pos.2 hd).le
  have h0 : 0 ≤ d * d * s := by positivity
  rw [e]
  have := SymplecticTransfer.norm_mul_entry_le_nonarchimedean (mul_nonneg hdi h0) hdi (SymplecticTransfer.norm_mul_entry_le_nonarchimedean hdi h0 (fun i j => hG' i j) (norm_nG_sub_one_entry_le w Z h0 hZ)) (fun i j => hG i j) i j
  calc _ ≤ d⁻¹ * (d * d * s) * d⁻¹ := this
    _ = s := by field_simp
theorem key_out (w : Pl E) (G : GL (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (Z : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) {d : ℝ} (hd : 0 < d)
    (hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G.val i j)‖ ≤ d⁻¹) (hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((G⁻¹).val i j)‖ ≤ d⁻¹)
    (h : ∀ i j, ‖((localComponentGL w G⁻¹).val * (localComponentGL w (UnipotentRadicalStructureProof.nG Z)).val * (localComponentGL w G).val - 1) i j‖ ≤ 1) (i : Fin a) (j : Fin b) :
    d * d * ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ ≤ 1 := by
  have e : (localComponentGL w G).val * ((localComponentGL w G⁻¹).val * (localComponentGL w (UnipotentRadicalStructureProof.nG Z)).val * (localComponentGL w G).val - 1) * (localComponentGL w G⁻¹).val =
      (localComponentGL w (UnipotentRadicalStructureProof.nG Z)).val - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_inv_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_one,
      Matrix.one_mul, Matrix.mul_assoc, mul_inv_one, Matrix.mul_one]
  have hdi : 0 ≤ d⁻¹ := (inv_pos.2 hd).le
  have hA : ∀ i j, ‖(localComponentGL w G).val i j‖ ≤ d⁻¹ := hG
  have hA' : ∀ i j, ‖(localComponentGL w G⁻¹).val i j‖ ≤ d⁻¹ := hG'
  have := SymplecticTransfer.norm_mul_entry_le_nonarchimedean (mul_nonneg hdi zero_le_one) hdi (SymplecticTransfer.norm_mul_entry_le_nonarchimedean hdi zero_le_one hA h) hA'
    (Fin.castAdd b i) (Fin.natAdd a j)
  rw [e, nG_sub_one_castAdd_natAdd] at this
  calc d * d * ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ ≤ d * d * (d⁻¹ * 1 * d⁻¹) := by gcongr
    _ = 1 := by field_simp
theorem mem_parabolicLevel_iff (m : Pl E → ℕ) (x : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) :
    x ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m ↔ (x : GL (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) ∈ (principalLevel₂ (E := E) (a + b) m).K := Iff.rfl
end ConjugateLevelMembership
end AutomorphicCohomology
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
open ArithmeticGroupCohomology (localComponentGL)
noncomputable section
namespace AutomorphicCohomology
namespace UnipotentLevelBoundsProof
open DenominatorNormBounds UnipotentEntryBounds ConjugateLevelMembership
theorem part1 {E : CharactersWithLocalConditions.Fld} [NumberField E] (a b : ℕ) (m : Pl E → ℕ) (g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a)
    (hfin : {v : Pl E | m v ≠ 0}.Finite) :
    ∃ N N' : ℕ, N ≠ 0 ∧ N' ≠ 0 ∧ ∀ Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E),
      ((∀ i j w, ‖AutomorphicRepresentationsGL.ev w (Y i j)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (N : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖) → g⁻¹ * ⟨UnipotentRadicalStructureProof.nG Y, UnipotentRadicalStructureProof.nG_mem_parJ₂ Y⟩ * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m) ∧
      (g⁻¹ * ⟨UnipotentRadicalStructureProof.nG Y, UnipotentRadicalStructureProof.nG_mem_parJ₂ Y⟩ * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m → ∀ i j w, ‖AutomorphicRepresentationsGL.ev w ((N' : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Y i j)‖ ≤ 1) := by
  classical
  obtain ⟨D, hD0, hD⟩ := den_fin (E := E) (fun k : Fin (a + b) × Fin (a + b) × Bool =>
    if k.2.2 then g.1.val k.1 k.2.1 else (g.1⁻¹).val k.1 k.2.1)
  obtain ⟨Nm, hNm0, hNm⟩ := small hfin.toFinset m
  have hNm' : ∀ w, ‖(Nm : Fv E w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := fun w => by
    by_cases hw : m w = 0
    · rw [hw, pow_zero]; exact natNorm_le w Nm
    · exact hNm w (hfin.mem_toFinset.2 hw)
  have hDp : ∀ w : Pl E, 0 < ‖(D : Fv E w)‖ := fun w => natNorm_pos w hD0
  have hG : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w (g.1.val i j)‖ ≤ ‖(D : Fv E w)‖⁻¹ := fun w i j =>
    inv_bd (hDp w) (by simpa [norm_mul] using hD (i, j, true) w)
  have hG' : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w ((g.1⁻¹).val i j)‖ ≤ ‖(D : Fv E w)‖⁻¹ := fun w i j =>
    inv_bd (hDp w) (by simpa [norm_mul] using hD (i, j, false) w)
  have evN : ∀ (w : Pl E) (n : ℕ), AutomorphicRepresentationsGL.ev w (n : AutomorphicRepresentationsGL.FiniteAdeles₄ E) = (n : Fv E w) := fun w n => map_natCast _ n
  refine ⟨Nm * D * D, D * D, by positivity, by positivity, fun Y => ⟨fun hY => ?_, fun hK => ?_⟩⟩
  · have hin : ∀ Z : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E),
        (∀ i j w, ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ ≤ ‖AutomorphicRepresentationsGL.ev w ((Nm * D * D : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖) →
        ∀ w, SymplecticTransfer.Cong w (m w) ((localComponentGL w g.1⁻¹).val * (localComponentGL w (UnipotentRadicalStructureProof.nG Z)).val * (localComponentGL w g.1).val) := by
      intro Z hZ w i j
      refine (key_in w g.1 Z (hDp w) (hG w) (hG' w) (norm_nonneg _) (fun i j => ?_) i j).trans (hNm' w)
      have := hZ i j w
      rw [evN] at this
      push_cast at this
      rw [norm_mul, norm_mul] at this
      linarith [this]
    rw [mem_parabolicLevel_iff, LeviImageOfLevel.memJ]
    intro w
    refine ⟨?_, ?_⟩
    · rw [conj_eq]; exact hin Y hY w
    · have e : ((g⁻¹ * ⟨UnipotentRadicalStructureProof.nG Y, UnipotentRadicalStructureProof.nG_mem_parJ₂ Y⟩ * g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) : GL (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))⁻¹ =
          ((g⁻¹ * (⟨UnipotentRadicalStructureProof.nG Y, UnipotentRadicalStructureProof.nG_mem_parJ₂ Y⟩ : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a)⁻¹ * g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) : GL _ _) := by
        rw [← Subgroup.coe_inv]; congr 1; group
      rw [e, unipotentBlock_inv, conj_eq]
      exact hin (-Y) (fun i j w => by simpa using hY i j w) w
  · have hK' := hK
    rw [mem_parabolicLevel_iff, LeviImageOfLevel.memJ] at hK'
    intro i j w
    have h1 := (hK' w).1
    rw [conj_eq] at h1
    have h2 := key_out w g.1 Y (hDp w) (hG w) (hG' w)
      (fun i j => (h1 i j).trans (pow_le_one₀ (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)).le (SymplecticTransfer.inv_residueCard_lt_one₂ w).le)) i j
    rw [map_mul, evN, norm_mul]
    push_cast
    rw [norm_mul]
    exact h2
theorem unipotentLevelBounds_holds : UnipotentRadicalStructureProof.UnipotentLevelBounds := fun _ _ _ =>
  ⟨fun a b m g hfin => part1 a b m g hfin, fun C y hC => StrongApproximationBound.approx C y hC, fun x => StrongApproximationBound.integ x⟩
end UnipotentLevelBoundsProof
end AutomorphicCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoordinateUniformity
variable {c : Type} [Fintype c] [DecidableEq c] {n : ℕ}
abbrev ComplexGLProduct₄ (c : Type) (n : ℕ) := c → GL (Fin n) ℂ
def coord (x : ComplexGLProduct₄ c n) : c × Fin n × Fin n → ℂ := fun z => (x z.1).val z.2.1 z.2.2
def DetProduct (x : ComplexGLProduct₄ c n) : ℂ := ∏ τ, (x τ).val.det
def DetProductPolynomial (c : Type) [Fintype c] [DecidableEq c] (n : ℕ) : MvPolynomial (c × Fin n × Fin n) ℂ :=
  ∏ τ, Matrix.det (Matrix.of fun i j => MvPolynomial.X (τ, i, j))
theorem eval_Dp (x : ComplexGLProduct₄ c n) : MvPolynomial.eval (coord x) (DetProductPolynomial c n) = DetProduct x := by
  simp only [DetProductPolynomial, DetProduct, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [coord]
theorem Dd_ne_zero (x : ComplexGLProduct₄ c n) : DetProduct x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun τ _ => ((Matrix.isUnit_iff_isUnit_det _).1 (x τ).isUnit).ne_zero
def RegularFunctions₃ (c : Type) [Fintype c] [DecidableEq c] (n : ℕ) : Subalgebra ℂ (ComplexGLProduct₄ c n → ℂ) where
  carrier := {f | ∃ (m : ℕ) (P : MvPolynomial (c × Fin n × Fin n) ℂ), ∀ x, f x * DetProduct x ^ m = MvPolynomial.eval (coord x) P}
  mul_mem' := by
    rintro f g ⟨m, P, hP⟩ ⟨k, Q, hQ⟩
    refine ⟨m + k, P * Q, fun x => ?_⟩
    rw [map_mul, ← hP, ← hQ, Pi.mul_apply, pow_add]; ring
  add_mem' := by
    rintro f g ⟨m, P, hP⟩ ⟨k, Q, hQ⟩
    refine ⟨m + k, P * DetProductPolynomial c n ^ k + Q * DetProductPolynomial c n ^ m, fun x => ?_⟩
    simp only [map_add, map_mul, map_pow, eval_Dp, ← hP, ← hQ, Pi.add_apply, pow_add]; ring
  algebraMap_mem' r := ⟨0, MvPolynomial.C r, fun x => by simp⟩
theorem mem_mul {f g : ComplexGLProduct₄ c n → ℂ} (hf : f ∈ RegularFunctions₃ c n) (hg : g ∈ RegularFunctions₃ c n) : (fun x => f x * g x) ∈ RegularFunctions₃ c n :=
  (RegularFunctions₃ c n).mul_mem hf hg
theorem mem_const (r : ℂ) : (fun _ : ComplexGLProduct₄ c n => r) ∈ RegularFunctions₃ c n := (RegularFunctions₃ c n).algebraMap_mem r
theorem mem_sum {ι : Type} (s : Finset ι) (f : ι → ComplexGLProduct₄ c n → ℂ) (h : ∀ i ∈ s, f i ∈ RegularFunctions₃ c n) : (fun x => ∑ i ∈ s, f i x) ∈ RegularFunctions₃ c n := by
  have e : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp [Finset.sum_apply]
  rw [e]; exact sum_mem h
theorem mem_prod {ι : Type} (s : Finset ι) (f : ι → ComplexGLProduct₄ c n → ℂ) (h : ∀ i ∈ s, f i ∈ RegularFunctions₃ c n) : (fun x => ∏ i ∈ s, f i x) ∈ RegularFunctions₃ c n := by
  have e : (fun x => ∏ i ∈ s, f i x) = ∏ i ∈ s, f i := by ext x; simp [Finset.prod_apply]
  rw [e]; exact prod_mem h
theorem mem_pow {f : ComplexGLProduct₄ c n → ℂ} (hf : f ∈ RegularFunctions₃ c n) (e : ℕ) : (fun x => f x ^ e) ∈ RegularFunctions₃ c n := (RegularFunctions₃ c n).pow_mem hf e
theorem mem_eval {σ : Type} (g : σ → ComplexGLProduct₄ c n → ℂ) (hg : ∀ z, g z ∈ RegularFunctions₃ c n) (P : MvPolynomial σ ℂ) :
    (fun x => MvPolynomial.eval (fun z => g z x) P) ∈ RegularFunctions₃ c n := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using mem_const r
  | add p q hp hq =>
    simp only [map_add]
    exact (RegularFunctions₃ c n).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact mem_mul hp (hg i)
def evalRegularFunction (x : ComplexGLProduct₄ c n) : RegularFunctions₃ c n →+* ℂ := (Pi.evalRingHom (fun _ : ComplexGLProduct₄ c n => ℂ) x).comp ((RegularFunctions₃ c n).val : RegularFunctions₃ c n →+* (ComplexGLProduct₄ c n → ℂ))
def MM {ι ι' : Type} (M : ComplexGLProduct₄ c n → Matrix ι ι' ℂ) : Prop := ∀ i j, (fun x => M x i j) ∈ RegularFunctions₃ c n
def lift {ι ι' : Type} {M : ComplexGLProduct₄ c n → Matrix ι ι' ℂ} (h : MM M) : Matrix ι ι' (RegularFunctions₃ c n) := Matrix.of fun i j => ⟨_, h i j⟩
theorem lift_map {ι ι' : Type} {M : ComplexGLProduct₄ c n → Matrix ι ι' ℂ} (h : MM M) (x : ComplexGLProduct₄ c n) : (lift h).map (evalRegularFunction x) = M x := by
  ext i j; rfl
theorem MM_matrix_mul {ι ι' ι'' : Type} [Fintype ι'] {M : ComplexGLProduct₄ c n → Matrix ι ι' ℂ} {N : ComplexGLProduct₄ c n → Matrix ι' ι'' ℂ} (hM : MM M) (hN : MM N) :
    MM fun x => M x * N x := by
  intro i j
  simp only [Matrix.mul_apply]
  exact mem_sum _ (fun k x => M x i k * N x k j) fun k _ => mem_mul (hM i k) (hN k j)
theorem MM_const_matrix {ι ι' : Type} (A : Matrix ι ι' ℂ) : MM (fun _ : ComplexGLProduct₄ c n => A) := fun i j => mem_const _
theorem MM_matrix_transpose {ι ι' : Type} {M : ComplexGLProduct₄ c n → Matrix ι ι' ℂ} (h : MM M) : MM fun x => (M x)ᵀ := fun i j => h j i
theorem MM_matrix_submatrix {ι ι' κ κ' : Type} {M : ComplexGLProduct₄ c n → Matrix ι ι' ℂ} (h : MM M) (f : κ → ι) (g : κ' → ι') :
    MM fun x => (M x).submatrix f g := fun i j => h _ _
theorem MM_fromBlocks_diagonal {ι ι' : Type} {A : ComplexGLProduct₄ c n → Matrix ι ι ℂ} {D : ComplexGLProduct₄ c n → Matrix ι' ι' ℂ} (hA : MM A) (hD : MM D) :
    MM fun x => Matrix.fromBlocks (A x) 0 0 (D x) := by
  rintro (i | i) (j | j)
  · exact hA i j
  · exact mem_const 0
  · exact mem_const 0
  · exact hD i j
theorem mem_det {ι : Type} [Fintype ι] [DecidableEq ι] {M : ComplexGLProduct₄ c n → Matrix ι ι ℂ} (h : MM M) : (fun x => (M x).det) ∈ RegularFunctions₃ c n := by
  have e : (fun x => (M x).det) = (((lift h).det : RegularFunctions₃ c n) : ComplexGLProduct₄ c n → ℂ) := by
    ext x
    have := RingHom.map_det (evalRegularFunction x) (lift h)
    rw [RingHom.mapMatrix_apply, lift_map] at this
    exact this.symm
  rw [e]; exact Subtype.property _
theorem MM_adjugate {ι : Type} [Fintype ι] [DecidableEq ι] {M : ComplexGLProduct₄ c n → Matrix ι ι ℂ} (h : MM M) : MM fun x => (M x).adjugate := by
  intro i j
  have e : (fun x => (M x).adjugate i j) = (((lift h).adjugate i j : RegularFunctions₃ c n) : ComplexGLProduct₄ c n → ℂ) := by
    ext x
    have := RingHom.map_adjugate (evalRegularFunction x) (lift h)
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, lift_map] at this
    exact (congrFun (congrFun this i) j).symm
  rw [e]; exact Subtype.property _
theorem MM_comp_Lam {ι : Type} [Fintype ι] [LinearOrder ι] {M : ComplexGLProduct₄ c n → Matrix ι ι ℂ} (h : MM M) : MM fun x => UnitaryBaseChange.Lam (M x) := by
  intro i j
  have e : (fun x => UnitaryBaseChange.Lam (M x) i j) = ((UnitaryBaseChange.Lam (lift h) i j : RegularFunctions₃ c n) : ComplexGLProduct₄ c n → ℂ) := by
    ext x
    have := UnitaryBaseChange.Lam_map (evalRegularFunction x) (lift h)
    rw [lift_map] at this
    exact (congrFun (congrFun this i) j).symm
  rw [e]; exact Subtype.property _
def GG {m : ℕ} (u : ComplexGLProduct₄ c n → c → GL (Fin m) ℂ) : Prop := ∀ τ, MM (fun x => (u x τ).val) ∧ MM (fun x => ((u x τ)⁻¹).val)
theorem GG_pointwise_inv {m : ℕ} {u : ComplexGLProduct₄ c n → c → GL (Fin m) ℂ} (h : GG u) : GG fun x => (u x)⁻¹ := by
  intro τ
  refine ⟨(h τ).2, ?_⟩
  simpa using (h τ).1
theorem groupMapProperty_const_one {m : ℕ} : GG (fun _ : ComplexGLProduct₄ c n => (1 : c → GL (Fin m) ℂ)) := by
  intro τ
  constructor
  · exact MM_const_matrix _
  · exact MM_const_matrix _
theorem blk_val {a b : ℕ} (s : GL (Fin a) ℂ) (t : GL (Fin b) ℂ) :
    (blockDiagonalGL a b (s, t)).val = (Matrix.fromBlocks s.val 0 0 t.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
theorem GG_blkD {a b : ℕ} {u : ComplexGLProduct₄ c n → c → GL (Fin a) ℂ} {v : ComplexGLProduct₄ c n → c → GL (Fin b) ℂ} (hu : GG u) (hv : GG v) :
    GG fun x τ => blockDiagonalGL a b (u x τ, v x τ) := by
  intro τ
  constructor
  · simp only [blk_val]
    exact MM_matrix_submatrix (MM_fromBlocks_diagonal (hu τ).1 (hv τ).1) _ _
  · have e : ∀ x, (blockDiagonalGL a b (u x τ, v x τ))⁻¹ = blockDiagonalGL a b ((u x τ)⁻¹, (v x τ)⁻¹) := fun x => by
      rw [← map_inv, Prod.inv_mk]
    simp only [e, blk_val]
    exact MM_matrix_submatrix (MM_fromBlocks_diagonal (hu τ).2 (hv τ).2) _ _
theorem MM_Dm_of_GG {a b : ℕ} {s : ComplexGLProduct₄ c n → c → GL (Fin a) ℂ} {t : ComplexGLProduct₄ c n → c → GL (Fin b) ℂ} (hs : GG s) (ht : GG t) :
    MM fun x => UnipotentRadicalStructureProof.Dm (s x) (t x) := by
  rintro ⟨i, k⟩ ⟨j, k'⟩
  by_cases hk : k = k'
  · subst hk
    simp only [UnipotentRadicalStructureProof.Dm, Matrix.blockDiagonal_apply_eq, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    exact mem_mul ((hs k).1 _ _) ((ht k).2 _ _)
  · simp only [UnipotentRadicalStructureProof.Dm, Matrix.blockDiagonal_apply_ne _ _ _ hk]
    exact mem_const 0
theorem R_mem {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : ComplexGLProduct₄ c n → c → GL (Fin N) ℂ} (hw : GG w) (R : (c → GL (Fin N) ℂ) →* Matrix δ δ ℂ) (e : ℕ)
    (P : δ → δ → MvPolynomial (c × Fin N × Fin N) ℂ)
    (H : ∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ e = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q)) (p q : δ) :
    (fun x => R (w x) p q) ∈ RegularFunctions₃ c n := by
  have hg : ∀ z : c × Fin N × Fin N, (fun x : ComplexGLProduct₄ c n => (w x z.1).val z.2.1 z.2.2) ∈ RegularFunctions₃ c n := fun z => (hw z.1).1 z.2.1 z.2.2
  have h1 := mem_eval (fun (z : c × Fin N × Fin N) (x : ComplexGLProduct₄ c n) => (w x z.1).val z.2.1 z.2.2) hg (P p q)
  have h2 : (fun x => (∏ τ, ((w x τ)⁻¹).val.det) ^ e) ∈ RegularFunctions₃ c n :=
    mem_pow (mem_prod _ (fun τ x => ((w x τ)⁻¹).val.det) fun τ _ => mem_det (hw τ).2) e
  have e1 : (fun x => R (w x) p q) = fun x => MvPolynomial.eval (fun z : c × Fin N × Fin N => (w x z.1).val z.2.1 z.2.2) (P p q) * (∏ τ, ((w x τ)⁻¹).val.det) ^ e := by
    ext x
    rw [← H (w x) p q, mul_assoc, ← mul_pow, ← Finset.prod_mul_distrib]
    have : ∀ τ, (w x τ).val.det * ((w x τ)⁻¹).val.det = 1 := fun τ => by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    simp only [this, Finset.prod_const_one, one_pow, mul_one]
  rw [e1]
  exact mem_mul h1 h2
theorem Rf_entry_mem_AF {a b : ℕ} {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
    {u : ComplexGLProduct₄ c n → c → GL (Fin a) ℂ} {v : ComplexGLProduct₄ c n → c → GL (Fin b) ℂ} (hu : GG u) (hv : GG v)
    (R : (c → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ) (e : ℕ) (P : δ → δ → MvPolynomial (c × Fin (a + b) × Fin (a + b)) ℂ)
    (Pm : Matrix κ ((Fin a × Fin b) × c) ℂ) (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ) (h : Pn * Pm = 1) (h' : Pm * Pn = 1)
    (H : ∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ e = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q))
    (p q : Finset κ × δ) : (fun x => UnipotentRadicalStructureProof.LeviExteriorRep R Pm Pn h h' (u x, v x) p q) ∈ RegularFunctions₃ c n := by
  have h1 : MM fun x => UnipotentRadicalStructureProof.complexifiedBlockAction Pm Pn (u x)⁻¹ (v x)⁻¹ :=
    MM_matrix_mul (MM_matrix_mul (MM_const_matrix Pm) (MM_Dm_of_GG (GG_pointwise_inv hu) (GG_pointwise_inv hv))) (MM_const_matrix Pn)
  exact mem_mul (MM_comp_Lam (MM_matrix_transpose h1) p.1 q.1) (R_mem (GG_blkD hu hv) R e P H p.2 q.2)
theorem GG_identity_map : GG (fun x : ComplexGLProduct₄ c n => x) := by
  have hD : (fun x : ComplexGLProduct₄ c n => (DetProduct x)⁻¹) ∈ RegularFunctions₃ c n :=
    ⟨1, 1, fun x => by simp [Dd_ne_zero x]⟩
  have hE : ∀ τ, MM (fun x : ComplexGLProduct₄ c n => (x τ).val) := fun τ i j => ⟨0, MvPolynomial.X (τ, i, j), fun x => by simp [coord]⟩
  intro τ
  refine ⟨hE τ, ?_⟩
  have hd : (fun x : ComplexGLProduct₄ c n => ((x τ).val.det)⁻¹) ∈ RegularFunctions₃ c n := by
    have e : (fun x : ComplexGLProduct₄ c n => ((x τ).val.det)⁻¹) = fun x => (DetProduct x)⁻¹ * ∏ σ ∈ Finset.univ.erase τ, (x σ).val.det := by
      ext x
      have h0 : (x τ).val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (x τ).isUnit).ne_zero
      have h1 := Dd_ne_zero x
      have h2 : DetProduct x = (x τ).val.det * ∏ σ ∈ Finset.univ.erase τ, (x σ).val.det :=
        (Finset.mul_prod_erase _ (fun σ => (x σ).val.det) (Finset.mem_univ τ)).symm
      rw [h2] at h1 ⊢
      have h3 := right_ne_zero_of_mul h1
      field_simp
    rw [e]
    exact mem_mul hD (mem_prod _ (fun σ x => (x σ).val.det) fun σ _ => mem_det (hE σ))
  intro i j
  have e : (fun x : ComplexGLProduct₄ c n => ((x τ)⁻¹).val i j) = fun x => ((x τ).val.det)⁻¹ * (x τ).val.adjugate i j := by
    ext x
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact mem_mul hd (MM_adjugate (hE τ) i j)
theorem unif {ι : Type} [Fintype ι] (f : ι → ComplexGLProduct₄ c n → ℂ) (hf : ∀ i, f i ∈ RegularFunctions₃ c n) :
    ∃ (e : ℕ) (P : ι → MvPolynomial (c × Fin n × Fin n) ℂ), ∀ x i, f i x * DetProduct x ^ e = MvPolynomial.eval (coord x) (P i) := by
  choose m P hP using hf
  refine ⟨∑ i, m i, fun i => P i * DetProductPolynomial c n ^ (∑ k, m k - m i), fun x i => ?_⟩
  have hle : m i ≤ ∑ k, m k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [map_mul, map_pow, eval_Dp, ← hP, mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
end CoordinateUniformity
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FactorwiseAlgebraicity
open CoordinateUniformity
theorem algebraicInEachFactor_holds : UnipotentRadicalStructureProof.AlgebraicInEachFactor := by
  intro c κ δ _ _ _ _ _ _ a b R e P Pm Pn h h' H
  constructor
  · obtain ⟨e₁, Q, hQ⟩ := unif (c := c) (n := a) (ι := (Finset κ × δ) × (Finset κ × δ))
      (fun i x => UnipotentRadicalStructureProof.LeviExteriorRep R Pm Pn h h' (x, 1) i.1 i.2)
      (fun i => Rf_entry_mem_AF GG_identity_map groupMapProperty_const_one R e P Pm Pn h h' H i.1 i.2)
    exact ⟨e₁, fun p q => Q (p, q), fun x p q => hQ x (p, q)⟩
  · obtain ⟨e₂, Q, hQ⟩ := unif (c := c) (n := b) (ι := (Finset κ × δ) × (Finset κ × δ))
      (fun i y => UnipotentRadicalStructureProof.LeviExteriorRep R Pm Pn h h' (1, y) i.1 i.2)
      (fun i => Rf_entry_mem_AF groupMapProperty_const_one GG_identity_map R e P Pm Pn h h' H i.1 i.2)
    exact ⟨e₂, fun p q => Q (p, q), fun x p q => hQ x (p, q)⟩
end FactorwiseAlgebraicity
end AutomorphicCohomology
end
end
