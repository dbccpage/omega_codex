import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.FiniteTower
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section

open Matrix Polynomial

noncomputable section
namespace DeRhamReciprocity.F.TwoByTwoPowerEigenvalues

variable {K : Type} [Field K]

theorem cayley_hamilton_fin_two (M : Matrix (Fin 2) (Fin 2) K) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem adj2 (B : Matrix (Fin 2) (Fin 2) K) :
    B.adjugate = B.trace • (1 : Matrix (Fin 2) (Fin 2) K) - B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

theorem det_one_add (N : Matrix (Fin 2) (Fin 2) K) : (1 + N).det = 1 + N.trace + N.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring

theorem ev2 (M : Matrix (Fin 2) (Fin 2) K) (a : K) :
    M.charpoly.eval a = a ^ 2 - M.trace * a + M.det := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [Matrix.scalar_apply]; ring

theorem nil_tr {N : Matrix (Fin 2) (Fin 2) K} (h : IsNilpotent N) : N.trace = 0 :=
  (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero

theorem nil_det {N : Matrix (Fin 2) (Fin 2) K} (h : IsNilpotent N) : N.det = 0 := by
  obtain ⟨k, hk⟩ := h
  have e := congrArg Matrix.det hk
  rw [Matrix.det_pow] at e
  have z : (0 : Matrix (Fin 2) (Fin 2) K).det = 0 := by simp
  rw [z] at e
  exact pow_eq_zero_iff'.1 e |>.1

theorem trace_nilpotent_mul_eq_zero {N B V : Matrix (Fin 2) (Fin 2) K} (hN : IsNilpotent N) (hV : B * V = N * B)
    (hNV : (N * V).trace = 0) : (N * B).trace = 0 := by
  have e1 : B.det • V = (B.trace • (1 : Matrix (Fin 2) (Fin 2) K) - B) * N * B := by
    rw [← adj2, Matrix.mul_assoc, ← hV, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul]
  have hNN : N * N = 0 := by rw [cayley_hamilton_fin_two, nil_tr hN, nil_det hN]; simp
  have hNB : (N * B) * (N * B) = (N * B).trace • (N * B) := by
    rw [cayley_hamilton_fin_two, Matrix.det_mul, nil_det hN]; simp
  have e2 : B.det * (N * V).trace = B.trace * (N * N * B).trace - ((N * B) * (N * B)).trace := by
    calc B.det * (N * V).trace = (N * (B.det • V)).trace := by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = _ := by
          rw [e1, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.smul_mul,
            Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          simp only [Matrix.mul_assoc]
  rw [hNV, hNN, hNB, Matrix.trace_smul, smul_eq_mul] at e2
  simp at e2
  exact e2

theorem isRoot_charpoly_unipotent_mul_iff {U B V : Matrix (Fin 2) (Fin 2) K} (hU : IsNilpotent (U - 1)) (hB : IsUnit B.det)
    (hV : B * V = U * B) (hUV : IsNilpotent (U * V - 1)) (a : K) :
    (U * B).charpoly.IsRoot a ↔ B.charpoly.IsRoot a := by
  set N := U - 1 with hNd
  set W := V - 1 with hWd
  have hU1 : U = N + 1 := by rw [hNd]; abel
  have hV1 : V = W + 1 := by rw [hWd]; abel
  have hW : B * W = N * B := by
    rw [hWd, hNd, Matrix.mul_sub, Matrix.sub_mul, hV, Matrix.mul_one, Matrix.one_mul]
  have trW : W.trace = 0 := by
    have e : W = B⁻¹ * (N * B) := by
      rw [← hW, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
    rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one, nil_tr hU]
  have trUV := nil_tr hUV
  have e3 : U * V - 1 = N + W + N * W := by rw [hU1, hV1]; noncomm_ring
  rw [e3, Matrix.trace_add, Matrix.trace_add, nil_tr hU, trW, zero_add, zero_add] at trUV
  have t0 := trace_nilpotent_mul_eq_zero hU hW trUV
  have htr : (U * B).trace = B.trace := by
    rw [hU1, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, t0, zero_add]
  have hdet : (U * B).det = B.det := by
    rw [Matrix.det_mul, hU1, add_comm, det_one_add, nil_tr hU, nil_det hU]; ring
  rw [IsRoot.def, IsRoot.def, ev2, ev2, htr, hdet]

theorem spec_iff {A : Matrix (Fin 2) (Fin 2) K} (a : K) : a ∈ spectrum K A ↔ A.charpoly.IsRoot a := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, IsRoot.def,
    Matrix.eval_charpoly]
  rfl

theorem root_pow {A : Matrix (Fin 2) (Fin 2) K} {a : K} (h : A.charpoly.IsRoot a) (m : ℕ) :
    (A ^ m).charpoly.IsRoot (a ^ m) :=
  (spec_iff _).1 (spectrum.pow_image_subset A m ⟨a, (spec_iff a).2 h, rfl⟩)

theorem root_of_pow [IsAlgClosed K] {A : Matrix (Fin 2) (Fin 2) K} {c : K} (m : ℕ)
    (h : (A ^ m).charpoly.IsRoot c) : ∃ b, A.charpoly.IsRoot b ∧ b ^ m = c := by
  have ne := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K A
  rw [← spec_iff, spectrum.map_pow_of_nonempty ne] at h
  obtain ⟨b, hb, e⟩ := h
  exact ⟨b, (spec_iff b).1 hb, e⟩

theorem key_gl (A C : GL (Fin 2) K) (n : ℕ) (hU : IsNilpotent ((A ^ n * C⁻¹).val - 1))
    (hUV : IsNilpotent ((A ^ n * C⁻¹).val * (C⁻¹ * A ^ n).val - 1)) (a : K) :
    (A.val ^ n).charpoly.IsRoot a ↔ C.val.charpoly.IsRoot a := by
  have e : A.val ^ n = (A ^ n * C⁻¹).val * C.val := by
    rw [← Units.val_mul, inv_mul_cancel_right, Units.val_pow_eq_pow_val]
  rw [e]
  exact isRoot_charpoly_unipotent_mul_iff hU (Matrix.isUnits_det_units C)
    (by rw [← Units.val_mul, ← Units.val_mul]; congr 1; group) hUV a

end DeRhamReciprocity.F.TwoByTwoPowerEigenvalues
end
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.F.PowerDegreeMonodromyUp

variable {p : ℕ} [Fact p.Prime]

theorem gen_one {H : Subgroup G} {Y : Rep 2 (Ol p)} (h : IsHom H (gen Y)) : gen Y 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem gen_pow {H : Subgroup G} {Y : Rep 2 (Ol p)} (h : IsHom H (gen Y)) {g : G} (hg : g ∈ H) (n : ℕ) :
    gen Y (g ^ n) = gen Y g ^ n := by
  induction n with
  | zero => simp [gen_one h]
  | succ n ih => rw [pow_succ, h _ (pow_mem hg n) _ hg, ih, pow_succ]

theorem gen_inv {H : Subgroup G} {Y : Rep 2 (Ol p)} (h : IsHom H (gen Y)) {g : G} (hg : g ∈ H) :
    gen Y g⁻¹ = (gen Y g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h _ (inv_mem hg) _ hg, inv_mul_cancel, gen_one h]

theorem deg_pow {k : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb} [P.IsMaximal] {g : G} {a : ℤ}
    (h : WeilDeligneTheory.IsDeg k P g a) (n : ℕ) : WeilDeligneTheory.IsDeg k P (g ^ n) (n * a) := by
  induction n with
  | zero => simpa using (WeilDeligneTheory.isDeg_zero (k := k) (P := P) (g := 1)).2 (one_mem _)
  | succ n ih =>
    rw [pow_succ]
    convert ih.mul h using 1
    push_cast; ring

theorem nz_up {M K' : Fld} [FiniteDimensional ℚ K'] {P : Ideal Zb} {Y : Rep 2 (Ol p)}
    (h : InertiaImageInfinite M P Y) : InertiaImageInfinite K' P Y := by
  intro N hN
  have : FiniteDimensional ℚ N := hN
  obtain ⟨g, ⟨⟨gI, -⟩, gN⟩, hg⟩ := h (N ⊔ K') inferInstance
  have gN' : g ∈ N.fixingSubgroup ⊓ K'.fixingSubgroup := by
    rw [← IntermediateField.fixingSubgroup_sup]; exact gN
  exact ⟨g, ⟨⟨gI, gN'.2⟩, gN'.1⟩, hg⟩

end DeRhamReciprocity.F.PowerDegreeMonodromyUp
end
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.F.PurityUnderExtension
open DeRhamReciprocity.F.PowerDegreeMonodromyUp

variable {p : ℕ} [Fact p.Prime]

theorem isPureOfWeightAt_restrict {ι : Ql p ≃+* ℂ} {M K' : Fld} [FiniteDimensional ℚ M] [FiniteDimensional ℚ K']
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) {Y : Rep 2 (Ol p)} {w : ℤ}
    (hY : IsRep (Gal M) Y) (hpur : IsPureOfWeightAt ι M P Y w) : IsPureOfWeightAt ι K' P Y w := by
  obtain ⟨N₁, hMN, hN₁, hφ⟩ := hpur
  refine ⟨N₁ ⊔ K', le_sup_right, inferInstance, ?_⟩
  intro φ hφ' α hα
  obtain ⟨f, hf0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (le_sup_left : N₁ ≤ N₁ ⊔ K') P
  have dφ : WeilDeligneTheory.IsDeg N₁ P φ (f * 1) := WeilDeligneTheory.isDeg_sub le_sup_left hf (WeilDeligneTheory.frob_iff.1 hφ')
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob N₁ P
  have dψ : WeilDeligneTheory.IsDeg N₁ P ψ 1 := WeilDeligneTheory.frob_iff.1 hψ
  obtain ⟨N₀, fN₀, -, hu⟩ := DworkFamily.T.grothendieckQuasiUnipotence_holds p 2 M P Y inferInstance hP hp (hY.mono inf_le_right)
  obtain ⟨m₁, hm₁, e₁⟩ := FiniteTowerPowers.pow_mem N₀ φ
  obtain ⟨m₂, hm₂, e₂⟩ := FiniteTowerPowers.pow_mem N₀ ψ
  have gM : Gal N₁ ≤ Gal M := IntermediateField.fixingSubgroup_antitone hMN
  have φM : φ ∈ Gal M := gM (IntermediateField.fixingSubgroup_antitone le_sup_left hφ'.1)
  have ψM : ψ ∈ Gal M := gM hψ.1
  have φn0 : φ ^ (m₁ * m₂) ∈ Gal N₀ := by rw [pow_mul]; exact pow_mem e₁ _
  have c0 : ψ ^ (f * (m₁ * m₂)) ∈ Gal N₀ := by
    rw [show f * (m₁ * m₂) = m₂ * (f * m₁) by ring, pow_mul]; exact pow_mem e₂ _
  have cM : ψ ^ (f * (m₁ * m₂)) ∈ Gal M := pow_mem ψM _
  have φnM : φ ^ (m₁ * m₂) ∈ Gal M := pow_mem φM _
  have dφn := deg_pow dφ (m₁ * m₂)
  have dc := (deg_pow dψ (f * (m₁ * m₂))).inv
  have hI : φ ^ (m₁ * m₂) * (ψ ^ (f * (m₁ * m₂)))⁻¹ ∈ Ine P ⊓ Gal M ⊓ Gal N₀ := by
    have d0 : WeilDeligneTheory.IsDeg N₁ P (φ ^ (m₁ * m₂) * (ψ ^ (f * (m₁ * m₂)))⁻¹) 0 := by
      convert dφn.mul dc using 1; push_cast; ring
    exact Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨(WeilDeligneTheory.isDeg_zero.1 d0).1,
      (Gal M).mul_mem φnM ((Gal M).inv_mem cM)⟩, (Gal N₀).mul_mem φn0 ((Gal N₀).inv_mem c0)⟩
  have hI2 : (ψ ^ (f * (m₁ * m₂)))⁻¹ * φ ^ (m₁ * m₂) ∈ Ine P ⊓ Gal M ⊓ Gal N₀ := by
    have d0 : WeilDeligneTheory.IsDeg N₁ P ((ψ ^ (f * (m₁ * m₂)))⁻¹ * φ ^ (m₁ * m₂)) 0 := by
      convert dc.mul dφn using 1; push_cast; ring
    exact Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨(WeilDeligneTheory.isDeg_zero.1 d0).1,
      (Gal M).mul_mem ((Gal M).inv_mem cM) φnM⟩, (Gal N₀).mul_mem ((Gal N₀).inv_mem c0) φn0⟩
  have hG := hY.1.gen
  have eU : gen Y (φ ^ (m₁ * m₂) * (ψ ^ (f * (m₁ * m₂)))⁻¹) =
      gen Y φ ^ (m₁ * m₂) * (gen Y (ψ ^ (f * (m₁ * m₂))))⁻¹ := by
    rw [hG _ φnM _ (inv_mem cM), gen_pow hG φM, gen_inv hG cM]
  have eV : gen Y ((ψ ^ (f * (m₁ * m₂)))⁻¹ * φ ^ (m₁ * m₂)) =
      (gen Y (ψ ^ (f * (m₁ * m₂))))⁻¹ * gen Y φ ^ (m₁ * m₂) := by
    rw [hG _ (inv_mem cM) _ φnM, gen_pow hG φM, gen_inv hG cM]
  have hUV := hu _ (mul_mem hI hI2)
  rw [hG _ hI.1.2 _ hI2.1.2, eU, eV, Units.val_mul] at hUV
  have hU := hu _ hI
  rw [eU] at hU
  have r1 := (TwoByTwoPowerEigenvalues.key_gl (gen Y φ) (gen Y (ψ ^ (f * (m₁ * m₂)))) (m₁ * m₂) hU hUV _).1
    (TwoByTwoPowerEigenvalues.root_pow hα (m₁ * m₂))
  rw [gen_pow hG ψM, Units.val_pow_eq_pow_val] at r1
  obtain ⟨β, hβ, eβ⟩ := TwoByTwoPowerEigenvalues.root_of_pow (f * (m₁ * m₂)) r1
  obtain ⟨i, hi, hn, hz⟩ := hφ ψ hψ β hβ
  refine ⟨i, hi, ?_, fun h => hz (fun hM => h (nz_up hM))⟩
  have q0 : (0 : ℝ) ≤ (GaloisComparison.qq N₁ P : ℝ) := Nat.cast_nonneg _
  rw [hf, Nat.cast_pow, ← Real.rpow_natCast_mul q0]
  have hN : m₁ * m₂ ≠ 0 := Nat.mul_ne_zero hm₁.ne' hm₂.ne'
  refine (pow_left_inj₀ (by positivity) (by positivity) hN).1 ?_
  calc (‖ι α‖ ^ 2) ^ (m₁ * m₂) = ‖ι (α ^ (m₁ * m₂))‖ ^ 2 := by
        rw [map_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
    _ = (‖ι β‖ ^ 2) ^ (f * (m₁ * m₂)) := by
        rw [← eβ, map_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
    _ = ((GaloisComparison.qq N₁ P : ℝ) ^ ((i - w : ℤ) : ℝ)) ^ (f * (m₁ * m₂)) := by rw [hn]
    _ = _ := by
        rw [← Real.rpow_mul_natCast q0, ← Real.rpow_mul_natCast q0]
        congr 1; push_cast; ring

end DeRhamReciprocity.F.PurityUnderExtension
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.BigImagePurityAscent

theorem purityAscends_holds : PurityAscends := by
  intro p _ ι L M Yv _ B₀ U w a b Y π hL hM hLM hAv hMY hB
  refine ⟨Yv, hAv, le_rfl, ?_⟩
  intro L' hT hFL' hFML' hD P hP hp
  have := hAv.fin
  have fL : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hAv.le).toLinearMap
      (RingHom.injective _)
  have := DeRhamReciprocity.F.FiniteTowerPowers.finiteDimensional_of_tower fL hT
  exact DeRhamReciprocity.F.PurityUnderExtension.isPureOfWeightAt_restrict hP hp hB.aut.att.1 (hB.pure P hP hp)

end DeRhamReciprocity.F.BigImagePurityAscent

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SeparationOfDensity

variable {p : ℕ} [Fact p.Prime]

theorem oneOf {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem genOne {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom H r) : gen r 1 = 1 := by
  simp only [gen, oneOf h, map_one]

theorem genInv {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom H r) {a : G} (ha : a ∈ H) :
    gen r a⁻¹ = (gen r a)⁻¹ := by
  have e : r a⁻¹ = (r a)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h _ (inv_mem ha) _ ha, inv_mul_cancel, oneOf h]
  simp only [gen, e, map_inv]

theorem trInvDet {K : Type} [Field K] (x : Matrix (Fin 2) (Fin 2) K) (h : x.det ≠ 0) :
    x⁻¹.trace * x.det = x.trace := by
  rw [Matrix.inv_def, Matrix.trace_smul, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  field_simp
  ring

theorem tauDet (u : GL (Fin 2) (Ql p)) : u.val.trace * (u⁻¹).val.trace * u.val.det = u.val.trace ^ 2 := by
  have hd : u.val.det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det u.val).1 u.isUnit
    exact this.ne_zero
  have : (u⁻¹).val = u.val⁻¹ := Matrix.coe_units_inv u
  rw [this, mul_assoc, trInvDet _ hd]; ring

theorem tau_eq {A : Rep 2 (Ol p)} {H : Subgroup G} (hA : IsHom H A) {g : G} (hg : g ∈ H) :
    tau A g * (gen A g).val.det = (gen A g).val.trace ^ 2 := by
  unfold tau
  rw [genInv hA hg]
  exact tauDet _

def fS : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p) :=
  let a := fun i j : Fin 2 =>
    (MvPolynomial.X (Sum.inl (i, j)) : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p))
  let b := fun i j : Fin 2 =>
    (MvPolynomial.X (Sum.inr (i, j)) : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p))
  ((a 0 0 + a 1 1) ^ 2 - 4 * (a 0 0 * a 1 1 - a 0 1 * a 1 0)) *
    ((a 0 0 + a 1 1) ^ 2 * (b 0 0 * b 1 1 - b 0 1 * b 1 0) - (b 0 0 + b 1 1) ^ 2 * (a 0 0 * a 1 1 - a 0 1 * a 1 0))

theorem fS_eval (x y : Matrix (Fin 2) (Fin 2) (Ql p)) :
    MvPolynomial.eval (co2 x y) (fS (p := p)) =
      (x.trace ^ 2 - 4 * x.det) * (x.trace ^ 2 * y.det - y.trace ^ 2 * x.det) := by
  simp [fS, co2, Matrix.trace_fin_two, Matrix.det_fin_two]

theorem sepOfDens {F : Fld} {A A' : Rep 2 (Ol p)} (hA : IsRep (Gal F) A) (hA' : IsRep (Gal F) A')
    (hD : Dens F A A') : Sep F A A' := by
  intro N hN
  by_contra hc
  push Not at hc
  have hv : ∀ g ∈ CyclotomicTowerGalois p (F ⊔ N), MvPolynomial.eval (co2 (gen A (1 * g)).val (gen A' (1 * g)).val) (fS (p := p)) = 0 := by
    intro g hg
    have hgF : g ∈ Gal F := Gal_anti le_sup_left hg.1
    rw [one_mul, fS_eval]
    have e1 := tau_eq hA.1 hgF
    have e2 := tau_eq hA'.1 hgF
    rw [← e1, ← e2]
    by_cases h4 : tau A g = 4
    · rw [h4]; ring
    · rw [hc g hg.1 h4]; ring
  have h1 : (1 : G) ∈ CyclotomicTowerGalois p (F ⊔ N) := ⟨one_mem _, by simp only [eps]; rw [show (AlgEquiv.toRingEquiv (1 : G)) = 1 from rfl, map_one]; simp⟩
  have := hD N hN 1 (one_mem _) fS hv 1 h1 !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
  rw [one_mul, genOne hA.1, genOne hA'.1, fS_eval] at this
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two] at this

end SeparationOfDensity

open SeparationOfDensity in
theorem sepCrit_of (hJ : JointDensityDichotomy) (hT : AdjointQuotientTrace) : SepCrit := by
  intro p _ F N A A' hFN hN hA hA' hAd hSc hex
  obtain ⟨h, hh, hne⟩ := hex
  have hNF : Gal N ≤ Gal F := Gal_anti hFN
  rcases hJ p 2 2 F N A A' le_rfl hFN hN hA hA' hAd hSc with hD | hQ
  · exact sepOfDens hA hA' hD
  · exact absurd (hT p F (Gal N) A A' (fun a ha b hb => hA.1 a (hNF ha) b (hNF hb))
      (fun a ha b hb => hA'.1 a (hNF ha) b (hNF hb)) hQ h hh) hne

end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace CurveSeparation
open SeparationOfDensity

variable {p : ℕ} [Fact p.Prime]

theorem genMul {H : Subgroup G} {r : Rep 2 (Ol p)} (h : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen r (a * b) = gen r a * gen r b := by
  simp only [gen, h a ha b hb, map_mul]

theorem genNe {r : Rep 2 (Ol p)} {g : G} (h : r g ≠ 1) : (gen r g).val ≠ 1 := by
  intro h1
  apply h
  ext i j
  have := congrFun (congrFun h1 i) j
  simp only [gen, Matrix.GeneralLinearGroup.map] at this
  have e : (((r g : Matrix (Fin 2) (Fin 2) (Ol p)) i j : Ol p) : Ql p) = (1 : Matrix (Fin 2) (Fin 2) (Ql p)) i j := by
    simpa using this
  rw [e]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

theorem sepMono {F F' : Fld} {A A' : Rep 2 (Ol p)} (h : F ≤ F') (hS : Sep F' A A') : Sep F A A' := by
  intro N hN
  obtain ⟨g, hg, h1, h2⟩ := hS N hN
  exact ⟨g, Gal_anti (sup_le_sup_right h N) hg, h1, h2⟩

theorem genCj (x : G) (r : Rep 2 (Ol p)) (g : G) : gen (cjR x r) g = gen r (x⁻¹ * g * x) := rfl

theorem adIrr_conj {S S' : Subgroup G} {r : Rep 2 (Ol p)} {x : G} (hA : AdIrr S' (gen r))
    (h : ∀ g ∈ S', x * g * x⁻¹ ∈ S) : AdIrr S (gen (cjR x r)) := by
  intro W hW hi
  refine hA W hW fun g hg X hX => ?_
  have := hi _ (h g hg) X hX
  rwa [genCj, show x⁻¹ * (x * g * x⁻¹) * x = g by group] at this

theorem tauCj (x : G) (r : Rep 2 (Ol p)) (h : G) : tau (cjR x r) h = tau r (x⁻¹ * h * x) := by
  unfold tau; rw [genCj, genCj, show x⁻¹ * h⁻¹ * x = (x⁻¹ * h * x)⁻¹ by group]

theorem tauIn {H : Subgroup G} {r : Rep 2 (Ol p)} (hr : IsHom H r) {k y : G} (hk : k ∈ H) (hy : y ∈ H) :
    tau r (k⁻¹ * y * k) = tau r y := by
  unfold tau
  rw [show (k⁻¹ * y * k)⁻¹ = k⁻¹ * y⁻¹ * k by group,
    genMul hr (mul_mem (inv_mem hk) hy) hk, genMul hr (inv_mem hk) hy,
    genMul hr (mul_mem (inv_mem hk) (inv_mem hy)) hk, genMul hr (inv_mem hk) (inv_mem hy), genInv hr hk]
  simp only [Units.val_mul]
  rw [Matrix.trace_units_conj', Matrix.trace_units_conj']

def integralAdjointTrace (r : Rep 2 (Ol p)) (h : G) : Ol p := (r h).val.trace * (r h⁻¹).val.trace

theorem trG (r : Rep 2 (Ol p)) (g : G) : (gen r g).val.trace = algebraMap (Ol p) (Ql p) (r g).val.trace := by
  simp [gen, Matrix.trace, Matrix.GeneralLinearGroup.map]

theorem algebraMap_integralAdjointTrace (r : Rep 2 (Ol p)) (h : G) : algebraMap (Ol p) (Ql p) (integralAdjointTrace r h) = tau r h := by
  simp only [integralAdjointTrace, tau, map_mul, trG]

theorem exists_adjointTrace_ne_conjRep (hJ0 : JointDensityDichotomy) (hJ1 : JointDensityByDimension) (hPS : UnipotentSeparates) {K L M : Fld} {s : ℕ} {Y : Fin s → Rep 2 (Ol p)}
    {E : Rep 2 (Ol p)} (hKf : FiniteDimensional ℚ K) (hE : IsRep (Gal K) E) (hB : HasBigAdjointImage K E)
    (hP : IsUnipotentAuxiliaryPlace L M K Y E) (hMK : M ≤ K) (hY : ∀ t, IsRep (Gal M) (Y t)) {N₀ : Fld} (hKN : K ≤ N₀)
    (hNf : FiniteDimensional ℚ N₀) (hnor : ∀ x : G, ∀ g ∈ Gal N₀, x⁻¹ * g * x ∈ Gal N₀) :
    (∀ y ∈ Gal L, y ∉ Gal M → ∃ h ∈ Gal N₀, tau E h ≠ tau (cjR y E) h) ∧
      ∀ y ∈ Gal L, ∀ t, ∃ h ∈ Gal N₀, tau E h ≠ tau (cjR y (Y t)) h := by
  obtain ⟨P₀, -, -, hNZ, hU1, hU2, huni⟩ := hP
  obtain ⟨u, hu, hEu⟩ := hNZ N₀ hNf
  have hNK : Gal N₀ ≤ Gal K := Gal_anti hKN
  have hKM : Gal K ≤ Gal M := Gal_anti hMK
  have hAd := ((hJ1 hJ0 p 2 2 K E E hKf hE hE hB).2.2.2 N₀ hKN hNf).1
  have hom : IsHom (Gal N₀) E := fun a ha b hb => hE.1 a (hNK ha) b (hNK hb)
  have homC : ∀ {H : Subgroup G} (r : Rep 2 (Ol p)), IsHom H r → Gal K ≤ H → ∀ y : G, IsHom (Gal N₀) (cjR y r) := by
    intro H r hr hKH y a ha b hb
    show r (y⁻¹ * (a * b) * y) = r (y⁻¹ * a * y) * r (y⁻¹ * b * y)
    rw [show y⁻¹ * (a * b) * y = (y⁻¹ * a * y) * (y⁻¹ * b * y) by group]
    exact hr _ (hKH (hNK (hnor y a ha))) _ (hKH (hNK (hnor y b hb)))
  refine ⟨fun y hy hyM => ?_, fun y hy t => ?_⟩
  · exact hPS p (Gal N₀) E (cjR y E) u hu.2 hom (homC E hE.1 le_rfl y) hAd (genNe hEu) (huni u hu.1)
      (hU1 y hy hyM u hu.1)
  · exact hPS p (Gal N₀) E (cjR y (Y t)) u hu.2 hom (homC (Y t) (hY t).1 hKM y) hAd (genNe hEu) (huni u hu.1)
      (hU2 y hy t u hu.1)

end CurveSeparation
end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SeparationScalarCongruence
open SeparationOfDensity CurveSeparation

variable {p : ℕ} [Fact p.Prime]

theorem isHom_cjR_of_conj_mem {H H' : Subgroup G} {B : Rep 2 (Ol p)} {x : G} (hB : IsHom H B) (hx : ∀ g ∈ H', x⁻¹ * g * x ∈ H) :
    IsHom H' (cjR x B) := by
  intro a ha b hb
  show B (x⁻¹ * (a * b) * x) = B (x⁻¹ * a * x) * B (x⁻¹ * b * x)
  rw [show x⁻¹ * (a * b) * x = (x⁻¹ * a * x) * (x⁻¹ * b * x) by group]
  exact hB _ (hx a ha) _ (hx b hb)

theorem clsTau {H : Subgroup G} {B : Rep 2 (Ol p)} (hB : IsHom H B) {σ t h : G} (hk : t⁻¹ * σ ∈ H)
    (hy : t⁻¹ * h * t ∈ H) : tau (cjR σ B) h = tau (cjR t B) h := by
  rw [tauCj, tauCj, show σ⁻¹ * h * σ = (t⁻¹ * σ)⁻¹ * (t⁻¹ * h * t) * (t⁻¹ * σ) by group]
  exact tauIn hB hk hy

theorem liftTau {H : Subgroup G} {A : Rep 2 (Ol p)} (hA : IsHom H A) {h g : G} (hh : h ∈ H) (hg : g ∈ H)
    (e : A h = A g) : tau A h = tau A g := by
  unfold tau
  have : gen A h = gen A g := by simp only [gen, e]
  rw [genInv hA hh, genInv hA hg, this]

theorem charOne : (1 : Matrix (Fin 2) (Fin 2) (kl p)).charpoly = (X - C 1) ^ 2 := by
  rw [Matrix.charpoly_one]; simp

theorem scalOne {S : Subgroup G} {N₀ : Fld} {B : Rep 2 (Ol p)} {x : G} (hred : ∀ g ∈ Gal N₀, red B g = 1)
    (hS : ∀ g ∈ S, x⁻¹ * g * x ∈ Gal N₀) : Scal S (cjR x B) := by
  intro g hg
  refine ⟨1, ?_⟩
  show (red B (x⁻¹ * g * x)).val.charpoly = _
  rw [hred _ (hS g hg), Units.val_one, charOne]

theorem scalCong {S : Subgroup G} {F N₀ : Fld} {r E : Rep 2 (Ol p)} {x : G} (hC : Cong F r E)
    (hred : ∀ g ∈ Gal N₀, red E g = 1) (hS : ∀ g ∈ S, x⁻¹ * g * x ∈ Gal N₀) (hF : ∀ g ∈ S, x⁻¹ * g * x ∈ Gal F) :
    Scal S (cjR x r) := by
  intro g hg
  refine ⟨1, ?_⟩
  show (red r (x⁻¹ * g * x)).val.charpoly = _
  rw [hC _ (hF g hg), hred _ (hS g hg), Units.val_one, charOne]

theorem sepGen (hSC : SepCrit) (hNC : NCl) {F₀ F₂ N₀ : Fld} {B A' : Rep 2 (Ol p)} {x h : G} (hF₀ : F₀ ≤ F₂)
    (hF₂ : FiniteDimensional ℚ F₂) (hN₀ : FiniteDimensional ℚ N₀) (hA : IsRep (Gal F₂) (cjR x B))
    (hA' : IsRep (Gal F₂) A') (hAd : ∀ N : Fld, F₀ ≤ N → FiniteDimensional ℚ N → AdIrr (Gal N) (gen B))
    (hSc : Scal (Gal (F₂ ⊔ N₀)) (cjR x B)) (hh : h ∈ Gal F₂) (hh0 : h ∈ Gal N₀)
    (hne : tau (cjR x B) h ≠ tau A' h) : Sep F₂ (cjR x B) A' := by
  obtain ⟨N', hN', hN'f, hnor⟩ := hNC (F₂ ⊔ N₀) (fd_sup hF₂ hN₀)
  have hAd1 : AdIrr (Gal (F₂ ⊔ N₀)) (gen (cjR x B)) := by
    refine adIrr_conj (hAd N' (hF₀.trans (le_sup_left.trans hN')) hN'f) fun g hg => Gal_anti hN' ?_
    have := hnor x⁻¹ g hg
    rwa [inv_inv] at this
  exact hSC p F₂ (F₂ ⊔ N₀) (cjR x B) A' le_sup_left (fd_sup hF₂ hN₀) hA hA' hAd1 hSc
    ⟨h, mem_Gal_sup.2 ⟨hh, hh0⟩, hne⟩

end SeparationScalarCongruence
end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace TraceInvariantPolynomial
open SeparationOfDensity CurveSeparation SeparationScalarCongruence

variable {p : ℕ} [Fact p.Prime]

def vr (F : Fld) (y : G) : Gal F := if hy : y ∈ Gal F then ⟨y, hy⟩ else 1

theorem eval_trace_X_vr {F : Fld} {y : G} (hy : y ∈ Gal F) (r : Rep 2 (Ol p)) :
    MvPolynomial.eval (fun g : Gal F => (r g).val.trace) (MvPolynomial.X (vr F y)) = (r y).val.trace := by
  simp [vr, hy]

def tP (F : Fld) (σ h : G) : MvPolynomial (Gal F) (Ol p) :=
  MvPolynomial.X (vr F (σ⁻¹ * h * σ)) * MvPolynomial.X (vr F (σ⁻¹ * h⁻¹ * σ))

theorem eval_trace_tP_eq_tauO {F : Fld} {σ h : G} (h1 : σ⁻¹ * h * σ ∈ Gal F) (h2 : σ⁻¹ * h⁻¹ * σ ∈ Gal F) (r : Rep 2 (Ol p)) :
    MvPolynomial.eval (fun g : Gal F => (r g).val.trace) (tP F σ h) = integralAdjointTrace (cjR σ r) h := by
  simp only [tP, map_mul, eval_trace_X_vr h1, eval_trace_X_vr h2, integralAdjointTrace]; rfl

theorem integralAdjointTrace_eq {A B : Rep 2 (Ol p)} {h g : G} (e : tau A h = tau B g) : integralAdjointTrace A h = integralAdjointTrace B g :=
  Subtype.ext ((algebraMap_integralAdjointTrace A h).trans (e.trans (algebraMap_integralAdjointTrace B g).symm))

theorem tau_ne {A B : Rep 2 (Ol p)} {h : G} {c : Ol p} (e : integralAdjointTrace A h - c ≠ 0) (hc : tau B h = algebraMap (Ol p) (Ql p) c) :
    tau A h ≠ tau B h := by
  intro h0
  apply e
  rw [sub_eq_zero]
  exact Subtype.ext ((algebraMap_integralAdjointTrace A h).trans (h0.trans hc))

end TraceInvariantPolynomial
end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace WitnessPolynomials
open SeparationOfDensity CurveSeparation SeparationScalarCongruence TraceInvariantPolynomial

variable {p : ℕ} [Fact p.Prime]

def fN {I : Type} (F M : Fld) (σ : I → G) (hh : I → I → G) (ii : I × I) : MvPolynomial (Gal F) (Ol p) :=
  if (σ ii.1)⁻¹ * σ ii.2 ∈ Gal M then 1 else tP F (σ ii.1) (hh ii.1 ii.2) - tP F (σ ii.2) (hh ii.1 ii.2)

def conjugateBlockFactor {I : Type} {s : ℕ} (F L : Fld) (T : Finset G) (σ : I → G) (hh : I → G → Fin s → G)
    (c : I → G → Fin s → Ol p) (j : I × T × Fin s) : MvPolynomial (Gal F) (Ol p) :=
  if j.2.1.1 ∈ Gal L then tP F (σ j.1) (hh j.1 j.2.1 j.2.2) - MvPolynomial.C (c j.1 j.2.1 j.2.2) else 1

def WitnessTracePolynomial {I : Type} [Fintype I] {s : ℕ} (F L M : Fld) (T : Finset G) (σ : I → G) (h0 : I → I → G)
    (h1 : I → G → Fin s → G) (c : I → G → Fin s → Ol p) : MvPolynomial (Gal F) (Ol p) :=
  if ∀ i, ∀ g ∈ Gal F, (σ i)⁻¹ * g * σ i ∈ Gal F then (∏ ii, fN F M σ h0 ii) * ∏ j, conjugateBlockFactor F L T σ h1 c j else 1

end WitnessPolynomials
end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace WitnessOverField
open SeparationOfDensity CurveSeparation SeparationScalarCongruence TraceInvariantPolynomial WitnessPolynomials

variable {p : ℕ} [Fact p.Prime]

theorem exists_witness_over_field (hSC : SepCrit) (hJ0 : JointDensityDichotomy) (hJ1 : JointDensityByDimension) (hNC : NCl) (hCR : ConjRep)
    {L M K Kc N₀ F : Fld} {s : ℕ} {Y : Fin s → Rep 2 (Ol p)} {E : Rep 2 (Ol p)} {I : Type} [Fintype I]
    (σF : Fld → I → G) (hσL : ∀ i, σF F i ∈ Gal L) (T : Finset G) (hT : ∀ x : G, ∃ t ∈ T, t⁻¹ * x ∈ Gal K)
    (hLM : L ≤ M) (hMK : M ≤ K) (hKKc : K ≤ Kc) (hKcN : Kc ≤ N₀) (hN₀f : FiniteDimensional ℚ N₀)
    (hKcf : FiniteDimensional ℚ Kc)
    (hnor : ∀ x : G, ∀ g ∈ Gal N₀, x⁻¹ * g * x ∈ Gal N₀) (hnorc : ∀ x : G, ∀ g ∈ Gal Kc, x⁻¹ * g * x ∈ Gal Kc)
    (hE : IsRep (Gal K) E) (hY : ∀ u, IsRep (Gal M) (Y u))
    (hYAd : ∀ u (N : Fld), M ≤ N → FiniteDimensional ℚ N → AdIrr (Gal N) (gen (Y u)))
    (hredE : ∀ g ∈ Gal N₀, red E g = 1) (hredY : ∀ u, ∀ g ∈ Gal N₀, red (Y u) g = 1)
    (hFf : FiniteDimensional ℚ F)
    (lf : G → G) (hlf : ∀ g ∈ Gal N₀, lf g ∈ Gal (Kc ⊔ F) ∧ lf g ∈ Gal N₀ ∧ (∀ t ∈ T, cjR t E (lf g) = cjR t E g) ∧
      ∀ t ∈ T, ∀ u, cjR t (Y u) (lf g) = cjR t (Y u) g)
    (g₀ : G → G → G) (hg₀ : ∀ t t', g₀ t t' ∈ Gal N₀) (g₁ : G → G → Fin s → G) (hg₁ : ∀ t t' u, g₁ t t' u ∈ Gal N₀)
    (D : Ol p)
    (hD₀ : ∀ t ∈ T, ∀ t' ∈ T, t ∈ Gal L → t' ∈ Gal L → t⁻¹ * t' ∉ Gal M →
      integralAdjointTrace (cjR t E) (g₀ t t') - integralAdjointTrace (cjR t' E) (g₀ t t') ∣ D)
    (hD₁ : ∀ t ∈ T, ∀ t' ∈ T, ∀ u, t ∈ Gal L → t' ∈ Gal L →
      integralAdjointTrace (cjR t E) (g₁ t t' u) - integralAdjointTrace (cjR t' (Y u)) (g₁ t t' u) ∣ D)
    (k : ℕ) (hk : ¬ (p : Ol p) ^ k ∣ D ^ (Fintype.card I * Fintype.card I + Fintype.card I * (T.card * s))) :
    HasTracePolynomialWitness k F E fun r => HasBigAdjointImage F r → AdditionalBlockSeparation L M Y I σF F r := by
  have hKL : Gal K ≤ Gal L := Gal_anti (hLM.trans hMK)
  have hKM : Gal K ≤ Gal M := Gal_anti hMK
  have hN₀Kc : Gal N₀ ≤ Gal Kc := Gal_anti hKcN
  have hKcK : Gal Kc ≤ Gal K := Gal_anti hKKc
  have hFF₂ : Gal (Kc ⊔ F) ≤ Gal F := Gal_anti le_sup_right
  choose t ht hti using fun i => hT (σF F i)
  have htL : ∀ i, t i ∈ Gal L := fun i => by
    have := mul_mem (hσL i) (inv_mem (hKL (hti i))); simpa using this
  have hEv : ∀ g ∈ Gal N₀, ∀ i, tau (cjR (σF F i) E) (lf g) = tau (cjR (t i) E) g := by
    intro g hg i
    obtain ⟨-, hh2, hh3, -⟩ := hlf g hg
    rw [clsTau hE.1 (hti i) (hKcK (hN₀Kc (hnor (t i) _ hh2)))]
    exact liftTau (isHom_cjR_of_conj_mem hE.1 fun x hx => hKcK (hnorc (t i) x hx)) (hN₀Kc hh2) (hN₀Kc hg) (hh3 (t i) (ht i))
  have hYv : ∀ g ∈ Gal N₀, ∀ (x' t' : G) u, t' ∈ T → t'⁻¹ * x' ∈ Gal K →
      tau (cjR x' (Y u)) (lf g) = tau (cjR t' (Y u)) g := by
    intro g hg x' t' u ht' hk'
    obtain ⟨-, hh2, -, hh4⟩ := hlf g hg
    rw [clsTau (hY u).1 (hKM hk') (hKM (hKcK (hN₀Kc (hnor t' _ hh2))))]
    exact liftTau (isHom_cjR_of_conj_mem (hY u).1 fun x hx => hKM (hKcK (hnorc t' x hx))) (hN₀Kc hh2) (hN₀Kc hg) (hh4 t' ht' u)
  have hmem : ∀ (hP : ∀ i, ∀ g ∈ Gal F, (σF F i)⁻¹ * g * σF F i ∈ Gal F) (g : G), g ∈ Gal N₀ → ∀ i,
      (σF F i)⁻¹ * lf g * σF F i ∈ Gal F ∧ (σF F i)⁻¹ * (lf g)⁻¹ * σF F i ∈ Gal F := fun hP g hg i =>
    ⟨hP i _ (hFF₂ (hlf g hg).1), hP i _ (hFF₂ (inv_mem (hlf g hg).1))⟩
  refine ⟨WitnessTracePolynomial F L M T (σF F) (fun i i' => lf (g₀ (t i) (t i'))) (fun i t' u => lf (g₁ (t i) t' u))
    (fun i t' u => integralAdjointTrace (cjR t' (Y u)) (g₁ (t i) t' u)), ?_, ?_⟩
  · intro hdv
    apply hk
    refine dvd_trans hdv ?_
    by_cases hP : ∀ i, ∀ g ∈ Gal F, (σF F i)⁻¹ * g * σF F i ∈ Gal F
    · simp only [WitnessTracePolynomial, if_pos hP, map_mul, map_prod]
      rw [pow_add]
      refine mul_dvd_mul ?_ ?_
      · rw [show Fintype.card I * Fintype.card I = (Finset.univ : Finset (I × I)).card by
          simp [Fintype.card_prod], ← Finset.prod_const]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun ii _ => ?_
        simp only [fN]
        split_ifs with hM
        · simp
        · have hg := hg₀ (t ii.1) (t ii.2)
          obtain ⟨m1, m2⟩ := hmem hP _ hg ii.1
          obtain ⟨m3, m4⟩ := hmem hP _ hg ii.2
          rw [map_sub, eval_trace_tP_eq_tauO m1 m2 E, eval_trace_tP_eq_tauO m3 m4 E, integralAdjointTrace_eq (hEv _ hg ii.1), integralAdjointTrace_eq (hEv _ hg ii.2)]
          refine hD₀ _ (ht _) _ (ht _) (htL _) (htL _) fun hm => hM ?_
          rw [show (σF F ii.1)⁻¹ * σF F ii.2 =
            ((t ii.1)⁻¹ * σF F ii.1)⁻¹ * ((t ii.1)⁻¹ * t ii.2) * ((t ii.2)⁻¹ * σF F ii.2) by group]
          exact mul_mem (mul_mem (inv_mem (hKM (hti _))) hm) (hKM (hti _))
      · rw [show Fintype.card I * (T.card * s) = (Finset.univ : Finset (I × T × Fin s)).card by
          simp [Fintype.card_prod], ← Finset.prod_const]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
        simp only [conjugateBlockFactor]
        split_ifs with hL
        · have hg := hg₁ (t j.1) j.2.1.1 j.2.2
          obtain ⟨m1, m2⟩ := hmem hP _ hg j.1
          rw [map_sub, eval_trace_tP_eq_tauO m1 m2 E, MvPolynomial.eval_C, integralAdjointTrace_eq (hEv _ hg j.1)]
          exact hD₁ _ (ht _) _ j.2.1.2 j.2.2 (htL _) hL
        · simp
    · simp [WitnessTracePolynomial, if_neg hP]
  · intro r hr hC hQ hBig hP
    simp only [WitnessTracePolynomial, if_pos hP, map_mul, map_prod] at hQ
    have hQ0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hQ)
    have hQ1 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hQ)
    have hAdr : ∀ N : Fld, F ≤ N → FiniteDimensional ℚ N → AdIrr (Gal N) (gen r) :=
      fun N h1 h2 => ((hJ1 hJ0 p 2 2 F r r hFf hr hr hBig).2.2.2 N h1 h2).1
    have hF₂ : FiniteDimensional ℚ (Kc ⊔ F : Fld) := fd_sup hKcf hFf
    have hRep : ∀ i, IsRep (Gal (Kc ⊔ F)) (cjR (σF F i) r) := fun i =>
      hCR p 2 (Gal F) (Gal (Kc ⊔ F)) r (σF F i) hr fun g hg => hP i g (hFF₂ hg)
    have hRepY : ∀ u (x' : G), IsRep (Gal (Kc ⊔ F)) (cjR x' (Y u)) := fun u x' =>
      hCR p 2 (Gal M) (Gal (Kc ⊔ F)) (Y u) x' (hY u) fun g hg => hKM (hKcK (hnorc x' g (Gal_anti le_sup_left hg)))
    have hSc : ∀ i, Scal (Gal ((Kc ⊔ F) ⊔ N₀)) (cjR (σF F i) r) := fun i =>
      scalCong hC hredE (fun g hg => hnor _ g (mem_Gal_sup.1 hg).2) (fun g hg => hP i g (hFF₂ (mem_Gal_sup.1 hg).1))
    refine ⟨fun i i' hM => ?_, fun i x' hx' u => ?_⟩
    · have hf := hQ0 (i, i') (Finset.mem_univ _)
      simp only [fN, if_neg hM] at hf
      have hg := hg₀ (t i) (t i')
      obtain ⟨hh1, hh2, -, -⟩ := hlf _ hg
      obtain ⟨m1, m2⟩ := hmem hP _ hg i
      obtain ⟨m3, m4⟩ := hmem hP _ hg i'
      rw [map_sub, eval_trace_tP_eq_tauO m1 m2 r, eval_trace_tP_eq_tauO m3 m4 r] at hf
      exact sepMono le_sup_right (sepGen hSC hNC le_sup_right hF₂ hN₀f (hRep i) (hRep i') hAdr (hSc i) hh1 hh2
        (tau_ne hf (algebraMap_integralAdjointTrace _ _).symm))
    · obtain ⟨t', ht', hk'⟩ := hT x'
      have ht'L : t' ∈ Gal L := by have := mul_mem hx' (inv_mem (hKL hk')); simpa using this
      have hf := hQ1 (i, ⟨t', ht'⟩, u) (Finset.mem_univ _)
      simp only [conjugateBlockFactor, if_pos ht'L] at hf
      have hg := hg₁ (t i) t' u
      obtain ⟨hh1, hh2, -, -⟩ := hlf _ hg
      obtain ⟨m1, m2⟩ := hmem hP _ hg i
      rw [map_sub, MvPolynomial.eval_C, eval_trace_tP_eq_tauO m1 m2 r] at hf
      have hne := tau_ne hf ((hYv _ hg x' t' u ht' hk').trans (algebraMap_integralAdjointTrace _ _).symm)
      have hSY : Scal (Gal ((Kc ⊔ F) ⊔ N₀)) (cjR x' (Y u)) :=
        scalOne (hredY u) fun g hg => hnor x' g (mem_Gal_sup.1 hg).2
      exact ⟨sepMono le_sup_right (sepGen hSC hNC le_sup_right hF₂ hN₀f (hRep i) (hRepY u x') hAdr (hSc i) hh1 hh2 hne),
        sepMono le_sup_right (sepGen hSC hNC (hMK.trans (hKKc.trans le_sup_left)) hF₂ hN₀f (hRepY u x') (hRep i)
          (hYAd u) hSY hh1 hh2 (Ne.symm hne))⟩

end WitnessOverField
end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace WitnessMonotoneClasses
open SeparationOfDensity CurveSeparation SeparationScalarCongruence TraceInvariantPolynomial WitnessPolynomials WitnessOverField

variable {p : ℕ} [Fact p.Prime]

theorem valPow (x : Ol p) (hx : x ≠ 0) : ∃ k : ℕ, ¬ (p : Ol p) ^ k ∣ x := by
  have h1 : ‖((p : Ol p) : Ql p)‖ < 1 := by
    have : ((p : Ol p) : Ql p) = algebraMap ℚ_[p] (Ql p) (p : ℚ_[p]) := by simp
    rw [this, norm_algebraMap']; exact Padic.norm_p_lt_one
  have h0 : 0 < ‖(x : Ql p)‖ := norm_pos_iff.2 fun h => hx (Subtype.ext h)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h0 h1
  refine ⟨k, fun ⟨y, hy⟩ => ?_⟩
  have hy' : (x : Ql p) = ((p : Ol p) : Ql p) ^ k * (y : Ql p) := by rw [hy]; simp
  have hy1 : ‖(y : Ql p)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2
  rw [hy', norm_mul, norm_pow] at hk
  have : ‖((p : Ol p) : Ql p)‖ ^ k * ‖(y : Ql p)‖ ≤ ‖((p : Ol p) : Ql p)‖ ^ k :=
    mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hy1
  linarith

theorem uWit_mono {n : ℕ} {K : Fld} {r : Rep n (Ol p)} {Φ Φ' : Fld → Rep n (Ol p) → Prop}
    (h : HasBoundedValuationWitnesses K r Φ) (hm : ∀ F x, Φ F x → Φ' F x) : HasBoundedValuationWitnesses K r Φ' := by
  obtain ⟨k, Y, hY, hw⟩ := h
  refine ⟨k, Y, hY, fun F hF hFd hD => ?_⟩
  obtain ⟨Q, hQ, hQ'⟩ := hw F hF hFd hD
  exact ⟨Q, hQ, fun r' h1 h2 h3 => hm F r' (hQ' r' h1 h2 h3)⟩

theorem integralAdjointTrace_sub_ne_zero {A B : Rep 2 (Ol p)} {h g : G} (e : tau A h ≠ tau B g) : integralAdjointTrace A h - integralAdjointTrace B g ≠ 0 := by
  intro h0
  apply e
  rw [← algebraMap_integralAdjointTrace, ← algebraMap_integralAdjointTrace, sub_eq_zero.1 h0]

theorem exists_adjointTrace_conjRep_ne {L M N₀ : Fld} {E : Rep 2 (Ol p)} (hnor : ∀ x : G, ∀ g ∈ Gal N₀, x⁻¹ * g * x ∈ Gal N₀)
    (hA : ∀ y ∈ Gal L, y ∉ Gal M → ∃ h ∈ Gal N₀, tau E h ≠ tau (cjR y E) h) (t t' : G) :
    ∃ g ∈ Gal N₀, t ∈ Gal L → t' ∈ Gal L → t⁻¹ * t' ∉ Gal M → tau (cjR t E) g ≠ tau (cjR t' E) g := by
  by_cases hc : t ∈ Gal L ∧ t' ∈ Gal L ∧ t⁻¹ * t' ∉ Gal M
  · obtain ⟨h, hh, hne⟩ := hA _ (mul_mem (inv_mem hc.1) hc.2.1) hc.2.2
    refine ⟨t * h * t⁻¹, by simpa using hnor t⁻¹ h hh, fun _ _ _ => ?_⟩
    rw [tauCj, tauCj]
    rw [tauCj] at hne
    convert hne using 2 <;> group
  · exact ⟨1, one_mem _, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩

theorem exists_adjointTrace_conjRep_ne_block {L N₀ : Fld} {E B : Rep 2 (Ol p)} (hnor : ∀ x : G, ∀ g ∈ Gal N₀, x⁻¹ * g * x ∈ Gal N₀)
    (hB : ∀ y ∈ Gal L, ∃ h ∈ Gal N₀, tau E h ≠ tau (cjR y B) h) (t t' : G) :
    ∃ g ∈ Gal N₀, t ∈ Gal L → t' ∈ Gal L → tau (cjR t E) g ≠ tau (cjR t' B) g := by
  by_cases hc : t ∈ Gal L ∧ t' ∈ Gal L
  · obtain ⟨h, hh, hne⟩ := hB _ (mul_mem (inv_mem hc.1) hc.2)
    refine ⟨t * h * t⁻¹, by simpa using hnor t⁻¹ h hh, fun _ _ => ?_⟩
    rw [tauCj, tauCj]
    rw [tauCj] at hne
    convert hne using 2 <;> group
  · exact ⟨1, one_mem _, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩

end WitnessMonotoneClasses
end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SeparationWitnessAssembly
open SeparationOfDensity CurveSeparation SeparationScalarCongruence TraceInvariantPolynomial WitnessPolynomials WitnessOverField WitnessMonotoneClasses

variable {p : ℕ} [Fact p.Prime]

def dZ (L M : Fld) (E : Rep 2 (Ol p)) (g₀ : G → G → G) (t t' : G) : Ol p :=
  if t ∈ Gal L ∧ t' ∈ Gal L ∧ t⁻¹ * t' ∉ Gal M then integralAdjointTrace (cjR t E) (g₀ t t') - integralAdjointTrace (cjR t' E) (g₀ t t') else 1

def dO {s : ℕ} (L : Fld) (E : Rep 2 (Ol p)) (Y : Fin s → Rep 2 (Ol p)) (g₁ : G → G → Fin s → G) (t t' : G)
    (u : Fin s) : Ol p :=
  if t ∈ Gal L ∧ t' ∈ Gal L then integralAdjointTrace (cjR t E) (g₁ t t' u) - integralAdjointTrace (cjR t' (Y u)) (g₁ t t' u) else 1

theorem rankTwoBlockProperties_of (hK : AvoidFieldsAndWitnesses) (hFr : FrattiniAvoidFieldKeepsJointImage) (hWB : BigImageHasWitnesses) (hJ0 : JointDensityDichotomy) (hJ1 : JointDensityByDimension) (hT0 : AdjointQuotientTrace) (hPS : UnipotentSeparates)
    (hNC : NCl) (hNF : NormalClosureCMField) (hCo : GaloisSubgroupFiniteLeftCosets) (hCR : ConjRep) : RankTwoBlockProperties := by
  intro p s _ L M K Y E I _ σF hσL hFd hLM hMK hE hBE hYo hP
  have hSC := sepCrit_of hJ0 hT0
  have hKf : FiniteDimensional ℚ K := hFd.1.fd
  have hMf : FiniteDimensional ℚ M :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hMK).toLinearMap
      (IntermediateField.inclusion hMK).injective
  have hKM : Gal K ≤ Gal M := Gal_anti hMK
  obtain ⟨Kc, hKKc, hKcFd, hnorc⟩ := hNF K hFd
  have hKcf : FiniteDimensional ℚ Kc := hKcFd.1.fd
  have hKcK : Gal Kc ≤ Gal K := Gal_anti hKKc
  have hYK : ∀ u, IsRep (Gal K) (Y u) := fun u =>
    ⟨fun a ha b hb => (hYo u).1.1 a (hKM ha) b (hKM hb), (hYo u).1.2.mono fun x hx => hKM hx⟩
  obtain ⟨ME, hME, hredE⟩ := hK.2.2.2.2.2.2.2.2.1 p 2 K E hFd hE
  choose MY hMY hredY using fun u => hK.2.2.2.2.2.2.2.2.1 p 2 K (Y u) hFd (hYK u)
  have : ∀ u, FiniteDimensional ℚ (MY u) := fun u => (hMY u).fin
  have : FiniteDimensional ℚ ME := hME.fin
  have : FiniteDimensional ℚ Kc := hKcf
  obtain ⟨N₀, hN₀le, hN₀f, hnor⟩ := hNC (Kc ⊔ ME ⊔ ⨆ u, MY u) inferInstance
  have hKcN : Kc ≤ N₀ := le_sup_left.trans (le_sup_left.trans hN₀le)
  have hN₀Kc : Gal N₀ ≤ Gal Kc := Gal_anti hKcN
  have hredE' : ∀ g ∈ Gal N₀, red E g = 1 := fun g hg =>
    hredE g (Gal_anti (le_sup_right.trans (le_sup_left.trans hN₀le)) hg)
  have hredY' : ∀ u, ∀ g ∈ Gal N₀, red (Y u) g = 1 := fun u g hg =>
    hredY u g (Gal_anti ((le_iSup MY u).trans (le_sup_right.trans hN₀le)) hg)
  obtain ⟨T, hT⟩ := hCo K hKf
  obtain ⟨hA, hB⟩ := exists_adjointTrace_ne_conjRep hJ0 hJ1 hPS hKf hE hBE hP hMK (fun u => (hYo u).1) (hKKc.trans hKcN) hN₀f hnor
  choose g₀ hg₀ hs₀ using exists_adjointTrace_conjRep_ne hnor hA
  choose g₁ hg₁ hs₁ using fun t t' (u : Fin s) => exists_adjointTrace_conjRep_ne_block (B := Y u) hnor (fun y hy => hB y hy u) t t'
  have hd₀ : ∀ t t', dZ L M E g₀ t t' ≠ 0 := fun t t' => by
    unfold dZ
    split_ifs with hc
    · exact integralAdjointTrace_sub_ne_zero (hs₀ t t' hc.1 hc.2.1 hc.2.2)
    · exact one_ne_zero
  have hd₁ : ∀ t t' u, dO L E Y g₁ t t' u ≠ 0 := fun t t' u => by
    unfold dO
    split_ifs with hc
    · exact integralAdjointTrace_sub_ne_zero (hs₁ t t' u hc.1 hc.2)
    · exact one_ne_zero
  set D : Ol p := (∏ t ∈ T, ∏ t' ∈ T, dZ L M E g₀ t t') * ∏ t ∈ T, ∏ t' ∈ T, ∏ u, dO L E Y g₁ t t' u with hDdef
  have hD : D ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun t _ => Finset.prod_ne_zero_iff.2 fun t' _ => hd₀ t t')
    (Finset.prod_ne_zero_iff.2 fun t _ => Finset.prod_ne_zero_iff.2 fun t' _ =>
      Finset.prod_ne_zero_iff.2 fun u _ => hd₁ t t' u)
  obtain ⟨k, hk⟩ := valPow _ (pow_ne_zero (Fintype.card I * Fintype.card I + Fintype.card I * (T.card * s)) hD)
  obtain ⟨Y', hY', hNY', hlift⟩ := hFr p Kc (T ⊕ (T × Fin s)) (fun _ => 2)
    (fun j => Sum.elim (fun t : T => cjR t.1 E) (fun tu : T × Fin s => cjR tu.1.1 (Y tu.2)) j) N₀ hKcFd
    (fun j => by
      rcases j with t | ⟨t, u⟩
      · exact hCR p 2 (Gal K) (Gal Kc) E t.1 hE fun g hg => hKcK (hnorc t.1 g hg)
      · exact hCR p 2 (Gal M) (Gal Kc) (Y u) t.1 (hYo u).1 fun g hg => hKM (hKcK (hnorc t.1 g hg))) hN₀f
  have : FiniteDimensional ℚ Y' := hY'.fin
  obtain ⟨Yv, hYv, hYvle⟩ := hK.1 K (Kc ⊔ Y') hFd inferInstance
  have uS : HasBoundedValuationWitnesses K E fun F r => HasBigAdjointImage F r → AdditionalBlockSeparation L M Y I σF F r := by
    refine ⟨k, Yv, hYv, fun F hKF hFdF hDj => ?_⟩
    have hFf : FiniteDimensional ℚ F := hFdF.1.fd
    have hDj' : LinearlyDisjointFromGalois Kc (Kc ⊔ F) Y' := hK.2.2.2.2.1 Kc (Kc ⊔ F) Y' Yv
      (hK.2.2.2.2.2.1 K Kc F Yv hKKc (le_sup_left.trans hYvle) hDj) (le_sup_right.trans hYvle)
    have hl := hlift (Kc ⊔ F) le_sup_left (fd_sup hKcf hFf) hDj'
    choose! lf hlf1 hlf2 hlf3 hlf4 using fun g (hg : g ∈ Gal N₀) => hl g (hN₀Kc hg)
    refine exists_witness_over_field hSC hJ0 hJ1 hNC hCR σF (hσL F) T hT hLM hMK hKKc hKcN hN₀f hKcf hnor hnorc hE
      (fun u => (hYo u).1)
      (fun u N h1 h2 => ((hJ1 hJ0 p 2 2 M (Y u) (Y u) hMf (hYo u).1 (hYo u).1 (hYo u).2).2.2.2 N h1 h2).1)
      hredE' hredY' hFf lf (fun g hg => ⟨hlf1 g hg, ?_, fun t ht => hlf4 g hg (Sum.inl ⟨t, ht⟩),
        fun t ht u => hlf4 g hg (Sum.inr (⟨t, ht⟩, u))⟩) g₀ hg₀ g₁ hg₁ D ?_ ?_ k hk
    · have := mul_mem hg (inv_mem (hlf3 g hg)); simpa using this
    · intro t ht t' ht' h1 h2 h3
      have e : dZ L M E g₀ t t' = integralAdjointTrace (cjR t E) (g₀ t t') - integralAdjointTrace (cjR t' E) (g₀ t t') := if_pos ⟨h1, h2, h3⟩
      rw [← e]
      exact dvd_mul_of_dvd_left (dvd_trans (Finset.dvd_prod_of_mem (fun t' => dZ L M E g₀ t t') ht')
        (Finset.dvd_prod_of_mem (fun t => ∏ t' ∈ T, dZ L M E g₀ t t') ht)) _
    · intro t ht t' ht' u h1 h2
      have e : dO L E Y g₁ t t' u = integralAdjointTrace (cjR t E) (g₁ t t' u) - integralAdjointTrace (cjR t' (Y u)) (g₁ t t' u) := if_pos ⟨h1, h2⟩
      rw [← e]
      exact dvd_mul_of_dvd_right (dvd_trans (Finset.dvd_prod_of_mem (fun u => dO L E Y g₁ t t' u) (Finset.mem_univ u))
        (dvd_trans (Finset.dvd_prod_of_mem (fun t' => ∏ u, dO L E Y g₁ t t' u) ht')
          (Finset.dvd_prod_of_mem (fun t => ∏ t' ∈ T, ∏ u, dO L E Y g₁ t t' u) ht))) _
  exact uWit_mono (hK.2.2.2.2.2.2.1 p 2 K E _ _ hFd (hWB hFr p 2 K E hFd hE hBE) uS) fun F x h => h.2 h.1

end SeparationWitnessAssembly
end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DeRhamReciprocity.F.UnipotentSeparation

theorem rankTwoBlockProperties_holds (hK : AvoidFieldsAndWitnesses) (hFr : FrattiniAvoidFieldKeepsJointImage) (hWB : BigImageHasWitnesses) (hJ0 : JointDensityDichotomy) (hJ1 : JointDensityByDimension) (hT : AdjointQuotientTrace) (hPS : UnipotentSeparates)
    (hNC : NCl) (hNF : NormalClosureCMField) (hCo : GaloisSubgroupFiniteLeftCosets) (hCR : ConjRep) : RankTwoBlockProperties :=
  SeparationWitnessAssembly.rankTwoBlockProperties_of hK hFr hWB hJ0 hJ1 hT hPS hNC hNF hCo hCR

theorem sepCrit_holds (hJ0 : JointDensityDichotomy) (hT : AdjointQuotientTrace) : SepCrit := sepCrit_of hJ0 hT

end DeRhamReciprocity.F.UnipotentSeparation

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace NormalClosureStable

theorem conj_of_stable {F : Fld} (hF : ∀ σ : G, ∀ y ∈ F, σ y ∈ F) (x : G) {g : G} (hg : g ∈ Gal F) :
    x⁻¹ * g * x ∈ Gal F := mem_Gal.2 fun y hy => by
  show x⁻¹ (g (x y)) = y
  rw [mem_Gal.1 hg _ (hF x y hy)]
  show (x⁻¹ * x) y = y
  rw [inv_mul_cancel]; rfl

theorem apply_mem_normalClosure (M : Fld) (σ : G) (y : Qb) (hy : y ∈ IntermediateField.normalClosure ℚ M Qb) :
    σ y ∈ IntermediateField.normalClosure ℚ M Qb := by
  have : Normal ℚ (IntermediateField.normalClosure ℚ M Qb) := normalClosure.normal ℚ M Qb
  rw [show σ y = algebraMap (IntermediateField.normalClosure ℚ M Qb) Qb
      (σ.restrictNormal (IntermediateField.normalClosure ℚ M Qb) (⟨y, hy⟩ : IntermediateField.normalClosure ℚ M Qb)) from
      (AlgEquiv.restrictNormal_commutes σ _ (⟨y, hy⟩ : IntermediateField.normalClosure ℚ M Qb)).symm]
  exact SetLike.coe_mem _

theorem conj_conj {c : G} (hc : GreenbergWilesCohomology.Conj c) (σ : G) : GreenbergWilesCohomology.Conj (σ⁻¹ * c * σ) := by
  obtain ⟨φ, hφ⟩ := hc
  refine ⟨φ.comp σ.toRingEquiv.toRingHom, fun y => ?_⟩
  show φ (σ (σ⁻¹ (c (σ y)))) = (starRingEnd ℂ) (φ (σ y))
  rw [show σ (σ⁻¹ (c (σ y))) = c (σ y) from σ.apply_symm_apply _]
  exact hφ _

theorem stable_real (σ : G) (y : Qb)
    (hy : y ∈ IntermediateField.fixedField (Subgroup.closure {c : G | GreenbergWilesCohomology.Conj c})) :
    σ y ∈ IntermediateField.fixedField (Subgroup.closure {c : G | GreenbergWilesCohomology.Conj c}) := by
  rw [IntermediateField.mem_fixedField_iff] at hy ⊢
  intro c hc
  have hle : Subgroup.closure {c : G | GreenbergWilesCohomology.Conj c} ≤
      (Subgroup.closure {c : G | GreenbergWilesCohomology.Conj c}).comap (MulAut.conj σ⁻¹).toMonoidHom :=
    (Subgroup.closure_le _).2 fun c hc => Subgroup.subset_closure (by
      show GreenbergWilesCohomology.Conj (σ⁻¹ * c * σ⁻¹⁻¹)
      simpa using conj_conj hc σ)
  have h1 : (σ⁻¹ * c * σ) y = y := by simpa [MulAut.conj_apply] using hy _ (hle hc)
  calc c (σ y) = σ ((σ⁻¹ * c * σ) y) := by
        show c (σ y) = σ (σ⁻¹ (c (σ y)))
        exact (σ.apply_symm_apply _).symm
    _ = σ y := by rw [h1]

theorem apply_mem_kp_normalClosure (M : Fld) (σ : G) (y : Qb) (hy : y ∈ kp (IntermediateField.normalClosure ℚ M Qb)) :
    σ y ∈ kp (IntermediateField.normalClosure ℚ M Qb) := by
  rw [kp, IntermediateField.mem_inf] at hy ⊢
  exact ⟨apply_mem_normalClosure M σ y hy.1, stable_real σ y hy.2⟩

theorem ncl (N : Fld) (hN : FiniteDimensional ℚ N) : ∃ N' : Fld, N ≤ N' ∧ FiniteDimensional ℚ N' ∧
    ∀ x : G, ∀ g ∈ Gal N', x⁻¹ * g * x ∈ Gal N' := by
  obtain ⟨N', h1, h2, h3⟩ := exists_normal N
  exact ⟨N', h2, h1, fun x g hg => by simpa using h3 x⁻¹ g hg⟩

theorem exists_normal_cmField_ge (K : Fld) (hK : Fd K) : ∃ K' : Fld, K ≤ K' ∧ Fd K' ∧
    ∀ x : G, ∀ g ∈ Gal K', x⁻¹ * g * x ∈ Gal K' := by
  have fkp : FiniteDimensional ℚ (kp K) := hK.1.tr.1
  obtain ⟨E₀, hE, hle, -⟩ := hK.2.1
  set N := IntermediateField.normalClosure ℚ (kp K) Qb with hN
  have fN : FiniteDimensional ℚ N := inferInstance
  have fk : FiniteDimensional ℚ (kp N) := 
    Module.Finite.of_injective (IntermediateField.inclusion (inf_le_left : kp N ≤ N)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : kp N ≤ N)).injective
  have hk : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal (kp N) := fun c hc => PolarisedDeformation.kb.conj_mem hc
  have hkp : kp K ≤ kp N := by
    show kp K ≤ N ⊓ _
    exact le_inf (IntermediateField.le_normalClosure _) (inf_le_right : K ⊓ _ ≤ _)
  have eK := PolarisedDeformation.ke.cm_eq hK.1 hE hle
  refine ⟨K ⊔ kp N, le_sup_left, PolarisedDeformation.ke.fd_sup_real hK fk hk, fun x g hg => ?_⟩
  have e : K ⊔ kp N = E₀ ⊔ kp N := by
    rw [← eK]
    exact le_antisymm (sup_le (sup_le (hkp.trans le_sup_right) le_sup_left) le_sup_right)
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  rw [e, Gal_sup] at hg ⊢
  exact ⟨AutomorphyLiftingStatement.conj_mem_gal_of_imaginaryQuadratic hE x hg.1, conj_of_stable (apply_mem_kp_normalClosure _) x hg.2⟩

theorem cos_f (K : Fld) (hK : FiniteDimensional ℚ K) : ∃ T : Finset G, ∀ x : G, ∃ t ∈ T, t⁻¹ * x ∈ Gal K := by
  obtain ⟨T, -, h2⟩ := (isCompact_univ (X := G)).elim_nhds_subcover (fun t => {k | t⁻¹ * k ∈ Gal K})
    fun t _ => ((isOpen_Gal K).preimage (continuous_const_mul t⁻¹)).mem_nhds (by simp)
  exact ⟨T, fun x => by simpa using h2 (Set.mem_univ x)⟩

theorem conj_rep {p n : ℕ} [Fact p.Prime] {H H' : Subgroup G} {r : Rep n (Ol p)} {x : G} (hr : IsRep H r)
    (hH : ∀ g ∈ H', x⁻¹ * g * x ∈ H) : IsRep H' (cjR x r) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show r (x⁻¹ * (a * b) * x) = r (x⁻¹ * a * x) * r (x⁻¹ * b * x)
    rw [← hr.1 _ (hH a ha) _ (hH b hb)]
    congr 1; group
  · have hc : Continuous fun g : G => x⁻¹ * g * x := (continuous_const.mul continuous_id).mul continuous_const
    exact hr.2.comp hc.continuousOn fun g hg => hH g hg

end NormalClosureStable
end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem nCl_holds : NCl := NormalClosureStable.ncl

theorem nClFd_holds : NormalClosureCMField := NormalClosureStable.exists_normal_cmField_ge

theorem galoisSubgroupFiniteLeftCosets_holds : GaloisSubgroupFiniteLeftCosets := NormalClosureStable.cos_f

theorem conjRep_holds : ConjRep := fun _ _ _ _ _ _ _ hr hH => NormalClosureStable.conj_rep hr hH

end DeRhamReciprocity.F.UnipotentSeparation

end
