import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.DoubleCosetSums
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.StrongApproximation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.ParabolicRestriction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
section
open scoped NumberField Matrix Topology Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicCosetFibres
open UnitaryTraceFormula UnitaryTraceFormula.HeckeDoubleCosetSums UnitaryTraceFormula.UltrametricIntegralMatrices
open SymplecticTransfer (tμ qv unif IsIntegralMatrix₃)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b N : ℕ}
def DoubleCosetEntryConditions (w : Pl E) (N k : ℕ) : Set (GLv (Fin N) w) := {c | (scalarUniformizerMatrix w N)⁻¹ * c ∈ InverseDoubleCosetSet w N (N - k)}
theorem zz_inv_mul_comm (x : GLv (Fin N) w) : (scalarUniformizerMatrix w N)⁻¹ * x = x * (scalarUniformizerMatrix w N)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, scalarUniformizer_comm, mul_assoc]; simp
theorem mk_mem_doubleCoset_iff_mem_Cp {k : ℕ} (hk : k ≤ N) {x : GLv (Fin N) w} :
    ((x : GLv (Fin N) w) : GLv (Fin N) w ⧸ Kw w N) ∈ UnitaryTraceComparison.dc (Kw w N) (tk w N k) ↔ x ∈ DoubleCosetEntryConditions w N k := by
  rw [dc_tk_eq_dc_zz_mul_inv_tk hk]
  show _ ↔ (scalarUniformizerMatrix w N)⁻¹ * x ∈ InverseDoubleCosetSet w N (N - k)
  rw [← mk_C (Nat.sub_le N k)]
  set s := (tk w N (N - k))⁻¹
  constructor
  · rintro ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    rw [QuotientGroup.eq] at e ⊢
    have : ((scalarUniformizerMatrix w N)⁻¹ * x)⁻¹ * (u * s) = x⁻¹ * (u * (scalarUniformizerMatrix w N * s)) := by
      rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (scalarUniformizerMatrix w N) u, scalarUniformizer_comm, mul_assoc]
    rwa [this]
  · rintro ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    rw [QuotientGroup.eq] at e ⊢
    have : ((scalarUniformizerMatrix w N)⁻¹ * x)⁻¹ * (u * s) = x⁻¹ * (u * (scalarUniformizerMatrix w N * s)) := by
      rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (scalarUniformizerMatrix w N) u, scalarUniformizer_comm, mul_assoc]
    rwa [← this]
theorem mul_mem_Cp_of_mem_Kw {c κ : GLv (Fin N) w} {k : ℕ} (h : c ∈ DoubleCosetEntryConditions w N k) (hκ : κ ∈ Kw w N) : c * κ ∈ DoubleCosetEntryConditions w N k := by
  have := Cc_K h (one_mem _) hκ
  show (scalarUniformizerMatrix w N)⁻¹ * (c * κ) ∈ InverseDoubleCosetSet w N (N - k)
  simpa [mul_assoc] using this
theorem eq_of_mem_Cp {i j : ℕ} {c : GLv (Fin N) w} (hi : i ≤ N) (hj : j ≤ N) (h : c ∈ DoubleCosetEntryConditions w N i) (h' : c ∈ DoubleCosetEntryConditions w N j) : i = j := by
  have := Cc_uniq h h'
  omega
theorem zi (A : GLv (Fin a) w) (B : GLv (Fin b) w) (u) :
    (scalarUniformizerMatrix w (a + b))⁻¹ * gB A B u = gB ((scalarUniformizerMatrix w a)⁻¹ * A) ((scalarUniformizerMatrix w b)⁻¹ * B) (((scalarUniformizerMatrix w a)⁻¹).val * u) := by
  rw [inv_mul_eq_iff_eq_mul, scalarUniformizer_mul_block]
  simp [← Matrix.mul_assoc]
theorem exists_mem_Cp_of_gB_mem {A : GLv (Fin a) w} {B : GLv (Fin b) w} {u} {k : ℕ} (h : gB A B u ∈ DoubleCosetEntryConditions w (a + b) k) (hk : k ≤ a + b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ i + j = k ∧ A ∈ DoubleCosetEntryConditions w a i ∧ B ∈ DoubleCosetEntryConditions w b j := by
  have h' : (scalarUniformizerMatrix w (a + b))⁻¹ * gB A B u ∈ InverseDoubleCosetSet w (a + b) (a + b - k) := h
  rw [zi] at h'
  obtain ⟨i', j', e, hA, hB, -, -⟩ := exists_of_block_mem_inverseDoubleCosetSet h'
  have hi := (Cc_out hA).1
  have hj := (Cc_out hB).1
  refine ⟨a - i', b - j', by omega, by omega, by omega, ?_, ?_⟩
  · show _ ∈ InverseDoubleCosetSet w a (a - (a - i'))
    rwa [Nat.sub_sub_self hi]
  · show _ ∈ InverseDoubleCosetSet w b (b - (b - j'))
    rwa [Nat.sub_sub_self hj]
theorem card_fibre_eq_qv_zpow {A : GLv (Fin a) w} {B : GLv (Fin b) w} {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (hA : A ∈ DoubleCosetEntryConditions w a i) (hB : B ∈ DoubleCosetEntryConditions w b j)
    (S : Finset (GLv (Fin (a + b)) w ⧸ Kw w (a + b)))
    (hS : ∀ c, c ∈ S ↔ ∃ u, gB A B u ∈ DoubleCosetEntryConditions w (a + b) (i + j) ∧ c = ((gB A B u : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ Kw w (a + b))) :
    (S.card : ℝ) = qv w ^ ((i : ℤ) * ((b : ℤ) - j)) := by
  set z := scalarUniformizerMatrix w (a + b)
  have e0 : a + b - (i + j) = (a - i) + (b - j) := by omega
  have hc := fib_card (w := w) (a := a) (b := b) (A := (scalarUniformizerMatrix w a)⁻¹ * A) (B := (scalarUniformizerMatrix w b)⁻¹ * B) (i := a - i) (j := b - j) hA hB
    (S.image fun c => z⁻¹ • c) ?_
  · rw [Finset.card_image_of_injective _ (MulAction.injective z⁻¹)] at hc
    rw [hc]
    congr 1
    push_cast [hi, hj]
    ring
  · intro c
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c₀, h₀, rfl⟩
      obtain ⟨u, h1, rfl⟩ := (hS c₀).1 h₀
      refine ⟨((scalarUniformizerMatrix w a)⁻¹).val * u, ?_, ?_⟩
      · rw [← zi, ← e0]; exact h1
      · rw [← zi]; rfl
    · rintro ⟨u, h1, rfl⟩
      have e1 : gB A B ((scalarUniformizerMatrix w a).val * u) = z * gB ((scalarUniformizerMatrix w a)⁻¹ * A) ((scalarUniformizerMatrix w b)⁻¹ * B) u := by
        rw [scalarUniformizer_mul_block]; simp
      refine ⟨_, (hS _).2 ⟨(scalarUniformizerMatrix w a).val * u, ?_, rfl⟩, ?_⟩
      · show (scalarUniformizerMatrix w (a + b))⁻¹ * _ ∈ InverseDoubleCosetSet w (a + b) (a + b - (i + j))
        rw [e1, e0]
        simpa [z] using h1
      · rw [e1]
        show (((z⁻¹ * (z * _) : GLv (Fin (a + b)) w)) : GLv (Fin (a + b)) w ⧸ Kw w (a + b)) = _
        rw [inv_mul_cancel_left]
section fib
variable (Ac : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin a) w) (Bc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin b) w)
  (uc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → Matrix (Fin a) (Fin b) (Fv E w))
  (κc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin (a + b)) w)
theorem fiberP (hκ : ∀ c, κc c ∈ Kw w (a + b)) (hcc : ∀ c, c.out = gB (Ac c) (Bc c) (uc c) * κc c)
    {i j : ℕ} {α : GLv (Fin a) w ⧸ Kw w a} {β : GLv (Fin b) w ⧸ Kw w b}
    (S : Finset (GLv (Fin (a + b)) w ⧸ Kw w (a + b))) (hS : ∀ c, c ∈ S ↔ c.out ∈ DoubleCosetEntryConditions w (a + b) (i + j)) (c) :
    c ∈ S.filter (fun c => pj (Ac c) (Bc c) = (α, β)) ↔
      ∃ u, gB α.out β.out u ∈ DoubleCosetEntryConditions w (a + b) (i + j) ∧ c = ((gB α.out β.out u : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ Kw w (a + b)) := by
  have ea : ∀ c, ((Ac c : GLv (Fin a) w) : GLv (Fin a) w ⧸ Kw w a) = α → ∃ κ₁ ∈ Kw w a, α.out = Ac c * κ₁ := fun c h => by
    obtain ⟨κ, hκ', e⟩ := out_mk (U := Kw w a) (Ac c)
    rw [h] at e; exact ⟨κ, hκ', e⟩
  have eb : ∀ c, ((Bc c : GLv (Fin b) w) : GLv (Fin b) w ⧸ Kw w b) = β → ∃ κ₁ ∈ Kw w b, β.out = Bc c * κ₁ := fun c h => by
    obtain ⟨κ, hκ', e⟩ := out_mk (U := Kw w b) (Bc c)
    rw [h] at e; exact ⟨κ, hκ', e⟩
  constructor
  · intro hc
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    obtain ⟨κ₁, a₁, b₁⟩ := ea c (Prod.ext_iff.1 h2).1
    obtain ⟨κ₂, a₂, b₂⟩ := eb c (Prod.ext_iff.1 h2).2
    have e1 : gB (Ac c) (Bc c) (uc c) = gB α.out β.out (uc c * κ₂.val) * gB κ₁⁻¹ κ₂⁻¹ 0 := by
      have m1 : uc c * κ₂.val * (κ₂⁻¹).val = uc c := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rw [blockTriangularGL_mul₂, b₁, b₂, m1, mul_inv_cancel_right, mul_inv_cancel_right, Matrix.mul_zero, zero_add]
    have hm : gB κ₁⁻¹ κ₂⁻¹ 0 * κc c ∈ Kw w (a + b) := mul_mem (blockTriangularGL_mem_maximalCompact_iff₂.2 ⟨inv_mem a₁, inv_mem a₂, fun r s => by simp⟩) (hκ c)
    have e2 : c.out = gB α.out β.out (uc c * κ₂.val) * (gB κ₁⁻¹ κ₂⁻¹ 0 * κc c) := by
      rw [hcc, e1, mul_assoc]
    refine ⟨uc c * κ₂.val, ?_, ?_⟩
    · have := mul_mem_Cp_of_mem_Kw ((hS c).1 h1) (inv_mem hm)
      rwa [e2, mul_inv_cancel_right] at this
    · have e5 : ((c.out : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ Kw w (a + b)) = c := Quotient.out_eq' c
      rw [e2, QuotientGroup.mk_mul_of_mem _ hm] at e5
      exact e5.symm
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨κ', a', b'⟩ := out_mk (U := Kw w (a + b)) (gB α.out β.out u)
    set c : GLv (Fin (a + b)) w ⧸ Kw w (a + b) := ((gB α.out β.out u : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ Kw w (a + b)) with hcd
    refine Finset.mem_filter.2 ⟨(hS c).2 ?_, ?_⟩
    · rw [b']; exact mul_mem_Cp_of_mem_Kw hu a'
    · have e3 : gB (Ac c) (Bc c) (uc c) = gB α.out β.out u * (κ' * (κc c)⁻¹) := by
        rw [← mul_assoc, ← b', hcc c]; group
      obtain ⟨κ₁, a₁, κ₂, a₂, p, q⟩ := blk_eqv (mul_mem a' (inv_mem (hκ c))) e3
      refine Prod.ext ?_ ?_
      · show ((Ac c : GLv (Fin a) w) : GLv (Fin a) w ⧸ Kw w a) = α
        rw [p, QuotientGroup.mk_mul_of_mem _ a₁]; exact Quotient.out_eq' α
      · show ((Bc c : GLv (Fin b) w) : GLv (Fin b) w ⧸ Kw w b) = β
        rw [q, QuotientGroup.mk_mul_of_mem _ a₂]; exact Quotient.out_eq' β
end fib
end ParabolicCosetFibres
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CosetSumFormula
open UnitaryTraceFormula UnitaryTraceFormula.HeckeDoubleCosetSums UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.ParabolicCosetFibres
open SymplecticTransfer (tμ qv unif IsIntegralMatrix₃)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b N : ℕ}
def SphericalCosetFinset (w : Pl E) (n i : ℕ) : Finset (GLv (Fin n) w ⧸ Kw w n) := (dc_finite_of_isOpen_of_isCompact SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact (tk w n i)).toFinset
theorem mem_Sd {n i : ℕ} {c : GLv (Fin n) w ⧸ Kw w n} : c ∈ SphericalCosetFinset w n i ↔ c ∈ UnitaryTraceComparison.dc (Kw w n) (tk w n i) := Set.Finite.mem_toFinset _
theorem mem_Sd' {n i : ℕ} (hi : i ≤ n) {c : GLv (Fin n) w ⧸ Kw w n} : c ∈ SphericalCosetFinset w n i ↔ c.out ∈ DoubleCosetEntryConditions w n i := by
  rw [mem_Sd, ← mk_mem_doubleCoset_iff_mem_Cp hi]
  have e : ((c.out : GLv (Fin n) w) : GLv (Fin n) w ⧸ Kw w n) = c := Quotient.out_eq' c
  rw [e]
theorem mem_Sd'' {n i : ℕ} (hi : i ≤ n) {x : GLv (Fin n) w} : ((x : GLv (Fin n) w) : GLv (Fin n) w ⧸ Kw w n) ∈ SphericalCosetFinset w n i ↔ x ∈ DoubleCosetEntryConditions w n i := by
  rw [mem_Sd, mk_mem_doubleCoset_iff_mem_Cp hi]
theorem sum_formula {M : Type} [AddCommMonoid M] [Module ℂ M] {k : ℕ} (hk : k ≤ a + b)
    (F : (GLv (Fin a) w ⧸ Kw w a) × (GLv (Fin b) w ⧸ Kw w b) → M)
    (Ac : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin a) w) (Bc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin b) w)
    (uc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → Matrix (Fin a) (Fin b) (Fv E w))
    (κc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin (a + b)) w)
    (hκ : ∀ c, κc c ∈ Kw w (a + b)) (hcc : ∀ c, c.out = gB (Ac c) (Bc c) (uc c) * κc c) :
    ∑ c ∈ SphericalCosetFinset w (a + b) k, F (pj (Ac c) (Bc c)) =
      ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k,
        ((qv w : ℂ) ^ (p.1 * (b - p.2))) • ∑ α ∈ SphericalCosetFinset w a p.1, ∑ β ∈ SphericalCosetFinset w b p.2, F (α, β) := by
  set P := (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter fun p : ℕ × ℕ => p.1 + p.2 = k with hP
  have memP : ∀ p, p ∈ P ↔ (p.1 ≤ a ∧ p.2 ≤ b) ∧ p.1 + p.2 = k := fun p => by
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  set T := P.biUnion fun p => SphericalCosetFinset w a p.1 ×ˢ SphericalCosetFinset w b p.2 with hT
  have hmaps : ∀ c ∈ SphericalCosetFinset w (a + b) k, pj (Ac c) (Bc c) ∈ T := by
    intro c hc
    have h1 := (mem_Sd' hk).1 hc
    have h2 : gB (Ac c) (Bc c) (uc c) ∈ DoubleCosetEntryConditions w (a + b) k := by
      have := mul_mem_Cp_of_mem_Kw h1 (inv_mem (hκ c))
      rwa [hcc c, mul_inv_cancel_right] at this
    obtain ⟨i, j, hi, hj, e, hA, hB⟩ := exists_mem_Cp_of_gB_mem h2 hk
    refine Finset.mem_biUnion.2 ⟨(i, j), (memP _).2 ⟨⟨hi, hj⟩, e⟩, Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · exact (mem_Sd'' hi).2 hA
    · exact (mem_Sd'' hj).2 hB
  have hdis : (P : Set (ℕ × ℕ)).PairwiseDisjoint fun p => SphericalCosetFinset w a p.1 ×ˢ SphericalCosetFinset w b p.2 := by
    intro p hp p' hp' hne
    refine Finset.disjoint_left.2 fun x h1 h2 => hne ?_
    obtain ⟨⟨pa, pb⟩, -⟩ := (memP p).1 hp
    obtain ⟨⟨pa', pb'⟩, -⟩ := (memP p').1 hp'
    obtain ⟨x1, x2⟩ := Finset.mem_product.1 h1
    obtain ⟨y1, y2⟩ := Finset.mem_product.1 h2
    exact Prod.ext (eq_of_mem_Cp pa pa' ((mem_Sd' pa).1 x1) ((mem_Sd' pa').1 y1)) (eq_of_mem_Cp pb pb' ((mem_Sd' pb).1 x2) ((mem_Sd' pb').1 y2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, hT, Finset.sum_biUnion hdis]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨⟨pa, pb⟩, pe⟩ := (memP p).1 hp
  rw [← Finset.sum_product', Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨x1, x2⟩ := Finset.mem_product.1 hx
  have hα := (mem_Sd' pa).1 x1
  have hβ := (mem_Sd' pb).1 x2
  have hS : ∀ c, c ∈ SphericalCosetFinset w (a + b) (p.1 + p.2) ↔ c.out ∈ DoubleCosetEntryConditions w (a + b) (p.1 + p.2) := fun c => mem_Sd' (pe.le.trans hk)
  have e1 : ∑ c ∈ SphericalCosetFinset w (a + b) k with pj (Ac c) (Bc c) = x, F (pj (Ac c) (Bc c)) =
      ∑ c ∈ SphericalCosetFinset w (a + b) k with pj (Ac c) (Bc c) = x, F x :=
    Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]
  rw [e1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  have hcard := card_fibre_eq_qv_zpow pa pb hα hβ ((SphericalCosetFinset w (a + b) k).filter fun c => pj (Ac c) (Bc c) = x) (fun c => by
    have h := fiberP (α := x.1) (β := x.2) Ac Bc uc κc hκ hcc _ hS c
    rw [Finset.mem_filter] at h ⊢
    rw [pe] at h ⊢
    exact h)
  have h2 : (((SphericalCosetFinset w (a + b) k).filter fun c => pj (Ac c) (Bc c) = x).card : ℂ) =
      ((qv w ^ ((p.1 : ℤ) * ((b : ℤ) - p.2)) : ℝ) : ℂ) := by
    rw [← hcard]; simp
  rw [h2]
  have e3 : (p.1 : ℤ) * ((b : ℤ) - p.2) = ((p.1 * (b - p.2) : ℕ) : ℤ) := by
    push_cast [pb]; ring
  rw [e3, zpow_natCast]
  push_cast
  rfl
end CosetSumFormula
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LeviCosetHeckeOperator
open UnitaryTraceFormula UnitaryTraceFormula.HeckeDoubleCosetSums UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.ParabolicCosetFibres AutomorphicCohomology.CosetSumFormula
open SymplecticTransfer (qv)
theorem trans3 {R : Type} [Ring R] {I : Ideal R} {x y z : R} (h : x - y ∈ I) (h' : y - z ∈ I) : x - z ∈ I := by
  have := add_mem h h'
  rwa [sub_add_sub_cancel] at this
section gp
variable {G : Type} [Group G]
theorem single_sub_single_mem_triv_ideal (K : Subgroup G) {g g' : G} (h : g'⁻¹ * g ∈ K) :
    MonoidAlgebra.single g (1 : ℂ) - MonoidAlgebra.single g' 1 ∈ (Level.triv ℂ K).ideal := by
  have e : MonoidAlgebra.single g (1 : ℂ) - MonoidAlgebra.single g' 1 =
      MonoidAlgebra.single g' 1 * (MonoidAlgebra.single (g'⁻¹ * g) (1 : ℂ) - MonoidAlgebra.single 1 1) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    simp
  rw [e]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨_, h⟩, ?_⟩)
  simp [Level.triv]
  rfl
theorem suppSum {ι : Type} (s : Finset ι) (e : ι → G) (P : G → Prop) (h : ∀ c ∈ s, P (e c)) (g : G)
    (hg : (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : ℂ)).coeff g ≠ 0) : P g := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hg
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  rw [MonoidAlgebra.coeff_single] at hne
  by_cases q : e c = g
  · exact q ▸ h c hc
  · exact absurd (Finsupp.single_eq_of_ne (Ne.symm q)) hne
theorem mapSum {H : Type} [Group H] (f : G →* H) {ι : Type} (s : Finset ι) (e : ι → G) :
    MonoidAlgebra.mapDomain f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : ℂ)) = ∑ c ∈ s, MonoidAlgebra.single (f (e c)) (1 : ℂ) := by
  have : MonoidAlgebra.mapDomain f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : ℂ)) =
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : ℂ)) := rfl
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun c _ => MonoidAlgebra.mapDomain_single
theorem smulI (K : Subgroup G) (c : ℂ) {x : MonoidAlgebra ℂ G} (hx : x ∈ (Level.triv ℂ K).ideal) :
    c • x ∈ (Level.triv ℂ K).ideal := by
  rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx
end gp
variable {E : Type} [Field E] [NumberField E] {v : Pl E} {a b n : ℕ}
theorem cmp_loc (w : Pl E) (x : GL (Fin n) (Fv E w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin n) (Fv E w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem locGL_mem_levP_of_mem_Kw {E : CharactersWithLocalConditions.Fld} [NumberField E] {v : Pl E} {m : Pl E → ℕ} (hm : m v = 0) {κ : GLv (Fin n) v} (h : κ ∈ Kw v n) :
    localToAdelicGL v κ ∈ (principalLevel₂ (E := E) n m).K := by
  refine Subgroup.mem_iInf.2 fun u => ?_
  show localComponentGL u (localToAdelicGL v κ) ∈ PrincipalCongruenceSubgroup₆ u n (m u)
  by_cases e : u = v
  · subst e
    rw [cmp_loc, hm, (UnitaryTraceFormula.os0 E u n).2.2.2.2.1]
    exact h
  · rw [cmp_loc_ne e]; exact one_mem _
theorem orbit_eq_doubleCoset₂ (t : GLv (Fin n) v) :
    MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) ((t : GLv (Fin n) v) : GLv (Fin n) v ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) = UnitaryTraceComparison.dc (Kw v n) t := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.1, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
theorem dbl_eq {H : Type} [Group H] (j : GLv (Fin n) v →* H) (i : ℕ) :
    ArithmeticGroupCohomology.dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (tk v n i) = ∑ c ∈ SphericalCosetFinset v n i, MonoidAlgebra.single (j c.out) (1 : ℂ) := by
  unfold ArithmeticGroupCohomology.dbl
  rw [orbit_eq_doubleCoset₂]
  exact finsum_mem_eq_finite_toFinset_sum _ _
theorem tk0 : tk v n 0 = 1 := by
  rw [heckeElement_eq_cocharacter, show mk' n 0 = 0 by funext i; simp [mk'], SymplecticTransfer.tμ_zero]
theorem sphericalCosetFinset_zero : SphericalCosetFinset v n 0 = {((1 : GLv (Fin n) v) : GLv (Fin n) v ⧸ Kw v n)} := by
  ext c
  rw [mem_Sd, tk0, Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mul_one, eq_comm, QuotientGroup.eq]
    simpa using hu
  · rintro rfl
    exact ⟨1, one_mem _, by simp⟩
theorem heckeOperator_eq_sum_single {H : Type} [Group H] {i : ℕ} (hi : i ≤ n) (f : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* H) :
    ∃ r : GLv (Fin n) v ⧸ Kw v n → GLv (Fin n) v, (∀ α ∈ SphericalCosetFinset v n i, (r α)⁻¹ * α.out ∈ Kw v n) ∧
      (if 1 ≤ i ∧ i ≤ n then MonoidAlgebra.mapDomain f (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (tk v n i)) else 1) =
        ∑ α ∈ SphericalCosetFinset v n i, MonoidAlgebra.single (f (localToAdelicGL v (r α))) (1 : ℂ) := by
  by_cases h : 1 ≤ i
  · refine ⟨fun α => α.out, fun α _ => by simp [one_mem], ?_⟩
    rw [if_pos ⟨h, hi⟩, dbl_eq, mapSum]
  · obtain rfl : i = 0 := by omega
    refine ⟨fun _ => 1, fun α hα => ?_, ?_⟩
    · rw [sphericalCosetFinset_zero, Finset.mem_singleton] at hα
      obtain ⟨k, hk, e⟩ := out_mk (U := Kw v n) (1 : GLv (Fin n) v)
      rw [hα, e]; simpa using hk
    · rw [if_neg (by omega), sphericalCosetFinset_zero, Finset.sum_singleton, map_one, map_one]
      rfl
section ad
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {v : Pl E} {m : Pl E → ℕ}
def LeviCosetPair (v : Pl E) (a b : ℕ) (x : (GLv (Fin a) v ⧸ Kw v a) × (GLv (Fin b) v ⧸ Kw v b)) : MonoidAlgebra ℂ (GLa E a × GLa E b) :=
  MonoidAlgebra.single (localToAdelicGL v x.1.out, localToAdelicGL v x.2.out) 1
theorem levi_coset_sum_mem_level_ideal (hm : m v = 0) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    (∑ α ∈ SphericalCosetFinset v a i, ∑ β ∈ SphericalCosetFinset v b j, LeviCosetPair v a b (α, β)) -
      ((if 1 ≤ i ∧ i ≤ a then MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
          (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin a)) (UnitaryTraceFormula.tk v a i)) else 1) *
        if 1 ≤ j ∧ j ≤ b then MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
          (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin b)) (UnitaryTraceFormula.tk v b j)) else 1) ∈
      (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := by
  obtain ⟨r, hr, e1⟩ := heckeOperator_eq_sum_single (v := v) hi (MonoidHom.inl (GLa E a) (GLa E b))
  obtain ⟨r', hr', e2⟩ := heckeOperator_eq_sum_single (v := v) hj (MonoidHom.inr (GLa E a) (GLa E b))
  rw [e1, e2, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun α hα => ?_
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun β hβ => ?_
  rw [MonoidAlgebra.single_mul_single, one_mul]
  refine single_sub_single_mem_triv_ideal _ ?_
  have e : (MonoidHom.inl (GLa E a) (GLa E b) (localToAdelicGL v (r α)) * MonoidHom.inr (GLa E a) (GLa E b) (localToAdelicGL v (r' β)))⁻¹ *
      (localToAdelicGL v α.out, localToAdelicGL v β.out) = (localToAdelicGL v ((r α)⁻¹ * α.out), localToAdelicGL v ((r' β)⁻¹ * β.out)) :=
    Prod.ext (by simp [map_mul]) (by simp [map_mul])
  rw [e]
  exact Subgroup.mem_prod.2 ⟨locGL_mem_levP_of_mem_Kw hm (hr α hα), locGL_mem_levP_of_mem_Kw hm (hr' β hβ)⟩
theorem update_zero_zero (v : Pl E) : AutomorphicRepresentationsGL.upd v (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) 0 = 0 := AutomorphicRepresentationsGL.ext_ev fun u => by
  by_cases h : u = v
  · subst h; simp [AutomorphicRepresentationsGL.ev_update_self]
  · simp [AutomorphicRepresentationsGL.ev_update_ne h]
theorem blockZ {g : GLv (Fin (a + b)) v} (hg : ∀ i j, g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0) :
    (localToAdelicGL v g).val.BlockTriangular (fun x => decide (a ≤ x.val)) := by
  intro i j h₀
  have h : decide (a ≤ j.val) < decide (a ≤ i.val) := h₀
  have hi : a ≤ i.val := by
    by_contra q
    rw [decide_eq_false q] at h
    exact absurd h (by cases decide (a ≤ j.val) <;> decide)
  have hj : j.val < a := by
    by_contra q
    have q' : a ≤ j.val := by omega
    rw [decide_eq_true q'] at h
    exact absurd h (by cases decide (a ≤ i.val) <;> decide)
  have ei : i = Fin.natAdd a ⟨i.val - a, by omega⟩ := Fin.ext (by simp; omega)
  have ej : j = Fin.castAdd b ⟨j.val, hj⟩ := Fin.ext (by simp)
  have h0 := hg ⟨i.val - a, by omega⟩ ⟨j.val, hj⟩
  rw [← ei, ← ej] at h0
  have ne : i ≠ j := fun e => by rw [e] at hi; omega
  show AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin (a + b)) (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j) (g.val i j) = 0
  rw [h0, Matrix.one_apply_ne ne, update_zero_zero]
theorem locGL_gB_mem_parJ (A : GLv (Fin a) v) (B : GLv (Fin b) v) (u) : localToAdelicGL v (gB A B u) ∈ parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a := by
  refine ⟨blockZ fun i j => ?_, ?_⟩
  · rw [val_blockTriangularGL₂, blockTriangular_natAdd_castAdd₃]
  · rw [← map_inv, blockTriangularGL_inv₂]
    exact blockZ fun i j => by rw [val_blockTriangularGL₂, blockTriangular_natAdd_castAdd₃]
theorem leviProjection_locGL_gB (p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b) (hp : ParabolicLevelStatements.IsLeviProjection a b p) (g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a)
    (A : GLv (Fin a) v) (B : GLv (Fin b) v) (u) (hg : g.1 = localToAdelicGL v (gB A B u)) : p g = (localToAdelicGL v A, localToAdelicGL v B) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · rw [(hp g).1 i j, hg]
    show AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin (a + b)) (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) _ _) ((gB A B u).val _ _) =
      AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin a) (Fin a) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j) (A.val i j)
    rw [val_blockTriangularGL₂, blockTriangular_castAdd_castAdd₄]
    congr 1
    simp [Matrix.one_apply]
  · rw [(hp g).2 i j, hg]
    show AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin (a + b)) (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) _ _) ((gB A B u).val _ _) =
      AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin b) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j) (B.val i j)
    rw [val_blockTriangularGL₂, blockTriangular_natAdd_natAdd₄]
    congr 1
    simp [Matrix.one_apply]
end ad
end LeviCosetHeckeOperator
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LocalSatakeProof
open UnitaryTraceFormula UnitaryTraceFormula.HeckeDoubleCosetSums UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.ParabolicCosetFibres AutomorphicCohomology.CosetSumFormula AutomorphicCohomology.LeviCosetHeckeOperator
theorem locSat_holds : LocalSatakeStatements.LocSat := by
  intro E _ _ v m a b k hm
  have hk : k.val + 1 ≤ a + b := k.2
  choose Ac Bc uc κc hκ hcc using fun c : GLv (Fin (a + b)) v ⧸ Kw v (a + b) => iwasawa_block_decomposition (w := v) (a := a) (b := b) c.out
  set e : GLv (Fin (a + b)) v ⧸ Kw v (a + b) → parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a :=
    fun c => ⟨localToAdelicGL v (gB (Ac c) (Bc c) (uc c)), locGL_gB_mem_parJ _ _ _⟩ with he
  refine ⟨∑ c ∈ SphericalCosetFinset v (a + b) (k.val + 1), MonoidAlgebra.single (e c) (1 : ℂ), ?_, ?_, ?_⟩
  · intro h hh w hw
    exact suppSum _ e (fun h => localComponentGL w h.1 = 1) (fun c _ => cmp_loc_ne hw _) h hh
  · rw [mapSum, dbl_eq, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun c _ => single_sub_single_mem_triv_ideal _ ?_
    have e1 : (localToAdelicGL v c.out)⁻¹ * (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype (e c) = localToAdelicGL v (κc c)⁻¹ := by
      show _ * localToAdelicGL v (gB (Ac c) (Bc c) (uc c)) = _
      rw [← map_inv, ← map_mul, hcc c]
      congr 1
      group
    rw [e1]
    exact locGL_mem_levP_of_mem_Kw hm (inv_mem (hκ c))
  · intro p hp
    have h1 : ∀ c, p (e c) = (localToAdelicGL v (Ac c), localToAdelicGL v (Bc c)) := fun c => leviProjection_locGL_gB p hp _ _ _ (uc c) rfl
    rw [mapSum]
    have h2 : (∑ c ∈ SphericalCosetFinset v (a + b) (k.val + 1), MonoidAlgebra.single (p (e c)) (1 : ℂ)) -
        ∑ c ∈ SphericalCosetFinset v (a + b) (k.val + 1), LeviCosetPair v a b (pj (Ac c) (Bc c)) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun c _ => single_sub_single_mem_triv_ideal _ ?_
      obtain ⟨κ₁, a₁, b₁⟩ := out_mk (U := Kw v a) (Ac c)
      obtain ⟨κ₂, a₂, b₂⟩ := out_mk (U := Kw v b) (Bc c)
      have e2 : (localToAdelicGL v (pj (Ac c) (Bc c)).1.out, localToAdelicGL v (pj (Ac c) (Bc c)).2.out)⁻¹ * p (e c) =
          (localToAdelicGL v κ₁⁻¹, localToAdelicGL v κ₂⁻¹) := by
        have c1 : (pj (Ac c) (Bc c)).1.out = Ac c * κ₁ := b₁
        have c2 : (pj (Ac c) (Bc c)).2.out = Bc c * κ₂ := b₂
        rw [h1, c1, c2]
        exact Prod.ext (by simp [map_mul]) (by simp [map_mul])
      rw [e2]
      exact Subgroup.mem_prod.2 ⟨locGL_mem_levP_of_mem_Kw hm (inv_mem a₁), locGL_mem_levP_of_mem_Kw hm (inv_mem a₂)⟩
    rw [sum_formula hk (LeviCosetPair v a b) Ac Bc uc κc hκ hcc] at h2
    refine trans3 h2 ?_
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun q hq => ?_
    obtain ⟨hq1, -⟩ := Finset.mem_filter.1 hq
    obtain ⟨qa, qb⟩ := Finset.mem_product.1 hq1
    rw [← smul_sub]
    exact smulI _ _ (levi_coset_sum_mem_level_ideal hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 qa)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 qb)))
end LocalSatakeProof
end AutomorphicCohomology
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace BlockMatrixDecomposition
open UnipotentRadicalStructureProof
variable {R : Type} [CommRing R] {a b : ℕ}
def isSecondBlock (a b : ℕ) : Fin (a + b) → Bool := fun x => decide (a ≤ x.val)
def topLeftBlock (M : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin a) (Fin a) R := fun i j => M (Fin.castAdd b i) (Fin.castAdd b j)
def bottomRightBlock (M : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin b) (Fin b) R := fun i j => M (Fin.natAdd a i) (Fin.natAdd a j)
theorem low_zero {M : Matrix (Fin (a + b)) (Fin (a + b)) R} (h : M.BlockTriangular (isSecondBlock a b)) (i : Fin b) (j : Fin a) :
    M (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  apply h
  have hj : ¬ a ≤ (j : ℕ) := by omega
  simp [isSecondBlock, hj]
theorem topLeftBlock_mul (M N : Matrix (Fin (a + b)) (Fin (a + b)) R) (hN : N.BlockTriangular (isSecondBlock a b)) :
    topLeftBlock (M * N) = topLeftBlock M * topLeftBlock N := by
  ext i j
  simp only [topLeftBlock, Matrix.mul_apply, Fin.sum_univ_add, low_zero hN, mul_zero, Finset.sum_const_zero, add_zero]
theorem bottomRightBlock_mul₂ (M N : Matrix (Fin (a + b)) (Fin (a + b)) R) (hM : M.BlockTriangular (isSecondBlock a b)) :
    bottomRightBlock (M * N) = bottomRightBlock M * bottomRightBlock N := by
  ext i j
  simp only [bottomRightBlock, Matrix.mul_apply, Fin.sum_univ_add, low_zero hM, zero_mul, Finset.sum_const_zero, zero_add]
theorem topLeftBlock_one : topLeftBlock (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) = 1 := by
  ext i j
  simp [topLeftBlock, Matrix.one_apply]
theorem bottomRightBlock_one : bottomRightBlock (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) = 1 := by
  ext i j
  simp [bottomRightBlock, Matrix.one_apply]
theorem bt1 (g : parJ R (a + b) a) : g.1.val.BlockTriangular (isSecondBlock a b) := g.2.1
theorem bt2 (g : parJ R (a + b) a) : (g.1⁻¹).val.BlockTriangular (isSecondBlock a b) := g.2.2
def leviProjection (R : Type) [CommRing R] (a b : ℕ) : parJ R (a + b) a →* GL (Fin a) R × GL (Fin b) R where
  toFun g := (⟨topLeftBlock g.1.val, topLeftBlock (g.1⁻¹).val, by rw [← topLeftBlock_mul _ _ (bt2 g), Units.mul_inv, topLeftBlock_one],
      by rw [← topLeftBlock_mul _ _ (bt1 g), Units.inv_mul, topLeftBlock_one]⟩,
    ⟨bottomRightBlock g.1.val, bottomRightBlock (g.1⁻¹).val, by rw [← bottomRightBlock_mul₂ _ _ (bt1 g), Units.mul_inv, bottomRightBlock_one],
      by rw [← bottomRightBlock_mul₂ _ _ (bt2 g), Units.inv_mul, bottomRightBlock_one]⟩)
  map_one' := by
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · exact topLeftBlock_one
    · exact bottomRightBlock_one
  map_mul' g h := by
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · exact topLeftBlock_mul _ _ (bt1 h)
    · exact bottomRightBlock_mul₂ _ _ (bt1 g)
theorem leviProjection_spec (R : Type) [CommRing R] (a b : ℕ) : ParabolicLevelStatements.IsLeviProjection a b (leviProjection R a b) := fun g => ⟨fun i j => rfl, fun i j => rfl⟩

def tr (M : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin a) (Fin b) R := fun i j => M (Fin.castAdd b i) (Fin.natAdd a j)
theorem rx_finSumFinEquiv (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R) (x y : Fin a ⊕ Fin b) :
    rx R a b M (finSumFinEquiv x) (finSumFinEquiv y) = M x y := by
  simp [Matrix.reindexAlgEquiv_apply]
theorem eq_rx_fromBlocks (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R) (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) (M : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (h1 : ∀ i j, M (Fin.castAdd b i) (Fin.castAdd b j) = A i j) (h2 : ∀ i j, M (Fin.castAdd b i) (Fin.natAdd a j) = B i j)
    (h3 : ∀ i j, M (Fin.natAdd a i) (Fin.castAdd b j) = C i j) (h4 : ∀ i j, M (Fin.natAdd a i) (Fin.natAdd a j) = D i j) :
    M = rx R a b (Matrix.fromBlocks A B C D) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [rx_finSumFinEquiv]
  rcases i with i | i <;> rcases j with j | j <;> simp [h1, h2, h3, h4]
theorem blockDiagonalGL_val (x : GL (Fin a) R) (y : GL (Fin b) R) : (blockDiagonalGL a b (x, y)).val = rx R a b (Matrix.fromBlocks x.val 0 0 y.val) := rfl
theorem unipotentBlock_val (Y : Matrix (Fin a) (Fin b) R) : (nG Y).val = rx R a b (Matrix.fromBlocks 1 Y 0 1) := rfl
theorem unipotentBlock_add (Y Y' : Matrix (Fin a) (Fin b) R) : nG (Y + Y') = nG Y * nG Y' := by
  apply Units.ext
  rw [Units.val_mul, unipotentBlock_val, unipotentBlock_val, unipotentBlock_val, ← map_mul, Matrix.fromBlocks_multiply]
  simp [add_comm]
theorem nG_zero_eq_one : nG (0 : Matrix (Fin a) (Fin b) R) = 1 := by
  apply Units.ext
  rw [unipotentBlock_val, Units.val_one, Matrix.fromBlocks_one, map_one]
theorem nG_neg_eq_inv (Y : Matrix (Fin a) (Fin b) R) : nG (-Y) = (nG Y)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← unipotentBlock_add, neg_add_cancel, nG_zero_eq_one]
theorem topRightBlock_unipotentBlock (Y : Matrix (Fin a) (Fin b) R) : tr (nG Y).val = Y := by
  ext i j
  have := rx_finSumFinEquiv (Matrix.fromBlocks 1 Y 0 1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R) (Sum.inl i) (Sum.inr j)
  simpa [tr, unipotentBlock_val] using this
theorem map_unipotentBlock {S : Type} [CommRing S] (f : R →+* S) (Y : Matrix (Fin a) (Fin b) R) :
    Matrix.GeneralLinearGroup.map f (nG Y) = nG (Y.map f) := by
  apply Units.ext
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [unipotentBlock_val, rx_finSumFinEquiv]
  change f ((nG Y).val _ _) = _
  rw [unipotentBlock_val, rx_finSumFinEquiv]
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, apply_ite f]
theorem map_blockDiagonalGL {S : Type} [CommRing S] (f : R →+* S) (x : GL (Fin a) R) (y : GL (Fin b) R) :
    Matrix.GeneralLinearGroup.map f (blockDiagonalGL a b (x, y)) = blockDiagonalGL a b (Matrix.GeneralLinearGroup.map f x, Matrix.GeneralLinearGroup.map f y) := by
  apply Units.ext
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [blockDiagonalGL_val, rx_finSumFinEquiv]
  change f ((blockDiagonalGL a b (x, y)).val _ _) = _
  rw [blockDiagonalGL_val, rx_finSumFinEquiv]
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.GeneralLinearGroup.map]
theorem val_eq (g : parJ R (a + b) a) : g.1.val = rx R a b (Matrix.fromBlocks (leviProjection R a b g).1.val (tr g.1.val) 0 (leviProjection R a b g).2.val) :=
  eq_rx_fromBlocks _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun i j => low_zero (bt1 g) i j) fun _ _ => rfl
theorem parabolic_mul_unipotentBlock (g : parJ R (a + b) a) (Y : Matrix (Fin a) (Fin b) R) :
    g.1 * nG Y = nG ((leviProjection R a b g).1.val * Y * ((leviProjection R a b g).2⁻¹).val) * g.1 := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, unipotentBlock_val, unipotentBlock_val, val_eq g, ← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h : ((leviProjection R a b g).2⁻¹).val * (leviProjection R a b g).2.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp [Matrix.mul_assoc, h, add_comm]
theorem conj_nG' (g : parJ R (a + b) a) (Y : Matrix (Fin a) (Fin b) R) :
    g.1 * nG Y * g.1⁻¹ = nG ((leviProjection R a b g).1.val * Y * ((leviProjection R a b g).2⁻¹).val) := by
  rw [parabolic_mul_unipotentBlock, mul_inv_cancel_right]
theorem eq_unipotentBlock_of_leviProjection_eq_one (g : parJ R (a + b) a) (h : leviProjection R a b g = 1) : g.1 = nG (tr g.1.val) := by
  apply Units.ext
  rw [unipotentBlock_val]
  have e := val_eq g
  rw [h] at e
  exact e
theorem blockDiagonalGL_blockTriangular_add (j : ℕ) (x : GL (Fin a) R) (y : GL (Fin b) R) (h : y.val.BlockTriangular fun t : Fin b => decide (j ≤ t.val)) :
    (blockDiagonalGL a b (x, y)).val.BlockTriangular fun t : Fin (a + b) => decide (a + j ≤ t.val) := by
  intro s t hst
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective t
  rw [blockDiagonalGL_val, rx_finSumFinEquiv]
  rw [Bool.lt_iff] at hst
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hst
  obtain ⟨h2, h1⟩ := hst
  rcases s with s | s
  · have := s.2
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at h1
    omega
  · rcases t with t | t
    · simp
    · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at h1 h2
      simp only [Matrix.fromBlocks_apply₂₂]
      apply h
      exact Bool.lt_iff.2 ⟨decide_eq_false (by omega), decide_eq_true (by omega)⟩
end BlockMatrixDecomposition
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Kronecker
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace BlockCoordinateBases
open UnipotentRadicalStructureProof BlockMatrixDecomposition
variable (E : Type) [Field E] [NumberField E]
abbrev I0 : Type := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
def EmbeddingMatrix₅ : Matrix (E →+* ℂ) (I0 E) ℂ := fun τ t => τ (integralBasis E t)
theorem exists_inverse_Vm [DecidableEq (E →+* ℂ)] : ∃ V' : Matrix (I0 E) (E →+* ℂ) ℂ, EmbeddingMatrix₅ E * V' = 1 ∧ V' * EmbeddingMatrix₅ E = 1 := by
  have hc : Fintype.card (I0 E) = Fintype.card (E →+* ℂ) := by
    rw [NumberField.Embeddings.card E ℂ, Module.finrank_eq_card_basis (integralBasis E)]
  let e₀ : I0 E ≃ (E →+* ℂ) := Fintype.equivOfCardEq hc
  let V₁ : Matrix (E →+* ℂ) (E →+* ℂ) ℂ := (EmbeddingMatrix₅ E).submatrix id e₀.symm
  have li : LinearIndependent ℂ V₁.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg τ
    have hl := linearIndependent_monoidHom E ℂ
    have hl2 : LinearIndependent ℂ (fun τ : E →+* ℂ => ((τ : E →* ℂ) : E → ℂ)) :=
      hl.comp (fun τ : E →+* ℂ => (τ : E →* ℂ)) (fun τ τ' h => by
        ext x; exact DFunLike.congr_fun h x)
    rw [Fintype.linearIndependent_iff] at hl2
    refine hl2 g ?_ τ
    funext x
    have hb : ∀ t, ∑ τ : E →+* ℂ, g τ * τ (integralBasis E t) = 0 := fun t => by
      have := congrFun hg (e₀ t)
      simpa [V₁, EmbeddingMatrix₅, Matrix.row, Finset.sum_apply] using this
    rw [← (integralBasis E).sum_repr x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, MonoidHom.coe_coe, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have : ∀ τ : E →+* ℂ, τ ((integralBasis E).repr x t • integralBasis E t) = ((integralBasis E).repr x t : ℂ) * τ (integralBasis E t) := fun τ => by
      rw [Rat.smul_def, map_mul, map_ratCast]
    simp only [this]
    have h2 := hb t
    calc _ = ((integralBasis E).repr x t : ℂ) * ∑ τ : E →+* ℂ, g τ * τ (integralBasis E t) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  have hu : IsUnit V₁ := Matrix.linearIndependent_rows_iff_isUnit.1 li
  obtain ⟨W, hW, hW'⟩ : ∃ W, V₁ * W = 1 ∧ W * V₁ = 1 := by
    obtain ⟨u, hu⟩ := hu
    exact ⟨(u⁻¹ : (Matrix _ _ ℂ)ˣ).val, by rw [← hu]; simp, by rw [← hu]; simp⟩
  refine ⟨W.submatrix e₀ id, ?_, ?_⟩
  · have : EmbeddingMatrix₅ E * W.submatrix e₀ id = V₁ * W := by
      ext τ τ'
      simp only [Matrix.mul_apply, V₁, Matrix.submatrix_apply, id]
      exact (Equiv.sum_comp e₀.symm (fun t => EmbeddingMatrix₅ E τ t * W (e₀ t) τ')).symm.trans (by simp)
    rw [this, hW]
  · have : W.submatrix e₀ id * EmbeddingMatrix₅ E = (W * V₁).submatrix e₀ e₀ := by
      ext t t'
      simp [Matrix.mul_apply, V₁]
    rw [this, hW']
    simp
variable {E} {a b : ℕ}
section coords
variable {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ (Fin a × Fin b) × I0 E)
def MatrixRationalCoordinates : Matrix (Fin a) (Fin b) E ≃ₗ[ℚ] (κ → ℚ) where
  toFun X k := (integralBasis E).repr (X (e k).1.1 (e k).1.2) (e k).2
  map_add' X Y := by ext k; simp
  map_smul' r X := by ext k; simp
  invFun z i j := ∑ t, z (e.symm ((i, j), t)) • integralBasis E t
  left_inv X := by
    ext i j
    simp only [Equiv.apply_symm_apply]
    exact (integralBasis E).sum_repr _
  right_inv z := by
    ext k
    simp only [Prod.mk.eta, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply]
    simp [Finsupp.single_apply]
theorem integralBasisCoords_apply (X : Matrix (Fin a) (Fin b) E) (k : κ) : MatrixRationalCoordinates e X k = (integralBasis E).repr (X (e k).1.1 (e k).1.2) (e k).2 := rfl
theorem integralBasisCoords_int_of_integral (X : Matrix (Fin a) (Fin b) E) (h : ∀ i j, X i j ∈ (algebraMap (𝓞 E) E).range) (k : κ) : ∃ z : ℤ, MatrixRationalCoordinates e X k = z := by
  have h1 := (mem_span_integralBasis E).2 (h (e k).1.1 (e k).1.2)
  have := ((integralBasis E).mem_span_iff_repr_mem ℤ _).1 h1 (e k).2
  obtain ⟨z, hz⟩ := this
  exact ⟨z, by rw [integralBasisCoords_apply]; simpa using hz.symm⟩
theorem Ph_symm_intCast_mem_range (z : κ → ℤ) (i j) : (MatrixRationalCoordinates e).symm (fun k => (z k : ℚ)) i j ∈ (algebraMap (𝓞 E) E).range := by
  rw [← mem_span_integralBasis E]
  refine Submodule.sum_mem _ fun t _ => ?_
  have : ((z (e.symm ((i, j), t)) : ℚ)) • integralBasis E t = z (e.symm ((i, j), t)) • integralBasis E t :=
    Int.cast_smul_eq_zsmul ℚ _ _
  simp only [MatrixRationalCoordinates, LinearEquiv.coe_symm_mk]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
def EmbeddingCoordinateMatrix : Matrix ((Fin a × Fin b) × (E →+* ℂ)) κ ℂ := fun r k => if (e k).1 = r.1 then EmbeddingMatrix₅ E r.2 (e k).2 else 0
def EmbeddingCoordinateInverse (V' : Matrix (I0 E) (E →+* ℂ) ℂ) : Matrix κ ((Fin a × Fin b) × (E →+* ℂ)) ℂ := fun k r => if (e k).1 = r.1 then V' (e k).2 r.2 else 0
variable [DecidableEq (E →+* ℂ)]
theorem Pn_mul_Pm {V' : Matrix (I0 E) (E →+* ℂ) ℂ} (h : EmbeddingMatrix₅ E * V' = 1) : EmbeddingCoordinateMatrix e * EmbeddingCoordinateInverse e V' = 1 := by
  ext r s
  simp only [Matrix.mul_apply, EmbeddingCoordinateMatrix, EmbeddingCoordinateInverse]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_eq_single r.1 (fun x _ hx => by simp [hx]) (by simp)]
  have h2 := congrFun (congrFun h r.2) s.2
  simp only [Matrix.mul_apply] at h2
  by_cases hrs : r.1 = s.1
  · simp only [if_true, hrs]
    rw [h2, Matrix.one_apply, Matrix.one_apply]
    simp [Prod.ext_iff, hrs]
  · simp [hrs, Matrix.one_apply, Prod.ext_iff]
theorem Pm_mul_Pn {V' : Matrix (I0 E) (E →+* ℂ) ℂ} (h : V' * EmbeddingMatrix₅ E = 1) : EmbeddingCoordinateInverse e V' * EmbeddingCoordinateMatrix e = 1 := by
  ext k l
  simp only [Matrix.mul_apply, EmbeddingCoordinateMatrix, EmbeddingCoordinateInverse]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_eq_single (e k).1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  have h2 := congrFun (congrFun h (e k).2) (e l).2
  simp only [Matrix.mul_apply] at h2
  by_cases hrs : (e k).1 = (e l).1
  · simp only [if_true, hrs]
    rw [h2, Matrix.one_apply, Matrix.one_apply]
    have : (e k).2 = (e l).2 ↔ k = l := by
      rw [← e.apply_eq_iff_eq, Prod.ext_iff]; simp [hrs]
    simp [this]
  · have : k ≠ l := fun h => hrs (by rw [h])
    simp [hrs, Ne.symm hrs, Matrix.one_apply, this]
theorem embeddingCoordinateMatrix_Ph (X : Matrix (Fin a) (Fin b) E) (r : (Fin a × Fin b) × (E →+* ℂ)) :
    (EmbeddingCoordinateMatrix e *ᵥ fun k => ((MatrixRationalCoordinates e X k : ℚ) : ℂ)) r = r.2 (X r.1.1 r.1.2) := by
  simp only [Matrix.mulVec, dotProduct, EmbeddingCoordinateMatrix, integralBasisCoords_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single r.1 (fun x _ hx => by simp [hx]) (by simp)]
  simp only [if_true]
  conv_rhs => rw [← (integralBasis E).sum_repr (X r.1.1 r.1.2)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  simp only [Equiv.apply_symm_apply, mul_comm]
  rfl
end coords
end BlockCoordinateBases
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Kronecker
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace BlockAdjointAction
open UnipotentRadicalStructureProof BlockMatrixDecomposition BlockCoordinateBases
variable {E : Type} [Field E] [NumberField E] {a b : ℕ}
def mulL (z : GL (Fin a) E × GL (Fin b) E) : Matrix (Fin a) (Fin b) E →ₗ[ℚ] Matrix (Fin a) (Fin b) E where
  toFun X := z.1.val * X * (z.2⁻¹).val
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]
theorem mulL_apply (z : GL (Fin a) E × GL (Fin b) E) (X) : mulL z X = z.1.val * X * (z.2⁻¹).val := rfl
theorem mulL_one : mulL (1 : GL (Fin a) E × GL (Fin b) E) = LinearMap.id := by
  ext1 X; simp [mulL_apply]
theorem mulL_mul (z z' : GL (Fin a) E × GL (Fin b) E) : mulL (z * z') = mulL z ∘ₗ mulL z' := by
  apply LinearMap.ext
  intro X
  simp [mulL_apply, Matrix.mul_assoc]
variable {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ (Fin a × Fin b) × I0 E)
def adQ : GL (Fin a) E × GL (Fin b) E →* Matrix κ κ ℚ where
  toFun z := LinearMap.toMatrix' ((MatrixRationalCoordinates e).toLinearMap ∘ₗ mulL z ∘ₗ (MatrixRationalCoordinates e).symm.toLinearMap)
  map_one' := by
    rw [mulL_one, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro x
    simp
  map_mul' z z' := by
    rw [← LinearMap.toMatrix'_comp]
    congr 1
    apply LinearMap.ext
    intro x
    simp [mulL_mul]
theorem adjointMatrix_mulVec_integralBasisCoords (z : GL (Fin a) E × GL (Fin b) E) (X) : adQ e z *ᵥ MatrixRationalCoordinates e X = MatrixRationalCoordinates e (mulL z X) := by
  change LinearMap.toMatrix' _ *ᵥ _ = _
  rw [LinearMap.toMatrix'_mulVec]
  simp
def adF : GL (Fin a) E × GL (Fin b) E →* Matrix κ κ ℝ :=
  ((algebraMap ℚ ℝ).mapMatrix : Matrix κ κ ℚ →+* Matrix κ κ ℝ).toMonoidHom.comp (adQ e)
theorem adF_apply (z : GL (Fin a) E × GL (Fin b) E) (k l : κ) : adF e z k l = (adQ e z k l : ℝ) := rfl
def embeddingPointsGL (n : ℕ) : GL (Fin n) E →* (E →+* ℂ) → GL (Fin n) ℂ := Pi.monoidHom fun τ => Matrix.GeneralLinearGroup.map τ
theorem embeddingPointsGL_val (n : ℕ) (x : GL (Fin n) E) (τ : E →+* ℂ) : (embeddingPointsGL n x τ).val = x.val.map τ := rfl
theorem embeddingPointsGL_inv_val (n : ℕ) (x : GL (Fin n) E) (τ : E →+* ℂ) : ((embeddingPointsGL n x τ)⁻¹).val = (x⁻¹).val.map τ := by
  rw [← embeddingPointsGL_val, map_inv]; rfl
variable [DecidableEq (E →+* ℂ)]
theorem Dm_mulVec_apply {c : Type} [Fintype c] [DecidableEq c] (x : c → GL (Fin a) ℂ) (y : c → GL (Fin b) ℂ) (f : (Fin a × Fin b) × c → ℂ) (r : (Fin a × Fin b) × c) :
    (Dm x y *ᵥ f) r = ((x r.2).val * (Matrix.of fun i j => f ((i, j), r.2)) * ((y r.2)⁻¹).val) r.1.1 r.1.2 := by
  simp only [Matrix.mulVec, dotProduct, Dm, Matrix.blockDiagonal_apply]
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single r.2 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [if_true, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem key (z : GL (Fin a) E × GL (Fin b) E) :
    EmbeddingCoordinateMatrix e * (adQ e z).map (fun q : ℚ => (q : ℂ)) = Dm (embeddingPointsGL a z.1) (embeddingPointsGL b z.2) * EmbeddingCoordinateMatrix e := by
  ext r k
  let X := (MatrixRationalCoordinates e).symm (Pi.single k 1)
  have hX : MatrixRationalCoordinates e X = Pi.single k 1 := by simp [X]
  have c1 : (fun l => (adQ e z l k : ℂ)) = fun l => ((MatrixRationalCoordinates e (mulL z X) l : ℚ) : ℂ) := by
    rw [← adjointMatrix_mulVec_integralBasisCoords, hX]
    funext l
    simp [Matrix.mulVec_single_one, Matrix.col]
  have c2 : (fun s => EmbeddingCoordinateMatrix e s k) = fun s : (Fin a × Fin b) × (E →+* ℂ) => s.2 (X s.1.1 s.1.2) := by
    funext s
    rw [← embeddingCoordinateMatrix_Ph e X s, hX]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
    simp
  have l1 : (EmbeddingCoordinateMatrix e * (adQ e z).map (fun q : ℚ => (q : ℂ))) r k = (EmbeddingCoordinateMatrix e *ᵥ fun l => ((MatrixRationalCoordinates e (mulL z X) l : ℚ) : ℂ)) r := by
    rw [← c1]; rfl
  have l2 : (Dm (embeddingPointsGL a z.1) (embeddingPointsGL b z.2) * EmbeddingCoordinateMatrix e) r k = (Dm (embeddingPointsGL a z.1) (embeddingPointsGL b z.2) *ᵥ fun s => EmbeddingCoordinateMatrix e s k) r := rfl
  rw [l1, embeddingCoordinateMatrix_Ph, l2, c2, Dm_mulVec_apply, mulL_apply, embeddingPointsGL_val, embeddingPointsGL_inv_val]
  change _ = (z.1.val.map r.2 * X.map r.2 * (z.2⁻¹).val.map r.2) r.1.1 r.1.2
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  rfl
def RealCoordinateMatrix (y : κ → ℝ) (τ : E →+* ℂ) : Matrix (Fin a) (Fin b) ℂ := fun i j => (EmbeddingCoordinateMatrix e *ᵥ fun k => (y k : ℂ)) ((i, j), τ)
theorem Zy_map_add (y y' : κ → ℝ) (τ : E →+* ℂ) : RealCoordinateMatrix e (y + y') τ = RealCoordinateMatrix e y τ + RealCoordinateMatrix e y' τ := by
  ext i j
  simp only [RealCoordinateMatrix, Matrix.add_apply, ← Pi.add_apply (EmbeddingCoordinateMatrix e *ᵥ _), ← Matrix.mulVec_add]
  congr 2
  funext k
  simp
theorem Zy_Ph_eq_map (X : Matrix (Fin a) (Fin b) E) (τ : E →+* ℂ) : RealCoordinateMatrix e (fun k => ((MatrixRationalCoordinates e X k : ℚ) : ℝ)) τ = X.map τ := by
  ext i j
  simp only [RealCoordinateMatrix, Complex.ofReal_ratCast]
  exact embeddingCoordinateMatrix_Ph e X ((i, j), τ)
theorem cast_vec (z : GL (Fin a) E × GL (Fin b) E) (y : κ → ℝ) :
    (fun k => (((adF e z) *ᵥ y) k : ℂ)) = (adQ e z).map (fun q : ℚ => (q : ℂ)) *ᵥ fun k => (y k : ℂ) := by
  funext k
  simp [Matrix.mulVec, dotProduct, adF_apply]
theorem Zy_adF_mulVec (z : GL (Fin a) E × GL (Fin b) E) (y : κ → ℝ) (τ : E →+* ℂ) :
    RealCoordinateMatrix e ((adF e z) *ᵥ y) τ = (embeddingPointsGL a z.1 τ).val * RealCoordinateMatrix e y τ * ((embeddingPointsGL b z.2 τ)⁻¹).val := by
  ext i j
  simp only [RealCoordinateMatrix]
  rw [cast_vec, Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec, Dm_mulVec_apply]
  rfl
theorem cAd_eq {V' : Matrix (I0 E) (E →+* ℂ) ℂ} (h : EmbeddingCoordinateInverse e V' * EmbeddingCoordinateMatrix e = 1) (z : GL (Fin a) E × GL (Fin b) E) :
    complexifiedBlockAction (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) (embeddingPointsGL a z.1) (embeddingPointsGL b z.2) = (adF e z).map Complex.ofRealHom := by
  have e1 : (adF e z).map Complex.ofRealHom = (adQ e z).map (fun q : ℚ => (q : ℂ)) := by
    ext k l
    simp [adF_apply]
  rw [e1, complexifiedBlockAction, Matrix.mul_assoc, ← key, ← Matrix.mul_assoc, h, Matrix.one_mul]
end BlockAdjointAction
end AutomorphicCohomology
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace UnipotentCoordinateConjugation
open UnipotentRadicalStructureProof BlockMatrixDecomposition
section gen
variable {R : Type} [CommRing R] {a b : ℕ}
theorem p_eq (p : parJ R (a + b) a →* GL (Fin a) R × GL (Fin b) R) (h : ParabolicLevelStatements.IsLeviProjection a b p) : p = leviProjection R a b := by
  ext1 g
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · ext i j; exact (h g).1 i j
  · ext i j; exact (h g).2 i j
theorem blockDiagonalGL_mem_maximalParabolic_add (x : GL (Fin a) R) (y : GL (Fin b) R) (j : ℕ) (h : y ∈ parJ R b j) : blockDiagonalGL a b (x, y) ∈ parJ R (a + b) (a + j) := by
  refine ⟨blockDiagonalGL_blockTriangular_add j x y h.1, ?_⟩
  have : (blockDiagonalGL a b (x, y))⁻¹ = blockDiagonalGL a b (x⁻¹, y⁻¹) := (map_inv (blockDiagonalGL a b) (x, y)).symm
  rw [this]
  exact blockDiagonalGL_blockTriangular_add j _ _ h.2
theorem mem_maximalParabolic_zero (y : GL (Fin b) R) : y ∈ parJ R b 0 := by
  have key : ∀ M : Matrix (Fin b) (Fin b) R, M.BlockTriangular (fun x : Fin b => decide (0 ≤ x.val)) := by
    intro M s t hst
    simp at hst
  exact ⟨key _, key _⟩
theorem blockDiagonalGL_mem_maximalParabolic (x : GL (Fin a) R) (y : GL (Fin b) R) : blockDiagonalGL a b (x, y) ∈ parJ R (a + b) a :=
  blockDiagonalGL_mem_maximalParabolic_add x y 0 (mem_maximalParabolic_zero y)
theorem leviProjection_blockDiagonalGL (g : parJ R (a + b) a) (x : GL (Fin a) R) (y : GL (Fin b) R) (h : g.1 = blockDiagonalGL a b (x, y)) : leviProjection R a b g = (x, y) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · ext i j
    change g.1.val (Fin.castAdd b i) (Fin.castAdd b j) = _
    rw [h, blockDiagonalGL_val]
    have := rx_finSumFinEquiv (Matrix.fromBlocks x.val 0 0 y.val : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R) (Sum.inl i) (Sum.inl j)
    simpa using this
  · ext i j
    change g.1.val (Fin.natAdd a i) (Fin.natAdd a j) = _
    rw [h, blockDiagonalGL_val]
    have := rx_finSumFinEquiv (Matrix.fromBlocks x.val 0 0 y.val : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R) (Sum.inr i) (Sum.inr j)
    simpa using this
theorem blockDiagonalGL_mul_unipotentBlock (x : GL (Fin a) R) (y : GL (Fin b) R) (Z : Matrix (Fin a) (Fin b) R) :
    blockDiagonalGL a b (x, y) * nG Z = nG (x.val * Z * (y⁻¹).val) * blockDiagonalGL a b (x, y) := by
  have := parabolic_mul_unipotentBlock (⟨blockDiagonalGL a b (x, y), blockDiagonalGL_mem_maximalParabolic x y⟩ : parJ R (a + b) a) Z
  rwa [leviProjection_blockDiagonalGL _ x y rfl] at this
theorem blockTriangular_nG (j : ℕ) (Y : Matrix (Fin a) (Fin b) R) : (nG Y).val.BlockTriangular fun t : Fin (a + b) => decide (a + j ≤ t.val) := by
  intro s t hst
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective t
  rw [unipotentBlock_val, rx_finSumFinEquiv]
  rw [Bool.lt_iff] at hst
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hst
  obtain ⟨h2, h1⟩ := hst
  rcases s with s | s
  · have := s.2
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at h1
    omega
  · rcases t with t | t
    · simp
    · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at h1 h2
      simp only [Matrix.fromBlocks_apply₂₂]
      rw [Matrix.one_apply_ne]
      intro h
      rw [h] at h1
      omega
theorem nG_mem_parJ (j : ℕ) (Y : Matrix (Fin a) (Fin b) R) : nG Y ∈ parJ R (a + b) (a + j) := by
  refine ⟨blockTriangular_nG j Y, ?_⟩
  rw [← nG_neg_eq_inv]
  exact blockTriangular_nG j _
theorem leviProjection_unipotentBlock (g : parJ R (a + b) a) (Y : Matrix (Fin a) (Fin b) R) (h : g.1 = nG Y) : leviProjection R a b g = 1 := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · ext i j
    change g.1.val (Fin.castAdd b i) (Fin.castAdd b j) = _
    rw [h, unipotentBlock_val]
    have := rx_finSumFinEquiv (Matrix.fromBlocks 1 Y 0 1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R) (Sum.inl i) (Sum.inl j)
    simpa using this
  · ext i j
    change g.1.val (Fin.natAdd a i) (Fin.natAdd a j) = _
    rw [h, unipotentBlock_val]
    have := rx_finSumFinEquiv (Matrix.fromBlocks 1 Y 0 1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R) (Sum.inr i) (Sum.inr j)
    simpa using this
theorem blockTriangular_bottomRightBlock {j : ℕ} {M : Matrix (Fin (a + b)) (Fin (a + b)) R} (h : M.BlockTriangular fun t : Fin (a + b) => decide (a + j ≤ t.val)) :
    (bottomRightBlock M).BlockTriangular fun t : Fin b => decide (j ≤ t.val) := by
  intro s t hst
  rw [Bool.lt_iff] at hst
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hst
  apply h
  refine Bool.lt_iff.2 ⟨decide_eq_false ?_, decide_eq_true ?_⟩
  · simp only [Fin.val_natAdd]; omega
  · simp only [Fin.val_natAdd]; omega
theorem leviProjection_snd_mem_maximalParabolic (g : parJ R (a + b) a) (j : ℕ) (h : g.1 ∈ parJ R (a + b) (a + j)) : (leviProjection R a b g).2 ∈ parJ R b j :=
  ⟨blockTriangular_bottomRightBlock h.1, blockTriangular_bottomRightBlock h.2⟩
end gen
section field
variable {E : Type} [Field E] {a b : ℕ} {σ : Finset ℕ}
theorem Qs_le_parJ : ParabolicLevelStatements.RefinedParabolic E a b σ ≤ parJ E (a + b) a := by
  intro q h
  simp only [ParabolicLevelStatements.RefinedParabolic, standardParabolic, Subgroup.mem_iInf] at h
  exact h a (Finset.mem_insert_self _ _)
def incl : ParabolicLevelStatements.RefinedParabolic E a b σ →* parJ E (a + b) a := Subgroup.inclusion Qs_le_parJ
theorem proj_mem (q : ParabolicLevelStatements.RefinedParabolic E a b σ) : (leviProjection E a b (incl q)).2 ∈ standardParabolic E b σ := by
  have h := q.2
  simp only [ParabolicLevelStatements.RefinedParabolic, standardParabolic, Subgroup.mem_iInf] at h
  simp only [standardParabolic, Subgroup.mem_iInf]
  exact fun j hj => leviProjection_snd_mem_maximalParabolic _ j (h (a + j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)))
def piQ : ParabolicLevelStatements.RefinedParabolic E a b σ →* GL (Fin a) E × standardParabolic E b σ :=
  ((MonoidHom.fst _ _).comp ((leviProjection E a b).comp incl)).prod
    (((MonoidHom.snd _ _).comp ((leviProjection E a b).comp incl)).codRestrict (standardParabolic E b σ) proj_mem)
theorem sec_mem (x : GL (Fin a) E × standardParabolic E b σ) : blockDiagonalGL a b (x.1, x.2.1) ∈ ParabolicLevelStatements.RefinedParabolic E a b σ := by
  have h := x.2.2
  simp only [standardParabolic, Subgroup.mem_iInf] at h
  simp only [ParabolicLevelStatements.RefinedParabolic, standardParabolic, Subgroup.mem_iInf]
  intro j hj
  rcases Finset.mem_insert.1 hj with rfl | hj
  · exact blockDiagonalGL_mem_maximalParabolic _ _
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact blockDiagonalGL_mem_maximalParabolic_add _ _ i (h i hi)
def parabolicLeviSection : GL (Fin a) E × standardParabolic E b σ →* ParabolicLevelStatements.RefinedParabolic E a b σ :=
  ((blockDiagonalGL a b).comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype)).codRestrict _ sec_mem
theorem parabolicLeviSection_val (x : GL (Fin a) E × standardParabolic E b σ) : (parabolicLeviSection x).1 = blockDiagonalGL a b (x.1, x.2.1) := rfl
theorem leviQuotient_parabolicLeviSection (x : GL (Fin a) E × standardParabolic E b σ) : piQ (parabolicLeviSection x) = x := by
  have h := leviProjection_blockDiagonalGL (incl (parabolicLeviSection x)) x.1 x.2.1 rfl
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (Subtype.ext h2)
theorem leviQuotient_fst (q : ParabolicLevelStatements.RefinedParabolic E a b σ) : (piQ q).1 = (leviProjection E a b (incl q)).1 := rfl
theorem leviQuotient_snd (q : ParabolicLevelStatements.RefinedParabolic E a b σ) : (piQ q).2.1 = (leviProjection E a b (incl q)).2 := rfl
def Xof (n : (piQ (E := E) (a := a) (b := b) (σ := σ)).ker) : Matrix (Fin a) (Fin b) E := tr n.1.1.val
theorem ker_eq (n : (piQ (E := E) (a := a) (b := b) (σ := σ)).ker) : n.1.1 = nG (Xof n) := by
  refine eq_unipotentBlock_of_leviProjection_eq_one (incl n.1) ?_
  have h : piQ n.1 = 1 := n.2
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun z => z.2.1) h
  exact Prod.ext h1 h2
theorem Xof_mul (n n' : (piQ (E := E) (a := a) (b := b) (σ := σ)).ker) : Xof (n * n') = Xof n + Xof n' := by
  have h : (n * n').1.1 = nG (Xof n + Xof n') := by
    rw [unipotentBlock_add, ← ker_eq, ← ker_eq]; rfl
  simp only [Xof] at h ⊢
  rw [h, topRightBlock_unipotentBlock]
theorem Xof_inj : Function.Injective (Xof (E := E) (a := a) (b := b) (σ := σ)) := fun n n' h => by
  apply Subtype.ext
  apply Subtype.ext
  rw [ker_eq n, ker_eq n', h]
def unipotentElementOfMatrix (X : Matrix (Fin a) (Fin b) E) : ParabolicLevelStatements.RefinedParabolic E a b σ := ⟨nG X, by
  simp only [ParabolicLevelStatements.RefinedParabolic, standardParabolic, Subgroup.mem_iInf]
  intro j hj
  rcases Finset.mem_insert.1 hj with rfl | hj
  · exact nG_mem_parJ₂ X
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact nG_mem_parJ i X⟩
def nK (X : Matrix (Fin a) (Fin b) E) : (piQ (E := E) (a := a) (b := b) (σ := σ)).ker :=
  ⟨unipotentElementOfMatrix X, by
    have h := leviProjection_unipotentBlock (incl (unipotentElementOfMatrix X : ParabolicLevelStatements.RefinedParabolic E a b σ)) X rfl
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact MonoidHom.mem_ker.2 (Prod.ext h1 (Subtype.ext h2))⟩
theorem coordinate_kernelElement (X : Matrix (Fin a) (Fin b) E) : Xof (nK X : (piQ (E := E) (a := a) (b := b) (σ := σ)).ker) = X := topRightBlock_unipotentBlock X
theorem Xof_conj (q : ParabolicLevelStatements.RefinedParabolic E a b σ) (n n' : (piQ (E := E) (a := a) (b := b) (σ := σ)).ker) (h : n'.1 = q * n.1 * q⁻¹) :
    Xof n' = (piQ q).1.val * Xof n * (((piQ q).2.1)⁻¹).val := by
  have h1 := conj_nG' (incl q) (Xof n)
  have h2 : n'.1.1 = q.1 * nG (Xof n) * q.1⁻¹ := by
    rw [← ker_eq, h]; rfl
  have h3 : n'.1.1 = nG ((piQ q).1.val * Xof n * (((piQ q).2.1)⁻¹).val) := by
    rw [h2]; exact h1
  simp only [Xof] at h3 ⊢
  rw [h3, topRightBlock_unipotentBlock]
end field
end UnipotentCoordinateConjugation
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace UnipotentPolynomialAction
open UnipotentRadicalStructureProof BlockMatrixDecomposition BlockCoordinateBases BlockAdjointAction UnipotentCoordinateConjugation
section U
variable {E : Type} [Field E] [NumberField E] {a b : ℕ}
variable {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ (Fin a × Fin b) × I0 E) [DecidableEq (E →+* ℂ)]
variable {δ : Type} [Fintype δ] [DecidableEq δ] (R : ((E →+* ℂ) → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ)
def UnipotentTranslation (y : κ → ℝ) : Matrix δ δ ℂ := R fun τ => nG (RealCoordinateMatrix e y τ)
theorem Uy_add_eq_mul (y y' : κ → ℝ) : UnipotentTranslation e R (y + y') = UnipotentTranslation e R y * UnipotentTranslation e R y' := by
  rw [UnipotentTranslation, UnipotentTranslation, UnipotentTranslation, ← map_mul]
  congr 1
  funext τ
  rw [Zy_map_add, unipotentBlock_add]
  rfl
theorem blkD_mul_Uy_eq_Uy_adF_mulVec_mul (z : GL (Fin a) E × GL (Fin b) E) (y : κ → ℝ) :
    R (fun τ => blockDiagonalGL a b (embeddingPointsGL a z.1 τ, embeddingPointsGL b z.2 τ)) * UnipotentTranslation e R y =
      UnipotentTranslation e R ((adF e z) *ᵥ y) * R (fun τ => blockDiagonalGL a b (embeddingPointsGL a z.1 τ, embeddingPointsGL b z.2 τ)) := by
  rw [UnipotentTranslation, UnipotentTranslation, ← map_mul, ← map_mul]
  congr 1
  funext τ
  simp only [Pi.mul_apply]
  rw [Zy_adF_mulVec, blockDiagonalGL_mul_unipotentBlock]
theorem exists_mvPolynomial_eval_eq_nG_entry (τ : E →+* ℂ) (r s : Fin (a + b)) : ∃ L : MvPolynomial κ ℂ, ∀ y : κ → ℝ,
    (nG (RealCoordinateMatrix e y τ)).val r s = MvPolynomial.eval (fun i => (y i : ℂ)) L := by
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  rcases r with i | i <;> rcases s with j | j
  · exact ⟨MvPolynomial.C ((1 : Matrix (Fin a) (Fin a) ℂ) i j), fun y => by rw [unipotentBlock_val, rx_finSumFinEquiv]; simp⟩
  · refine ⟨∑ k, MvPolynomial.C (EmbeddingCoordinateMatrix e ((i, j), τ) k) * MvPolynomial.X k, fun y => ?_⟩
    rw [unipotentBlock_val, rx_finSumFinEquiv]
    simp [RealCoordinateMatrix, Matrix.mulVec, dotProduct]
  · exact ⟨0, fun y => by rw [unipotentBlock_val, rx_finSumFinEquiv]; simp⟩
  · exact ⟨MvPolynomial.C ((1 : Matrix (Fin b) (Fin b) ℂ) i j), fun y => by rw [unipotentBlock_val, rx_finSumFinEquiv]; simp⟩
theorem det_nG_eq_one (Z : Matrix (Fin a) (Fin b) ℂ) : (nG Z).val.det = 1 := by
  rw [unipotentBlock_val, Matrix.det_reindexAlgEquiv, Matrix.det_fromBlocks_zero₂₁]
  simp
theorem exists_mvPolynomial_eval_eq_Uy_entry (e₀ : ℕ) (P : δ → δ → MvPolynomial ((E →+* ℂ) × Fin (a + b) × Fin (a + b)) ℂ)
    (hR : ∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ e₀ = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q)) (p q : δ) :
    ∃ Q : MvPolynomial κ ℂ, ∀ y : κ → ℝ, UnipotentTranslation e R y p q = MvPolynomial.eval (fun i => (y i : ℂ)) Q := by
  choose L hL using fun τ r s => exists_mvPolynomial_eval_eq_nG_entry e τ r s
  refine ⟨MvPolynomial.bind₁ (fun z : (E →+* ℂ) × Fin (a + b) × Fin (a + b) => L z.1 z.2.1 z.2.2) (P p q), fun y => ?_⟩
  have h := hR (fun τ => nG (RealCoordinateMatrix e y τ)) p q
  simp only [det_nG_eq_one, Finset.prod_const_one, one_pow, mul_one] at h
  have h2 : MvPolynomial.eval (fun i => (y i : ℂ)) (MvPolynomial.bind₁ (fun z : (E →+* ℂ) × Fin (a + b) × Fin (a + b) => L z.1 z.2.1 z.2.2) (P p q)) =
      MvPolynomial.eval (fun z : (E →+* ℂ) × Fin (a + b) × Fin (a + b) => MvPolynomial.eval (fun i => (y i : ℂ)) (L z.1 z.2.1 z.2.2)) (P p q) :=
    MvPolynomial.eval₂Hom_bind₁ _ _ _ _
  rw [h2, UnipotentTranslation, h]
  simp only [hL]
end U
end UnipotentPolynomialAction
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace AdelicUnipotentLattice
open UnipotentRadicalStructureProof BlockMatrixDecomposition BlockCoordinateBases BlockAdjointAction UnipotentCoordinateConjugation UnipotentPolynomialAction
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} {σ : Finset ℕ}
def nA (Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a := ⟨nG Y, nG_mem_parJ₂ Y⟩
theorem adelicUnipotentBlock_add (Y Y' : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : nA (Y + Y') = nA Y * nA Y' := Subtype.ext (unipotentBlock_add Y Y')
theorem nA_zero_eq_one : nA (0 : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := Subtype.ext nG_zero_eq_one
theorem adelicUnipotentBlock_neg (Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : nA (-Y) = (nA Y)⁻¹ := Subtype.ext (nG_neg_eq_inv Y)
def mA : Matrix (Fin a) (Fin b) E →+ Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).toAddMonoidHom.mapMatrix
theorem toFiniteAdeleMatrix_apply (X : Matrix (Fin a) (Fin b) E) (i j) : mA X i j = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (X i j) := rfl
theorem iota_n (ι : ParabolicLevelStatements.RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (hι : ∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1)
    (n : (piQ (E := E) (a := a) (b := b) (σ := σ)).ker) : ι n.1 = nA (mA (Xof n)) := by
  apply Subtype.ext
  rw [hι, ker_eq n]
  exact map_unipotentBlock (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) _
theorem alg_nat (q : ℕ) (x : E) : algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((q : ℚ) • x) = (q : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_mul, map_natCast]
variable {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ (Fin a × Fin b) × I0 E)
def UnipotentLatticeCoordinates (m : Pl E → ℕ) (g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) : AddSubgroup (κ → ℚ) where
  carrier := {z | g⁻¹ * nA (mA ((MatrixRationalCoordinates e).symm z)) * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m}
  zero_mem' := by
    simp only [Set.mem_setOf_eq, map_zero, nA_zero_eq_one, mul_one, inv_mul_cancel]
    exact one_mem _
  add_mem' {x y} h h' := by
    simp only [Set.mem_setOf_eq, map_add, adelicUnipotentBlock_add] at h h' ⊢
    have : g⁻¹ * (nA (mA ((MatrixRationalCoordinates e).symm x)) * nA (mA ((MatrixRationalCoordinates e).symm y))) * g =
      (g⁻¹ * nA (mA ((MatrixRationalCoordinates e).symm x)) * g) * (g⁻¹ * nA (mA ((MatrixRationalCoordinates e).symm y)) * g) := by group
    rw [this]
    exact mul_mem h h'
  neg_mem' {x} h := by
    simp only [Set.mem_setOf_eq, map_neg, adelicUnipotentBlock_neg] at h ⊢
    have : g⁻¹ * (nA (mA ((MatrixRationalCoordinates e).symm x)))⁻¹ * g = (g⁻¹ * nA (mA ((MatrixRationalCoordinates e).symm x)) * g)⁻¹ := by group
    rw [this]
    exact inv_mem h
theorem lat_of (hL : BoundedSubgroupIsLattice) (m : Pl E → ℕ) (ι : ParabolicLevelStatements.RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (hι : ∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1)
    (g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (N N' : ℕ) (hN : N ≠ 0) (hN' : N' ≠ 0)
    (hO : ∀ x : E, (∀ w, ‖AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)‖ ≤ 1) ↔ x ∈ (algebraMap (𝓞 E) E).range)
    (h : ∀ Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E),
      ((∀ i j w, ‖AutomorphicRepresentationsGL.ev w (Y i j)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (N : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖) → g⁻¹ * nA Y * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m) ∧
      (g⁻¹ * nA Y * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m → ∀ i j w, ‖AutomorphicRepresentationsGL.ev w ((N' : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Y i j)‖ ≤ 1)) :
    ∃ bb : Module.Basis κ ℝ (κ → ℝ), ∀ y, y ∈ Submodule.span ℤ (Set.range bb) ↔
      ∃ n : (piQ (E := E) (a := a) (b := b) (σ := σ)).ker, (fun k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ)) = y ∧ g⁻¹ * ι n * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m := by
  obtain ⟨bb, hb⟩ := hL κ (UnipotentLatticeCoordinates e m g) N N' hN hN' (fun z => by
    refine (h _).1 fun i j w => ?_
    have e1 : (fun k => (N : ℚ) * z k) = (N : ℚ) • (fun k => (z k : ℚ)) := by ext k; simp
    rw [e1, map_smul, toFiniteAdeleMatrix_apply, Matrix.smul_apply, alg_nat, map_mul, norm_mul]
    have := (hO _).2 (Ph_symm_intCast_mem_range e z i j) w
    calc _ ≤ ‖AutomorphicRepresentationsGL.ev w (N : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := mul_one _) (fun x hx => by
    have h2 := (h _).2 hx
    have int : ∀ i j, ((N' : ℚ) • (MatrixRationalCoordinates e).symm x) i j ∈ (algebraMap (𝓞 E) E).range := fun i j => (hO _).1 fun w => by
      have := h2 i j w
      rw [toFiniteAdeleMatrix_apply] at this
      rwa [Matrix.smul_apply, alg_nat]
    choose z hz using integralBasisCoords_int_of_integral e ((N' : ℚ) • (MatrixRationalCoordinates e).symm x) int
    refine ⟨z, fun k => ?_⟩
    rw [← hz k, map_smul]
    simp)
  refine ⟨bb, fun y => ?_⟩
  rw [hb]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨nK ((MatrixRationalCoordinates e).symm x), ?_, ?_⟩
    · funext k
      rw [coordinate_kernelElement]
      simp
    · rw [iota_n ι hι, coordinate_kernelElement]
      exact hx
  · rintro ⟨n, rfl, hn⟩
    refine ⟨MatrixRationalCoordinates e (Xof n), ?_, rfl⟩
    change g⁻¹ * nA (mA ((MatrixRationalCoordinates e).symm (MatrixRationalCoordinates e (Xof n)))) * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m
    rw [LinearEquiv.symm_apply_apply, ← iota_n ι hι]
    exact hn
theorem dense_of (m : Pl E → ℕ) (ι : ParabolicLevelStatements.RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (hι : ∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1)
    (g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (N : ℕ) (hN : N ≠ 0)
    (hS : ∀ (C : ℕ) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E), C ≠ 0 → ∃ q : E, ∀ w, ‖AutomorphicRepresentationsGL.ev w (y - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) q)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (C : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖)
    (h : ∀ Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), (∀ i j w, ‖AutomorphicRepresentationsGL.ev w (Y i j)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (N : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖) → g⁻¹ * nA Y * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m)
    (x : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (hx : x ∈ (leviProjection (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a b).ker) :
    ∃ n : (piQ (E := E) (a := a) (b := b) (σ := σ)).ker, g⁻¹ * ((ι n)⁻¹ * x) * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m := by
  obtain ⟨Y, hY⟩ : ∃ Y, x = nA Y := ⟨_, Subtype.ext (eq_unipotentBlock_of_leviProjection_eq_one x (MonoidHom.mem_ker.1 hx))⟩
  choose q hq using fun i j => hS N (Y i j) hN
  refine ⟨nK (Matrix.of q), ?_⟩
  rw [iota_n ι hι, coordinate_kernelElement, hY, ← adelicUnipotentBlock_neg, ← adelicUnipotentBlock_add]
  refine h _ fun i j w => ?_
  change ‖AutomorphicRepresentationsGL.ev w (-(algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (q i j)) + Y i j)‖ ≤ _
  rw [neg_add_eq_sub]
  exact hq i j w
end AdelicUnipotentLattice
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace UnipotentRadicalAssembly
open UnipotentRadicalStructureProof BlockMatrixDecomposition BlockCoordinateBases BlockAdjointAction UnipotentCoordinateConjugation UnipotentPolynomialAction AdelicUnipotentLattice
theorem adF_vec {E : Type} [Field E] [NumberField E] {a b : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ (Fin a × Fin b) × I0 E)
    (z : GL (Fin a) E × GL (Fin b) E) (X : Matrix (Fin a) (Fin b) E) :
    (adF e z) *ᵥ (fun k => ((MatrixRationalCoordinates e X k : ℚ) : ℝ)) = fun k => ((MatrixRationalCoordinates e (mulL z X) k : ℚ) : ℝ) := by
  rw [← adjointMatrix_mulVec_integralBasisCoords]
  funext k
  simp [Matrix.mulVec, dotProduct, adF_apply]
theorem unipotentTranslationsFiniteSupport_of (hL : BoundedSubgroupIsLattice) (hA : UnipotentLevelBounds) (hG : AlgebraicInEachFactor) : UnipotentTranslationsFiniteSupport := by
  intro E _ _ a b σ m δ _ _ W ι p hm hW hι hp
  letI : DecidableEq (E →+* ℂ) := Classical.decEq _
  obtain rfl := p_eq p hp
  obtain ⟨R, e₀, P, hR, hWR⟩ := hW
  obtain ⟨V', hV1, hV2⟩ := exists_inverse_Vm E
  obtain ⟨hA1, hS, hO⟩ := hA E
  let d := Fintype.card ((Fin a × Fin b) × I0 E)
  let e : Fin d ≃ (Fin a × Fin b) × I0 E := (Fintype.equivFin _).symm
  have h1 := Pn_mul_Pm e hV1
  have h2 := Pm_mul_Pn e hV2
  obtain ⟨⟨e₁, P₁, hP₁⟩, e₂, P₂, hP₂⟩ := hG (E →+* ℂ) (Fin d) δ a b R e₀ P (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 hR
  have hWs : ∀ x : GL (Fin a) E × standardParabolic E b σ, W (parabolicLeviSection x).1 = R fun τ => blockDiagonalGL a b (embeddingPointsGL a x.1 τ, embeddingPointsGL b x.2.1 τ) := by
    intro x
    rw [hWR, parabolicLeviSection_val]
    congr 1
    funext τ
    exact map_blockDiagonalGL τ _ _
  refine ⟨Fin d, inferInstance, inferInstance, piQ, parabolicLeviSection, (adF e).comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype),
    fun n k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ), UnipotentTranslation e R, (LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2).comp ((embeddingPointsGL a).prodMap (embeddingPointsGL b)), ?_, ?_, ?_, ?_⟩
  · exact
    { sec := leviQuotient_parabolicLeviSection
      cmp := fun q => by
        refine Prod.ext (Units.ext ?_) (Units.ext ?_)
        · refine Matrix.ext fun i j => ?_
          change (ι q).1.val (Fin.castAdd b i) (Fin.castAdd b j) = _
          rw [hι]
          rfl
        · refine Matrix.ext fun i j => ?_
          change (ι q).1.val (Fin.natAdd a i) (Fin.natAdd a j) = _
          rw [hι]
          rfl
      surj := fun z => ⟨⟨blockDiagonalGL a b z, blockDiagonalGL_mem_maximalParabolic z.1 z.2⟩, leviProjection_blockDiagonalGL _ z.1 z.2 rfl⟩
      add := fun n n' => by
        funext k
        simp only [Xof_mul, map_add, Pi.add_apply, Rat.cast_add]
      inj := fun n n' h => Xof_inj ((MatrixRationalCoordinates e).injective (funext fun k => Rat.cast_injective (α := ℝ) (congrFun h k)))
      cj := fun q n n' h => by
        have := adF_vec e ((piQ q).1, (piQ q).2.1) (Xof n)
        change (fun k => ((MatrixRationalCoordinates e (Xof n') k : ℚ) : ℝ)) = adF e ((piQ q).1, (piQ q).2.1) *ᵥ (fun k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ))
        rw [this, Xof_conj q n n' h]
        rfl
      lat := fun g => by
        obtain ⟨N, N', hN, hN', hh⟩ := hA1 a b m g hm
        exact lat_of e hL m ι hι g N N' hN hN' hO hh
      dense := fun g x hx => by
        obtain ⟨N, N', hN, hN', hh⟩ := hA1 a b m g hm
        exact dense_of m ι hι g N hN hS (fun Y => (hh Y).1) x hx
      act := fun n => by
        change W n.1.1 = UnipotentTranslation e R (fun k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ))
        rw [hWR, ker_eq n, UnipotentTranslation]
        congr 1
        funext τ
        rw [map_unipotentBlock, Zy_Ph_eq_map]
      hom := Uy_add_eq_mul e R
      eqv := fun x y => by
        change W (parabolicLeviSection x).1 * _ = UnipotentTranslation e R (adF e (x.1, x.2.1) *ᵥ y) * W (parabolicLeviSection x).1
        rw [hWs]
        exact blkD_mul_Uy_eq_Uy_adF_mulVec_mul e R (x.1, x.2.1) y
      pol := exists_mvPolynomial_eval_eq_Uy_entry e R e₀ P hR }
  · intro x
    have hc : UnitaryBaseChange.Lam (complexifiedBlockAction (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) (embeddingPointsGL a x.1)⁻¹ (embeddingPointsGL b x.2.1)⁻¹).transpose = LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (adF e (x.1⁻¹, x.2.1⁻¹)).transpose) := by
      have h3 := cAd_eq e h2 (x.1⁻¹, x.2.1⁻¹)
      simp only [map_inv] at h3
      rw [h3, ← Matrix.transpose_map]
      exact (UnitaryBaseChange.Lam_map Complex.ofRealHom _).symm
    change Matrix.kroneckerMap (· * ·) (UnitaryBaseChange.Lam (complexifiedBlockAction (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) (embeddingPointsGL a x.1)⁻¹ (embeddingPointsGL b x.2.1)⁻¹).transpose) (R fun τ => blockDiagonalGL a b (embeddingPointsGL a x.1 τ, embeddingPointsGL b x.2.1 τ)) =
      Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (adF e (x.1⁻¹, x.2.1⁻¹)).transpose)) (W (parabolicLeviSection x).1)
    rw [hWs, hc]
  · refine ⟨(LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2).comp (MonoidHom.inl _ _), e₁, P₁, hP₁, fun γ => ?_⟩
    change LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (embeddingPointsGL a γ, embeddingPointsGL b 1) = LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (embeddingPointsGL a γ, 1)
    rw [map_one]
  · refine ⟨(LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2).comp (MonoidHom.inr _ _), e₂, P₂, hP₂, fun γ => ?_⟩
    change LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (embeddingPointsGL a 1, embeddingPointsGL b γ) = LeviExteriorRep R (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (1, embeddingPointsGL b γ)
    rw [map_one]
end UnipotentRadicalAssembly
end AutomorphicCohomology
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace RationalSubgroupLattice
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def fq (N' : ℕ) : (κ → ℤ) →+ (κ → ℚ) where
  toFun z k := (z k : ℚ) / N'
  map_zero' := by ext; simp
  map_add' z z' := by ext k; simp [add_div]
def fr (N' : ℕ) : (κ → ℤ) →ₗ[ℤ] (κ → ℝ) where
  toFun z k := (z k : ℝ) / N'
  map_add' z z' := by ext k; simp [add_div]
  map_smul' c z := by ext k; simp [mul_div_assoc]
theorem lvLat : UnipotentRadicalStructureProof.BoundedSubgroupIsLattice := by
  intro κ _ _ L N N' hN hN' h1 h2
  have hNq : (N' : ℚ) ≠ 0 := by exact_mod_cast hN'
  have hNr : (N' : ℝ) ≠ 0 := by exact_mod_cast hN'
  let S : Submodule ℤ (κ → ℤ) := (L.comap (fq N')).toIntSubmodule
  have memS : ∀ z, z ∈ S ↔ fq N' z ∈ L := fun z => Iff.rfl
  obtain ⟨r, bs⟩ := Submodule.basisOfPid (Pi.basisFun ℤ κ) S
  have hc : Fintype.card κ = Fintype.card (Fin r) := by
    have u1 : Module.finrank ℤ S = Fintype.card (Fin r) := Module.finrank_eq_card_basis bs
    have u2 : Module.finrank ℤ S ≤ Fintype.card κ := by
      simpa using Submodule.finrank_le S
    let j : (κ → ℤ) →ₗ[ℤ] S :=
      { toFun := fun z => ⟨((N : ℤ) * N') • z, by
          rw [memS]
          convert h1 z using 1
          ext k
          simp only [fq, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]
          push_cast
          field_simp⟩
        map_add' := fun z z' => by ext1; simp [smul_add]
        map_smul' := fun c z => by
          apply Subtype.ext
          change ((N : ℤ) * N') • c • z = c • ((N : ℤ) * N') • z
          exact smul_comm _ _ _ }
    have ji : Function.Injective j := fun z z' h => by
      have h' := congrArg Subtype.val h
      have hz : ((N : ℤ) * N') ≠ 0 := by exact_mod_cast mul_ne_zero hN hN'
      exact smul_right_injective _ hz h'
    have u3 := LinearMap.finrank_le_finrank_of_injective ji
    have u4 : Module.finrank ℤ (κ → ℤ) = Fintype.card κ := by simp
    omega
  let bk : Module.Basis κ ℤ S := bs.reindex (Fintype.equivOfCardEq hc).symm
  let M : Matrix κ κ ℤ := fun i j => (bk i).1 j
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv
    have : ∑ i, v i • bk i = 0 := by
      apply Subtype.ext
      ext j
      have := congrFun hv0 j
      simpa [Matrix.vecMul, dotProduct, M] using this
    have li := Fintype.linearIndependent_iff.1 bk.linearIndependent v this
    exact funext li
  let MR : Matrix κ κ ℝ := (1 / (N' : ℝ)) • M.map (Int.castRingHom ℝ)
  have hu : IsUnit MR := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    refine mul_ne_zero (pow_ne_zero _ (by positivity)) ?_
    have : (M.map (Int.castRingHom ℝ)).det = Int.castRingHom ℝ M.det := (RingHom.map_det _ _).symm
    rw [this]
    simpa using hdet
  have li : LinearIndependent ℝ MR.row := Matrix.linearIndependent_rows_iff_isUnit.2 hu
  have sp : Submodule.span ℝ (Set.range MR.row) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank' (by simp)
  let b : Module.Basis κ ℝ (κ → ℝ) := Module.Basis.mk li sp.ge
  have hb : ∀ i, b i = fr N' (bk i).1 := fun i => by
    have : b i = MR.row i := Module.Basis.mk_apply li sp.ge i
    rw [this]
    ext k
    change (1 / (N' : ℝ)) * (((bk i).1 k : ℤ) : ℝ) = (((bk i).1 k : ℤ) : ℝ) / N'
    rw [one_div, div_eq_inv_mul]
  have hspan : Submodule.span ℤ (Set.range b) = S.map (fr N') := by
    have e1 : Set.range b = (fr N') '' (Set.range fun i => (bk i).1) := by
      rw [← Set.range_comp]
      congr 1
      funext i
      exact hb i
    have e2 : Submodule.span ℤ (Set.range fun i => (bk i).1) = S := by
      have := congrArg (Submodule.map S.subtype) bk.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
      exact this
    rw [e1, ← Submodule.map_span, e2]
  refine ⟨b, fun y => ?_⟩
  rw [hspan]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fq N' z, hz, ?_⟩
    ext k
    simp [fq, fr]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := h2 x hx
    have e : fq N' z = x := by
      ext k
      simp only [fq, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← hz]
      field_simp
    refine ⟨z, by rw [SetLike.mem_coe, memS, e]; exact hx, ?_⟩
    rw [← e]
    ext k
    simp [fq, fr]
end RationalSubgroupLattice
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
namespace UnipotentRadicalStructureProof
theorem unipotentTranslationsFiniteSupport_holds : UnipotentTranslationsFiniteSupport := UnipotentRadicalAssembly.unipotentTranslationsFiniteSupport_of RationalSubgroupLattice.lvLat UnipotentLevelBoundsProof.unipotentLevelBounds_holds FactorwiseAlgebraicity.algebraicInEachFactor_holds
end UnipotentRadicalStructureProof
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
theorem levi_holds : Levi :=
  LeviReduction.levi_of resAct_holds RationalParabolicEmbedding.lvProj RationalParabolicEmbedding.lvIota ParabolicCohomologyProof.lvCoh_holds (LeviSatakeFromLocal.leviSatakeAction_of_locSat LocalSatakeProof.locSat_holds)
    LeviImageOfLevel.leviLevelImage_holds UnipotentRadicalStructureProof.unipotentTranslationsFiniteSupport_holds
end AutomorphicCohomology
end
