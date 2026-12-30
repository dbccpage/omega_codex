import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.LatticeFiltration
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.RamificationBound
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CuspidalTypeStatements
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicCohomology.InterleavedLatticeChain

def FsGrp : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (n p k r₀ : ℕ), p.Prime → ‖(p : Fv F w)‖ < 1 → 0 < n →
  (∀ g, g ∈ PrincipalUnitFiltration w n (rr w n p k r₀) ↔ InP w n (rr w n p k r₀) (g.val - 1)) ∧
  IsOpen (PrincipalUnitFiltration w n (rr w n p k r₀) : Set (GLv (Fin (2 * n)) w)) ∧
  PrincipalUnitFiltration w n (rr w n p k r₀) ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) r₀ ∧
  (∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) 1, ∀ g ∈ PrincipalUnitFiltration w n (rr w n p k r₀), h * g * h⁻¹ ∈ PrincipalUnitFiltration w n (rr w n p k r₀)) ∧
  ∀ g ∈ PrincipalUnitFiltration w n (rr w n p k r₀), IsSiegelBlockTriangular w n g.val → ∃ m ∈ PrincipalUnitFiltration w n (rr w n p k r₀), ∃ u ∈ PrincipalUnitFiltration w n (rr w n p k r₀),
    IsSiegelBlockDiagonal w n m.val ∧ URs w n (u.val - 1) ∧ g = m * u
def FsRad : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (n p k r₀ : ℕ), p.Prime → ‖(p : Fv F w)‖ < 1 → 0 < n →
  (∀ x, x ∈ UpperBlockRadicalPower w n (rr w n p k r₀) ↔ InP w n (rr w n p k r₀) x ∧ URs w n x) ∧
  (∀ x ∈ UpperBlockRadicalPower w n (rr w n p k r₀), ∃ g : GLv (Fin (2 * n)) w, g.val = 1 + x) ∧
  (∀ c : Fv F w, ‖c‖ ≤ 1 → ∀ x ∈ UpperBlockRadicalPower w n (rr w n p k r₀), c • x ∈ UpperBlockRadicalPower w n (rr w n p k r₀)) ∧
  ∀ m ∈ PrincipalUnitFiltration w n (rr w n p k r₀), IsSiegelBlockDiagonal w n m.val → ∀ x ∈ UpperBlockRadicalPower w n (rr w n p k r₀),
    ∃ x' ∈ UpperBlockRadicalPower w n (rr w n p k r₀), m.val * x * (m⁻¹).val - x = p ^ k • x'
def FsChr : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (n p k r₀ : ℕ), p.Prime → ‖(p : Fv F w)‖ < 1 → 0 < n →
  (∃ lam : PrincipalUnitFiltration w n (rr w n p k r₀) →* Multiplicative (ZMod (p ^ k)),
    ∀ u, lam u = Multiplicative.ofAdd (typeCharacterExponent w n p k (UniformizerDepth w p k r₀) u.1)) ∧
  (∀ y : ZMod (p ^ k), ∃ u ∈ PrincipalUnitFiltration w n (rr w n p k r₀), URs w n (u.val - 1) ∧ typeCharacterExponent w n p k (UniformizerDepth w p k r₀) u = y) ∧
  ∃ r₁, ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) r₁, g ∈ PrincipalUnitFiltration w n (rr w n p k r₀) ∧ typeCharacterExponent w n p k (UniformizerDepth w p k r₀) g = 0
def FsCusp : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (n p k r₀ : ℕ), p.Prime → ‖(p : Fv F w)‖ < 1 → 0 < n →
  ∀ ψ : Multiplicative (ZMod (p ^ k)) →* ℂˣ, ψ ≠ 1 → ∀ (z : GLv (Fin (2 * n)) w) (c : Fin (2 * n)), (∃ b, c < b) →
    ∃ u ∈ PrincipalUnitFiltration w n (rr w n p k r₀), z⁻¹ * u * z ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin (2 * n) => if a ≤ c then (1 : ℤ) else 0) (Fv F w) ∧
      ψ (Multiplicative.ofAdd (typeCharacterExponent w n p k (UniformizerDepth w p k r₀) u)) ≠ 1

end AutomorphicCohomology.CuspidalTypeStatements
end
end
section
open NumberField Matrix WithZero
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.PrincipalCongruenceOpen
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalPowerMonotonicity
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}

variable (w n) in
def OneAddRadicalPower (r : ℤ) (hr : 1 ≤ r) : Subgroup (GLv (Fin (2 * n)) w) where
  carrier := {g | InP w n r (g.val - 1)}
  one_mem' := by simp only [Set.mem_ofPred_eq, Units.val_one, sub_self]; exact memLattice_zero r
  mul_mem' := fun {g h} hg hh => by
    simp only [Set.mem_ofPred_eq] at *
    have e : (g * h).val - 1 = (g.val - 1) + (h.val - 1) + (g.val - 1) * (h.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [e]; exact memLattice_add (memLattice_add hg hh) (memLattice_mono (by linarith) (memLattice_mul hg hh))
  inv_mem' := fun {g} hg => by
    simp only [Set.mem_ofPred_eq] at *
    exact memLattice_of_one_add_inv hr hg (by simp)

theorem mem_principalUnits_iff {r : ℤ} (hr : 1 ≤ r) (g : GLv (Fin (2 * n)) w) : g ∈ PrincipalUnitFiltration w n r ↔ InP w n r (g.val - 1) := by
  show g ∈ Subgroup.closure ((OneAddRadicalPower w n r hr : Set (GLv (Fin (2 * n)) w))) ↔ _
  rw [(OneAddRadicalPower w n r hr).closure_eq]; rfl

theorem succ_le_depth (p k r₀ : ℕ) : r₀ + 1 ≤ UniformizerDepth w p k r₀ := by unfold UniformizerDepth; omega

theorem one_le_filtrationLevel (p k r₀ : ℕ) : 1 ≤ rr w n p k r₀ := by
  unfold rr
  have : (0 : ℤ) ≤ 2 * n * (UniformizerDepth w p k r₀ : ℤ) := by positivity
  omega

theorem memLattice_of_valuation_le {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} {L : ℕ} {r : ℤ}
    (h : ∀ a b, Valued.v (x a b) ≤ exp (-(L : ℤ))) (hr : r + 2 * n - 1 ≤ 2 * n * (L : ℤ)) : InP w n r x :=
  fun a b m hm => by
    have hN : (0 : ℤ) < 2 * (n : ℤ) := by have := a.pos; omega
    have ha : (pos n a : ℤ) < 2 * n := by exact_mod_cast pos_lt a
    have hmL : m ≤ L := by
      by_contra hc
      have : 2 * (n : ℤ) * L ≤ 2 * n * (m - 1) := mul_le_mul_of_nonneg_left (by omega) hN.le
      have hb : (0 : ℤ) ≤ pos n b := by positivity
      linarith
    exact (h a b).trans (exp_le_exp.2 (by omega))

theorem valuation_le_of_memLattice {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} {L : ℕ} {r : ℤ} (hx : InP w n r x)
    (hr : 2 * n * (L : ℤ) ≤ r) (a b : Fin (2 * n)) : Valued.v (x a b) ≤ exp (-(L : ℤ)) := by
  refine hx a b L ?_
  have hb : (pos n b : ℤ) < 2 * n := by exact_mod_cast pos_lt b
  have ha : (0 : ℤ) ≤ pos n a := by positivity
  nlinarith

theorem mem_congruenceSubgroup_iff₃ (N m : ℕ) (g : GLv (Fin N) w) :
    g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ↔ g ∈ UnitaryTraceFormula.Kw w N ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m :=
  ((UnitaryTraceFormula.os0 F w N).2.2.2.2.2.1 m).2.2.1 g

theorem isOpen_congruenceSubgroup₅ (N m : ℕ) : IsOpen (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) := ((UnitaryTraceFormula.os0 F w N).2.2.2.2.2.1 m).1

end AutomorphicCohomology.PrincipalCongruenceOpen
end
end
section
open NumberField Matrix WithZero
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.RadicalGroupNormality
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalPowerMonotonicity AutomorphicCohomology.PrincipalCongruenceOpen
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}

theorem isOpen_principalUnits₂ (p k r₀ : ℕ) : IsOpen (PrincipalUnitFiltration w n (rr w n p k r₀) : Set (GLv (Fin (2 * n)) w)) := by
  refine Subgroup.isOpen_mono (H₁ := UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) (UniformizerDepth w p k r₀ + 1)) ?_ (isOpen_congruenceSubgroup₅ _ _)
  intro g hg
  rw [mem_principalUnits_iff (one_le_filtrationLevel p k r₀)]
  obtain ⟨-, h⟩ := (mem_congruenceSubgroup_iff₃ _ _ g).1 hg
  refine memLattice_of_valuation_le (L := UniformizerDepth w p k r₀ + 1) (fun a b => (v_le_iff _ _).2 (h a b)) (le_of_eq ?_)
  unfold rr; push_cast; ring

theorem integral_of_memLattice_sub_one {g : GLv (Fin (2 * n)) w} {r : ℤ} (hx : InP w n r (g.val - 1)) (hr : 0 ≤ r) :
    SymplecticTransfer.IsIntegralMatrix₃ w g.val := fun i j => by
  have h0 := valuation_le_of_memLattice (L := 0) hx (by simpa using hr) i j
  have h1 : ‖(g.val - 1) i j‖ ≤ 1 := by simpa using (v_le_iff _ 0).1 h0
  have e : g.val i j = (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) i j + (g.val - 1) i j := by simp
  rw [e]; refine SymplecticTransfer.norm_add_le_of_le_local ?_ h1
  rw [one_apply]; split_ifs <;> simp

theorem principalUnits_le_congruenceSubgroup (p k r₀ : ℕ) : PrincipalUnitFiltration w n (rr w n p k r₀) ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) r₀ := fun g hg => by
  have hr := one_le_filtrationLevel (w := w) (n := n) p k r₀
  have hg' := (mem_principalUnits_iff hr g).1 hg
  have hgi := (mem_principalUnits_iff hr g⁻¹).1 (inv_mem hg)
  have h0 : (0 : ℤ) ≤ rr w n p k r₀ := by omega
  refine (mem_congruenceSubgroup_iff₃ _ _ g).2 ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨integral_of_memLattice_sub_one hg' h0, integral_of_memLattice_sub_one hgi h0⟩, fun i j => ?_⟩
  have hv := valuation_le_of_memLattice (L := UniformizerDepth w p k r₀) hg' (by unfold rr; push_cast; linarith) i j
  exact ((v_le_iff _ _).1 hv).trans (pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le)
    (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le) (by have := succ_le_depth (w := w) p k r₀; omega))

theorem memLattice_one_add_mul_mul_one_add {r : ℤ} (hr : 0 ≤ r) {a b x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (ha : InP w n 1 a)
    (hb : InP w n 1 b) (hx : InP w n r x) : InP w n r ((1 + a) * x * (1 + b)) := by
  have e : (1 + a) * x * (1 + b) = x + a * x + x * b + a * x * b := by noncomm_ring
  rw [e]
  exact memLattice_add (memLattice_add (memLattice_add hx (memLattice_mono (by linarith) (memLattice_mul ha hx))) (memLattice_mono (by linarith) (memLattice_mul hx hb)))
    (memLattice_mono (by linarith) (memLattice_mul (memLattice_mul ha hx) hb))

theorem memLattice_of_mem_congruenceSubgroup_one {h : GLv (Fin (2 * n)) w} (hh : h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) 1) : InP w n 1 (h.val - 1) := by
  obtain ⟨-, h'⟩ := (mem_congruenceSubgroup_iff₃ _ _ h).1 hh
  exact memLattice_of_valuation_le (L := 1) (fun a b => (v_le_iff _ 1).2 (by simpa using h' a b)) (by push_cast; omega)

theorem conj_mem_principalUnits (p k r₀ : ℕ) : ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) 1, ∀ g ∈ PrincipalUnitFiltration w n (rr w n p k r₀),
    h * g * h⁻¹ ∈ PrincipalUnitFiltration w n (rr w n p k r₀) := by
  intro h hh g hg
  have hr := one_le_filtrationLevel (w := w) (n := n) p k r₀
  rw [mem_principalUnits_iff hr] at hg ⊢
  have hAB : h.val * (h⁻¹).val = 1 := h.mul_inv
  have e : (h * g * h⁻¹).val - 1 = (1 + (h.val - 1)) * (g.val - 1) * (1 + ((h⁻¹).val - 1)) := by
    rw [show (1 + (h.val - 1)) * (g.val - 1) * (1 + ((h⁻¹).val - 1)) = h.val * g.val * (h⁻¹).val - h.val * (h⁻¹).val by
      noncomm_ring, hAB, Units.val_mul, Units.val_mul]
  rw [e]; exact memLattice_one_add_mul_mul_one_add (by omega) (memLattice_of_mem_congruenceSubgroup_one hh) (memLattice_of_mem_congruenceSubgroup_one (inv_mem hh)) hg

end AutomorphicCohomology.RadicalGroupNormality
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.SiegelLeviUnipotent
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalPowerMonotonicity AutomorphicCohomology.PrincipalCongruenceOpen
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}

variable (n) in
def BlockDiagonalPart₃ (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w) :=
  Matrix.of fun a b => if (a.val < n ↔ b.val < n) then M a b else 0

theorem leviPart_mul {M N : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hM : IsSiegelBlockTriangular w n M) (hN : IsSiegelBlockTriangular w n N) :
    BlockDiagonalPart₃ n (M * N) = BlockDiagonalPart₃ n M * BlockDiagonalPart₃ n N := by
  refine Matrix.ext fun a b => ?_
  simp only [BlockDiagonalPart₃, of_apply, mul_apply]
  split_ifs with hab
  · refine Finset.sum_congr rfl fun c _ => ?_
    have e1 := hM a c
    have e2 := hN c b
    by_cases ha : a.val < n <;> by_cases hc : c.val < n <;> by_cases hb : b.val < n <;> simp [ha, hc, hb] at hab ⊢ <;>
      first | simp [e2 hb (by omega)] | simp [e1 hc (by omega)]
  · refine (Finset.sum_eq_zero fun c _ => ?_).symm
    by_cases ha : a.val < n <;> by_cases hc : c.val < n <;> by_cases hb : b.val < n <;> simp [ha, hc, hb] at hab ⊢

theorem leviPart_one : BlockDiagonalPart₃ n (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) = 1 := by
  refine Matrix.ext fun a b => ?_
  simp only [BlockDiagonalPart₃, of_apply, one_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

theorem isSiegelBlockDiagonal_leviPart (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) : IsSiegelBlockDiagonal w n (BlockDiagonalPart₃ n M) := fun a b h => by
  simp [BlockDiagonalPart₃, h]

theorem leviPart_sub_one (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) : BlockDiagonalPart₃ n M - 1 = BlockDiagonalPart₃ n (M - 1) := by
  rw [← leviPart_one (w := w) (n := n)]; refine Matrix.ext fun a b => ?_; simp only [BlockDiagonalPart₃, of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem memLattice_leviPart {r : ℤ} {M : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (h : InP w n r M) : InP w n r (BlockDiagonalPart₃ n M) :=
  memLattice_of_entries h fun a b => by simp only [BlockDiagonalPart₃, of_apply]; split_ifs <;> simp

theorem satakeParams_inv (g : GLv (Fin (2 * n)) w) (hg : IsSiegelBlockTriangular w n g.val) : IsSiegelBlockTriangular w n (g⁻¹).val := by
  let bf : Fin (2 * n) → ℕ := fun a => if a.val < n then 0 else 1
  have hT : BlockTriangular g.val bf := fun i j hij => by
    by_cases hi : i.val < n
    · simp [bf, hi] at hij
    · by_cases hj : j.val < n
      · exact hg i j hj (by omega)
      · simp [bf, hi, hj] at hij
  have := g.invertible
  have hT' := blockTriangular_inv_of_blockTriangular hT
  rw [← Matrix.coe_units_inv] at hT'
  intro a b hb ha
  exact hT' (by simp only [bf]; split_ifs <;> omega)

theorem upperRightBlock_leviPart_mul {N U : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hU : URs w n U) : URs w n (BlockDiagonalPart₃ n N * U) :=
  fun a b hab => by
    rw [mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c.val < n ∧ n ≤ b.val
    · have : ¬ (a.val < n ↔ c.val < n) := fun h => hab ⟨h.2 hc.1, hc.2⟩
      simp [BlockDiagonalPart₃, this]
    · simp [hU c b hc]

theorem upperRightBlock_sub_leviPart {M : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hM : IsSiegelBlockTriangular w n M) : URs w n (M - BlockDiagonalPart₃ n M) :=
  fun a b hab => by
    simp only [Matrix.sub_apply, BlockDiagonalPart₃, of_apply]
    split_ifs with h
    · simp
    · have := hM a b; by_cases ha : a.val < n <;> by_cases hb : b.val < n <;> simp_all

end AutomorphicCohomology.SiegelLeviUnipotent
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CuspidalTypeGroup
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalPowerMonotonicity AutomorphicCohomology.PrincipalCongruenceOpen AutomorphicCohomology.RadicalGroupNormality AutomorphicCohomology.SiegelLeviUnipotent

theorem fsGrp_holds : AutomorphicCohomology.CuspidalTypeStatements.FsGrp := by
  intro F _ _ w n p k r₀ hp hpn hn
  have hr := one_le_filtrationLevel (w := w) (n := n) p k r₀
  refine ⟨fun g => mem_principalUnits_iff hr g, isOpen_principalUnits₂ p k r₀, principalUnits_le_congruenceSubgroup p k r₀, conj_mem_principalUnits p k r₀, ?_⟩
  intro g hg hs
  have hgi := satakeParams_inv g hs
  have hLL : BlockDiagonalPart₃ n g.val * BlockDiagonalPart₃ n (g⁻¹).val = 1 := by rw [← leviPart_mul hs hgi, g.mul_inv, leviPart_one]
  have hLL' : BlockDiagonalPart₃ n (g⁻¹).val * BlockDiagonalPart₃ n g.val = 1 := by rw [← leviPart_mul hgi hs, g.inv_mul, leviPart_one]
  let m : GLv (Fin (2 * n)) w := ⟨BlockDiagonalPart₃ n g.val, BlockDiagonalPart₃ n (g⁻¹).val, hLL, hLL'⟩
  have hm : m ∈ PrincipalUnitFiltration w n (rr w n p k r₀) := (mem_principalUnits_iff hr m).2 (by
    show InP w n _ (BlockDiagonalPart₃ n g.val - 1)
    rw [leviPart_sub_one]; exact memLattice_leviPart ((mem_principalUnits_iff hr g).1 hg))
  refine ⟨m, hm, m⁻¹ * g, mul_mem (inv_mem hm) hg, isSiegelBlockDiagonal_leviPart _, ?_, (mul_inv_cancel_left m g).symm⟩
  have e : (m⁻¹ * g).val - 1 = BlockDiagonalPart₃ n (g⁻¹).val * (g.val - BlockDiagonalPart₃ n g.val) := by
    rw [mul_sub, hLL']; rfl
  rw [e]; exact upperRightBlock_leviPart_mul (upperRightBlock_sub_leviPart hs)

end AutomorphicCohomology.CuspidalTypeGroup

end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CuspidalTypeCharacter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalPowerMultiplication AutomorphicCohomology.RadicalCongruenceSubgroup AutomorphicCohomology.RadicalLinearFunctional AutomorphicCohomology.AffineCharacterAdditivity AutomorphicCohomology.AffineCharacterSurjectivity

theorem fsChr_holds : AutomorphicCohomology.CuspidalTypeStatements.FsChr := by
  intro F _ _ w n p k r₀ hp hp1 hn
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hD : 1 ≤ UniformizerDepth w p k r₀ := one_le_depth₂ w p k r₀
  have hb := zpow_neg_depth_le_norm_pow w k r₀ hp
  have hs := AutomorphicCohomology.ResidueRetraction.isAdditiveRetraction_retraction w p k hp hp1
  have memJ : ∀ g, g ∈ PrincipalUnitFiltration w n (rr w n p k r₀) ↔ InP w n (2 * n * UniformizerDepth w p k r₀ + 1) (g.val - 1) :=
    fun g => mem_principalUnits_iff_of_pos w hn (UniformizerDepth w p k r₀) hD
  have op_add₂ : ∀ g h, g ∈ PrincipalUnitFiltration w n (rr w n p k r₀) → h ∈ PrincipalUnitFiltration w n (rr w n p k r₀) →
      typeCharacterExponent w n p k (UniformizerDepth w p k r₀) (g * h) = typeCharacterExponent w n p k (UniformizerDepth w p k r₀) g + typeCharacterExponent w n p k (UniformizerDepth w p k r₀) h :=
    fun g h hg hh => lam_add w hn hs hp1 (UniformizerDepth w p k r₀) hb ((memJ g).1 hg) ((memJ h).1 hh)
  have l1 : typeCharacterExponent w n p k (UniformizerDepth w p k r₀) 1 = 0 := by
    unfold typeCharacterExponent; rw [Units.val_one, sub_self, phi_zero]
    exact hs.2.1 0 (by rw [norm_zero]; positivity)
  refine ⟨⟨MonoidHom.mk' (fun u => Multiplicative.ofAdd (typeCharacterExponent w n p k (UniformizerDepth w p k r₀) u.1)) fun a b => ?_,
    fun u => rfl⟩, fun y => ?_, 2 * UniformizerDepth w p k r₀ + 1, fun g hg => ?_⟩
  · show Multiplicative.ofAdd (typeCharacterExponent w n p k (UniformizerDepth w p k r₀) (a.1 * b.1)) = _
    rw [op_add₂ _ _ a.2 b.2, ofAdd_add]
  · obtain ⟨u, h1, h2, h3⟩ := onto w hn hs (UniformizerDepth w p k r₀) hD y
    exact ⟨u, (memJ u).2 h1, h2, h3⟩
  · let H : Subgroup (AutomorphicComparison.GLv (Fin (2 * n)) w) :=
      { carrier := {g | g ∈ PrincipalUnitFiltration w n (rr w n p k r₀) ∧ typeCharacterExponent w n p k (UniformizerDepth w p k r₀) g = 0}
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [op_add₂ _ _ ha.1 hb.1, ha.2, hb.2, add_zero]⟩
        one_mem' := ⟨one_mem _, l1⟩
        inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
          have := op_add₂ _ _ ha.1 (inv_mem ha.1)
          rw [mul_inv_cancel, l1, ha.2, zero_add] at this
          exact this.symm⟩ }
    have hle : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) (2 * UniformizerDepth w p k r₀ + 1) ≤ H := (Subgroup.closure_le _).2 fun x hx => by
      obtain ⟨-, hxc⟩ := hx
      obtain ⟨h1, h2⟩ := deep w hn hs (UniformizerDepth w p k r₀) hb hxc
      exact ⟨(memJ x).2 h1, h2⟩
    exact hle hg

end AutomorphicCohomology.CuspidalTypeCharacter

end
end
section
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PrincipalCongruenceIndex
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem exists_congruenceSubgroup_le_of_isOpen (H : Subgroup (GL (Fin N) (Fv E w))) (hH : IsOpen (H : Set (GL (Fin N) (Fv E w)))) :
    ∃ m, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ H := by
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := w) (ι := Fin N) (hH.mem_nhds H.one_mem)
  exact ⟨m, fun g hg => hm g (by rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hg; exact hg)⟩

theorem norm_p_le {p : ℕ} (hp : (p : 𝓞 E) ∈ w.asIdeal) : ‖(p : Fv E w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
  have h := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) (p : 𝓞 E)).2 hp
  rw [SymplecticTransfer.norm_lt_one_iff] at h
  simpa using h

theorem cong_pow {m : ℕ} {A : Matrix (Fin N) (Fin N) (Fv E w)} (h : SymplecticTransfer.Cong w m A) (n : ℕ) : SymplecticTransfer.Cong w m (A ^ n) := by
  induction n with
  | zero => simpa using SymplecticTransfer.Cong.one (v := w) (ι := Fin N) m
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem cong_succ_pow {p k : ℕ} (hp : (p : 𝓞 E) ∈ w.asIdeal) (hk : 1 ≤ k) {A : Matrix (Fin N) (Fin N) (Fv E w)}
    (h : SymplecticTransfer.Cong w k A) : SymplecticTransfer.Cong w (k + 1) (A ^ p) := by
  have hq := SymplecticTransfer.inv_residueCard_pos₂ w
  have hq1 := SymplecticTransfer.inv_residueCard_lt_one₂ w
  set S := ∑ i ∈ Finset.range p, A ^ i with hSd
  have e1 : A ^ p - 1 = S * (A - 1) := (geom_sum_mul A p).symm
  have e2 : S = ∑ i ∈ Finset.range p, (A ^ i - 1) + p • (1 : Matrix (Fin N) (Fin N) (Fv E w)) := by
    rw [Finset.sum_sub_distrib]; simp [hSd]
  have hS : ∀ a b, ‖S a b‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
    intro a b
    rw [e2, Matrix.add_apply, Matrix.sum_apply]
    refine SymplecticTransfer.norm_add_le_of_le_local (SymplecticTransfer.norm_sum_le_of_le_local _ _ hq.le fun i _ => ?_) ?_
    · exact ((cong_pow h i) a b).trans (by simpa using pow_le_pow_of_le_one hq.le hq1.le hk)
    · by_cases hab : a = b
      · simpa [hab] using norm_p_le hp
      · simpa [hab] using hq.le
  intro a b
  rw [e1, pow_succ']
  exact SymplecticTransfer.norm_mul_entry_le_nonarchimedean hq.le (pow_pos hq k).le hS h a b

theorem pow_mem {p k : ℕ} (hp : (p : 𝓞 E) ∈ w.asIdeal) (hk : 1 ≤ k) {g : GL (Fin N) (Fv E w)}
    (hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) k) (j : ℕ) : g ^ (p ^ j) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) (k + j) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos (by omega)] at ih ⊢
    rw [pow_succ, pow_mul, Units.val_pow_eq_pow_val, show k + (j + 1) = k + j + 1 by omega]
    rw [Units.val_pow_eq_pow_val] at ih
    exact cong_succ_pow hp (by omega) ih

theorem relIndex_pow {p : ℕ} (hpr : p.Prime) (hp : (p : 𝓞 E) ∈ w.asIdeal) (m : ℕ) (hm : 1 ≤ m) :
    ∃ e : ℕ, (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1) = p ^ e := by
  have := Fact.mk hpr
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]
  set G1 := SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) 1
  set M := (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m).subgroupOf G1
  have : CompactSpace G1 := isCompact_iff_compactSpace.1 (SymplecticTransfer.principalCongruenceSubgroupGL_compact 1)
  have : M.Normal := ⟨fun x hx y => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact SymplecticTransfer.principalCongruenceSubgroupGL_conj (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1 y.2) hx⟩
  have : Finite (G1 ⧸ M) := Subgroup.quotient_finite_of_isOpen M
    ((SymplecticTransfer.principalCongruenceSubgroupGL_open m).preimage continuous_subtype_val)
  have hP : IsPGroup p (G1 ⧸ M) := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      refine ⟨m - 1, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_pow]
      have := pow_mem hp le_rfl g.2 (m - 1)
      rwa [show 1 + (m - 1) = m by omega] at this
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hP
  exact ⟨e, he⟩
end PrincipalCongruenceIndex
end AutomorphicCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql Ol)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ValuationExtensionNorm
variable {E : Type} [Field E] [NumberField E]

theorem lt_iff {p : ℕ} [Fact p.Prime] {w : Pl E} (φ : Fv E w →+* Ql p) (hφ : ∀ x, Valued.v x ≤ 1 ↔ ‖φ x‖ ≤ 1)
    (y : Fv E w) : ‖y‖ < 1 ↔ ‖φ y‖ < 1 := by
  by_cases hy : y = 0
  · simp [hy]
  have h1 := hφ y⁻¹
  rw [← Valued.toNormedField.norm_le_one_iff, norm_inv, map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.2 hy),
    inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero φ).2 hy))] at h1
  rw [← not_le, ← not_le]
  exact not_congr h1

theorem mem_iff_norm (w : Pl E) (x : 𝓞 E) : x ∈ w.asIdeal ↔ ‖(algebraMap E (Fv E w) (x : E))‖ < 1 := by
  have hv := w.valuedAdicCompletion_eq_valuation (K := E) x
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hv
  rw [Valued.toNormedField.norm_lt_one_iff, ← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact (iff_of_eq (congrArg (· < 1) hv)).symm

theorem ex_ext [IsCMField E] (p : ℕ) [Fact p.Prime] (w : Pl E) (t : E →+* Ql p)
    (hOv : ∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖t (x : E)‖ < 1) : ∃ e : Fv E w →+* Ql p, Continuous e ∧
      (∀ x, e (algebraMap E (Fv E w) x) = t x) ∧ ∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1 := by
  obtain ⟨pl, ext, c1, c2, c3, -⟩ := (DefiniteUnitaryGroup.tEmb E).1 p
  have key : pl t = w := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext x
    rw [hOv x, mem_iff_norm, lt_iff (ext t) (c3 t), c2]
  subst key
  exact ⟨ext t, c1 t, c2 t, c3 t⟩

end AutomorphicCohomology.ValuationExtensionNorm
end
end
