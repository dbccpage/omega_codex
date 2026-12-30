import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Defs

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

variable (k n) in
abbrev RationalMirabolic : Subgroup (G k n) := global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n

theorem rationalMirabolic_le : RationalMirabolic k n ≤ global k n := fun _ h => h.1.1

theorem rationalMirabolic_subset : (RationalMirabolic k n : Set (G k n)) ⊆ real k n := fun _ h => h.1.2

variable (k) in
def Par (e : r + s = n) : Subgroup (G k n) where
  carrier := {a | ∃ h x g, a = block e h x g}
  one_mem' := ⟨1, 0, 1, (block_one e).symm⟩
  mul_mem' := by rintro _ _ ⟨h, x, g, rfl⟩ ⟨h', x', g', rfl⟩; exact ⟨_, _, _, block_mul ..⟩
  inv_mem' := by rintro _ ⟨h, x, g, rfl⟩; exact ⟨_, _, _, block_inv ..⟩

variable (k) in
def Stab (e : r + s = n) : Subgroup (G k n) := RationalMirabolic k n ⊓ Par k e

theorem stab_le (e : r + s = n) : Stab k e ≤ global k n := fun _ h => h.1.1.1

def move (γ : GL (Fin n) ℚ) (S : Submodule ℚ (Fin n → ℚ)) := S.comap γ.1.vecMulLinear

@[simp] theorem mem_move {γ : GL (Fin n) ℚ} {S x} : x ∈ move γ S ↔ x ᵥ* γ.1 ∈ S := Iff.rfl

@[simp] theorem move_one (S : Submodule ℚ (Fin n → ℚ)) : move 1 S = S := by ext; simp

theorem move_move (γ γ' : GL (Fin n) ℚ) (S) : move γ (move γ' S) = move (γ * γ') S := by ext; simp

theorem move_eq_iff {γ : GL (Fin n) ℚ} {S T} : move γ S = T ↔ S = move γ⁻¹ T := by
  constructor <;> rintro rfl <;> simp [move_move]

theorem finrank_move (γ : GL (Fin n) ℚ) (S) : finrank ℚ (move γ S) = finrank ℚ S :=
  ((LinearEquiv.ofBijective γ.1.vecMulLinear
    ⟨vecMul_injective_iff_isUnit.2 γ.isUnit, vecMul_surjective_iff_isUnit.2 γ.isUnit⟩).ofSubmodule' S).finrank_eq

theorem mem_firstSpan {x : Fin n → ℚ} : x ∈ firstSpan n r ↔ ∀ i : Fin n, r ≤ i → x i = 0 := by simp [firstSpan]

theorem finrank_firstSpan (h : r ≤ n) : finrank ℚ (firstSpan n r) = r := by
  have : firstSpan n r = Pi.spanSubset ℚ (Set.range (Fin.castLE h)) := by
    ext x; simp [mem_firstSpan, Pi.mem_spanSubset_iff]
  rw [this, Pi.dim_spanSubset, Set.ncard_range_of_injective (Fin.castLE_injective h), Nat.card_fin]

theorem lastVec_eq : lastVec ℚ (m + 1) = Pi.single (Fin.last m) 1 := by
  ext i; simp [lastVec, Pi.single_apply, Fin.ext_iff]

theorem rationalGL_apply (γ : GL (Fin n) ℚ) (i j) : rationalGL₂ k γ i j = principal k (γ i j) := by
  simp [rationalGL₂]

theorem rationalGL_mem_mirabolic_iff {γ : GL (Fin n) ℚ} : rationalGL₂ k γ ∈ MirabolicSubgroup₄ k n ↔ lastVec ℚ n ᵥ* γ.1 = lastVec ℚ n := by
  change (∀ i j : Fin n, i.1 + 1 = n → rationalGL₂ k γ i j = (1 : G k n) i j) ↔ _
  simp only [← (rationalGL₂ k).map_one, rationalGL_apply, (principal k).injective.eq_iff, Rat.cast_inj]
  rcases n with _ | n
  · simp [funext_iff]
  have (i : Fin (n + 1)) : i.1 + 1 = n + 1 ↔ i = Fin.last n := by simp [Fin.ext_iff]
  rw [forall_comm]
  simp only [this, forall_eq]
  simp [lastVec_eq, funext_iff, Matrix.one_eq_pi_single]

theorem rationalGL_mem_parabolic_iff (e : r + s = n) {γ : GL (Fin n) ℚ} : rationalGL₂ k γ ∈ Par k e ↔ move γ (firstSpan n r) = firstSpan n r := by
  have key (γ : GL (Fin n) ℚ) (H : rationalGL₂ k γ ∈ Par k e) : firstSpan n r ≤ move γ (firstSpan n r) := by
    obtain ⟨h, X, g, H⟩ := H
    have z (i j) : γ (split e (.inl i)) (split e (.inr j)) = 0 := by
      have := block_apply e h X g (.inl i) (.inr j)
      rw [← H, rationalGL_apply] at this
      simpa using this
    intro x hx
    rw [mem_move, mem_firstSpan, forall_split e]
    refine ⟨fun i hi => absurd hi (by simp), fun j _ => ?_⟩
    simp [vecMul, dotProduct, sum_split e, z, fun i => mem_firstSpan.1 hx (split e (.inr i)) (by simp)]
  refine ⟨fun H => le_antisymm (fun x hx => ?_) (key γ H), fun H => exists_block e fun i j => ?_⟩
  · simpa using key γ⁻¹ (by rw [map_inv]; exact inv_mem H) hx
  · have : Pi.single (split e (.inl i)) 1 ∈ move γ (firstSpan n r) := by
      rw [H, mem_firstSpan]
      exact fun l hl => Pi.single_eq_of_ne (by rintro rfl; exact absurd hl (by simp)) _
    have := mem_firstSpan.1 (mem_move.1 this) (split e (.inr j)) (by simp)
    rw [rationalGL_apply]
    simpa using this

variable (k) in
def padMat (y : Fin m → Fin r → ℚ) : Matrix (Fin (m + 1)) (Fin r) (Adele k) := .of (Fin.snoc (fun i j => principal k (y i j)) 0)

variable [IsImaginaryQuadratic k]

theorem mem_rationalMirabolic {g : G k n} : g ∈ RationalMirabolic k n ↔ ∃ γ, lastVec ℚ n ᵥ* γ.1 = lastVec ℚ n ∧ g = rationalGL₂ k γ := by
  constructor
  · intro h
    choose x hx using mem_global_real_iff.1 h.1
    have e : ((principal k).comp (algebraMap ℚ k)).mapMatrix (of x) = g.1 := Matrix.ext fun i j => by simpa using hx i j
    have : (of x).det ≠ 0 := fun h0 => (isUnits_det_units g).ne_zero (by rw [← e, ← RingHom.map_det, h0, map_zero])
    obtain rfl : rationalGL₂ k (GeneralLinearGroup.mkOfDetNeZero _ this) = g := Units.ext e
    exact ⟨_, rationalGL_mem_mirabolic_iff.1 h.2, rfl⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨mem_global_real_iff.2 fun i j => ⟨_, (rationalGL_apply γ i j).symm⟩, rationalGL_mem_mirabolic_iff.2 h⟩

variable (n r) in
def avoiding : Set (Submodule ℚ (Fin n → ℚ)) := {S | lastVec ℚ n ∉ S ∧ finrank ℚ S = r}

theorem isTransversal (e : r + (m + 1) = n) {γ : avoiding n r → GL (Fin n) ℚ} (last : ∀ S, lastVec ℚ n ᵥ* (γ S).1 = lastVec ℚ n)
    (hγ : ∀ S, move (γ S) S = firstSpan n r) : IsTransversal (Stab k e) (RationalMirabolic k n) fun S => rationalGL₂ k (γ S) := by
  have mem (S) : rationalGL₂ k (γ S) ∈ RationalMirabolic k n := mem_rationalMirabolic.2 ⟨_, last S, rfl⟩
  refine ⟨inf_le_left, mem, fun a ha => ?_⟩
  obtain ⟨a, h, rfl⟩ := mem_rationalMirabolic.1 ha
  have (S : avoiding n r) : rationalGL₂ k a * (rationalGL₂ k (γ S))⁻¹ ∈ Stab k e ↔ S.1 = move a⁻¹ (firstSpan n r) := by
    rw [Stab, Subgroup.mem_inf, and_iff_right (mul_mem ha (inv_mem (mem S))), ← map_inv, ← map_mul, rationalGL_mem_parabolic_iff,
      ← move_move, ← move_eq_iff.1 (hγ S), move_eq_iff]
  simp only [this]
  refine ⟨⟨move a⁻¹ (firstSpan n r), fun H => ?_, by rw [finrank_move, finrank_firstSpan (by omega)]⟩, rfl, fun S hS => Subtype.ext hS⟩
  rw [← h, ← mem_move, move_move, mul_inv_cancel, move_one] at H
  simpa [lastVec, add_assoc, e] using mem_firstSpan.1 H ⟨r + m, by omega⟩ (by simp)

variable (e : r + (m + 1) = n)

theorem block_mem_rationalMirabolic {h : G k r} {x} {g : G k (m + 1)} : block e h x g ∈ RationalMirabolic k n ↔ h ∈ global k r ⊓ real k r ∧
    g ∈ RationalMirabolic k (m + 1) ∧ ∃ y : Fin m → Fin r → ℚ, x = padMat k y := by
  have last (i : Fin (m + 1)) : i.1 + 1 = m + 1 ↔ i = Fin.last m := by simp [Fin.ext_iff]
  have : (∃ y : Fin m → Fin r → ℚ, x = padMat k y) ↔
      (∀ i j, ∃ a, principal k a = x i j) ∧ (∀ i j, x i j ∈ realAdeles k) ∧ ∀ (i : Fin (m + 1)) j, i.1 + 1 = m + 1 → x i j = 0 := by
    unfold padMat
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨Fin.lastCases (fun j => ⟨0, by simp⟩) fun i j => ⟨y i j, by simp⟩,
        Fin.lastCases (by simp) fun i j => by simpa using ratCast_mem_realAdeles (k := k) (y i j), fun i j hi => by simp [(last i).1 hi]⟩
    · rintro ⟨h1, h2, h3⟩
      choose a ha using h1
      choose y hy using fun i j => principal_mem_realAdeles_iff.1 (ha i j ▸ h2 i j)
      exact ⟨fun i => y i.castSucc, Matrix.ext (Fin.lastCases (fun j => by simpa using h3 _ j rfl) fun i j => by simp [← ha, hy])⟩
  simp only [this, Subgroup.mem_inf, block_mem_global, block_mem_real, block_mem_Mir e h x g m.succ_pos]
  tauto

theorem diag_mem {a b} (ha : a ∈ global k r ⊓ real k r) (hb : b ∈ RationalMirabolic k (m + 1)) : block e a 0 b ∈ RationalMirabolic k n :=
  (block_mem_rationalMirabolic e).2 ⟨ha, hb, 0, Matrix.ext (Fin.lastCases (by simp [padMat]) (by simp [padMat]))⟩

omit [IsImaginaryQuadratic k] in
theorem block_eq (a : G k r) (b : G k (m + 1)) (x : Matrix (Fin (m + 1)) (Fin r) (Adele k)) :
    block e a (b.1 * x) b = block e a 0 b * block e 1 x 1 := by simp [block_mul]

def stabElem (p : ↥(global k r ⊓ real k r) × RationalMirabolic k (m + 1) × (Fin m → Fin r → ℚ)) : Stab k e :=
  ⟨block e p.1.1 (p.2.1.1.1 * padMat k p.2.2) p.2.1.1, Subgroup.mem_inf.2 ⟨by
    rw [block_eq]
    exact (RationalMirabolic k n).mul_mem (diag_mem e p.1.2 p.2.1.2) ((block_mem_rationalMirabolic e).2 ⟨Subgroup.one_mem _, Subgroup.one_mem _, _, rfl⟩), _, _, _, rfl⟩⟩

theorem coe_stabElem (p : ↥(global k r ⊓ real k r) × RationalMirabolic k (m + 1) × (Fin m → Fin r → ℚ)) :
    (stabElem e p).1 = block e p.1.1 (p.2.1.1.1 * padMat k p.2.2) p.2.1.1 := rfl

theorem stabElem_injective : (stabElem (k := k) e).Injective := by
  rintro ⟨a, b, y⟩ ⟨a', b', y'⟩ H
  rw [Subtype.ext_iff, coe_stabElem, coe_stabElem, block_inj] at H
  obtain ⟨h1, h2, h3⟩ := H
  obtain rfl : a = a' := Subtype.ext h1
  obtain rfl : b = b' := Subtype.ext h3
  have := congrArg (fun x : Matrix (Fin (m + 1)) (Fin r) (Adele k) => b.1⁻¹.1 * x) h2
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
  obtain rfl : y = y' := funext₂ fun i j => by simpa [padMat, (principal k).injective.eq_iff] using congrFun₂ this i.castSucc j
  rfl

theorem stabElem_surjective : (stabElem (k := k) e).Surjective := by
  rintro ⟨γ, hγ⟩
  obtain ⟨H, a, x, b, rfl⟩ := Subgroup.mem_inf.1 hγ
  obtain ⟨ha, hb, -⟩ := (block_mem_rationalMirabolic e).1 H
  obtain ⟨x, rfl⟩ : ∃ x' : Matrix _ (Fin r) _, x = b.1 * x' := ⟨b⁻¹.1 * x, by rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]⟩
  rw [block_eq, Subgroup.mul_mem_cancel_left _ (diag_mem e ha hb)] at H
  obtain ⟨-, -, y, rfl⟩ := (block_mem_rationalMirabolic e).1 H
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, y), Subtype.ext (coe_stabElem e _)⟩

theorem tsum_stab (F : G k n → ℝ≥0∞) : ∑' γ : Stab k e, F γ = ∑' (a : ↥(global k r ⊓ real k r)) (b : RationalMirabolic k (m + 1))
    (y : Fin m → Fin r → ℚ), F (block e a.1 (b.1.1 * padMat k y) b.1) := by
  rw [← (stabElem_injective e).tsum_eq fun γ _ => stabElem_surjective e γ]
  simp only [ENNReal.tsum_prod', coe_stabElem]

end AutomorphicGLn.Family.GeometricSide₂.Cut
