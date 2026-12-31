import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FamiliesAwayFromEll
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.DualModulePairing
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
section

open Matrix

noncomputable section
namespace FramedDeformation.RealPlaceTangentBound

variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [CommRing K]

theorem sq_blocks (B C : Matrix n n K)
    (h : fromBlocks (0 : Matrix n n K) B C 0 * fromBlocks 0 B C 0 = 1) : B * C = 1 ∧ C * B = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at h
  obtain ⟨h1, -, -, h4⟩ := fromBlocks_inj.mp h
  exact ⟨h1, h4⟩

omit [DecidableEq n] in
theorem anti_blocks (B C X Y : Matrix n n K)
    (h : fromBlocks (0 : Matrix n n K) X Y 0 * fromBlocks 0 B C 0 +
      fromBlocks 0 B C 0 * fromBlocks 0 X Y 0 = 0) : X * C + B * Y = 0 := by
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at h
  exact (fromBlocks_inj.mp h).1

theorem mul_transpose_eq_one_of_orthogonal_antidiagonal (B C : Matrix n n K)
    (h : fromBlocks (0 : Matrix n n K) B C 0 * fromBlocks 0 1 1 0 * (fromBlocks 0 B C 0)ᵀ =
      fromBlocks 0 1 1 0) : B * Cᵀ = 1 := by
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_one, transpose_zero] at h
  exact (fromBlocks_inj.mp h).2.1

theorem mul_transpose_add_eq_zero_of_tangent_antidiagonal (B C X Y : Matrix n n K)
    (h : fromBlocks (0 : Matrix n n K) X Y 0 * fromBlocks 0 1 1 0 * (fromBlocks 0 B C 0)ᵀ +
      fromBlocks 0 B C 0 * fromBlocks 0 1 1 0 * (fromBlocks 0 X Y 0)ᵀ = 0) :
    X * Cᵀ + B * Yᵀ = 0 := by
  rw [fromBlocks_transpose, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_one,
    transpose_zero] at h
  exact (fromBlocks_inj.mp h).2.1

theorem y_zero (B C X Y : Matrix n n K) (hCB : C * B = 1) (h : X * C + B * Y = 0) (hX : X = 0) :
    Y = 0 := by
  subst hX
  rw [Matrix.zero_mul, zero_add] at h
  rw [← Matrix.one_mul Y, ← hCB, Matrix.mul_assoc, h, Matrix.mul_zero]

theorem x_symm (B C X Y : Matrix n n K) (hBC : B * C = 1) (hCB : C * B = 1)
    (h1 : X * C + B * Y = 0) (h3 : B * Cᵀ = 1) (h4 : X * Cᵀ + B * Yᵀ = 0) : Xᵀ = X := by
  have hC : Cᵀ = C := by
    rw [← Matrix.one_mul Cᵀ, ← hCB, Matrix.mul_assoc, h3, Matrix.mul_one]
  have hY : Y = -(C * X * C) := by
    have hBY : B * Y = -(X * C) := eq_neg_of_add_eq_zero_right h1
    rw [← Matrix.one_mul Y, ← hCB, Matrix.mul_assoc, hBY, Matrix.mul_neg, Matrix.mul_assoc]
  have hYt : Yᵀ = -(C * Xᵀ * C) := by
    rw [hY, transpose_neg, transpose_mul, transpose_mul, hC, Matrix.mul_assoc]
  rw [hYt, hC, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBC, Matrix.one_mul,
    ← sub_eq_add_neg, ← Matrix.sub_mul] at h4
  have h5 : X - Xᵀ = 0 := by
    rw [← Matrix.mul_one (X - Xᵀ), ← hCB, ← Matrix.mul_assoc, h4, Matrix.zero_mul]
  exact (sub_eq_zero.mp h5).symm

end FramedDeformation.RealPlaceTangentBound
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix

noncomputable section
namespace FramedDeformation.RealPlaceTangentBound

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem mem_two {c g : G} (hc : c * c = 1) (hg : g ∈ Subgroup.zpowers c) : g = 1 ∨ g = c := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have h2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two, hc]
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · left; rw [_root_.zpow_mul, h2, _root_.one_zpow]
  · right; rw [_root_.zpow_add_one, _root_.zpow_mul, h2, _root_.one_zpow, one_mul]

theorem coeMatrix_eq_mapMatrix (σ : G → FramedDeformation.BlockMatrix₃ m (OE E)) (g : G) :
    FramedDeformation.TangentBoundStatements₂.qm σ g = (OE E).subtype.mapMatrix (σ g) := rfl

theorem qm_toBlocks11 (σ : G → FramedDeformation.BlockMatrix₃ m (OE E)) (g : G) :
    (FramedDeformation.TangentBoundStatements₂.qm σ g).toBlocks₁₁ = ((σ g).toBlocks₁₁).map (OE E).subtype := rfl
theorem qm_toBlocks22 (σ : G → FramedDeformation.BlockMatrix₃ m (OE E)) (g : G) :
    (FramedDeformation.TangentBoundStatements₂.qm σ g).toBlocks₂₂ = ((σ g).toBlocks₂₂).map (OE E).subtype := rfl

theorem splitSymmetricForm_map_subtype : (FramedDeformation.SplitSymmetricForm m (OE E)).map (OE E).subtype = FramedDeformation.SplitSymmetricForm m (Ql l) := by
  simp [FramedDeformation.SplitSymmetricForm, Matrix.fromBlocks_map]

variable {pol : Prop} {L : Fld} {a : G → OE E} {σ : G → FramedDeformation.BlockMatrix₃ m (OE E)} {c : G}
  {z : G → FramedDeformation.BlockMatrix₃ m (Ql l)}

theorem z_one (hG : FramedDeformation.IsBlockInducedHom pol L (Subgroup.zpowers c) a σ)
    (hz : FramedDeformation.TangentBoundStatements₂.IsDerivativeCocycle pol L (Subgroup.zpowers c) (FramedDeformation.TangentBoundStatements₂.qm σ) z) : z 1 = 0 := by
  have h := hz.derivationMul 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [coeMatrix_eq_mapMatrix, hG.one, map_one, Matrix.mul_one, Matrix.one_mul, mul_one] at h
  simpa using h

theorem eq_S (hG : FramedDeformation.IsBlockInducedHom pol L (Subgroup.zpowers c) a σ) (hcL : c ∉ Gal L) :
    FramedDeformation.TangentBoundStatements₂.qm σ c = fromBlocks 0 (FramedDeformation.TangentBoundStatements₂.qm σ c).toBlocks₁₂ (FramedDeformation.TangentBoundStatements₂.qm σ c).toBlocks₂₁ 0 := by
  have h := (hG.od c (Subgroup.mem_zpowers c) hcL)
  have h11 : (FramedDeformation.TangentBoundStatements₂.qm σ c).toBlocks₁₁ = 0 := by rw [qm_toBlocks11, h.1]; simp
  have h22 : (FramedDeformation.TangentBoundStatements₂.qm σ c).toBlocks₂₂ = 0 := by rw [qm_toBlocks22, h.2]; simp
  have := fromBlocks_toBlocks (FramedDeformation.TangentBoundStatements₂.qm σ c)
  rw [h11, h22] at this
  exact this.symm

theorem eq_Z (hz : FramedDeformation.TangentBoundStatements₂.IsDerivativeCocycle pol L (Subgroup.zpowers c) (FramedDeformation.TangentBoundStatements₂.qm σ) z) (hcL : c ∉ Gal L) :
    z c = fromBlocks 0 (z c).toBlocks₁₂ (z c).toBlocks₂₁ 0 := by
  have h := (hz.od c (Subgroup.mem_zpowers c) hcL)
  have := fromBlocks_toBlocks (z c)
  rw [h.1, h.2] at this
  exact this.symm

theorem sq_S (hc : c * c = 1) (hG : FramedDeformation.IsBlockInducedHom pol L (Subgroup.zpowers c) a σ) :
    FramedDeformation.TangentBoundStatements₂.qm σ c * FramedDeformation.TangentBoundStatements₂.qm σ c = 1 := by
  have h := hG.hom c (Subgroup.mem_zpowers c) c (Subgroup.mem_zpowers c)
  rw [hc, hG.one] at h
  rw [coeMatrix_eq_mapMatrix, ← map_mul, ← h, map_one]

theorem anti_Z (hc : c * c = 1) (hG : FramedDeformation.IsBlockInducedHom pol L (Subgroup.zpowers c) a σ)
    (hz : FramedDeformation.TangentBoundStatements₂.IsDerivativeCocycle pol L (Subgroup.zpowers c) (FramedDeformation.TangentBoundStatements₂.qm σ) z) :
    z c * FramedDeformation.TangentBoundStatements₂.qm σ c + FramedDeformation.TangentBoundStatements₂.qm σ c * z c = 0 := by
  have h := hz.derivationMul c (Subgroup.mem_zpowers c) c (Subgroup.mem_zpowers c)
  rw [hc, z_one hG hz] at h
  exact h.symm

end FramedDeformation.RealPlaceTangentBound

end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix

noncomputable section
namespace FramedDeformation.RealPlaceTangentBound

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}
variable {pol : Prop} {L : Fld} {a : G → OE E} {σ : G → FramedDeformation.BlockMatrix₃ m (OE E)} {c : G}
  {z : G → FramedDeformation.BlockMatrix₃ m (Ql l)}

theorem z_zero (hc : c * c = 1) (hcL : c ∉ Gal L) (hG : FramedDeformation.IsBlockInducedHom pol L (Subgroup.zpowers c) a σ)
    (hz : FramedDeformation.TangentBoundStatements₂.IsDerivativeCocycle pol L (Subgroup.zpowers c) (FramedDeformation.TangentBoundStatements₂.qm σ) z) (hX : (z c).toBlocks₁₂ = 0) :
    z = 0 := by
  funext g
  by_cases hg : g ∈ Subgroup.zpowers c
  · rcases mem_two hc hg with h | h
    · rw [h]; exact z_one hG hz
    · rw [h]
      have hS := sq_S hc hG
      have hA := anti_Z hc hG hz
      rw [eq_S hG hcL] at hS hA
      rw [eq_Z hz hcL] at hA
      obtain ⟨-, hCB⟩ := sq_blocks _ _ hS
      have h1 := anti_blocks _ _ _ _ hA
      have hY := y_zero _ _ _ _ hCB h1 hX
      rw [eq_Z hz hcL, hX, hY, fromBlocks_zero]
      rfl
  · exact hz.off g hg

theorem orth_S (hp : pol) (hac : a c = 1) (hG : FramedDeformation.IsBlockInducedHom pol L (Subgroup.zpowers c) a σ) :
    FramedDeformation.TangentBoundStatements₂.qm σ c * FramedDeformation.SplitSymmetricForm m (Ql l) * (FramedDeformation.TangentBoundStatements₂.qm σ c)ᵀ = FramedDeformation.SplitSymmetricForm m (Ql l) := by
  have h := hG.orth hp c (Subgroup.mem_zpowers c)
  rw [hac, one_smul] at h
  have h' := congrArg (OE E).subtype.mapMatrix h
  simp only [map_mul, RingHom.mapMatrix_apply, splitSymmetricForm_map_subtype] at h'
  exact h'

theorem x_symm_of (hp : pol) (hac : a c = 1) (hc : c * c = 1) (hcL : c ∉ Gal L)
    (hG : FramedDeformation.IsBlockInducedHom pol L (Subgroup.zpowers c) a σ)
    (hz : FramedDeformation.TangentBoundStatements₂.IsDerivativeCocycle pol L (Subgroup.zpowers c) (FramedDeformation.TangentBoundStatements₂.qm σ) z) :
    ((z c).toBlocks₁₂)ᵀ = (z c).toBlocks₁₂ := by
  have hS := sq_S hc hG
  have hA := anti_Z hc hG hz
  have hO := orth_S hp hac hG
  have hZ := hz.orth hp c (Subgroup.mem_zpowers c)
  rw [eq_S hG hcL] at hS hA hO hZ
  rw [eq_Z hz hcL] at hA hZ
  rw [show FramedDeformation.SplitSymmetricForm m (Ql l) = fromBlocks 0 1 1 0 from rfl] at hO hZ
  obtain ⟨hBC, hCB⟩ := sq_blocks _ _ hS
  exact x_symm _ _ _ _ hBC hCB (anti_blocks _ _ _ _ hA) (mul_transpose_eq_one_of_orthogonal_antidiagonal _ _ hO) (mul_transpose_add_eq_zero_of_tangent_antidiagonal _ _ _ _ hZ)

end FramedDeformation.RealPlaceTangentBound
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix

noncomputable section
namespace FramedDeformation.RealPlaceTangentBound

def blk {l : ℕ} [Fact l.Prime] {m : ℕ} (c : G) :
    (G → FramedDeformation.BlockMatrix₃ m (Ql l)) →ₗ[Ql l] Matrix (Fin m) (Fin m) (Ql l) where
  toFun z := (z c).toBlocks₁₂
  map_add' x y := by ext i j; simp [Matrix.toBlocks₁₂]
  map_smul' r x := by ext i j; simp [Matrix.toBlocks₁₂]

def upp {K : Type} [CommRing K] {m : ℕ} : Matrix (Fin m) (Fin m) K →ₗ[K] (Sym2 (Fin m) → K) where
  toFun X s := Sym2.lift ⟨fun i j => X (min i j) (max i j), fun i j => by dsimp only; rw [min_comm, max_comm]⟩ s
  map_add' X Y := by
    funext s
    refine Sym2.ind (fun i j => ?_) s
    simp
  map_smul' r X := by
    funext s
    refine Sym2.ind (fun i j => ?_) s
    simp

theorem eq_zero_of_symm_of_upper_eq_zero {K : Type} [CommRing K] {m : ℕ} (X : Matrix (Fin m) (Fin m) K) (hX : Xᵀ = X)
    (h : upp X = 0) : X = 0 := by
  ext i j
  have h1 := congrFun h s(i, j)
  simp only [upp, LinearMap.coe_mk, AddHom.coe_mk, Sym2.lift_mk, Pi.zero_apply] at h1
  rcases le_total i j with hij | hij
  · rwa [min_eq_left hij, max_eq_right hij] at h1
  · rw [min_eq_right hij, max_eq_left hij] at h1
    have h2 := congrFun (congrFun hX j) i
    rw [transpose_apply] at h2
    rw [h2, h1]; rfl

end FramedDeformation.RealPlaceTangentBound

namespace FramedDeformation.TangentBoundStatements₂

theorem locReal_holds : FramedDeformation.TangentBoundStatements₂.LocReal := by
  intro l _ E m pol L a σ c S hc hcL hG hac hS
  let Φ := (FramedDeformation.RealPlaceTangentBound.blk (l := l) (m := m) c).comp S.subtype
  have key : ∀ x : S, Φ x = 0 → x = 0 := by
    intro x hx
    exact Subtype.ext (FramedDeformation.RealPlaceTangentBound.z_zero hc hcL hG (hS x x.2) hx)
  by_cases hp : pol
  · let Ψ := (FramedDeformation.RealPlaceTangentBound.upp (K := Ql l) (m := m)).comp Φ
    have inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      refine key x (FramedDeformation.RealPlaceTangentBound.eq_zero_of_symm_of_upper_eq_zero _ ?_ hx)
      exact FramedDeformation.RealPlaceTangentBound.x_symm_of hp (hac hp) hc hcL hG (hS x x.2)
    have : FiniteDimensional (Ql l) S := Module.Finite.of_injective Ψ inj
    refine ⟨this, ?_⟩
    have hle := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
      Nat.add_sub_cancel, Nat.mul_comm] at hle
    simpa [FramedDeformation.omR, hp] using hle
  · have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr key
    have : FiniteDimensional (Ql l) S := Module.Finite.of_injective Φ inj
    refine ⟨this, ?_⟩
    have hle := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, Nat.mul_one] at hle
    simpa [FramedDeformation.omR, hp, sq] using hle

end FramedDeformation.TangentBoundStatements₂

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.LocalCocycleStatements

structure IsNearTrivialOnInertia (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (ρ : G → Matrix ι ι (Ql l)) : Prop where
  hom : IsHom (AutomorphyLiftingStatement.loc F P) ρ
  one : ρ 1 = 1
  int : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, ‖ρ g i j‖ ≤ 1
  cont : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ AutomorphyLiftingStatement.loc F P, g ∈ Gal N → ∀ i j,
    ‖(ρ g - 1) i j‖ ≤ ε
  ine : ∀ g ∈ Ine P ⊓ Gal F, ∀ i j, ‖(ρ g - 1) i j‖ ≤ r

structure IsLocalDerivativeCocycle (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ w : G → Matrix ι ι (Ql l)) : Prop where
  localDerivationMul : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ h ∈ AutomorphyLiftingStatement.loc F P, w (g * h) = w g * ρ h + ρ g * w h
  cont : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ AutomorphyLiftingStatement.loc F P, g ∈ Gal N → ∀ i j,
    ‖w g i j‖ ≤ ε

def qn (F : Fld) (P : Ideal Zb) : ℕ := Nat.card (𝓞 F ⧸ P.under (𝓞 F))

def linearisedTameRelation {K : Type} [Field K] {m : ℕ} (Φ T : Matrix (Fin m) (Fin m) K) (q : ℕ) :
    (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) →ₗ[K] Matrix (Fin m) (Fin m) K where
  toFun x := x.1 * T - T ^ q * x.1 + Φ * x.2 - (∑ i ∈ Finset.range q, T ^ i * x.2 * T ^ (q - 1 - i)) * Φ
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add, Finset.sum_add_distrib]; abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum,
      RingHom.id_apply, smul_sub, smul_add]

def LoDisc : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E →
  ∃ r : ℝ, r < 1 ∧ ∀ x ∈ E, ‖x‖ < 1 → ‖x‖ ≤ r
def LoLam : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (x : OE E),
  (x ∈ maximalIdealExtension E (OE E) → ‖(x : Ql l)‖ < 1) ∧ ‖(x : Ql l)‖ ≤ 1
def LoUnit : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Ql l)),
  (∀ i j, ‖M i j‖ ≤ 1) → (∀ i j, ‖(M - 1) i j‖ < 1) → IsUnit M
def LoFrob : Prop := ∀ (l : ℕ) (F : Fld) (P : Ideal Zb) (φ τ : G), P.IsMaximal → IsFrob F P φ →
  TameGen l F P τ → φ ∈ AutomorphyLiftingStatement.loc F P ∧ τ ∈ AutomorphyLiftingStatement.loc F P
def LoGen : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (φ τ : G) (ι : Type) [Fintype ι]
  [DecidableEq ι] (r : ℝ) (f f' : G → Matrix ι ι (Ql l)), FiniteDimensional ℚ F → P.IsMaximal →
  (l : Zb) ∉ P → IsFrob F P φ → TameGen l F P τ → r < 1 → IsNearTrivialOnInertia l F P r f → IsNearTrivialOnInertia l F P r f' →
  f φ = f' φ → f τ = f' τ → ∀ g ∈ AutomorphyLiftingStatement.loc F P, f g = f' g
def LoRel : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (φ τ : G) (ι : Type) [Fintype ι]
  [DecidableEq ι] (r : ℝ) (f : G → Matrix ι ι (Ql l)), FiniteDimensional ℚ F → P.IsMaximal →
  (l : Zb) ∉ P → IsFrob F P φ → TameGen l F P τ → r < 1 → IsNearTrivialOnInertia l F P r f →
  f φ * f τ = f τ ^ qn F P * f φ
def LocalCocycleBounded : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (ι : Type) [Fintype ι]
  [DecidableEq ι] (ρ w : G → Matrix ι ι (Ql l)), FiniteDimensional ℚ F →
  (∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, ‖ρ g i j‖ ≤ 1) → IsLocalDerivativeCocycle l F P ρ w →
  ∃ C : ℝ, ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, ‖w g i j‖ ≤ C
def LoEps : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (φ : G), FiniteDimensional ℚ F →
  P.IsMaximal → (l : Zb) ∉ P → IsFrob F P φ →
  IsHom (AutomorphyLiftingStatement.loc F P) (eps l) ∧ eps l 1 = 1 ∧ (∀ g, ‖eps l g‖ ≤ 1) ∧
  (∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, ‖eps l g - 1‖ ≤ ε) ∧
  (∀ g ∈ Ine P, eps l g = 1) ∧ eps l φ = (qn F P : Ql l) ∧ ¬ l ∣ qn F P
def LoPow : Prop := ∀ (l : ℕ) [Fact l.Prime] (m q : ℕ) (r : ℝ) (T Z : Matrix (Fin m) (Fin m) (Ql l)),
  r < 1 → (∀ i j, ‖T i j‖ ≤ 1) → (∀ i j, ‖(T - 1) i j‖ ≤ r) → ¬ l ∣ q →
  Z * T ^ q = T ^ q * Z → Z * T = T * Z
def LoLin : Prop := ∀ (K : Type) [Field K] (m q : ℕ) (Φ T : Matrix (Fin m) (Fin m) K), IsUnit Φ → IsUnit T →
  Φ * T = T ^ q * Φ → (∀ Z, Z * T ^ q = T ^ q * Z → Z * T = T * Z) →
  (∀ W, W * T = T * W → W * Φ = (q : K) • (Φ * W) → W = 0) →
  Module.finrank K (LinearMap.ker (linearisedTameRelation Φ T q)) ≤ m ^ 2
def CocycleZeroOfGenerators : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (φ τ : G) (m : ℕ) (r : ℝ)
  (ρ w : G → Matrix (Fin m) (Fin m) (Ql l)), FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∉ P →
  IsFrob F P φ → TameGen l F P τ → r < 1 → IsNearTrivialOnInertia l F P r ρ → IsLocalDerivativeCocycle l F P ρ w → w φ = 0 → w τ = 0 →
  ∀ g ∈ AutomorphyLiftingStatement.loc F P, w g = 0
def CocycleSolvesLinearisedRelation : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (φ τ : G) (m : ℕ) (r : ℝ)
  (ρ w : G → Matrix (Fin m) (Fin m) (Ql l)), FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∉ P →
  IsFrob F P φ → TameGen l F P τ → r < 1 → IsNearTrivialOnInertia l F P r ρ → IsLocalDerivativeCocycle l F P ρ w →
  linearisedTameRelation (ρ φ) (ρ τ) (qn F P) (w φ, w τ) = 0
def LoTw : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (φ τ : G) (m : ℕ) (r : ℝ)
  (ρ : G → Matrix (Fin m) (Fin m) (Ql l)) (W : Matrix (Fin m) (Fin m) (Ql l)), FiniteDimensional ℚ F →
  P.IsMaximal → (l : Zb) ∉ P → IsFrob F P φ → TameGen l F P τ → r < 1 → IsNearTrivialOnInertia l F P r ρ →
  W * ρ φ = (qn F P : Ql l) • (ρ φ * W) → W * ρ τ = ρ τ * W →
  ∀ g ∈ AutomorphyLiftingStatement.loc F P, W * ρ g = eps l g • (ρ g * W)
def LoBlk : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (m : ℕ) (r : ℝ)
  (ρ : G → Matrix (Fin m) (Fin m) (Ql l)) (S : Submodule (Ql l) (G → Matrix (Fin m) (Fin m) (Ql l))),
  FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∉ P → r < 1 → IsNearTrivialOnInertia l F P r ρ →
  (∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, ‖(ρ g - 1) i j‖ ≤ r) → GenM (AutomorphyLiftingStatement.loc F P) ρ →
  (∀ w ∈ S, IsLocalDerivativeCocycle l F P ρ w ∧ ∀ g, g ∉ AutomorphyLiftingStatement.loc F P → w g = 0) →
  FiniteDimensional (Ql l) S ∧ Module.finrank (Ql l) S ≤ m ^ 2

end FramedDeformation.LocalCocycleStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.LocalTangentBlockBound
open FramedDeformation.LocalCocycleStatements

theorem diag_eq {m : ℕ} {α : Type} [Zero α] (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) α)
    (h1 : M.toBlocks₁₂ = 0) (h2 : M.toBlocks₂₁ = 0) :
    M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [h1, h2]

theorem blk_mul {m : ℕ} {α : Type} [CommRing α] (M N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) α)
    (h1 : M.toBlocks₁₂ = 0) (h2 : M.toBlocks₂₁ = 0) (h3 : N.toBlocks₁₂ = 0) (h4 : N.toBlocks₂₁ = 0) :
    (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ ∧ (M * N).toBlocks₂₂ = M.toBlocks₂₂ * N.toBlocks₂₂ := by
  rw [diag_eq M h1 h2, diag_eq N h3 h4, Matrix.fromBlocks_multiply]
  simp

theorem sq_le_card_of_polarisation (m : ℕ) (pol : Prop) : (pol → m ^ 2 ≤ Nat.card (Omg m pol)) ∧
    (¬ pol → 2 * m ^ 2 ≤ Nat.card (Omg m pol)) := by
  constructor
  · intro hp
    have hi : Function.Injective (fun x : Fin m × Fin m => (⟨(true, x.1, x.2), fun _ => rfl⟩ : Omg m pol)) := by
      intro x y h
      simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    have := Nat.card_le_card_of_injective _ hi
    simpa [Nat.card_prod, sq] using this
  · intro hp
    have hi : Function.Injective (fun x : Bool × Fin m × Fin m => (⟨x, fun h => absurd h hp⟩ : Omg m pol)) := by
      intro x y h
      simpa using h
    have := Nat.card_le_card_of_injective _ hi
    simpa [Nat.card_prod, sq, mul_assoc] using this


def pj {l : ℕ} [Fact l.Prime] {m : ℕ} (e : Fin m → Fin m ⊕ Fin m) :
    (G → BlockMatrix₃ m (Ql l)) →ₗ[Ql l] (G → Matrix (Fin m) (Fin m) (Ql l)) where
  toFun z g := (z g).submatrix e e
  map_add' _ _ := by funext g; ext i j; rfl
  map_smul' _ _ := by funext g; ext i j; rfl

theorem blk_fin (hLam : LoLam) (hDisc : LoDisc) (hUnit : LoUnit) (hBlk : LoBlk) {l : ℕ} [Fact l.Prime]
    {E : Cf l} {m : ℕ} {pol : Prop} {F L : Fld} {a : G → OE E} {r₀ σ : G → BlockMatrix₃ m (OE E)} {P : Ideal Zb}
    {S : Submodule (Ql l) (G → BlockMatrix₃ m (Ql l))} (e : Fin m → Fin m ⊕ Fin m) (he : Function.Injective e)
    (hmul : ∀ (α : Type) [CommRing α] (M N : BlockMatrix₃ m α), M.toBlocks₁₂ = 0 → M.toBlocks₂₁ = 0 →
      N.toBlocks₁₂ = 0 → N.toBlocks₂₁ = 0 → (M * N).submatrix e e = M.submatrix e e * N.submatrix e e)
    (hE : FiniteDimensional ℚ_[l] E) (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hlP : (l : Zb) ∉ P)
    (hHL : AutomorphyLiftingStatement.loc F P ≤ Gal L) (hLft : IsIntegralLift pol L a r₀ (AutomorphyLiftingStatement.loc F P) σ)
    (hOne : OneMod (AutomorphyLiftingStatement.loc F P) (maximalIdealExtension E (OE E)) σ)
    (hG : GenM (AutomorphyLiftingStatement.loc F P) fun g => ((σ g).submatrix e e).map ((↑) : OE E → Ql l))
    (hS : ∀ z ∈ S, TangentBoundStatements₂.IsDerivativeCocycle pol L (AutomorphyLiftingStatement.loc F P) (TangentBoundStatements₂.qm σ) z) :
    FiniteDimensional (Ql l) (S.map (pj e)) ∧ Module.finrank (Ql l) (S.map (pj e)) ≤ m ^ 2 ∧
      ∀ g ∈ AutomorphyLiftingStatement.loc F P, IsUnit (((σ g).submatrix e e).map ((↑) : OE E → Ql l)) := by
  obtain ⟨r, hr1, hr⟩ := hDisc l E hE
  have small : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ s t, ‖(((σ g - 1) s t : OE E) : Ql l)‖ ≤ r := fun g hg s t =>
    hr _ (Subring.mem_inf.1 ((σ g - 1) s t).2).1 ((hLam l E _).1 (hOne g hg s t))
  have hIne : ∀ g ∈ Ine P ⊓ Gal F, g ∈ AutomorphyLiftingStatement.loc F P := by
    intro g hg
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
    exact Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P h1, h2⟩
  have ev : ∀ g ∈ AutomorphyLiftingStatement.loc F P, (σ g).toBlocks₁₂ = 0 ∧ (σ g).toBlocks₂₁ = 0 := fun g hg =>
    hLft.gh.ev g hg (hHL hg)
  set ρ : G → Matrix (Fin m) (Fin m) (Ql l) := fun g => ((σ g).submatrix e e).map ((↑) : OE E → Ql l)
    with hρ
  have ent : ∀ g i j, (ρ g - 1) i j = (((σ g - 1) (e i) (e j) : OE E) : Ql l) := by
    intro g i j
    by_cases h : i = j
    · subst h; simp [ρ]
    · simp [ρ, Matrix.one_apply, h, he.ne h]
  have tm : IsNearTrivialOnInertia l F P r ρ := by
    refine ⟨fun g hg h hh => ?_, ?_, fun g _ i j => (hLam l E _).2, fun ε hε => ?_,
      fun g hg i j => by rw [ent]; exact small g (hIne g hg) _ _⟩
    · simp only [ρ]
      rw [hLft.gh.hom g hg h hh, hmul _ _ _ (ev g hg).1 (ev g hg).2 (ev h hh).1 (ev h hh).2]
      exact Matrix.map_mul (f := (OE E).subtype)
    · simp only [ρ, hLft.gh.one]
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply, h, he.ne h]
    · obtain ⟨N, hN, hc⟩ := hLft.cont ε hε
      exact ⟨N, hN, fun g hg hgN i j => by rw [ent]; exact hc g hg hgN _ _⟩
  have qz : ∀ g ∈ AutomorphyLiftingStatement.loc F P, (TangentBoundStatements₂.qm σ g).toBlocks₁₂ = 0 ∧ (TangentBoundStatements₂.qm σ g).toBlocks₂₁ = 0 :=
    fun g hg => ⟨by
      rw [show (TangentBoundStatements₂.qm σ g).toBlocks₁₂ = (σ g).toBlocks₁₂.map ((↑) : OE E → Ql l) from rfl,
        (ev g hg).1, Matrix.map_zero _ rfl], by
      rw [show (TangentBoundStatements₂.qm σ g).toBlocks₂₁ = (σ g).toBlocks₂₁.map ((↑) : OE E → Ql l) from rfl,
        (ev g hg).2, Matrix.map_zero _ rfl]⟩
  have hc : ∀ w ∈ S.map (pj e), IsLocalDerivativeCocycle l F P ρ w ∧ ∀ g, g ∉ AutomorphyLiftingStatement.loc F P → w g = 0 := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hw
    have Z := hS z hz
    refine ⟨⟨fun g hg h hh => ?_, fun ε hε => ?_⟩, fun g hg => ?_⟩
    · show (z (g * h)).submatrix e e = (z g).submatrix e e * ρ h + ρ g * (z h).submatrix e e
      have zg := Z.ev g hg (hHL hg)
      have zh := Z.ev h hh (hHL hh)
      rw [Z.derivationMul g hg h hh]
      calc (z g * TangentBoundStatements₂.qm σ h + TangentBoundStatements₂.qm σ g * z h).submatrix e e
          = (z g * TangentBoundStatements₂.qm σ h).submatrix e e + (TangentBoundStatements₂.qm σ g * z h).submatrix e e := rfl
        _ = _ := by
          rw [hmul _ _ _ zg.1 zg.2 (qz h hh).1 (qz h hh).2, hmul _ _ _ (qz g hg).1 (qz g hg).2 zh.1 zh.2]
          rfl
    · obtain ⟨N, hN, hc⟩ := Z.cont ε hε
      exact ⟨N, hN, fun g hg hgN i j => hc g hg hgN _ _⟩
    · show (z g).submatrix e e = 0
      rw [Z.off g hg]
      rfl
  have h := hBlk l F P m r ρ (S.map (pj e)) hF hP hlP hr1 tm
    (fun g hg i j => by rw [ent]; exact small g hg _ _) hG hc
  exact ⟨h.1, h.2, fun g hg => hUnit l _ (ρ g) (fun i j => (hLam l E _).2)
    (fun i j => by rw [ent]; exact (small g hg _ _).trans_lt hr1)⟩

theorem off_zero {l : ℕ} [Fact l.Prime] {m : ℕ} {pol : Prop} {L : Fld} {H : Subgroup G}
    {σ z : G → BlockMatrix₃ m (Ql l)} (hHL : H ≤ Gal L) (Z : TangentBoundStatements₂.IsDerivativeCocycle pol L H σ z)
    (h1 : ∀ g ∈ H, (z g).toBlocks₁₁ = 0) (h2 : ∀ g ∈ H, (z g).toBlocks₂₂ = 0) : z = 0 := by
  funext g
  by_cases hg : g ∈ H
  · have zg := Z.ev g hg (hHL hg)
    rw [diag_eq (z g) zg.1 zg.2, h1 g hg, h2 g hg, Matrix.fromBlocks_zero]
    rfl
  · exact Z.off g hg

theorem locOff_of (hLam : LoLam) (hDisc : LoDisc) (hUnit : LoUnit) (hBlk : LoBlk) : TangentBoundStatements₂.LocOff := by
  intro l _ E m pol F L a r₀ σ P S hE hF hP hlP hHL hLft hOne hGB hS
  obtain ⟨fd1, d1, u1⟩ := blk_fin hLam hDisc hUnit hBlk (S := S) Sum.inl Sum.inl_injective
    (fun _ _ M N h1 h2 h3 h4 => (blk_mul M N h1 h2 h3 h4).1) hE hF hP hlP hHL hLft hOne hGB.1 hS
  let f1 : S →ₗ[Ql l] S.map (pj Sum.inl) :=
    ((pj Sum.inl).domRestrict S).codRestrict _ (fun z => Submodule.mem_map_of_mem z.2)
  by_cases hp : pol
  · have inj : Function.Injective f1 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨z, hz⟩ hk
      have hk' : pj Sum.inl z = 0 := congrArg Subtype.val hk
      have Z := hS z hz
      have h1 : ∀ g ∈ AutomorphyLiftingStatement.loc F P, (z g).toBlocks₁₁ = 0 := fun g _ => congrFun hk' g
      refine Subtype.ext (off_zero hHL Z h1 fun g hg => ?_)
      have zg := Z.ev g hg (hHL hg)
      have sg : (TangentBoundStatements₂.qm σ g).toBlocks₁₂ = 0 ∧ (TangentBoundStatements₂.qm σ g).toBlocks₂₁ = 0 := by
        obtain ⟨e1, e2⟩ := hLft.gh.ev g hg (hHL hg)
        exact ⟨by rw [show (TangentBoundStatements₂.qm σ g).toBlocks₁₂ = (σ g).toBlocks₁₂.map ((↑) : OE E → Ql l) from rfl,
          e1, Matrix.map_zero _ rfl], by rw [show (TangentBoundStatements₂.qm σ g).toBlocks₂₁ =
          (σ g).toBlocks₂₁.map ((↑) : OE E → Ql l) from rfl, e2, Matrix.map_zero _ rfl]⟩
      have ho := congrArg Matrix.toBlocks₂₁ (Z.orth hp g hg)
      rw [diag_eq (z g) zg.1 zg.2, diag_eq (TangentBoundStatements₂.qm σ g) sg.1 sg.2, h1 g hg] at ho
      have t0 : Matrix.toBlocks₂₁ (0 : BlockMatrix₃ m (Ql l)) = 0 := rfl
      simp [SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, t0] at ho
      have hu : IsUnit ((TangentBoundStatements₂.qm σ g).toBlocks₁₁)ᵀ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
        exact u1 g hg
      exact hu.mul_left_eq_zero.1 ho
    exact ⟨Module.Finite.of_injective f1 inj,
      (LinearMap.finrank_le_finrank_of_injective inj).trans (d1.trans ((sq_le_card_of_polarisation m pol).1 hp))⟩
  · obtain ⟨fd2, d2, -⟩ := blk_fin hLam hDisc hUnit hBlk (S := S) Sum.inr Sum.inr_injective
      (fun _ _ M N h1 h2 h3 h4 => (blk_mul M N h1 h2 h3 h4).2) hE hF hP hlP hHL hLft hOne (hGB.2 hp) hS
    let f2 : S →ₗ[Ql l] S.map (pj Sum.inr) :=
      ((pj Sum.inr).domRestrict S).codRestrict _ (fun z => Submodule.mem_map_of_mem z.2)
    have inj : Function.Injective (f1.prod f2) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨z, hz⟩ hk
      have hk1 : pj Sum.inl z = 0 := congrArg (fun x => (Prod.fst x).1) hk
      have hk2 : pj Sum.inr z = 0 := congrArg (fun x => (Prod.snd x).1) hk
      exact Subtype.ext (off_zero hHL (hS z hz) (fun g _ => congrFun hk1 g) fun g _ => congrFun hk2 g)
    refine ⟨Module.Finite.of_injective _ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans ?_⟩
    rw [Module.finrank_prod]
    have := (sq_le_card_of_polarisation m pol).2 hp
    omega

end FramedDeformation.LocalTangentBlockBound
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.LocalCocycleBlocks
open FramedDeformation.LocalCocycleStatements

theorem loBlk_of (hCZ : CocycleZeroOfGenerators) (hCR : CocycleSolvesLinearisedRelation) (hTw : LoTw) (hLin : LoLin) (hPow : LoPow) (hEps : LoEps)
    (hFrob : LoFrob) (hRel : LoRel) (hUnit : LoUnit) : LoBlk := by
  intro l _ F P m r ρ S hF hP hlP hr1 tm hr hG hS
  haveI := hF
  haveI := hP
  have : NumberField F := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob F P
  obtain ⟨τ, hτ⟩ := FramedDeformation.tameEx_holds l F P (Fact.out) hF hP hlP
  obtain ⟨hφH, hτH⟩ := hFrob l F P φ τ hP hφ hτ
  have he := hEps l F P φ hF hP hlP hφ
  have unit : ∀ g ∈ AutomorphyLiftingStatement.loc F P, IsUnit (ρ g) := fun g hg =>
    hUnit l (Fin m) (ρ g) (tm.int g hg) (fun i j => (hr g hg i j).trans_lt hr1)
  have hW : ∀ W, W * ρ τ = ρ τ * W → W * ρ φ = (qn F P : Ql l) • (ρ φ * W) → W = 0 := fun W h1 h2 =>
    hG W (hTw l F P φ τ m r ρ W hF hP hlP hφ hτ hr1 tm h2 h1)
  have hpw : ∀ Z, Z * ρ τ ^ qn F P = ρ τ ^ qn F P * Z → Z * ρ τ = ρ τ * Z := fun Z hZ =>
    hPow l m (qn F P) r (ρ τ) Z hr1 (tm.int τ hτH) (hr τ hτH) he.2.2.2.2.2.2 hZ
  have hk := hLin (Ql l) m (qn F P) (ρ φ) (ρ τ) (unit φ hφH) (unit τ hτH)
    (hRel l F P φ τ (Fin m) r ρ hF hP hlP hφ hτ hr1 tm) hpw hW
  let Ψ : (G → Matrix (Fin m) (Fin m) (Ql l)) →ₗ[Ql l] (Matrix (Fin m) (Fin m) (Ql l) × Matrix (Fin m) (Fin m) (Ql l)) :=
    (LinearMap.proj φ).prod (LinearMap.proj τ)
  let f : S →ₗ[Ql l] LinearMap.ker (linearisedTameRelation (ρ φ) (ρ τ) (qn F P)) :=
    (Ψ.domRestrict S).codRestrict _ (fun z => LinearMap.mem_ker.2
      (hCR l F P φ τ m r ρ z hF hP hlP hφ hτ hr1 tm (hS z z.2).1))
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨z, hz⟩ hk0
    have h0 : (z φ, z τ) = (0, 0) := congrArg Subtype.val hk0
    simp only [Prod.mk.injEq] at h0
    have hz0 := hCZ l F P φ τ m r ρ z hF hP hlP hφ hτ hr1 tm (hS z hz).1 h0.1 h0.2
    refine Subtype.ext (funext fun g => ?_)
    by_cases hg : g ∈ AutomorphyLiftingStatement.loc F P
    · exact hz0 g hg
    · exact (hS z hz).2 g hg
  exact ⟨Module.Finite.of_injective f inj, (LinearMap.finrank_le_finrank_of_injective inj).trans hk⟩

end FramedDeformation.LocalCocycleBlocks
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.BlockPowerSmallScalar
open FramedDeformation.LocalCocycleStatements

theorem small_scalar (l : ℕ) [Fact l.Prime] (C : ℝ) :
    ∃ c : Ql l, c ≠ 0 ∧ ‖c‖ ≤ 1 ∧ ‖c‖ * C ≤ 1 / 2 := by
  have hl : ‖(l : Ql l)‖ = (l : ℝ)⁻¹ := by
    rw [show (l : Ql l) = ((l : ℚ_[l]) : Ql l) by simp, PadicAlgCl.norm_extends, Padic.norm_p]
  have l1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have x0 : 0 < ‖(l : Ql l)‖ := by rw [hl]; positivity
  have x1 : ‖(l : Ql l)‖ < 1 := by rw [hl]; exact inv_lt_one_of_one_lt₀ l1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * (|C| + 1)) by positivity) x1
  refine ⟨(l : Ql l) ^ n, pow_ne_zero _ (norm_pos_iff.1 x0), ?_, ?_⟩
  · rw [norm_pow]; exact pow_le_one₀ x0.le x1.le
  · rw [norm_pow]
    have h0 : 0 ≤ ‖(l : Ql l)‖ ^ n := by positivity
    have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
    calc ‖(l : Ql l)‖ ^ n * C ≤ ‖(l : Ql l)‖ ^ n * (|C| + 1) := mul_le_mul_of_nonneg_left hC h0
      _ ≤ 1 / (2 * (|C| + 1)) * (|C| + 1) := by
          apply mul_le_mul_of_nonneg_right hn.le; positivity
      _ = 1 / 2 := by field_simp

theorem fromBlocks_sub_one {ι α : Type} [Fintype ι] [DecidableEq ι] [Ring α] (A B C D : Matrix ι ι α) :
    Matrix.fromBlocks A B C D - 1 = Matrix.fromBlocks (A - 1) B C (D - 1) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem norm_fromBlocks_apply_le {l : ℕ} [Fact l.Prime] {ι : Type} (A B C D : Matrix ι ι (Ql l)) (ε : ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ ε) (hB : ∀ i j, ‖B i j‖ ≤ ε) (hC : ∀ i j, ‖C i j‖ ≤ ε)
    (hD : ∀ i j, ‖D i j‖ ≤ ε) : ∀ s t, ‖Matrix.fromBlocks A B C D s t‖ ≤ ε := by
  rintro (i | i) (j | j)
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

theorem fromBlocks_upperTriangular_pow {ι α : Type} [Fintype ι] [DecidableEq ι] [Ring α] (A B : Matrix ι ι α) (n : ℕ) :
    Matrix.fromBlocks A B 0 A ^ n =
      Matrix.fromBlocks (A ^ n) (∑ i ∈ Finset.range n, A ^ i * B * A ^ (n - 1 - i)) 0 (A ^ n) := by
  induction n with
  | zero => simp [Matrix.fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp only [mul_zero, add_zero, zero_mul, zero_add, ← pow_succ, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
    congr 1
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have : n - 1 - i + 1 = n - i := by have := Finset.mem_range.1 hi; omega
    rw [mul_assoc, ← pow_succ, this]

theorem gal_sup {N₁ N₂ : Fld} (h₁ : FiniteDimensional ℚ N₁) (h₂ : FiniteDimensional ℚ N₂) :
    FiniteDimensional ℚ (N₁ ⊔ N₂ : Fld) ∧ ∀ g ∈ Gal (N₁ ⊔ N₂), g ∈ Gal N₁ ∧ g ∈ Gal N₂ := by
  refine ⟨IntermediateField.finiteDimensional_sup N₁ N₂, fun g hg => ?_⟩
  rw [Gal, IntermediateField.fixingSubgroup_sup] at hg
  exact Subgroup.mem_inf.1 hg

end FramedDeformation.BlockPowerSmallScalar
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.CocycleLinearisedRelation
open FramedDeformation.LocalCocycleStatements FramedDeformation.BlockPowerSmallScalar

variable {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {m : ℕ}

def tri (ρ w : G → Matrix (Fin m) (Fin m) (Ql l)) (g : G) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (Ql l) :=
  Matrix.fromBlocks (ρ g) (w g) 0 (ρ g)

theorem mem_decomposition_of_mem_inertia₄ {g : G} (hg : g ∈ Ine P ⊓ Gal F) : g ∈ AutomorphyLiftingStatement.loc F P := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  exact Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P h1, h2⟩

theorem w_one {ρ w : G → Matrix (Fin m) (Fin m) (Ql l)} (hw : IsLocalDerivativeCocycle l F P ρ w) (h1 : ρ 1 = 1) :
    w 1 = 0 := by
  have := hw.localDerivationMul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, h1, mul_one, one_mul] at this
  simpa using this

theorem isNearTrivialOnInertia_tri {r : ℝ} {ρ w : G → Matrix (Fin m) (Fin m) (Ql l)} (tm : IsNearTrivialOnInertia l F P r ρ)
    (hw : IsLocalDerivativeCocycle l F P ρ w) (hb : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, ‖w g i j‖ ≤ 1 / 2) :
    IsNearTrivialOnInertia l F P (max r (1 / 2)) (tri ρ w) := by
  refine ⟨fun g hg h hh => ?_, ?_, fun g hg => ?_, fun ε hε => ?_, fun g hg => ?_⟩
  · simp only [tri]
    rw [Matrix.fromBlocks_multiply, tm.hom g hg h hh, hw.localDerivationMul g hg h hh]
    simp [add_comm]
  · simp [tri, tm.one, w_one hw tm.one, Matrix.fromBlocks_one]
  · exact norm_fromBlocks_apply_le _ _ _ _ 1 (tm.int g hg) (fun i j => (hb g hg i j).trans (by norm_num))
      (fun i j => by simp) (tm.int g hg)
  · obtain ⟨N1, f1, c1⟩ := tm.cont ε hε
    obtain ⟨N2, f2, c2⟩ := hw.cont ε hε
    obtain ⟨fs, hs⟩ := gal_sup f1 f2
    refine ⟨N1 ⊔ N2, fs, fun g hg hgN => ?_⟩
    have h12 := hs g hgN
    simp only [tri]
    rw [fromBlocks_sub_one]
    exact norm_fromBlocks_apply_le _ _ _ _ ε (c1 g hg h12.1) (c2 g hg h12.2) (fun i j => by simpa using hε.le)
      (c1 g hg h12.1)
  · have hH := mem_decomposition_of_mem_inertia₄ hg
    simp only [tri]
    rw [fromBlocks_sub_one]
    exact norm_fromBlocks_apply_le _ _ _ _ _ (fun i j => (tm.ine g hg i j).trans (le_max_left _ _))
      (fun i j => (hb g hH i j).trans (le_max_right _ _))
      (fun i j => by simp)
      (fun i j => (tm.ine g hg i j).trans (le_max_left _ _))

theorem isLocalDerivativeCocycle_smul {ρ w : G → Matrix (Fin m) (Fin m) (Ql l)} (hw : IsLocalDerivativeCocycle l F P ρ w) {c : Ql l}
    (hc : ‖c‖ ≤ 1) : IsLocalDerivativeCocycle l F P ρ (fun g => c • w g) := by
  refine ⟨fun g hg h hh => ?_, fun ε hε => ?_⟩
  · show c • w (g * h) = c • w g * ρ h + ρ g * (c • w h)
    rw [hw.localDerivationMul g hg h hh, smul_add, Matrix.smul_mul, Matrix.mul_smul]
  · obtain ⟨N, hN, h⟩ := hw.cont ε hε
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h g hg hgN i j)

theorem isLocalDerivativeCocycle_zero {r : ℝ} {ρ : G → Matrix (Fin m) (Fin m) (Ql l)} (tm : IsNearTrivialOnInertia l F P r ρ) :
    IsLocalDerivativeCocycle l F P ρ 0 := by
  refine ⟨fun g _ h _ => by simp, fun ε hε => ?_⟩
  obtain ⟨N, hN, -⟩ := tm.cont ε hε
  exact ⟨N, hN, fun _ _ _ _ _ => by simpa using hε.le⟩

theorem scaled (hBnd : LocalCocycleBounded) {ρ w : G → Matrix (Fin m) (Fin m) (Ql l)} (hF : FiniteDimensional ℚ F)
    {r : ℝ} (tm : IsNearTrivialOnInertia l F P r ρ) (hw : IsLocalDerivativeCocycle l F P ρ w) : ∃ c : Ql l, c ≠ 0 ∧
      IsLocalDerivativeCocycle l F P ρ (fun g => c • w g) ∧ ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, ‖(c • w g) i j‖ ≤ 1 / 2 := by
  obtain ⟨C, hC⟩ := hBnd l F P (Fin m) ρ w hF tm.int hw
  obtain ⟨c, c0, c1, c2⟩ := small_scalar l C
  refine ⟨c, c0, isLocalDerivativeCocycle_smul hw c1, fun g hg i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hC g hg i j) (norm_nonneg c)).trans c2

theorem cocycleZeroOfGenerators_of (hGen : LoGen) (hBnd : LocalCocycleBounded) : CocycleZeroOfGenerators := by
  intro l _ F P φ τ m r ρ w hF hP hlP hφ hτ hr1 tm hw hwφ hwτ g hg
  obtain ⟨c, c0, hcw, hb⟩ := scaled hBnd hF tm hw
  have hb0 : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, ‖(0 : G → Matrix (Fin m) (Fin m) (Ql l)) g i j‖ ≤ 1 / 2 :=
    fun _ _ _ _ => by norm_num
  have heq := hGen l F P φ τ (Fin m ⊕ Fin m) (max r (1 / 2)) (tri ρ fun g => c • w g) (tri ρ 0) hF hP
    hlP hφ hτ (max_lt hr1 (by norm_num)) (isNearTrivialOnInertia_tri tm hcw hb) (isNearTrivialOnInertia_tri tm (isLocalDerivativeCocycle_zero tm) hb0)
    (by simp [tri, hwφ]) (by simp [tri, hwτ]) g hg
  have h12 := congrArg Matrix.toBlocks₁₂ heq
  simp only [tri, Matrix.toBlocks_fromBlocks₁₂, Pi.zero_apply] at h12
  exact (smul_eq_zero.1 h12).resolve_left c0

theorem rel_key {R : Type} [Ring R] (X Y T T' D Φ : R) (h : Φ * Y + X * T = T' * X + D * Φ) :
    X * T - T' * X + Φ * Y - D * Φ = 0 := by
  rw [show X * T - T' * X + Φ * Y - D * Φ = (Φ * Y + X * T) - (T' * X + D * Φ) by abel, h, sub_self]

theorem cocycleSolvesLinearisedRelation_of (hRel : LoRel) (hBnd : LocalCocycleBounded) : CocycleSolvesLinearisedRelation := by
  intro l _ F P φ τ m r ρ w hF hP hlP hφ hτ hr1 tm hw
  obtain ⟨c, c0, hcw, hb⟩ := scaled hBnd hF tm hw
  have h := hRel l F P φ τ (Fin m ⊕ Fin m) (max r (1 / 2)) (tri ρ fun g => c • w g) hF hP hlP hφ hτ
    (max_lt hr1 (by norm_num)) (isNearTrivialOnInertia_tri tm hcw hb)
  have h12 := congrArg Matrix.toBlocks₁₂ h
  simp only [tri, fromBlocks_upperTriangular_pow, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂, mul_zero, zero_mul,
    add_zero, zero_add] at h12
  have h0 : linearisedTameRelation (ρ φ) (ρ τ) (qn F P) (c • w φ, c • w τ) = 0 := by
    simp only [linearisedTameRelation, LinearMap.coe_mk, AddHom.coe_mk]
    exact rel_key _ _ _ _ _ _ h12
  rw [← Prod.smul_mk, map_smul] at h0
  exact (smul_eq_zero.1 h0).resolve_left c0

end FramedDeformation.CocycleLinearisedRelation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.LocalTriangularTwist
open FramedDeformation.LocalCocycleStatements FramedDeformation.BlockPowerSmallScalar

variable {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {m : ℕ}

theorem mem_decomposition_of_mem_inertia_inf {g : G} (hg : g ∈ Ine P ⊓ Gal F) : g ∈ AutomorphyLiftingStatement.loc F P := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  exact Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P h1, h2⟩

theorem mul_bd (X Y : Matrix (Fin m) (Fin m) (Ql l)) {a b : ℝ} (ha : 0 ≤ a)
    (hX : ∀ i j, ‖X i j‖ ≤ a) (hY : ∀ i j, ‖Y i j‖ ≤ b) (i j : Fin m) : ‖(X * Y) i j‖ ≤ m * (a * b) := by
  rw [Matrix.mul_apply]
  calc ‖∑ k, X i k * Y k j‖ ≤ ∑ k, ‖X i k * Y k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, a * b := Finset.sum_le_sum fun k _ =>
        (norm_mul_le _ _).trans (mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha)
    _ = m * (a * b) := by simp

theorem isNearTrivialOnInertia_fromBlocks {r : ℝ} {α β u : G → Matrix (Fin m) (Fin m) (Ql l)} (tα : IsNearTrivialOnInertia l F P r α)
    (tβ : IsNearTrivialOnInertia l F P r β) (hc : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ h ∈ AutomorphyLiftingStatement.loc F P, u (g * h) = u g * β h + α g * u h)
    (hcont : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ AutomorphyLiftingStatement.loc F P, g ∈ Gal N → ∀ i j,
      ‖u g i j‖ ≤ ε) (hb : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, ‖u g i j‖ ≤ 1 / 2) :
    IsNearTrivialOnInertia l F P (max r (1 / 2)) (fun g => Matrix.fromBlocks (α g) (u g) 0 (β g)) := by
  have u1 : u 1 = 0 := by
    have := hc 1 (one_mem _) 1 (one_mem _)
    rw [mul_one, tα.one, tβ.one, mul_one, one_mul] at this
    simpa using this
  refine ⟨fun g hg h hh => ?_, ?_, fun g hg => ?_, fun ε hε => ?_, fun g hg => ?_⟩
  · show Matrix.fromBlocks (α (g * h)) (u (g * h)) 0 (β (g * h)) =
      Matrix.fromBlocks (α g) (u g) 0 (β g) * Matrix.fromBlocks (α h) (u h) 0 (β h)
    rw [Matrix.fromBlocks_multiply, tα.hom g hg h hh, tβ.hom g hg h hh, hc g hg h hh]
    simp [add_comm]
  · simp [tα.one, tβ.one, u1, Matrix.fromBlocks_one]
  · exact norm_fromBlocks_apply_le _ _ _ _ 1 (tα.int g hg) (fun i j => (hb g hg i j).trans (by norm_num))
      (fun i j => by simp) (tβ.int g hg)
  · obtain ⟨N1, f1, c1⟩ := tα.cont ε hε
    obtain ⟨N2, f2, c2⟩ := hcont ε hε
    obtain ⟨N3, f3, c3⟩ := tβ.cont ε hε
    obtain ⟨fs, hs⟩ := gal_sup f1 f2
    obtain ⟨fs', hs'⟩ := gal_sup fs f3
    refine ⟨N1 ⊔ N2 ⊔ N3, fs', fun g hg hgN => ?_⟩
    have h3 := hs' g hgN
    have h12 := hs g h3.1
    rw [fromBlocks_sub_one]
    exact norm_fromBlocks_apply_le _ _ _ _ ε (c1 g hg h12.1) (c2 g hg h12.2) (fun i j => by simpa using hε.le)
      (c3 g hg h3.2)
  · have hH := mem_decomposition_of_mem_inertia_inf hg
    rw [fromBlocks_sub_one]
    exact norm_fromBlocks_apply_le _ _ _ _ _ (fun i j => (tα.ine g hg i j).trans (le_max_left _ _))
      (fun i j => (hb g hH i j).trans (le_max_right _ _)) (fun i j => by simp)
      (fun i j => (tβ.ine g hg i j).trans (le_max_left _ _))

theorem loTw_of (hGen : LoGen) (hEps : LoEps) : LoTw := by
  intro l _ F P φ τ m r ρ W hF hP hlP hφ hτ hr1 tm hWφ hWτ
  obtain ⟨hEh, hE1, hEn, hEc, hEi, hEφ, -⟩ := hEps l F P φ hF hP hlP hφ
  set e := eps l with he
  set C : ℝ := ∑ i, ∑ j, ‖W i j‖ with hCdef
  have hC : ∀ i j, ‖W i j‖ ≤ C := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖W i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖W i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have C0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨c, c0, -, c2⟩ := small_scalar l ((2 * m + 1) * C)
  set δ := ‖c‖ * C with hδ
  have δ0 : 0 ≤ δ := mul_nonneg (norm_nonneg _) C0
  have δm : (2 * m + 1) * δ ≤ 1 / 2 := by
    calc (2 * m + 1) * δ = ‖c‖ * ((2 * m + 1) * C) := by rw [hδ]; ring
      _ ≤ 1 / 2 := c2
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have δ1 : δ ≤ 1 := by nlinarith
  set W' := c • W with hW'd
  have hW' : ∀ i j, ‖W' i j‖ ≤ δ := fun i j => by
    rw [hW'd, Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC i j) (norm_nonneg c)
  set α : G → Matrix (Fin m) (Fin m) (Ql l) := fun g => e g • ρ g with hα
  set u : G → Matrix (Fin m) (Fin m) (Ql l) := fun g => W' * ρ g - e g • (ρ g * W') with hu
  have one_bd : ∀ i j, ‖(1 : Matrix (Fin m) (Fin m) (Ql l)) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have tα : IsNearTrivialOnInertia l F P r α := by
    refine ⟨fun g hg h hh => ?_, ?_, fun g hg i j => ?_, fun ε hε => ?_, fun g hg i j => ?_⟩
    · simp only [hα]
      rw [hEh g hg h hh, tm.hom g hg h hh, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · simp only [hα]
      rw [hE1, tm.one, one_smul]
    · simp only [hα]
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_one₀ (hEn g) (norm_nonneg _) (tm.int g hg i j)
    · obtain ⟨N1, f1, c1'⟩ := tm.cont (ε / 2) (by positivity)
      obtain ⟨N2, f2, c2'⟩ := hEc (ε / 2) (by positivity)
      obtain ⟨fs, hs⟩ := gal_sup f1 f2
      refine ⟨N1 ⊔ N2, fs, fun g hg hgN i j => ?_⟩
      have h12 := hs g hgN
      have eq : α g - 1 = e g • (ρ g - 1) + (e g - 1) • (1 : Matrix (Fin m) (Fin m) (Ql l)) := by
        simp only [hα]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      calc _ ≤ ‖e g * (ρ g - 1) i j‖ + ‖(e g - 1) * (1 : Matrix (Fin m) (Fin m) (Ql l)) i j‖ :=
            norm_add_le _ _
        _ ≤ 1 * (ε / 2) + (ε / 2) * 1 := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul (hEn g) (c1' g hg h12.1 i j) (norm_nonneg _) zero_le_one)
            (mul_le_mul (c2' g h12.2) (one_bd i j) (norm_nonneg _) (by positivity))
        _ = ε := by ring
    · have e1 : e g = 1 := hEi g (Subgroup.mem_inf.1 hg).1
      simp only [hα]
      rw [e1, one_smul]
      exact tm.ine g hg i j
  have hcu : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ h ∈ AutomorphyLiftingStatement.loc F P, u (g * h) = u g * ρ h + α g * u h := by
    intro g hg h hh
    simp only [hu, hα]
    rw [hEh g hg h hh, tm.hom g hg h hh]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]
    rw [mul_comm (e h) (e g)]
    abel
  have ucont : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ AutomorphyLiftingStatement.loc F P, g ∈ Gal N →
      ∀ i j, ‖u g i j‖ ≤ ε := by
    intro ε hε
    have ε'0 : 0 < ε / (2 * m + 1) := by positivity
    obtain ⟨N1, f1, c1'⟩ := tm.cont _ ε'0
    obtain ⟨N2, f2, c2'⟩ := hEc _ ε'0
    obtain ⟨fs, hs⟩ := gal_sup f1 f2
    refine ⟨N1 ⊔ N2, fs, fun g hg hgN i j => ?_⟩
    have h12 := hs g hgN
    have eq : u g = W' * (ρ g - 1) - e g • ((ρ g - 1) * W') + (1 - e g) • W' := by
      simp only [hu]; rw [mul_sub, sub_mul, smul_sub, sub_smul, one_smul, mul_one, one_mul]; abel
    rw [eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
    have b1 := mul_bd W' (ρ g - 1) δ0 hW' (c1' g hg h12.1) i j
    have b2 := mul_bd (ρ g - 1) W' ε'0.le (c1' g hg h12.1) hW' i j
    have b3 : ‖1 - e g‖ ≤ ε / (2 * m + 1) := by rw [norm_sub_rev]; exact c2' g h12.2
    calc _ ≤ ‖(W' * (ρ g - 1)) i j‖ + ‖e g * ((ρ g - 1) * W') i j‖ + ‖(1 - e g) * W' i j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ m * (δ * (ε / (2 * m + 1))) + 1 * (m * ((ε / (2 * m + 1)) * δ)) + (ε / (2 * m + 1)) * δ := by
          rw [norm_mul, norm_mul]
          exact add_le_add (add_le_add b1 (mul_le_mul (hEn g) b2 (norm_nonneg _) zero_le_one))
            (mul_le_mul b3 (hW' i j) (norm_nonneg _) ε'0.le)
      _ = (2 * m + 1) * (ε / (2 * m + 1)) * δ := by ring
      _ ≤ (2 * m + 1) * (ε / (2 * m + 1)) * 1 := by gcongr
      _ = ε := by field_simp
  have ubd : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, ‖u g i j‖ ≤ 1 / 2 := by
    intro g hg i j
    have b1 := mul_bd W' (ρ g) δ0 hW' (tm.int g hg) i j
    have b2 := mul_bd (ρ g) W' zero_le_one (tm.int g hg) hW' i j
    simp only [hu]
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    calc _ ≤ ‖(W' * ρ g) i j‖ + ‖e g * (ρ g * W') i j‖ := norm_sub_le _ _
      _ ≤ m * (δ * 1) + 1 * (m * (1 * δ)) := by
          rw [norm_mul]; exact add_le_add b1 (mul_le_mul (hEn g) b2 (norm_nonneg _) zero_le_one)
      _ ≤ (2 * m + 1) * δ := by nlinarith
      _ ≤ 1 / 2 := δm
  have T1 := isNearTrivialOnInertia_fromBlocks tα tm hcu ucont ubd
  have T0 := isNearTrivialOnInertia_fromBlocks (u := 0) tα tm (fun _ _ _ _ => by simp)
    (fun ε hε => by
      obtain ⟨N, hN, -⟩ := tm.cont ε hε
      exact ⟨N, hN, fun _ _ _ _ _ => by simpa using hε.le⟩) (fun _ _ _ _ => by norm_num)
  have uφ : u φ = 0 := by
    simp only [hu, hW'd]
    rw [hEφ, Matrix.smul_mul, Matrix.mul_smul, smul_comm (qn F P : Ql l) c, ← smul_sub, hWφ, sub_self,
      smul_zero]
  have eτ : e τ = 1 := hEi τ (Subgroup.mem_inf.1 hτ.1).1
  have uτ : u τ = 0 := by
    simp only [hu, hW'd]
    rw [eτ, one_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hWτ, sub_self, smul_zero]
  intro g hg
  have heq := hGen l F P φ τ (Fin m ⊕ Fin m) (max r (1 / 2)) _ _ hF hP hlP hφ hτ (max_lt hr1 (by norm_num))
    T1 T0 (by simp only [uφ, Pi.zero_apply]) (by simp only [uτ, Pi.zero_apply]) g hg
  have h12 := congrArg Matrix.toBlocks₁₂ heq
  simp only [Matrix.toBlocks_fromBlocks₁₂, Pi.zero_apply] at h12
  have hug : u g = c • (W * ρ g - e g • (ρ g * W)) := by
    simp only [hu, hW'd]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm (e g) c, ← smul_sub]
  rw [hug] at h12
  exact sub_eq_zero.1 ((smul_eq_zero.1 h12).resolve_left c0)

end FramedDeformation.LocalTriangularTwist
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.LocalCyclotomicFrobenius
open FramedDeformation.LocalCocycleStatements

theorem norm_eps' {l : ℕ} [Fact l.Prime] (g : G) : ‖eps l g‖ = 1 := by
  have h0 : eps l g = (((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) := rfl
  rw [h0, PadicAlgCl.norm_extends]
  exact PadicInt.isUnit_iff.1 (Units.isUnit _)

theorem frob_dec {F : Fld} {P : Ideal Zb} {φ : G} (hP : P.IsMaximal) (h : IsFrob F P φ) : φ ∈ Dec P := by
  haveI := hP
  refine mem_Dec_of fun x => ?_
  have e := Ideal.Quotient.eq.2 (h.2 x)
  rw [map_pow] at e
  by_cases hc : Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = 0
  · exfalso
    have e0 := Ideal.Quotient.eq.2 (h.2 0)
    rw [smul_zero, map_pow, hc, pow_zero, map_zero] at e0
    exact zero_ne_one e0
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, e, pow_eq_zero_iff hc]

theorem loFrob_holds : LoFrob := by
  intro l F P φ τ hP hφ hτ
  refine ⟨Subgroup.mem_inf.2 ⟨frob_dec hP hφ, hφ.1⟩, ?_⟩
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hτ.1
  exact Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P h1, h2⟩

theorem loEps_holds : LoEps := by
  intro l _ F P φ hF hP hlP hφ
  have hq : eps l φ = (qn F P : Ql l) := LocalLiftingRing.B.eps_frob hP hlP hφ
  refine ⟨fun a _ b _ => LocalLiftingRing.B.eps_mul a b, LocalLiftingRing.B.eps_one, fun g => (norm_eps' g).le, fun ε hε => ?_,
    fun g hg => LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP hlP hg, hq, ?_⟩
  · have hU : eps l ⁻¹' Metric.ball 1 ε ∈ nhds (1 : G) :=
      (LocalLiftingRing.B.eps_cont.isOpen_preimage _ Metric.isOpen_ball).mem_nhds (by simp [LocalLiftingRing.B.eps_one, hε])
    obtain ⟨N, hN, hs⟩ := LocalLiftingRing.nhds_Gal hU
    refine ⟨N, hN, fun g hg => ?_⟩
    have := hs hg
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
    exact this.le
  · rintro ⟨k, hk⟩
    have h1 := norm_eps' (l := l) φ
    rw [hq, hk, Nat.cast_mul, norm_mul] at h1
    have hl : ‖(l : Ql l)‖ = (l : ℝ)⁻¹ := by
      rw [show (l : Ql l) = ((l : ℚ_[l]) : Ql l) by simp, PadicAlgCl.norm_extends, Padic.norm_p]
    have hk1 : ‖(k : Ql l)‖ ≤ 1 := by
      rw [show (k : Ql l) = (((k : ℤ_[l]) : ℚ_[l]) : Ql l) by simp, PadicAlgCl.norm_extends]
      exact PadicInt.norm_le_one _
    have l1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    have : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ l1
    rw [hl] at h1
    nlinarith [norm_nonneg (k : Ql l), inv_nonneg.2 (by positivity : (0 : ℝ) ≤ l)]

end FramedDeformation.LocalCyclotomicFrobenius
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.LocalTameRelation
open FramedDeformation.LocalCocycleStatements

variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def Bd (c : ℝ) (M : Matrix ι ι (Ql l)) : Prop := ∀ i j, ‖M i j‖ ≤ c

theorem bd_add {c : ℝ} {M N : Matrix ι ι (Ql l)} (h1 : Bd c M) (h2 : Bd c N) : Bd c (M + N) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 i j) (h2 i j))
theorem bd_sub {c : ℝ} {M N : Matrix ι ι (Ql l)} (h1 : Bd c M) (h2 : Bd c N) : Bd c (M - N) :=
  fun i j => by
    rw [Matrix.sub_apply, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 i j) (by rw [norm_neg]; exact h2 i j))
theorem bd_mono {c d : ℝ} {M : Matrix ι ι (Ql l)} (h : Bd c M) (hcd : c ≤ d) : Bd d M :=
  fun i j => (h i j).trans hcd
theorem bd_mul {c d : ℝ} {M N : Matrix ι ι (Ql l)} (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : Bd c M) (h2 : Bd d N) :
    Bd (c * d) (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hd) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (h1 i k) (h2 k j) (norm_nonneg _) hc
theorem bd_pow_sub {s : ℝ} {U : Matrix ι ι (Ql l)} (hs : 0 ≤ s) (h1 : Bd 1 U) (h2 : Bd s (U - 1))
    (n : ℕ) : Bd s (U ^ n - 1) := by
  induction n with
  | zero => intro i j; simpa using hs
  | succ n ih =>
    have e : U ^ (n + 1) - 1 = (U ^ n - 1) * U + (U - 1) := by rw [pow_succ]; noncomm_ring
    rw [e]; exact bd_add (by simpa using bd_mul hs zero_le_one ih h1) h2

theorem norm_nat_one {n : ℕ} (hn : ¬ l ∣ n) : ‖(n : Ql l)‖ = 1 := by
  have h1 : ‖(n : ℚ_[l])‖ ≤ 1 := by
    have := PadicInt.norm_le_one (n : ℤ_[l])
    rwa [PadicInt.norm_def, PadicInt.coe_natCast] at this
  have h2 : ¬ ‖(n : ℚ_[l])‖ < 1 := by simpa using hn
  rw [show (n : Ql l) = ((n : ℚ_[l]) : Ql l) by simp, PadicAlgCl.norm_extends]
  exact le_antisymm h1 (not_lt.1 h2)

theorem root_step {U : Matrix ι ι (Ql l)} {n : ℕ} (hn : ¬ l ∣ n) {δ ε : ℝ} (hδ : 0 ≤ δ) (h1 : Bd 1 U)
    (hD : Bd δ (U - 1)) (hE : Bd ε (U ^ n - 1)) : Bd (max ε (δ * δ)) (U - 1) := by
  set E := ∑ i ∈ Finset.range n, (U ^ i - 1) with hEd
  have hEb : Bd δ E := fun i j => by
    rw [hEd, Matrix.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun k _ => bd_pow_sub hδ h1 hD k i j
  have hs : ∑ i ∈ Finset.range n, U ^ i = E + (n : Ql l) • (1 : Matrix ι ι (Ql l)) := by
    simp only [hEd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    abel
  have key : (n : Ql l) • (U - 1) = (U ^ n - 1) - E * (U - 1) := by
    rw [← geom_sum_mul, hs, add_mul, Matrix.smul_mul, one_mul]
    abel
  intro i j
  have b := bd_sub (bd_mono hE (le_max_left ε (δ * δ))) (bd_mono (bd_mul hδ hδ hEb hD) (le_max_right _ _)) i j
  rw [← key, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_nat_one hn, one_mul] at b
  exact b

theorem eq_one_of_pow_near_one {U : Matrix ι ι (Ql l)} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (h1 : Bd 1 U) (hD : Bd r (U - 1))
    (hp : ∀ ε > (0 : ℝ), ∃ n : ℕ, ¬ l ∣ n ∧ Bd ε (U ^ n - 1)) : U = 1 := by
  suffices h : ∀ ε > (0 : ℝ), Bd ε (U - 1) by
    ext i j
    have h0 : (U - 1) i j = 0 :=
      norm_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => h ε hε i j) (norm_nonneg _))
    rwa [Matrix.sub_apply, sub_eq_zero] at h0
  intro ε hε
  have ε0 : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨n, hn, hE⟩ := hp (min ε 1) ε0
  have step : ∀ k : ℕ, Bd (max (min ε 1) (r ^ (k + 1))) (U - 1) := by
    intro k
    induction k with
    | zero => exact bd_mono hD (by rw [zero_add, pow_one]; exact le_max_right _ _)
    | succ k ih =>
      refine bd_mono (root_step hn (le_max_of_le_left ε0.le) h1 ih hE) (max_le (le_max_left _ _) ?_)
      rcases le_total (min ε 1) (r ^ (k + 1)) with h | h
      · rw [max_eq_right h]
        apply le_max_of_le_right
        rw [← pow_add]
        exact pow_le_pow_of_le_one hr0 hr.le (by omega)
      · rw [max_eq_left h]
        exact le_max_of_le_left (mul_le_of_le_one_left ε0.le (min_le_right _ _))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ε0 hr
  refine bd_mono (step k) (max_le (min_le_left _ _) ?_)
  calc r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr.le (by omega)
    _ ≤ min ε 1 := hk.le
    _ ≤ ε := min_le_left _ _

theorem loRel_holds : LoRel := by
  intro l _ F P φ τ ι _ _ r f hF hP hlP hφ hτ hr1 tm
  haveI := hP
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  obtain ⟨hφH, hτH⟩ := LocalCyclotomicFrobenius.loFrob_holds l F P φ τ hP hφ hτ
  have hτI : τ ∈ Ine P := (Subgroup.mem_inf.1 hτ.1).1
  have hτF : τ ∈ Gal F := (Subgroup.mem_inf.1 hτ.1).2
  have hφD : φ ∈ Dec P := (Subgroup.mem_inf.1 hφH).1
  set x := φ * τ * φ⁻¹ * (τ ^ qn F P)⁻¹ with hx
  have xI : x ∈ Ine P := mul_mem (LocalLiftingRing.B.conj_mem_inertia₅ hφD hτI) (inv_mem (pow_mem hτI _))
  have xF : x ∈ Gal F := mul_mem (mul_mem (mul_mem hφ.1 hτF) (inv_mem hφ.1)) (inv_mem (pow_mem hτF _))
  have xIF : x ∈ Ine P ⊓ Gal F := Subgroup.mem_inf.2 ⟨xI, xF⟩
  have xH : x ∈ AutomorphyLiftingStatement.loc F P := Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P xI, xF⟩
  have hpow : ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ n : ℕ, f (g ^ n) = f g ^ n := by
    intro g hg n
    induction n with
    | zero => simp [tm.one]
    | succ n ih => rw [pow_succ, tm.hom _ (pow_mem hg n) _ hg, ih, pow_succ]
  have fx : f x = 1 := by
    refine eq_one_of_pow_near_one (r := max r 0) (le_max_right _ _) (max_lt hr1 one_pos) (tm.int x xH)
      (fun i j => (tm.ine x xIF i j).trans (le_max_left _ _)) fun ε hε => ?_
    obtain ⟨N, hN, hc⟩ := tm.cont ε hε
    obtain ⟨j, hj⟩ := (LocalLiftingRing.tm p P N hp hP hpP hN).1 φ (qn F P) hφD hφ.2 τ hτI
    refine ⟨p ^ j, fun hd => ?_, fun i k => ?_⟩
    · have := (Nat.prime_dvd_prime_iff_eq Fact.out hp).1 ((Fact.out : l.Prime).dvd_of_dvd_pow hd)
      subst this
      exact hlP hpP
    · rw [← hpow x xH]
      exact hc _ (pow_mem xH _) hj i k
  have e : φ * τ = x * τ ^ qn F P * φ := by rw [hx]; group
  calc f φ * f τ = f (φ * τ) := (tm.hom φ hφH τ hτH).symm
    _ = f (x * τ ^ qn F P * φ) := by rw [e]
    _ = f x * f (τ ^ qn F P) * f φ := by
        rw [tm.hom _ (mul_mem xH (pow_mem hτH _)) _ hφH, tm.hom _ xH _ (pow_mem hτH _)]
    _ = f τ ^ qn F P * f φ := by rw [fx, one_mul, hpow τ hτH]

end FramedDeformation.LocalTameRelation
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section

theorem FramedDeformation.LocalCocycleStatements.loLam_holds : FramedDeformation.LocalCocycleStatements.LoLam := by
  intro l _ E x
  refine ⟨fun hx => ?_, nle x⟩
  have h : maximalIdealExtension E (OE E) ≤ maximalIdeal (OE E) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨o, ho, rfl⟩
    exact mem_lam.2 (by simpa using ho)
  exact mem_lam.1 (h hx)

theorem FramedDeformation.LocalCocycleStatements.loDisc_holds : FramedDeformation.LocalCocycleStatements.LoDisc := by
  intro l _ E fd
  obtain ⟨ϖ, -, h1, h2⟩ := LocalLiftingRing.unif fd
  refine ⟨‖(ϖ : Ql l)‖, h1, fun x hx hx1 => ?_⟩
  have hO : x ∈ OE E := mem_coefficientRing_iff.2 ⟨hx, hx1.le⟩
  have h3 : ϖ ∣ (⟨x, hO⟩ : OE E) := h2 _ hx1
  have h4 : ‖(((⟨x, hO⟩ : OE E)) : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ := norm_of_dvd h3
  exact h4

theorem FramedDeformation.LocalCocycleStatements.loUnit_holds : FramedDeformation.LocalCocycleStatements.LoUnit := by
  intro l _ ι _ _ M h1 h2
  let M' : Matrix ι ι (Ol l) := Matrix.of fun i j => ⟨M i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h1 i j)⟩
  have hM : (Ol l).subtype.mapMatrix M' = M := by ext i j; rfl
  have hr : (residue (Ol l)).mapMatrix M' = 1 := by
    ext i j
    have h3 : residue (Ol l) (M' i j - (1 : Matrix ι ι (Ol l)) i j) = 0 := by
      rw [LocalLiftingRing.res_iff]
      convert h2 i j using 2
      by_cases hij : i = j <;> simp [M', Matrix.sub_apply, Matrix.one_apply, hij]
    rw [map_sub, sub_eq_zero] at h3
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h3]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hd : residue (Ol l) M'.det = 1 := by rw [RingHom.map_det, hr, Matrix.det_one]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← hM, ← RingHom.map_det]
  intro h0
  have h4 : M'.det = 0 := Subtype.ext h0
  rw [h4, map_zero] at hd
  exact zero_ne_one hd

end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section

theorem FramedDeformation.LocalCocycleStatements.localCocycleBounded_holds : FramedDeformation.LocalCocycleStatements.LocalCocycleBounded := by
  intro l _ F P ι _ _ ρ w fd hρ hw
  classical
  obtain ⟨N, hfd, hN⟩ := hw.cont 1 one_pos
  have := WeilDeligneTheory.gal_fi hfd
  have : Finite (G ⧸ Gal N) := Subgroup.finite_quotient_of_finiteIndex
  let f : G ⧸ Gal N → G := fun q =>
    if h : ∃ g ∈ AutomorphyLiftingStatement.loc F P, (g : G ⧸ Gal N) = q then h.choose else 1
  obtain ⟨C0, hC0⟩ := (Set.finite_range fun x : (G ⧸ Gal N) × ι × ι => ‖w (f x.1) x.2.1 x.2.2‖).bddAbove
  have hpos : (0 : ℝ) ≤ max C0 1 := le_max_of_le_right zero_le_one
  refine ⟨max C0 1, fun g hg i j => ?_⟩
  have key : ∀ g' ∈ AutomorphyLiftingStatement.loc F P, (g' : G ⧸ Gal N) = g → (∀ a b, ‖w g' a b‖ ≤ max C0 1) →
      ‖w g i j‖ ≤ max C0 1 := by
    intro g' h1 h2 hb1
    have hh : g'⁻¹ * g ∈ Gal N := QuotientGroup.eq.1 h2
    have hhH : g'⁻¹ * g ∈ AutomorphyLiftingStatement.loc F P := mul_mem (inv_mem h1) hg
    have hw' := hw.localDerivationMul g' h1 _ hhH
    rw [mul_inv_cancel_left] at hw'
    rw [hw']
    simp only [Matrix.add_apply, Matrix.mul_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpos fun k _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hρ _ hhH k j)).trans (hb1 i k)
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpos fun k _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hρ _ h1 i k)).trans
        ((hN _ hhH hh k j).trans (le_max_right _ _))
  have hex : ∃ g' ∈ AutomorphyLiftingStatement.loc F P, (g' : G ⧸ Gal N) = (g : G ⧸ Gal N) := ⟨g, hg, rfl⟩
  have hf : f g = hex.choose := dif_pos hex
  refine key _ hex.choose_spec.1 hex.choose_spec.2 fun a b => ?_
  have h3 := hC0 ⟨((g : G ⧸ Gal N), a, b), rfl⟩
  simp only [hf] at h3
  exact h3.trans (le_max_left _ _)

end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter

noncomputable section
namespace FramedDeformation.MatrixPowerBound₂
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def Bd (c : ℝ) (M : Matrix (Fin m) (Fin m) (Ql l)) : Prop := ∀ i j, ‖M i j‖ ≤ c

theorem bd_add {c : ℝ} {M N : Matrix (Fin m) (Fin m) (Ql l)} (h1 : Bd c M) (h2 : Bd c N) :
    Bd c (M + N) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 i j) (h2 i j))
theorem bd_sub {c : ℝ} {M N : Matrix (Fin m) (Fin m) (Ql l)} (h1 : Bd c M) (h2 : Bd c N) :
    Bd c (M - N) := fun i j => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 i j) (by rw [norm_neg]; exact h2 i j))
theorem bd_mono {c d : ℝ} {M : Matrix (Fin m) (Fin m) (Ql l)} (h : Bd c M) (hcd : c ≤ d) : Bd d M :=
  fun i j => (h i j).trans hcd
theorem bd_mul {c d : ℝ} {M N : Matrix (Fin m) (Fin m) (Ql l)} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : Bd c M) (h2 : Bd d N) : Bd (c * d) (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hd) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (h1 i k) (h2 k j) (norm_nonneg _) hc
theorem bd_one : Bd 1 (1 : Matrix (Fin m) (Fin m) (Ql l)) := fun i j => by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem bd_pow {M : Matrix (Fin m) (Fin m) (Ql l)} (h : Bd 1 M) (n : ℕ) : Bd 1 (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact bd_one
  | succ n ih => rw [pow_succ]; simpa using bd_mul zero_le_one zero_le_one ih h
theorem bd_pow_sub {s : ℝ} {U : Matrix (Fin m) (Fin m) (Ql l)} (hs : 0 ≤ s) (h1 : Bd 1 U)
    (h2 : Bd s (U - 1)) (n : ℕ) : Bd s (U ^ n - 1) := by
  induction n with
  | zero => intro i j; simpa using hs
  | succ n ih =>
    have e : U ^ (n + 1) - 1 = (U ^ n - 1) * U + (U - 1) := by rw [pow_succ]; noncomm_ring
    rw [e]; exact bd_add (by simpa using bd_mul hs zero_le_one ih h1) h2

theorem bd_pow_ell_sub_one {s : ℝ} {U : Matrix (Fin m) (Fin m) (Ql l)} (hs : 0 ≤ s) (h1 : Bd 1 U)
    (h2 : Bd s (U - 1)) : Bd (max ‖(l : Ql l)‖ s * s) (U ^ l - 1) := by
  rw [← geom_sum_mul]
  refine bd_mul (le_max_of_le_right hs) hs ?_ h2
  have e : ∑ i ∈ Finset.range l, U ^ i = ∑ i ∈ Finset.range l, (U ^ i - 1) + (l : Ql l) • 1 := by
    have e1 : ((l : Ql l) • (1 : Matrix (Fin m) (Fin m) (Ql l))) = (l : Matrix (Fin m) (Fin m) (Ql l)) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_one]
    rw [Finset.sum_sub_distrib, e1]; simp
  rw [e]
  refine bd_add ?_ ?_
  · intro i j
    rw [Matrix.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_max_of_le_right hs)
      fun k _ => (bd_pow_sub hs h1 h2 k i j).trans (le_max_right _ _)
  · intro i j
    by_cases h : i = j <;> simp [h]

end FramedDeformation.MatrixPowerBound₂
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter

noncomputable section
namespace FramedDeformation.MatrixBoundIteration
open FramedDeformation.MatrixPowerBound₂
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem bd_iter {r : ℝ} {T : Matrix (Fin m) (Fin m) (Ql l)} (hr0 : 0 ≤ r) (hr : r < 1) (h1 : Bd 1 T)
    (h2 : Bd r (T - 1)) (k : ℕ) : Bd (r * max ‖(l : Ql l)‖ r ^ k) (T ^ (l ^ k) - 1) := by
  set t := max ‖(l : Ql l)‖ r with ht
  have ht0 : 0 ≤ t := le_max_of_le_right hr0
  have ht1 : t ≤ 1 := max_le norm_l.le hr.le
  induction k with
  | zero => simpa using h2
  | succ k ih =>
    rw [show l ^ (k + 1) = l ^ k * l from pow_succ l k, pow_mul]
    have hs : 0 ≤ r * t ^ k := mul_nonneg hr0 (pow_nonneg ht0 _)
    refine bd_mono (bd_pow_ell_sub_one hs (bd_pow h1 _) ih) ?_
    have hsr : r * t ^ k ≤ r := mul_le_of_le_one_right hr0 (pow_le_one₀ ht0 ht1)
    calc max ‖(l : Ql l)‖ (r * t ^ k) * (r * t ^ k) ≤ t * (r * t ^ k) :=
          mul_le_mul_of_nonneg_right (max_le_max le_rfl hsr) hs
      _ = r * t ^ (k + 1) := by ring

end FramedDeformation.MatrixBoundIteration

open FramedDeformation.MatrixPowerBound₂ FramedDeformation.MatrixBoundIteration in
theorem FramedDeformation.LocalCocycleStatements.loPow_holds : FramedDeformation.LocalCocycleStatements.LoPow := by
  intro l _ m q r T Z hr hT hT1 hq hZ
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; ext i; exact i.elim0
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hT1 ⟨0, hm⟩ ⟨0, hm⟩)
  set t := max ‖(l : Ql l)‖ r with ht
  have ht0 : 0 ≤ t := le_max_of_le_right hr0
  have ht1 : t < 1 := max_lt norm_l hr
  obtain ⟨C0, hC0⟩ := (Set.finite_range fun x : Fin m × Fin m => ‖Z x.1 x.2‖).bddAbove
  have hc : 0 ≤ max C0 0 := le_max_right _ _
  have hZb : Bd (max C0 0) Z := fun i j => (hC0 ⟨(i, j), rfl⟩).trans (le_max_left _ _)
  have hp : l.Prime := Fact.out
  have key : ∀ k : ℕ, Bd (max C0 0 * (r * t ^ (k + 1))) (Z * T - T * Z) := by
    intro k
    have hs : 0 ≤ r * t ^ (k + 1) := mul_nonneg hr0 (pow_nonneg ht0 _)
    have hcop : Nat.Coprime q (l ^ (k + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hq).symm
    obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (Nat.one_lt_pow (by omega) hp.one_lt)
    have e : q * a = l ^ (k + 1) * (q * a / l ^ (k + 1)) + 1 := by
      have := (Nat.div_add_mod (q * a) (l ^ (k + 1))).symm; rwa [ha] at this
    set V := (T ^ (l ^ (k + 1))) ^ (q * a / l ^ (k + 1)) with hV
    have hVb : Bd (r * t ^ (k + 1)) (V - 1) :=
      bd_pow_sub hs (bd_pow hT _) (bd_iter hr0 hr hT hT1 (k + 1)) _
    have hC : Z * T ^ (q * a) = T ^ (q * a) * Z := by
      rw [pow_mul]; exact ((Commute.pow_right (a := Z) hZ) a : _)
    have hTV : T ^ (q * a) = V * T := by rw [e, pow_add, pow_one, pow_mul]
    have hVT : V * T = T * V := (((Commute.refl T).pow_left _).pow_left _).eq
    have hZTV : Z * T * V = T * V * Z := by
      rw [mul_assoc, ← hVT, ← hTV, hC, hTV, hVT]
    have eD : Z * T - T * Z = T * (V - 1) * Z - Z * T * (V - 1) := by
      have : T * (V - 1) * Z - Z * T * (V - 1) = (T * V * Z - Z * T * V) + (Z * T - T * Z) := by
        noncomm_ring
      rw [this, hZTV, sub_self, zero_add]
    rw [eD]
    refine bd_sub ?_ ?_
    · have := bd_mul (mul_nonneg zero_le_one hs) hc (bd_mul zero_le_one hs hT hVb) hZb
      exact bd_mono this (by nlinarith)
    · have := bd_mul (mul_nonneg hc zero_le_one) hs (bd_mul hc zero_le_one hZb hT) hVb
      exact bd_mono this (by nlinarith)
  rw [← sub_eq_zero]
  ext i j
  have hlim : Tendsto (fun k : ℕ => max C0 0 * (r * t ^ (k + 1))) atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).const_mul (max C0 0 * r * t)
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    ring
  have h0 : ‖(Z * T - T * Z) i j‖ ≤ 0 := ge_of_tendsto' hlim fun k => key k i j
  simpa using h0

end
end
section

open scoped Matrix
open Module

noncomputable section
namespace FramedDeformation.DualTraceVanishing
variable {K : Type} [Field K] {m : ℕ}

theorem tr_zero {N : Matrix (Fin m) (Fin m) K} (h : ∀ A, Matrix.trace (A * N) = 0) : N = 0 := by
  ext i j
  have := h (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.sum_ite_irrel] using this

theorem dual_tr (f : Matrix (Fin m) (Fin m) K →ₗ[K] K) :
    ∃ M : Matrix (Fin m) (Fin m) K, ∀ N, f N = Matrix.trace (N * M) := by
  refine ⟨Matrix.of fun j i => f (Matrix.single i j 1), fun N => ?_⟩
  have e : ∀ i j, Matrix.single i j (N i j) = N i j • Matrix.single i j (1 : K) := by
    intro i j; rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [Matrix.matrix_eq_sum_single N]
  simp only [map_sum, e, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.of_apply]

end FramedDeformation.DualTraceVanishing
end
end
section

open scoped Matrix
open Module

noncomputable section
namespace FramedDeformation.AlgebraicTangentVanishing
variable {K : Type} [Field K] {m : ℕ}

theorem alg_zero {q : ℕ} {Φ T X : Matrix (Fin m) (Fin m) K} (hΦ : IsUnit Φ) (hT : IsUnit T)
    (hrel : Φ * T = T ^ q * Φ) (hZ : ∀ Z, Z * T ^ q = T ^ q * Z → Z * T = T * Z)
    (hW : ∀ W, W * T = T * W → W * Φ = (q : K) • (Φ * W) → W = 0)
    (hA : T * X = X * T ^ q)
    (hB : X * Φ = ∑ i ∈ Finset.range q, T ^ (q - 1 - i) * Φ * X * T ^ i) : X = 0 := by
  have hZT : Φ * X * T = T * (Φ * X) :=
    hZ _ (by rw [mul_assoc, ← hA, ← mul_assoc, hrel, mul_assoc])
  have hY : X * Φ = (q : K) • (T ^ (q - 1) * (Φ * X)) := by
    rw [hB]
    have e : ∀ i ∈ Finset.range q, T ^ (q - 1 - i) * Φ * X * T ^ i = T ^ (q - 1) * (Φ * X) := by
      intro i hi
      have hi' : i ≤ q - 1 := by simp at hi; omega
      have hc : Φ * X * T ^ i = T ^ i * (Φ * X) := ((Commute.pow_right (a := Φ * X) hZT) i).eq
      calc T ^ (q - 1 - i) * Φ * X * T ^ i = T ^ (q - 1 - i) * (Φ * X * T ^ i) := by
            simp only [mul_assoc]
        _ = T ^ (q - 1) * (Φ * X) := by
            rw [hc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hTY : T * (X * Φ) = X * Φ * T := by
    rw [← mul_assoc, hA, mul_assoc, ← hrel, ← mul_assoc]
  have hW1 : T * (X * Φ) * T = T * (T * (X * Φ)) := by rw [mul_assoc, ← hTY]
  have hW2 : T * (X * Φ) * Φ = (q : K) • (Φ * (T * (X * Φ))) := by
    rcases q with _ | n
    · simp at hY; simp [hY]
    · calc T * (X * Φ) * Φ = ((n + 1 : ℕ) : K) • (T ^ (n + 1) * (Φ * X) * Φ) := by
            rw [hY]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Nat.add_sub_cancel, pow_succ', mul_assoc]
        _ = ((n + 1 : ℕ) : K) • (Φ * (T * (X * Φ))) := by
            rw [← mul_assoc Φ T, hrel]; simp only [mul_assoc]
  have h0 := hW _ hW1 hW2
  exact (hΦ.mul_left_eq_zero).1 ((hT.mul_right_eq_zero).1 h0)

end FramedDeformation.AlgebraicTangentVanishing
end
end
