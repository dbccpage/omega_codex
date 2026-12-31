import Gln.Results.AllFields.WeilDeligneOperations.LieComposite
import Gln.Results.Clauses.AutomorphicForms.Functoriality.WeilDeligneOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open WeilDeligneTheory hiding kr
open CharactersWithLocalConditions (IsFrob)
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.FunctorialOperations.Local MainClauses.ArithmeticGeometry.FunctorialOperations.WeilDeligneOperations

variable {x : Pt} {n m : ℕ}

theorem iso_symm {V V' : ComplexWeilDeligne x n} (h : V.Iso V') : V'.Iso V := by
  obtain ⟨X, a, b⟩ := h
  exact ⟨X⁻¹, (SemiconjBy.units_inv_symm_left a).eq, fun w => (SemiconjBy.units_inv_symm_left (b w)).eq⟩

theorem iso_trans {V V' V'' : ComplexWeilDeligne x n} (h : V.Iso V') (h' : V'.Iso V'') : V.Iso V'' := by
  obtain ⟨X, a, b⟩ := h
  obtain ⟨Y, c, d⟩ := h'
  exact ⟨Y * X, (SemiconjBy.mul_left c a).eq, fun w => (SemiconjBy.mul_left (d w) (b w)).eq⟩

def With (Φ : GQ) (t : GQ → ℂ) (L : x.W →* GL (Fin n) ℂ) (V : ComplexWeilDeligne x n) : Prop :=
  ∀ a : ℤ, ∀ s ∈ LocalInertiaGroup x.k x.P, ∀ w : x.W, (w : GQ) = Φ ^ a * s → (L w).val = V.ρ w * NormedSpace.exp (t s • V.N)

variable {Φ : GQ} {t : GQ → ℂ} {L : x.W →* GL (Fin n) ℂ} {L' : x.W →* GL (Fin m) ℂ} {V : ComplexWeilDeligne x n} {V' : ComplexWeilDeligne x m}

theorem With.inertia (h : With Φ t L V) (w : x.W) (mem : (w : GQ) ∈ LocalInertiaGroup x.k x.P) : (L w).val = V.ρ w * NormedSpace.exp (t w • V.N) :=
  h 0 w mem w (by rw [zpow_zero, one_mul])

theorem With.each (h : With Φ t L V) (frob : IsFrob x.k x.P Φ⁻¹) (w : x.W) : ∃ c : ℂ, (L w).val = V.ρ w * NormedSpace.exp (c • V.N) := by
  have := x.fd
  have := x.max
  exact ⟨_, h (-deg x.k x.P w) _ (frob_dec frob w.2) w (by rw [_root_.zpow_neg, _root_.inv_zpow, inv_inv, inv_mul_cancel_left])⟩

theorem rho_exp (V : ComplexWeilDeligne x n) (w : x.W) (b : ℂ) :
    NormedSpace.exp ((b * (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w) • V.N) * V.ρ w = V.ρ w * NormedSpace.exp (b • V.N) := by
  refine ((Units.mul_inv_eq_iff_eq_mul (V.ρ.toHomUnits w)).1 ((Matrix.exp_units_conj (V.ρ.toHomUnits w) _).symm.trans (congrArg NormedSpace.exp ?_))).symm
  rw [Units.mul_inv_eq_iff_eq_mul, mul_smul_comm, MonoidHom.coe_toHomUnits, V.rel, smul_smul, smul_mul_assoc]

theorem exists_with (frob : IsFrob x.k x.P Φ⁻¹) (inertia : ∀ w : x.W, (w : GQ) ∈ LocalInertiaGroup x.k x.P → (L w).val = V.ρ w * NormedSpace.exp (t w • V.N))
    (each : ∀ w, ∃ c : ℂ, (L w).val = V.ρ w * NormedSpace.exp (c • V.N)) : ∃ b, With Φ t L (conjugate (expUnit V.N b) V) := by
  have := x.fd
  have := x.max
  have mem : Φ ∈ x.W := inv_mem_iff.1 (Subgroup.subset_closure frob)
  obtain ⟨c, hc⟩ := each ⟨Φ, mem⟩
  have ne : 1 - (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P Φ ≠ 0 := fun e => by
    have a := (weil.ker x _ (inv_mem mem)).1.2 (inv_mem ((weil.ker x _ mem).1.1 (eq_zero_of_qq_zpow_eq_one (sub_eq_zero.1 e).symm)))
    rw [(weil.ker x _ (inv_mem mem)).2.2 frob] at a
    exact one_ne_zero a
  obtain ⟨b, rfl⟩ : ∃ b, c = b + -(b * (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P Φ) := ⟨c / (1 - (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P Φ), by
    rw [← sub_eq_add_neg, ← mul_one_sub, div_mul_cancel₀ _ ne]⟩
  let Z := expUnit V.N (b * (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P Φ)
  have N : (conjugate Z V).N = V.N := (Units.mul_inv_eq_iff_eq_mul Z).2 (((Commute.refl V.N).smul_left _).exp_left).eq
  have F : (conjugate Z V).ρ.toHomUnits ⟨Φ, mem⟩ = L ⟨Φ, mem⟩ := Units.ext (by
    rw [hc, exp_add_smul, ← mul_assoc, ← rho_exp]
    rfl)
  refine ⟨_, show With Φ t L (conjugate Z V) from fun a s hs w e => ?_⟩
  obtain rfl : w = ⟨Φ, mem⟩ ^ a * ⟨s, localInertiaGroup_le_weilGroup hs⟩ := Subtype.ext e
  have I : (conjugate Z V).ρ ⟨s, localInertiaGroup_le_weilGroup hs⟩ = V.ρ ⟨s, localInertiaGroup_le_weilGroup hs⟩ :=
    (Units.mul_inv_eq_iff_eq_mul Z).2 (((Commute.symm (V.comm (σ := ⟨s, localInertiaGroup_le_weilGroup hs⟩) hs)).smul_left _).exp_left).eq
  rw [map_mul, map_mul, map_zpow, Units.val_mul, inertia _ hs, N, I, ← F, ← map_zpow, mul_assoc]
  rfl

theorem With.conj (h : With Φ t L V) (Z : GL (Fin n) ℂ) {M : x.W →* GL (Fin n) ℂ} (e : ∀ w, M w = Z * L w * Z⁻¹) : With Φ t M (conjugate Z V) := fun a s hs w k => by
  change _ = Z.val * V.ρ w * Z⁻¹.val * NormedSpace.exp (t s • (Z.val * V.N * Z⁻¹.val))
  rw [← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_units_conj, cancel, ← h a s hs w k, e]
  rfl

theorem With.scale (h : With Φ t L V) {t' : GQ → ℂ} {c : ℂ} (e : ∀ s ∈ LocalInertiaGroup x.k x.P, t s = t' s * c) : ∃ U, With Φ t' L U :=
  ⟨⟨V.ρ, c • V.N, V.smooth, V.nil.smul c, fun w => by rw [mul_smul_comm, V.rel, smul_mul_assoc, smul_comm]⟩, fun a s hs w k => by
    rw [h a s hs w k, e s hs, mul_smul]⟩

theorem With.dual (h : With Φ t L V) : With Φ t (dual L) (contra V) := fun a s hs w k => by
  change (L w)⁻¹.valᵀ = (V.ρ w⁻¹)ᵀ * NormedSpace.exp (t s • -V.Nᵀ)
  rw [show L w = V.ρ.toHomUnits w * expUnit V.N (t s) from Units.ext (h a s hs w k), _root_.mul_inv_rev, Units.val_mul, transpose_mul,
    smul_neg, ← neg_smul, ← transpose_smul, Matrix.exp_transpose]
  rfl

theorem With.composite (h : With Φ t L V) {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} (c : IsWeilDeligneComposite r V V') (e : ∀ w, L' w = r (L w)) : With Φ t L' V' := fun a s hs w k => by
  rw [e, show L w = V.ρ.toHomUnits w * expUnit V.N (t s) from Units.ext (h a s hs w k), map_mul, Units.val_mul, c.1 w _ rfl, c.2 (t s) _ rfl]

theorem With.tensor (h : With Φ t L V) (h' : With Φ t L' V') {M : x.W →* GL (Fin (n * m)) ℂ} (e : IsTensor L L' M) : With Φ t M (tensor V V') := fun a s hs w k => by
  change _ = kroneckerReindexed (V.ρ w) (V'.ρ w) * NormedSpace.exp (t s • (left m V.N + right n V'.N))
  rw [smul_add, Matrix.exp_add_of_commute _ _ (((show Commute (left m V.N) (right n V'.N) from comm V.N V'.N).smul_left _).smul_right _), ← map_smul, ← map_smul, ← Model.map_exp _ (V.nil.smul _),
    ← Model.map_exp _ (V'.nil.smul _)]
  change _ = _ * (kroneckerReindexed _ 1 * kroneckerReindexed 1 _)
  rw [kroneckerReindexed_mul, kroneckerReindexed_mul, mul_one, one_mul, ← h a s hs w k, ← h' a s hs w k]
  exact e w

theorem iso_tensor (V : ComplexWeilDeligne x n) {U U' : ComplexWeilDeligne x m} (h : U.Iso U') : (tensor V U).Iso (tensor V U') := by
  obtain ⟨X, a, b⟩ := h
  refine ⟨Units.map (right n).toMonoidHom X, ?_, fun w => ?_⟩
  · change kroneckerReindexed 1 X.val * (kroneckerReindexed _ _ + kroneckerReindexed _ _) = (kroneckerReindexed _ _ + kroneckerReindexed _ _) * kroneckerReindexed 1 X.val
    rw [mul_add, add_mul, kroneckerReindexed_mul, kroneckerReindexed_mul, kroneckerReindexed_mul, kroneckerReindexed_mul, a, mul_one, mul_one, mul_one, one_mul, one_mul]
  · change kroneckerReindexed 1 X.val * kroneckerReindexed _ _ = kroneckerReindexed _ _ * kroneckerReindexed 1 X.val
    rw [kroneckerReindexed_mul, kroneckerReindexed_mul, b, mul_one, one_mul]

variable (n m) in
def blocks : LocalLanglandsTheory.Mat n × LocalLanglandsTheory.Mat m →ₐ[ℂ] LocalLanglandsTheory.Mat (n + m) := (reindexAlgEquiv ℂ ℂ finSumFinEquiv).toAlgHom.comp (.ofLinearMap
  ⟨⟨fun a => fromBlocks a.1 0 0 a.2, fun a b => by simp [fromBlocks_add]⟩, fun c a => by simp [fromBlocks_smul]⟩ fromBlocks_one
  fun a b => by simp [fromBlocks_multiply])

theorem nilpotent_pair {A : LocalLanglandsTheory.Mat n} {B : LocalLanglandsTheory.Mat m} (a : IsNilpotent A) (b : IsNilpotent B) : IsNilpotent (A, B) := by
  obtain ⟨j, a⟩ := a
  obtain ⟨k, b⟩ := b
  exact ⟨j + k, Prod.ext (pow_eq_zero_of_le (Nat.le_add_right j k) a) (pow_eq_zero_of_le (Nat.le_add_left k j) b)⟩

def complexWeilDeligneSum (V : ComplexWeilDeligne x n) (V' : ComplexWeilDeligne x m) : ComplexWeilDeligne x (n + m) where
  ρ := (blocks n m).toMonoidHom.comp (V.ρ.prod V'.ρ)
  N := blocks n m (V.N, V'.N)
  smooth := by
    obtain ⟨N, f, h⟩ := V.smooth
    obtain ⟨N', f', h'⟩ := V'.smooth
    obtain ⟨M, g, -, a, b⟩ := exists_normal_gal_le_gal f f'
    exact ⟨M, g, fun w i j => (congrArg (blocks n m) (Prod.ext (h w i (a j)) (h' w i (b j)))).trans (map_one _)⟩
  nil := (nilpotent_pair V.nil V'.nil).map (blocks n m)
  rel w := by
    change blocks n m _ * _ = _ • (_ * blocks n m _)
    rw [← map_mul, ← map_mul, ← map_smul]
    exact congrArg (blocks n m) (Prod.ext (V.rel w) (V'.rel w))

theorem With.sum (h : With Φ t L V) (h' : With Φ t L' V') {M : x.W →* GL (Fin (n + m)) ℂ} 
    (e : ∀ w, (M w).val = blocks n m ((L w).val, (L' w).val)) : With Φ t M (complexWeilDeligneSum V V') := fun a s hs w k => by
  obtain ⟨K, z⟩ := (nilpotent_pair V.nil V'.nil).smul (t s)
  have key : NormedSpace.exp (t s • blocks n m (V.N, V'.N)) = blocks n m (NormedSpace.exp (t s • V.N), NormedSpace.exp (t s • V'.N)) := by
    rw [← map_smul, Model.exp_eq (K := K) (by rw [← map_pow, z, map_zero]), Model.exp_eq (A := t s • V.N) (congrArg Prod.fst z),
      Model.exp_eq (A := t s • V'.N) (congrArg Prod.snd z), prod_mk_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← map_pow, ← map_smul]; rfl
  change _ = blocks n m (V.ρ w, V'.ρ w) * NormedSpace.exp (t s • blocks n m (V.N, V'.N))
  rw [key, ← map_mul, Prod.mk_mul_mk, ← h a s hs w k, ← h' a s hs w k]
  exact e w

theorem iso_sum (V : ComplexWeilDeligne x n) {U U' : ComplexWeilDeligne x m} (h : U.Iso U') : (complexWeilDeligneSum V U).Iso (complexWeilDeligneSum V U') := by
  obtain ⟨X, a, b⟩ := h
  refine ⟨Units.map ((blocks n m).toMonoidHom.comp (MonoidHom.inr _ _)) X, ?_, fun w => ?_⟩
  · exact (map_mul (blocks n m) ..).symm.trans ((congrArg _ (Prod.ext ((one_mul _).trans (mul_one _).symm) a)).trans (map_mul (blocks n m) ..))
  · exact (map_mul (blocks n m) ..).symm.trans ((congrArg _ (Prod.ext ((one_mul _).trans (mul_one _).symm) (b w))).trans (map_mul (blocks n m) ..))

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
