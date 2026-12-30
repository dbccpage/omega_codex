import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Hull
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.SubsystemProducts
import Gln.GaussianModel.QuaternionForms.Length.Packing.Tensor

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix Finset MulOpposite
open Rate.Match (exists_into)
open scoped Kronecker

variable {K A α β : Type} [OpField K] [MulAction Laurent.Sym α] [Nominal α] [MulAction Laurent.Sym β] {T B : Set Site} {n : A → ℕ}

theorem exists_onto (x : α) {y : β} (o : Lies T y) (big : ¬B.Countable) : ∃ g : Laurent.Sym, g • y = y ∧ ∃ U ⊆ B, U.Countable ∧ Lies (T ∪ U) (g • x) := by
  obtain ⟨S, sub, c, l⟩ := o.exists_countable
  obtain ⟨g, fix, Y, k, h⟩ := exists_into x c big
  obtain ⟨U, le, d, m⟩ := (((k.inter k).image g).mono (h Y)).exists_countable
  exact ⟨g, l.fixed fix, U ∩ B, Set.inter_subset_right, d.mono Set.inter_subset_left, m.mono (by grind)⟩

theorem exists_on (x : α) (big : ¬B.Countable) : ∃ g : Laurent.Sym, ∃ U ⊆ B, U.Countable ∧ Lies U (g • x) := by
  obtain ⟨g, -, Y, k, h⟩ := exists_into x Set.countable_empty big
  exact ⟨g, (((k.inter k).image g).mono ((h Y).trans (by simp))).exists_countable⟩

theorem rk_blocks [Fintype A] [DecidableEq A] (p : ∀ q, Matrix (Fin (n q)) (Fin (n q)) K) : Mx.rk (blockDiagonal' p) = ∑ q, Mx.rk (p q) := by
  have e v q a : (blockDiagonal' p *ᵥ v) ⟨q, a⟩ = (p q *ᵥ (v ⟨q, ·⟩)) a := by
    rw [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single q fun r h => by simp [blockDiagonal'_apply_ne _ _ _ h.symm]]; simp [mulVec, dotProduct]
  have : Mx.img (blockDiagonal' p) = (Submodule.pi .univ fun q => Mx.img (p q)).comap (LinearEquiv.piCurry Kᵐᵒᵖ fun q (_ : Fin (n q)) => K).toLinearMap := by
    refine Submodule.ext fun v => ⟨by rintro ⟨w, rfl⟩ q -; exact ⟨_, funext fun a => (e w q a).symm⟩, fun m => ?_⟩
    choose w h using fun q => m q trivial
    exact ⟨fun x => w x.1 x.2, funext fun x => (e ..).trans (congrFun (h x.1) x.2)⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (Mx.rk_nonneg _) (sum_nonneg fun _ _ => Mx.rk_nonneg _), ENNReal.ofReal_sum_of_nonneg fun _ _ => Mx.rk_nonneg _]
  simp only [← Mx.Rk_img]
  rw [← Rk.pi, this, ← Rk.comap_eq (f := (LinearEquiv.piCurry Kᵐᵒᵖ fun q (_ : Fin (n q)) => K).toLinearMap) (LinearEquiv.surjective _)]; simp

structure RescalingMatrices (box : Finset A) (p : ∀ q, Matrix (Fin (n q)) (Fin (n q)) K) (T U : Set Site) (μ k : ℕ) where
  u : K
  (γ δ : Fin k → K)
  (v w : ∀ q, Fin μ → Fin (n q) → K)
  idem : u * u = u
  norm : (∑ q ∈ box, Mx.rk (p q)) * (μ * ‖u‖) = 1
  spans : ∑ l, γ l * u * δ l = 1
  same {q} : q ∈ box → ∀ m m' a b, v q m a * w q m' b = if m = m' then u * p q a b else 0
  other {q r} : q ≠ r → ∀ m m' a b, v q m a * w r m' b = 0
  total : ∑ q ∈ box, ∑ m, w q m ⬝ᵥ v q m = 1
  lies_u : Lies U u
  lies_γ (l) : Lies U (γ l) ∧ Lies U (δ l)
  lies_v (q m a) : Lies (T ∪ U) (v q m a) ∧ Lies (T ∪ U) (w q m a)

variable {box : Finset A} {p : ∀ q, Matrix (Fin (n q)) (Fin (n q)) K} {U : Set Site} {μ k : ℕ}

theorem rk_copies {ι κ : Type} [Fintype ι] [Fintype κ] {u : K} {P : Matrix ι κ K} (h : ∀ a b, P a b ⫫ u) :
    Mx.rk ((diagonal fun _ : Fin μ => u) ⊗ₖ P) = μ * ‖u‖ * Mx.rk P := by
  rw [Mx.rk_kronecker (Mx.diagonal_apart (Apart.symm (pi_apart.2 fun a => pi_apart.2 (h a)))), Mx.rk_diagonal]; simp

theorem exists_rescalingMatrices (idem : ∀ q, p q * p q = p q) (o : ∀ q a b, Lies T (p q a b)) (big : ¬B.Countable) (d : Disjoint T B) (lo : 1 ≤ μ * ∑ q ∈ box, Mx.rk (p q))
    (hi : μ * ∑ q ∈ box, Mx.rk (p q) ≤ k) : ∃ U ⊆ B, U.Countable ∧ Nonempty (RescalingMatrices box p T U μ k) := by
  classical
  have : NeZero k := ⟨by rintro rfl; simp at hi; linarith⟩
  obtain ⟨U, sub, c, u, γ, δ, i, e, sum, l⟩ : ∃ U ⊆ B, U.Countable ∧ ∃ (u : K) (γ δ : Fin k → K), u * u = u ∧ ‖u‖ = (μ * ∑ q ∈ box, Mx.rk (p q))⁻¹ ∧
      ∑ l, γ l * u * δ l = 1 ∧ Lies U (u, γ, δ) := by
    obtain ⟨⟨u, i, e⟩, E, -, sum, r⟩ := And.intro (exists_idempotent (R := K) (inv_nonneg.2 (zero_le_one.trans lo)) (inv_le_one_of_one_le₀ lo)) (exists_matrix_units K (Fin k))
    choose γ δ h using fun l => exists_factor (x := E l l) (y := u) (by rw [r, e, Fintype.card_fin]; gcongr)
    obtain ⟨g, U, sub, c, l⟩ := exists_on (u, γ, δ) big
    exact ⟨U, sub, c, g • u, g • γ, g • δ, by rw [← smul_mul', i], by simpa using e, by simp [← smul_mul', h, ← smul_sum, sum], l⟩
  simp only [lies_prod, lies_pi] at l
  replace e : (∑ q ∈ box, Mx.rk (p q)) * (μ * ‖u‖) = 1 := by rw [mul_left_comm, ← mul_assoc, e, mul_inv_cancel₀ (by linarith)]
  let P := blockDiagonal' fun q : box => p q
  have oP a b : Lies T (P a b) := by simp only [P, blockDiagonal'_apply]; split; exacts [o .., (lying K _).zero_mem]
  have ap a b : P a b ⫫ u := (oP a b).apart l.1 (d.mono_right sub)
  let E := (diagonal fun _ : Fin μ => u) ⊗ₖ P
  have one : Mx.rk E = 1 := by rw [rk_copies ap, rk_blocks, sum_coe_sort box fun q => Mx.rk (p q), mul_comm, e]
  have sq : E * E = E := by
    rw [← Mx.kronecker_mul _ _ (Mx.diagonal_apart (Apart.symm (pi_apart.2 fun a => pi_apart.2 (ap a)))).symm, ← blockDiagonal'_mul]; simp [i, idem, E, P]
  obtain ⟨W, V, eq, U', sub', c', l'⟩ : ∃ (W : Matrix (Fin 1) (Fin μ × Σ q : box, Fin (n q)) K) (V : Matrix (Fin μ × Σ q : box, Fin (n q)) (Fin 1) K),
      V * W = E ∧ ∃ U' ⊆ B, U'.Countable ∧ Lies (T ∪ U ∪ U') (V, W) := by
    obtain ⟨W, V, eq⟩ := Model.exists_compress (n := 1) sq (by simp [one])
    obtain ⟨g, fix, h⟩ := exists_onto (V, W) (y := E) (T := T ∪ U) (lies_pi.2 fun a => lies_pi.2 fun b => (lying K _).mul_mem
      (by rw [diagonal_apply]; split; exacts [l.1.mono Set.subset_union_right, zero_mem _]) ((oP ..).mono Set.subset_union_left)) big
    exact ⟨g • W, g • V, by rw [← fix, ← eq]; ext i j; change ∑ k, g • V i k * g • W k j = g • ∑ k, V i k * W k j; simp, h⟩
  have inv : (W * V) 0 0 = 1 := by
    have unit : IsUnit ((W * V) 0 0) := isUnit_iff_rank.2 <| le_antisymm (by simpa using rank_mul_le_left (1 : K) _) <| by
      rw [← one, ← sq, ← eq, ← Matrix.mul_assoc, Matrix.mul_assoc V]
      exact ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)).trans (by simpa using Mx.rk_le_sum (W * V))
    have h : W * V * (W * V) * (W * V) = W * V * (W * V) := by simpa only [← eq, Matrix.mul_assoc] using congrArg (W * · * V) sq
    generalize W * V = Z at h unit
    exact (unit.mul unit).mul_left_cancel (by simpa [mul_apply] using congrFun₂ h 0 0)
  have entry a b : V a 0 * W 0 b = E a b := by simpa [mul_apply] using congrFun₂ eq a b
  rw [lies_prod, Set.union_assoc] at l'
  refine ⟨U ∪ U', Set.union_subset sub sub', c.union c', u, γ, δ, fun q m a => if h : q ∈ box then V (m, ⟨⟨q, h⟩, a⟩) 0 else 0,
    fun q m a => if h : q ∈ box then W 0 (m, ⟨⟨q, h⟩, a⟩) else 0, i, e, sum, fun h m m' a b => by simp [h, entry, E, P, diagonal_apply], fun ne m m' a b => ?_, ?_,
    l.1.mono Set.subset_union_left, fun j => ⟨(l.2.1 j).mono Set.subset_union_left, (l.2.2 j).mono Set.subset_union_left⟩, fun q m a => ?_⟩
  · split_ifs <;> simp [entry, E, P, blockDiagonal'_apply, ne]
  · rw [← inv, mul_apply, Fintype.sum_prod_type, ← sum_coe_sort, sum_comm]; simp [Fintype.sum_sigma, dotProduct]
  · split; exacts [⟨(Lies.apply l'.1 _).apply _, (Lies.apply l'.2 _).apply _⟩, ⟨(lying K _).zero_mem, (lying K _).zero_mem⟩]

theorem mulVec_left {ι κ : Type} [Fintype κ] {P : Matrix ι κ K} {c : K} (h : ∀ a b, P a b ⫫ c) (v : κ → K) : P *ᵥ (c • v) = c • (P *ᵥ v) := by
  ext; simp [mulVec, dotProduct, mul_sum, (h ..).commute.left_comm]

namespace RescalingMatrices
variable (Z : RescalingMatrices box p T U μ k) {q r : A} {x y : K}

def of (q r : A) (P : Matrix (Fin (n r)) (Fin (n q)) K) : K := ∑ m, Z.w r m ⬝ᵥ P *ᵥ Z.v q m

def part (q : A) (m : Fin μ) (x : K) : Fin (n q) → K := op x • Z.v q m

theorem part_mul (q m) : Z.part q m (x * y) = op y • Z.part q m x := mul_smul (op y) (op x) _

theorem part_sum {ι : Type} (s : Finset ι) (f : ι → K) (q m) : Z.part q m (∑ i ∈ s, f i) = ∑ i ∈ s, Z.part q m (f i) := by simp [part, sum_smul]

theorem ext (h : ∀ q ∈ box, ∀ m, Z.part q m x = Z.part q m y) : x = y := by
  have e x : x = ∑ q ∈ box, ∑ m, Z.w q m ⬝ᵥ Z.part q m x := by simp [part, ← sum_mul, Z.total]
  rw [e x, e y]; exact sum_congr rfl fun q k => by simp only [h q k]

theorem part_other (h : q ≠ r) (m m' v) : Z.part q m (Z.w r m' ⬝ᵥ v) = 0 := by
  ext a; change Z.v q m a * _ = 0; simp [dotProduct, mul_sum, ← mul_assoc, Z.other h]

theorem part_same (h : q ∈ box) (m m' v) : Z.part q m (Z.w q m' ⬝ᵥ v) = if m = m' then Z.u • (p q *ᵥ v) else 0 := by
  ext a; change Z.v q m a * _ = _; split <;> simp [dotProduct, mulVec, mul_sum, ← mul_assoc, Z.same h, *]

theorem part_of_other {q' P} (h : q' ≠ r) (m) : Z.part q' m (Z.of q r P) = 0 := by simp [of, part_sum, Z.part_other h]

theorem smul_v (h : q ∈ box) (m) : Z.u • Z.v q m = Z.v q m := by
  have e : Z.v q m = Z.u • (p q *ᵥ Z.v q m) := by
    have := congrArg (Z.part q m) Z.total
    rw [part_sum, sum_eq_single_of_mem q h fun r _ n => by simp [part_sum, Z.part_other n.symm], part_sum] at this
    simp only [Z.part_same h] at this; simpa [part] using this.symm
  rw [e, smul_smul, Z.idem]

variable {P : Matrix (Fin (n r)) (Fin (n q)) K} (a : q ∈ box) (b : r ∈ box) (ap : ∀ a b, P a b ⫫ Z.u) (l : p r * P = P)
include a b ap l

theorem part_of (m) : Z.part r m (Z.of q r P) = P *ᵥ Z.v q m := by simp [of, part_sum, Z.part_same b, l, ← mulVec_left ap, Z.smul_v a]

theorem norm_of (e : P * p q = P) : (∑ q ∈ box, Mx.rk (p q)) * ‖Z.of q r P‖ = Mx.rk P := by
  suffices Mx.rk (.of fun _ _ : Unit => Z.of q r P) = Mx.rk ((diagonal fun _ : Fin μ => Z.u) ⊗ₖ P) by
    simp only [Mx.rk_unit, of_apply, rkOf_field, rk_copies ap] at this; rw [this, ← mul_assoc, Z.norm, one_mul]
  have le {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (X : Matrix ι' ι K) {Y : Matrix ι κ K} (W : Matrix κ κ' K) {V} (h : X * Y * W = V) :
      Mx.rk V ≤ Mx.rk Y := h ▸ (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
  refine (le (.of fun _ x => Z.w r x.1 x.2) (.of fun x _ => Z.v q x.1 x.2) ?_).antisymm (le (.of fun x _ => Z.v r x.1 x.2) (.of fun _ x => Z.w q x.1 x.2) ?_) <;> ext x y
  · have h m : P *ᵥ Z.v q m = Z.u • (P *ᵥ Z.v q m) := by rw [← mulVec_left ap, Z.smul_v a]
    rw [Matrix.mul_assoc, of_apply, of]
    simp +singlePass only [h]
    simp [mul_apply, Fintype.sum_prod_type, diagonal_apply, dotProduct, mulVec, mul_sum, mul_assoc]
  · have h : Z.v r x.1 x.2 * Z.of q r P = _ := congrFun (Z.part_of a b ap l x.1) x.2
    conv_rhs => rw [← e]
    simp only [mul_apply, of_apply, h, Fintype.sum_unique]
    by_cases k : x.1 = y.1 <;> simp [k, mul_apply, mulVec, dotProduct, sum_mul, mul_sum, mul_assoc, Z.same a, (ap ..).commute.left_comm]

end RescalingMatrices
end FormsAsCovers.Summit.Transport.Seeds
