import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.LongProducts

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology
open QuaternionForms hiding red ulim
open Real (exp)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n) {A : Set (Label n)} {δ w : ℝ} {b : S.R} {B : Set S.R}

def tensorPowerCombinations (fr : Frame) (B : Set S.R) : ℕ → AddSubgroup S.R
  | 0 => S.sec 0
  | k + 1 => .closure (fresh fr k '' B * tensorPowerCombinations fr B k)

def vanishing (A : Set (Label n)) (r : ℝ) : AddSubgroup S.R where
  carrier := {f | S.Nearly A r 0 f}
  zero_mem' := .of_norm (by simp)
  add_mem' x y := by simpa using Pair.Nearly.add x y
  neg_mem' := .neg

def mixed (fr : Frame) (A : Set (Label n)) (δ : ℝ) (b : S.R) : ℕ → ℝ → AddSubgroup S.R
  | 0, r => S.vanishing A r
  | k + 1, r => (mixed fr A δ b k r).map (.mulLeft (fresh fr k b)) ⊔ mixed fr A δ b k (δ + r)

variable {S} {fr : Frame}

theorem mul_mem_mixed {θ r : ℝ} {x u : S.R} {k j : ℕ} (l : k ≤ j) (h : S.Nearly A θ 0 x) (m : u ∈ S.mixed fr A δ b k r) :
    fresh fr j x * u ∈ S.mixed fr A δ b k (θ + r) := by
  induction k generalizing r u with
  | zero => exact ((h.move _).mul m).mono le_rfl (by simp)
  | succ k i =>
    obtain ⟨_, ⟨u, p, rfl⟩, v, q, rfl⟩ := AddSubgroup.mem_sup.1 m
    rw [mul_add, AddMonoidHom.coe_mulLeft, (fresh_apart_fresh fr (by omega) x b).comm.left_comm]
    exact AddSubgroup.add_mem_sup ⟨_, i (by omega) p, rfl⟩ (add_left_comm θ δ r ▸ i (by omega) q)

theorem tensorPowerCombinations_le (h : ∀ x ∈ B, ∃ p ∈ S.poly, S.Nearly A δ 0 (x - b * p)) (k) : S.tensorPowerCombinations fr B k ≤ S.mixed fr A δ b k 0 := by
  induction k with
  | zero => exact fun _ m => .of_poly (S.poly_mem m)
  | succ k i =>
    refine (AddSubgroup.closure_le _).2 (Set.mul_subset_iff.2 (Set.forall_mem_image.2 fun x m u l => ?_))
    obtain ⟨p, poly, near⟩ := h x m
    exact AddSubgroup.mem_sup.2 ⟨_, ⟨_, zero_add (0 : ℝ) ▸ mul_mem_mixed le_rfl (.of_poly poly) (i l), rfl⟩, _, mul_mem_mixed le_rfl near (i l),
      by simp [sub_mul, mul_assoc]⟩

theorem tail_mixed {l μ r γ : ℝ} (h : S.Damps A l μ b) (le : μ ≤ l * δ) {k : ℕ} {c u : S.R} (m : u ∈ S.mixed fr A δ b k r) (t : S.Tail A l (exp γ) c)
    (apart : ∀ j < k, c ⫫ fresh fr j b) : S.Tail A l (exp (γ + k - μ * k - l * r)) (c * u) := by
  induction k generalizing r u c γ with
  | zero => exact fun s => ((t (s - r)).mul m).mono (by simp) (by simp only [add_zero, ← Real.exp_add]; gcongr exp ?_; push_cast; linarith)
  | succ k i =>
    obtain ⟨_, ⟨u, p, rfl⟩, v, q, rfl⟩ := AddSubgroup.mem_sup.1 m
    rw [mul_add c, AddMonoidHom.coe_mulLeft, ← mul_assoc]
    exact ((i p (h.fresh t (apart k k.lt_succ_self)) fun j l => mul_apart (apart j (by omega)) (fresh_apart_fresh fr l.ne' ..)).add
      (i q t fun j l => apart j (by omega))).mono (Pair.exp_add_exp_le (by push_cast; linarith) (by push_cast; linarith))

theorem nearly_combos (pw : 0 < w) (pδ : 0 < δ) (poly : b ∈ S.poly) (near : S.Nearly A δ (exp (-(2 / w) - 1)) b)
    (h : ∀ x ∈ B, ∃ p ∈ S.poly, S.Nearly A δ 0 (x - b * p)) {u : ℕ → S.R} (m : ∀ k, u k ∈ S.tensorPowerCombinations fr B k) :
    ∀ᶠ κ in Model.slow, S.Nearly A ((1 - w) * δ) 0 (S.shrink κ u) := by
  have p : 0 < (2 / w + 1) / δ := by positivity
  refine shrink_nearly p fun k => one_mul (u k) ▸ (tail_mixed (γ := 0) (near.damps_of_small poly pδ (by positivity)) (by simp [pδ.ne']) (tensorPowerCombinations_le h k (m k))
    (.one p.le (by simp)) fun _ _ => one_apart).mono (Real.exp_le_exp.2 ?_)
  rw [show (2 / w + 1) / δ * ((1 - w) * δ) = 2 / w - 1 - w by field_simp; ring]
  linarith [show 0 ≤ w * k by positivity]

end FormsAsCovers.Blur.Diagonal.Square
