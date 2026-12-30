import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.GridInterpolation
import Gln.GaussianModel.QuaternionForms.Length.Matrix.Theorems

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Fintype QuaternionForms Filter Topology Matrix
open scoped BigOperators

variable {k E σ τ P : Type} [Field k] [VField E] [Algebra k E] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype P]
  {D : σ → ℕ} {f : (σ → k) → E} {W U : σ → Finset k} {s r η : ℝ}

variable (k E) in
def integralScalars : Subring k := (integers E).comap (algebraMap k E)

variable (E) in
def Nodes (S : Finset k) : Prop := ∀ a ∈ S, a ∈ integralScalars k E ∧ ∀ b ∈ S, (a - b)⁻¹ ∈ integralScalars k E

theorem Nodes.mono {S T : Finset k} (h : Nodes E S) (l : T ⊆ S) : Nodes E T := fun a m => ⟨(h a (l m)).1, fun b n => (h a (l m)).2 b (l n)⟩

def defect (s : ℝ) (a : E) : ℝ := 1 - rks s a

theorem defect_mem (s : ℝ) (a : E) : defect s a ∈ Set.Icc 0 1 := by simp [defect]

def onGrid (s : ℝ) (W : σ → Finset k) (f : (σ → k) → E) : ℝ := 𝔼 w ∈ piFinset W, defect s (f w)

theorem lagrangeBasis_mem_integers (n : ∀ i, Nodes E (W i)) {w x : σ → k} (m : w ∈ piFinset W) (h : ∀ i, x i ∈ integralScalars k E) : lag W w x ∈ integralScalars k E := by
  classical
  exact prod_mem fun i _ => prod_mem fun a l =>
    mul_mem ((n i _ (mem_piFinset.1 m i)).2 a (mem_of_mem_erase l)) (sub_mem (h i) (n i a (mem_of_mem_erase l)).1)

theorem prod_sub_ge {α : Type} (S : Finset α) (K D : α → ℕ) : (∏ i ∈ S, K i : ℝ) * (1 - ∑ i ∈ S, (D i / K i : ℝ)) ≤ ∏ i ∈ S, ((K i - D i : ℕ) : ℝ) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S _ ih =>
    simp only [prod_cons, sum_cons]
    obtain z | p := (K a).eq_zero_or_pos
    · simp [z]
    have l : (K a : ℝ) ≤ (K a - D a : ℕ) + D a := by norm_cast; omega
    have u : ∏ i ∈ S, ((K i - D i : ℕ) : ℝ) ≤ ∏ i ∈ S, (K i : ℝ) := by gcongr; omega
    have z : 0 ≤ ∏ i ∈ S, ((K i - D i : ℕ) : ℝ) := by positivity
    have e : (K a : ℝ) * (D a / K a) = D a := by field_simp
    linear_combination (K a : ℝ) * ih + (D a : ℝ) * u + (∏ i ∈ S, ((K i - D i : ℕ) : ℝ)) * l - (∏ i ∈ S, K i : ℝ) * e

theorem IsPoly.sum_defect_le (h : IsPoly D f) (n : ∀ i, Nodes E (W i)) {z : P → σ → k} {G : P → (σ → k) → k} {Δ : σ → ℕ}
    (int : ∀ p i, z p i ∈ integralScalars k E) (poly : ∀ p, IsPoly Δ (G p)) (lt : ∀ i, Δ i < #(W i)) (one : ∀ p, G p (z p) = 1)
    (zero : ∀ p q, p ≠ q → G p (z q) = 0) (pole : ∀ p x, (∀ i, x i ∈ integralScalars k E) → (-η : ℝ) ≤ v (algebraMap k E (G p x))) (s : ℝ) :
    ∑ p, defect (s + η) (f (z p)) ≤ (∏ i, #(W i) : ℝ) * (onGrid s W f + ∑ i, (D i / #(W i) : ℝ)) := by
  classical
  choose U sub size using fun i => exists_subset_card_eq (Nat.sub_le #(W i) (D i))
  have nU (i) := (n i).mono (sub i)
  have iW (w : piFinset W) (i) := (n i _ (mem_piFinset.1 w.2 i)).1
  let J : Matrix P (piFinset W) E := .of fun p w => algebraMap k E (lag W w (z p))
  let A : Matrix (piFinset W) (piFinset W) E := diagonal (f ·)
  let B : Matrix (piFinset W) (piFinset U) E := .of fun w u => algebraMap k E (lag U u w)
  let B' : Matrix P (piFinset U) E := .of fun p u => algebraMap k E (lag U u (z p))
  have rJ : Mx.rks η J = Fintype.card P := by
    refine Mx.rks_eq_rows.2 ⟨.of fun w q => algebraMap k E (G q w), ?_, Mx.le_v.2 fun w q => pole q w (iW w)⟩
    ext p q
    have := (poly q).eq_sum lt (z p)
    rw [← sum_coe_sort] at this
    simp only [smul_eq_mul] at this
    simp only [Matrix.mul_apply, J, of_apply, ← map_mul, ← map_sum, this]
    obtain rfl | ne := eq_or_ne p q
    · simp [one]
    · simp [ne, zero q p ne.symm]
  have rB : Mx.rks 0 B = Fintype.card (piFinset U) := by
    let e (u : piFinset U) : piFinset W := ⟨u, piFinset_subset _ _ sub u.2⟩
    have : B.submatrix e id = 1 := by
      ext u w
      obtain rfl | ne := eq_or_ne u w
      · simp [B, e]
      · simp [B, e, ne, lagrange_basis_of_ne u.2 (Subtype.val_injective.ne ne.symm)]
    exact (Mx.rks_le_cols ..).antisymm (by simpa only [this, Mx.rks_one, le_refl, ite_true] using Mx.rks_submatrix_le 0 B e id)
  have eq : J * A * B = diagonal (fun p => f (z p)) * B' := by
    ext p u
    have := ((isPoly_lagrange_basis u.2).smul h).eq_sum (W := W) (fun i => by
      have := Finset.card_pos.2 ⟨_, mem_piFinset.1 u.2 i⟩
      have := size i
      simp only [Pi.add_apply]; omega) (z p)
    rw [← sum_coe_sort] at this
    rw [Matrix.mul_apply]
    simpa only [A, mul_diagonal, diagonal_mul, J, B, B', of_apply, mul_assoc, ← Algebra.commutes _ (f _), ← Algebra.smul_def, smul_mul_assoc] using this
  have a := Mx.rks_sylvester η s J A
  have b := Mx.rks_sylvester (η + s) 0 (J * A) B
  have c := Mx.rks_mul_int_le (b := B') (Mx.le_v.2 fun p u => lagrangeBasis_mem_integers nU u.2 (int p)) (s + η) (diagonal fun p => f (z p))
  have d := prod_sub_ge univ (fun i => #(W i)) D
  have e : (∏ i, #(W i) : ℝ) * onGrid s W f = ∑ w : piFinset W, defect s (f w) := by
    rw [sum_coe_sort _ fun w => defect s (f w), ← Finset.card_mul_expect]; simp [onGrid]
  rw [eq, add_zero, add_comm η s, rB] at b
  rw [rJ, add_comm η s, Mx.rks_diagonal] at a
  rw [Mx.rks_diagonal] at c
  rw [mul_add, e]
  simp only [defect, sum_sub_distrib, sum_const, card_univ, card_coe, card_piFinset, size, nsmul_eq_mul, Nat.cast_prod] at a b ⊢
  linarith

theorem IsPoly.onGrid_le (h : IsPoly D f) (n : ∀ i, Nodes E (W i)) (m : ∀ i, Nodes E (U i)) (pos : ∀ i, 0 < #(W i)) (e : ∀ i, #(U i) = #(W i)) (s : ℝ) :
    onGrid s U f ≤ onGrid s W f + ∑ i, (D i / #(W i) : ℝ) := by
  have := h.sum_defect_le n (P := piFinset U) (z := Subtype.val) (G := (lag U ·)) (η := 0) (fun p i => (m i _ (mem_piFinset.1 p.2 i)).1)
    (fun p => isPoly_lagrange_basis p.2) (fun i => by have := pos i; simp only [e]; omega) (by simp) (fun p q n => lagrange_basis_of_ne q.2 (Subtype.val_injective.ne n))
    (fun p x i => by rw [neg_zero]; exact lagrangeBasis_mem_integers m p.2 i) s
  rw [add_zero, sum_coe_sort _ fun w => defect s (f w), ← Finset.card_mul_expect] at this
  simp only [card_piFinset, e, Nat.cast_prod] at this
  exact le_of_mul_le_mul_left this (prod_pos fun i _ => mod_cast pos i)

theorem IsPoly.abs_onGrid_sub (h : IsPoly D f) (n : ∀ i, Nodes E (W i)) (m : ∀ i, Nodes E (U i)) (pos : ∀ i, 0 < #(W i))
    (le : ∀ i, #(W i) ≤ #(U i)) (s : ℝ) : |onGrid s U f - onGrid s W f| ≤ ∑ i, (D i / #(W i) : ℝ) := by
  have a : onGrid s U f ≤ _ := expect_le_of_subgrids pos le fun V l e => h.onGrid_le n (fun i => (m i).mono (l i)) pos e s
  have b := expect_le_of_subgrids (F := fun w => -defect s (f w)) (a := ∑ i, (D i / #(W i) : ℝ) - onGrid s W f) pos le fun V l e => by
    have := h.onGrid_le (fun i => (m i).mono (l i)) n (fun i => e i ▸ pos i) (fun i => (e i).symm) s
    simp only [e, onGrid, expect_neg_distrib] at this ⊢
    linarith
  rw [expect_neg_distrib] at b
  change -onGrid s U f ≤ _ at b
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable (k E) in
class Roomy : Prop where
  out (n : ℕ) : ∃ S : Finset k, Nodes E S ∧ #S = n

variable [Roomy k E]

variable (k E) in
def nodes (n : ℕ) : Finset k := (Roomy.out (E := E) n).choose

theorem nodes_nodes (n) : Nodes E (nodes k E n) := (Roomy.out n).choose_spec.1
@[simp] theorem card_nodes (n) : #(nodes k E n) = n := (Roomy.out n).choose_spec.2

def gauss (s : ℝ) (f : (σ → k) → E) : ℝ := limUnder (hyperfilter ℕ) fun n => onGrid s (fun _ => nodes k E (n + 1)) f

theorem grid_nonempty (n) : (piFinset fun _ : σ => nodes k E (n + 1)).Nonempty := piFinset_nonempty.2 fun _ => Finset.card_pos.1 (by simp)

theorem tendsto_gauss (s : ℝ) (f : (σ → k) → E) : Tendsto (fun n => onGrid s (fun _ => nodes k E (n + 1)) f) (hyperfilter ℕ) (𝓝 (gauss s f)) := by
  obtain ⟨a, -, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => onGrid s (fun _ => nodes k E (n + 1)) f)
    (mem_map.2 (univ_mem' fun n => ⟨expect_nonneg fun _ _ => (defect_mem ..).1, expect_le (grid_nonempty n) fun _ _ => (defect_mem ..).2⟩))
  exact tendsto_nhds_limUnder ⟨a, h⟩

theorem gauss_nonneg (s : ℝ) (f : (σ → k) → E) : 0 ≤ gauss s f := ge_of_tendsto' (tendsto_gauss s f) fun _ => expect_nonneg fun _ _ => (defect_mem ..).1

theorem gauss_anti (f : (σ → k) → E) (l : s ≤ r) : gauss r f ≤ gauss s f :=
  le_of_tendsto_of_tendsto' (tendsto_gauss r f) (tendsto_gauss s f) fun _ => expect_le_expect fun _ _ => sub_le_sub_left (rks_mono _ l) _

theorem gauss_mul_le (s r : ℝ) (f g : (σ → k) → E) : (gauss (s + r) fun x => f x * g x) ≤ gauss s f + gauss r g :=
  le_of_tendsto_of_tendsto' (tendsto_gauss _ _) ((tendsto_gauss s f).add (tendsto_gauss r g)) fun _ => by
    simp only [onGrid, ← expect_add_distrib]
    exact expect_le_expect fun x _ => by simp only [defect]; linarith [rks_sylvester s r (f x) (g x)]

omit [DecidableEq σ] in
theorem eventually_large (L : σ → ℕ) : ∀ᶠ n in hyperfilter ℕ, ∀ i, L i ≤ #(nodes k E (n + 1)) :=
  eventually_all.2 fun i => Nat.hyperfilter_le_atTop ((eventually_ge_atTop (L i)).mono fun n h => by simp; omega)

theorem IsPoly.abs_gauss_sub (h : IsPoly D f) (n : ∀ i, Nodes E (W i)) (pos : ∀ i, 0 < #(W i)) (s : ℝ) :
    |gauss s f - onGrid s W f| ≤ ∑ i, (D i / #(W i) : ℝ) :=
  le_of_tendsto ((tendsto_gauss s f).sub_const _).abs ((eventually_large (k := k) (E := E) fun i => #(W i)).mono fun _ l => h.abs_onGrid_sub n (fun _ => nodes_nodes _) pos l s)

theorem sum_gauss_le {F : P → (σ → k) → E} {L : σ → ℕ} {a : ℝ} (pos : ∀ i, 0 < L i)
    (h : ∀ U : σ → Finset k, (∀ i, Nodes E (U i)) → (∀ i, #(U i) = L i) → ∑ p, onGrid s U (F p) ≤ a) : ∑ p, gauss s (F p) ≤ a := by
  refine le_of_tendsto (tendsto_finsetSum _ fun p _ => tendsto_gauss s (F p)) ((eventually_large (k := k) (E := E) L).mono fun n l => ?_)
  simp only [onGrid, ← expect_sum_comm] at h ⊢
  exact expect_le_of_subgrids pos l fun U sub => h U fun i => (nodes_nodes _).mono (sub i)

theorem IsPoly.abs_gauss_sub_shift (h : IsPoly D f) {x : σ → k} (int : ∀ i, x i ∈ integralScalars k E) (s : ℝ) (n : ℕ) :
    |gauss s f - onGrid s (fun _ => nodes k E (n + 1)) fun w => f (x + w)| ≤ (∑ i, D i : ℝ) / (n + 1) := by
  have := h.abs_gauss_sub (W := fun i => (nodes k E (n + 1)).map (addLeftEmbedding (x i))) (fun i => by
    simp only [Nodes, forall_mem_map, addLeftEmbedding_apply, add_sub_add_left_eq_sub]
    exact fun a m => (nodes_nodes _ a m).imp_left (add_mem (int i))) (fun i => by rw [Finset.card_map, card_nodes]; omega) s
  rw [onGrid, expect_piFinset_map] at this
  exact this.trans (by simp [sum_div])

theorem eq_of_abs_le {a b c : ℝ} (h : ∀ n : ℕ, |a - b| ≤ c / (n + 1)) : a = b :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) h))

theorem IsPoly.gauss_eq (h : IsPoly D f) {x : σ → k} (int : ∀ i, x i ∈ integralScalars k E)
    (same : ∀ n, ∃ S : Finset k, Nodes E S ∧ #S = n ∧ ∀ w : σ → k, (∀ i, w i ∈ S) → rks s (f (x + w)) = rks s (f x)) : gauss s f = defect s (f x) := by
  refine eq_of_abs_le (c := ∑ i, D i) fun n => ?_
  obtain ⟨S, nod, size, e⟩ := same (n + 1)
  have := h.abs_gauss_sub (W := fun i => S.map (addLeftEmbedding (x i))) (fun i => by
    simp only [Nodes, forall_mem_map, addLeftEmbedding_apply, add_sub_add_left_eq_sub]
    exact fun a m => (nod a m).imp_left (add_mem (int i))) (fun i => by rw [Finset.card_map]; omega) s
  have eq : (onGrid s (fun _ => S) fun w => f (x + w)) = defect s (f x) :=
    (expect_congr rfl fun w m => by rw [defect, defect, e w (mem_piFinset.1 m)]).trans
      (Finset.expect_const (s := piFinset fun _ : σ => S) (piFinset_nonempty.2 fun _ => Finset.card_pos.1 (by omega)) (defect s (f x)))
  rw [onGrid, expect_piFinset_map] at this
  rw [← eq]
  exact this.trans (by simp [sum_div, size])

theorem abs_sub_expect_le {α : Type} {S : Finset α} (n : S.Nonempty) {a b : ℝ} {F : α → ℝ} (h : ∀ x ∈ S, |a - F x| ≤ b) : |a - 𝔼 x ∈ S, F x| ≤ b := by
  simpa only [expect_sub_distrib, Finset.expect_const n] using (abs_expect_le S (a - F ·)).trans (expect_le n h)

theorem IsPoly.gauss_mulVec (h : IsPoly D f) {A : Matrix σ τ k} {B : Matrix τ σ k} (inv : A * B = 1) (a : ∀ i j, A i j ∈ integralScalars k E)
    (b : ∀ i j, B i j ∈ integralScalars k E) (s : ℝ) : (gauss s fun u => f (A *ᵥ u)) = gauss s f := by
  obtain ⟨D', g⟩ : ∃ D', IsPoly D' fun u => f (A *ᵥ u) :=
    ⟨_, h.comp (Δ := 1) (Φ := (A *ᵥ ·)) fun i => IsPoly.sum fun j _ => (IsPoly.coord (D := 1) (i := j) Nat.one_pos).const_mul (A i j)⟩
  refine eq_of_abs_le (c := ∑ i, (D' i : ℝ) + ∑ i, (D i : ℝ)) fun n => ?_
  have p := abs_sub_expect_le (grid_nonempty (k := k) (E := E) n) fun u m => h.abs_gauss_sub_shift (x := A *ᵥ u)
    (fun i => sum_mem fun j _ => mul_mem (a i j) (nodes_nodes _ _ (mem_piFinset.1 m j)).1) s n
  have q := abs_sub_expect_le (grid_nonempty (k := k) (E := E) n) fun u m => g.abs_gauss_sub_shift (x := B *ᵥ u)
    (fun i => sum_mem fun j _ => mul_mem (b i j) (nodes_nodes _ _ (mem_piFinset.1 m j)).1) s n
  simp only [onGrid, mulVec_add, mulVec_mulVec, inv, one_mulVec, add_comm (A *ᵥ _)] at p q
  rw [expect_comm, abs_sub_comm] at p
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add q p)

end FormsAsCovers.Blur.Zero
