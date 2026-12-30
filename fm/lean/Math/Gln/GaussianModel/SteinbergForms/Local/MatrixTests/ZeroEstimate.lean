import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.PolynomialNodes
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.DirectSums

noncomputable section

namespace SteinbergForms.Local.Lengths

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Polynomial
open Lagrange (nodal)
open SteinbergRankThree.Datum (ℓ)
open Finset (univ)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J l m n : Type} {κ : σ → Type} {ρ : J → σ → Type} {𝕜 : Coef}
  {h t θ A B γ T : ℝ}

def many (h : ℝ) (i : σ) : ℕ := ⌊h * σ.N i⌋₊ + 1

instance hasChart_many {h : ℝ} : HasChart fun i : σ => Fin (many h i) :=
  ⟨(((Scale.Poly.const ⌈h⌉₊).mul .N).add (.const 1)).mono (.of_forall fun i => by
    rw [Fintype.card_fin]; refine Nat.succ_le_succ (Nat.floor_le_of_le (R := ℝ) ?_); push_cast; gcongr; exact Nat.le_ceil h), .of_forall fun _ => ⟨0, Nat.succ_pos _⟩⟩

omit [SteinbergRankThree.Datum] in
theorem many_le (p : 0 < h) : ∀ᶠ i : σ in σ.𝒰, many h i ≤ 2 * h * σ.N i :=
  ((σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 1).mono fun i l => by rw [many]; push_cast; linarith [Nat.floor_le (zero_le_one.trans l)]

theorem small_le_pow {i : σ} {x : ℝ} {k : ℕ} (p : 0 ≤ A) (l : (ℓ : ℝ) ^ (-A) ≤ x) (e : k ≤ t * σ.N i) : small (A * t) i ≤ x ^ k := by
  grw [← l, ← Real.rpow_mul_natCast ell_pos.le]; exact Real.rpow_le_rpow_of_exponent_le ell_gt.le (by nlinarith)

def valueAt (P : Matrix m n 𝕜.int[X]) (x : 𝕜.int) : Matrix m n Cl := .of fun u v => ((P u v).eval x).1

def modulo (P : Matrix m n 𝕜.int[X]) (Φ : 𝕜.int[X]) (g : l → 𝕜.int[X]) (c : l → n) : Matrix (ℕ × m) l Cl :=
  .of fun u e => ((g e * P u.2 (c e) %ₘ Φ).coeff u.1).1

theorem entries_valueAt (P : Matrix m n 𝕜.int[X]) (x) : Entries 𝕜.int (valueAt P x) := fun _ _ => Subtype.prop _

open Classical in
def values {α : Type} (u : α → 𝕜.int) (g : l → 𝕜.int[X]) (c : l → n) (k : α) : Matrix n l Cl := .of fun v e => if v = c e then ((g e).eval (u k)).1 else 0

theorem approxKernel_modulo_nodal {α : Type} [Fintype α] [DecidableEq α] [Fintype l] [Fintype n] {P : Matrix m n 𝕜.int[X]} {u : α → 𝕜.int} {g} {c : l → n} {Δ r : ℝ} {v}
    (p : 0 < Δ) (q : 0 ≤ r) (h : ∀ k, Δ ≤ ‖((nodal (univ.erase k) u).eval (u k)).1‖) (d : ∀ k, ApproxAnnihilates (valueAt P (u k)) (Δ * r) (values u g c k *ᵥ v)) :
    ApproxAnnihilates (modulo P (nodal univ u) g c) r v := fun x => by
  classical
  obtain ⟨w, a, e⟩ := exists_weights p h x.1
  convert Adic.norm_dotProduct_le (by positivity) (by positivity) a (d · x.2) using 2
  · simp only [mulVec_mulVec]
    simp only [mulVec, dotProduct, modulo, of_apply, e, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
    simp [Matrix.mul_apply, values, valueAt]; ring
  · field_simp

theorem piece_le [Fintype l] {P : Matrix m n 𝕜.int[X]} {ψ Φ F G : 𝕜.int[X]} {π x : 𝕜.int} {q L : ℕ} (h : ψ.Monic) (k : Φ.Monic) (e : F * ψ ^ L + G * C π = Φ)
    (b : q < L) (z : ψ.eval x = 0) {g f : l → 𝕜.int[X]} {c : l → n} {v : l → Cl} {r} (o : ‖v‖ ≤ 1) (s : ‖π.1‖ ≤ r) (y : ∀ e, v e = 0 ∨ g e = ψ ^ q * f e)
    (d : ApproxAnnihilates (modulo P Φ g c) r v) (u) : ‖∑ e, ((f e * P u (c e)).eval x).1 * v e‖ ≤ r := by
  obtain ⟨S, w, e⟩ := exists_piece h k e b z
  choose E e using e
  have p := (norm_nonneg _).trans s
  have : ∑ e, ((f e * P u (c e)).eval x).1 * v e = π.1 * ((fun e => (E (f e * P u (c e))).1) ⬝ᵥ v) + ∑ d ∈ S, (w d).1 * (modulo P Φ g c *ᵥ v) (d, u) := by
    simp only [mulVec, dotProduct, Finset.mul_sum, modulo, of_apply]
    rw [Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_add_of_sub_eq (e _)]
    obtain y | y := y k <;> simp [y, add_mul, Finset.sum_mul, mul_assoc]
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((norm_mul_le_of_le s (dot_le zero_le_one (fun _ => (E _).2.2) (le_one_iff.1 o))).trans_eq (mul_one r))
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun k _ => (norm_mul_le_of_le (r₁ := 1) (w k).2.2 (d _)).trans_eq (one_mul r)))

variable [Finite J] [∀ i, Fintype (κ i)] (Y : J → K.Sub Unit)

def thick (h : ℝ) (a : ℕ → ∀ j i, Matrix (ρ j i) (κ i) Cl) (θ : ℝ) : ℝ :=
  test (ρ := fun j i => Fin (many h i) × ρ j i) (κ := fun i => Fin (many h i) × κ i) (fun j i => blocks fun k => a k j i) Y θ

variable [HasChart κ] (P : ∀ j i, Matrix (ρ j i) (κ i) 𝕜.int[X]) {x r w η c : 𝕜.int} {M L D : ℕ}

def stair {n : ℕ} (x r : 𝕜.int) (q : ℕ) (k : Fin n) : 𝕜.int[X] :=
  (nodal univ fun j : Fin n => x + r * j.1) ^ q * nodal (univ.erase k) fun j => x + r * j.1

def node (M n : ℕ) : Fin M × Fin n ≃ Fin (n * M) := (Equiv.prodComm ..).trans finProdFinEquiv

variable (h x r w η M) in
def merged (j : J) (i : σ) : Matrix (ℕ × ρ j i) (Fin M × Fin (many h i) × κ i) Cl :=
  modulo (P j i) (nodal univ fun k => w + η * (node M (many h i) k).1) (fun e => stair x r e.1 e.2.1) (·.2.2)

theorem isInt_merged (j) : IsInt (merged h P x r w η M j) := ⟨𝕜, fun _ _ _ => Subtype.prop _⟩

theorem merged_le [NeZero M] (p : 0 < h) (a : 0 ≤ A) (l : (ℓ : ℝ) ^ (-A) ≤ ‖η.1‖ / ℓ) (o : 0 < θ)
    (b : ∑ q : Fin M, thick Y h (fun k j i => valueAt (P j i) (w + η * (q + M * k : ℕ))) θ ≤ M * T) :
    test (merged h P x r w η M) Y θ ≤ T + A * (2 * h * M) / θ := by
  let f (q : Fin M) (j i) : Matrix (Fin (many h i) × ρ j i) (Fin (many h i) × κ i) Cl := blocks fun k => valueAt (P j i) (w + η * (node M _ (q, k)).1)
  have k (q j) : IsInt (f q j) := ⟨𝕜, fun i => entries_blocks fun _ => entries_valueAt _ _⟩
  have s : length (fun j i => blocks (f · j i)) Y θ ≤ T * θ := le_of_mul_le_mul_left ((length_blocks Y k).trans_le
    (by rw [Fintype.card_fin, ← mul_assoc, ← div_le_iff₀ o, Finset.sum_div]; exact b)) (Nat.cast_pos.2 Fintype.card_pos)
  have := length_le_mul (C := 1) (θ := θ) (θ' := θ - A * (2 * h * M)) Y (fun j => isInt_blocks (k · j)) (b := merged h P x r w η M) (isInt_merged P)
    (φ := fun i => of fun u => values (𝕜 := 𝕜) (fun k : Fin M × Fin (many h i) => w + η * ((node M _ k).1 : 𝕜.int)) (fun e => stair x r e.1 e.2.1) (·.2.2) (u.1, u.2.1) u.2.2)
    ⟨𝕜, fun i u v => by simp only [values, of_apply]; split_ifs <;> simp⟩ (by simp) fun j => (many_le p).mono fun i m v _ d =>
      approxKernel_modulo_nodal (small_gt (A * (2 * h * M)) i) (small_gt ..).le
        (fun k => (small_le_pow a l (by push_cast; grw [m]; linarith)).trans (le_norm_nodal _ w η k))
        fun k => by rw [small_mul, add_sub_cancel]; exact approxKernel_blocks_iff.1 (approxKernel_blocks_iff.1 d k.1) k.2
  rw [test, div_le_iff₀ o, add_mul, div_mul_cancel₀ _ o.ne']
  linarith [length_le_add (merged h P x r w η M) Y (sub_le_self θ (show 0 ≤ A * (2 * h * M) by positivity))]

theorem le_merged [NeZero M] (p : 0 < h) (b : 0 ≤ B) (l : (ℓ : ℝ) ^ (-B) ≤ ‖r.1‖ / ℓ) (g : 0 ≤ γ) (n : ‖c.1‖ ≤ (ℓ : ℝ) ^ (-γ)) (d : c ∣ x ∧ c ∣ r ∧ c ∣ w ∧ c ∣ η)
    (e : L + D = M) (o : 0 < t) (s : t ≤ γ * D * h) :
    thick Y h (fun k j i => valueAt (P j i) (x + r * k)) t ≤ test (merged h P x r w η M) Y t + D / M + B * (2 * h) / t := by
  let f (j i) : Matrix (Fin (many h i) × ρ j i) (Fin (many h i) × κ i) Cl := blocks fun k => valueAt (P j i) (x + r * k.1)
  have key := sum_le_length (θ := t) (θ' := t - B * (2 * h)) (a := merged h P x r w η M) (b := fun _ => f) Y {q | q.1 < L} (isInt_merged P)
    (fun _ j => ⟨𝕜, fun i => entries_blocks fun _ => entries_valueAt _ _⟩) fun q m j => (many_le p).mono fun i a v o z k => approxKernel_blocks_iff.2 fun y u => by
      obtain ⟨F, G, e⟩ := exists_nodal_eq (c := c) (u := fun k => w + η * (node M (many h i) k).1) (x := fun k : Fin (many h i) => x + r * k.1) (L := L)
        (j := D * many h i) (fun _ => d.2.2.1.add (d.2.2.2.mul_right _)) (fun _ => d.1.add (d.2.1.mul_right _)) (by simp [← e, add_mul])
      have s : ‖(c ^ (D * many h i)).1‖ ≤ small t i := by
        grw [Subring.coe_pow, norm_pow, n, ← Real.rpow_mul_natCast ell_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le ell_gt.le ?_
        simp only [neg_mul, neg_le_neg_iff, many]; push_cast
        grw [s, ← Nat.lt_floor_add_one]; linarith
      have k := piece_le Lagrange.nodal_monic Lagrange.nodal_monic e (Finset.mem_filter.1 m).2 (Lagrange.eval_nodal_at_node (Finset.mem_univ y))
        (f := fun e => stair x r (e.1 - q) e.2.1) o s (fun e => (lt_or_ge e.1 q).imp (z e) fun l => by
          rw [stair, stair, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' l]) k u
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single q fun q' n => Finset.sum_eq_zero fun e _ => n.lt_or_gt.elim (fun l => by simp [z (q', e) l]) fun l => by
          simp [stair, Lagrange.eval_nodal_at_node (v := fun j : Fin _ => x + r * j.1) (Finset.mem_univ y), Nat.sub_ne_zero_of_lt l],
        Fintype.sum_prod_type, Fintype.sum_eq_single y fun y' n => by
          simp [stair, Lagrange.eval_nodal_at_node (v := fun j : Fin _ => x + r * j.1) (show y ∈ univ.erase y' by simp [n.symm])]] at k
      simp only [stair, Nat.sub_self, pow_zero, one_mul, eval_mul, Subring.coe_mul, mul_assoc, ← Finset.mul_sum, norm_mul] at k
      rw [← mul_le_mul_iff_right₀ (small_gt (B * (2 * h)) i), small_mul, add_sub_cancel]
      exact (mul_le_mul_of_nonneg_right ((small_le_pow b l a).trans (le_norm_nodal (.refl _) x r y)) (norm_nonneg _)).trans k
  simp only [Finset.sum_const, Fin.card_filter_val_lt, min_eq_right (show L ≤ M by omega), nsmul_eq_mul, Fintype.card_fin] at key
  have z : 0 ≤ B * (2 * h) := by positivity
  have u := mul_le_mul_of_nonneg_left (length_le_add f Y (sub_le_self t z)) L.cast_nonneg
  have v := mul_le_mul_of_nonneg_left (length_le (a := f) (Y := Y) o.le) D.cast_nonneg
  have : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  change length f Y t / t ≤ _
  rw [test]
  generalize length (merged h P x r w η M) Y t = X at key
  field_simp
  rw [← e, Nat.cast_add] at key ⊢
  nlinarith [mul_nonneg z D.cast_nonneg]

end SteinbergForms.Local.Lengths
