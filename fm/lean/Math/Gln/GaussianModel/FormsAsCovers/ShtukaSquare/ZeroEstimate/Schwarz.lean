import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.GaussPointDivisors

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Fintype QuaternionForms Matrix
open scoped BigOperators

variable {k E R ι P : Type} [Field k] [VField E] [Algebra k E] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype P]

def IsSimple (M : ℕ) (a : P → ι → R) : Prop := ∃ t : P → ι → (ι → R) × R, t.Injective ∧ (∀ i, (Set.range (t · i)).ncard ≤ M) ∧
  ∀ p, IsUnit (Matrix.of fun i => (t p i).1) ∧ ∀ i, (t p i).1 ⬝ᵥ a p + (t p i).2 = 0 ∧ ∀ q, t q i ≠ t p i → IsUnit ((t q i).1 ⬝ᵥ a p + (t q i).2)

theorem isSimple_box {F : Type} [Field F] {a : P → ι → F} {M} (inj : a.Injective) (h : ∀ i, (Set.range (a · i)).ncard ≤ M) : IsSimple M a := by
  refine ⟨fun p i => (Pi.single i 1, -a p i), fun p q e => inj (funext fun i => by simpa using congrFun e i), fun i => le_trans ?_ (h i),
    fun p => ⟨?_, fun i => ⟨by simp, fun q n => ?_⟩⟩⟩
  · rw [Set.range_comp' (fun x => (Pi.single i 1, -x)) (a · i)]
    exact Set.ncard_image_le
  · convert isUnit_one (M := Matrix ι ι F)
    ext i j; simp [one_apply, Pi.single_apply, eq_comm]
  · simpa [add_neg_eq_zero, eq_comm] using n.symm

theorem le_v_prod {α : Type} {S : Finset α} {g : α → k} {r : ℝ} (h : ∀ a ∈ S, r ≤ v (algebraMap k E (g a))) :
    (#S * r : ℝ) ≤ v (algebraMap k E (∏ a ∈ S, g a)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S _ ih =>
    rw [prod_cons, map_mul]
    exact le_v_mul_of_le (h a (by simp)) (ih fun b m => h b (by simp [m])) (by rw [card_cons]; push_cast; linarith)

variable [Roomy k E] [Nonempty ι] {f : (ι → k) → E} {D M : ℕ} {a : P → ι → R} {φ : R →+* k} {ϖ : k} {θ η : ℝ}

local notation "m" => Fintype.card ι

theorem IsPoly.schwarz_nat (h : IsPoly (fun _ => D) f) (simple : IsSimple M a) (M0 : 0 < M) (int : ∀ x, φ x ∈ integralScalars k E)
    (deep : Within θ θ (algebraMap k E ϖ)) (θ0 : 0 < θ) (l : ℕ) (s : ℝ) :
    ∑ p, (gauss (s + m * (l * θ)) fun u => f (φ ∘ a p + ϖ • u)) ≤ (m * M) ^ m * (gauss s f + 2 * D / (M * (l + 1))) := by
  classical
  obtain ⟨t, inj, few, ht⟩ := simple
  choose A inv using fun p => isUnit_iff_exists.1 (ht p).1
  have ϖ0 : ϖ ≠ 0 := fun e => by simpa [e] using deep.unit
  have ϖi : ϖ ∈ integralScalars k E := le_v_of_le deep.le θ0.le
  have vinv {x : k} {r r' : ℝ} (w : Within r r' (algebraMap k E x)) : x ≠ 0 ∧ (-r' : ℝ) ≤ v (algebraMap k E x⁻¹) := by
    have n : x ≠ 0 := fun e => by simpa [e] using w.unit
    exact ⟨n, Valued.Basic.inverse_eq (a := algebraMap k E x) (b := algebraMap k E x⁻¹) (by rw [← map_mul]; simp [n]) ▸ w.inv⟩
  let ℓ (c : (ι → R) × R) (x : ι → k) := φ ∘ c.1 ⬝ᵥ x + φ c.2
  have ℓp (c) : IsPoly 1 (ℓ c) := (IsPoly.sum fun j _ => (IsPoly.coord (D := 1) (i := j) Nat.one_pos).const_mul _).add (.const _)
  have dot (c : ι → R) {x : ι → k} (h : ∀ i, x i ∈ integralScalars k E) : φ ∘ c ⬝ᵥ x ∈ integralScalars k E := sum_mem fun j _ => mul_mem (int _) (h j)
  have ℓi (c) {x : ι → k} (h : ∀ i, x i ∈ integralScalars k E) : ℓ c x ∈ integralScalars k E := add_mem (dot _ h) (int _)
  let pt (p) (u : ι → k) := φ ∘ a p + ϖ • (A p).map φ *ᵥ u
  have val (c p u) : ℓ c (pt p u) = φ (c.1 ⬝ᵥ a p + c.2) + ϖ * (φ ∘ c.1 ⬝ᵥ (A p).map φ *ᵥ u) := by
    simp only [ℓ, pt, dotProduct_add, dotProduct_smul, map_add, RingHom.map_dotProduct, smul_eq_mul]; ring
  have chart (p u) : (fun i => ϖ⁻¹ * ℓ (t p i) (pt p u)) = u := funext fun i => by
    rw [val, ((ht p).2 i).1, map_zero, zero_add, inv_mul_cancel_left₀ ϖ0]
    change ((Matrix.of fun i => (t p i).1).map φ *ᵥ (A p).map φ *ᵥ u) i = _
    rw [mulVec_mulVec, ← Matrix.map_mul, (inv p).1]; simp
  let H (p i) := (univ.image (t · i)).erase (t p i)
  have far {p i c} (mem : c ∈ H p i) {u : ι → k} (hu : ∀ i, u i ∈ integralScalars k E) {b} (hb : b ∈ integralScalars k E) :
      ℓ c (pt p u) - ϖ * b ≠ 0 ∧ (ℓ c (pt p u) - ϖ * b)⁻¹ ∈ integralScalars k E := by
    obtain ⟨q, -, rfl⟩ := mem_image.1 (mem_of_mem_erase mem)
    obtain ⟨y, e⟩ := (((ht p).2 i).2 q (ne_of_mem_erase mem)).exists_right_inv
    refine (vinv (r := 0) (r' := 0) ?_).imp_right fun h => by rwa [neg_zero] at h
    rw [val, add_sub_assoc, ← mul_sub, map_add (algebraMap k E), map_mul]
    exact (within_of_mul_eq_one (s := 0) (s' := 0) (b := algebraMap k E (φ y)) (by rw [← map_mul, ← map_mul, e]; simp) (int _) (by rw [neg_zero]; exact int y)).add
      ((EReal.coe_lt_coe θ0).trans_le (deep.le.trans (v_le_mul_right (sub_mem (dot _ fun j => dot (A p j) hu) hb : _ ∈ integralScalars k E) _)))
  have turn (p r) : (gauss r fun u => f (φ ∘ a p + ϖ • u)) = gauss r fun u => f (pt p u) :=
    ((h.comp (Δ := 1) (Φ := fun u => φ ∘ a p + ϖ • u) fun i => (IsPoly.const _).add ((IsPoly.coord (D := 1) (i := i) Nat.one_pos).const_mul ϖ)).gauss_mulVec
      (A := (A p).map φ) (B := (Matrix.of fun i => (t p i).1).map φ) (by rw [← Matrix.map_mul, (inv p).2]; simp) (fun _ _ => int _) (fun _ _ => int _) r).symm
  simp only [turn]
  refine sum_gauss_le (L := fun _ => l + 1) (by simp) fun U nU size => ?_
  have iU (u : piFinset U) (i) := (nU i _ (mem_piFinset.1 u.2 i)).1
  have m0 : 0 < m := Fintype.card_pos
  have cH (p i) : #(H p i) ≤ M - 1 := by
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ p))]
    exact Nat.sub_le_sub_right (by simpa [← Set.ncard_coe_finset] using few i) 1
  have := h.sum_defect_le (W := fun _ => nodes k E (m * (M * (l + 1)))) (fun _ => nodes_nodes _) (P := P × piFinset U) (z := fun p => pt p.1 p.2)
    (G := fun p x => (lag U p.2 fun i => ϖ⁻¹ * ℓ (t p.1 i) x) * ∏ i, ∏ c ∈ H p.1 i, ∏ b ∈ U i, (ℓ c (pt p.1 p.2) - ϖ * b)⁻¹ * (ℓ c x - ϖ * b))
    (Δ := fun _ => m * (l + (M - 1) * (l + 1))) (η := m * (l * θ)) (fun p i => add_mem (int _) (mul_mem ϖi (dot (A p.1 i) (iU p.2)))) ?_ ?_ ?_ ?_ ?_ s
  · have e (p r) : ∑ u : piFinset U, defect r (f (pt p u)) = (l + 1) ^ m * onGrid r U fun u => f (pt p u) := by
      rw [sum_coe_sort _ fun u => defect r (f (pt p u)), ← Finset.card_mul_expect]; simp [onGrid, size]
    simp only [sum_prod_type, e, ← mul_sum, card_nodes, prod_const, sum_const, card_univ, nsmul_eq_mul] at this
    have b := (abs_le.1 (h.abs_gauss_sub (W := fun _ => nodes k E (m * (M * (l + 1)))) (fun _ => nodes_nodes _) (fun _ => by rw [card_nodes]; positivity) s)).1
    simp only [card_nodes, sum_const, card_univ, nsmul_eq_mul] at b
    have c : (m : ℝ) * (D / (m * (M * (l + 1)) : ℕ)) = D / (M * (l + 1)) := by push_cast; field_simp
    rw [c] at this b
    refine le_of_mul_le_mul_left (this.trans ?_) (by positivity)
    rw [← mul_assoc ((l + 1 : ℝ) ^ m), ← mul_pow, show (l + 1 : ℝ) * (m * M) = (m * (M * (l + 1)) : ℕ) by push_cast; ring, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rintro ⟨p, u⟩
    refine (IsPoly.smul (.prod fun i _ => .prod fun b _ => (((ℓp _).const_mul _).sub_const b).const_mul _)
      (IsPoly.prod fun i _ => .prod fun c _ => .prod fun b _ => ((ℓp c).sub_const _).const_mul _)).mono fun j => ?_
    simp only [Pi.add_apply, Finset.sum_apply, Pi.one_apply]
    simp only [sum_const, card_erase_of_mem (mem_piFinset.1 u.2 _), size, smul_eq_mul, mul_one, add_tsub_cancel_right, card_univ, mul_add m]
    exact Nat.add_le_add_left ((sum_le_sum fun i _ => Nat.mul_le_mul_right _ (cH p i)).trans (by simp)) _
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' M0
    exact fun _ => Nat.mul_lt_mul_of_pos_left (by simp; linarith) m0 |>.trans_eq (card_nodes _).symm
  · rintro ⟨p, u⟩
    simp only [chart, lagrange_basis_self, one_mul]
    exact Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun c mem => Finset.prod_eq_one fun b hb => inv_mul_cancel₀ (far mem (iU u) (nU i b hb).1).1
  · rintro ⟨p, u⟩ ⟨q, w⟩ ne
    obtain rfl | n := eq_or_ne q p
    · simp only [chart, lagrange_basis_of_ne w.2 (w := u.1) (by simpa using ne), zero_mul]
    obtain ⟨i, n⟩ := Function.ne_iff.1 (inj.ne n)
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (prod_eq_zero (i := t q i) (by simp [H, n]) (prod_eq_zero (mem_piFinset.1 w.2 i) ?_)))
    exact mul_eq_zero_of_right _ (sub_eq_zero.2 ((inv_mul_eq_iff_eq_mul₀ ϖ0).1 (congrFun (chart q w) i)))
  · rintro ⟨p, u⟩ x hx
    rw [map_mul]
    refine le_trans ?_ (v_le_mul_right (prod_mem fun i _ => prod_mem fun c mem => prod_mem fun b hb =>
      mul_mem (far mem (iU u) (nU i b hb).1).2 (sub_mem (ℓi c hx) (mul_mem ϖi (nU i b hb).1)) : _ ∈ integralScalars k E) _)
    refine le_v_of_le (le_v_prod (r := l * -θ) fun i _ => le_v_of_le (le_v_prod (r := -θ) fun b hb => ?_) ?_) (by simp)
    · rw [map_mul, map_sub, map_mul]
      exact le_trans (le_v_sub ((vinv deep).2.trans (v_le_mul_right (ℓi _ hx) _)) (le_v_of_le (s := 0) (nU i b (mem_of_mem_erase hb)).1 (by linarith)))
        (v_le_mul_left ((nU i _ (mem_piFinset.1 u.2 i)).2 b (mem_of_mem_erase hb)) _)
    · simp [card_erase_of_mem (mem_piFinset.1 u.2 _), size]

theorem IsPoly.schwarz (h : IsPoly (fun _ => D) f) (simple : IsSimple M a) (M0 : 0 < M) (int : ∀ x, φ x ∈ integralScalars k E)
    (deep : Within θ θ (algebraMap k E ϖ)) (θ0 : 0 < θ) (η0 : 0 < η) (s : ℝ) :
    ∑ p, (gauss (s + m * η) fun u => f (φ ∘ a p + ϖ • u)) ≤ (m * M) ^ m * (gauss s f + 2 * D * θ / (M * η)) := by
  refine (sum_le_sum fun p _ => gauss_anti _ ?_).trans ((h.schwarz_nat simple M0 int deep θ0 ⌊η / θ⌋₊ s).trans ?_)
  · gcongr
    exact (le_div_iff₀ θ0).1 (Nat.floor_le (by positivity))
  · rw [show 2 * D * θ / (M * η) = 2 * D / (M * (η / θ)) by field_simp]
    gcongr
    exact (Nat.lt_floor_add_one _).le

end FormsAsCovers.Blur.Zero
