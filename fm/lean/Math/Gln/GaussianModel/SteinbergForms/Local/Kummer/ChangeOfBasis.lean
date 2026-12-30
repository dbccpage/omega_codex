import Gln.GaussianModel.SteinbergForms.Local.Kummer.ExtensionByZero

noncomputable section

namespace SteinbergForms.Local.Kummer

open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka norm_add_le' norm_sub_le')
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J Q S α β : Type} {κ μ : σ → Type} {ρ ρ' : J → σ → Type} {𝕜 : Coef}
  {r t θ : ℝ} [Fintype β] [Fintype Q] [∀ i, Fintype (κ i)]

theorem row_congr {a b : Matrix α β Cl} {c : Cl} {u v} (h : ∀ k, ‖a u k - c * b u k‖ ≤ r) (n : ‖v‖ ≤ 1) : ‖(a *ᵥ v) u‖ ≤ r ↔ ‖c‖ * ‖(b *ᵥ v) u‖ ≤ r := by
  obtain p | p := lt_or_ge r 0
  · exact iff_of_false (not_le.2 (p.trans_le (by positivity))) (not_le.2 (p.trans_le (by positivity)))
  have : ‖(a *ᵥ v) u - c * (b *ᵥ v) u‖ ≤ r := by
    simpa [mulVec, dotProduct, Finset.mul_sum, mul_comm (v _), sub_mul, mul_assoc] using dot_le p (le_one_iff.1 n) h
  exact ⟨fun h => by simpa using norm_sub_le' h this, fun h => by simpa using norm_add_le' this ((norm_mul ..).trans_le h)⟩

theorem slowAt_smul {m m' : S → ∀ i, Matrix (μ i) (κ i) Cl} {g : S → σ → Cl} {c : σ → Cl} {l} (s : SlowAt m l θ) (o : ∀ i, ‖c i‖ ≤ 1)
    (h : ∀ᶠ y in l, ∀ i, ‖g y i‖ = ‖c i‖ ∧ ∀ u v, ‖m' y i u v - g y i * m y i u v‖ ≤ small θ i) : SlowAt m' l θ := fun ε p => by
  obtain ⟨U, u, s⟩ := s ε p
  refine ⟨_, inter_mem u h, s.mono fun i s y x y' x' => (s y x.1 y' x'.1).imp fun E s => ⟨s.1, fun t l v n d u e => ?_⟩⟩
  have d (u) := (row_congr (fun k => ((x'.2 i).2 u k).trans (small_le_small l i)) n).1 (d u)
  rw [row_congr (fun k => ((x.2 i).2 u k).trans (small_le_small (by linarith) i)) n, (x.2 i).1]
  obtain z | z := (norm_nonneg (c i)).eq_or_lt
  · simp [← z, (small_gt ..).le]
  obtain ⟨w, q, k⟩ : ∃ w ≥ 0, small w i = ‖c i‖ := by
    have := Nat.cast_pos (α := ℝ) |>.2 (σ.N_pos i)
    exact ⟨-Real.logb ℓ ‖c i‖ / σ.N i, div_nonneg (neg_nonneg.2 (Real.logb_nonpos ell_gt z.le (o i))) this.le,
      by rw [small, neg_div, neg_neg, div_mul_cancel₀ _ this.ne', Real.rpow_logb Lengths.ell_pos ell_gt.ne' z]⟩
  have (x : ℝ) : ‖c i‖ * x ≤ small t i ↔ x ≤ small (t - w) i := by rw [← k, ← mul_le_mul_iff_right₀ (b := x) (small_gt w i), Lengths.small_mul, add_sub_cancel]
  simp only [(x'.2 i).1, this] at d
  grw [s.2 (t - w) (by linarith) v n d u e, ← k, Lengths.small_mul]; exact small_le_small (by linarith) i

theorem approxAnnihilates_blocks_of_conj [DecidableEq β] [DecidableEq Q] {V W : Matrix Q Q Cl} {m : Q → Matrix α β Cl} {A : Matrix (Q × α) (Q × β) Cl} {c : Cl} {v} (p : 0 ≤ r) (z : c ≠ 0)
    (x : ∀ q e, ‖V q e‖ ≤ 1) (y : ∀ e q, ‖W e q‖ ≤ 1) (e : V * W = c • 1) (h : ∀ u k, ‖A u k - ∑ q, W u.1 q * V q k.1 * m q u.2 k.2‖ ≤ r) (n : ‖v‖ ≤ 1) :
    (ApproxAnnihilates (blocks m) r (V ⊗ₖ 1 *ᵥ v) → ApproxAnnihilates A r v) ∧ (ApproxAnnihilates A r (W ⊗ₖ 1 *ᵥ v) → ApproxAnnihilates (blocks m) (‖c * c‖⁻¹ * r) v) := by
  have key {v} (n : ‖v‖ ≤ 1) (u) : ‖(A *ᵥ v) u‖ ≤ r ↔ ‖(W *ᵥ fun q => (blocks m *ᵥ V ⊗ₖ 1 *ᵥ v) (q, u.2)) u.1‖ ≤ r := by
    rw [row_congr (c := 1) (b := of fun u k => ∑ q, W u.1 q * V q k.1 * m q u.2 k.2) (by simpa only [one_mul, of_apply] using h u) n, norm_one, one_mul]
    congr! 2
    simp only [blocks_mulVec, Adic.kronecker_mulVec_apply]
    simp only [mulVec, dotProduct, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Fintype.sum_prod_type_right, Matrix.one_apply, Finset.mul_sum, mul_assoc, mul_left_comm]
  refine ⟨fun d u => (key n u).2 (dot_le p (y _) fun _ => d _), fun d u => ?_⟩
  have o := (mulVec_le (a := W ⊗ₖ (1 : Matrix β β Cl)) (fun _ _ => (norm_mul_le_of_le (y ..) (Entries.norm_le (𝕜 := ⊥) .one ..)).trans_eq (one_mul _)) v).trans n
  have : ‖(V *ᵥ W *ᵥ fun q => (blocks m *ᵥ V ⊗ₖ 1 *ᵥ W ⊗ₖ (1 : Matrix β β Cl) *ᵥ v) (q, u.2)) u.1‖ ≤ r := dot_le p (x _) fun q => (key o (q, u.2)).1 (d _)
  rw [mulVec_mulVec, mulVec_mulVec v, ← mul_kronecker_mul, e] at this
  rw [le_inv_mul_iff₀ (by simpa)]
  simpa [smul_kronecker, smul_mulVec, mulVec_smul, mul_assoc] using this

variable [Finite J] [HasChart κ] (Y : J → K.Sub Unit)

theorem thick_le {a : ℕ → ∀ j i, Matrix (ρ j i) (κ i) Cl} {b : ℕ → ∀ j i, Matrix (ρ' j i) (κ i) Cl} {φ : ℕ → ∀ i, Matrix (κ i) (κ i) Cl} {C} (h) (p : 0 < t)
    (x : ∀ k j i, Entries 𝕜.int (a k j i)) (y : ∀ k j i, Entries 𝕜.int (b k j i)) (z : ∀ k i, Entries 𝕜.int (φ k i))
    (l : ∀ k j i v, ‖v‖ ≤ 1 → ApproxAnnihilates (a k j i) (small t i) (φ k i *ᵥ v) → ApproxAnnihilates (b k j i) (C * small t i) v) : thick Y h b t ≤ thick Y h a t := by
  refine div_le_div_of_nonneg_right (le_of_forall_pos_le_add fun e q => (length_le_add _ Y (sub_le_self t q.le)).trans (add_le_add ?_ (by simp))) p.le
  refine (length_le_mul (C := 1) (θ := t) (κ := fun i => Fin (many h i) × κ i) (μ := fun i => Fin (many h i) × κ i) Y
    (fun j => ⟨𝕜, fun i => entries_blocks fun k : Fin (many h i) => x k j i⟩)
    (fun j => ⟨𝕜, fun i => entries_blocks fun k : Fin (many h i) => y k j i⟩) ⟨𝕜, fun i => entries_blocks fun k : Fin (many h i) => z k i⟩ (by simp)
    fun j => (mul_small_le C (sub_lt_self t q)).mono fun i s v n d => ?_).trans_eq (one_mul _)
  simp only [approxKernel_blocks_iff, blocks_mulVec] at d ⊢
  exact fun k => (l k j i _ (comp_le n _) (d k)).mono s

theorem thick_blocks [Nonempty Q] {a : Q → ℕ → ∀ j i, Matrix (ρ j i) (κ i) Cl} (h) (x : ∀ q k j i, Entries 𝕜.int (a q k j i)) :
    card Q * thick Y h (fun k j i => blocks (a · k j i)) t = ∑ q, thick Y h (a q) t := by
  have y (q j) : IsInt fun i => blocks fun k : Fin (many h i) => a q k j i := ⟨𝕜, fun i => entries_blocks fun _ => x _ _ j i⟩
  have z (j) : IsInt fun i => blocks fun k : Fin (many h i) => blocks (a · k j i) := ⟨𝕜, fun i => entries_blocks fun _ => entries_blocks fun _ => x _ _ j i⟩
  simp only [thick, test, ← Finset.sum_div, ← length_blocks Y y, mul_div_assoc]
  congr 2
  refine le_antisymm ((length_le_comp (C := 1) Y (fun j => isInt_blocks (y · j)) z (fun _ u => (u.2.1, u.1, u.2.2)) ?_ ?_).trans_eq (one_mul _))
    ((length_le_comp (C := 1) Y z (fun j => isInt_blocks (y · j)) (fun _ u => (u.2.1, u.1, u.2.2)) ?_ ?_).trans_eq (one_mul _)) <;>
    simp +contextual [mul_left_comm, approxKernel_blocks_iff]

variable {n a : ℕ} {U : Set (Shtuka Cl n)} {G : Set (Shtuka Cl n → Cl)} {ω : Shtuka Cl n → ℝ}

theorem Stage.exists_extend (P : Stage σ K U G) (h : IsChart a U G ω) : ∃ P' : Stage σ K (box n a) (generators n a),
    (∀ z ∈ box n a, P'.test 1 z ≤ U.indicator (P.test 1) z) ∧ ∀ z ∈ U, ∀ δ ∈ Set.Ioc 0 1, P.test δ z ≤ P'.test δ z + ω z / δ := by
  have p := P.depth_pos
  obtain ⟨g, c⟩ := h.exists_cutoff σ p.le
  have (j : P.J) : ∃ m : Shtuka Cl n → ∀ i, Matrix (P.Row j i) (P.Col i) Cl, PolyOn (box n a) (generators n a) m ∧
      ∀ z ∈ box n a, ∀ i u v, ‖m z i u v - g z i * P.mat z j i u v‖ ≤ small P.depth i := by
    obtain ⟨s, 𝕜, l, f⟩ := P.poly j
    choose f r e using f
    obtain ⟨s', 𝕜', l, d⟩ := c.poly s 𝕜 l
    choose F r d using fun i u v => d i _ (r i u v)
    refine ⟨fun z i u v => F i u v z, ⟨s', 𝕜', l, fun i u v => ⟨_, r i u v, fun _ _ => rfl⟩⟩, fun z b i u v => ?_⟩
    by_cases m : z ∈ U
    exacts [by simpa only [← e i u v m] using d i u v z b, by simpa [c.zero z m] using d i u v z b]
  choose m k d using this
  refine ⟨{ P with mat z j := m j z, poly := k, slow j z b := SlowAt.comp (f := id) ?_ inf_le_left }, fun z b => ?_, fun z u δ o => ?_⟩
  · by_cases u : z ∈ U
    · exact slowAt_smul (inf_of_le_left (le_principal_iff.2 (h.regular u).2.1) ▸ P.slow j z u) (c.le z)
        (((c.const z b).and (box_mem_near b)).mono fun y h i => ⟨h.1 i, d j y h.2 i⟩)
    · refine slowAt_smul (m := 0) (g := g) (fun ε p => ⟨_, univ_mem, .of_forall fun _ _ _ _ _ => ⟨∅, by simp; positivity, by simp [(small_gt ..).le]⟩⟩) (c.le z)
        (((c.const z b).and (box_mem_near b)).mono fun y h i => ⟨h.1 i, ?_⟩)
      simpa [show g y i = 0 by simpa [c.zero z u] using h.1 i] using d j y h.2 i
  · by_cases u : z ∈ U
    · simp only [Set.indicator_of_mem u, Stage.test, one_mul]
      exact div_le_div_of_nonneg_right (length_le_of_implies _ (fun j => (P.poly j).isInt h u) (fun j => (k j).isInt .base b) fun j => .of_forall fun i v n e u =>
        (row_congr (d j z b i u) n).2 ((mul_le_of_le_one_left (norm_nonneg _) (c.le z i)).trans (e u))) p.le
    · simp only [Set.indicator_of_notMem u, Stage.test, one_mul]
      have x (j) := (k j).isInt .base b
      refine div_nonpos_of_nonpos_of_nonneg ((length_le_of_implies (θ := P.depth) _ (fun j => isInt_mul (x j) isInt_zero) x fun j => .of_forall fun i v n _ r =>
        (row_congr (d j z b i r) n).2 (by simp [c.zero z u, (small_gt ..).le])).trans ((length_mul_le_rank _ x isInt_zero p.le).trans ?_)) p.le
      simp [ordRank_zero HasChart.nonempty]
  obtain ⟨⟨b, -, w, -⟩, C, l⟩ := And.intro (h.regular u) (c.large z u)
  have q := mul_pos o.1 p
  suffices length (P.mat z) P.mark (δ * P.depth) ≤ length (m · z) P.mark (δ * P.depth) + P.depth * ω z from
    (div_le_div_of_nonneg_right this q.le).trans_eq (by have := o.1; simp only [Stage.test, Local.test]; field_simp)
  refine le_of_forall_pos_le_add fun e z' => ?_
  have := length_le_of_implies (θ := δ * P.depth) (θ' := δ * P.depth - e - P.depth * ω z) P.mark (fun j => (k j).isInt .base b) (fun j => (P.poly j).isInt h u)
    fun j => (mul_small_le |C| (sub_lt_self (δ * P.depth) z')).mono fun i s v n x u => by
      have := (row_congr (fun v => (d j z b i u v).trans (small_le_small (mul_le_of_le_one_left p.le o.2) i)) n).1 (x u)
      rw [← mul_le_mul_iff_right₀ (small_gt (P.depth * ω z) i), Lengths.small_mul, add_sub_cancel]
      grw [l i, le_abs_self C, mul_assoc, this, s]
  linarith [length_le_add (P.mat z) P.mark (show δ * P.depth - e - P.depth * ω z ≤ δ * P.depth by nlinarith)]

end SteinbergForms.Local.Kummer
