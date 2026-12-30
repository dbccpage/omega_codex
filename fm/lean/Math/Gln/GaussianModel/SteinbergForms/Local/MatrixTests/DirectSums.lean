import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.Basic

noncomputable section

namespace SteinbergForms.Local.Lengths

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J Q α l m n : Type} {κ μ ν : σ → Type} {ρ ρ' : J → σ → Type} {θ θ' r C : ℝ}

open Classical in
def sel (f : m → n) : Matrix m n Cl := submatrix 1 f id

@[fun_prop] theorem isInt_selectionMatrix (f : ∀ i, μ i → κ i) : IsInt fun i => sel (f i) := by classical unfold sel; fun_prop

@[simp] theorem selectionMatrix_mulVec₃ [Fintype n] (f : m → n) (v) : sel f *ᵥ v = fun k => v (f k) := by classical ext; simp [sel, mulVec, dotProduct, Matrix.one_apply]

open Classical in
def blocks (a : l → Matrix m n Cl) : Matrix (l × m) (l × n) Cl := .of fun u v => if u.1 = v.1 then a u.1 u.2 v.2 else 0

theorem blocks_mulVec [Fintype l] [Fintype n] (a : l → Matrix m n Cl) (v u) : (blocks a *ᵥ v) u = (a u.1 *ᵥ fun k => v (u.1, k)) u.2 := by
  classical simp [blocks, mulVec, dotProduct, Fintype.sum_prod_type]

theorem approxKernel_blocks_iff [Fintype l] [Fintype n] {a : l → Matrix m n Cl} {v} : ApproxAnnihilates (blocks a) r v ↔ ∀ q, ApproxAnnihilates (a q) r fun k => v (q, k) := by
  simp only [ApproxAnnihilates, blocks_mulVec, Prod.forall]

theorem entries_blocks {𝕜 : Coef} {a : l → Matrix m n Cl} (h : ∀ q, Entries 𝕜.int (a q)) : Entries 𝕜.int (blocks a) := fun u v => by
  rw [blocks, of_apply]; split_ifs; exacts [h _ _ _, zero_mem _]

@[fun_prop] theorem isInt_blocks [Finite Q] {a : Q → ∀ i, Matrix (μ i) (κ i) Cl} (h : ∀ q, IsInt (a q)) : IsInt fun i => blocks (a · i) :=
  (eventually_all.2 fun q => eventually_entries (h q)).exists.imp fun _ h i => entries_blocks (h · i)

theorem isInt_copies {a : ∀ i, Matrix (μ i) (κ i) Cl} (h : IsInt a) : IsInt fun i => blocks fun _ : ν i => a i := h.imp fun _ h i => entries_blocks fun _ => h i

theorem comp_le [Fintype m] [Fintype n] {v : n → Cl} (h : ‖v‖ ≤ 1) (f : m → n) : ‖fun k => v (f k)‖ ≤ 1 := le_one_iff.2 fun _ => le_one_iff.1 h _

theorem approxKernel_kronecker_mul [Fintype l] [Fintype m] [Fintype n] {a : Matrix α l Cl} {b : Matrix m n Cl} {c : Matrix Q m Cl} {v} (d : ApproxAnnihilates (a ⊗ₖ b) r v)
    (h : ∀ u v, ‖c u v‖ ≤ 1) (p : 0 ≤ r) : ApproxAnnihilates (a ⊗ₖ (c * b)) r v :=
  approxKernel_kronecker_iff_right.2 fun u => approxKernel_mul_iff.2 fun w => dot_le p (h w) (approxKernel_kronecker_iff_right.1 d u)

variable [Finite J] [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [HasChart κ] [HasChart μ] [HasChart ν] (Y : J → K.Sub Unit)

theorem tendsto_ordRank [∀ i, DecidableEq (κ i)] {ι : ∀ i, Matrix (ν i) (κ i) Cl} {π : ∀ i, Matrix (κ i) (ν i) Cl} (h : IsInt ι) (k : IsInt π)
    (e : ∀ i, π i * ι i = 1) : Tendsto (fun i => (card (κ i) / card (ν i) : ℝ)) σ.𝒰 (𝓝 (ordRank fun i => ι i * π i)) := by
  classical
  have z (i : σ) : π i * (ι i * π i) = π i := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  convert tendsto_ordRank_of_regular (b := fun _ => 1) HasChart.nonempty (.of_forall fun i => by simp [Matrix.mul_assoc, z]) (ordinary (isInt_mul h k)) with i
  refine le_antisymm ?_ ((rank_mul_le_left ..).trans (rank_le_card_width _))
  simpa [z, e] using (rank_mul_le_left _ (ι i)).trans (rank_mul_le_right (π i) (ι i * π i))

section
variable {a : ∀ j i, Matrix (ρ j i) (κ i) Cl} {b : ∀ j i, Matrix (ρ' j i) (μ i) Cl} {φ : ∀ i, Matrix (κ i) (μ i) Cl} (h : ∀ j, IsInt (a j))
include h

theorem length_le_of_equiv (k : ∀ j, IsInt (b j)) (e : ∀ i, μ i ≃ κ i) (o : IsInt φ) (l : ∀ j, Implies θ θ (fun i => a j i * φ i) (b j)) :
    length b Y θ ≤ length a Y θ := by
  have := length_mul_le_self (θ := θ) Y (fun j => isInt_submatrix (h j) (fun _ => id) (e ·)) (isInt_submatrix o (e ·) fun _ => id)
  simp only [submatrix_mul_equiv, submatrix_id_id, length_reindex Y h] at this
  exact (length_le_of_implies Y (fun j => isInt_mul (h j) o) k l).trans this

theorem length_pad [∀ i, DecidableEq (κ i)] {ι : ∀ i, Matrix (ν i) (κ i) Cl} {π : ∀ i, Matrix (κ i) (ν i) Cl} (o : IsInt ι) (k : IsInt π)
    (e : ∀ i, π i * ι i = 1) : length (fun j i => a j i * π i) Y θ = (ordRank fun i => ι i * π i) * length a Y θ := by
  have z (i : σ) : π i * (ι i * π i) = π i := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have x := length_kronecker (θ := θ) Y (fun j => isInt_mul (h j) k) (isInt_one (κ := κ)) (by simp)
  rw [ordRank_one, one_mul] at x
  rw [← x, ← length_kronecker Y h (isInt_mul o k) (by simp [Matrix.mul_assoc, z])]
  have h₁ (j) := isInt_kronecker (h j) (isInt_mul o k)
  have h₂ (j) := isInt_kronecker (isInt_mul (h j) k) (isInt_one (κ := κ))
  refine (length_le_of_equiv Y h₁ h₂ (fun _ => .prodComm ..) (isInt_kronecker k o) fun j => .of_forall fun i v _ d => ?_).antisymm
    (length_le_of_equiv Y h₂ h₁ (fun _ => .prodComm ..) (isInt_kronecker o k) fun j => .of_forall fun i v _ d => ?_)
  all_goals simp only [← mul_kronecker_mul, Matrix.mul_assoc, e, Matrix.mul_one, Matrix.one_mul] at d
  · simpa only [e] using approxKernel_kronecker_mul d (entry_le k i) (small_gt ..).le
  · exact approxKernel_kronecker_mul d (entry_le o i) (small_gt ..).le

theorem length_mul_le (o : IsInt φ) (c : ∀ᶠ i in σ.𝒰, card (κ i) ≤ C * card (μ i)) : length (fun j i => a j i * φ i) Y θ ≤ C * length a Y θ := by
  classical
  have : HasChart fun i => κ i ⊕ μ i := ⟨by simpa using (HasChart.poly (V := κ)).add (HasChart.poly (V := μ)), (HasChart.nonempty (V := κ)).mono fun _ _ => inferInstance⟩
  have key {ν : σ → Type} [∀ i, Fintype (ν i)] (f : ∀ i, ν i ↪ κ i ⊕ μ i) :
      ∃ (ι : ∀ i, Matrix (κ i ⊕ μ i) (ν i) Cl) (π : ∀ i, Matrix (ν i) (κ i ⊕ μ i) Cl), IsInt ι ∧ IsInt π ∧ ∀ i, π i * ι i = 1 :=
    ⟨fun i => submatrix 1 id (f i), fun i => submatrix 1 (f i) id, by fun_prop, by fun_prop, fun i => by
      rw [← submatrix_mul _ _ _ id _ Function.bijective_id]; simp⟩
  obtain ⟨ι, π, x, y, e⟩ := key fun _ => .inl
  obtain ⟨ι', π', x', y', e'⟩ := key fun _ => .inr
  have l := length_mul_le_self (θ := θ) Y (fun j => isInt_mul (h j) y) (isInt_mul x (isInt_mul o y'))
  have z (j i) : a j i * π i * (ι i * (φ i * π' i)) = a j i * φ i * π' i := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (π i), e]; simp [Matrix.mul_assoc]
  simp only [z, length_pad Y h x y e, length_pad Y (fun j => isInt_mul (h j) o) x' y' e'] at l
  have t := tendsto_ordRank x y e
  have t' := tendsto_ordRank x' y' e'
  have p := ordRank_nonneg fun i => ι' i * π' i
  have u := le_of_tendsto_of_tendsto t (t'.const_mul C) (c.mono fun i c => by dsimp only; grw [c, mul_div_assoc])
  have s := tendsto_nhds_unique (t.add t') (tendsto_const_nhds (x := 1).congr' (this.nonempty.mono fun i _ => by
    dsimp only; rw [← add_div, ← Nat.cast_add, ← Fintype.card_sum, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]))
  refine le_of_mul_le_mul_left (l.trans ?_) (p.lt_of_ne fun e => by rw [← e] at s u; linarith)
  nlinarith [length_nonneg (a := a) (Y := Y) (θ := θ)]

theorem length_le_mul (k : ∀ j, IsInt (b j)) (o : IsInt φ) (c : ∀ᶠ i in σ.𝒰, card (κ i) ≤ C * card (μ i))
    (l : ∀ j, ∀ᶠ i in σ.𝒰, ∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates (a j i) (small θ i) (φ i *ᵥ v) → ApproxAnnihilates (b j i) (small θ' i) v) : length b Y θ' ≤ C * length a Y θ :=
  (length_le_of_implies Y (fun j => isInt_mul (h j) o) k (by simpa only [Implies, approxKernel_mul_iff] using l)).trans (length_mul_le Y h o c)

theorem length_le_comp (k : ∀ j, IsInt (b j)) (f : ∀ i, κ i → μ i) (c : ∀ᶠ i in σ.𝒰, card (κ i) ≤ C * card (μ i))
    (l : ∀ j, ∀ᶠ i in σ.𝒰, ∀ v : μ i → Cl, ‖v‖ ≤ 1 → ApproxAnnihilates (a j i) (small θ i) (fun k => v (f i k)) → ApproxAnnihilates (b j i) (small θ' i) v) :
    length b Y θ' ≤ C * length a Y θ := length_le_mul Y h k (isInt_selectionMatrix f) c (by simpa only [selectionMatrix_mulVec₃] using l)

theorem length_copies : length (ρ := fun j i => μ i × ρ j i) (κ := fun i => μ i × κ i) (fun j i => blocks fun _ : μ i => a j i) Y θ = length a Y θ := by
  classical
  have k (j) := isInt_kronecker (h j) (isInt_one (κ := μ))
  have := (length_reindex (θ := θ) Y k fun _ => .prodComm ..).trans (length_kronecker Y h isInt_one (by simp))
  rw [ordRank_one, one_mul] at this
  refine (length_congr Y (fun j => isInt_copies (h j)) (fun j => isInt_submatrix (k j) ..) fun j i v _ => ?_).trans this
  simpa [ApproxAnnihilates, blocks_mulVec, submatrix_mulVec_equiv, Adic.kronecker_mulVec_apply, dotProduct, Matrix.one_apply, -Equiv.coe_prodComm] using forall_comm

end

variable [Fintype Q] [Nonempty Q] {a : ∀ j i, Matrix (ρ j i) (Q × κ i) Cl} {b : Q → ∀ j i, Matrix (ρ' j i) (κ i) Cl}

open Classical in
def part (s : Finset Q) (i : σ) : Matrix (Q × κ i) (Q × κ i) Cl := diagonal fun u => if u.1 ∈ s then 1 else 0

theorem isInt_part (s : Finset Q) : IsInt (part (κ := κ) s) := by classical exact ⟨⊥, fun _ => Entries.diagonal fun _ => by split_ifs <;> simp⟩

open Classical in
@[simp] theorem part_mulVec (s : Finset Q) (i) (v : Q × κ i → Cl) : part s i *ᵥ v = fun u => if u.1 ∈ s then v u else 0 := by
  ext; simp [part, mulVec_diagonal]

theorem length_le_sum (h : ∀ j, IsInt (a j)) (k : ∀ q j, IsInt (b q j)) (l : ∀ q j, ∀ᶠ i in σ.𝒰, ∀ v : Q × κ i → Cl, ‖v‖ ≤ 1 → (∀ u, u.1 ≠ q → v u = 0) →
    ApproxAnnihilates (b q j i) (small θ i) (fun k => v (q, k)) → ApproxAnnihilates (a j i) (small θ' i) v) : card Q * length a Y θ' ≤ ∑ q, length (b q) Y θ := by
  classical
  suffices ∀ s : Finset Q, length (fun j i => a j i * part (κ := κ) s i) Y θ' ≤ ∑ q ∈ s, (card Q : ℝ)⁻¹ * length (b q) Y θ by
    have e (j i) : a j i * part (κ := κ) (.univ : Finset Q) i = a j i := ext_iff_mulVec.2 fun v => by simp [← mulVec_mulVec]
    simpa [e, ← Finset.mul_sum, le_inv_mul_iff₀, Fintype.card_pos] using this .univ
  intro s
  induction s using Finset.induction with
  | empty =>
    obtain ⟨R, f⟩ := fits (fun i => Q × κ i) Y
    rw [length_mul_eq f h (isInt_part _), opLength_mul norm_ops, show part (κ := κ) (∅ : Finset Q) = fun _ => 0 by ext; simp [part]]; simp
  | insert q s n ih =>
    have (i : σ) : part (κ := κ) (insert q s) i = part {q} i + part s i := by simp only [part, diagonal_add]; congr; grind
    simp only [this, Finset.sum_insert n]
    refine (length_mul_add_le Y h (isInt_part _) (isInt_part _)).trans (add_le_add ?_ ih)
    exact length_le_comp Y (k q) (fun j => isInt_mul (h j) (isInt_part _)) (fun _ => (q, ·)) (by simp) fun j => (l q j).mono fun i l v n d =>
      approxKernel_mul_iff.2 (l _ ((mulVec_le (entry_le (isInt_part _) i) v).trans n) (by simp +contextual) (by simpa))

theorem sum_le_length [LinearOrder Q] (s : Finset Q) (h : ∀ j, IsInt (a j)) (k : ∀ q j, IsInt (b q j))
    (l : ∀ q ∈ s, ∀ j, ∀ᶠ i in σ.𝒰, ∀ v : Q × κ i → Cl, ‖v‖ ≤ 1 → (∀ u, u.1 < q → v u = 0) →
      ApproxAnnihilates (a j i) (small θ i) v → ApproxAnnihilates (b q j i) (small θ' i) fun k => v (q, k)) : ∑ q ∈ s, length (b q) Y θ' ≤ card Q * length a Y θ := by
  grw [← length_mul_le_self Y h (isInt_part s)]
  induction s using Finset.induction_on_min with
  | empty => exact mul_nonneg (Nat.cast_nonneg _) length_nonneg
  | insert q s n ih =>
    have z : q ∉ s := fun m => (n q m).false
    have k' (j) := isInt_mul (k q j) (isInt_selectionMatrix (κ := fun i => Q × κ i) fun _ => (q, ·))
    have e (i : σ) : part (κ := κ) (insert q s) i * part s i = part s i := ext_iff_mulVec.2 fun v => by ext; simp [← mulVec_mulVec]; grind
    have x := length_add_mul_le (θ := θ) (θ' := θ') Y (fun j => isInt_mul (h j) (isInt_part (insert q s))) k' (isInt_part s)
      (fun j => (l q (by simp) j).mono fun i l v m d => by
        simpa [approxKernel_mul_iff] using l _ ((mulVec_le (entry_le (isInt_part _) i) v).trans m) (by simp; grind) (approxKernel_mul_iff.1 d))
      fun j i => ext_iff_mulVec.2 fun v => by simp [← mulVec_mulVec, z, ← Pi.zero_def]
    simp only [Matrix.mul_assoc, e] at x
    grw [Finset.sum_insert z, ← x, mul_add, ih fun q m => l q (by simp [m]), add_le_add_iff_right]
    exact length_le_comp Y k' (k q) (fun _ => Prod.snd) (by simp) (by simp [approxKernel_mul_iff])

theorem length_blocks (k : ∀ q j, IsInt (b q j)) : card Q * length (fun j i => blocks (b · j i)) Y θ = ∑ q, length (b q) Y θ := by
  have h (j) := isInt_blocks (k · j)
  let _ : LinearOrder Q := .lift' _ (Fintype.equivFin Q).injective
  refine (length_le_sum Y h k fun q j => .of_forall fun i v _ z d => approxKernel_blocks_iff.2 fun p => ?_).antisymm
    (sum_le_length Y _ h k fun q _ j => .of_forall fun i v _ _ d => approxKernel_blocks_iff.1 d q)
  obtain rfl | n := eq_or_ne p q
  · exact d
  · simp [fun k => z (p, k) n, ApproxAnnihilates, ← Pi.zero_def, (small_gt ..).le]

end SteinbergForms.Local.Lengths
