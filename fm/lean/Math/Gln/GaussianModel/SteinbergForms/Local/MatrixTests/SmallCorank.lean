import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.DirectSums

noncomputable section

namespace SteinbergForms.Local

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology
open Fintype (card)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J α : Type} {θ θ' D ε : ℝ}
  {κ κ' : σ → Type} {ρ ρ' : J → σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (κ' i)]
  {a : ∀ j i, Matrix (ρ j i) (κ i) Cl} {a' : ∀ j i, Matrix (ρ' j i) (κ' i) Cl} {b : ∀ j i, Matrix (ρ' j i) (κ i) Cl}

namespace Lengths

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] {𝕜 : Coef}

theorem exists_left_inverse {T : Matrix m n Cl} (h : Entries 𝕜 T) (e : ∀ v, ‖T *ᵥ v‖ = ‖v‖) : ∃ ψ : Matrix n m Cl, Entries 𝕜.int ψ ∧ ψ * T = 1 := by
  classical
  obtain ⟨T, rfl⟩ : ∃ T' : Matrix m n 𝕜.field, T'.map (algebraMap 𝕜.field Cl) = T := ⟨fun u v => ⟨_, h u v⟩, rfl⟩
  obtain ⟨-, p, k, -⟩ := Adic.exists_pivots (LinearMap.range T.mulVecLin)
  choose g x using fun u => k.mem (Pi.single u 1)
  have x : T * (of g)ᵀ = p := Matrix.ext fun u v => (congrFun (x v) u).trans (by simp)
  have y : p * T = T := ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec]; exact k.fix _ ⟨v, rfl⟩
  refine ⟨(of g)ᵀ.map (algebraMap 𝕜.field Cl), fun u v => ⟨(g v u).2, le_one_iff.1 ((e fun u => g v u).ge.trans (le_one_iff.2 fun u => ?_)) u⟩,
    ext_iff_mulVec.2 fun v => ?_⟩
  · have : ‖p.map (algebraMap 𝕜.field Cl) u v‖ ≤ 1 := k.norm_le u v
    rwa [← x, Matrix.map_mul] at this
  · rw [← sub_eq_zero, ← norm_eq_zero, ← e, mulVec_sub, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, x, y]; simp

theorem rank_one_sub [DecidableEq m] {T : Matrix m n Cl} {ψ : Matrix n m Cl} (e : ψ * T = 1) : ((1 - T * ψ).rank + card n : ℝ) ≤ card m := by
  have x := rank_add_rank_le_card_of_mul_eq_zero (A := 1 - T * ψ) (B := T) (by simp [Matrix.sub_mul, Matrix.mul_assoc, e])
  have y := rank_mul_le_right ψ T
  rw [e, Matrix.rank_one] at y
  norm_cast; omega

theorem rank_add (a b : Matrix m n Cl) : (a + b).rank ≤ a.rank + b.rank :=
  (Submodule.finrank_mono (by simpa using LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank ..)

theorem exists_kernel (s : Finset α) {x : α → n → Cl} (h : Entries 𝕜 (of x)) :
    ∃ p : Matrix n n Cl, Entries 𝕜.int p ∧ (1 - p).rank ≤ s.card ∧ ∀ u ∈ s, x u ᵥ* p = 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, .one, by simp⟩
  | insert u s n ih =>
    obtain ⟨p, k, r, z⟩ := ih
    simp only [Finset.card_insert_of_notMem n, Finset.forall_mem_insert]
    by_cases e : x u ᵥ* p = 0
    · exact ⟨p, k, by omega, e, z⟩
    obtain ⟨c, e⟩ := Function.ne_iff.1 e
    obtain ⟨d, -, l⟩ := Finset.univ.exists_max_image (‖(x u ᵥ* p) ·‖) ⟨c, by simp⟩
    have e := norm_pos_iff.1 ((norm_pos_iff.2 e).trans_le (l c (by simp)))
    have m (c) : (x u ᵥ* p) c ∈ 𝕜 := sum_mem fun _ _ => mul_mem (h _ _) (k _ _).1
    refine ⟨p * (1 - vecMulVec (Pi.single d 1) (((x u ᵥ* p) d)⁻¹ • x u ᵥ* p)), k.mul (Entries.one.sub fun _ c => mul_mem ?_ (?_)), ?_, ?_, fun v m => ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> simp
    · exact (Coef.inv_mul_mem_int (m d) e).2 ⟨m c, l c (by simp)⟩
    · rw [mul_sub, mul_one, ← sub_add]
      exact (rank_add ..).trans (add_le_add r ((rank_mul_le_right ..).trans (rank_vecMulVec_le ..)))
    · simp [← vecMul_vecMul, vecMul_sub, vecMul_vecMulVec, e, -vecMulVec_smul]
    · simp [← vecMul_vecMul, z v m]

variable [Finite J] [HasChart κ] (Y : J → K.Sub Unit)

theorem length_le_corank [∀ i, DecidableEq (κ i)] {φ : ∀ i, Matrix (κ i) (κ i) Cl} (h : ∀ j, IsInt (a j)) (k : IsInt φ) (p : 0 ≤ θ)
    (r : ∀ᶠ i in σ.𝒰, (1 - φ i).rank ≤ ε * card (κ i)) : length a Y θ ≤ length (fun j i => a j i * φ i) Y θ + θ * ε := by
  have := length_mul_add_le (θ := θ) Y h k (isInt_sub isInt_one k)
  simp only [add_sub_cancel, Matrix.mul_one] at this
  grw [this, length_mul_le_rank Y h (isInt_sub isInt_one k) p, ordRank_le_of_rank (r := ε) HasChart.nonempty fun s l => r.mono fun i r => by grw [r, l.lt]]

theorem length_le_of_rows (h : ∀ j, IsInt (a j)) (k : ∀ j, IsInt (b j)) (p : 0 ≤ θ')
    (c : ∀ j, ∀ᶠ i in σ.𝒰, ∃ E : Finset (ρ' j i), E.card ≤ ε * card (κ i) ∧
      ∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates (a j i) (small θ i) v → ∀ u ∉ E, ‖(b j i *ᵥ v) u‖ ≤ small θ' i) :
    length b Y θ' ≤ length a Y θ + θ' * (Nat.card J * ε) := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨𝕜, e⟩ := (eventually_all.2 fun j => eventually_entries (k j)).exists
  choose E c using fun j => Filter.skolem.1 (c j)
  choose φ x r z using fun i => exists_kernel (Finset.univ.sigma (E · i)) (x := fun u => b u.1 i u.2) fun u v => (e u.1 i u.2 v).1
  have o : IsInt φ := ⟨𝕜, x⟩
  grw [length_le_corank (ε := Nat.card J * ε) Y k o p ((eventually_all.2 c).mono fun i c => by
    grw [r, Finset.card_sigma, Nat.cast_sum, Finset.sum_le_sum fun j _ => (c j).1]; simp [mul_assoc]), ← length_mul_le_self Y h o, add_le_add_iff_right]
  refine length_le_of_implies Y (fun j => isInt_mul (h j) o) (fun j => isInt_mul (k j) o) fun j => (c j).mono fun i c v n d => approxKernel_mul_iff.2 fun u => ?_
  by_cases m : u ∈ E j i
  · change ‖b j i u ⬝ᵥ _‖ ≤ _
    simp [dotProduct_mulVec, z i ⟨j, u⟩ (by simpa), (small_gt ..).le]
  · exact c.2 _ ((mulVec_le (entry_le o i) v).trans n) (approxKernel_mul_iff.1 d) u m

end Lengths

open Lengths

theorem Cong.comap (h : Cong θ D ε a a') (p : α → J) : Cong θ D ε (fun x => a (p x)) fun x => a' (p x) := by
  obtain ⟨δ, δ', i₁, i₂, i₃, i₄, μ, i₅, T, T', x, y, h⟩ := h
  exact ⟨δ, δ', i₁, i₂, i₃, i₄, μ, i₅, T, T', x, y, h.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x => h.2.2.2.2 (p x)⟩⟩

theorem Cong.mono (h : Cong θ D ε a a') {D' ε'} (l : D ≤ D') (l' : ε ≤ ε') : Cong θ D' ε' a a' := by
  obtain ⟨δ, δ', i₁, i₂, i₃, i₄, μ, i₅, T, T', x, y, h⟩ := h
  refine ⟨δ, δ', i₁, i₂, i₃, i₄, μ, i₅, T, T', x, y, h.mono fun i h => ?_⟩
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨a, b, by grw [← l', c], by grw [← l', d], fun j v n h => e j v n fun d => (h d).mono (small_le_small (by gcongr) _)⟩

variable [Finite J]

theorem Cong.of_approxAnnihilates (h : ∀ j, ∀ᶠ i in σ.𝒰, ∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates (a j i) (small (θ + D) i) v → ApproxAnnihilates (b j i) (small θ i) v) : Cong θ D 0 a b := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, κ, inferInstance, _, _, isInt_selectionMatrix fun _ => Prod.snd,
    isInt_selectionMatrix fun _ => Prod.snd, (eventually_all.2 h).mono fun i h => ?_⟩
  have (v : κ i → Cl) : ‖fun k : Unit × κ i => v k.2‖ = ‖v‖ := Prod.snd_surjective.pi_norm_comp v
  simpa [this] using h

variable [HasChart κ] [HasChart κ'] (Y : J → K.Sub Unit)

theorem Cong.test_le (c : Cong θ D ε a a') (h : ∀ j, IsInt (a j)) (h' : ∀ j, IsInt (a' j)) (p : 0 < θ) (q : 0 ≤ D) :
    test a' Y θ ≤ test a Y (θ + D) + 2 * ε + D / θ := by
  classical
  obtain s | s := le_or_gt 1 ε
  · linarith [test_le_one a' Y p, test_nonneg a Y (add_nonneg p.le q), div_nonneg q p.le]
  obtain ⟨δ, δ', _, _, _, _, μ, _, T, T', x, ⟨𝕜, y⟩, c⟩ := c
  have (i : σ) : ∃ ψ, Entries 𝕜.int ψ ∧ ((∀ v, ‖T' i *ᵥ v‖ = ‖v‖) → (ψ : Matrix (μ i) (δ' × κ' i) Cl) * T' i = 1) := by
    by_cases e : ∀ v, ‖T' i *ᵥ v‖ = ‖v‖
    exacts [(exists_left_inverse (Entries.coef (y i)) e).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨0, .zero, (absurd · e)⟩]
  choose ψ z e using this
  have r := c.mono fun i c => rank_one_sub (e i c.2.1)
  have l : ∀ᶠ i in σ.𝒰, (card (μ i) : ℝ) ≤ card (δ' × κ' i) := r.mono fun i r => le_of_add_le_of_nonneg_right r (Nat.cast_nonneg _)
  have n : ∀ᶠ i in σ.𝒰, (0 : ℝ) < card (δ' × κ' i) := (HasChart.nonempty (V := κ')).mono fun _ _ => Nat.cast_pos.2 Fintype.card_pos
  have : HasChart μ := ⟨(HasChart.poly (V := fun i => δ' × κ' i)).mono (l.mono fun _ => Nat.cast_le.1), by
    filter_upwards [c, n] with i c n using Fintype.card_pos_iff.1 (Nat.cast_pos.1 ((mul_pos (sub_pos.2 s) n).trans_le c.2.2.2.1))⟩
  have ε0 : 0 ≤ ε := by obtain ⟨i, c, l, n⟩ := (c.and (l.and n)).exists; nlinarith [c.2.2.2.1]
  have k (j) := isInt_copies (ν := fun _ => δ) (h j)
  have k' (j) := isInt_copies (ν := fun _ => δ') (h' j)
  have l₁ := length_le_corank (ε := ε) Y k' (isInt_mul ⟨𝕜, y⟩ ⟨𝕜, z⟩) p.le (by filter_upwards [c, r] with i c r; linarith [c.2.2.2.1])
  have l₂ := length_mul_le (θ := θ) (C := 1) Y (fun j => isInt_mul (k' j) ⟨𝕜, y⟩) ⟨𝕜, z⟩ (by simpa only [one_mul])
  have l₃ := length_le_of_implies (θ := θ + D) (θ' := θ) Y (fun j => isInt_mul (k j) x) (fun j => isInt_mul (k' j) ⟨𝕜, y⟩) fun j =>
    c.mono fun i c => by simpa only [approxKernel_mul_iff, approxKernel_blocks_iff] using c.2.2.2.2 j
  have l₄ := length_mul_le (θ := θ + D) (C := (1 - ε)⁻¹) Y k x (c.mono fun i c => (le_inv_mul_iff₀ (sub_pos.2 s)).2 c.2.2.1)
  simp only [Matrix.mul_assoc] at l₂
  rw [length_copies Y h'] at l₁
  rw [length_copies Y h, le_inv_mul_iff₀ (sub_pos.2 s)] at l₄
  generalize (fun j i => blocks (fun _ : δ => a j i) * T i) = b at l₃ l₄
  have l₅ : (1 - ε) * test b Y (θ + D) ≤ test a Y (θ + D) := by grw [test, test, ← l₄, mul_div_assoc]
  have l₆ : test a' Y θ ≤ length b Y (θ + D) / θ + ε := by grw [test, l₁, l₂, l₃, one_mul, add_div, mul_div_cancel_left₀ _ p.ne']
  nlinarith [length_div_le b Y p q, test_le_one b Y (add_pos_of_pos_of_nonneg p q)]

theorem test_le_of_rows (h : ∀ j, IsInt (a j)) (h' : ∀ j, IsInt (b j)) (p : 0 < θ) (q : 0 ≤ D)
    (c : ∀ j, ∀ᶠ i in σ.𝒰, ∃ E : Finset (ρ' j i), E.card ≤ ε * card (κ i) ∧
      ∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates (a j i) (small (θ + D) i) v → ∀ u ∉ E, ‖(b j i *ᵥ v) u‖ ≤ small θ i) :
    test b Y θ ≤ test a Y (θ + D) + Nat.card J * ε + D / θ := by
  grw [test, length_le_of_rows Y h h' p.le c, add_div, length_div_le a Y p q, mul_div_cancel_left₀ _ p.ne', add_right_comm]

theorem test_le_of_approxKernel_imp (h : ∀ j, IsInt (a j)) (h' : ∀ j, IsInt (b j)) (p : 0 < θ) (q : 0 ≤ D)
    (c : ∀ j, ∀ᶠ i in σ.𝒰, ∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates (a j i) (small (θ + D) i) v → ApproxAnnihilates (b j i) (small θ i) v) : test b Y θ ≤ test a Y (θ + D) + D / θ := by
  grw [test, length_le_of_implies Y h h' c, length_div_le a Y p q]

end SteinbergForms.Local
