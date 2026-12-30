import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.ReadingExchange

noncomputable section

open Finset Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.DeRham.Integral

variable {Ω R : Type} [AddCommGroup Ω] [Finite Ω] [AddCommGroup R] [Finite R] (M : Model) {s : Finset ℕ} {B : ℝ}

include M in
theorem logIndex_add (C D : AddSubgroup R) : logIndex C + logIndex D = logIndex (C ⊓ D) + logIndex (C ⊔ D) := by
  simpa using congrArg M.mass (M.infoMod_coneAdd C D).1

theorem logIndex_anti {C D : AddSubgroup R} (le : C ≤ D) : logIndex D ≤ logIndex C := by
  simpa only [logRange_mk] using logRange_mono (mk_factorsThrough le)

variable [IsAddCyclic R]

theorem mem_iff_card_nsmul (C : AddSubgroup R) (x : R) : x ∈ C ↔ Nat.card C • x = 0 := by
  have le : C ≤ (nsmulAddMonoidHom (α := R) (Nat.card C)).ker := fun x h =>
    congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, h⟩ : C)))
  exact SetLike.ext_iff.1 (AddSubgroup.eq_of_le_of_card_ge le <| by
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker]
    exact Nat.gcd_le_right _ Nat.card_pos) x

theorem sup_inf_le_of_cyclic (C D A : AddSubgroup R) : (C ⊔ D) ⊓ A ≤ C ⊓ A ⊔ D ⊓ A := by
  rintro x ⟨h, hA⟩
  obtain ⟨g, a, b, -, coprime, ha, hb⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (Nat.card D) (Nat.card_pos (α := C)))
  obtain ⟨c, hc, d, hd, e⟩ := AddSubgroup.mem_sup.1 h
  rw [mem_iff_card_nsmul, ha] at hc
  rw [mem_iff_card_nsmul, hb] at hd
  obtain ⟨u, v, one⟩ := Nat.isCoprime_iff_coprime.2 coprime
  refine AddSubgroup.mem_sup.2 ⟨v • b • x, (C ⊓ A).zsmul_mem ⟨?_, A.nsmul_mem hA _⟩ _, u • a • x,
    (D ⊓ A).zsmul_mem ⟨?_, A.nsmul_mem hA _⟩ _, by linear_combination (norm := module) one • x⟩ <;>
  · refine (mem_iff_card_nsmul _ _).2 ?_
    simp only [ha, hb, ← e]
    linear_combination (norm := module) b • hc + a • hd

theorem norm_sq_le_sum (A : AddSubgroup R) {C : ℕ → AddSubgroup R} (le : ∀ p, A ≤ C p) {η : M.Point R}
    (h : M.IsBarycentre s B (fun p _ => M.infoMod (C p)) η) :
    ‖η‖ ^ 2 ≤ ∑ p ∈ s, ∑ q ∈ s, log p / p * (log q / q) * logIndex (C p ⊔ C q) := by
  classical
  induction A using WellFoundedGT.induction generalizing C η with | _ A' ih
  obtain rfl | lt := eq_top_or_lt_top A'
  · obtain rfl : C = fun _ => ⊤ := funext fun p => top_le_iff.1 (le p)
    have zero : ‖M.infoMod (⊤ : AddSubgroup R)‖ = 0 := by
      rw [← sq_eq_zero_iff, M.norm_infoMod_sq]; simp [logIndex]
    rw [le_antisymm ((h.norm_le fun _ _ _ => zero.le).trans (by simp)) (EuclideanCone.norm_nonneg η)]
    simp [logIndex]
  obtain ⟨A, cov, -⟩ := exists_covBy_le_of_lt lt
  obtain ⟨η', h'⟩ := M.exists_isBarycentre h.prime h.pos fun p _ => M.infoMod (C p ⊔ A)
  have := M.norm_sq_le_of_inf_eq cov.le (C := fun p _ => C p) (J := fun p _ => C p ⊓ A = A') (fun p _ => by
    split_ifs with e
    exacts [e, (cov.eq_or_eq (le_inf (le p) cov.le) inf_le_right).resolve_left e]) h h'
  grw [this, ih A cov.lt (fun _ => le_sup_right) h', M.integral_of_primes, sq, sum_mul_sum]
  simp only [sum_mul, ← sum_add_distrib, ← sup_sup_distrib_right]
  refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
  have : logIndex (C p ⊔ C q ⊔ A) + (if C p ⊓ A = A' then 1 else 0) * (if C q ⊓ A = A' then 1 else 0) *
      (logIndex A' - logIndex A) ≤ logIndex (C p ⊔ C q) := by
    have := logIndex_anti (le_sup_left (a := C p ⊔ C q) (b := A))
    split_ifs with hp hq <;> try linarith
    have := logIndex_anti (sup_inf_le_of_cyclic (C p) (C q) A)
    rw [hp, hq, sup_idem] at this
    linarith [logIndex_add M (C p ⊔ C q) A]
  linear_combination (log p / p * (log q / q)) * this

def overlap (s : Finset ℕ) (d : ℕ → ℕ) : ℝ :=
  ∑ p ∈ s, ∑ q ∈ s, log p / p * (log q / q) * log ((d p).gcd (d q))

theorem overlap_mono {s t : Finset ℕ} (h : s ⊆ t) (d : ℕ → ℕ) : overlap s d ≤ overlap t d := by
  unfold overlap
  refine (sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg h ?_).trans (sum_le_sum_of_subset_of_nonneg h ?_) <;>
    intros <;> positivity

theorem dist_le_overlap {C : ℕ → AddSubgroup R} {η : M.Point R}
    (h : M.IsBarycentre s B (fun p _ => M.infoMod (C p)) η) :
    dist η ((weight s).toNNReal • M.whole R) ≤ √(overlap s fun p => Nat.card (C p)) := by
  refine le_sqrt_of_sq_le ?_
  have norm := norm_sq_le_sum M ⊥ (fun _ => bot_le) h
  have mass := h.mass_eq
  simp only [Points.mass_infoMod, M.integral_of_primes] at mass
  have key : ∑ p ∈ s, ∑ q ∈ s, (log p / p * (log q / q) * logIndex (C p ⊔ C q) -
      log p / p * logIndex (C p) * (log q / q) - log p / p * (log q / q * logIndex (C q)) +
      log p / p * (log q / q) * log (Nat.card R)) ≤ overlap s fun p => Nat.card (C p) := by
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    have : log (Nat.card ↥(C p ⊓ C q)) ≤ log ((Nat.card (C p)).gcd (Nat.card (C q))) :=
      log_le_log (mod_cast Nat.card_pos) (mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ Nat.card_pos)
        (Nat.dvd_gcd (AddSubgroup.card_dvd_of_le inf_le_left) (AddSubgroup.card_dvd_of_le inf_le_right)))
    linear_combination (log p / p * (log q / q)) * (this - logIndex_add M (C p) (C q) - logIndex_eq (C p ⊓ C q))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul] at key
  rw [EuclideanCone.dist_sq_eq, EuclideanCone.inner_smul_right, EuclideanCone.norm_smul, mul_pow, M.norm_whole_sq,
    M.inner_whole, coe_toNNReal _ (Window.weight_nonneg s), mass, weight]
  linarith

theorem integral_poles_le (prime : ∀ p ∈ s, p.Prime) (pos : 0 < B) (Z : Ω → R) (C : ℕ → AddSubgroup R)
    {H : M.Point Ω} {c : ℝ} (height : M.HeightLE H c) :
    (M.integral s fun p v => poles (M.atDepth v (B / p)) Z (C p) H) ≤
      ‖H‖ * √(overlap s fun p => Nat.card (C p)) + c / B := by
  let e : Ω × R ≃ R × Ω := (Equiv.prodComm _ _).trans (shearBy Z)
  set Y := M.relabel e (M.sum H 0) with hY
  obtain ⟨η, h⟩ := M.exists_isBarycentre prime pos fun p _ => M.infoMod (C p)
  have gain := h.sum_zero.gain_le (M.height_relabel (M.height_sum height M.height_zero) e)
  have eq (β : M.Pairing) (C) : poles β Z C H ≤ β.pair Y (M.sum (M.infoMod C) 0) - ⟪Y, M.sum (M.whole R) 0⟫ := by
    grw [β.inner_le_pair]
    rw [poles, ← β.pair_relabel e, ← β.pair_relabel e (M.sum H 0), ← M.info_fst, Points.infoMod, ← M.info_comp_fst]
    refine le_of_eq ?_
    congr 2 <;> exact M.relabel_info_eq e fun _ _ => Iff.rfl
  have near := Boxes.pair_sub_right M.innerPairing Y (M.sum η 0) ((weight s).toNNReal • M.sum (M.whole R) 0)
  simp only [Points.innerPairing_pair] at near
  rw [EuclideanCone.inner_smul_right, M.smul_sum, EuclideanCone.smul_zero, M.dist_sum_left,
    coe_toNNReal _ (Window.weight_nonneg s), show ‖Y‖ = ‖H‖ by simp [hY]] at near
  refine (M.integral_mono fun p _ v => eq _ _).trans ?_
  rw [M.integral_sub, M.integral_const]
  rw [Model.gain, add_zero] at gain
  linarith [mul_le_mul_of_nonneg_left (dist_le_overlap M h) (EuclideanCone.norm_nonneg H)]

end FontaineMazurTheory.DeRham.Integral
