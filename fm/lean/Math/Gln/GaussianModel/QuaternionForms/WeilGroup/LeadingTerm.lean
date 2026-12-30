import Gln.GaussianModel.QuaternionForms.WeilGroup.ClassicalExtensions

namespace QuaternionForms.Weil
open Subgroup Local Filter Topology WeilGroup
variable {D : Type} [Group D] [TopologicalSpace D] {R : ℝ → Subgroup D} {p : ℕ} [prime : Fact p.Prime] {q : D →* WeilGroup p}
  {A H J K : Subgroup D} {θ : D} {e f n : ℕ} {b r s u : ℝ}

variable (R q) in
structure Slope (J K : Subgroup D) (u : ℝ) : Prop where
  base : IsClassical R q J
  isOpen : IsOpen (K : Set D)
  normal : J ≤ normalizer (K : Set D)
  nonneg : 0 ≤ u
  last : ¬up R J (u + 1) ≤ K
  below : Below (up R J) K (u + 1)
  small : u + 2 ≤ J.relIndex (R 0)

variable (p) in
theorem kronecker (i : Irrational u) (l : 0 ≤ u) {ε : ℝ} (pos : 0 < ε) : ∃ e n : ℕ, ¬p ∣ e ∧ ¬p ∣ n ∧ |e * u - n| < ε := by
  obtain ⟨_, m, d⟩ := (dense_addSubgroupClosure_pair_iff (a := u * p) (b := p)).2 (by simpa [prime.1.ne_zero]) |>.exists_dist_lt (1 - u) pos
  obtain ⟨a, b, rfl⟩ := AddSubgroup.mem_closure_pair.1 m
  have (a : ℤ) : ¬p ∣ (1 + p * a).natAbs := by
    rw [← Int.natCast_dvd, dvd_add_left (dvd_mul_right _ _)]; exact mod_cast prime.1.not_dvd_one
  refine ⟨_, _, this a, this (-b), lt_of_le_of_lt ?_ d⟩
  convert abs_abs_sub_abs_le_abs_sub ((1 + p * a) * u) (1 + p * -b) using 1
  · simp [abs_of_nonneg l]
  · rw [dist_comm, Real.dist_eq]; ring_nf

variable (p) in
theorem exists_coprime {x : ℝ} (l : 0 ≤ x) : ∃ m : ℕ, ¬p ∣ m ∧ x < m ∧ m ≤ x + 2 := by
  obtain ⟨m, c, a, b⟩ : ∃ m : ℕ, ¬p ∣ m ∧ ⌊x⌋₊ < m ∧ m ≤ ⌊x⌋₊ + 2 := by
    by_cases c : p ∣ ⌊x⌋₊ + 1
    exacts [⟨⌊x⌋₊ + 1 + 1, mt (Nat.dvd_add_right c).1 prime.1.not_dvd_one, by omega, le_rfl⟩, ⟨_, c, by simp, by simp⟩]
  exact ⟨m, c, Nat.lt_of_floor_lt a, by rify at b; linarith [Nat.floor_le l]⟩

instance infinite_ram (t : ℝ) : Infinite (ramificationGroup p t) := not_finite_iff_infinite.1 fun _ => by
  have f := isFiltration_ram p
  obtain ⟨s, l⟩ := f.exists_subset ((Set.toFinite (ramificationGroup p t : Set (WeilGroup p))).diff (t := {1}) |>.isClosed.compl_mem_nhds (by simp))
  exact ram_ne_bot (p := p) (max s t) ((eq_bot_iff_forall _).2 fun g m => not_not.1 fun n =>
    l (f.anti (le_max_left _ _) m) ⟨f.anti (le_max_right _ _) m, n⟩)

theorem exists_relIndex_ge (H : Subgroup (WeilGroup p)) [Infinite H] (c : IsCompact (H : Set (WeilGroup p))) (n : ℕ) :
    ∃ U : Subgroup (WeilGroup p), IsOpen (U : Set (WeilGroup p)) ∧ n ≤ U.relIndex H := by
  have (w : WeilGroup p) : ∃ U : Subgroup (WeilGroup p), IsOpen (U : Set (WeilGroup p)) ∧ (w ∈ U → w = 1) := by
    obtain e | e := eq_or_ne w 1
    · exact ⟨⊤, isOpen_univ, fun _ => e⟩
    obtain ⟨x, n⟩ := DFunLike.ne_iff.1 (gal_injective.ne e)
    exact ⟨(MulAction.stabilizer (PadicAbsoluteGaloisGroup p) x).comap gal, (stabilizer_isOpen_of_isIntegral x).preimage continuous_subtype_val.fst, (absurd · n)⟩
  choose U o e using this
  let a : Fin n ↪ H := Fin.valEmbedding.trans (Infinite.natEmbedding H)
  let V := ⨅ (i) (j), U ((a i)⁻¹ * a j : H)
  have o : IsOpen (V : Set (WeilGroup p)) := by simpa only [V, coe_iInf] using isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => o _
  have : Finite (H ⧸ V.subgroupOf H) := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_isOpen o c)
  refine ⟨V, o, (Nat.card_fin n).ge.trans (Nat.card_le_card_of_injective (fun i => (a i : H ⧸ V.subgroupOf H)) fun i j k => ?_)⟩
  exact a.injective (inv_mul_eq_one.1 (Subtype.ext (e _ (mem_iInf.1 (mem_iInf.1 (mem_subgroupOf.1 (QuotientGroup.eq.1 k)) i) j))))

theorem Step.relIndex (k : Step R q J A e b) : A.relIndex (R 0) = e * J.relIndex (R 0) := by
  rw [← k.index, relIndex_mul_relIndex _ _ _ k.le k.base.le]

variable [IsTopologicalGroup D]

theorem relIndex_mul_le (h : IsFiltration R) (a : IsOpen (A : Set D)) (k : IsOpen (K : Set D)) (bl : Below R K r) (l : r < s) :
    A.relIndex (R s) * K.relIndex (R r) ≤ (A ⊓ K).relIndex (R r) := by
  have := h.index_ne (J := A ⊓ K) (a.inter k) r
  rw [← relIndex_inf_mul_relIndex] at this ⊢
  exact Nat.mul_le_mul_right _ (relIndex_le_of_le_right (le_inf (bl s l) (h.anti l.le)) (left_ne_zero_of_mul this))

namespace Over
variable (h : Over R q)
include h

theorem one_le (k : Step R q J A e b) : (1 : ℝ) ≤ e := Nat.one_le_cast_iff_ne_zero.2 (k.index ▸ h.index_ne k.base k.top.isOpen)

theorem below (k : Step R q J A e b) (l : b ≤ u) (bl : Below (up R J) K (u + 1)) : Below (up R A) K (b + e * (u - b) + 1) := fun s lt => by
  have := h.one_le k
  obtain ⟨v, rfl⟩ : ∃ v, s = b + e * (v - b) + 1 := ⟨b + (s - 1 - b) / e, by field⟩
  have lt : u < v := by nlinarith
  rw [h.high k (l.trans_lt lt)]; exact bl _ (by simpa)

theorem slope (s : Slope R q J K u) (k : Step R q J A e b) (z : 0 ≤ b) (l : b < u) : Slope R q A K (b + e * (u - b)) :=
  have := h.one_le k
  ⟨k.top, s.isOpen, k.le.trans s.normal, by nlinarith, h.high k l ▸ s.last, h.below k l.le s.below, by
    rw [k.relIndex]; push_cast; nlinarith [s.small]⟩

theorem rational (s : Slope R q J K u) : ¬Irrational u := fun i => by
  obtain ⟨θ, f, pos, d, large, t⟩ := h.exists_frobenius (K := K ⊓ J) (s.isOpen.inter s.base.isOpen) (10 ^ 4)
  have large : (10 : ℝ) ^ 4 ≤ p ^ f := mod_cast large
  obtain ⟨ε, z, H⟩ := h.stepanov.finite h.filt large (p ^ f * K.relIndex J)
  obtain ⟨e, n, ce, cn, near⟩ := kronecker p i s.nonneg (lt_min z one_pos)
  obtain ⟨J', k, nor⟩ := h.tame s.base ce
  have nor := nor (h.normalises s.base (cen_mono t le_rfl inf_le_right))
  have s' := h.slope s k le_rfl (s.nonneg.lt_of_ne' i.ne_zero)
  rw [zero_add, sub_zero] at s'
  obtain ⟨near, one⟩ := lt_min_iff.1 near
  have small : n ≤ J'.relIndex (R 0) := by rify; linarith [s'.small, (abs_lt.1 one).1]
  obtain ⟨A, w, cen, -⟩ := h.wild k.top nor d pos cn small
  have F := h.up k.top
  have ia : A.relIndex (up R J' (n + 1)) = p ^ f := by rw [w.one.relIndex F, h.zero k.top, w.index]
  have ik : 2 ≤ K.relIndex (up R J' (e * u + 1)) := (Nat.two_le_iff _).2 ⟨F.index_ne s.isOpen _, mt relIndex_eq_one.1 s'.last⟩
  have key (r) (l : 0 ≤ r) (a : n < r + ε) (b : e * u < r + ε) : ¬p ^ f * 2 ≤ (A ⊓ K).relIndex (up R J' (r + 1)) := by
    have := H J' k.top.le k.top.isOpen (A ⊓ K) (w.top.isOpen.inter s.isOpen) (normal_inf w.normal s'.normal) θ nor
      (cen_inf cen (cen_mono t k.top.le inf_le_left)) (by simp [d])
      (relIndex_inf_le.trans (Nat.mul_le_mul w.index.le (relIndex_le_of_le_right k.le (h.index_ne s.base s.isOpen)))) (r + 1) (by simpa)
      (le_inf (w.one.below _ (by linarith)) (s'.below _ (by linarith)))
    rify; linarith
  rw [abs_lt] at near
  obtain l | l := ((i.natCast_mul (m := e) (by rintro rfl; simp at ce)).ne_nat n).lt_or_gt
  · refine key _ s'.nonneg (by linarith) (by linarith) ?_
    grw [← relIndex_mul_le F w.top.isOpen s.isOpen s'.below (s := n + 1) (by simpa), ia, ik]
  · refine key n n.cast_nonneg (by linarith) (by linarith) ?_
    grw [inf_comm, ← relIndex_mul_le F s.isOpen w.top.isOpen w.one.below (s := e * u + 1) (by simpa), ia, ← ik, mul_comm]

theorem leading (s : Slope R q J K n) (d : deg (q θ) = f) (large : 10 ^ 4 ≤ p ^ f) (t : Centralises θ (R 0) (K ⊓ J)) (le : A ≤ J)
    (o : IsOpen (A : Set D)) (cen : Centralises θ J A) (ab : Abelian J A) (bl : Below (up R J) A (n + 1))
    (i : p ^ f - 1 ≤ A.relIndex (up R J (n + 1))) : A ⊓ up R J (n + 1) ≤ K := by
  have large : (10 : ℝ) ^ 4 ≤ p ^ f := mod_cast large
  obtain ⟨ε, z, H⟩ := h.stepanov.finite h.filt large ((K ⊓ A).relIndex J)
  have := H J s.base.le s.base.isOpen (K ⊓ A) (s.isOpen.inter o) (normal_inf s.normal (ab.normal le)) θ
    (h.normalises s.base (cen_mono t le_rfl inf_le_right)) (cen_inf (cen_mono t s.base.le inf_le_left) cen) (by simp [d]) le_rfl (n + 1) (by simp)
    (s.below.inf bl _ (by simpa))
  have ne := (h.up s.base).index_ne (J := K ⊓ A) (s.isOpen.inter o) (n + 1)
  rw [← relIndex_inf_mul_relIndex] at this ne
  by_contra k
  have two := (Nat.two_le_iff _).2 ⟨left_ne_zero_of_mul ne, mt relIndex_eq_one.1 k⟩
  rw [tsub_le_iff_right] at i
  rify at two i; push_cast at this; nlinarith

theorem decompose (c : IsClassical R q J) (le : A ≤ J) (l : A ⊓ up R J s ≤ K) : (up R J s ⊔ K ⊓ A) ⊓ A ≤ K := fun g ⟨m, a⟩ => by
  obtain ⟨x, i, y, j, rfl⟩ := (mem_sup_iff ((inf_le_right.trans le).trans (h.normal_up c s))).1 m
  exact mul_mem (l ⟨(A.mul_mem_cancel_right j.2).1 a, i⟩) j.1

theorem exists_leading (s : Slope R q J K n) : ∃ A ≤ J, IsClassical R q A ∧ Abelian J A ∧ A ⊓ up R J (n + 1) ≤ K :=
  have ⟨_, _, pos, d, large, t⟩ := h.exists_frobenius (K := K ⊓ J) (s.isOpen.inter s.base.isOpen) (10 ^ 4)
  have ⟨A, le, c, cen, ab, bl, i, _⟩ := h.abelian s.base (h.normalises s.base (cen_mono t le_rfl inf_le_right)) d pos n
  ⟨A, le, c, ab, h.leading s d large t le c.isOpen cen ab bl i⟩

theorem descend {P : Subgroup D → ℝ → Prop} (base : ∀ J, ∀ n : ℕ, Slope R q J K n → P J n)
    (step : ∀ J A u, ∀ l b : ℕ, Slope R q J K u → Step R q J A l b → l.Prime → b = (if l = p then 1 else 0) → b < u → P A (b + l * (u - b)) → P J u)
    (s : Slope R q J K u) : P J u := by
  obtain rfl | pos := s.nonneg.eq_or_lt
  · simpa using base J 0 (by simpa)
  wlog one : 1 < u generalizing J u
  · obtain ⟨l, le, hl⟩ := Nat.exists_infinite_primes (p + ⌊u⁻¹⌋₊ + 1)
    obtain ⟨A, k⟩ := h.cyclic s.base hl
    have ne : l ≠ p := by omega
    have big : 1 < l * u := (inv_lt_iff_one_lt_mul₀ pos).1 (Nat.lt_of_floor_lt (by omega))
    exact step _ _ _ _ _ s k hl rfl (by simpa [ne]) (this (h.slope s k (by positivity) (by simpa [ne]))
      (by simp only [ne, if_false]; push_cast; linarith) (by simpa [ne]))
  obtain ⟨d, ne, m, e⟩ : ∃ d : ℕ, d ≠ 0 ∧ ∃ m : ℤ, d * u = m := by
    obtain ⟨x, rfl⟩ := not_not.1 (h.rational s)
    exact ⟨x.den, x.den_nz, x.num, mod_cast x.den_mul_eq_num⟩
  clear pos
  induction d using induction_on_primes generalizing J u m with
  | zero => exact absurd rfl ne
  | one =>
    obtain rfl : u = m := by simpa using e
    lift m to ℕ using mod_cast s.nonneg
    exact base J m s
  | prime_mul l d hl ih =>
    obtain ⟨A, k⟩ := h.cyclic s.base hl
    set b := if l = p then 1 else 0 with eb
    have lt : b < u := lt_of_le_of_lt (mod_cast by grind) one
    exact step _ _ _ _ _ s k hl eb lt (ih (h.slope s k b.cast_nonneg lt) (by nlinarith [h.one_le k]) (right_ne_zero_of_mul ne)
      (m + d * b - d * l * b) (by push_cast at e ⊢; linarith))

end Over
end QuaternionForms.Weil
