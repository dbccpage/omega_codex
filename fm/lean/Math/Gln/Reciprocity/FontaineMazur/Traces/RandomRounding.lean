import Gln.Reciprocity.FontaineMazur.Traces.Representation
import Gln.Reciprocity.FontaineMazur.Traces.RandomRounding.Fibre
import Gln.Reciprocity.FontaineMazur.Traces.RandomRounding.Rounding

noncomputable section

open Finset Real CatZeroCone EuclideanCone
open scoped BigOperators

namespace FontaineMazurTheory.Traces.FrobGroup

def SeesMore (F : FrobGroup) {ι V : Type} [Fintype ι] [AddCommGroup V] [DistribMulAction F.Γ V]
    (χ : V →+ ι → UnitAddCircle) (m : ℕ) (ε : ℝ) (q j : ℕ) : Prop :=
  ∃ ignored : Finset ℕ, weight ignored ≤ ε ∧ ∀ g, IsConj (F.frob q) g → ∀ s : ι → Fin m, ∃ u : V,
    𝔼 i, ‖χ ((g ^ j)⁻¹ • u) i - (((s i : ℕ) / m : ℝ) : UnitAddCircle)‖ ≤ ε ∧
    ∀ p, F.Good p → p ∉ ignored → (q : ℝ) ^ j / exp 1 ≤ p → p < q ^ j →
      ∀ g', IsConj (F.frob p) g' → 𝔼 i, ‖χ (g'⁻¹ • u) i‖ ≤ ε

open Unseen in
theorem Level.exists_exceptions {F : FrobGroup} {H : Subgroup F.Γ} {γ Λ ε : ℝ} (M : F.Level H γ)
    {ι V : Type} [Fintype ι] [Nonempty ι] [AddCommGroup V] [Finite V] [DistribMulAction F.Γ V]
    (fixed : ∀ g ∈ H, ∀ v : V, g • v = v) (χ : V →+ ι → UnitAddCircle) {m K : ℕ} [NeZero K]
    (two : 2 ≤ m) (hΛ : γ ≤ Λ) (hε : ε ≤ Λ⁻¹) (fine : m * (m * ε + (K : ℝ)⁻¹) ≤ (16 * Λ ^ 2)⁻¹ ^ 2)
    (size : 200 * (log (Nat.card V) + log K + Fintype.card ι) ≤ Fintype.card ι * Λ) :
    ∃ exceptions : Finset ℕ, ∑ p ∈ exceptions, log p ≤ Λ ^ F.C₀ * 4 ∧ ∀ {q j : ℕ}, q.Prime →
      3 * F.first ≤ q → 1 ≤ j → F.SeesMore χ m ε q j → q ∈ exceptions := by
  have : NeZero m := ⟨by omega⟩
  have one : 1 ≤ Λ := by linarith [M.two_le]
  have half : 1 / 2 ≤ log m := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast two))
  let act : F.Γ →* Equiv.Perm (((V × (ι → ZMod m)) × Fin K) × (ι → ZMod m)) := .mk'
    (fun g => (((MulAction.toPerm g).prodCongr (.refl _)).prodCongr (.refl _)).prodCongr (.refl _))
    fun g h => by ext <;> simp [mul_smul]
  set x := M.info (rounded (m := m) K (fun ω : V × (ι → ZMod m) => χ ω.1) 0)
  have moved (g : F.Γ) : M.relabel (act g) x = M.info (rounded K (fun ω => χ (g⁻¹ • ω.1)) 0) :=
    M.relabel_info _ _
  have norm (y : V × (ι → ZMod m) → ι → UnitAddCircle) (a : _ → ι → ZMod m) :
      ‖M.info (rounded K y a)‖ = √(Fintype.card ι * log m) := by
    rw [M.norm_info (isUniform_rounded _ _), logRange_rounded]
  have sq : ‖x‖ ^ 2 = Fintype.card ι * log m := by rw [norm, sq_sqrt (by positivity)]
  have pos : 0 < ‖x‖ := by
    rw [norm]; exact sqrt_pos.2 (mul_pos (mod_cast Fintype.card_pos) (by linarith))
  obtain ⟨E, few, seen⟩ := (M.hasFibres act (fun g hg => by
      rw [MonoidHom.mem_ker]; ext <;> simp [act, fixed g hg]) (x := x)
    (M.isMark_info (isUniform_rounded _ _))).exists_seen (M.height_info _) pos
    (M.mass_info_eq_norm_sq _) M.two_le hΛ (by
      rw [sq, log_card_prod, log_card_prod, log_card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
        Nat.cast_pow, log_pow, Nat.card_eq_fintype_card (α := ι)]
      nlinarith [log_natCast_nonneg K, log_natCast_nonneg (Nat.card V)])
  refine ⟨E, few, fun {q j} prime large hj ⟨ignored, light, sees⟩ => by_contra fun notMem => ?_⟩
  obtain ⟨v, seen⟩ := seen q prime (by omega) notMem j hj
  choose u reads blind using fun s : ι → ZMod m =>
    sees _ (M.isConj ⟨prime, by omega⟩ v) fun i => ⟨(s i).val, ZMod.val_lt _⟩
  have close (g : F.Γ) (a : V × (ι → ZMod m) → ι → ZMod m)
      (h : ∀ ω, 𝔼 i, ‖χ (g⁻¹ • u ω.2) i - (((a ω i).val / m : ℝ) : UnitAddCircle)‖ ≤ ε) :
      dist (M.relabel (act g) x) (M.info (rounded K (fun ω => χ (g⁻¹ • (ω.1 + u ω.2))) a)) ^ 2 ≤
        (‖x‖ / Λ) ^ 2 := by
    rw [moved, div_pow, sq]
    refine (dist_info_rounded_sq_le _ a M.toPoints (fun ω => ?_) (by positivity) fine).trans ?_
    · simpa only [smul_add, map_add, Pi.add_apply, add_sub_cancel_left] using h ω
    · grw [← half]; exact le_of_eq (by ring)
  have frame := isFrame_rounded (K := K) (fun w => χ ((M.φ q v ^ j)⁻¹ • w)) u
  obtain ⟨p, prime', kept, lower, upper, v', lt⟩ := seen (M.isOpposite_info_infoSubWhole_for_noise frame)
    (M.height_info _) (M.noise_heightLE_infoSubWhole _) (by rw [norm, norm])
    (by rw [← map_pow]; exact le_of_sq_le_sq (close _ _ fun ω => reads ω.2) (by positivity))
    (light.trans hε)
  have good : F.Good p := ⟨prime', by
    have : 3 * (F.first : ℝ) ≤ (q : ℝ) ^ j := mod_cast large.trans (Nat.le_self_pow (by omega) q)
    rw [div_le_iff₀ (exp_pos 1)] at lower
    exact Nat.cast_le.1 (show (F.first : ℝ) ≤ p by nlinarith [exp_one_lt_d9])⟩
  have near := close (M.φ p v') 0 fun ω => by
    simpa using blind ω.2 p good kept lower upper _ (M.isConj good v')
  rw [moved] at near lt
  rw [EuclideanCone.inner_comm] at lt
  refine lt.not_ge (le_trans ?_ (M.noise_neg_dist_sq_le_inner_infoSubWhole (isUniform_rounded _ _)
    (isUniform_rounded (fun ω => χ ((M.φ p v')⁻¹ • (ω.1 + u ω.2))) 0) frame.right (fun ω ω' e => ?_)
    (by rw [logRange_rounded, logRange_rounded])))
  · grw [near, div_pow]
    gcongr
    exact le_self_pow₀ one two_ne_zero
  · simp only [Prod.mk.injEq] at e
    simp only [rounded, e, Pi.zero_apply]

theorem exists_exceptions (F : FrobGroup) : ∃ C : ℕ, ∀ {H : Subgroup F.Γ} {γ Λ : ℝ},
    Nonempty (F.Level H γ) → γ ≤ Λ → ∀ {ι V : Type} [Fintype ι] [Nonempty ι] [AddCommGroup V]
    [Finite V] [DistribMulAction F.Γ V], (∀ g ∈ H, ∀ v : V, g • v = v) →
    log (Nat.card V) ≤ Fintype.card ι * Λ → ∀ χ : V →+ ι → UnitAddCircle,
    ∃ exceptions : Finset ℕ, #exceptions ≤ Λ ^ C ∧ ∀ {q j m : ℕ}, q.Prime → 1 ≤ j → 2 ≤ m → m ≤ Λ →
      F.SeesMore χ m (Λ ^ C)⁻¹ q j → q ∈ exceptions := by
  refine ⟨16 * F.C₀ + 112, fun {H γ Λ} ⟨M⟩ hΛ ι V _ _ _ _ _ fixed size χ => ?_⟩
  have two := M.two_le.trans hΛ
  have one : 1 ≤ Λ := by linarith
  have large : 2 ^ 15 * Λ ≤ Λ ^ 16 := by rw [pow_succ Λ]; gcongr
  have hε : (Λ ^ (16 * F.C₀ + 112))⁻¹ ≤ ((Λ ^ 16) ^ 7)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by omega))
  obtain ⟨K, _, lower, upper⟩ : ∃ (K : ℕ) (_ : NeZero K), (Λ ^ 16) ^ 6 ≤ K ∧ log K ≤ 96 * Λ := by
    refine ⟨⌈Λ⌉₊ ^ 96, ⟨by positivity⟩, ?_, ?_⟩
    · rw [← pow_mul, Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil Λ) _
    · rw [Nat.cast_pow, log_pow]
      push_cast
      linarith [log_le_sub_one_of_pos (x := ⌈Λ⌉₊) (by positivity),
        Nat.ceil_lt_add_one (zero_le_one.trans one)]
  have each (m) (hm : m ∈ Icc 2 ⌊Λ⌋₊) := M.exists_exceptions (Λ := Λ ^ 16) (K := K)
    (ε := (Λ ^ (16 * F.C₀ + 112))⁻¹) fixed χ (mem_Icc.1 hm).1 (by linarith)
    (hε.trans (inv_anti₀ (by positivity) (le_self_pow₀ (by linarith) (by norm_num))))
    (by
      have le : m ≤ Λ ^ 16 := by linarith [(Nat.le_floor_iff (by positivity)).1 (mem_Icc.1 hm).2]
      grw [hε, ← lower, le]
      generalize Λ ^ 16 = L at large le
      have : 512 ≤ L := by linarith
      field_simp
      nlinarith)
    (by
      have : (1 : ℝ) ≤ Fintype.card ι := mod_cast Fintype.card_pos
      grw [← large]
      nlinarith)
  choose! E few mem using each
  refine ⟨range (3 * F.first) ∪ (Icc 2 ⌊Λ⌋₊).biUnion fun m => (E m).filter Nat.Prime, ?_,
    fun {q j m} prime hj hm le sees => ?_⟩
  · have card (m) (hm : m ∈ Icc 2 ⌊Λ⌋₊) : #((E m).filter Nat.Prime) ≤ 8 * (Λ ^ 16) ^ F.C₀ := by
      have := (card_nsmul_le_sum ((E m).filter Nat.Prime) (fun p => log p) (1 / 2) fun p hp =>
        le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast (mem_filter.1 hp).2.two_le))).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => log_natCast_nonneg p)
      rw [nsmul_eq_mul] at this
      linarith [few m hm]
    have moduli : #(Icc 2 ⌊Λ⌋₊) ≤ Λ := (Nat.le_floor_iff (by positivity)).1 (by simp)
    grw [card_union_le, card_biUnion_le, card_range]
    push_cast
    grw [sum_le_card_nsmul _ _ _ card, nsmul_eq_mul, moduli, M.first_le, hΛ, pow_add, pow_mul,
      ← large.trans (pow_le_pow_right₀ one (by norm_num : 16 ≤ 112))]
    nlinarith [one_le_pow₀ (n := F.C₀) (one_le_pow₀ (n := 16) one)]
  rcases lt_or_ge q (3 * F.first) with early | late
  · exact mem_union_left _ (mem_range.2 early)
  have hm := mem_Icc.2 ⟨hm, Nat.le_floor le⟩
  exact mem_union_right _ (mem_biUnion.2 ⟨m, hm, mem_filter.2 ⟨mem m hm prime late hj sees, prime⟩⟩)

end FontaineMazurTheory.Traces.FrobGroup
