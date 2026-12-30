import Gln.Reciprocity.FontaineMazur.Traces.Information
import Gln.Reciprocity.FontaineMazur.Traces.Digits

noncomputable section

open Finset Real CatZeroCone EuclideanCone
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Traces

variable {ℓ n : ℕ} {V σ σ' : Type} [AddCommGroup V] [Module (ZMod (ℓ ^ n)) V]
  {f : σ → V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)} {F : σ → V}
  {f' : σ' → V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)} {F' : σ' → V}

variable (f F) in
structure IsDual : Prop where
  self : ∀ i, f i (F i) = 1
  ne : ∀ {i j}, i ≠ j → f i (F j) = 0

variable [Fintype σ] [Fintype σ']

theorem IsDual.apply_sum (h : IsDual f F) (z : σ → ZMod (ℓ ^ n)) (i : σ) :
    f i (∑ j, z j • F j) = z i := by
  rw [map_sum, Fintype.sum_eq_single i fun j ne => by simp [h.ne ne.symm]]
  simp [h.self]

theorem log_ncard_pi {α : Type} (s : Set α) :
    log (Set.univ.pi fun _ : σ => s).ncard = Fintype.card σ * log s.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi _), Nat.card_fun]
  simp

theorem logRange_eq_card_mul {Ω α : Type} {Z : Ω → σ → α} {s : Set α} (mem : ∀ x i, Z x i ∈ s)
    (onto : ∀ z : σ → α, (∀ i, z i ∈ s) → ∃ x, Z x = z) :
    logRange Z = Fintype.card σ * log (Nat.card s) := by
  have : Set.range Z = Set.univ.pi fun _ => s :=
    Set.ext fun z => ⟨fun ⟨x, e⟩ i _ => e ▸ mem x i, fun hz => onto z fun i => hz i trivial⟩
  rw [logRange, this]
  exact log_ncard_pi s

namespace Digits

variable (S S' : Digits ℓ n)

variable (f) in
def reading (x : V) (i : σ) : ZMod (ℓ ^ n) := S.top (f i x)

variable (f F) in
def kept (x : V) : V := x - ∑ i, S.low (f i x) • F i

variable {S S'} in
theorem tops_le_tops_of_le (le : S'.k ≤ S.k) : S.primePowerIdeal₂ ≤ S'.primePowerIdeal₂ :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ le)

theorem apply_kept (h : IsDual f F) (x : V) (i : σ) : f i (S.kept f F x) = S.top (f i x) := by
  rw [kept, map_sub, h.apply_sum, top]

theorem kept_add (x : V) {y : V} (h : ∀ i, f i y ∈ S.primePowerIdeal₂) : S.kept f F (x + y) = S.kept f F x + y := by
  simp only [kept, map_add, S.low_add_of_mem_highDigitSet _ (h _), add_sub_right_comm]

theorem reading_add_sum_of_mem_tops (h : IsDual f F) (x : V) {z : σ → ZMod (ℓ ^ n)} (hz : ∀ i, z i ∈ S.primePowerIdeal₂) :
    S.reading f (x + ∑ i, z i • F i) = S.reading f x + z := funext fun i => by
  rw [reading, map_add, h.apply_sum, S.top_add_of_mem_highDigitSet _ (hz i)]
  rfl

theorem isFrame_kept (h : IsDual f F) : IsFrame (S.kept f F) fun x i => S.low (f i x) where
  exists_pair x y := by
    have low (i : σ) : S.low (f i (S.kept f F x + ∑ j, S.low (f j y) • F j)) = S.low (f i y) := by
      rw [map_add, h.apply_sum, S.apply_kept h]
      exact S.low_eq (S.low_mem _) (by simpa using S.top_mem _)
    refine ⟨_, ?_, funext low⟩
    rw [kept]
    simp only [low, add_sub_cancel_right]
  eq x y same low := by
    have (i : σ) : S.low (f i x) = S.low (f i y) := congrFun low i
    simpa [kept, this] using same

theorem isUniform_kept (h : IsDual f F) : IsUniform (S.kept f F) := (S.isFrame_kept h).left

variable [NeZero ℓ] [Finite V]

theorem logRange_kept (h : IsDual f F) :
    logRange (S.kept f F) = log (Nat.card V) - Fintype.card σ * (S.k * log ℓ) := by
  rw [← (S.isFrame_kept h).logRange_add, logRange_eq_card_mul (s := S.set)
    (Z := fun x i => S.low (f i x)) (fun _ _ => S.low_mem _) fun z hz =>
      ⟨∑ j, z j • F j, funext fun i => by simp only [h.apply_sum, S.low_of_mem (hz i)]⟩, card_set]
  simp

theorem isUniform_coordinateReading_comp (h : IsDual f F) {K : V → V}
    (hK : ∀ x (z : σ → ZMod (ℓ ^ n)), (∀ i, z i ∈ S.primePowerIdeal₂) →
      K (x + ∑ i, z i • F i) = K x + ∑ i, z i • F i) :
    IsUniform (fun x => S.reading f (K x)) ∧
      logRange (fun x => S.reading f (K x)) = Fintype.card σ * S.logCardTops := by
  have top (x : V) (i : σ) : S.reading f x i ∈ S.primePowerIdeal₂ := S.top_mem (f i x)
  have move (x : V) (z : σ → ZMod (ℓ ^ n)) (hz : ∀ i, z i ∈ S.primePowerIdeal₂) :
      ∃ a, ∀ y, S.reading f (K y) = S.reading f (K x) → S.reading f (K (y + a)) = z := by
    have mem (i : σ) : (z - S.reading f (K x)) i ∈ S.primePowerIdeal₂ := S.primePowerIdeal₂.sub_mem (hz i) (top (K x) i)
    refine ⟨∑ i, (z - S.reading f (K x)) i • F i, fun y e => ?_⟩
    rw [hK y _ mem, S.reading_add_sum_of_mem_tops h _ mem, e, add_sub_cancel]
  refine ⟨isUniform_of_translate fun x y => move x _ (top (K y)), ?_⟩
  rw [logRange_eq_card_mul (Z := fun x => S.reading f (K x)) (s := S.primePowerIdeal₂) (fun x => top (K x)),
    SetLike.coe_sort_coe, S.log_card_highDigitSet]
  intro z hz
  obtain ⟨a, ha⟩ := move 0 z hz
  exact ⟨0 + a, ha 0 rfl⟩

theorem isUniform_coordinateReading (h : IsDual f F) : IsUniform (S.reading f) :=
  (S.isUniform_coordinateReading_comp h (K := id) fun _ _ _ => rfl).1

theorem logRange_coordinateReading (h : IsDual f F) : logRange (S.reading f) = Fintype.card σ * S.logCardTops :=
  (S.isUniform_coordinateReading_comp h (K := id) fun _ _ _ => rfl).2

theorem neg_carry_le_inner (P : Points) (h : IsDual f F) (h' : IsDual f' F') (le : S'.k ≤ S.k)
    {K : Set (ZMod (ℓ ^ n))} (hK : ∀ x i, f i x - f i (S'.kept f' F' x) ∈ K) :
    -(2 * (Fintype.card σ * S.carry K)) ≤ ⟪P.info (S.reading f), P.noise (S'.kept f' F')⟫ := by
  obtain ⟨uniform, range⟩ := S.isUniform_coordinateReading_comp h (K := S'.kept f' F') fun x z hz =>
    S'.kept_add x fun j => tops_le_tops_of_le le <| by
      simp only [map_sum, map_smul]
      exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (hz i)
  have near := P.dist_info_sq_le_card_mul (S.isUniform_coordinateReading h) uniform (S.carries K).toFinite
    fun x i => by simpa [reading] using S.top_add_sub_mem (f i (S'.kept f' F' x)) (hK x i)
  rw [Nat.card_eq_fintype_card, ← carry] at near
  have := P.noise_neg_dist_sq_le_inner_infoSubWhole (S.isUniform_coordinateReading h) uniform (S'.isUniform_kept h')
    (fun x y e => congrArg (S.reading f) e) (by rw [range, S.logRange_coordinateReading h])
  linarith

end Digits

end FontaineMazurTheory.Traces
