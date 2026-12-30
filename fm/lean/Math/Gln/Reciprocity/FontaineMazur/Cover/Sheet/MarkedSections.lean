import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Arcs
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.FrobeniusTransport

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

open Bundle

variable {r σ η e : ℝ} {N : Net K r}

theorem sum_weight_translate_le (N : Net K r) {f : K → ℝ} (cont : Continuous f)
    (near : ∀ κ κ', dist κ κ' ≤ r → f κ ≤ f κ' + η) (g : K) :
    ∑ β ∈ N.points, N.weight β * f (g * β) ≤ ∑ β ∈ N.points, N.weight β * f β + 2 * η := by
  have int {φ : K → K} (h : Measurable φ) : Integrable fun κ => f (φ κ) :=
    (cont.integrable_of_hasCompactSupport (μ := volume.map φ) (.of_compactSpace _)).comp_measurable h
  have le {φ ψ : K → K} (hφ : Measurable φ) (hψ : Measurable ψ) (h : ∀ κ, dist (φ κ) (ψ κ) ≤ r) :
      ∫ κ, f (φ κ) ≤ (∫ κ, f (ψ κ)) + η := by
    simpa [integral_add (int hψ)] using integral_mono (int hφ) ((int hψ).add (integrable_const η)) fun κ => near _ _ (h κ)
  have a := le (N.measurable_round.const_mul g) (measurable_const_mul g) (by simpa using N.dist_le)
  have b := le measurable_id' N.measurable_round fun κ => (dist_comm ..).trans_le (N.dist_le κ)
  rw [integral_mul_left_eq_self] at a
  rw [N.sum_weight_mul, N.sum_weight_mul]
  linarith

namespace Window

structure HoldsEven (w : Window) (σ η : ℝ) (F : Pt K → ℝ) : Prop extends w.Holds F where
  near : ∀ v κ κ', dist κ κ' ≤ σ → F ⟨v, κ⟩ ≤ F ⟨v, κ'⟩ + η

variable {w : Window} {n m p q : ℕ} {d : ℝ} {S : (Pt OneSheet → ℝ) → E.Sub} {F : Pt K → ℝ} {b : ℝ → K → W.Sub} {Δ : Λ}
  {g : K}

theorem HoldsEven.sum_le (hF : w.HoldsEven σ η F) (hr : r ≤ σ) (hη : η ∈ Icc 0 1) (he : 0 ≤ e) (card : N.points.card * e ≤ η)
    {x y : K → ℝ} (hx : ∀ β ∈ N.points, x β ≤ N.weight β + e) (hy : ∀ β ∈ N.points, y β ≤ N.weight β + e) (v : ℝ) (g : K) :
    ∑ β ∈ N.points, ((F ⟨v, g * β⟩ + 4 * η) * x β + 2 * w.order * e) + ∑ β ∈ N.points, (w.order - F ⟨v, β⟩) * y β ≤
      w.order + (4 * w.order + 10) * η := by
  have pos := w.order_pos
  have η0 := hη.1
  have one : ∑ β ∈ N.points, N.weight β = 1 := by simpa using N.sum_weight_mul fun _ => 1
  have haar := sum_weight_translate_le N (f := fun κ => F ⟨v, κ⟩) (hF.continuous.comp (by fun_prop))
    (fun κ κ' h => hF.near v κ κ' (h.trans hr)) g
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (g := fun β => N.weight β * F ⟨v, g * β⟩ - N.weight β * F ⟨v, β⟩ +
    (w.order + 4 * η) * N.weight β + (4 * w.order + 4) * e) fun β hβ => ?_).trans ?_
  · obtain ⟨a₁, a₂⟩ := hF.mem_Icc ⟨v, g * β⟩
    obtain ⟨b₁, b₂⟩ := hF.mem_Icc ⟨v, β⟩
    have := mul_le_mul_of_nonneg_left (hy β hβ) (sub_nonneg.2 b₂)
    linear_combination (F ⟨v, g * β⟩ + 4 * η) * hx β hβ + this + e * a₂ + e * b₁ + 4 * e * hη.2
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, one, Finset.sum_const,
      nsmul_eq_mul]
    linear_combination haar + (4 * w.order + 4) * card

variable (w) in
structure IsDeep (n q : ℕ) (d : ℝ) (S : (Pt OneSheet → ℝ) → E.Sub) (N : Net K r) (b : ℝ → K → W.Sub) (g : K) (σ η e : ℝ)
    (Δ : Λ) : Prop where
  nonneg : 0 ≤ Δ
  contact_le : ∀ m < n, ∀ J ⊆ Finset.range n, m ∉ J → ∀ f : ℕ → ℝ, (∀ m, f m ∈ Icc 0 w.order) →
    d * contact Δ (S (base (w.notchedDivisor n {m} f))) (S (base (w.notchedDivisor n J f))) ≤ η * (w.width / n) * size Δ
  follows : ∀ m < n, ∀ β ∈ N.points,
    lengthMod Δ (b (w.point n (m % q)) β) (marksNear N (b (w.point n m)) (g ^ (m / q) * β) σ) ≤ e * size Δ

namespace Fits

variable (h : w.Fits P n d S) (t : Tensor E W T)
include h

theorem val_marked_le [IsSpace W] (hF : w.Holds F) (sheets : Finset K) : d * (val (w.marked n S t sheets b F) - 1) ≤
    ∑ m ∈ Finset.range n, w.width / n * ∑ β ∈ sheets, (w.order - F ⟨w.point n m, β⟩) * val (b (w.point n m) β) -
      w.order * w.width := by
  have key := mul_le_mul_of_nonneg_left (relVal_finset_sup_le_sum (Finset.range n ×ˢ sheets) (fun i =>
    t.left (S (base (w.notch n i.1 (F ⟨w.point n i.1, i.2⟩)))) ⊓ t.right (b (w.point n i.1) i.2)) (t.left (S (base w.cap))))
    h.pos.le
  rw [relVal_eq_val_sup_sub, sup_comm, t.val_left, IsSpace.dim_eq, mul_one, mul_sub, h.val_cap, Finset.sum_product] at key
  refine le_sub_iff_add_le.2 (le_trans (by unfold marked; linarith) (key.trans_eq ?_))
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun β _ => ?_
  have sub := Finset.singleton_subset_iff.2 hm
  have le := h.cap_le sub fun _ => hF.mem_Icc ⟨w.point n m, β⟩
  have v := h.val_sub sub fun _ => hF.mem_Icc ⟨w.point n m, β⟩
  simp only [notchedDivisor_singleton, Finset.sum_singleton] at le v
  rw [t.relVal_inf_left, relVal_of_ge le, ← mul_assoc, v]; ring

theorem lengthMod_notch_le (hF : w.HoldsEven σ η F) (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) (lt : m < n) (B : W.Sub) (κ : K) :
    d * lengthMod Δ (t.left (S (base (w.notch n m (F ⟨w.point n m, κ⟩)))) ⊓ t.right B) (w.marked n S t N.points b F) ≤
      w.width / n * (w.order * lengthMod Δ B (marksNear N (b (w.point n m)) κ σ) + η * val B * size Δ) := by
  set s := F ⟨w.point n m, κ⟩
  set s' := min w.order (s + η)
  have hs : s ∈ Icc 0 w.order := hF.mem_Icc _
  have ss' : s ≤ s' := le_min hs.2 (by linarith)
  have hs' : s' ∈ Icc 0 w.order := ⟨hs.1.trans ss', min_le_left ..⟩
  have sub : {m} ⊆ Finset.range n := by simpa
  have anti {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) : S (base (w.notch n m y)) ≤ S (base (w.notch n m x)) :=
    h.anti (w.isDivisor_notch lt hx).base (w.isDivisor_notch lt (hx.trans le)).base (base_mono (w.notch_mono n m le))
  have v := h.val_sub sub fun _ => hs
  have v' := h.val_sub sub fun _ => hs'
  have cap := h.cap_le sub fun _ => hs'
  simp only [notchedDivisor_singleton, Finset.sum_singleton] at v v' cap
  have first := lengthMod_of_ge hΔ (inf_le_inf_right (t.right B) (t.left_mono (anti hs.1 ss')))
  have second : lengthMod Δ (t.left (S (base (w.notch n m s'))) ⊓ t.right B) (w.marked n S t N.points b F) ≤ _ :=
    (lengthMod_mono le_rfl le_sup_right (sup_le_sup_left (by
      rw [marksNear, t.left_inf_right_finsetSup]
      refine Finset.sup_le fun β hβ => ?_
      rw [Finset.mem_filter] at hβ
      exact Finset.le_sup_of_le (b := (m, β)) (by simp [lt, hβ.1]) (inf_le_inf_right _ (t.left_mono
        (anti (hF.mem_Icc _).1 (le_min (hF.le _) (hF.near _ _ _ hβ.2)))))) _)).trans_eq
      (t.lengthMod_left_sup_left_inf_right hΔ cap B (marksNear N (b (w.point n m)) κ σ))
  have both := (lengthMod_triangle ..).trans (add_le_add first.le second)
  rw [t.val_inf, t.val_inf] at both
  set x := lengthMod Δ B (marksNear N (b (w.point n m)) κ σ)
  have : 0 ≤ x := lengthMod_nonneg ..
  have := h.pos
  have := w.width_pos
  have := size_nonneg hΔ
  have := CompleteMetricLattice.val_nonneg B
  have up : s' ≤ s + η := min_le_right ..
  linear_combination d * both + size Δ * val B * (v - v') + x * v' + w.width / n * x * hs'.1 +
    w.width / n * size Δ * val B * up

theorem lengthMod_arc_le (hF : w.HoldsEven σ η F) (hη : 0 ≤ η) (deep : w.IsDeep n q d S N b g σ η e Δ) {a : ℕ} {β : K}
    (hβ : β ∈ N.points) {I : Finset ℕ} (sub : I ⊆ arc n q a) :
    d * lengthMod Δ (t.left (S (base (w.notchedDivisor n I (w.along n q g β F)))) ⊓ t.right (b (w.point n a) β))
      (w.marked n S t N.points b F) ≤
      size Δ * (I.card * (w.width / n * (w.order * e + 2 * η * val (b (w.point n a) β)))) := by
  have hΔ := deep.nonneg
  induction I using Finset.induction with
  | empty => rw [notchedDivisor_empty, marked, lengthMod_of_le (inf_le_left.trans le_sup_left)]; simp
  | insert m I hm ih =>
    obtain ⟨mem, sub⟩ := Finset.insert_subset_iff.1 sub
    obtain ⟨lt, ha⟩ : m < n ∧ m % q = a := by simpa [arc] using mem
    have hI := sub.trans (arc_subset ..)
    have hf (m) : w.along n q g β F m ∈ Icc 0 w.order := hF.mem_Icc _
    set B := b (w.point n a) β
    have c := deep.contact_le m lt I hI hm _ hf
    have follows : lengthMod Δ B _ ≤ _ := ha ▸ deep.follows m lt β hβ
    have one : d * lengthMod Δ (t.left (S (base (w.notchedDivisor n {m} (w.along n q g β F)))) ⊓ t.right B) _ ≤ _ :=
      (w.notchedDivisor_singleton (f := w.along n q g β F)) ▸ h.lengthMod_notch_le t (N := N) (b := b) hF hη hΔ lt B (g ^ (m / q) * β)
    have slab (U U' : E.Sub) : contact Δ (t.left U ⊓ t.right B) (t.left U' ⊓ t.right B) = val B * contact Δ U U' := by
      simpa [inf_comm] using t.swap.contact_subquotientTensor hΔ (bot_le (a := B)) U U'
    rw [Finset.card_insert_of_notMem hm, Finset.insert_eq, h.union (by simpa) hI hf, t.left_sup_inf_right]
    refine (mul_le_mul_of_nonneg_left (lengthMod_sup_le hΔ ..) h.pos.le).trans ?_
    rw [slab]
    have := w.width_pos
    have := w.order_pos
    have := CompleteMetricLattice.val_nonneg B
    push_cast
    linear_combination ih sub + one + val B * c + w.width / n * w.order * follows

theorem lengthMod_marked_le [IsSpace W] (period : log p = q * (w.width / n)) (hp : p.Prime) (hq : 0 < q) {j : ℤ} (hj : j ≠ 0)
    {δ ϱ : ℝ} (hδ : 0 < δ) (hϱ : δ ≤ ϱ) {L D D' : Pt K → ℝ} (hL : 0 ≤ L) (hD : w.Holds D) (hD' : 0 ≤ D')
    (dom : Dominates (Pt.frob p g ^ j) δ D D') (hF : w.HoldsEven σ η (L + D)) (hF' : w.HoldsEven σ η (L + D')) {ϖ : Λ}
    (hϖ : 0 ≤ ϖ) (above : ϖ ≤ P p) (hr : r ≤ σ) (hη : η ∈ Icc 0 1) (he : 0 ≤ e) (card : N.points.card * e ≤ η)
    (deep : w.IsDeep n q d S N b g σ η e (ϱ • ϖ)) (span : ∀ v, SpansMod (δ • ϖ) N.points (b v) (η * size (δ • ϖ)))
    (dims : ∀ v, ∀ β ∈ N.points, val (b v β) ≤ N.weight β + e) :
    d * lengthMod (δ • ϖ) (w.marked n S t N.points b (L + D)) (w.marked n S t N.points b (L + D')) ≤
      w.width * (5 * w.order + 10) * η * size (δ • ϖ) := by
  have pos := h.pos
  have nonneg := smul_nonneg hδ.le hϖ
  have sz := size_nonneg nonneg
  have le := smul_le_smul_of_nonneg_left above hδ.le
  have zero (m : ℕ) := w.zero_mem_Icc
  have shallow {U U' : T.Sub} {c : ℝ} (hc : d * lengthMod (ϱ • ϖ) U U' ≤ size (ϱ • ϖ) * c) :
      d * lengthMod (δ • ϖ) U U' ≤ size (δ • ϖ) * c := by
    refine le_of_mul_le_mul_left ?_ (hδ.trans_le hϱ)
    rw [size_smul] at hc ⊢
    linear_combination d * mul_lengthMod_smul_le hϖ hδ.le hϱ U U' + δ * hc
  set Z := w.marked n S t N.points b (L + D)
  set Z' := w.marked n S t N.points b (L + D')
  set Y := Z.red (δ • ϖ) ⊓ Z'.red (δ • ϖ)
  have hY : (t.left (S (base w.cap))).red (δ • ϖ) ≤ Y := le_inf (Sub.red_mono le_sup_left _) (Sub.red_mono le_sup_left _)
  let cost (m : ℕ) (β : K) := (w.along n q g β (L + D) m + 4 * η) * val (b (w.point n (m % q)) β) + 2 * w.order * e
  have term (a) (β) (hβ : β ∈ N.points) :
      d * relVal ((t.left (S (base (w.notchedDivisor n (arc n q a) fun _ => 0))) ⊓ t.right (b (w.point n a) β)).red (δ • ϖ)) Y ≤
        size (δ • ϖ) * ∑ m ∈ arc n q a, w.width / n * cost m β := by
    set B := b (w.point n a) β
    have sub := arc_subset n q a
    have hf (m) : w.along n q g β (L + D) m ∈ Icc 0 w.order := hF.mem_Icc _
    have first := lengthMod_of_ge nonneg (inf_le_inf_right (t.right B) (t.left_mono (h.le_zero sub sub hf subset_rfl)))
    have fermat := t.red_inf_le nonneg (Sub.red_le_of_depth_le (h.red_arc_le period hp hq hj hδ hL hD hD' dom a β) le)
      (le_refl (B.red _))
    have both := (relVal_triangle _ _ Y).trans (add_le_add first.le
      ((relVal_inf_le ..).trans (add_le_add le_rfl (relVal_mono fermat le_rfl))))
    have x := shallow (h.lengthMod_arc_le t hF hη.1 deep hβ (subset_refl (arc n q a)))
    have x' := shallow (h.lengthMod_arc_le t hF' hη.1 deep hβ (subset_refl (arc n q a)))
    have sum : ∑ m ∈ arc n q a, w.width / n * cost m β = ∑ m ∈ arc n q a, (val B * ((w.order - 0) * (w.width / n) -
        (w.order - w.along n q g β (L + D) m) * (w.width / n)) + 2 * (w.width / n * (w.order * e + 2 * η * val B))) :=
      Finset.sum_congr rfl fun m hm => by simp only [cost, B, (Finset.mem_filter.1 hm).2]; ring
    rw [sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← h.val_sub sub zero, ← h.val_sub sub hf,
      Finset.sum_const, nsmul_eq_mul]
    rw [t.val_inf, t.val_inf] at both
    unfold lengthMod at x x'
    simp only [B, Z, Z'] at both ⊢
    linear_combination d * both + x + x'
  have arcs (a) : d * relVal ((t.left (S (base (w.notchedDivisor n (arc n q a) fun _ => 0)))).red (δ • ϖ)) Y ≤
      size (δ • ϖ) * ∑ m ∈ arc n q a, w.width / n * (∑ β ∈ N.points, cost m β + w.order * η) := by
    have x := (span (w.point n a)).relVal_left_le nonneg t (h.cap_le (arc_subset n q a) zero) hY
    have y := Finset.sum_le_sum (term a)
    have v := h.val_sub (arc_subset n q a) zero
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at y v ⊢
    rw [Finset.sum_comm] at y
    linear_combination d * x + y + η * size (δ • ϖ) * v
  have whole := Finset.sum_le_sum (s := Finset.range q) fun a _ => arcs a
  rw [← Finset.mul_sum, ← Finset.mul_sum] at whole
  replace whole := (mul_le_mul_of_nonneg_left (h.relVal_le_sum_arcs period hp hq t nonneg le hY) pos.le).trans whole
  unfold arc at whole
  rw [Finset.sum_fiberwise_of_maps_to fun m _ => Finset.mem_range.2 (Nat.mod_lt m hq),
    relVal_of_ge (inf_le_left.trans (Z.red_le_o nonneg)), val_o] at whole
  have dim : d * (val Z - 1) ≤ _ := h.val_marked_le t hF.toHolds N.points
  have count : ∑ m ∈ Finset.range n, (∑ β ∈ N.points, cost m β + _) ≤ _ := Finset.sum_le_sum fun m _ =>
    hF.sum_le hr hη he card (dims (w.point n (m % q))) (dims (w.point n m)) (w.point n m) (g ^ (m / q))
  have width : w.width / n * n = w.width := div_mul_cancel₀ _ (mod_cast h.count_pos.ne')
  have := w.width_pos
  change d * (val (Z.red (δ • ϖ)) - val Y) ≤ _
  rw [Sub.val_red nonneg, t.dim_eq, h.dim_eq, IsSpace.dim_eq]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at whole dim count
  linear_combination whole + size (δ • ϖ) * dim + size (δ • ϖ) * (w.width / n) * count +
    size (δ • ϖ) * (w.order + (5 * w.order + 10) * η) * width

end Fits

end Window

end FontaineMazurTheory.Cover.Sheet
