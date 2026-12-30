import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.PlacesByFrobenius
import Gln.Reciprocity.FontaineMazur.Registers.Model
import Gln.Reciprocity.FontaineMazur.Traces.Pairing
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.CanonicalApproximants

noncomputable section

open Finset Filter Topology MeasureTheory Real FontaineMazurTheory.Monodromy FontaineMazurTheory.Registers FontaineMazurTheory.Traces
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Fine

variable {Λ : DepthSpace} {J : Type} {δ : Λ} {θ ε ε' : ℝ}

theorem smul_pos_depth (hθ : 0 < θ) (h : 0 < δ) : 0 < θ • δ :=
  Depth.pos_of_size_pos (smul_nonneg hθ.le h.le) (by rw [size_smul]; exact mul_pos hθ (size_pos h))

structure Divides (s : Finset J) (d : J → Λ) (δ : Λ) : Prop where
  apart : Depth.Apart s d
  sum_eq : ∑ γ ∈ s, d γ = δ

namespace Divides

variable {s : Finset J} {d : J → Λ} (h : Divides s d δ)
include h

theorem le {γ} (mem : γ ∈ s) : d γ ≤ δ := h.sum_eq ▸ single_le_sum h.apart.nonneg mem

theorem sum_size : ∑ γ ∈ s, size (d γ) = size δ := by rw [← size_sum, h.sum_eq]

theorem inf {η : Λ} (nonneg : 0 ≤ η) (le : η ≤ δ) : Divides s (fun γ => η ⊓ d γ) η := by
  have apart := h.apart.of_le (d' := fun γ => η ⊓ d γ) (fun γ m => le_inf nonneg (h.apart.nonneg γ m)) fun _ _ => inf_le_right
  refine ⟨apart, le_antisymm (apart.sum_le nonneg fun _ _ => inf_le_left) ?_⟩
  refine (le_inf le_rfl (le.trans h.sum_eq.ge)).trans ?_
  exact le_sum_of_subadditive_on_pred (η ⊓ ·) (0 ≤ ·) (by simp [nonneg]) (fun _ _ => Depth.inf_add_le nonneg)
    (fun _ _ => add_nonneg) d h.apart.nonneg

end Divides

def Averages (F : Λ → ℝ) : Prop := ∀ δ η : Λ, δ ⊓ η = 0 → size (δ + η) * F (δ + η) = size δ * F δ + size η * F η

namespace Averages

variable {F H : Λ → ℝ}

theorem const (c : ℝ) : Averages fun _ : Λ => c := fun _ _ _ => by rw [size_add, add_mul]

theorem add (h : Averages F) (k : Averages H) : Averages fun δ => F δ + H δ := fun _ _ e => by
  linear_combination h _ _ e + k _ _ e

theorem sub (h : Averages F) (k : Averages H) : Averages fun δ => F δ - H δ := fun _ _ e => by
  linear_combination h _ _ e - k _ _ e

theorem const_mul (h : Averages F) (c : ℝ) : Averages fun δ => c * F δ := fun _ _ e => by linear_combination c * h _ _ e

theorem sum (s : Finset J) {F : J → Λ → ℝ} (h : ∀ j, Averages (F j)) : Averages fun δ => ∑ j ∈ s, F j δ :=
  fun _ _ e => by simp only [mul_sum, h _ _ _ e, sum_add_distrib]

theorem sum_eq (h : Averages F) {s : Finset J} {d : J → Λ} (k : Divides s d δ) :
    ∑ γ ∈ s, size (d γ) * F (d γ) = size δ * F δ := by
  rw [← k.sum_eq]; exact (k.apart.map_sum (F := fun δ => size δ * F δ) h).symm

theorem of_additive (hθ : 0 < θ) (add : ∀ δ η : Λ, δ ⊓ η = 0 → H (δ + η) = H δ + H η)
    (eq : ∀ δ, 0 < δ → F δ = H δ / size δ) : Averages fun δ => F (θ • δ) := by
  have (δ : Λ) (h : 0 ≤ δ) : size δ * F (θ • δ) = H (θ • δ) / θ := by
    obtain rfl | pos := h.eq_or_lt
    · simp [show H 0 = 0 by simpa using add 0 0]
    · have := size_pos pos
      rw [eq _ (smul_pos_depth hθ pos), size_smul]; field_simp
  intro δ η e
  have a := Depth.nonneg_left e
  have b := Depth.nonneg_right e
  simp only [this _ a, this _ b, this _ (add_nonneg a b)]
  rw [smul_add, add _ _ (Depth.smul_inf_smul_eq_zero e hθ.le hθ.le), add_div]

theorem defect {E : Bundle Λ} (hθ : 0 < θ) (x y : RealFiltration E.Sub) :
    Averages fun δ => defect (θ • δ) x y / size (θ • δ) :=
  of_additive (F := fun δ => FontaineMazurTheory.defect δ x y / size δ) (H := (FontaineMazurTheory.defect · x y)) hθ
    (fun _ _ e => by simp only [FontaineMazurTheory.defect, pairing_add_depth e, size_add]; ring) fun _ _ => rfl

end Averages

section Points

variable {G : Ground Λ} [Registers G] {Ω A : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]

theorem Averages.pair (hθ : 0 < θ) (y x : Point G Ω) : Averages fun δ => (G.pairingAt (θ • δ)).pair y x :=
  .of_additive (F := fun δ => (G.pairingAt δ).pair y x) (H := (pairing · y.filt x.filt)) hθ
    (fun _ _ e => pairing_add_depth e ..) fun _ h => Ground.pairingAt_pair h y x

theorem htLE_info {α : Type} (Z : Ω → α) : HtLE (Point.filt (G.points.info Z)) 0 := by
  have zero : HtLE (0 : RealFiltration G.Sub) 0 := Registers.point_zero (G := G) ▸ htLE_point 0
  by_cases u : IsUniform Z
  · obtain ⟨n, e, -, -, eq⟩ := G.points.exists_info_eq u
    rw [eq]
    refine HtLE.filt (e := G.perm _) ?_
    have : HtLE (Point.block G (Set.range Z) 1).filt 0 := htLE_point _
    simpa [Point.filt_sum] using (tensorAt G _).htLE_sum this zero
  · rwa [G.points.info_of_not_isUniform u]

instance isLocal_pairingAt (δ : Λ) : (G.pairingAt δ).IsLocal := by
  by_cases pos : 0 < δ
  swap
  · rw [Ground.pairingAt, dif_neg pos]; infer_instance
  refine ⟨fun {Ω _ _ _ _ Z Z'} h x => ?_⟩
  have noise : HtLE (Point.filt (G.points.noise Z')) (0 + 0) := (htLE_info Z').coneAdd (htLE_point _)
  rw [Ground.pairingAt_pair pos, Ground.pairingAt_pair pos, ← add_div]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (size_pos pos).le
  grw [pairing_le_inner_approximant pos _ (htLE_info Z), pairing_le_inner_approximant pos _ noise]
  simp only [add_zero, ← mul_add, EuclideanCone.inner_comm _ (approximant ..)]
  exact mul_nonpos_of_nonneg_of_nonpos (size_pos pos).le
    ((Point.isConeEmbedding_filt.isOpposite (G.points.isOpposite_info_infoSubWhole_for_noise h)).inner_add_inner_nonpos _)

theorem pairingAt_anti (h : 0 ≤ δ) (hθ : 0 < θ) {t : ℝ} (le : θ ≤ t) (y x : Point G Ω) :
    (G.pairingAt (t • δ)).pair y x ≤ (G.pairingAt (θ • δ)).pair y x := by
  obtain rfl | pos := h.eq_or_lt
  · simp
  have ht := hθ.trans_le le
  simp only [Ground.pairingAt_pair (smul_pos_depth hθ pos), Ground.pairingAt_pair (smul_pos_depth ht pos), size_smul,
    ← div_div]
  exact div_le_div_of_nonneg_right (antitoneOn_pairing_div h _ _ hθ ht le) (size_pos pos).le

theorem tendsto_pairingAt (P : PrimeDepths Λ) (hθ : 0 < θ) (y x : Point G Ω) :
    Tendsto (fun p => (G.pairingAt (θ • P p)).pair y x) (atTop ⊓ 𝓟 {p | p.Prime}) (𝓝 (G.points.innerPairing.pair y x)) := by
  have prime : ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p | p.Prime}, p.Prime := mem_inf_of_right (mem_principal_self _)
  have pos := prime.mono fun p hp => smul_pos_depth hθ (P.pos hp)
  rw [Points.innerPairing_pair]
  refine (tendsto_pairing_div_size (pos.mono fun _ => le_of_lt) ?_ y.filt x.filt).congr'
    (pos.mono fun _ h => (Ground.pairingAt_pair h y x).symm)
  exact (((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hθ).mono_left inf_le_left).congr'
    (prime.mono fun p hp => by simp [P.size_eq hp])

theorem abs_pair_sum_sub_le (pos : 0 < δ) {x x' : Point G Ω} {y y' : RealFiltration G.Sub} (h : dist y x.filt ≤ 1)
    (h' : dist y' x'.filt ≤ 1) (c : Point G (Ω × A)) (z : Point G A) :
    |(G.pairingAt δ).pair c (x.sum z) - (G.pairingAt δ).pair c (x'.sum z)| ≤ ‖c‖ * (3 + defect δ y y' / size δ) := by
  have s := size_pos pos
  have n := EuclideanCone.norm_nonneg c
  simp only [Ground.pairingAt_pair pos, Point.filt_sum]
  generalize tensorAt G (Placement.std (Ω × A) 0) = t
  have link (a b) : |pairing δ c.filt (t.sum a z.filt) - pairing δ c.filt (t.sum b z.filt)| ≤
      ‖c‖ * (size δ / 2 + defect δ a b) := by
    have self : defect δ z.filt z.filt = 0 :=
      le_antisymm (by have := defect_le_dist_sq pos.le z.filt z.filt; rw [dist_self] at this; linarith) (defect_nonneg pos.le ..)
    have d := defect_nonneg pos.le a b
    have := pairing_four_points pos.le c.filt 0 (t.sum a z.filt) (t.sum b z.filt)
    simp only [pairing_zero_left pos.le, t.defect_sum pos.le, self, sub_self, mul_zero, add_zero, sub_zero, G.dim_eq,
      one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((sqrt_le_left (by positivity)).2
      (by nlinarith [sq_nonneg (size δ / 2 - defect δ a b)])) n)
  have near {a b : RealFiltration G.Sub} (h : dist a b ≤ 1) : defect δ a b ≤ size δ / 2 := by
    have := defect_le_dist_sq pos.le a b
    grw [h] at this; linarith
  have a := link y x.filt
  have b := link y' x'.filt
  grw [near h] at a
  grw [near h'] at b
  rw [← sub_div, abs_div, abs_of_pos s, div_le_iff₀ s, mul_assoc, add_mul, div_mul_cancel₀ _ s.ne', abs_le]
  constructor <;> linarith [abs_le.1 a, abs_le.1 b, abs_le.1 (link y y'), mul_nonneg n s.le]

end Points

variable {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K} {p : ℕ} [Fintype J] {d : J → Λ}
  {Q Q' : K → J → Prop}

theorem exists_rounding (pos : 0 < ε) : ∃ r : SimpleFunc K K, ∀ k, dist k (r k) < ε := by
  obtain ⟨e, dense⟩ := TopologicalSpace.exists_dense_seq K
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun n => Metric.ball (e n) ε) (fun _ => Metric.isOpen_ball)
    fun k _ => Set.mem_iUnion.2 (dense.exists_dist_lt k pos)
  refine ⟨.nearestPt e (s.sup id), fun k => ?_⟩
  obtain ⟨n, mem, lt⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ k))
  rw [Metric.mem_ball', ← edist_lt_ofReal] at lt
  rw [dist_comm, ← edist_lt_ofReal]
  exact (SimpleFunc.edist_nearestPt_le e k (le_sup (f := id) mem)).trans_lt lt

variable (V p d ε Q) in
def AtMost : Prop := ∃ C : J → Set K, (∀ γ, MeasurableSet (C γ)) ∧
  ∑ γ, size (V.above p (C γ) ⊓ d γ) ≤ ε * log p ∧ ∀ γ, ∀ k ∉ C γ, Q k γ

theorem AtMost.mono (h : AtMost ε V p d Q) (le : ε ≤ ε') (imp : ∀ k γ, Q k γ → Q' k γ) : AtMost ε' V p d Q' :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans (by gcongr), fun γ k m => imp k γ (h.2.2 γ k m)⟩

variable (div : Divides univ d (P p))
include div

theorem AtMost.and (h : AtMost ε V p d Q) (h' : AtMost ε' V p d Q') : AtMost (ε + ε') V p d fun k γ => Q k γ ∧ Q' k γ := by
  obtain ⟨C, m, le, h⟩ := h
  obtain ⟨C', m', le', h'⟩ := h'
  refine ⟨fun γ => C γ ∪ C' γ, fun γ => (m γ).union (m' γ), ?_, fun γ k out => (not_or.1 out).imp (h γ k) (h' γ k)⟩
  grw [add_mul, ← le, ← le', ← sum_add_distrib]
  refine sum_le_sum fun γ mem => ?_
  have a := V.above_nonneg p (m γ)
  have b := V.above_nonneg p (m' γ)
  simp only [← size_add, inf_comm _ (d γ), V.above_union p (m γ) (m' γ)]
  exact size_mono ((inf_le_inf_left _ (sup_le (le_add_of_nonneg_right b) (le_add_of_nonneg_left a))).trans
    (Depth.inf_add_le (div.apart.nonneg γ mem) a b))

theorem atMost_all {ι : Type} {s : Finset ι} {ε : ι → ℝ} {Q : ι → K → J → Prop} (h : ∀ i ∈ s, AtMost (ε i) V p d (Q i)) :
    AtMost (∑ i ∈ s, ε i) V p d fun k γ => ∀ i ∈ s, Q i k γ := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨fun _ => ∅, by simp [div.apart.nonneg]⟩
  | cons a s _ ih =>
    simp only [sum_cons, forall_mem_cons] at h ⊢
    exact h.1.and div (ih h.2)

theorem AtMost.law_le (h : AtMost ε V p d Q) (hp : p.Prime) {s : Set K} (mem : ∀ k γ, Q k γ → k ∈ s) :
    (V.law p).real sᶜ ≤ ε := by
  obtain ⟨C, m, le, h⟩ := h
  have all := MeasurableSet.iInter m
  refine (measureReal_mono (s₁ := sᶜ) (s₂ := ⋂ γ, C γ) fun k out => Set.mem_iInter.2 fun γ =>
    by_contra fun n => out (mem k γ (h γ k n))).trans ?_
  rw [← V.size_above_div p all, div_le_iff₀ (log_pos (mod_cast hp.one_lt)),
    ← (div.inf (V.above_nonneg p all) (V.above_le p all)).sum_size]
  exact (sum_le_sum fun γ _ => size_mono (inf_le_inf_right _ (V.above_mono p all (m γ) (Set.iInter_subset _ _)))).trans le

theorem atMost_of_averages (r : SimpleFunc K K) {F : J → Λ → ℝ} {H : K → Λ → ℝ} (hF : ∀ γ, Averages (F γ))
    (hH : ∀ a, Averages (H a)) (nonneg : ∀ a γ δ, 0 < δ → 0 ≤ F γ δ + H a δ) {E : ℝ} (pos : 0 < E)
    (le : ∑ γ, size (d γ) * F γ (d γ) + ∑ a ∈ r.range, size (V.above p (r ⁻¹' {a})) * H a (V.above p (r ⁻¹' {a})) ≤
      ε * log p * E) : AtMost ε V p d fun k γ => ∃ δ, 0 < δ ∧ F γ δ + H (r k) δ ≤ E := by
  classical
  have m := r.measurableSet_preimage
  have cells (γ) := Divides.inf ⟨V.apart_above_fibre p r, V.sum_above_fibre p r⟩ (div.apart.nonneg γ (mem_univ _))
    (div.le (mem_univ γ))
  refine ⟨fun γ => r ⁻¹' {a | ∃ δ, 0 < δ ∧ F γ δ + H a δ ≤ E}ᶜ, fun _ => m _, le_of_mul_le_mul_right (le.trans' ?_) pos,
    fun _ _ => not_not.1⟩
  rw [← sum_congr rfl fun a _ => (hH a).sum_eq (div.inf (V.above_nonneg p (m {a})) (V.above_le p (m {a}))), sum_comm,
    ← sum_add_distrib, sum_mul]
  refine sum_le_sum fun γ mem => ?_
  rw [← (hF γ).sum_eq (cells γ), ← sum_add_distrib,
    ← ((cells γ).inf (le_inf (V.above_nonneg p (m _)) (div.apart.nonneg γ mem)) inf_le_right).sum_size, sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [inf_comm (V.above p (r ⁻¹' {a})), ← mul_add]
  obtain zero | lt := ((cells γ).apart.nonneg a ha).eq_or_lt
  · rw [← zero]; simpa using mul_nonpos_of_nonpos_of_nonneg ((size_mono inf_le_right).trans size_zero.le) pos.le
  by_cases good : ∃ δ, 0 < δ ∧ F γ δ + H a δ ≤ E
  · refine (mul_nonpos_of_nonpos_of_nonneg ?_ pos.le).trans (mul_nonneg (size_pos lt).le (nonneg a γ _ lt))
    refine (size_mono (inf_le_inf inf_le_left inf_le_right)).trans ?_
    rw [V.above_inf_eq_zero p (m _) (m _) (.preimage _ (Set.disjoint_singleton_right.2 (not_not.2 good))), size_zero]
  · exact mul_le_mul (size_mono inf_le_right) (le_of_not_ge fun h => good ⟨_, lt, h⟩) pos.le (size_pos lt).le

end FontaineMazurTheory.Fine
