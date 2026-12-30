import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.BumpFunctions
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.FlagFiltration

noncomputable section

open MeasureTheory Set Real Filter MetricLattice

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
  {𝒱 : Set T.Place} {D E : Pt K → ℝ} {B Ψ : Set (Pt K)} {s r d A θ : ℝ} {S : ℝ → (Pt K → ℝ) → G.Sub}

namespace HasMeasures

variable (hS : HasMeasures T g S) (pos : 0 < d)
include hS pos

theorem sup (hD : g.IsDivisor D) (hE : g.IsDivisor E) : S d (D ⊔ E) = S d D ⊓ S d E :=
  hS.map_sup pos (eventually_isLip hD).exists.choose_spec (eventually_isLip hE).exists.choose_spec

theorem anti (hD : g.IsDivisor D) (hE : g.IsDivisor E) (le : D ≤ E) : S d E ≤ S d D := by
  rw [← sup_of_le_right le, hS.sup pos hD hE]; exact inf_le_left

theorem val (hD : g.IsDivisor D) (le : ∫ x, D x ≤ d) : val (S d D) = 1 - (∫ x, D x) / d := by
  rw [hS.val_eq pos (eventually_isLip hD).exists.choose_spec, max_eq_left (sub_nonneg.2 ((div_le_one pos).2 le))]

theorem zero : S d 0 = ⊤ := eq_of_le_of_val_le le_top (by rw [hS.val pos .zero (by simpa using pos.le)]; simp)

theorem add (hD : g.IsDivisor D) (hE : g.IsDivisor E) (apart : Disjoint (tsupport D) (tsupport E)) :
    S d (D + E) = S d D ⊓ S d E := by
  rw [← hS.sup pos hD hE]
  refine congrArg _ (funext fun w => ?_)
  have h₁ : 0 ≤ D w := hD.nonneg w
  have h₂ : 0 ≤ E w := hE.nonneg w
  by_cases h : w ∈ tsupport D
  · simp [image_eq_zero_of_notMem_tsupport (apart.notMem_of_mem_left h), h₁]
  · simp [image_eq_zero_of_notMem_tsupport h, h₂]

theorem path_anti (p : Path g A θ D) : ∀ j < p.length, S d (p.divisor (j + 1)) ≤ S d (p.divisor j) := fun j hj =>
  hS.anti pos (p.isLip j hj.le).isDivisor (p.isLip _ hj).isDivisor (sub_nonneg.1 (p.isThin j hj).nonneg)

end HasMeasures

variable (g s r B Ψ) in
structure Source where
  length : ℕ
  piece : ℕ → Pt K → ℝ
  centre : ℕ → Pt K
  nonneg : 0 ≤ s
  isDivisor : ∀ l < length, g.IsDivisor (piece l)
  le : ∀ l < length, ∀ w, piece l w ≤ s
  near : ∀ l < length, ∀ w ∈ tsupport (piece l), g.dist (centre l) w < r
  mem : ∀ l < length, centre l ∈ B
  one_notMem : 1 ∉ Ψ
  apart : ∀ l < length, ∀ i < l, ∀ w ∈ tsupport (piece l), ∀ w' ∈ tsupport (piece i), w' * w⁻¹ ∈ Ψ

namespace Source

variable (P : Source g B Ψ s r) {l : ℕ} {w : Pt K}

def sum (l : ℕ) : Pt K → ℝ := ∑ i ∈ Finset.range l, P.piece i

abbrev total : Pt K → ℝ := P.sum P.length

@[simp] theorem sum_zero : P.sum 0 = 0 := rfl

theorem sum_succ (l : ℕ) : P.sum (l + 1) = P.sum l + P.piece l := Finset.sum_range_succ ..

theorem isDivisor_sum (h : l ≤ P.length) : g.IsDivisor (P.sum l) :=
  .sum fun i hi => P.isDivisor i ((Finset.mem_range.1 hi).trans_le h)

theorem exists_piece (h : w ∈ tsupport (P.sum l)) : ∃ i < l, w ∈ tsupport (P.piece i) := by
  induction l with
  | zero => simp at h
  | succ l ih =>
    rw [sum_succ] at h
    exact Nat.exists_lt_succ_right.2 ((tsupport_add _ _ h).imp_left ih)

theorem exists_centre (h : w ∈ tsupport P.total) : ∃ z ∈ B, g.dist z w < r :=
  let ⟨i, hi, hw⟩ := P.exists_piece h
  ⟨_, P.mem i hi, P.near i hi w hw⟩

theorem disjoint (h : l < P.length) : Disjoint (tsupport (P.sum l)) (tsupport (P.piece l)) :=
  disjoint_left.2 fun w hw hl => (P.exists_piece hw).elim fun i hi =>
    P.one_notMem (by simpa using P.apart l h i hi.1 w hl w hi.2)

theorem sum_le (h : l ≤ P.length) (w : Pt K) : P.sum l w ≤ s := by
  induction l with
  | zero => exact P.nonneg
  | succ l ih =>
    by_cases hw : w ∈ tsupport (P.sum l)
    · simpa [sum_succ, image_eq_zero_of_notMem_tsupport ((P.disjoint h).notMem_of_mem_left hw)] using ih (by omega)
    · simpa [sum_succ, image_eq_zero_of_notMem_tsupport hw] using P.le l h w

theorem integral_total : ∫ w, P.total w = ∑ l ∈ Finset.range P.length, ∫ w, P.piece l w := by
  simp only [sum, Finset.sum_apply]
  exact integral_finsetSum _ fun l hl => (P.isDivisor l (Finset.mem_range.1 hl)).integrable

theorem next (hS : HasMeasures T g S) (pos : 0 < d) :
    ∀ l < P.length, S d (P.sum (l + 1)) = S d (P.sum l) ⊓ S d (P.piece l) := fun l h => by
  rw [sum_succ, hS.add pos (P.isDivisor_sum h.le) (P.isDivisor l h) (P.disjoint h)]

theorem contacts (hS : HasMeasures T g S) (band : IsBand 𝒱) {F c : ℝ} (hr : r ≤ 1 / 2) (freq : ∀ z ∈ B, z.freq ≤ F)
    (hc : 0 ≤ c) (mass : ∀ v ∈ 𝒱, T.kernel v Ψ ≤ .ofReal c) : ∀ᶠ d in atTop, ∀ t ≥ (0 : ℝ),
    d * ∑ l ∈ Finset.range P.length, contact (t • T.depth 𝒱) (S d (P.sum l)) (S d (P.piece l)) ≤
      (∫ w, P.total w) * (2 * F * (s * c) * volume.real 𝒱) := by
  simp only [integral_total, Finset.mul_sum, Finset.sum_mul]
  suffices ∀ l ∈ Finset.range P.length, ∀ᶠ d in atTop, ∀ t ≥ (0 : ℝ), d * contact (t • T.depth 𝒱) (S d (P.sum l))
      (S d (P.piece l)) ≤ (∫ w, P.piece l w) * (2 * F * (s * c) * volume.real 𝒱) from
    ((eventually_all_finset _).2 this).mono fun d h t ht => Finset.sum_le_sum fun l hl => h l hl t ht
  intro l hl
  rw [Finset.mem_range] at hl
  have hξ := P.isDivisor l hl
  have hE := P.isDivisor_sum hl.le
  obtain ⟨A, lξ, lE⟩ := ((eventually_isLip hξ).and (eventually_isLip hE)).exists
  filter_upwards [hS.thick lξ lE (P.disjoint hl).symm, eventually_ge_atTop 0] with d thick d0 t ht
  have t0 := smul_nonneg ht band.depth_pos.le
  rw [contact_comm t0, ← integral_mul_const]
  refine (ge_of_tendsto (thick band.measurable band.ne_top) ((eventually_ge_atTop t).mono fun t' le =>
    mul_le_mul_of_nonneg_left (contact_mono t0 (smul_le_smul_of_nonneg_right le band.depth_pos.le) ..) d0)).trans
    (integral_mono_of_nonneg (.of_forall fun w => mul_nonneg (hξ.nonneg w) (integral_nonneg (green_nonneg hE.nonneg w)))
      (hξ.integrable.mul_const _) (.of_forall fun w => ?_))
  by_cases hw : w ∈ tsupport (P.piece l)
  swap
  · simp [image_eq_zero_of_notMem_tsupport hw]
  refine mul_le_mul_of_nonneg_left (setIntegral_le_mul_real band.ne_top fun v hv => ⟨green_nonneg hE.nonneg w v, ?_⟩)
    (hξ.nonneg w)
  have fr : w.freq ≤ 2 * F := by
    linarith [Gauge.frequency_le_of_dist_le₂ ((P.near l hl w hw).le.trans hr) (by norm_num), freq _ (P.mem l hl)]
  refine mul_le_mul fr ?_ (integral_nonneg fun φ => hE.nonneg (φ * w)) (w.frequency_pos₂.le.trans fr)
  refine (integral_le_mul_real (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mass v hv))
    (fun _ => ⟨hE.nonneg _, P.sum_le hl.le _⟩) fun φ ne => ?_).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hc (mass v hv)) P.nonneg)
  obtain ⟨i, hi, mem⟩ := P.exists_piece (subset_tsupport _ ne)
  simpa using P.apart l hl i hi w hw _ mem

theorem values {B' : Set (Pt K)} {r' : ℝ} {V : G.Sub} {Y : Pt K → G.Sub} (sub : B ⊆ B') (hs : s ≤ r') (hr : r ≤ r')
    (h : ∀ z ∈ B', ∀ {A' E}, IsLip g A' E → (∀ y, E y ≤ r') → Function.support E ⊆ g.ball z r' →
      V ≤ G.tensor.left (S d E) ⊔ G.tensor.right (Y z)) :
    ∀ l < P.length, V ≤ G.tensor.left (S d (P.piece l)) ⊔ G.tensor.right (Y (P.centre l)) := fun l hl =>
  h _ (sub (P.mem l hl)) (eventually_isLip (P.isDivisor l hl)).exists.choose_spec (fun w => (P.le l hl w).trans hs)
    fun w hw => (P.near l hl w (subset_tsupport _ hw)).trans_le hr

theorem exists_isBridge (hS : HasMeasures T g S) (band : IsBand 𝒱) {δ δ' ω R r' e F c : ℝ} {B' : Set (Pt K)}
    {η : Pt K → RealFiltration G.Sub} {Y Y' : Set (RealFiltration G.Sub)} (hδ : 0 < δ) (hδ' : 0 < δ') (hω : 0 < ω) (hR : ω ≤ R)
    (sections : HasSections g S η ω r' B' D ((2 * R * δ) • T.depth 𝒱) e) (sub : B ⊆ B') (hs : s ≤ r') (hr : r ≤ r')
    (hD : g.IsDivisor D) (pos : 0 < ∫ w, D w) (degrees : ∫ w, D w ≤ (1 + ω / R) * ∫ w, P.total w)
    (schwarz : ∀ᶠ d in atTop, (S d D).red ((2 * R * δ) • T.depth 𝒱) ≤ (S d P.total).red ((2 * R * δ) • T.depth 𝒱))
    (half : r ≤ 1 / 2) (freq : ∀ z ∈ B, z.freq ≤ F) (hc : 0 ≤ c) (mass : ∀ v ∈ 𝒱, T.kernel v Ψ ≤ .ofReal c)
    (deep : 2 * F * (s * c) ≤ ω * δ') (error : (⌊2 * R / ω⌋₊ + 1) * e ≤ ω * ((∫ w, D w) / 2) * (δ * volume.real 𝒱))
    (source : ∀ z ∈ B, (η z).IsBounded R ∧ η z ∈ Y) (target : ∀ x ∈ tsupport D, (η x).IsBounded R ∧ η x ∈ Y') :
    ∃ m n Θ ρ Z, IsMean Y m ∧ IsMean Y' n ∧ Θ.IsBounded ρ ∧ val Z < 1 ∧
      IsBridge (δ' • T.depth 𝒱) (δ • T.depth 𝒱) (9 * ω) m n Θ Z := by
  obtain ⟨A, sections⟩ := sections
  obtain ⟨d, sections, schwarz, contacts, dD, dE⟩ := (sections.and_eventually (schwarz.and
    ((P.contacts hS band half freq hc mass).and ((eventually_ge_atTop (∫ w, D w)).and
      (eventually_ge_atTop (∫ w, P.total w)))))).exists
  obtain ⟨p, sections⟩ := sections 1 one_pos
  have d0 := pos.trans_le dD
  have R0 := hω.trans_le hR
  have v0 := band.pos
  have hE := P.isDivisor_sum le_rfl
  have twice : (∫ w, D w) / 2 ≤ ∫ w, P.total w := by
    nlinarith [(div_le_one R0).2 hR, show 0 ≤ ∫ w, P.total w from integral_nonneg hE.nonneg]
  have E0 := (half_pos pos).trans_le twice
  have vE := hS.val d0 hE dE
  have vD := hS.val d0 hD dD
  have lt : val (S d P.total) < 1 := by rw [vE]; exact sub_lt_self _ (div_pos E0 d0)
  have first : S d (p.divisor 0) = ⊤ := by rw [p.first, hS.zero d0]
  obtain ⟨Θ, ρ, bounded, bridge⟩ := Principle.exists_isBridge (E := fun l => S d (P.sum l)) (X := fun j => S d (p.divisor j))
    (e := e / d) (smul_depth_pos hδ band.depth_pos) (smul_depth_pos hδ' band.depth_pos) hω hR (hS.zero d0) (P.next hS d0)
    first (hS.path_anti d0 p) (fun l hl => (source _ (P.mem l hl)).1) (fun j hj => (target _ (p.point_mem j hj)).1)
    (fun c => (sections c).imp fun V h => ⟨P.values sub hs hr h.1, by
      rw [smul_smul, le_div_iff₀' d0]
      exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => shortfall_anti _ _ _ _ (by simp)) d0.le) h.2⟩)
    (by rwa [p.last, smul_smul]) lt
    (by rw [p.last, vE, vD]; grw [degrees]; apply le_of_eq; field_simp; ring)
    (by
      rw [smul_smul, vE, sub_sub_cancel, size_smul, band.size_depth]
      refine le_of_mul_le_mul_left ((contacts _ (by positivity)).trans ?_) d0
      grw [deep]; apply le_of_eq; field_simp)
    (by
      rw [vE, sub_sub_cancel, size_smul, band.size_depth, ← mul_div_assoc]
      grw [error, twice]; apply le_of_eq; field_simp)
  exact ⟨_, _, Θ, ρ, _, isMean_flagMean (X := fun l => S d (P.sum l)) (hS.zero d0)
      (fun l hl => (P.next hS d0 l hl).trans_le inf_le_left) lt fun l hl => (source _ (P.mem l hl)).2,
    isMean_flagMean (X := fun j => S d (p.divisor j)) first (hS.path_anti d0 p)
      (by rw [p.last, vD]; exact sub_lt_self _ (div_pos pos d0)) fun j hj => (target _ (p.point_mem j hj)).2,
    bounded, by simpa using lt, bridge⟩

end Source

theorem exists_source {ι : Type} (u : Finset ι) {ξ : ι → Pt K → ℝ} {z : ι → Pt K} (nonneg : 0 ≤ s) (one : 1 ∉ Ψ)
    (h : ∀ i ∈ u, g.IsDivisor (ξ i) ∧ (∀ w, ξ i w ≤ s) ∧ (∀ w ∈ tsupport (ξ i), g.dist (z i) w < r) ∧ z i ∈ B)
    (apart : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ∀ w ∈ tsupport (ξ i), ∀ w' ∈ tsupport (ξ j), w' * w⁻¹ ∈ Ψ) :
    ∃ P : Source g B Ψ s r, P.total = ∑ i ∈ u, ξ i := by
  let e := u.equivFin.symm
  refine ⟨⟨u.card, fun l => if hl : l < u.card then ξ (e ⟨l, hl⟩) else 0, fun l => if hl : l < u.card then z (e ⟨l, hl⟩) else 1,
    nonneg, ?_, ?_, ?_, ?_, one, fun l hl i hi => ?_⟩, ?_⟩
  iterate 4 (intro l hl; simp only [dif_pos hl]; have := h _ (e ⟨l, hl⟩).2; tauto)
  · rw [dif_pos hl, dif_pos (hi.trans hl)]
    exact apart _ (e _).2 _ (e _).2 (by simpa using hi.ne')
  · simp only [Source.sum, Finset.sum_range, Fin.is_lt, dite_true]
    exact (e.sum_comp fun i => ξ i).trans (u.sum_coe_sort ξ)

end FontaineMazurTheory.Local.Principle
