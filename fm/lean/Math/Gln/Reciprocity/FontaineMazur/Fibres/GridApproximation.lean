import Gln.Reciprocity.FontaineMazur.Fibres.Continuity
import Gln.Reciprocity.FontaineMazur.Fibres.AvoidingDivisor

noncomputable section

open Finset Real RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.Fibres

open Primes

variable {θ ε x x₀ u : ℝ} {I : Finset ℕ} {n i : ℕ}

def cellCentre (θ : ℝ) (i : ℕ) : ℝ := -((i + 1 / 2) * θ)

theorem cellCentre_nonpos (pos : 0 < θ) (i : ℕ) : cellCentre θ i ≤ 0 := neg_nonpos.2 (by positivity)

theorem floor_eq_iff_mem_cell (pos : 0 < θ) (hu : u ≤ 0) :
    ⌊-u / θ⌋₊ = i ↔ i * θ ≤ -u ∧ -u < (i + 1) * θ := by
  rw [Nat.floor_eq_iff (div_nonneg (neg_nonneg.2 hu) pos.le), le_div_iff₀ pos, div_lt_iff₀ pos]

theorem floor_cellCentre (pos : 0 < θ) (i : ℕ) : ⌊-cellCentre θ i / θ⌋₊ = i := by
  rw [floor_eq_iff_mem_cell pos (cellCentre_nonpos pos i), cellCentre]
  constructor <;> linarith

theorem cellCentre_injective (pos : 0 < θ) : Function.Injective (cellCentre θ) :=
  fun i j e => by rw [← floor_cellCentre pos i, e, floor_cellCentre pos]

theorem abs_sub_cellCentre_le (pos : 0 < θ) (hu : u ≤ 0) : |u - cellCentre θ ⌊-u / θ⌋₊| ≤ θ / 2 := by
  have := (floor_eq_iff_mem_cell pos hu).1 rfl
  rw [cellCentre, abs_le]
  constructor <;> linarith

section

variable {α β : Type*} [Zero α] [Zero β]

def onGrid (θ : ℝ) (I : Finset ℕ) (m : ℕ → α) (u : ℝ) : α :=
  if u ≤ 0 ∧ ⌊-u / θ⌋₊ ∈ I then m ⌊-u / θ⌋₊ else 0

theorem onGrid_cellCentre (pos : 0 < θ) (hi : i ∈ I) (m : ℕ → α) : onGrid θ I m (cellCentre θ i) = m i := by
  simp [onGrid, floor_cellCentre pos, cellCentre_nonpos pos, hi]

theorem onGrid_eq_zero (pos : 0 < θ) (sub : I ⊆ range n) (m : ℕ → α) :
    ∀ u ∉ Set.Icc (-(n * θ)) 0, onGrid θ I m u = 0 := fun u hu => if_neg fun h => hu <| by
  have := Nat.lt_of_floor_lt (mem_range.1 (sub h.2))
  rw [div_lt_iff₀ pos] at this
  exact ⟨by linarith, h.1⟩

theorem map_onGrid (f : α → β) (zero : f 0 = 0) (m : ℕ → α) (u : ℝ) :
    f (onGrid θ I m u) = onGrid θ I (fun i => f (m i)) u := by
  simp only [onGrid, apply_ite f, zero]

theorem forall_onGrid {K : Type} {m : ℕ → K → α} (Q : α → Prop) (zero : Q 0) (h : ∀ i κ, Q (m i κ))
    (u : ℝ) (κ : K) : Q (onGrid θ I m u κ) := by
  unfold onGrid
  split_ifs
  exacts [h _ _, zero]

end

theorem Spread.abs_sum_onGrid_sub_le (h : Spread ε x₀) (pos : 0 < θ) (sub : I ⊆ range n) (hx : x₀ ≤ x)
    {F : ℕ → ℝ} {B : ℝ} (bound : ∀ i, |F i| ≤ B) :
    |∑ p ∈ between (exp x) (exp (x + n * θ)), log p / p * onGrid θ I F (x - log p) - θ * ∑ i ∈ I, F i| ≤
      n * (ε * B) := by
  set s := between (exp x) (exp (x + n * θ))
  have nonpos : ∀ p ∈ s, x - log p ≤ 0 := fun p hp => sub_nonpos.2 (mem_between_exp.1 hp).2.1
  have split : ∑ p ∈ s, log p / p * onGrid θ I F (x - log p) =
      ∑ i ∈ I, (∑ p ∈ s with ⌊-(x - log (p : ℕ)) / θ⌋₊ = i, log p / p) * F i := by
    simp only [sum_filter, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    simp only [onGrid, nonpos p hp, true_and, ite_mul, zero_mul, sum_ite_eq, mul_ite, mul_zero]
  have cell : ∀ i ∈ I, |∑ p ∈ s with ⌊-(x - log (p : ℕ)) / θ⌋₊ = i, log p / p - θ| ≤ ε := fun i hi => by
    have i0 : 0 ≤ i * θ := by positivity
    have i1 : (i + 1) * θ ≤ n * θ := by gcongr; exact_mod_cast mem_range.1 (sub hi)
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
    constructor
    · refine le_of_eq_of_le (by ring) (h.le_sum (u := x + i * θ) (v := x + (i + 1) * θ) (by linarith)
        (by linarith) fun p hp a b => ?_)
      exact mem_filter.2 ⟨mem_between_exp.2 ⟨hp, by linarith, by linarith⟩,
        (floor_eq_iff_mem_cell pos (by linarith)).2 ⟨by linarith, by linarith⟩⟩
    · refine (h.sum_le (u := x + i * θ) (v := x + (i + 1) * θ) (by linarith) (by linarith)
        fun p hp => ?_).trans_eq (by ring)
      obtain ⟨mem, e⟩ := mem_filter.1 hp
      rw [floor_eq_iff_mem_cell pos (nonpos p mem)] at e
      exact ⟨(mem_between.1 mem).1, by linarith, by linarith⟩
  have := h.nonneg
  have := (abs_nonneg _).trans (bound 0)
  rw [split, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (ε * B) fun i hi => ?_).trans ?_)
  · rw [← sub_mul, abs_mul]
    gcongr
    exacts [cell i hi, bound i]
  · rw [nsmul_eq_mul]
    gcongr
    simpa using card_le_card sub

variable {Λ : DepthSpace} {K : Type} {S W : Bundle Λ} {b M Γ T : ℝ} {z : Marking K W}
  {m : ℕ → K → RealFiltration W.Sub}

theorem carries_onGrid (pos : 0 < θ) (sub : I ⊆ range n) (m : ℕ → K → RealFiltration W.Sub) (x : ℝ) :
    Carries (between (exp x) (exp (x + n * θ))) (onGrid θ I m) x :=
  carries_between (onGrid_eq_zero pos sub m) (by simp) (by simp)

theorem abs_mean_le_of_isBounded (dim : W.dim = 1) {y : RealFiltration W.Sub} (h : y.IsBounded M) :
    |y.mean| ≤ M := by
  have e : CompleteMetricLattice.mass W.Sub = 1 := dim
  exact abs_le.2 ⟨by simpa [mean_translate, e] using mean_mono h.1,
    by simpa [mean_translate, e] using mean_mono h.2⟩

variable [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ}
  (V : PlaceDepths P bad law)

omit [Group K] in
theorem gridMean_onGrid (pos : 0 < θ) (m : ℕ → K → RealFiltration W.Sub) :
    gridMean θ (I.image (cellCentre θ)) (onGrid θ I m) = θ * ∑ i ∈ I, 𝔼 κ, (m i κ).mean := by
  rw [gridMean, sum_image (cellCentre_injective pos).injOn]
  congr 1
  exact sum_congr rfl fun i hi => by rw [onGrid_cellCentre pos hi]

theorem not_mem_bad_of_mem_between (good : ∀ p ∈ bad, log p < x₀) (hx : x₀ ≤ x) :
    ∀ p ∈ between (exp x) (exp u), p ∉ bad :=
  fun p hp mem => (good p mem).not_ge (hx.trans (mem_between_exp.1 hp).2.1)

variable [W.IsNeutral]

theorem mean_eta_eq_expect {s : Finset ℕ} (hb : 0 < b) (h : Carries s z x)
    (means : ∀ u κ, (z u κ).mean = (z u 1).mean) (κ : K) :
    (eta V b z x κ).mean = 𝔼 κ, (eta V b z x κ).mean := by
  simp only [mean_eta V hb h, fun u (g κ : K) => means u (g * κ), Fintype.expect_const]

theorem abs_mean_eta_onGrid_sub_le (dim : W.dim = 1) (hb : 0 < b) (spread : Spread ε x₀)
    (good : ∀ p ∈ bad, log p < x₀) (pos : 0 < θ) (sub : I ⊆ range n) (hx : x₀ ≤ x)
    (bounded : ∀ i κ, (m i κ).IsBounded M) :
    |𝔼 κ, (eta V b (onGrid θ I m) x κ).mean - gridMean θ (I.image (cellCentre θ)) (onGrid θ I m)| ≤
      n * (ε * M) := by
  rw [gridMean_onGrid pos,
    expect_mean_eta V hb (carries_onGrid pos sub m x) (not_mem_bad_of_mem_between good hx)]
  simp only [map_onGrid (fun y : K → RealFiltration W.Sub => 𝔼 κ, (y κ).mean) (by simp)]
  exact spread.abs_sum_onGrid_sub_le pos sub hx fun i => (abs_expect_le _ _).trans
    (expect_le univ_nonempty fun κ _ => abs_mean_le_of_isBounded dim (bounded i κ))

theorem setup_onGrid (J : Jets V S b θ Γ T) (dimS : S.dim = 1) (dim : W.dim = 1) (hb : 0 < b) (pos : 0 < θ)
    (two_le : 2 ≤ Γ) (small : Γ * θ ≤ 1 / 100) (hT : 0 ≤ T) (spread : Spread (θ ^ 2) x₀)
    (good : ∀ p ∈ bad, log p < x₀) (far : (T + 1) / θ ^ 9 ≤ exp x₀) (sub : I ⊆ range n) (hn : n * θ + 1 ≤ Γ)
    (le : ∀ i κ, m i κ ≤ const 0) (ge : ∀ i κ, const (-Γ⁻¹) ≤ m i κ) (ht : ∀ i κ, HtLE (m i κ) b)
    (avoids : ∀ i ∈ I, ∀ v ∈ J.cells, 2 * θ ≤ |v - cellCentre θ i|) :
    Setup J (onGrid θ I m) (I.image (cellCentre θ)) x₀ where
  dim_curve := dimS
  dim_eq := dim
  scale_pos := hb
  pos := pos
  two_le := two_le
  small := small
  nonneg := hT
  le_zero := forall_onGrid (· ≤ const 0) const_zero.ge le
  const_le := forall_onGrid (const (-Γ⁻¹) ≤ ·) (isInterleaved_self 0 (by positivity)).1 ge
  htLE := forall_onGrid (HtLE · b) (htLE_zero.mono hb.le) ht
  exists_centre u ne := by
    have h : u ≤ 0 ∧ ⌊-u / θ⌋₊ ∈ I := by_contra fun h => ne (if_neg h)
    exact ⟨_, mem_image_of_mem _ h.2, abs_sub_cellCentre_le pos h.1,
      (if_pos h).trans (onGrid_cellCentre pos h.2 m).symm⟩
  centre_nonpos := forall_mem_image.2 fun i _ => cellCentre_nonpos pos i
  card_le := by
    have : (#(I.image (cellCentre θ)) : ℝ) ≤ n := by simpa using card_image_le.trans (card_le_card sub)
    nlinarith
  avoids := forall_mem_image.2 avoids
  far := far
  weight_le x hx := by
    refine (spread.sum_le hx (le_add_of_nonneg_right (by positivity))
      fun p hp => mem_between_exp.1 ((carries_onGrid pos sub m x).marked_subset hp)).trans ?_
    have : θ ≤ 1 := by nlinarith
    nlinarith
  mean_le x hx := by
    have := le_of_abs_le <| abs_mean_eta_onGrid_sub_le V dim hb spread good pos sub hx (m := m) (M := 1)
      fun i κ => IsInterleaved.mono ⟨ge i κ, (le i κ).trans (translate_le_translate le_rfl (by positivity))⟩
        (inv_le_one_of_one_le₀ (by linarith))
    nlinarith

theorem norm_eta_le_one {J : Jets V S b θ Γ T} {centres : Finset ℝ} {s : Finset ℕ} (H : Setup J z centres x₀)
    (h : Carries s z x) (hx : x₀ ≤ x) (κ : K) : ‖eta V b z x κ‖ ≤ 1 := by
  have fin : {p : ℕ | p.Prime ∧ z (x - log p) ≠ 0}.Finite := s.finite_toSet.subset fun p hp => h.mem p hp.1 hp.2
  have c : Carries (marked z x) z x := ⟨fun p hp => (of_mem_marked hp).1, fun p hp ne => by
    rw [marked, dif_pos fin]; exact fin.mem_toFinset.2 ⟨hp, ne⟩⟩
  have : 0 ≤ Γ⁻¹ := inv_nonneg.2 (by linarith [H.two_le])
  exact (norm_eta_le V H.scale_pos c κ).trans <| (placeSum_le_mul V (fun _ _ => norm_le_of_isBounded H.dim_eq
    ⟨H.const_le _ _, (H.le_zero _ _).trans (translate_le_translate le_rfl this)⟩ this) this
    (H.weight_le x hx)).trans mul_inv_le_one

theorem HasSize.dist_eta_onGrid_le (h : HasSize b M z) (dim : W.dim = 1) (hb : 0 < b) (hM : 1 ≤ M) {r : ℝ}
    (spread : Spread r x₀) (pos : 0 < θ) (le : θ ≤ r) (sub : I ⊆ range n) (hn : log M < n * θ) {y : ℝ}
    (mem : ∀ i < n, 4 * r ≤ |cellCentre θ i - y| → i ∈ I) (hx : x₀ ≤ x) (κ : K) :
    dist (eta V b z x κ) (eta V b (onGrid θ I fun i => z (cellCentre θ i)) x κ) ≤ 44 * M ^ 2 * r := by
  obtain ⟨J, card, eq⟩ := h.exists_jumps
  have r0 := spread.nonneg
  refine (dist_eta_le_of_eq V spread hb (carries_between h.eq_zero (by simp) (by linarith))
    (carries_onGrid pos sub _ x) (fun p hp => hx.trans (mem_between_exp.1 hp).2.1) (h.norm_le dim)
    (forall_onGrid (‖·‖ ≤ M) (by simpa using h.nonneg) fun _ => h.norm_le dim _) (J := insert y J)
    (r := 5 * r) (by positivity) (fun u far => ?_) κ).trans ?_
  · rw [forall_mem_insert] at far
    unfold onGrid
    split_ifs with hu
    · exact eq _ _ fun t ht => by linarith [far.2 t ht, abs_sub_cellCentre_le pos hu.1]
    · refine h.eq_zero u fun m => hu ⟨m.2, mem _ ?_ ?_⟩
      · rw [Nat.floor_lt (div_nonneg (neg_nonneg.2 m.2) pos.le), div_lt_iff₀ pos]
        linarith [m.1]
      · linarith [abs_sub_le u (cellCentre θ ⌊-u / θ⌋₊) y, abs_sub_cellCentre_le pos m.2, far.1]
  · have : (#(insert y J) : ℝ) ≤ #J + 1 := mod_cast card_insert_le y J
    calc _ ≤ 2 * M * (2 * (5 * r) + r) * (2 * M) := by gcongr; linarith
      _ = _ := by ring

theorem dist_eta_normalised_le (dim : W.dim = 1) (hb : 0 < b) (hM : 0 ≤ M) {d : ℝ≥0} (hd : 0 < d)
    (spread : Spread ε x₀) (good : ∀ p ∈ bad, log p < x₀) (pos : 0 < θ) (sub : I ⊆ range n) (hx : x₀ ≤ x)
    (m : ℕ → K → RealFiltration W.Sub) (κ : K) :
    dist (eta V b (onGrid θ I m) x κ) ((d • eta V (b * d)
      (onGrid θ I fun i κ => d⁻¹ • (m i κ).translate (-M)) x κ).translate (θ * (#I * M))) ≤ n * (ε * M) := by
  have e : CompleteMetricLattice.mass W.Sub = 1 := dim
  have c := fun m : ℕ → K → RealFiltration W.Sub => carries_onGrid pos sub m x
  rw [← eta_smul V hb (c _) hd, eta_translate V hb (c m) ((c _).smul d)
    (c := fun u _ => onGrid θ I (fun _ => -M) u), RealFiltration.translate_translate, dist_translate, e,
    placeSum_eq V (c m).prime (not_mem_bad_of_mem_between good hx)]
  · simpa using spread.abs_sum_onGrid_sub_le pos sub hx (F := fun _ => -M) (B := M)
      fun _ => by rw [abs_neg, abs_of_nonneg hM]
  · intro u κ
    unfold onGrid
    split_ifs
    · exact smul_inv_smul₀ hd.ne' _
    · rw [RealFiltration.translate_zero]; exact RealFiltration.smul_zero d

theorem HasSize.dist_eta_affine_le (h : HasSize b M z) (dim : W.dim = 1) (hb : 0 < b) (hM : 1 ≤ M) {d : ℝ≥0}
    (hd : 0 < d) (spread : Spread (θ ^ 2) x₀) (good : ∀ p ∈ bad, log p < x₀) (pos : 0 < θ) {r : ℝ} (le : θ ≤ r)
    (hr : r ≤ 1) (sub : I ⊆ range n) (hn : log M < n * θ) (hn' : n * θ ≤ log M + 2) {y : ℝ}
    (mem : ∀ i < n, 4 * r ≤ |cellCentre θ i - y| → i ∈ I) {x' : ℝ} (hx : x₀ ≤ x) (hx' : x₀ ≤ x')
    (near : |x' - x| ≤ r) (κ : K) :
    dist (eta V b z x κ) ((d • eta V (b * d) (onGrid θ I fun i κ => d⁻¹ • (z (cellCentre θ i) κ).translate (-M))
      x' κ).translate (θ * (#I * M))) ≤ 60 * M ^ 2 * r := by
  have spread' : Spread r x₀ := spread.mono (by nlinarith) le_rfl
  have h₁ := h.dist_eta_le V dim hb hM spread' hr hx hx' near κ
  rw [dist_comm] at h₁
  have h₂ := h.dist_eta_onGrid_le V dim hb hM spread' pos le sub hn mem hx' κ
  have h₃ := dist_eta_normalised_le V dim hb h.nonneg hd spread good pos sub hx' (fun i => z (cellCentre θ i)) κ
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
  have : n * θ * (θ * M) ≤ 2 * M * (r * M) := by
    gcongr ?_ * (?_ * _); linarith [log_le_sub_one_of_pos (one_pos.trans_le hM)]
  linarith

theorem normalised_small (hb : 0 < b) (hM : 1 ≤ M) (hΓ : 1 ≤ Γ) {d : ℝ≥0} (hd : (d : ℝ) = 2 * M * Γ)
    {w : RealFiltration W.Sub} (bounded : w.IsBounded M) (ht : HtLE w (b * M)) :
    d⁻¹ • w.translate (-M) ≤ const 0 ∧ const (-Γ⁻¹) ≤ d⁻¹ • w.translate (-M) ∧
      HtLE (d⁻¹ • w.translate (-M)) (b * d) := by
  have Md : M ≤ d := by rw [hd]; nlinarith
  have shift (c : ℝ) : (d⁻¹ • (const c).translate (-M) : RealFiltration W.Sub) = const ((c - M) / d) := by
    rw [const, RealFiltration.translate_translate, ← const, smul_const]
    congr 1; push_cast; ring
  refine ⟨(smul_le_smul_of_le _ (translate_le_translate bounded.2 le_rfl)).trans_eq ((shift M).trans (by simp)),
    le_of_eq_of_le ((shift (-M)).trans ?_).symm (smul_le_smul_of_le _ (translate_le_translate bounded.1 le_rfl)),
    ((ht.translate _).smul _).mono ?_⟩
  · congr 1; rw [hd]; field_simp; ring
  · calc ((d⁻¹ : ℝ≥0) : ℝ) * (b * M) ≤ 1 * (b * d) := by gcongr; exact inv_le_one_of_one_le₀ (hM.trans Md)
      _ = _ := one_mul _

theorem HasSize.exists_setup (h : HasSize b M z) (dimS : S.dim = 1) (dim : W.dim = 1) (hb : 0 < b)
    (hM : 1 ≤ M) {d : ℝ≥0} (hd : (d : ℝ) = 2 * M * Γ) (J : Jets V S (b * d) θ Γ T) (pos : 0 < θ)
    (log_le : log M + 2 ≤ Γ) (small : Γ * θ ≤ 1 / 100) (hT : 0 ≤ T) (spread : Spread (θ ^ 2) x₀)
    (good : ∀ p ∈ bad, log p < x₀) (far : (T + 1) / θ ^ 9 ≤ exp x₀) {y : ℝ}
    (cells : ∀ v ∈ J.cells, |v - y| ≤ 2 * θ ∨ 1 ≤ v) {r : ℝ} (le : θ ≤ r) (hr : r ≤ 1) :
    ∃ (z' : Marking K W) (centres : Finset ℝ) (a : ℝ), Setup J z' centres x₀ ∧
      (∀ x ≥ x₀, ∀ κ, ‖eta V (b * d) z' x κ‖ ≤ 1) ∧
      (∀ x ≥ x₀, ∀ x' ≥ x₀, |x' - x| ≤ r → ∀ κ,
        dist (eta V b z x κ) ((d • eta V (b * d) z' x' κ).translate a) ≤ 60 * M ^ 2 * r) ∧
      ((∀ u κ, (z u κ).mean = (z u 1).mean) →
        ∀ x ≥ x₀, ∀ κ, (eta V (b * d) z' x κ).mean ≤ gridMean θ centres z' + Γ * θ) := by
  have l := log_nonneg hM
  have two_le : 2 ≤ Γ := by linarith
  have half : θ ≤ 1 / 2 := by nlinarith
  have d0 : (0 : ℝ) < d := by rw [hd]; positivity
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, log M < n * θ ∧ n * θ ≤ log M + 1 := by
    have := (floor_eq_iff_mem_cell pos (neg_nonpos.2 l)).1 rfl
    exact ⟨⌊- -log M / θ⌋₊ + 1, by push_cast; constructor <;> linarith⟩
  set I := {i ∈ range n | 4 * θ ≤ |cellCentre θ i - y|}
  have sub : I ⊆ range n := filter_subset _ _
  have marks (i κ) := normalised_small hb hM (by linarith) hd (h.isBounded (cellCentre θ i) κ) (h.htLE _ κ)
  have H := setup_onGrid V J dimS dim (mul_pos hb d0) pos two_le small hT spread good far sub (by linarith)
    (fun i κ => (marks i κ).1) (fun i κ => (marks i κ).2.1) (fun i κ => (marks i κ).2.2) fun i hi v hv => by
      rcases cells v hv with near | above
      · linarith [(mem_filter.1 hi).2, abs_sub_le (cellCentre θ i) v y, abs_sub_comm v (cellCentre θ i)]
      · linarith [le_abs_self (v - cellCentre θ i), cellCentre_nonpos pos i]
  refine ⟨_, _, θ * (#I * M), H, fun x => norm_eta_le_one V H (carries_onGrid pos sub _ x),
    fun x hx x' hx' => h.dist_eta_affine_le V dim hb hM (d := d) d0 spread good pos le hr sub hn (by linarith)
      (y := y) (fun i hi far => mem_filter.2 ⟨mem_range.2 hi, by linarith⟩) hx hx', fun means x hx κ => ?_⟩
  rw [mean_eta_eq_expect V (mul_pos hb d0) (carries_onGrid pos sub _ x)]
  · exact H.mean_le x hx
  · intro u κ
    unfold onGrid
    split_ifs
    · simp only [mean_smul, mean_translate, means _ κ]
    · rfl

end FontaineMazurTheory.Fibres
