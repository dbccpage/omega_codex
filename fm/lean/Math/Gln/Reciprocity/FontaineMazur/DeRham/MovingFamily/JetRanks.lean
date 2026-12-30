import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.CongruenceFarPlaces
import Gln.Reciprocity.FontaineMazur.Fibres.Continuity
import Gln.Reciprocity.FontaineMazur.Fibres.IntersectionOfConditions

noncomputable section

open Real Set Filter Topology MetricLattice RealFiltration
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Moving

open Cover Fibres

variable {Λ : DepthSpace} {E W B : Bundle Λ} {P : PrimeDepths Λ}

section

variable {K : Type}

open Classical in
theorem cell_eq (I : Set ℝ) (κ : K) (x : Pt K) : cell I κ x = if x.u ∈ I ∧ x.sheet = κ then 1 else 0 := by
  simp [cell, Set.indicator_apply]

theorem cell_ne_zero {I : Set ℝ} {κ : K} {x : Pt K} : cell I κ x ≠ 0 ↔ x.u ∈ I ∧ x.sheet = κ := by simp [cell_eq]

def onUnit (y : K → RealFiltration W.Sub) : Marking K W := fun v => if v ∈ Ico (-1) 0 then y else 0

variable [Fintype K]

def shell (K : Type) [Fintype K] (w r : ℝ) : Pt K → ℝ := ∑ κ, cell (Ico w (w + r)) κ

theorem shell_eq (w r : ℝ) (x : Pt K) : shell K w r x = if x.u ∈ Ico w (w + r) then 1 else 0 := by
  classical
  by_cases h : x.u ∈ Ico w (w + r) <;> simp [shell, cell_eq, h, -mem_Ico]

def behind (t : Tensor E W B) (S : (Pt K → ℝ) → E.Sub) (L : Pt K → ℝ) (u : ℝ) (y : K → RealFiltration W.Sub) : B.Sub :=
  t.left (S L) ⊓ (sections t S (Ico (u - 1) (u - 1 + 1 / 2)) y ⊓ sections t S (Ico (u - 1 / 2) (u - 1 / 2 + 1 / 2)) y)

variable [Group K] [SheetGroup K]

theorem isDivisor_cell' (u v : ℝ) (κ : K) : IsDivisor (cell (Ico u v) κ) := (isProfile_cell u v κ).toIsDivisor

theorem deg_cell' (u : ℝ) {r : ℝ} (hr : 0 ≤ r) (κ : K) : deg (cell (Ico u (u + r)) κ) = r / Fintype.card K := by
  classical
  have : cell (Ico u (u + r)) κ = fun x => (Ico u (u + r)).indicator 1 x.u * if x.sheet = κ then 1 else 0 := by
    ext x; simp only [cell_eq, Set.indicator_apply]; split_ifs <;> simp_all
  rw [deg, this, Pt.integral_mul _ fun k => if k = κ then 1 else 0, SheetGroup.integral_eq_sum]
  simp [hr, div_eq_mul_inv]

theorem isDivisor_shell (w r : ℝ) : IsDivisor (shell K w r) := .sum fun _ _ => isDivisor_cell' ..

theorem deg_shell (w : ℝ) {r : ℝ} (hr : 0 ≤ r) : deg (shell K w r) = r := by
  rw [shell, deg_sum fun _ _ => (isDivisor_cell' ..).integrable]
  simp [deg_cell' w hr]; field_simp

theorem map_smul_shell {law : FrobeniusLaw K} {V : Cover.Places P law} {d σ : ℝ} {S : (Pt K → ℝ) → E.Sub}
    (h : IsPrecurve V d S) (hσ : 0 ≤ σ) (w r : ℝ) :
    S (σ • shell K w r) = Finset.univ.inf fun κ => S (σ • cell (Ico w (w + r)) κ) := by
  rw [shell, Finset.smul_sum]
  refine h.map_sum (fun _ _ => (isDivisor_cell' ..).smul hσ) fun i _ j _ ne x => ?_
  simp only [Pi.smul_apply, cell_eq]; split_ifs <;> simp_all

end

def twoWeights (σ : ℝ) (θ : ℝ≥0) (Z : W.Sub) : RealFiltration W.Sub := (θ • indicator Z).translate (-(σ + θ))

theorem step_twoWeights (σ : ℝ) {θ : ℝ≥0} (pos : 0 < θ) (Z : W.Sub) (a : ℝ) :
    (twoWeights σ θ Z).step a = if a ≤ -(σ + θ) then ⊤ else if a ≤ -σ then Z else ⊥ := by
  have : (0 : ℝ) < θ := pos
  simp only [twoWeights, step_translate, step_smul pos.ne', step_indicator, div_le_iff₀ this]
  grind

theorem twoWeights_mem (σ : ℝ) {θ : ℝ≥0} (pos : 0 < θ) (Z : W.Sub) :
    twoWeights σ θ Z ∈ Icc (const (-(σ + θ))) (const (-σ)) := by
  have : (0 : ℝ) < θ := pos
  constructor <;> intro a <;> simp only [step_twoWeights σ pos, step_const] <;> split_ifs <;> first | simp; done | linarith

theorem pairing_twoWeights {δ : Λ} (hδ : 0 ≤ δ) (σ : ℝ) (θ : ℝ≥0) (Y Z : W.Sub) :
    pairing δ (indicator Y) (const (-σ)) - pairing δ (indicator Y) (twoWeights σ θ Z) = lengthMod ((θ : ℝ) • δ) Y Z := by
  rw [twoWeights, const, pairing_translate_right hδ, pairing_translate_right hδ, pairing_zero_right hδ,
    pairing_smul_right hδ, pairing_indicator_indicator (smul_nonneg θ.coe_nonneg hδ), lengthMod_eq, mean_indicator, relVal, size_smul]
  ring

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
  {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {L : Pt Gal(F/ℚ) → ℝ} {b w r : ℝ} {y : Gal(F/ℚ) → RealFiltration W.Sub}

variable (V) in
theorem exists_depthAt_cell (w r x : ℝ) : ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ x - log p ∈ Ico w (w + r)) ∧
    ∀ κ, V.toPlaces.depthAt (cell (Ico w (w + r)) κ) ⟨x, 1⟩ = ∑ p ∈ s, exp (x - log p) • V p κ⁻¹ := by
  classical
  refine ⟨(Finset.Iic ⌊exp (x - w)⌋₊).filter fun p => p.Prime ∧ x - log p ∈ Ico w (w + r),
    fun p hp => (Finset.mem_filter.1 hp).2, fun κ => ?_⟩
  refine (Sheet.Congruence.depthAt_eq_sum (a := w) V.toPlaces (fun y hy => ?_) x).trans ?_
  · simp [cell_eq] at hy; tauto
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [V.toPlaces_chart]
  by_cases hp : p.Prime
  · by_cases h : x - log p ∈ Ico w (w + r) <;> simp [cell_eq, h, hp, inv_eq_iff_eq_inv, -mem_Ico]
  · have this g : V p g = 0 := le_antisymm ((V.le_primeDepth p g).trans (P.eq_zero hp).le) (V.nonneg p g)
    simp [hp, this]

variable [IsSpace W] (h : IsWeakCurve V.toPlaces 4 S) (t : Tensor E W B) (hb : 0 < b)
  (hy : ∀ κ, y κ ∈ Icc (const (-2)) (const 0)) (hr : 0 < r) (low : w + r ≤ log b - 1) (hL : IsDivisor L)
  (below : ∀ x, w ≤ x.u → L x = 0)

include h hb hy hr low hL below

theorem le_relVal_shell {τ : ℝ} (le : ∃ᶠ x in atTop, τ ≤ val ((eta V b (onUnit y) x 1).step (deg L + r - 4))) :
    r * τ ≤ 4 * relVal (behind t S L (log b) y) (t.left (S (shell _ w r))) := by
  have step : IsStep b (onUnit y) Finset.univ (fun j : Bool => if j then log b - 1 else log b - 1 / 2) (fun _ => 1 / 2)
      fun _ => y := by
    refine ⟨hb, by simp, fun i _ j _ ne => Set.disjoint_left.2 ?_, fun j _ v hv => if_pos ?_, fun v hv => if_neg ?_⟩
    · grind
    · grind
    · have := hv true (by simp); have := hv false (by simp); grind
  have lim L (hL : IsDivisor L) (zero : ∀ x, w + r ≤ x.u → L x = 0) :
      Tendsto (fun x => meanAbove (eta V b (onUnit y) x 1) (deg L - 4)) atTop (𝓝 (4 * val (behind t S L (log b) y))) := by
    simpa [behind] using step.tendsto_meanAbove (a := fun _ => 2) h t (fun _ _ => ⟨by norm_num, hy⟩) hL
      (fun j _ x hx => zero x (by grind)) (by norm_num) 1
  have sh := isDivisor_shell (K := Gal(F/ℚ)) w r
  have e : behind t S (L + shell _ w r) (log b) y = behind t S L (log b) y ⊓ t.left (S (shell _ w r)) := by
    rw [behind, h.map_add hL sh fun x => by have := below x; rw [shell_eq]; grind, InfHomClass.map_inf, inf_right_comm]; rfl
  have := (lim L hL fun x hx => below x (by linarith)).sub (lim _ (hL.add sh) fun x hx => by
    have := below x; rw [Pi.add_apply, shell_eq]; grind)
  rw [e, ← mul_sub, deg_add hL.integrable sh.integrable, deg_shell w hr.le] at this
  refine ge_of_tendsto_of_frequently this (le.mono fun x hx => ?_)
  have := le_mean_inf_const_sub (eta V b (onUnit y) x 1) (a := deg L - 4) (c := deg L + r - 4) (by linarith)
  change _ ≤ mean _ - mean _ - (mean _ - mean _)
  nlinarith

theorem relVal_slab_le {σ δ ε : ℝ} {θ : ℝ≥0} (Z : Gal(F/ℚ) → W.Sub) (hσ : 0 ≤ σ) (hθ : 0 < θ) (order : σ + θ ≤ 1)
    (short : r ≤ 1) (hε : 0 ≤ ε) (depth : θ * exp (w + r) ≤ δ)
    (near : ∀ᶠ x in atTop, ∀ p : ℕ, p.Prime → log b + x - log p ∈ Ico w (w + r) →
      ∑ g, lengthMod (δ • V p g) ((eta V b (onUnit y) x 1).step (deg L - 4)) (Z g⁻¹) ≤ δ * log p * ε) :
    4 * relVal (behind t S L (log b) y ⊓ t.left (S (σ • shell _ w r)))
      (Finset.univ.inf fun κ => t.left (S ((σ + θ) • cell (Ico w (w + r)) κ)) ⊔ t.right (Z κ)) ≤ θ * ε * (2 * r) := by
  classical
  have θ₀ : (0 : ℝ) < θ := hθ
  have δ₀ : 0 < δ := lt_of_lt_of_le (by positivity) depth
  let u (j : Fin 3) := if j = 0 then w else if j = 1 then log b - 1 else log b - 1 / 2
  let l (j : Fin 3) := if j = 0 then r else 1 / 2
  let D (i : Fin 3 × Gal(F/ℚ)) := cell (Ico (u i.1) (u i.1 + l i.1)) i.2
  let Y (z : Gal(F/ℚ) → RealFiltration W.Sub) (i : Fin 3 × Gal(F/ℚ)) := if i.1 = 0 then z i.2 else y i.2
  let X z := t.left (S L) ⊓ Finset.univ.inf fun i => condition t S (D i) (Y z i)
  have profile : ∀ i ∈ Finset.univ, IsProfile (D i) := fun _ _ => isProfile_cell ..
  have marked z (hz : ∀ κ, z κ ∈ Icc (const (-2)) (const 0)) : IsMarked Finset.univ D (Y z) fun _ => 2 := by
    refine ⟨fun _ _ => isDivisor_cell' .., fun ⟨i, κ⟩ _ ⟨j, κ'⟩ _ ne x => ?_, by simp, fun i _ => ?_⟩
    · by_contra! both
      obtain ⟨⟨h₁, h₂⟩, rfl⟩ := cell_ne_zero.1 both.1
      obtain ⟨⟨h₃, h₄⟩, rfl⟩ := cell_ne_zero.1 both.2
      refine ne (Prod.ext ?_ rfl)
      dsimp only [u, l] at h₁ h₂ h₃ h₄ ⊢
      split_ifs at h₁ h₂ h₃ h₄ <;> first | omega | linarith only [h₁, h₂, h₃, h₄, low]
    · simp only [Y]; split_ifs; exacts [hz _, hy _]
  have lim (z : Gal(F/ℚ) → _) (hz : ∀ κ, z κ ∈ Icc (const (-2)) (const 0)) :
      Tendsto (fun x => meanAbove (etaAt V.toPlaces Finset.univ D (Y z) ⟨log b + x, 1⟩) (deg L - 4)) atTop
      (𝓝 (4 * val (X z))) := by
    refine ((marked z hz).tendsto_meanAbove profile h t hL (fun i _ x => ?_) ?_ 1).comp
      (tendsto_atTop_add_const_left _ _ tendsto_id)
    · refine or_iff_not_imp_right.2 fun ne => below x (le_trans ?_ (cell_ne_zero.1 ne).1.1)
      dsimp only [u]; split_ifs <;> linarith only [low, hr]
    · have e i : deg (D i) = l i.1 / Fintype.card Gal(F/ℚ) := deg_cell' _ (by simp only [l]; positivity) _
      simp [e, Fintype.sum_prod_type, Fin.sum_univ_three, l]; field_simp; linarith
  have m₀ : ∀ _ : Gal(F/ℚ), (const (-σ) : RealFiltration W.Sub) ∈ Icc (const (-2)) (const 0) := fun _ =>
    ⟨const_mono (by linarith), const_mono (by linarith)⟩
  have m₁ κ : twoWeights σ θ (Z κ) ∈ Icc (const (-2)) (const 0) :=
    Icc_subset_Icc (const_mono (by linarith)) (const_mono (by linarith)) (twoWeights_mem σ hθ _)
  have le₀ : behind t S L (log b) y ⊓ t.left (S (σ • shell _ w r)) ≤ X fun _ => const (-σ) := by
    refine le_inf (inf_le_of_left_le inf_le_left) (Finset.le_inf fun ⟨j, κ⟩ _ => ?_)
    fin_cases j
    · refine inf_le_of_right_le (le_iSup₂_of_le σ hσ (le_inf (t.left_mono ?_) (by simp [Y, step_const])))
      rw [map_smul_shell h.toIsPrecurve hσ]; exact Finset.inf_le (Finset.mem_univ κ)
    · exact inf_le_of_left_le (inf_le_of_right_le (inf_le_of_left_le (Finset.inf_le (Finset.mem_univ κ))))
    · exact inf_le_of_left_le (inf_le_of_right_le (inf_le_of_right_le (Finset.inf_le (Finset.mem_univ κ))))
  have le₁ : (X fun κ => twoWeights σ θ (Z κ)) ≤ X fun _ => const (-σ) := by
    refine inf_le_inf_left _ (Finset.inf_mono_fun fun i _ => iSup₂_mono fun s _ => inf_le_inf_left _ (t.right_mono ?_))
    simp only [Y]; split_ifs; exacts [(twoWeights_mem σ hθ _).2 _, le_rfl]
  have le₂ : (X fun κ => twoWeights σ θ (Z κ)) ≤
      Finset.univ.inf fun κ => t.left (S ((σ + θ) • cell (Ico w (w + r)) κ)) ⊔ t.right (Z κ) := by
    refine inf_le_of_right_le (Finset.le_inf fun κ _ => (Finset.inf_le (Finset.mem_univ (0, κ))).trans (iSup₂_le fun s hs => ?_))
    have c := isDivisor_cell' w (w + r) κ
    simp only [Y, if_true, step_twoWeights σ hθ]
    split_ifs
    · exact inf_le_of_left_le (le_sup_of_le_left (t.left_mono (h.anti (c.smul (by positivity)) (c.smul hs)
        (smul_le_smul_of_nonneg_right (by linarith) c.nonneg))))
    · exact inf_le_of_right_le le_sup_right
    · simp
  grw [relVal_mono le₀ le₂]
  rw [relVal_of_ge le₁, mul_sub]
  have both := (lim (fun _ => const (-σ)) m₀).sub (lim (fun κ => twoWeights σ θ (Z κ)) m₁)
  refine le_of_tendsto both ?_
  clear both lim le₀ le₁ le₂
  filter_upwards [near, eventually_spread hr] with x near spread
  have lower : etaAt V.toPlaces Finset.univ D (Y fun _ => const (-σ)) ⟨log b + x, 1⟩ ≤ eta V b (onUnit y) x 1 := by
    let c (v : ℝ) (_ : Gal(F/ℚ)) := if log b + v ∈ Ico w (w + r) then -σ else 0
    have zero v κ (h₁ : v ∉ Ico (-1) 0) (h₂ : log b + v ∉ Ico w (w + r)) : (onUnit y v κ).translate (c v κ) = 0 := by
      simp only [onUnit, c, if_neg h₁, if_neg h₂]; exact RealFiltration.translate_zero _
    have out₁ {v} (hv : v ∉ Icc (w - log b) 0) : v ∉ Ico (-1) 0 := fun m => hv ⟨by linarith only [m.1, low, hr], m.2.le⟩
    have out₂ {v} (hv : v ∉ Icc (w - log b) 0) : log b + v ∉ Ico w (w + r) := fun m =>
      hv ⟨by linarith only [m.1], by linarith only [m.2, low]⟩
    rw [← (marked _ m₀).eta_eq_etaAt (z := fun v κ => (onUnit y v κ).translate (c v κ)) profile hb,
      eta_translate V hb (z := onUnit y) (carries_between (l := w - log b) (r := 0) (fun v hv => if_neg (out₁ hv)) le_rfl le_rfl)
        (carries_between (l := w - log b) (r := 0) (fun v hv => funext fun κ => zero v κ (out₁ hv) (out₂ hv)) le_rfl le_rfl)
        fun _ _ => rfl]
    · intro a
      refine antitone_step _ ((le_sub_self_iff a).2 ((placeSum_le V (f := 0) (fun p _ g => ?_) (by simp)).trans (by simp)))
      simp only [c]; split_ifs <;> simp [hσ]
    · rintro ⟨j, k⟩ - v κ ne
      obtain ⟨mem, rfl⟩ : log b + v ∈ Ico (u j) (u j + l j) ∧ κ = k := cell_ne_zero.1 ne
      simp only [D, cell_eq, mem, and_self, if_true, toNNReal_one, one_smul, Y, onUnit, c]
      by_cases hj : j = 0 <;> simp only [u, l, hj, if_true, if_false] at mem ⊢
      · rw [if_pos mem, if_neg fun m => by linarith only [m.1, mem.2, low]]; rfl
      · have : v ∈ Ico (-1) 0 := by split_ifs at mem <;> constructor <;> linarith only [mem.1, mem.2]
        rw [if_pos this, if_neg fun m => by linarith only [m.2, this.1, low], RealFiltration.translate_zero]
    · intro v κ hv
      have out j : log b + v ∉ Ico (u j) (u j + l j) := fun m => cell_ne_zero.2 ⟨m, rfl⟩ (hv (j, κ) (Finset.mem_univ _))
      refine zero v κ (fun m => ?_) (out 0)
      obtain lt | le := lt_or_ge v (-(1 / 2))
      · exact out 1 ⟨show log b - 1 ≤ _ by linarith only [m.1], show _ < log b - 1 + 1 / 2 by linarith only [lt]⟩
      · exact out 2 ⟨show log b - 1 / 2 ≤ _ by linarith only [le], show _ < log b - 1 / 2 + 1 / 2 by linarith only [m.2]⟩
  obtain ⟨s, hs, depthAt⟩ := exists_depthAt_cell V w r (log b + x)
  have bounded {z : RealFiltration W.Sub} (hz : z ∈ Icc (const (-2)) (const 0)) : z.IsBounded 2 :=
    ⟨hz.1, hz.2.trans (const_mono (by norm_num))⟩
  refine le_of_mul_le_mul_left (((marked _ m₀).meanAbove_sub_le (marked _ m₁) profile ⟨log b + x, 1⟩ _).trans ?_) (Pt.frequency_pos₂ _)
  have lower := lower (deg L - 4)
  generalize (etaAt V.toPlaces Finset.univ D (Y fun _ => const (-σ)) ⟨log b + x, 1⟩).step (deg L - 4) = T at lower
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single 0 fun j hj => by simp [Y, hj]]
  calc _ = ∑ κ, ∑ p ∈ s, lengthMod ((θ * exp (log b + x - log p)) • V p κ⁻¹) T (Z κ) := by
        refine Finset.sum_congr rfl fun κ _ => ?_
        have nn : 0 ≤ ∑ p ∈ s, exp (log b + x - log p) • V p κ⁻¹ :=
          Finset.sum_nonneg fun p _ => smul_nonneg (exp_pos _).le (V.nonneg ..)
        simp only [Y, D, u, l, if_true, depthAt]
        rw [← pairing_indicator_eq_vol nn (bounded (m₀ κ)), ← pairing_indicator_eq_vol nn (bounded (m₁ κ)),
          pairing_twoWeights nn, Finset.smul_sum]
        simp only [smul_smul]
        exact lengthMod_sum (Depth.Apart.smul ⟨fun _ _ => V.nonneg .., fun p _ q _ ne =>
          (V.apart {(p, κ⁻¹), (q, κ⁻¹)}).2 (p, κ⁻¹) (by simp) (q, κ⁻¹) (by simp) (by simp [ne])⟩
          fun _ _ => by positivity) ..
    _ ≤ ∑ p ∈ s, exp (log b + x) * (θ * ε * (log p / p)) := by
        rw [← Equiv.sum_comp (Equiv.inv _), Finset.sum_comm]
        refine Finset.sum_le_sum fun p hp => le_of_mul_le_mul_left ?_ δ₀
        obtain ⟨prime, mem⟩ := hs p hp
        have le : θ * exp (log b + x - log p) ≤ δ := le_trans (by gcongr; exact mem.2.le) depth
        simp only [Equiv.inv_apply, inv_inv, Finset.mul_sum]
        grw [Finset.sum_le_sum fun g _ => mul_lengthMod_smul_le (V.nonneg p g) (by positivity) le T (Z g⁻¹)]
        rw [← Finset.mul_sum]
        grw [Finset.sum_le_sum fun g _ => lengthMod_mono (le_refl (δ • V p g)) lower (le_refl (Z g⁻¹)), near p prime mem]
        rw [exp_sub, exp_log (mod_cast prime.pos)]
        exact le_of_eq (by ring)
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Pt.frequency_mk]
        gcongr
        refine (spread.sum_le (u := log b + x - w - r) (v := log b + x - w) (by linarith) (by linarith) fun p hp => ?_).trans (by linarith)
        obtain ⟨prime, h₁, h₂⟩ := hs p hp
        exact ⟨prime, by linarith, by linarith⟩

end FontaineMazurTheory.DeRham.Moving
