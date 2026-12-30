import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.BasePoints

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
  {𝒱 : Set T.Place} {S : ℝ → (Pt K → ℝ) → G.Sub} {K₀ : Subgroup K} {l β γ t : ℝ} {x y : Pt K}

def shell (K₀ : Subgroup K) (l β : ℝ) : Set (Pt K) := {x | x.sheet ∈ K₀ ∧ x.u ∈ Icc (l - β) (l + β)}

theorem shell_mono (le : β ≤ γ) : shell K₀ l β ⊆ shell K₀ l γ := fun _ ⟨h, _, _⟩ => ⟨h, by linarith, by linarith⟩

theorem volume_shell (K₀ : Subgroup K) (l : ℝ) (h : 0 ≤ β) : volume.real (shell K₀ l β) = 2 * β * volume.real (K₀ : Set K) := by
  rw [Measure.real, ← TowerGroup.measurePreserving.measure_preimage_equiv,
    show TowerGroup.measurableProd ⁻¹' shell K₀ l β = Icc (l - β) (l + β) ×ˢ (K₀ : Set K) from Set.ext fun _ => and_comm,
    ← Measure.real, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith)]
  ring

namespace HasGap

variable (gap : HasGap g K₀)
include gap

theorem isOpen : IsOpen (K₀ : Set K) := K₀.isOpen_of_mem_nhds (g := 1) (mem_of_superset
  ((isOpen_lt (g.continuous.comp (f := Pt.mk 0) (by fun_prop)) continuous_const).mem_nhds (g.len_one.trans_lt one_pos))
    fun k => gap ⟨0, k⟩)

theorem isCompact (l β : ℝ) : IsCompact (shell K₀ l β) :=
  (isCompact_u_mem ..).inter_left ((K₀.isClosed_of_isOpen gap.isOpen).preimage TowerGroup.continuous_sheet)

theorem mem_shell (h : x ∈ shell K₀ l β) (near : g.dist x y < γ) (le : γ ≤ 1) : y ∈ shell K₀ l (β + γ) :=
  have u := Gauge.u_mem_of_dist_le near.le
  ⟨(gap.mem (near.trans_le le)).1 h.1, by linarith [u.1, h.2.1], by linarith [u.2, h.2.2]⟩

theorem exists_plateau (l β : ℝ) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (t0 : 0 ≤ t) :
    ∃ D, IsLip g (t / γ) D ∧ (∀ x, D x ≤ t) ∧ (∀ x ∈ shell K₀ l β, D x = t) ∧ tsupport D ⊆ shell K₀ l (β + γ) := by
  classical
  let f (x : Pt K) := if x.sheet ∈ K₀ then max 0 (min γ (β + γ - |x.u - l|)) else 0
  have range x : 0 ≤ f x ∧ f x ≤ γ := by simp only [f]; split_ifs <;> simp [γ0.le]
  have c0 := div_nonneg t0 γ0.le
  have support : tsupport ((t / γ) • f) ⊆ shell K₀ l (β + γ) := closure_minimal (fun x hx => by
    obtain ⟨mem, ne⟩ := ite_ne_right_iff.1 (right_ne_zero_of_mul hx : f x ≠ 0)
    exact ⟨mem, by grind, by grind⟩) (gap.isCompact ..).isClosed
  have lip : g.Lipschitz 1 f := fun x y => by
    rw [one_mul]
    obtain near | far := lt_or_ge (g.dist x y) 1
    · refine le_trans ?_ (g.abs_u_sub_le x y)
      simp only [f, gap.mem near]
      split_ifs
      · grw [abs_max_sub_max_le_max, abs_min_sub_min_le_max, sub_sub_sub_cancel_left, abs_abs_sub_abs_le]; simp
      · simp
    · exact abs_le.2 ⟨by linarith [range x, range y], by linarith [range x, range y]⟩
  refine ⟨(t / γ) • f, ⟨fun x => mul_nonneg c0 (range x).1, (gap.isCompact ..).of_isClosed_subset isClosed_closure support,
    by simpa using lip.smul c0⟩, fun x => (mul_le_mul_of_nonneg_left (range x).2 c0).trans (div_mul_cancel₀ _ γ0.ne').le,
    fun x ⟨mem, _, _⟩ => ?_, support⟩
  rw [Pi.smul_apply, show f x = γ by simp only [f, if_pos mem]; grind, smul_eq_mul, div_mul_cancel₀ _ γ0.ne']

end HasGap

theorem HasMeasures.shells {η : Pt K → RealFiltration G.Sub} {Z : Set (Pt K)} {R ω₀ ω r r₁ e a s τ Δ ε l' : ℝ} {ι : Type}
    (hS : HasMeasures T g S) (band : IsBand 𝒱) (gap : HasGap g K₀) (cell : SimpleFunc T.Place ι) (bounded : ∀ x, (η x).IsBounded R)
    (sections : ∀ D, IsLip g (2 * s / γ) D → (∀ x, D x ≤ 2 * s) → (∀ x, D x ≠ 0 → |x.u - l| ≤ 2) →
      HasSections g S η ω₀ r₁ {x | l - 2 ≤ x.u} D (Δ • T.depth 𝒱) e)
    (all : ∀ v ∈ 𝒱, ∀ t, ∃ h ∈ localGroup K₀ v, h.u = t) (mass : ∀ v ∈ 𝒱, .ofReal a ≤ T.kernel v (shell K₀ (l' - l) γ))
    (apart : l + 1 ≤ l') (ω0 : 0 < ω₀) (r0 : 0 < r) (τ0 : 0 < τ) (Δ0 : 0 < Δ) (s0 : 0 < s) (γ0 : 0 < γ) (ε0 : 0 ≤ ε)
    (hω : 2 * ω₀ ≤ ω) (τ1 : τ ≤ 1 / 40) (hs : s ≤ r₁) (β1 : β ≤ 1 / 4) (hγ : 4 * γ ≤ τ * β) (shallow : 8 * Δ ≤ τ * s * exp l * a)
    (bad : ∀ t ∈ ({l, l'} : Set ℝ), volume.real (shell K₀ t (2 * β) \ Z) ≤ τ * β * volume.real (K₀ : Set K))
    (error : (⌊2 * R / ω₀⌋₊ + 1) * e ≤ ε * (4 * τ * Δ * (s * (β * volume.real (K₀ : Set K))))) :
    MostPlaces 𝒱 ε fun 𝒲 => ∃ v ∈ 𝒲, (∀ v' ∈ 𝒲, cell v' = cell v) ∧ ∃ k, HasLevels η (Δ • T.depth 𝒲) ω (12 * (4 * τ))
      (shell K₀ l' β ∩ Z ∩ tube g (localGroup K₀ v) r k)
      ({x | ∃ w ∈ shell K₀ l (2 * β) ∩ Z, g.dist x w < r} ∩ tube g (localGroup K₀ v) r k) := by
  have β0 : 0 < β := pos_of_mul_pos_right (by linarith) τ0.le
  have γβ : 4 * γ ≤ β := by nlinarith
  have μ0 : 0 < volume.real (K₀ : Set K) := ENNReal.toReal_pos (gap.isOpen.measure_ne_zero _ ⟨1, K₀.one_mem⟩) (measure_ne_top _ _)
  have fin t β {X : Set (Pt K)} (h : X ⊆ shell K₀ t β) : volume X ≠ ⊤ := measure_ne_top_of_subset h (gap.isCompact t β).measure_ne_top
  obtain ⟨D, lip, below, full, support⟩ := gap.exists_plateau l (β + γ + γ + γ) γ0 (by linarith) (t := (1 + τ) * s) (by positivity)
  have hD := lip.isDivisor
  have twice : (1 + τ) * s ≤ 2 * s := by nlinarith
  have wide := support.trans (shell_mono (γ := 2 * β) (by linarith))
  obtain ⟨ϱ, main, ϱ0, ϱγ⟩ := (((sections D (lip.mono (by gcongr ?_ / _)) (fun x => (below x).trans twice) fun x hx => by
      obtain ⟨-, _, _⟩ := wide (subset_tsupport _ hx)
      exact abs_le.2 ⟨by linarith, by linarith⟩).mostPlaces (B := shell K₀ l' β ∩ Z) (Z := shell K₀ l (2 * β) ∩ Z) (τ := 4 * τ) (ε := ε)
    hS band gap cell bounded ω0 hω r0 (s0.trans_le hs) (by positivity) (by linarith) Δ0 hs
    (fun z hz => show l - 2 ≤ z.u by linarith [hz.1.2.1]) hD (fun z hz => hz.1) (fun x hx => (support hx).1) all).and
    (Ioc_mem_nhdsGT γ0)).exists
  obtain ⟨Ψ, P, -, fills⟩ := exists_sources g (Z := shell K₀ l' β ∩ Z) (fun z hz => hz.1.2) ϱ0 s0.le
  have div m := (P m).isDivisor_sum le_rfl
  have : 0 ≤ 1 - τ := by linarith
  obtain ⟨m, degree⟩ := exists_le_integral (μ := volume) (a := (1 - τ) * (2 * β * volume.real (K₀ : Set K)))
    (fun m => (div m).integrable) (fun m => (div m).nonneg) s0 fills (by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (fin _ _ inter_subset_left), ← Measure.real]
      have h := measureReal_union_le (μ := volume) (shell K₀ l' β ∩ Z) (shell K₀ l' β \ Z)
      rw [inter_union_diff, volume_shell _ _ β0.le] at h
      linarith [bad l' (by simp), mul_pos (mul_pos τ0 β0) μ0, measureReal_mono (μ := volume)
        (diff_subset_diff_left (t := Z) (shell_mono (K₀ := K₀) (l := l') (by linarith : β ≤ 2 * β))) (fin _ _ diff_subset)])
  have unit : 0 < s * (β * volume.real (K₀ : Set K)) := by positivity
  have large : s * (β * volume.real (K₀ : Set K)) ≤ ∫ w, (P m).total w := le_trans (by nlinarith) degree
  have source w (hw : w ∈ tsupport (P m).total) : w ∈ shell K₀ l' (β + γ) :=
    ((P m).exists_centre hw).elim fun z h => gap.mem_shell h.1.1 (h.2.trans_le ϱγ) (by linarith)
  refine main (P m) (disjoint_left.2 fun w h₁ h₂ => by linarith [(wide h₁).2.2, (source w h₂).2.1]) ?_ (unit.trans_le large) ?_ ?_
    (error.trans (by gcongr))
  · refine hS.red_le hD (div m) (U := l' - l + log 2) (t := τ * s * exp l' / 4) (gap.isCompact ..) γ0
      (fun φ ⟨_, _, _⟩ => ⟨by linarith, by linarith [log_two_gt_d9]⟩) (by positivity) ?_ band mass ?_
    · rintro φ ⟨hφ, _, _⟩ w hw w' near
      obtain ⟨mem, _, _⟩ := source w hw
      have freq : exp (l' - log 2) ≤ w.freq := exp_le_exp.2 (by linarith [log_two_gt_d9])
      rw [full w' (gap.mem_shell (x := φ⁻¹ * w) ⟨mul_mem (inv_mem hφ) mem, by simp only [Pt.mul_u, Pt.inv_u]; constructor <;> linarith⟩
        near (by linarith))]
      grw [(P m).sum_le le_rfl, ← freq, exp_sub, exp_log two_pos]
      field_simp
      linarith
    · rw [exp_neg, exp_add, exp_sub, exp_log two_pos]
      field_simp
      linarith
  · grw [integral_le_mul_real (fin l ((1 + τ) * β) subset_rfl) (fun w => ⟨hD.nonneg w, below w⟩)
      fun w hw => shell_mono (by linarith) (support (subset_tsupport _ hw)), volume_shell _ _ (by positivity), Source.total, ← degree]
    linarith [mul_le_mul_of_nonneg_right (show (1 + τ) * (1 + τ) ≤ (1 + 4 * τ) * (1 - τ) by nlinarith) unit.le]
  · have e : volume.restrict (shell K₀ l (2 * β) ∩ Z)ᶜ (shell K₀ l (2 * β)) = volume (shell K₀ l (2 * β) \ Z) := by
      rw [Measure.restrict_apply (gap.isCompact ..).measurableSet, ← diff_eq, diff_self_inter]
    grw [integral_le_mul_real (e.trans_ne (fin _ _ diff_subset)) (fun w => ⟨hD.nonneg w, (below w).trans twice⟩)
      fun w hw => wide (subset_tsupport _ hw), Measure.real, e, ← Measure.real, bad l (by simp), ← large]
    linarith [mul_pos τ0 unit]

end FontaineMazurTheory.Local.Principle
