import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SequenceSections
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.StageSequences
import Gln.GaussianModel.SteinbergForms.FilledFibre.BumpFunctions.Main

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory
open SteinbergRankThree (AdicField)
open SteinbergForms.Leaf (Setting Roots)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {𝒦 : Ultrafilter ℕ} {P : Sheets.Power K 𝒦}

section
variable {A S : Type} (𝒜 : Ultrafilter A) (𝒮 : Ultrafilter S) (P)

abbrev deeper (k : ℕ) : Ultrafilter ((P.J × A) × S) := uiter (uiter (P.inner k) fun _ => 𝒜) fun _ => 𝒮

theorem tendsto_deeper (k) : Tendsto (fun j : (P.J × A) × S => j.1.1) (deeper P 𝒜 𝒮 k) (P.inner k) :=
  tendsto_iff_eventually.2 fun _ h => by simpa [eventually_uiter]

include P in
theorem tendsto_level (𝒥 : ℕ → Ultrafilter A) : Tendsto Prod.fst (uiter 𝒦 𝒥).1 atTop :=
  tendsto_iff_eventually.2 fun _ h => by simpa [eventually_uiter] using h.filter_mono P.free

theorem eventually_deeper {p : ℕ × (P.J × A) × S → Prop} : (∀ᶠ i in uiter 𝒦 (deeper P 𝒜 𝒮), p i) ↔
    ∀ᶠ o : ℕ × P.J × A in (uiter 𝒦 fun k => uiter (P.inner k) fun _ => 𝒜).1, ∀ᶠ s in 𝒮, p (o.1, o.2, s) := by simp only [eventually_uiter]

theorem deeper_diag {p : ℕ → ℕ × (P.J × A) × S → Prop} (h : ∀ k, ∀ᶠ i in uiter 𝒦 (deeper P 𝒜 𝒮), p k i) : ∃ f : ℕ × P.J × A → ℕ,
    Tendsto (fun i : ℕ × _ × S => f (i.1, i.2.1)) (uiter 𝒦 (deeper P 𝒜 𝒮)).1 atTop ∧ ∀ᶠ i in (uiter 𝒦 (deeper P 𝒜 𝒮)).1, ∀ k ≤ f (i.1, i.2.1), p k i := by
  have : Unbounded _ := ⟨_, tendsto_level P fun k => uiter (P.inner k) fun _ => 𝒜⟩
  obtain ⟨f, t, h⟩ := GaussianFoundations.exists_slow fun k => (eventually_deeper P 𝒜 𝒮).1 (h k)
  exact ⟨f, tendsto_iff_eventually.2 fun _ h => (eventually_deeper ..).2 ((t.eventually h).mono fun _ h => .of_forall fun _ => h),
    (eventually_deeper ..).2 (h.mono fun _ => (Set.finite_Iic _).eventually_all.2)⟩

theorem eventually_iteratedUltrafilter_deeper {p : ℕ × P.J → Prop} (h : ∀ᶠ i in uiter 𝒦 P.inner, p i) : ∀ᶠ i in (uiter 𝒦 (deeper P 𝒜 𝒮)).1, p (i.1, i.2.1.1) := by
  simpa [eventually_uiter] using h

variable {P} in
abbrev indexed (F : Sheets.Fibre P) (V : ValuedPow (uiter 𝒦 (deeper P 𝒜 𝒮)) 1 K) [v : IsScaled V] (y : ℕ × P.J → Roots SteinbergRankThree.Half.Cl)
    (h : ∀ᶠ i in uiter 𝒦 P.inner, y i = F.pt i) : Indexed F where
  power := ⟨P.free, (P.J × A) × S, deeper P 𝒜 𝒮, V⟩
  isScaled := v
  out j := j.1.1
  tendsto_out := tendsto_deeper P 𝒜 𝒮
  base := ⟨fun i => F.pt (i.1, i.2.1.1), fun _ => F.small _, F.spread.imp fun _ h => ⟨h.1, fun k x => by simpa [eventually_uiter] using h.2 k x⟩⟩
  base_pt _ := rfl
  Outer := ℕ × P.J × A
  outer i := (i.1, i.2.1)
  index o := (o.1, o.2.1)
  index_outer _ := rfl
  pt o := y (o.1, o.2.1)
  pt_outer := eventually_iteratedUltrafilter_deeper P 𝒜 𝒮 (p := fun i => y i = F.pt i) h

end

theorem Common.Full.exists_areas (h : C.Full) (b : Stage.Back L) (F : Sheets.Fibre P) :
    ∃ (X : Indexed F) (Z : Levels C (uiter 𝒦 X.power.inner) X.outer) (R : Z.Orders), (∃ t, ∀ o, (Z.outline o).area.depth = t) ∧ R.back = b ∧ ∀ o, (Z.outline o).area.centre = Roots.up (X.pt o) := by
  classical
  obtain ⟨c, p, d, l, off⟩ := exists_off F
  have : Nonempty {y : Roots SteinbergRankThree.Half.Cl // c ≤ ‖Roots.log y‖₊ ∧ ‖y‖₊ ∈ Set.Icc c d} := ⟨_, off.exists.choose_spec⟩
  obtain ⟨y, eq⟩ := (off.mono fun i h => (⟨⟨_, h⟩, rfl⟩ : ∃ y : {y // c ≤ ‖Roots.log y‖₊ ∧ ‖y‖₊ ∈ Set.Icc c d}, y.1 = F.pt i)).choice
  obtain ⟨𝒜, a⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (SourceTranslation m G)))
  obtain ⟨S, 𝒮, H⟩ := h.exists_levels (O := ℕ × P.J × Finset (SourceTranslation m G)) (y := fun o => Roots.up (y (o.1, o.2.1)).1) (ε := fun o => (o.1 + 4 * (m + 1))⁻¹) p l
    (fun o => ⟨by positivity, inv_lt_one_of_one_lt₀ (by norm_cast; omega)⟩) fun o => by simpa [← NNReal.coe_le_coe] using (y _).2
  have t := tendsto_level P (deeper P 𝒜 𝒮)
  have : Unbounded _ := ⟨_, t⟩
  obtain ⟨V, v⟩ := exists_isScaled (uiter 𝒦 (deeper P 𝒜 𝒮)) K
  obtain ⟨Z, dp, e, s⟩ := H (𝒰 := uiter 𝒦 (deeper P 𝒜 𝒮)) (fun i => (i.1, i.2.1)) (·.2.2) (fun _ h => (eventually_deeper ..).2 (.of_forall h))
    (tendsto_atTop_add_const_right _ (4 * (m + 1 : ℝ)) (tendsto_natCast_atTop_atTop.comp t)).inv_tendsto_atTop
  let R : Z.Orders := ⟨b, (·.2.2), fun r => by simpa [eventually_uiter] using (eventually_ge_atTop {r}).filter_mono a,
    fun o => ⟨by rw [s]; exact mul_inv_le_one_of_le₀ (by simp) (by positivity)⟩, deeper_diag P 𝒜 𝒮⟩
  exact ⟨indexed 𝒜 𝒮 F V _ eq, Z, R, dp, rfl, e⟩

theorem Common.Full.exists_orders (h : C.Full) (b : Stage.Back L) (F : Sheets.Fibre P) :
    ∃ (X : Indexed F) (Z : Levels C (uiter 𝒦 X.power.inner) X.outer) (R : Z.Orders), R.back = b ∧ ∀ o, (Z.outline o).area.centre = Roots.up (X.pt o) :=
  let ⟨X, Z, R, _, h⟩ := h.exists_areas b F; ⟨X, Z, R, h⟩

variable (L) in
theorem exists_stationary (two : 2 ≤ m) (F : Sheets.Fibre P) : ∃ X : Over (L.toG.prod L.toSL).range F, X.filled.Stationary ∧ X.filled.Bumps :=
  have := L.topGroup; have := L.locallyCompact; have := L.second; have : (m + 1).AtLeastTwo := ⟨two.step⟩
  let ⟨_, _, h⟩ := exists_common two le_rfl L.isOpen_window L.nonempty_window
  let ⟨X, _, R, _, e⟩ := h.exists_orders Classical.ofNonempty F
  have : Unbounded _ := ⟨_, tendsto_level P X.power.inner⟩
  ⟨⟨X, (R.twigs e).filled _⟩, (R.twigs e).stationary _, R.bumps _ e⟩

variable (L) in
theorem canFill (two : 2 ≤ m) : CanFill K (L.toG.prod L.toSL).range := fun F => (exists_stationary L two F).nonempty

end SteinbergForms.Filling.Limit
