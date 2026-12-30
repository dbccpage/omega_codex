import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Colength
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice FontaineMazurTheory.Format FontaineMazurTheory.Bundle
open RealFiltration (const)
open Fintype (card)
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.Jet

variable {α β ι : Type} [Fintype α] [Fintype β] {Λ : DepthSpace} {G : Ground Λ} {δ : Λ}

section Lattice

variable {L : Type*} [CompleteMetricLattice L] {X U : α → L}

theorem relVal_iSup_le (X U : α → L) : relVal (⨆ a, X a) (⨆ a, U a) ≤ ∑ a, relVal (X a) (U a) := by
  rw [← Finset.sup_univ_eq_iSup X]
  exact (relVal_finset_sup_le_sum ..).trans (Finset.sum_le_sum fun a _ => relVal_mono le_rfl (le_iSup U a))

theorem val_iSup_of_le (free : ∑ a, val (U a) ≤ val (⨆ a, U a)) (le : ∀ a, X a ≤ U a) :
    val (⨆ a, X a) = ∑ a, val (X a) := by
  have h₁ := relVal_iSup_le U X
  have h₂ := relVal_iSup_le X fun _ => ⊥
  simp only [relVal_of_ge (le _), relVal_of_ge (iSup_mono le), Finset.sum_sub_distrib] at h₁
  simp only [iSup_bot, relVal_of_ge bot_le, CompleteMetricLattice.val_bot, sub_zero] at h₂
  linarith

theorem ae_mem_law {x : RealFiltration L} {a b : ℝ} (h : x ∈ Icc (const a) (const b)) : ∀ᵐ c ∂x.law, c ∈ Icc a b := by
  have h₁ : x.law (Iio a) = 0 := (measureReal_eq_zero_iff).1 <| by
    rw [x.law_real_Iio, RealFiltration.const_le_iff.1 h.1 a le_rfl]; exact sub_self _
  have h₂ : x.law (Ioi b) = 0 := (measureReal_eq_zero_iff).1 <| by
    rw [x.law_real_Ioi, show ⨆ c ∈ Ioi b, x.step c = ⊥ from iSup₂_eq_bot.2 (RealFiltration.le_const_iff.1 h.2)]; exact CompleteMetricLattice.val_bot
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁, measure_eq_zero_iff_ae_notMem.1 h₂] with c h₁ h₂
  exact ⟨not_lt.1 h₁, not_lt.1 h₂⟩

end Lattice

section Reduce

variable (t : Tensor G.toBundle G.toBundle G.toBundle) (h : 0 < δ) (S T : G.Sub)

def bar : G.Red h := G.reduce h S

@[simp] theorem lat_bar : (bar h S).lat = S.red δ := rfl

@[simp] theorem val_bar : val (bar h S) = val S := val_reduce h S

@[simp] theorem bar_top : bar h (⊤ : G.Sub) = ⊤ := reduce_top h

@[simp] theorem bar_bot : bar h (⊥ : G.Sub) = ⊥ := reduce_bot h

theorem bar_mono : Monotone (bar (G := G) h) := fun _ _ => reduce_mono h

theorem bar_inf : bar h (t.left S ⊓ t.right T) = bar h (t.left S) ⊓ bar h (t.right T) := Red.ext (t.red_inf h.le S T)

theorem val_mem (S : G.Sub) : val S ∈ Icc 0 1 := ⟨val_nonneg S, (val_le_mass S).trans_eq G.dim_eq⟩

theorem bar_along {S : ℝ → G.Sub} (hS : Monotone S) (y : RealFiltration G.Sub) :
    bar h (t.along y S) = ⨆ b, bar h (t.left (S b) ⊓ t.right (y.step b)) := by
  refine (eq_of_le_of_val_le (iSup_le fun b => bar_mono h (t.le_along y S b)) ?_).symm
  simp only [bar_inf, val_bar, t.val_along y hS]
  refine (Staircase.val_iSup (fun _ _ le => bar_mono h (t.left_mono (hS le)))
    (fun _ _ le => bar_mono h (t.right_mono (y.antitone_step le))) (fun _ _ le => val_mono (hS le))
    (fun _ => val_mem _) fun b c => ?_).ge
  rw [← bar_inf, val_bar, t.val_inf, y.law_real_Ici]

variable {h} (Z Z' : G.Red h)

theorem val_red_mem : val Z ∈ Icc 0 1 := ⟨val_nonneg Z, (val_le_mass Z).trans_eq (by simp)⟩

def onRight : G.Red h := ⟨t.lat G.o Z.lat, (t.o_lat_mem ⟨Z.ge, Z.le⟩).1, (t.o_lat_mem ⟨Z.ge, Z.le⟩).2⟩

theorem onRight_bar : onRight t (bar h T) = bar h (t.right T) := Red.ext (t.red_right T δ).symm

theorem onRight_sup : onRight t (Z ⊔ Z') = onRight t Z ⊔ onRight t Z' := Red.ext (t.lat_sup ..)

theorem onRight_mono : Monotone (onRight t (h := h)) := .of_map_sup (onRight_sup t)

theorem val_onRight_inf : val (onRight t Z ⊓ bar h (t.left S)) = val Z * val S := by
  have := t.val_red_inf_lat ⟨Z.ge, Z.le⟩ S
  have ne := (size_pos h).ne'
  rw [inf_comm, Red.val_eq, Red.val_eq Z, Red.lat_inf, lat_bar, show (onRight t Z).lat = t.lat G.o Z.lat from rfl, this,
    G.dim_eq]
  field_simp
  ring

theorem val_onRight : val (onRight t Z) = val Z := by simpa using val_onRight_inf t ⊤ Z

theorem onRight_sup_inf : onRight t (Z ⊔ Z') ⊓ bar h (t.left S) =
    onRight t Z ⊓ bar h (t.left S) ⊔ onRight t Z' ⊓ bar h (t.left S) := by
  simp only [onRight_sup, inf_comm _ (bar h _)]
  exact Red.ext (t.distributes_red ⟨Z.ge, Z.le⟩ ⟨Z'.ge, Z'.le⟩ S).inf_sup

theorem cut_eq_sup : S.cut G.o Z.lat = (bar h S ⊔ Z).lat := by
  rw [Red.lat_sup, lat_bar, Sub.red, Sub.cut_sup, sup_eq_right.2 Z.ge]

theorem coker_eq_lat : coker Z.lat S = -val (bar h S ⊔ onRight G.tensor.swap Z).lat := by rw [← cut_eq_sup]; rfl

theorem coker_eq_red : coker Z.lat S = size δ * (1 - val (bar h S ⊔ onRight G.tensor.swap Z)) := by
  rw [coker_eq_lat, Red.val_lat, G.dim_eq]; ring

theorem times_cut : times Z.lat (S.cut G.o Z.lat) T =
    (bar h (G.tensor.left S ⊓ G.tensor.right T) ⊔ onRight G.tensor.swap Z).lat := by
  have : times Z.lat (bar h S ⊔ Z).lat T =
      (onRight G.tensor.swap (bar h S ⊔ Z) ⊓ bar h (G.tensor.swap.left T) ⊔ onRight G.tensor.swap Z).lat := by
    rw [inf_comm]
    exact G.cut_eq' _ (onRight G.tensor.swap (bar h S ⊔ Z)).ge (onRight G.tensor.swap (bar h S ⊔ Z)).le
      (onRight G.tensor.swap Z).ge
  rw [cut_eq_sup, this, onRight_sup_inf, sup_assoc, sup_eq_right.2 (inf_le_left (a := onRight G.tensor.swap Z)), onRight_bar,
    bar_inf]
  rfl

theorem coker_along {S : ℝ → G.Sub} (hS : Monotone S) {y : RealFiltration G.Sub} {m : ℝ} (top : y.step m = ⊤) :
    coker Z.lat (G.tensor.along y S) = ∫ b, coker Z.lat (G.tensor.left (S b)) ∂y.law := by
  have mono : Monotone fun b => bar h (S b) ⊔ Z := fun _ _ le => sup_le_sup_right (bar_mono h (hS le)) _
  have eq : bar h (G.tensor.along y S) ⊔ onRight G.tensor.swap Z =
      ⨆ b, onRight G.tensor.swap (bar h (S b) ⊔ Z) ⊓ bar h (G.tensor.swap.left (y.step b)) := by
    simp only [onRight_sup_inf, iSup_sup_eq, bar_along _ h hS, bar_inf, onRight_bar]
    exact congrArg _ (le_antisymm (le_iSup_of_le m (by simp [top])) (iSup_le fun _ => inf_le_left))
  have one (b) : val (bar h (G.tensor.left (S b)) ⊔ onRight G.tensor.swap Z) = val (bar h (S b) ⊔ Z) := by
    rw [← val_onRight G.tensor.swap (bar h (S b) ⊔ Z), onRight_sup, onRight_bar]; rfl
  simp only [coker_eq_red, one, eq]
  rw [integral_const_mul, integral_sub (integrable_const _) mono.integrable_val,
    Staircase.val_iSup (μ := y.law) (fun _ _ le => onRight_mono _ (mono le))
      (fun _ _ le => bar_mono h (G.tensor.swap.left_mono (y.antitone_step le))) (fun _ _ le => val_mono (mono le))
      (fun _ => val_red_mem _) fun b c => by rw [val_onRight_inf, y.law_real_Ici]]
  simp

end Reduce

section Coker

variable {Y Y' : G.Lat} {K K' : G.Sub}

theorem coker_eq_vol (le : Y ≤ G.o) (K : G.Sub) : coker Y K = (G.tensor.lat Y G.o).vol K - val Y := by
  have := Lat.vol_sub_vol ((G.tensor.lat_mono le (le_refl G.o)).trans_eq G.tensor.lat_o) K
  simp only [Lat.o_vol, G.tensor.val_lat, G.dim_eq, val_o] at this
  unfold coker
  linarith

theorem coker_top (le : Y ≤ G.o) : coker Y ⊤ = 0 := by simp [coker_eq_vol le]

theorem coker_o (K : G.Sub) : coker G.o K = 0 := by simp [coker]

theorem coker_twist (le : Y ≤ G.o) (h : 0 ≤ δ) (K : G.Sub) : coker (-δ +ᵥ Y) K = coker Y K + size δ * (1 - val K) := by
  rw [coker_eq_vol le, coker_eq_vol ((Lat.neg_vadd_le h Y).trans le), G.tensor.vadd_lat, Lat.vadd_vol, Lat.val_vadd,
    size_neg, G.dim_eq]
  ring

theorem coker_sub_mem (le : Y ≤ Y') (le' : Y' ≤ G.o) (near : -δ +ᵥ Y' ≤ Y) (hK : K ≤ K') :
    coker Y K - coker Y K' - (coker Y' K - coker Y' K') ∈ Icc 0 (size δ * (val K' - val K)) := by
  have h₁ := Lat.vol_sub_vol_mono (G.tensor.lat_mono le (le_refl G.o)) hK
  have h₂ := Lat.vol_sub_vol_mono (G.tensor.lat_mono near (le_refl G.o)) hK
  simp only [G.tensor.vadd_lat, Lat.vadd_vol, size_neg] at h₂
  simp only [coker_eq_vol le', coker_eq_vol (le.trans le')]
  constructor <;> linarith

theorem coker_cut {S : G.Sub} (le : G.tensor.left S ≤ K) (Y : G.Lat) : coker (S.cut G.o Y) K = coker Y K := by
  unfold coker
  rw [← G.tensor.cut_left, G.tensor.lat_o, ← sup_eq_right.2 ((G.tensor.left S).le_cut G.o (G.tensor.lat Y G.o)),
    ← Sub.cut_sup, sup_eq_left.2 (Sub.cut_mono le le_rfl le_rfl)]

end Coker

structure IsCoord (R : ℝ) (A : Set α → ℝ → G.Sub) : Prop where
  pos : 0 < R
  antitone : ∀ s, Antitone (A s)
  le_zero : ∀ s t, A s t ≤ A s 0
  degGE : ∀ s t, (A s t).DegGE 0
  iSup_eq : ∀ s t, ⨆ a ∈ s, A {a} t = A s t
  top : A univ 0 = ⊤
  val_eq : ∀ a t, val (A {a} t) = max (R - max t 0) 0 / (card α * R)

variable {R R' : ℝ} {A : Set α → ℝ → G.Sub} {A' : Set β → ℝ → G.Sub} {y y' : α → RealFiltration G.Sub}

omit [Fintype α] in
theorem marked_mono (A : Set α → ℝ → G.Sub) (le : y ≤ y') : marked A y ≤ marked A y' :=
  iSup_mono fun a => iSup_mono fun b => inf_le_inf_left _ (G.tensor.right_mono (le a b))

omit [Fintype α] in
theorem le_marked (A : Set α → ℝ → G.Sub) (y : α → RealFiltration G.Sub) (a : α) (t : ℝ) :
    G.tensor.left (A {a} t) ⊓ G.tensor.right ((y a).step (-t)) ≤ marked A y :=
  le_iSup_of_le a (le_iSup_of_le (-t) (by simp only [neg_neg, le_rfl]))

namespace IsCoord

variable (hA : IsCoord R A)
include hA

theorem monotone (s : Set α) : Monotone fun b => A s (-b) := fun _ _ le => hA.antitone s (neg_le_neg le)

theorem marked_fixed (u : RealFiltration G.Sub) : marked A (fun _ => u) = G.tensor.along u fun b => A univ (-b) := by
  simp only [marked, Transfer.sections, ← hA.iSup_eq univ, iSup_univ, Tensor.along_iSup]

theorem marked_const (t : ℝ) : marked A (fun _ => const (-t)) = G.tensor.left (A univ t) := by
  rw [hA.marked_fixed]
  refine le_antisymm (iSup_le fun b => ?_) (le_iSup_of_le (-t) (by simp [RealFiltration.step_const]))
  rw [RealFiltration.step_const]
  split_ifs with le
  · exact inf_le_of_left_le (G.tensor.left_mono (hA.antitone _ (by linarith)))
  · simp

theorem sections_le (a : α) (u : RealFiltration G.Sub) : Transfer.sections (A {a}) u ≤ G.tensor.left (A {a} 0) :=
  iSup_le fun _ => inf_le_of_left_le (G.tensor.left_mono (hA.le_zero ..))

theorem iSup_left : ⨆ a, G.tensor.left (A {a} 0) = ⊤ := by
  rw [← G.tensor.left_iSup, ← iSup_univ, hA.iSup_eq, hA.top, TopHomClass.map_top]

variable [Nonempty α]

theorem sum_val : ∑ a, val (G.tensor.left (A {a} 0)) = 1 := by
  have := hA.pos
  simp [hA.val_eq, this.le]
  field_simp

theorem val_marked_eq_sum (y : α → RealFiltration G.Sub) : val (marked A y) = ∑ a, val (Transfer.sections (A {a}) (y a)) :=
  val_iSup_of_le (by rw [hA.sum_val, hA.iSup_left]; simp) fun a => hA.sections_le a _

theorem val_marked (hy : ∀ a, y a ∈ Icc (const (-R)) (const 0)) : R * val (marked A y) = R + 𝔼 a, (y a).mean := by
  have pos := hA.pos
  have one (a) : val (Transfer.sections (A {a}) (y a)) = (R + (y a).mean) / (card α * R) := by
    rw [Transfer.sections, G.tensor.val_along _ (hA.monotone _), integral_congr_ae (g := fun b => (R + b) / (card α * R)),
      integral_div, integral_add (integrable_const _) ((y a).memLp_law.integrable (by norm_num)), (y a).integral_law]
    · simp
    · filter_upwards [ae_mem_law (hy a)] with b ⟨h₁, h₂⟩
      rw [hA.val_eq, max_eq_left (neg_nonneg.2 h₂), max_eq_left (by linarith), sub_neg_eq_add]
  simp only [hA.val_marked_eq_sum, one, ← Finset.sum_div, Finset.sum_add_distrib, Fintype.expect_eq_sum_div_card,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem bar_marked (h : 0 < δ) (y : α → RealFiltration G.Sub) :
    bar h (marked A y) = ⨆ a, bar h (Transfer.sections (A {a}) (y a)) := by
  have zero (a) : (G.tensor.left (A {a} 0)).DegGE 0 := (G.tensor.leftEmbedding G.dim_eq).degGE_sub (hA.degGE _ _)
  have span (s : Finset α) : Sub.DegGE (s.sup fun a => G.tensor.left (A {a} 0)) 0 ∧
      bar h (s.sup fun a => G.tensor.left (A {a} 0)) = s.sup fun a => bar h (G.tensor.left (A {a} 0)) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨⟨.bot, by simp⟩, by simp⟩
    | cons a s _ ih =>
      rw [Finset.sup_cons, Finset.sup_cons, ← ih.2]
      exact ⟨(zero a).sup_zero ih.1, reduce_sup h (contact_eq_zero_of_degGE h.le (zero a) ih.1)⟩
  have span := (span .univ).2
  simp only [Finset.sup_univ_eq_iSup, hA.iSup_left] at span
  refine (eq_of_le_of_val_le ((bar_mono h).le_map_iSup) ?_).symm
  rw [val_iSup_of_le (U := fun a => bar h (G.tensor.left (A {a} 0))) (by simp only [← span, val_bar, hA.sum_val]; simp)
    fun a => bar_mono h (hA.sections_le a _)]
  simp only [val_bar]
  exact (hA.val_marked_eq_sum y).le

theorem bar_marked_comp (h : 0 < δ) (σ : α → ι) {y : ι → RealFiltration G.Sub} (hy : ∀ g, y g ≤ const 0) (t : ℝ) :
    bar h (marked A fun a => (y (σ a)).translate (-t)) =
      ⨆ j : ι × ℝ≥0, bar h (G.tensor.left (A (σ ⁻¹' {j.1}) (j.2 + t)) ⊓ G.tensor.right ((y j.1).step (-j.2))) := by
  refine le_antisymm ?_ (iSup_le fun j => bar_mono h ?_)
  · simp only [hA.bar_marked, Transfer.sections, bar_along _ h (hA.monotone _), RealFiltration.step_translate]
    refine iSup₂_le fun a b => ?_
    rcases lt_or_ge 0 (b - -t) with lt | le
    · simp only [RealFiltration.le_const_iff.1 (hy _) _ lt, BotHomClass.map_bot, inf_bot_eq, bar_bot, bot_le]
    · obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = -(b - -t) := ⟨⟨_, neg_nonneg.2 le⟩, rfl⟩
      refine le_iSup_of_le (σ a, s) (bar_mono h ?_)
      dsimp only
      rw [show (s : ℝ) + t = -b by linarith, hs, neg_neg, ← hA.iSup_eq (σ ⁻¹' _)]
      exact inf_le_inf_right _ (G.tensor.left_mono (le_iSup₂_of_le a rfl le_rfl))
  · simp only [← hA.iSup_eq (σ ⁻¹' _), Tensor.left_iSup_inf_right]
    refine iSup₂_le fun a (ha : σ a = j.1) => le_trans ?_ (le_marked A _ a (j.2 + t))
    rw [RealFiltration.step_translate, ha, show -((j.2 : ℝ) + t) - -t = -j.2 by ring]

open Classical in
theorem tendsto_times {h : 0 < δ} (Z : G.Red h) (σ : α → ι) {y : ι → RealFiltration G.Sub} (hy : ∀ g, y g ≤ const 0)
    (t : ℝ) (j₀ : ι × ℝ≥0) : Tendsto (fun s : Finset (ι × ℝ≥0) => val ((insert j₀ s).sup' (Finset.insert_nonempty ..)
      fun j => times Z.lat ((A (σ ⁻¹' {j.1}) (j.2 + t)).cut G.o Z.lat) ((y j.1).step (-j.2)))) atTop
      (𝓝 (-coker Z.lat (marked A fun a => (y (σ a)).translate (-t)))) := by
  have : Nonempty (ι × ℝ≥0) := ⟨j₀⟩
  have key (f : ι × ℝ≥0 → G.Red h) : Tendsto (fun s : Finset (ι × ℝ≥0) =>
      val ((insert j₀ s).sup' (Finset.insert_nonempty ..) fun j => (f j).lat)) atTop (𝓝 (val (⨆ j, f j).lat)) := by
    have lim := tendsto_atTop_iSup (f := fun s : Finset (ι × ℝ≥0) => s.sup f) fun _ _ => Finset.sup_mono
    rw [show ⨆ s : Finset (ι × ℝ≥0), s.sup f = ⨆ j, f j by simp only [Finset.sup_eq_iSup, ← iSup_eq_iSup_finset]] at lim
    refine (((continuous_val.comp Red.continuous_lat).tendsto _).comp
      (lim.comp (tendsto_atTop_mono (Finset.subset_insert j₀) tendsto_id))).congr fun s => ?_
    simp only [Function.comp]
    rw [← Finset.sup'_eq_sup (Finset.insert_nonempty ..), Finset.apply_sup'_eq_sup'_comp _ Red.lat Red.lat_sup]
    rfl
  simp only [times_cut, coker_eq_lat, neg_neg, hA.bar_marked_comp h σ hy, iSup_sup]
  exact key _

theorem coker_of_similar [Nonempty β] (hA' : IsCoord R' A') {δ' : Λ} {h : 0 < δ} {h' : 0 < δ'} (Z : G.Red h) (Z' : G.Red h')
    (σ : α → ι) (σ' : β → ι) {θ t : ℝ}
    (sim : Format.Similar θ Z.lat (fun j : ι × ℝ≥0 => (A (σ ⁻¹' {j.1}) j.2).cut G.o Z.lat) Z'.lat
      fun j => (A' (σ' ⁻¹' {j.1}) (j.2 + t)).cut G.o Z'.lat) {y : ι → RealFiltration G.Sub} (hy : ∀ g, y g ≤ const 0) :
    coker Z'.lat (marked A' fun b => (y (σ' b)).translate (-t)) =
      θ * coker Z.lat (marked A fun a => y (σ a)) + coker Z'.lat (marked A' fun _ => const (-t)) := by
  have key {y : ι → RealFiltration G.Sub} (hy : ∀ g, y g ≤ const 0) :
      -coker Z'.lat (marked A' fun b => (y (σ' b)).translate (-t)) - val Z'.lat =
        θ * (-coker Z.lat (marked A fun a => y (σ a)) - val Z.lat) := by
    have j₀ : ι × ℝ≥0 := (σ (Classical.arbitrary α), 0)
    have lim := hA.tendsto_times Z σ hy 0 j₀
    simp only [add_zero, neg_zero, RealFiltration.translate_zero] at lim
    exact tendsto_nhds_unique (((hA'.tendsto_times Z' σ' hy t j₀).sub_const _).congr fun s => sim.sup' _ id _)
      ((lim.sub_const _).const_mul θ)
  have zero := key (y := fun _ => const (-0)) fun _ => by rw [neg_zero]
  rw [hA.marked_const, hA.top, TopHomClass.map_top, coker_top Z.le, neg_zero, RealFiltration.const_zero] at zero
  change -coker Z'.lat (marked A' fun _ => const (-t)) - _ = _ at zero
  linarith [key hy]

theorem relVal_sections_le (h : 0 < δ) (a : α) {u v : RealFiltration G.Sub} (hu : u ∈ Icc (const (-R)) (const 0)) :
    relVal (bar h (Transfer.sections (A {a}) (u ⊔ v))) (bar h (Transfer.sections (A {a}) u) ⊔ bar h (Transfer.sections (A {a}) v)) ≤
      (∫ s, contact δ (u.step s) (v.step s)) / size δ / (card α * R) := by
  have pos : 0 < card α * R := mul_pos (by positivity) hA.pos
  have law (c) : val (A {a} c) = (volume.restrict (Icc 0 R)).real (Ici c) / (card α * R) := by
    rw [hA.val_eq, measureReal_restrict_apply measurableSet_Ici, ← Ici_inter_Iic, ← inter_assoc, Ici_inter_Ici,
      Ici_inter_Iic, Real.volume_real_Icc]
  have stairs {Z : ℝ → G.Red h} (hZ : Monotone Z) :
      val (⨆ b, onRight G.tensor (Z b) ⊓ bar h (G.tensor.left (A {a} b))) = (∫ b in Icc 0 R, val (Z b)) / (card α * R) := by
    rw [← integral_div]
    exact Staircase.val_iSup (C := 1 / (card α * R)) (fun _ _ le => onRight_mono _ (hZ le))
      (fun _ _ le => bar_mono h (G.tensor.left_mono (hA.antitone _ le)))
      (fun _ _ le => div_le_div_of_nonneg_right (val_mono (hZ le)) pos.le)
      (fun _ => ⟨div_nonneg (val_nonneg _) pos.le, div_le_div_of_nonneg_right (val_red_mem _).2 pos.le⟩)
      fun b c => by rw [val_onRight_inf, law]; ring
  have eq (u : RealFiltration G.Sub) : bar h (Transfer.sections (A {a}) u) =
      ⨆ b, onRight G.tensor (bar h (u.step (-b))) ⊓ bar h (G.tensor.left (A {a} b)) := by
    rw [Transfer.sections, bar_along _ h (hA.monotone _), ← neg_surjective.iSup_comp]
    exact iSup_congr fun b => by rw [bar_inf, neg_neg, onRight_bar, inf_comm]
  have mono (u : RealFiltration G.Sub) : Monotone fun b => bar h (u.step (-b)) :=
    fun _ _ le => bar_mono h (u.antitone_step (neg_le_neg le))
  have both : Monotone fun b => bar h (u.step (-b)) ⊔ bar h (v.step (-b)) := (mono u).sup (mono v)
  simp only [eq, ← iSup_sup_eq, ← onRight_sup_inf]
  have le (b) : bar h (u.step b) ⊔ bar h (v.step b) ≤ bar h ((u ⊔ v).step b) := (bar_mono h).le_map_sup ..
  rw [relVal_of_ge (iSup_mono fun b => inf_le_inf_right (bar h (G.tensor.left (A {a} b))) (onRight_mono G.tensor (le (-b)))),
    stairs both, stairs (mono _), ← sub_div, ← integral_sub (mono _).integrable_val both.integrable_val]
  have gap (b) : val (bar h ((u ⊔ v).step b)) - val (bar h (u.step b) ⊔ bar h (v.step b)) =
      contact δ (u.step b) (v.step b) / size δ := by
    rw [val_bar, bar, bar, val_reduce_sup_reduce, RealFiltration.step_sup]; ring
  simp only [gap, integral_div]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_neg_eq_self fun s => contact δ (u.step s) (v.step s)]
  intro b out
  rcases not_and_or.1 out with lt | lt
  · rw [RealFiltration.le_const_iff.1 hu.2 _ (by linarith), contact_of_le bot_le]
  · rw [RealFiltration.const_le_iff.1 hu.1 _ (by linarith), contact_comm h.le, contact_of_le le_top]

theorem coker_supermodular {h : 0 < δ} (Z : G.Red h) (hy : ∀ a, y a ∈ Icc (const (-R)) (const 0)) (y' : α → RealFiltration G.Sub) :
    R * (coker Z.lat (marked A y) + coker Z.lat (marked A y') - coker Z.lat (marked A (y ⊓ y')) -
      coker Z.lat (marked A (y ⊔ y'))) ≤ 𝔼 a, ∫ s, contact δ ((y a).step s) ((y' a).step s) := by
  have pos := hA.pos
  have pos' := size_pos h
  simp only [coker_eq_red]
  generalize onRight G.tensor.swap Z = W
  have h₁ := val_sup_add_val_inf (bar h (marked A y) ⊔ W) (bar h (marked A y') ⊔ W)
  have h₂ := val_mono (le_inf (sup_le_sup_right (bar_mono h (marked_mono A (inf_le_left (a := y) (b := y')))) W)
    (sup_le_sup_right (bar_mono h (marked_mono A inf_le_right)) W))
  have h₃ : relVal (bar h (marked A (y ⊔ y'))) (bar h (marked A y) ⊔ bar h (marked A y')) ≤
      (𝔼 a, ∫ s, contact δ ((y a).step s) ((y' a).step s)) / (R * size δ) := by
    simp only [hA.bar_marked, ← iSup_sup_eq]
    refine (relVal_iSup_le _ _).trans ((Finset.sum_le_sum fun a _ => hA.relVal_sections_le h a (v := y' a) (hy a)).trans_eq ?_)
    simp only [← Finset.sum_div, Fintype.expect_eq_sum_div_card]
    field_simp
  have h₄ := (relVal_sup_sup_le _ _ W).trans h₃
  rw [relVal_of_ge (sup_le_sup_right (sup_le (bar_mono h (marked_mono A le_sup_left)) (bar_mono h (marked_mono A le_sup_right))) W),
    le_div_iff₀ (by positivity)] at h₄
  rw [← sup_sup_distrib_right] at h₁
  nlinarith [mul_le_mul_of_nonneg_left h₂ (mul_pos pos pos').le, congrArg (R * size δ * ·) h₁]

end IsCoord

section Symmetry

omit [Fintype α]

def ActsRight (e : Embedding G.toBundle G.toBundle) : Prop := ∃ T : Embedding G.toBundle G.toBundle,
  (∀ S, T.sub (G.tensor.left S) = G.tensor.left S) ∧ (∀ S, T.sub (G.tensor.right S) = G.tensor.right (e.sub S)) ∧
    ∀ Y, T.lat (G.tensor.lat Y G.o) = G.tensor.lat Y G.o

theorem ActsRight.coker_eq {e : Embedding G.toBundle G.toBundle} (h : ActsRight e) (Y : G.Lat) (A : Set α → ℝ → G.Sub)
    (y : α → RealFiltration G.Sub) : coker Y (marked A fun a => e.filt (y a)) = coker Y (marked A y) := by
  obtain ⟨T, left, right, lat⟩ := h
  have : T.sub (marked A y) = marked A fun a => e.filt (y a) := by
    simp only [marked, Transfer.sections, Tensor.along, T.sub_iSup, InfHomClass.map_inf, left, right]; rfl
  unfold coker
  rw [← T.val_lat ((marked A y).cut _ _), T.lat_cut, lat, T.lat_o, this]

theorem actsRight_rename (f : ℕ ↪ ℕ) : ActsRight (G.rename f) := by
  refine ⟨G.rename (IndexRelabelling.join IndexRelabelling.even (f.trans IndexRelabelling.odd) fun m n => by simp; omega), ?_, ?_, ?_⟩ <;> intro _
  · rw [G.left_eq, G.rename_rename_sub, IndexRelabelling.even_trans_join]
  · rw [G.right_eq, G.rename_rename_sub, IndexRelabelling.odd_trans_join, G.rename_rename_sub]
  · rw [G.lat_unit, G.rename_rename_lat, IndexRelabelling.even_trans_join]

theorem actsRight_perm [G.Perms] (g : Discrete.LocalPerm) : ActsRight (Ground.Perms.perm (G := G) g) := by
  obtain ⟨w, h₁, h₂⟩ : ∃ w : ℕ ↪ ℕ, IndexRelabelling.even.trans w = IndexRelabelling.odd ∧ IndexRelabelling.odd.trans w = IndexRelabelling.even :=
    ⟨IndexRelabelling.join IndexRelabelling.odd IndexRelabelling.even fun m n => by simp; omega, by simp, by simp⟩
  have left (S) : (G.rename w).sub (G.tensor.left S) = G.tensor.right S := by rw [G.left_eq, G.rename_rename_sub, h₁, G.right_eq]
  have right (S) : (G.rename w).sub (G.tensor.right S) = G.tensor.left S := by rw [G.right_eq, G.rename_rename_sub, h₂, G.left_eq]
  refine ⟨(G.rename w).trans ((Ground.Perms.perm (pushPerm IndexRelabelling.even g)).trans (G.rename w)), fun S => ?_, fun S => ?_, fun Y => ?_⟩
  · simp only [Embedding.trans_sub, left, Ground.Perms.perm_right, right]
  · have := congr($(Ground.Perms.perm_trans_rename (G := G) IndexRelabelling.even g).sub S)
    simp only [Embedding.trans_sub, ← G.left_eq] at this
    simp only [Embedding.trans_sub, right, ← this, left]
  · simp only [Embedding.trans_lat, G.lat_comm h₁ h₂, Ground.Perms.perm_lat, Embedding.lat_o]

end Symmetry

end FontaineMazurTheory.DeRham.Jet
