import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.CauchyLimits
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.SectionRing

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [MulAction Γ H]
  [LeafAction P Γ] {ν μ : Line P Γ H} {w : ℝ} {η : ℝ≥0} {φ : H → σ → P → Cl} {γ : Γ} {g : H} {C : Set H} {R R' : ℕ}

namespace Line

variable (μ w) in
@[simps!] def move (γ : Γ) : (σ → P → Cl) →+ σ → P → Cl :=
  .mk' (fun f i z => μ.factor γ z ^ expo w i * f i (γ⁻¹ • z)) fun _ _ => by ext; simp [mul_add]

@[simp] theorem move_one (f : σ → P → Cl) : μ.move w 1 f = f := by ext; simp

theorem move_mul (γ δ : Γ) (f : σ → P → Cl) : μ.move w (γ * δ) f = μ.move w γ (μ.move w δ f) := by ext; simp [μ.factor_mul, mul_pow, mul_smul, mul_assoc]

theorem factor_le {x : Cl} {z n} (h : ‖x‖₊ ≤ (η * μ.ω (γ⁻¹ • g) (γ⁻¹ • z)) ^ n) : ‖μ.factor γ z ^ n * x‖₊ ≤ (η * μ.ω g z) ^ (n : ℕ) := by
  grw [nnnorm_mul, nnnorm_pow, h, ← mul_pow, mul_left_comm, μ.keeps]

theorem move_mem {d : P → ℝ≥0} {f} (r : MapsTo (γ⁻¹ • ·) (region P R) (region P R')) (h : f ∈ bounded σ w R' fun z => d z * μ.ω (γ⁻¹ • g) z) :
    μ.move w γ f ∈ bounded σ w R fun z => d (γ⁻¹ • z) * μ.ω g z := (mem_bounded.1 h).mono fun _ h _ m => factor_le (h _ (r m))

variable (σ μ w) in
theorem schwarz (R) (c : IsCompact C) (p : 0 < η) : ∃ t, ∀ g ∈ C, ∀ f ∈ bounded σ w R (μ.ω g), (∀ i, IsFn ⊥ (f i)) →
    (∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size t i) → f ∈ bounded σ w R (η • μ.ω g) := by
  obtain ⟨𝕜, h⟩ := (μ.isNef (σ := σ) w).schwarz.exists
  obtain ⟨t, h⟩ := h R C c
  obtain ⟨u, l⟩ := (IsCount.expo (σ := σ) w).size_le_pow p
  refine ⟨u - t, fun g m f b fn s => mem_bounded.2 ?_⟩
  filter_upwards [h, l, mem_bounded.1 b, s] with i h l b s z r
  grw [h g m 1 _ (f i) ⟨(fn i).mono bot_le, by simpa only [one_mul] using! b⟩ s z r, ← size_add, sub_add_cancel, l]; exact (mul_pow ..).ge

end Line

namespace IsSect

variable {f : σ → H → P → Cl}

theorem mem (h : IsSect 0 μ w f) (R g) : (f · g) ∈ bounded σ w R (μ.ω g) := by simpa [mem_bounded] using h.le R g

theorem sub_move (h : IsSect 0 μ w f) (p : 0 < η) (γ : Γ) (R g) : (f · g) - μ.move w γ (f · (γ⁻¹ • g)) ∈ bounded σ w R (η • μ.ω g) := by
  obtain ⟨t, k⟩ := μ.schwarz σ w R (isCompact_singleton (x := g)) p
  have a := LeafAction.isFn (P := P) γ⁻¹
  obtain ⟨R', r⟩ := a.exists_mapsTo R
  exact k g rfl _ (sub_mem (h.mem R g) (by simpa using μ.move_mem (d := 1) (g := g) r (by simpa using h.mem R' _)))
    (fun i => (h.isFn i g).sub (((μ.unit γ).1.pow _).mul ((h.isFn i _).comp a))) (by simpa using h.smul γ g R t)

protected theorem fine (h : IsSect 0 μ w f) (p : 0 < η) (R) : ∀ᶠ Z in fine H, ∀ g ∈ Z, ∀ x ∈ Z, (f · g) - (f · x) ∈ bounded σ w R (η • μ.ω g) :=
  Bundles.fine_of_compact fun C c => by
    obtain ⟨t, k⟩ := μ.schwarz σ w R c p
    filter_upwards [h.step R t, (μ.step R).fine] with Z a e s g m x n
    exact k g (s m) _ (sub_mem (h.mem R g) (bounded_mono le_rfl (fun z r => (congrFun (e x n g m) ⟨z, r⟩).le) (h.mem R x)))
      (fun i => (h.isFn i g).sub (h.isFn i x)) (a g m x n)

end IsSect

theorem Line.Unit.orbit {A} (h : ν.Unit σ μ A) : ν.Unit σ μ {x | ∃ γ : Γ, γ • x ∈ A} := fun w o => (h w o).imp fun f ⟨h, s⟩ => ⟨h, by
  rintro ⟨g, z⟩ ⟨γ, m⟩
  obtain ⟨R, r⟩ := exists_region z
  obtain e | p := eq_zero_or_pos (μ.ω g z)
  · exact ((h.le R g).and (scaledExponent_pos o)).mono fun i l => (l.1 z r).antisymm (by simp [e, l.2.ne'])
  let b := ν.ω (γ • g) (γ • z)
  obtain ⟨t, l⟩ := (IsCount.expo (σ := σ) w).size_le_pow (c := μ.ω g z / (b + 1)) (by positivity)
  have x := μ.keeps γ⁻¹ g z; have y := ν.keeps γ⁻¹ g z
  change ∀ᶠ _ in _, _
  filter_upwards [s m, h.smul γ⁻¹ g R t, l, scaledExponent_pos o] with i (e : ‖f i (γ • g) (γ • z)‖₊ * b ^ _ = μ.ω (γ • g) (γ • z) ^ _) k l n
  replace k := (k z r).trans l
  simp only [inv_inv] at x y k
  have v : ‖μ.factor γ⁻¹ z ^ expo w i * f i (γ • g) (γ • z)‖₊ * b ^ expo w i = μ.ω g z ^ expo w i := by
    rw [nnnorm_mul, mul_assoc, e, nnnorm_pow, ← mul_pow, x]
  have lt : (μ.ω g z / (b + 1)) ^ expo w i * b ^ expo w i < μ.ω g z ^ expo w i := by rw [← mul_pow]; gcongr; field_simp; simp
  replace lt := k.trans_lt (lt_of_mul_lt_mul_right' (lt.trans_eq v.symm))
  have := IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm lt.ne
  rw [sub_add_cancel, max_eq_right lt.le] at this
  rw [← v, ← this, ← y]; simp [b]; ring⟩

variable [IsLamination P Γ H]

theorem Line.exists_series (o : 0 < w) (t : IsTimes fun i g => φ g i) (c : IsCompact C) (supp : ∀ g ∉ C, φ g = 0) {d : P → ℝ≥0} (one : ∀ z, d z ≤ 1)
    (decay : ∀ η > 0, ∀ᶠ R in atTop, ∀ z ∉ region P R, d z ≤ η) (le : ∀ R g, φ g ∈ bounded σ w R fun z => d z * μ.ω g z) :
    ∃ f : σ → H → P → Cl, IsSect 0 μ w f ∧
      ∀ R g, ∀ η > (0 : ℝ≥0), ∀ᶠ F : Finset Γ in atTop, (f · g) - ∑ γ ∈ F, μ.move w γ (φ (γ⁻¹ • g)) ∈ bounded σ w R (η • μ.ω g) := by
  classical
  lamination_instances P Γ H
  choose r maps using fun γ : Γ => (LeafAction.isFn (P := P) γ⁻¹).exists_mapsTo
  have term (γ R g) := μ.move_mem (g := g) (maps γ R) (le _ _)
  have times (F : Finset Γ) : IsTimes fun i g => (∑ γ ∈ F, μ.move w γ (φ (γ⁻¹ • g))) i := by
    convert IsTimes.sum (s := F) fun γ _ => (IsTimes.of_pow (μ.unit γ).1 w).mul
      (t.comp (continuous_const_smul γ⁻¹) (continuous_const_smul γ⁻¹).measurable (LeafAction.isFn γ⁻¹)) using 1
    ext; simp
  obtain ⟨f, t, b, conv⟩ := exists_limit (l := atTop) (φ := fun (F : Finset Γ) g => ∑ γ ∈ F, μ.move w γ (φ (γ⁻¹ • g))) o μ.isWeight_ω
    (fun F g i => (times F).isFn i g)
    (fun R g => .of_forall fun _ => sum_mem fun γ _ => bounded_mono le_rfl (fun _ _ => mul_le_of_le_one_left' (one _)) (term γ R g))
    (times · |>.step) fun D k R η p => by
      obtain ⟨R', l⟩ := (decay η p).exists
      filter_upwards [eventually_ge_atTop (IsLamination.proper (P := P) (Γ := Γ) (R ⊔ R') (c.union k)).toFinset] with F s g m
      filter_upwards [eventually_ge_atTop F] with F' u
      rw [← Finset.sum_sdiff_eq_sub u]
      refine sum_mem fun γ n => ?_
      by_cases e : γ⁻¹ • g ∈ C; swap; simp [supp _ e]
      refine bounded_mono le_rfl (fun z r => mul_le_mul' (l _ fun x => (Finset.mem_sdiff.1 n).2 (s ?_)) le_rfl) (term γ R g)
      exact (Finite.mem_toFinset _).2 ⟨⟨_, .inl e, .inr (by simpa)⟩, _, region_mono le_sup_right x, by simpa using region_mono (le_max_left R R') r⟩
  refine ⟨_, ⟨t, by simpa [mem_bounded] using b, fun γ g R t => ?_⟩, conv⟩
  obtain ⟨η, p, s⟩ := exists_small (μ.isWeight_ω (σ := σ)) o (isCompact_singleton (x := g)) R t
  obtain ⟨F, x, y⟩ := (((Equiv.mulLeft γ).finsetCongr.toOrderIso (fun _ _ => by simp) fun _ _ => Finset.map_subset_map.2).tendsto_atTop.eventually
    (conv R g η p) |>.and (conv (r γ R) (γ⁻¹ • g) η p)).exists
  change _ - ∑ δ ∈ F.map (mulLeftEmbedding γ), _ ∈ _ at x
  simp only [Finset.sum_map, mulLeftEmbedding_apply, move_mul, mul_inv_rev, mul_smul] at x
  simpa using s g rfl _ (sub_mem x (μ.move_mem (d := fun _ => η) (maps γ R) y))

end SteinbergRankThree.Picard
