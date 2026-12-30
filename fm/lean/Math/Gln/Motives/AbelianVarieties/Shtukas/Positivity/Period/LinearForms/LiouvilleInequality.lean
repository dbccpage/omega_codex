import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Frames
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Forms
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Fibre
open scoped ENNReal

variable {W : HeightedPlaceSystem} {I : Index}

theorem windowLaw_apply (x : ℝ) (A : Set W.Place) :
    windowLaw W x A = ∑ q ∈ Galois.window ∅ x, .ofReal (Real.log q / q) * W.above q A := by
  rw [windowLaw, W.withDensity_char (fun q => if q ∈ Galois.window ∅ x then .ofReal (Real.log q / q) else 0),
    tsum_eq_sum (s := Galois.window ∅ x) (by simp +contextual)]
  exact Finset.sum_congr rfl fun q h => by simp [h]

theorem nearly_window {x : I → ℝ} {P : ℕ → W.Place → Prop} (hx : Tendsto x I.𝒰 atTop)
    (h : ∀ᶠ q in atTop, ∀ᵐ ω ∂W.above q, P q ω) : ∀ᶠ ω in I.nearly fun i => windowLaw W (x i),
    ∀ᶠ i in I.𝒰, W.char (ω i) ∈ Galois.window ∅ (x i) ∧ P (W.char (ω i)) (ω i) := by
  obtain ⟨q₀, h⟩ := eventually_atTop.1 h
  refine Index.nearly_of_ae (p := fun i ω => W.char ω ∈ Galois.window ∅ (x i) ∧ P (W.char ω) ω) ?_
  filter_upwards [hx.eventually_ge_atTop q₀] with i hi
  rw [ae_iff, windowLaw_apply]
  refine Finset.sum_eq_zero fun q hq => mul_eq_zero_of_right _ (ae_iff.1 ?_)
  filter_upwards [h q (by exact_mod_cast hi.trans (Galois.mem_window.1 hq).2.2.1), W.ae_above q] with ω a b
  rw [b]; exact ⟨hq, a⟩

theorem large_of_size {x : I → ℝ} {a : ℝ} (h : I.HasSize x a) (p : 0 < a) : Shtuka.Large x := fun k =>
  ((I.hasSize_U.pow₀ k).lt h p).mono fun _ => le_of_lt

theorem size_window {x : I → ℝ} {a : ℝ} {q : I → ℕ} (h : I.HasSize x a)
    (w : ∀ᶠ i in I.𝒰, q i ∈ Galois.window ∅ (x i)) : I.HasSize (fun i => q i) a :=
  h.squeeze (w.mono fun _ w => (Galois.mem_window.1 w).2.2.1) <| (h.sizeLE.const_mul (Real.exp (1 / 2))).of_le <|
    w.mono fun _ w => by simpa using (Galois.mem_window.1 w).2.2.2

variable [HeightAverageLaws]

theorem window_same [Chebotarev] {x Δ : I → ℝ} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Place → W.Flag (Ω i)} {P : W.Place → Prop} (hx : Shtuka.Large x) (hΔ : ∀ i, 0 ≤ Δ i)
    (h : ∀ q : I → ℕ, (∀ᶠ i in I.𝒰, q i ∈ Galois.window ∅ (x i)) → ∀ᶠ ω in I.nearly fun i => W.above (q i),
      (∀ᶠ i in I.𝒰, P (ω i)) → (W.fibre I ω (Δ * I.U)).Same (fun i => y i (ω i)) fun i => z i (ω i)) :
    ∀ᶠ ω in I.nearly fun i => windowLaw W (x i), (∀ᶠ i in I.𝒰, P (ω i)) →
      (W.fibre I ω Δ).Same (fun i => y i (ω i)) fun i => z i (ω i) := by
  let Q (ε : ℝ) (i : I) (ω : W.Place) := P ω →
    dist ((W.red ω (Δ i)).flag (y i ω)) ((W.red ω (Δ i)).flag (z i ω)) ≤ ε * √(I.U i)
  have key : ∀ᶠ ω in I.nearly fun i => windowLaw W (x i), ∀ ε > 0, ∀ᶠ i in I.𝒰, Q ε i (ω i) := by
    refine Index.nearly_forall_gt (fun ε ε' ω _ le k => k.mono fun i k p => (k p).trans (by gcongr)) fun ε hε => ?_
    refine Index.nearly_mixture (p := Q ε) (ν := fun _ q => W.above q) (s := fun i => Galois.window ∅ (x i))
      (w := fun _ q => .ofReal (Real.log q / q)) (C := .ofReal 1) ENNReal.ofReal_ne_top ?_
      (.of_forall fun i A => (windowLaw_apply _ A).le) fun q hq => ?_
    · have := hx.tendsto_window (S := fun _ => ∅) ⟨0, .of_forall fun _ => by simp [Galois.logSum]⟩
      filter_upwards [this.eventually_le_const (show (1 / 2 : ℝ) < 1 by norm_num)] with i hi
      rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => by positivity]
      exact ENNReal.ofReal_le_ofReal hi
    · filter_upwards [h q hq] with ω h
      rcases I.𝒰.em fun i => P (ω i) with p | p
      · refine (HeightedPlaceSystem.sameAt_of_same (Δ' := Δ) (h p) (fun c hc => ?_) ε hε).mono fun _ k _ => k
        filter_upwards [I.tendsto.eventually_ge_atTop c⁻¹] with i hi
        have := (inv_le_iff_one_le_mul₀' hc).1 hi
        have := hΔ i
        simp only [Pi.mul_apply]; nlinarith
      · exact p.mono fun _ a b => (a b).elim
  filter_upwards [key] with ω k p
  exact HeightedPlaceSystem.SameAt.same fun ε hε => p.mp (k ε hε)

omit [HeightAverageLaws] in
theorem windowLaw_le {x : ℝ} (hx : 1 ≤ x) : windowLaw W x ≤ ENNReal.ofReal (2 / √x) • volume := by
  rw [← withDensity_const]
  refine withDensity_mono (.of_forall fun ω => ?_)
  dsimp only
  split_ifs with h
  · have le := (Galois.mem_window.1 h).2.2.1
    have p : (0 : ℝ) < W.char ω := by linarith
    have := Real.log_le_self (Real.sqrt_nonneg (W.char ω))
    rw [Real.log_sqrt p.le] at this
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ 2 * √(W.char ω) / (W.char ω : ℝ) := by gcongr; linarith
      _ = 2 / √(W.char ω) := by rw [mul_div_assoc, Real.sqrt_div_self', mul_one_div]
      _ ≤ _ := by gcongr
  · exact bot_le

variable [StateTheory] [ElementFunctorNoiseTheory] {Y X₁ X₂ : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (X₁ i)]
  [∀ i, AddCommGroup (X₂ i)] {T : ∀ i, W.Flag (Y i)} {B : ∀ i, W.Flag (X₂ i)} {φ : W.Fibre I}

def OnKer (φ : W.Fibre I) (T : ∀ i, W.Flag (Y i)) (f : ∀ i, Y i →+ X₁ i) (g : ∀ i, Y i →+ X₂ i)
  (B : ∀ i, W.Flag (X₂ i)) : Prop := ∀ y ∈ φ.N T, φ.hom f y = 0 → φ.hom g y ∈ φ.N B

def joint (f : ∀ i, Y i →+ X₁ i) (g : ∀ i, Y i →+ X₂ i) (i : I) : Y i × X₂ i →+ X₁ i × X₂ i :=
  ((f i).comp (.fst _ _)).prod ((g i).coprod (.id _))

omit [HeightAverageLaws] [StateTheory] in
theorem pair_eq_zero {z : φ.E fun i => X₁ i × X₂ i} :
    z = 0 ↔ φ.hom (fun i => .fst (X₁ i) (X₂ i)) z = 0 ∧ φ.hom (fun i => .snd (X₁ i) (X₂ i)) z = 0 := by
  refine ⟨by rintro rfl; simp, fun ⟨a, b⟩ => ?_⟩
  have := hom_coprod (fun i => .inl (X₁ i) (X₂ i)) (fun i => .inr (X₁ i) (X₂ i)) z
  simpa [a, b] using this

omit [HeightAverageLaws] in
theorem onKer_iff (hT : φ.State T) (hB : φ.State B) (f : ∀ i, Y i →+ X₁ i) (g : ∀ i, Y i →+ X₂ i) : OnKer φ T f g B ↔
    φ.rk T (fun i => .id (Y i)) - φ.rk T f ≤ φ.rk (fun i => W.oplus (T i) (B i)) (fun i => .id (Y i × X₂ i)) -
      φ.rk (fun i => W.oplus (T i) (B i)) (joint f g) := by
  have h := hT.oplus hB
  have d := hT.def_N.inf_ker f
  have d' := h.def_N.inf_ker (joint f g)
  have mem (z : φ.E fun i => Y i × X₂ i) : φ.hom (joint f g) z = 0 ↔ φ.hom f (φ.hom (fun i => .fst (Y i) (X₂ i)) z) = 0 ∧
      φ.hom g (φ.hom (fun i => .fst (Y i) (X₂ i)) z) + φ.hom (fun i => .snd (Y i) (X₂ i)) z = 0 := by
    rw [pair_eq_zero]
    simp [hom_hom, joint, hom_coprod]
  have e : (φ.N (fun i => W.oplus (T i) (B i)) ⊓ (φ.hom (joint f g)).ker).map (φ.hom fun i => .fst (Y i) (X₂ i)) =
      φ.N T ⊓ (φ.hom f).ker ⊓ (φ.N B).comap (φ.hom g) := by
    ext y
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, mem, hT.mem_oplus hB, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨z, ⟨⟨a, b⟩, c, e⟩, rfl⟩
      exact ⟨⟨a, c⟩, eq_neg_of_add_eq_zero_left e ▸ neg_mem b⟩
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨both y (-φ.hom g y), by simp [a, b, c]⟩
  have e₁ := (d'.dim_map_eq_iff fun i => .fst (Y i) (X₂ i)).2 fun z hz a =>
    pair_eq_zero.2 ⟨a, by simpa [a] using ((mem z).1 hz.2).2⟩
  have e₂ := h.def_N.dim_map (joint f g)
  have e₃ := hT.def_N.dim_map f
  rw [h.dim_map_N, h.dim_N] at e₂
  rw [hT.dim_map_N, hT.dim_N] at e₃
  rw [e] at e₁
  constructor
  · intro k
    rw [inf_of_le_left (a := φ.N T ⊓ (φ.hom f).ker) (b := (φ.N B).comap (φ.hom g)) fun y hy => k y hy.1 hy.2] at e₁
    linarith
  · intro k y a b
    exact ((HasDim.Def.eq_of_dim_le (d.inf_comap hB.def_N g) d inf_le_left (by linarith)).ge ⟨a, b⟩).2

theorem onKer_generic [∀ i, Finite (Y i)] [∀ i, Finite (X₂ i)] {κ : Type*} {x Δ H : I → ℝ} {s : I → Finset κ}
    {r : I → W.Place → κ} {A : Set W.Place} {c : ℝ} {f : ∀ i, Y i →+ X₁ i} {g : ∀ i, κ → Y i →+ X₂ i}
    (hT : (W.generic I).State T) (hB : (W.generic I).State B) (lT : W.Light T H) (lB : W.Light B H)
    (hr : ∀ i ω, r i ω ∈ s i) (load : ∀ᶠ i in I.𝒰, 1 ≤ x i ∧ 0 < H i ∧ H i * (s i).card * (2 / √(x i)) ≤ Δ i)
    (hc : 0 < c) (hA : ∀ᶠ i in I.𝒰, c ≤ (windowLaw W (x i)).real A)
    (h : ∀ᶠ ω in I.nearly fun i => windowLaw W (x i), (∀ᶠ i in I.𝒰, ω i ∈ A) →
      OnKer (W.fibre I ω Δ) T f (fun i => g i (r i (ω i))) B) :
    ∃ ω : I → W.Place, (∀ᶠ i in I.𝒰, ω i ∈ A) ∧ OnKer (W.generic I) T f (fun i => g i (r i (ω i))) B := by
  obtain ⟨E, hE, h⟩ := Index.eventually_nearly.1 h
  have ne : Nonempty W.Place := by
    by_contra k
    obtain ⟨i, hi⟩ := hA.exists
    rw [not_nonempty_iff] at k
    simp [Set.eq_empty_of_isEmpty A] at hi
    linarith
  let C (i : I) (k : κ) := {ω | ω ∈ A ∧ ω ∉ E i ∧ r i ω = k}
  choose k _ hk using fun i => (s i).exists_max_image (fun k => windowLaw W (x i) (C i k)) ⟨_, hr i ne.some⟩
  let μ (i : I) := ((s i).card : ℝ≥0∞) • windowLaw W (x i)
  have big : ∀ᶠ i in I.𝒰, ENNReal.ofReal (c / 2) ≤ μ i (C i (k i)) := by
    filter_upwards [hA, Index.tendsto_ennreal_zero.1 hE (c / 2) (by positivity)] with i a b
    have sub : A ⊆ E i ∪ ⋃ k ∈ s i, C i k := fun ω hω =>
      or_iff_not_imp_left.2 fun e => Set.mem_iUnion₂.2 ⟨_, hr i ω, hω, e, rfl⟩
    have := (ENNReal.ofReal_le_of_le_toReal a).trans <| (measure_mono sub).trans <| (measure_union_le _ _).trans <|
      add_le_add b <| (measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ (hk i))
    nth_rw 1 [← add_halves c] at this
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top] at this
    simpa [μ] using this
  have L : W.Load μ Δ H := load.mono fun i ⟨a, b, le⟩ => ⟨b, Measure.le_iff'.2 fun D => by
    have := Measure.le_iff'.1 (windowLaw_le (W := W) a) D
    simp only [μ, Measure.smul_apply, smul_eq_mul] at this ⊢
    grw [this, ← ENNReal.ofReal_le_ofReal le]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul b.le]
    simp [mul_assoc]⟩
  obtain ⟨ω, e, m⟩ := Index.exists_mem_of_nearly (ENNReal.ofReal_pos.2 (half_pos hc)) big
    (L.rk (hT.oplus hB) (lT.oplus lB) (joint f fun i => g i (k i)))
  have F := W.generic_finer (W.fibre I ω Δ)
  have eq (φ : W.Fibre I) : φ.hom (fun i => g i (r i (ω i))) = φ.hom fun i => g i (k i) :=
    hom_congr (m.mono fun i m => by rw [m.2.2])
  have h := h ω (m.mono fun _ m => m.2.1) (m.mono fun _ m => m.1)
  refine ⟨ω, m.mono fun _ m => m.1, ?_⟩
  rw [OnKer, eq, ← OnKer] at h ⊢
  rw [onKer_iff (F.state hT) (F.state hB), e, F.rk_id hT, F.rk_id (hT.oplus hB)] at h
  rw [onKer_iff hT hB]
  linarith [F.rk_le hT f]

end ShtukaTheory.Positive.Forms
