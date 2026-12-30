import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.CoverAveragesLimit
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Means
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology
open Classical
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m) {Ω Ω' : I → Type}
  [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]

def mass (i : I) : ℝ := ∫ v, m.V.raw m.V.frame (S.x i) v

def lev (i : I) : Subgroup GalQ := (m.V.level (S.n i + (m.V.expo + 1))).H.toSubgroup

section
variable (C : ∀ i, ℝ → S.X.Γ → W.Flag (Ω i))

def cutoff (i : I) (u : ℝ) (θ : S.X.Γ) : W.Flag (Ω i) := if θ.2 ∈ m.V.frame then C i u θ else 0

def scaled (i : I) (u : ℝ) (θ : S.X.Γ) : W.Flag (Ω i) := if θ.2 ∈ m.V.frame then (((mass S i)⁻¹ : ℝ) • C i u θ) else 0

def FrameAverageFlag (x' s : I → ℝ) (a b : I → S.X.Γ) (i : I) : W.Flag (Ω i) :=
  S.X.mean (x' i) (s i) fun u θ => scaled S C i u (a i * θ * b i)

def placed (x' : I → ℝ) (a b : I → S.X.Γ) (i : I) (ω : W.Place) : W.Flag (Ω i) :=
  cutoff S C i (W.char ω / x' i) (a i * S.X.lab ω * b i)

structure Family : Prop where
  simple (i u) : S.X.Simple (lev S i) (cutoff S C i u)
  tame (u : I → ℝ) (z : I → S.X.Γ) : I.Tame fun i => C i (u i) (z i)

omit [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
theorem scaled_eq (i u θ) : scaled S C i u θ = (((mass S i)⁻¹ : ℝ) • cutoff S C i u θ) := by
  unfold scaled cutoff; split_ifs <;> simp

end

def wt (A : I → Set GalQ) (x' : I → ℝ) (i : I) : ColourProbabilityWeights S.X :=
  let w := m.V.weight (A i) (x' i)
  if h : S.X.Step fun ω => w.d (W.pri ω) then
    ⟨S.cover.toMeans, _, fun _ => w.nonneg _, h, (W.integral_comp_pri_of_measurable w.simple.loc.measurable).trans w.total⟩
  else (ColourProbabilityWeights.nonempty S.cover.toMeans).some

structure Supp (A : I → Set GalQ) (x' s : I → ℝ) (a b : I → S.X.Γ) : Prop extends S.Fit x' s a b where
  eq : ∀ᶠ i in I.𝒰, {σ | (a i).2 * σ * (b i).2 ∈ m.V.frame} = A i

theorem stable_frame (m : Motive) : m.V.Stable (m.V.expo + 1) m.V.frame := m.V.stable_iUnion _ _

theorem compatible_one₂ {s : I → ℝ} (hs : ∀ i, 0 < s i) : S.Fit (fun i => S.x i) s 1 1 :=
  have o : S.Over 1 := .of_forall fun _ => ⟨one_mem _, one_mem _⟩
  ⟨⟨_, Nat.cast_pos.2 (by have := S.twelve_le; omega), S.size_x⟩, hs, o, o⟩

theorem supp_one {s : I → ℝ} (hs : ∀ i, 0 < s i) : Supp S (fun _ => m.V.frame) (fun i => S.x i) s 1 1 :=
  ⟨compatible_one₂ S hs, .of_forall (by simp)⟩

theorem window_eq {x : ℝ} (h : S.X.q₀ ≤ x) : Galois.window m.V.S x = Galois.window ∅ x := by
  ext q
  simp only [Galois.mem_window, S.F.ramified]
  exact ⟨fun a => ⟨a.1, by simp, a.2.2⟩, fun a => ⟨a.1, fun k => (S.X.lt q k).not_ge (Nat.cast_le.1 (h.trans a.2.2.1)), a.2.2⟩⟩

theorem window_large {x : ℝ} (h : S.X.q₀ ≤ x) : ∀ q ∈ Galois.window ∅ x, q.Prime ∧ S.X.q₀ ≤ q := fun _ k =>
  have k := Galois.mem_window.1 k
  ⟨k.1, Nat.cast_le.1 (h.trans k.2.2.1)⟩

theorem simple_galois {α : Type*} (n : ℕ) (f : GalQ → α) (h : ∀ σ, ∀ τ ∈ m.V.ker n, f (σ * τ) = f σ) (fin : (Set.range f).Finite) :
    S.X.Simple (m.V.level n).H.toSubgroup fun θ => f θ.2 :=
  ⟨inferInstance, (m.V.level n).H.isOpen, fun v σ a => (m.V.level n).unram v σ (by rwa [GalRep.level_S, S.F.ramified]),
    fun _ σ τ k => h σ τ (m.V.ker_of_level k), fin.subset (Set.range_comp_subset_range _ f), fun σ a => .const (f σ = a)⟩

theorem stable_iff {n : ℕ} {A : Set GalQ} (s : m.V.Stable n A) (σ : GalQ) {τ : GalQ} (k : τ ∈ m.V.ker n) : σ * τ ∈ A ↔ σ ∈ A :=
  ⟨fun h => by simpa using s.right _ h _ (inv_mem k), fun h => s.right _ h _ k⟩

variable {S} {C C' : ∀ i, ℝ → S.X.Γ → W.Flag (Ω i)} {A : I → Set GalQ} {x' s : I → ℝ} {a b : I → S.X.Γ}

theorem support_frame_of_fit (h : S.Fit x' s a b) : Supp S (fun i => {σ | (a i).2 * σ * (b i).2 ∈ m.V.frame}) x' s a b :=
  ⟨h, .of_forall fun _ => rfl⟩

theorem Family.tame_cutoff [HeightAverageLaws] (h : Family S C) (u : I → ℝ) (z : I → S.X.Γ) : I.Tame fun i => cutoff S C i (u i) (z i) := by
  convert (h.tame u z).dil (t := fun i => if (z i).2 ∈ m.V.frame then 1 else 0) (B := 1)
    (.of_forall fun i => by split_ifs <;> simp) with i
  unfold cutoff; split_ifs <;> simp [GaussianFoundations.Flag.one_smul]

theorem Family.visible (h : Family S C) (x' a b i) : S.X.Visible (placed S C x' a b i) :=
  ⟨_, _, fun q => (h.simple i (q / x' i)).translate (a i) (b i), fun _ => rfl⟩

theorem Family.marking [HeightAverageLaws] (h : Family S C) (w : I → ColourProbabilityWeights S.X) (x' a b) : Marking w (placed S C x' a b) :=
  ⟨.of_forall (h.visible x' a b), fun _ _ => h.tame_cutoff _ _⟩

namespace Supp
variable (h : Supp S A x' s a b)
include h

theorem large : Shtuka.Large x' := fun k =>
  let ⟨_, p, z⟩ := h.size
  (z.gt_of_sizeLE (Index.Poly.unit.pow k).negligible p).mono fun _ l => (le_abs_self _).trans l.le

theorem frames : Shtuka.Frames (fun _ : I => m.V) A :=
  ((m.small I).frames.translate (h.left.mono fun _ => And.right) (h.right.mono fun _ => And.right)).congr h.eq

variable [Chebotarev]

theorem ratio : Tendsto (fun i => (∫ v, m.V.raw (A i) (x' i) v) / mass S i) I.𝒰 (𝓝 1) := by
  obtain ⟨c, p, e⟩ := (m.small I).frames.exists_haar (m.small I)
  rw [← div_self (half_pos p).ne']
  refine (h.frames.tendsto_integral_raw (m.small I) h.large ?_).div ((m.small I).frames.tendsto_integral_raw (m.small I) (supp_one S h.pos).large e)
    (half_pos p).ne'
  filter_upwards [e, h.eq] with i e k
  rw [← e, ← k]
  exact congrArg ENNReal.toReal ((measure_preimage_mul haar (a i).2 ((· * (b i).2) ⁻¹' m.V.frame)).trans
    (measure_preimage_mul_right haar _ _))

theorem weight_prime_eq_ite : ∀ᶠ i in I.𝒰, ∀ ω, (m.V.weight (A i) (x' i)).d (W.pri ω) =
    if W.char ω ∈ Galois.window ∅ (x' i) ∧ (a i * S.X.lab ω * b i).2 ∈ m.V.frame then
      Real.log (W.char ω) / W.char ω / ∫ v, m.V.raw (A i) (x' i) v else 0 := by
  obtain ⟨n, st⟩ := h.frames.stable
  filter_upwards [h.frames.weight_d (m.small I) h.large, h.large.ge S.X.q₀, h.eq, st] with i d l e st ω
  rw [d, GalRep.raw, ite_div, zero_div, W.underlyingPrime_p_eq_char, ← window_eq S l]
  refine if_congr (and_congr_right fun k => ?_) rfl rfl
  have k := Galois.mem_window.1 k
  exact (st.place k.1 k.2.1).trans (by rw [← e]; rfl)

theorem weight_d_eq_d_prime : ∀ᶠ i in I.𝒰, ∀ ω, (wt S A x' i).d ω = (m.V.weight (A i) (x' i)).d (W.pri ω) := by
  filter_upwards [h.weight_prime_eq_ite, h.large.ge S.X.q₀] with i e l ω
  have : S.X.Step fun ω => (m.V.weight (A i) (x' i)).d (W.pri ω) := by
    refine Colours.Visible.step ?_ _ (window_large S l) fun ω k => by simp [e, k]
    have := (simple_galois S _ (· ∈ m.V.frame) (fun σ _ k => propext (stable_iff (stable_frame m) σ k)) (Set.toFinite _)).translate
      (a i) (b i)
    exact ⟨_, _, fun q : ℕ => this.comp fun P => if q ∈ Galois.window ∅ (x' i) ∧ P then
      Real.log q / q / ∫ v, m.V.raw (A i) (x' i) v else 0, e⟩
  simp only [wt, dif_pos this]

theorem d_eq : ∀ᶠ i in I.𝒰, ∀ ω, (wt S A x' i).d ω =
    if W.char ω ∈ Galois.window ∅ (x' i) ∧ (a i * S.X.lab ω * b i).2 ∈ m.V.frame then
      Real.log (W.char ω) / W.char ω / ∫ v, m.V.raw (A i) (x' i) v else 0 :=
  (h.weight_d_eq_d_prime.and h.weight_prime_eq_ite).mono fun _ e ω => (e.1 ω).trans (e.2 ω)

omit [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
theorem frameAverageFlag_eq_avg (C : ∀ i, ℝ → S.X.Γ → W.Flag (Ω i)) : ∀ᶠ i in I.𝒰, ∀ s : I → ℝ, 0 < s i → FrameAverageFlag S C x' s a b i =
    (wt S A x' i).avg (s i) fun ω => (((∫ v, m.V.raw (A i) (x' i) v) / mass S i : ℝ) • placed S C x' a b i ω) := by
  filter_upwards [h.d_eq, h.frames.integral_pos (m.small I) h.large,
    (m.small I).frames.integral_pos (m.small I) (supp_one S h.pos).large] with i e p (q : 0 < mass S i) s hs
  refine congrArg (fun f => ((_ : ℝ) • S.X.hn f)) (funext fun ω => ?_)
  simp only [e, placed, cutoff, scaled]
  by_cases k : W.char ω ∈ Galois.window ∅ (x' i)
  · by_cases f : (a i * S.X.lab ω * b i).2 ∈ m.V.frame
    · simp only [k, f, and_self, if_true]
      rw [GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity), GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity)]
      congr 1
      field_simp
    · simp only [f, if_false]; simp
  · simp [k]

theorem nearly_le : (I.nearly fun i => (wt S A x' i).law) ≤ I.nearly fun i => windowLaw W (x' i) := by
  obtain ⟨c, p, l⟩ := h.frames.le_integral (m.small I) h.large
  refine Index.nearly_mono_smul (C := .ofReal c⁻¹) ENNReal.ofReal_ne_top ?_
  filter_upwards [h.d_eq, l] with i e l
  rw [windowLaw, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (.of_forall fun ω => ?_)
  simp only [e, Pi.smul_apply, smul_eq_mul]
  split
  next k =>
    rw [if_pos k.1, ← ENNReal.ofReal_mul (inv_pos.2 p).le, inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) p l.1)
  simp

theorem nearly : ∀ᶠ ω in I.nearly fun i => (wt S A x' i).law, S.Over (fun i => S.X.lab (ω i)) ∧
    ∀ᶠ i in I.𝒰, W.char (ω i) ∈ Galois.window ∅ (x' i) ∧ (a i * S.X.lab (ω i) * b i).2 ∈ m.V.frame := by
  obtain ⟨q, sees⟩ := eventually_atTop.1 S.F.sees.2
  have : ∀ᵐ ω, q ≤ W.char ω → (S.X.g ω ∈ S.F.H ↔ W.frob ω ∈ m.V.G) := by
    rw [W.volume_eq_sum_above, Measure.ae_sum_iff]
    intro p
    filter_upwards [W.ae_above p, eventually_imp_distrib_left.2 (sees p)] with ω e k using e ▸ k
  filter_upwards [Index.nearly_of_ae (I := I) (μ := fun i => (wt S A x' i).law) (.of_forall fun i => (wt S A x' i).ae_ne_zero.and
    ((withDensity_absolutelyContinuous _ _).ae_le this))] with ω k
  have w : ∀ᶠ i in I.𝒰, W.char (ω i) ∈ Galois.window ∅ (x' i) ∧ (a i * S.X.lab (ω i) * b i).2 ∈ m.V.frame :=
    (k.and h.d_eq).mono fun i k => by_contra fun n => k.1.1 ((k.2 _).trans (if_neg n))
  refine ⟨?_, w⟩
  filter_upwards [k, w, h.left, h.right, h.large.ge q] with i k w l r le
  have g : W.frob (ω i) ∈ m.V.G := (mul_mem_cancel_left l.2).1 ((mul_mem_cancel_right r.2).1 ((stable_frame m).sub _ w.2))
  exact ⟨(k.2 (Nat.cast_le.1 (le.trans (Galois.mem_window.1 w.1).2.2.1))).2 g, g⟩

theorem depth {Δ : I → ℝ} (le : ∀ᶠ i in I.𝒰, s i * I.U i ^ 3 / x' i ≤ Δ i) :
    ∀ᶠ i in I.𝒰, 0 < s i ∧ ∀ ω, s i * (wt S A x' i).d ω * I.U i ≤ Δ i := by
  obtain ⟨B, p, w⟩ := h.frames.weight_le (m.small I) h.large
  obtain ⟨c, hc, z⟩ := h.size
  filter_upwards [le, w, h.weight_d_eq_d_prime, z.pos, z.eventually_lt (lt_add_one c), I.eventually_ge (B * (c + 2))] with i le w e x l u
  refine ⟨h.pos i, fun ω => le_trans ?_ le⟩
  have l := (Real.log_lt_iff_lt_exp x).2 l
  have := h.pos i
  have := I.one_le i
  calc _ ≤ s i * (I.U i ^ 2 / x' i) * I.U i := by
        gcongr
        rw [e]
        refine (w _).trans ?_
        rw [← mul_div_assoc]
        gcongr
        nlinarith
    _ = _ := by ring

variable [HeightAverageLaws]

theorem same (c : Family S C) :
    (W.generic I).Same (fun i => (wt S A x' i).avg (s i) (placed S C x' a b i)) (FrameAverageFlag S C x' s a b) := by
  have k := c.marking (wt S A x') x' a b
  refine (marking_same_avg k ⟨k.marks.mono fun _ k => k.comp _, fun v d => (k.tame v d).dil (h.ratio.eventually_le_const one_lt_two)⟩
    (.of_forall h.pos) (.of_forall fun ω => .of_dist fun ε hε => ?_)).trans
    (.of_eq ((h.frameAverageFlag_eq_avg C).mono fun i e => (e s (h.pos i)).symm))
  obtain ⟨B, n⟩ := Index.Tame.normed (S := fun _ => W.toSystem) (c.tame_cutoff (fun i => W.char (ω i) / x' i)
    fun i => a i * S.X.lab (ω i) * b i)
  filter_upwards [n, h.ratio.eventually_const_le one_pos, ((h.ratio.sub_const 1).abs.mul_const B).eventually_le_const (u := ε) (by simpa)]
    with i n p l
  rw [dist_comm, dist_to_dil p]
  exact (mul_le_mul_of_nonneg_left n (abs_nonneg _)).trans (by rw [← mul_assoc]; gcongr)

theorem light (c : Family S C) : W.Light (FrameAverageFlag S C x' s a b) fun i => s i * I.U i :=
  (marking_light_avg (c.marking ..) (.of_forall h.pos)).congr (h.same c)

end Supp

theorem same_placed {ω : I → W.Place} {φ : W.Fibre I}
    (h : ∀ᶠ i in I.𝒰, W.char (ω i) ∈ Galois.window ∅ (x' i) ∧ (a i * S.X.lab (ω i) * b i).2 ∈ m.V.frame) :
    φ.Same (fun i => C i (W.char (ω i) / x' i) (a i * S.X.lab (ω i) * b i)) fun i => placed S C x' a b i (ω i) :=
  .of_eq (h.mono fun _ h => (if_pos h.2).symm)

variable [Chebotarev] [HeightAverageLaws]

omit [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [HeightAverageLaws] in
theorem frameAverageFlag_one (C : ∀ i, ℝ → S.X.Γ → W.Flag (Ω i)) : ∀ᶠ i in I.𝒰, ∀ s : I → ℝ, 0 < s i → FrameAverageFlag S C (fun i => S.x i) s 1 1 i =
    (wt S (fun _ => m.V.frame) (fun i => S.x i) i).avg (s i) (placed S C (fun i => S.x i) 1 1 i) := by
  have h := supp_one S (s := 1) fun _ => one_pos
  filter_upwards [h.frameAverageFlag_eq_avg C, h.frames.integral_pos (m.small I) h.large] with i e p s hs
  simp only [e s hs, mass, div_self p.ne', GaussianFoundations.Flag.one_smul]

theorem Family.lipschitz (c : Family S C) : ∃ B, ∀ s s' : I → ℝ, (∀ i, 0 < s i) → (∀ i, 0 < s' i) → ∀ᶠ i in I.𝒰,
    dist (FrameAverageFlag S C (fun i => S.x i) s 1 1 i) (FrameAverageFlag S C (fun i => S.x i) s' 1 1 i) ≤ B * |Real.log (s i / s' i)| * √(I.U i) := by
  obtain ⟨B, -, k⟩ := marking_bound (c.marking (wt S (fun _ => m.V.frame) fun i => S.x i) (fun i => S.x i) 1 1)
  refine ⟨2 * B, fun s s' p p' => ?_⟩
  filter_upwards [k, frameAverageFlag_one C] with i k e
  rw [e s (p i), e s' (p' i), dist_comm]
  exact (dist_avg_scale (p' i) (p i) (c.visible ..) k).trans_eq (by ring)

theorem Family.regular (c : Family S C) {μ : ℝ} (p : 0 < μ) (close : ∀ (u u' : I → ℝ) (γ γ' : I → S.X.G) (σ : I → GalQ),
    (∀ᶠ i in I.𝒰, σ i ∈ m.V.G) → (∀ᶠ i in I.𝒰, |u i - u' i| + dist (γ i) (γ' i) ≤ Real.exp (-μ * I.U i)) →
    (W.generic I).Same (fun i => C i (u i) (γ i, σ i)) fun i => C i (u' i) (γ' i, σ i)) : S.X.Regular μ (scaled S C) := by
  have h := supp_one S (s := 1) fun _ => one_pos
  obtain ⟨B, hB, l⟩ := h.frames.le_integral (m.small I) h.large
  refine ⟨p, ⟨lev S, fun i u => funext (scaled_eq S C i u) ▸ (c.simple i u).comp _, ?_⟩, fun u z => ?_, fun u u' γ γ' σ d => ?_⟩
  · refine ((m.small I).cost_poly_level_of_poly ((Index.modulus_digits one_lt_two _).add (n := S.n) (.const (m.V.expo + 1))).poly).of_le
      (.of_forall fun i => ?_)
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  · simp only [scaled_eq]
    exact (c.tame_cutoff u z).dil (l.mono fun _ l => inv_anti₀ hB l.1)
  rcases I.𝒰.em fun i => σ i ∈ m.V.frame with f | f
  · refine .of_dist fun ε hε => ?_
    filter_upwards [f, l, Average.same_generic.1 (close u u' γ γ' σ (f.mono fun _ => (stable_frame m).sub _) d) _ (mul_pos hB hε)]
      with i f ⟨(l : B ≤ mass S i), _⟩ e
    simp only [scaled, if_pos f]
    rw [dist_dil (inv_pos.2 (hB.trans_le l)).le, inv_mul_le_iff₀ (hB.trans_le l), ← mul_assoc]
    exact e.trans (by gcongr)
  · exact .of_eq (f.mono fun _ f => by simp only [scaled, if_neg f])

end ShtukaTheory.Positive.Means
