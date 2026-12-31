import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.OuterSectionPair
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.OuterVanishingChain
import Gln.GaussianModel.RankTwo.Leaf.Columns.NeighbourMixing
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence Rows Column Setting Filter Topology MeasureTheory Finset
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A E : G × Pt → K.Sub Unit}
  {X : Samp K (G × Pt)} {U : Set Lattices.Lat} {k n : ℕ} {b c d r B H Q β δ ε Λ ζ : ℝ}

theorem eventually_le (φ : ℝ → ℝ) (c : ℝ) (h : φ 0 < c := by simp <;> positivity) (k : ContinuousAt φ 0 := by fun_prop) : ∀ᶠ r in 𝓝[>] 0, φ r ≤ c :=
  nhdsWithin_le_nhds (k.eventually (eventually_le_nhds h))

theorem eventually_of_ladder {p : ℝ → Prop} (r₀ : 0 < r) (h : ∀ t : ℕ → ℝ, (∀ j, ¬p (t j) ∧ t j ∈ Set.Ioc 0 r) → ¬∀ i j, i < j → t j ≤ r * t i) :
    ∀ᶠ δ in 𝓝[>] 0, p δ := by
  by_contra n
  obtain ⟨t, a, b⟩ := exists_seq_of_forall_finset_exists (fun δ => ¬p δ ∧ δ ∈ Set.Ioc 0 r) (fun s t => t ≤ r * s) fun s m =>
    (((not_eventually.1 n).and_eventually (Ioc_mem_nhdsGT r₀)).and_eventually
      (s.eventually_all.2 fun δ i => eventually_le id _ (mul_pos r₀ (m δ i).2.1))).exists
  exact h t a b

variable (T) in
def HasFlagOfMeanOrder (X : Samp K (G × Pt)) (U : Set Lattices.Lat) (b Λ ζ d : ℝ) (k : ℕ) (Q : ℝ) (t : ℚ) (δ : ℝ) : Prop :=
  ∃ (R A x φ : _) (_ : HasLim A), Based T ζ R ∧ sampledSystem₂ ⊤ A = R * X ∧ level T T.ρ (sampledSystem₂ ⊤ A).rank = x ∧
    HasFlag (part T t U) A k (d * δ) (Q * δ) ((k + 1) * (5 * k * (Q * δ) * x)) φ ∧ b * x ≤ (d + Λ / k) * part T T.ρ U φ + 2 * d * x

theorem Counts.exists_hasFlagOfMeanOrder {t : ℕ → ℝ} {q : ℕ → ℚ} {N : ℕ} {γ C : ℝ} (h : Counts (level T T.ρ) (Based T) (quadric T) X U b Λ ζ c d n ((Iic N).image t) ε)
    (base : Based T β X) (s : ∀ j ≤ N, Suits T U d B H (q j) (t j) ∧ 2 * (1 + H) * ε ≤ t j ^ 2) (mem : ∀ j, t j ∈ Set.Ioc 0 r)
    (fast : ∀ i j, i < j → t j ≤ r * t i) (pos : 0 < n ∧ 0 < k ∧ 0 < d ∧ 0 < Q ∧ 0 < ε ∧ 0 ≤ Λ) (hγ : 6 * k * γ = 1) (hC : (n + k) * d = C)
    (hN : (30 * k * n * (30 * k * n)) ^ k * 2 ≤ N) (hc : c ≤ γ * (n * d)) (hε : (1 + r⁻¹) * (n * d) * ε ≤ 1)
    (hr : r ≤ min Q 2⁻¹ ∧ C * r ≤ min γ H ∧ C * (γ + 2 * (|ζ + β| + n * (d + 1))) * r ≤ γ * Q ∧ n * (n * (200 * (n + k) * B ^ 2)) * r ≤ Q) :
    ∃ j ≤ N, HasFlagOfMeanOrder T X U b Λ ζ d k Q (q j) (t j) := by
  obtain ⟨R, V, μ, μ₀, bR, bV, sec, hull⟩ := h
  obtain ⟨⟨n₀, k₀, d₀, Q₀, ε₀, Λ₀⟩, r₁, r₂, r₃, r₄⟩ := And.intro pos hr
  rw [le_min_iff] at r₁ r₂
  have t₀ (j) := (mem j).1; have r₀ := (t₀ 0).trans_le (mem 0).2
  obtain ⟨⟨-, H₀, eH, -⟩, -⟩ := s 0 N.zero_le
  have n₁ : (1 : ℝ) ≤ n := mod_cast n₀
  have k₁ : (1 : ℝ) ≤ k := mod_cast k₀
  have γ₀ : 0 < γ := by nlinarith only [hγ, k₁]
  have γ₁ : γ ≤ 2⁻¹ := by nlinarith only [hγ, k₁]
  have C₀ : 0 < C := hC ▸ by positivity
  have εt (j) (l : j ≤ N) : ε ≤ t j ^ 2 := by nlinarith only [(s j l).2, H₀, ε₀]
  obtain ⟨A, x, _, a, eA⟩ := bR.mul base
  obtain ⟨I, y, _, v, rfl⟩ := id bV
  obtain ⟨S, cS, oA⟩ := ‹HasLim A›.out
  obtain ⟨E, _, S', cS', dis, oE, eE⟩ := (bV.pow n₀).exists_off cS
  have e := (eE ▸ bV.pow n₀).rebased
  have W := ((eA ▸ bR.mul base).mul (eE ▸ bV.pow n₀)).mono (b := |ζ + β| + n * (d + 1)) <| by
    grw [← le_abs_self, measureReal_le_one, mul_one, εt 0 N.zero_le, pow_le_one₀ (t₀ 0).le (by linarith [(mem 0).2])]
  simp only [List.forall_mem_cons, ← eH, mul_div_cancel_right₀ H (right_ne_zero_of_mul (eH ▸ d₀.ne'))] at sec
  obtain ⟨M, rM, m₀, m⟩ := sec.2.1.exists v H₀.le ε₀.le
  obtain ⟨M', rM', m₀', m'⟩ := sec.1.exists v H₀.le ε₀.le
  have x₀ := (a.target 0 U).pos; have y₀ := (v.target 0 U).pos
  have mono (j : {j // j ≤ N}) := (s j j.2).1.monomials (C := n + k) (v.mono (by linarith [εt j j.2])) ⟨m₀, by nlinarith only [m, (s j j.2).2, y₀]⟩
    ⟨m₀', by nlinarith only [m', (s j j.2).2, y₀]⟩ rM rM' d₀ (by linarith) (by grw [← mul_assoc, hC, (mem j).2, r₂.2])
  have H₁ : 0 ≤ fun j : {j // j ≤ N} => (n + k) * (d * t j) := fun j => have := t₀ j; show (0 : ℝ) ≤ _ by positivity
  choose σ m using HasMonomial.all (p := fun j : {j // j ≤ N} => 200 * (n + k) * B ^ 2 * t j ^ 2) (w := fun j : {j // j ≤ N} => part T (q j) U)
    ⟨I, ‹_›, rfl, M', fun j => ⟨v.target .., (mono j).2⟩⟩ ⟨I, ‹_›, rfl, M, fun j => ⟨v.target .., (mono j).1⟩⟩ H₁ eE
  obtain ⟨g, fix, off⟩ := exists_move_off (A := E) cS (fun z => On.compl (oE z) dis) σ
  obtain ⟨S₁, i, c₁, lies⟩ := Lies.exists_countable_family off
  replace m (l j) := funext fix ▸ (m l j).copy g
  have eW := sampledSystem_mul (Class.top _) oE (Class.top _) fun z => On.compl (oA z) dis.symm
  rw [mul_comm, inf_idem] at eW
  rw [eE, v.rank_pow] at e
  have rW : level T T.ρ (sampledSystem₂ ⊤ A * sampledSystem₂ ⊤ E).rank = x * y ^ n := by rw [a.rank_mul, e.rank_eq]
  rw [eW] at W rW
  replace W := rW ▸ W.rebased
  simp only [← eA, ← eE, eW, rW, a.rank_eq, Samp.hullAt_sampled, lat_top, forall_mem_image, mem_Iic] at hull
  have ladder : Ladder (part T T.ρ U) (fun j => part T (q j) U) A E (fun l => move g (σ l)) (S' ∪ S₁) t N n d x (y ^ n) C Q (d * μ) γ := by
    have small (j) : n * (n * (200 * (n + k) * B ^ 2 * t j ^ 2)) ≤ Q * t j := by
      have := t₀ j; grw [← r₄, ← (mem j).2]; apply le_of_eq; ring
    refine ⟨cS'.union c₁, ‹_›, fun z => by sites [oA z], fun z => On.inl (oE z), fun l => Lies.inr (lies l), a.target .., ⟨n₀, d₀, by positivity, γ₀, by linarith, Q₀⟩,
      t₀, fun i j l => by nlinarith only [fast i j l, t₀ i, r₁.2], fun {i j} l => ?_, fun {j} l => ⟨a.target .., e.target .., fun i => ?_⟩, fun {j i} l le => ?_,
      fun {i Y} l o => ?_⟩
    · have := t₀ i; grw [fast i j l, ← mul_assoc, r₂.1, γ₁, r₁.1]; exact ⟨le_rfl, by linarith⟩
    · rw [← hC, mul_assoc]; exact (m i ⟨j, l⟩).mono ((le_mul_of_one_le_left (by positivity) n₁).trans (small j))
    · have := t₀ j
      refine (gap_finsetSup_le (fun i => (m i ⟨j, l⟩).le) fun p u => (gap_mono le_rfl (ball_le_ball ?_) (by within [(m p ⟨j, l⟩).le])).trans (m p ⟨j, l⟩).above).trans ?_
      · rw [← add_one_mul]; gcongr; norm_cast; grind
      · grw [← small, Nat.card_Ioc, Nat.sub_le, mul_assoc (n : ℝ) _ (y ^ n), mul_assoc (n : ℝ) _ (y ^ n)]; apply le_of_eq; ring
    have θ₀ := t₀ i
    obtain ⟨J, j₀, p₁, p₂⟩ := exists_relations (w := part T T.ρ U) (A := fun z => E z ⊔ A z) (Λ := n * d * μ) (L := n * d * μ / r)
      (c := γ * (n * d) * μ * (x * y ^ n)) (γ := γ) (by
        grw [← hc, ← (hull l).2, ← lat_top, ← Samp.hullAt_sampled, ← Samp.hullAt_sampled]
        refine Samp.hullAt_mono _ _ le_rfl ?_
        rw [le_div_iff₀ ε₀, div_eq_mul_inv]; nlinarith only [hε, μ₀]) θ₀ (by positivity) (by positivity) (by linarith) Y
    have j₁ := j₀.trans (lat_le_ball Y)
    refine ⟨J, j₀, le_of_mul_le_mul_left (p₁.trans ?_) (mul_pos (by linarith) θ₀), fun j u => ?_⟩
    · simp only [sup_comm (E _)]
      grw [(e.target T.ρ U).gap_sup (S := (S' ∪ S₁)ᶜ) (fun z => by sites [oE z]) (fun z => by sites [oA z]) (lies_lat.2 o) (lies_ball _ (t i)),
        gap_le_val (lat_le_ball Y) θ₀.le]
      have u := (a.target T.ρ U).val_le (t i) (lat Y)
      generalize part T T.ρ U _ = s at u
      linarith only [mul_le_mul_of_nonneg_left (show s + γ * x ≤ (1 - γ) * (s + 4 * γ * x) by nlinarith only [u, γ₀, γ₁, mul_pos γ₀ x₀])
        (show 0 ≤ n * d * μ * y ^ n * t i by positivity)]
    obtain ⟨lt, l⟩ := mem_Ioc.1 u
    have := t₀ j
    have p : gap (part T T.ρ U) (fun z => E z ⊔ A z) J (ball (γ * t i)) ≤ γ * r * t i * (x * y ^ n) :=
      le_of_mul_le_mul_left (p₂.trans_eq (by field_simp)) (by positivity)
    have p := (W.gap_le (U := U) (s j l).1.outer J (γ * t i)).trans (add_le_add p (mul_le_mul_of_nonneg_left (fast i j lt) (by positivity)))
    grw [gap_vanishes (t := γ * t i) j₁ (by positivity) (by grw [fast i j lt, ← mul_assoc, r₂.1]), p]
    field_simp; linarith only [r₃]
  obtain ⟨j, l, φ, f, le⟩ := ladder.flag (B := 30 * k * n) (by push_cast; linear_combination -5 * n * hγ) hC.le hN k₀ (by positivity) fun j l => (hull l).1
  refine ⟨j, l, R, A, x, φ, ‹_›, bR, eA, a.rank_eq _, f, le_of_mul_le_mul_left ?_ μ₀⟩
  rw [hγ] at le; linear_combination le

variable {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Line (τ i) (F i)}
  {𝓛 : ∀ i, Leaf (𝒜 i)} (l : Ultrafilter I) (T : ∀ i, Setting (K i) (𝓛 i))

structure Grows : Prop where
  p : Tendsto (fun i => (T i).V.p) l cofinite
  κ : Tendsto (fun i => (T i).κ) l (𝓝 0)

abbrev Blocks := AreBlocks (K := K) l (fun i => level (T i) (T i).ρ) (fun i => Based (T i)) fun i => quadric (T i)

variable {l T} (w : Grows l T) (m : MeasurableSet U)
include w m

theorem Grows.mixed (e : 0 < ε) : ∀ᶠ i in l, (T i).Mixed U ε := (w.p.eventually (eventually_mixed e)).mono fun i h =>
  ⟨m, integral_indicator_one (μ := volume) m ▸ h _ _ (T i).le (measurable_one.indicator m) fun Λ => by by_cases h : Λ ∈ U <;> simp [h]⟩

theorem Grows.eventually_hasFlagOfMeanOrder {X D D' η} (u : volume.real U ∈ Set.Ioo 0 1) (h : Blocks l T X U D D' Λ η ζ) (Λ₀ : 0 ≤ Λ * D) (d₀ : 0 < d) (k₀ : 0 < k) (Q₀ : 0 < Q) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ i in l, ∀ t, (T i).Outer t δ → HasFlagOfMeanOrder (T i) (X i) U ((1 - η) * D * volume.real U) (Λ * D) ζ d k Q t δ := by
  obtain ⟨c, counts⟩ := h.counts
  obtain ⟨γ, γ₀, hγ⟩ : ∃ γ > (0 : ℝ), 6 * k * γ = 1 := ⟨(6 * k)⁻¹, by positivity, by field_simp⟩
  obtain ⟨n, n₀, hc⟩ := ((eventually_gt_atTop 0).and (((tendsto_natCast_atTop_atTop.atTop_mul_const d₀).const_mul_atTop γ₀).eventually_ge_atTop c)).exists
  have u₁ := sub_pos.2 u.2
  obtain ⟨B, bounds⟩ := ((eventually_ge_atTop d).and (((tendsto_id.atTop_mul_const u.1).eventually_ge_atTop 1).and
    ((tendsto_id.atTop_mul_const u₁).eventually_ge_atTop 1))).exists
  obtain ⟨H, H₀, eH⟩ : ∃ H > 0, H * (1 - volume.real U) = d := ⟨d / _, div_pos d₀ u₁, by field_simp⟩
  have mul (a b : ℝ) (p : 0 < b) := eventually_le (a * ·) b
  obtain ⟨r, (r₀ : 0 < r), hr⟩ := (eventually_mem_nhdsWithin.and ((eventually_le id (min Q 2⁻¹)).and ((mul ((n + k) * d) (min γ H) (by positivity)).and
    ((mul ((n + k) * d * (γ + 2 * (|ζ + (D * volume.real U + D' * (1 - volume.real U) + ζ)| + n * (d + 1)))) (γ * Q) (by positivity)).and
    (mul (n * (n * (200 * (n + k) * B ^ 2))) Q Q₀))))).exists
  refine eventually_of_ladder r₀ fun t bad fast => ?_
  have t₀ (j) := (bad j).2.1
  let N := (30 * k * n * (30 * k * n)) ^ k * 2
  obtain ⟨ε, (ε₀ : 0 < ε), hε, small⟩ := (eventually_mem_nhdsWithin.and ((mul ((1 + r⁻¹) * (n * d)) 1 one_pos).and
    ((Iic N).eventually_all.2 fun j _ => mul (2 * (1 + H)) _ (pow_pos (t₀ j) 2)))).exists
  obtain ⟨i, base, h, s⟩ := (h.degree.and ((counts d d₀ n n₀ ((Iic N).image t) (forall_mem_image.2 fun j _ => ⟨t₀ j, (bad j).2.2.trans ((le_min_iff.1 hr.1).2.trans (by norm_num))⟩) ε ε₀).and
    ((Iic N).eventually_all.2 fun j _ => (Ultrafilter.eventually_not.2 (bad j).1).and (w.mixed m (div_pos (pow_pos (t₀ j) 2) H₀))))).exists
  simp only [not_forall, mem_Iic, exists_prop, ← exists_and_right] at s small
  choose! q s mixed using s
  obtain ⟨j, le, f⟩ := h.exists_hasFlagOfMeanOrder base (fun j l => ⟨⟨(s j l).1, H₀, eH, mixed j l, d₀.le, bounds⟩, small j l⟩) (fun j => (bad j).2) fast
    ⟨n₀, k₀, d₀, Q₀, ε₀, Λ₀⟩ hγ rfl le_rfl hc hε hr
  exact (s j le).2 f

end RankTwoForms.Leaf.Near
