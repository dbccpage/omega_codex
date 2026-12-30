import Gln.Motives.AbelianVarieties.Shtukas.Theta.Sections.Heights
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.Sections
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology MeasureTheory

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {W : HeightedPlaceSystem} {I : Index} {Y : Coeff W I ℓ} {C : ℝ}

variable (Y ι C) in
structure Par where
  (θ ε η : ℝ)
  q : ℕ
  ε_pos : 0 < ε
  η_pos : 0 < η
  q_pos : 0 < q
  inv_le : 1 / q ≤ ε * η
  slope : (tail (Y.σ ι) θ - ε) * η ≤ r₀ (Y.σ ι) θ - r₀ (Y.σ ι) (θ + η)
  upper (T : Y.Setup ι) (ω : I → W.Place) (Δ : I → ℝ) :
    (∀ᶠ i in I.𝒰, 0 < Δ i ∧ (T.G i).Regular (W.pri (ω i))) → OppAt W ω Δ Y.y Y.Λ → ∀ᶠ i in I.𝒰,
      T.sol q θ η i (ω i) (Δ i) ⊤ ≤ r₀ (Y.σ ι) θ + ε * η ∧
      T.sol q θ η i (ω i) (Δ i) (step W (Y.bigΛ ι) (-θ) i) ≤ r₀ (Y.σ ι) (θ + η) + ε * η
  lower (T : Y.Setup ι) (ω : I → W.Place) (Δ c : I → ℝ) (B : I → GL ι ℤ_[ℓ]) :
    I.HasSize T.s 0 → I.Negligible Δ → (∀ᶠ i in I.𝒰, W.char (ω i) = 0 ∧ 1 ≤ c i ∧ I.U i * c i * T.s i ≤ Δ i ∧
      (T.G i).D ≤ C * Fintype.card (Tors ℓ ι (Y.n i)) ∧ (T.G i).Peaks (W.pri (ω i)) (torsDist (B i)) C (c i)) →
    ∀ᶠ i in I.𝒰, r₀ (Y.σ ι) θ - ε * η ≤
      T.sol q θ η i (ω i) (Δ i) (step W (Y.plus fun i => bettiFlag W.toSpaces (B i) (Y.y i)) θ i)

variable [HeightAverageLaws] [Steps W] [Upper W] [Lower W]

variable (Y ι) in
theorem exists_par (hC : 1 ≤ C) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ p : Par ι Y C, p.θ = θ ∧ p.ε = ε := by
  obtain ⟨η, s, hη⟩ := (((Steps.slope W θ (Steps.law_bigΛ ι Y).pos).eventually
    (lt_mem_nhds (sub_lt_self _ hε))).and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  have e := mul_pos hε hη
  obtain ⟨q, a, b, c, d⟩ := ((eventually_gt_atTop 0).and <| (tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds e)).and <| (Upper.le ι Y θ hη e).and (Lower.le ι Y θ hη e hC)).exists
  exact ⟨⟨θ, ε, η, q, hε, hη, a, b.le, (le_div_iff₀ hη).1 s.le, c, d⟩, rfl, rfl⟩

namespace Par
variable (p : Par ι Y C) (T : Y.Setup ι)

abbrev sol := T.sol p.q p.θ p.η
abbrev gen := Sections.gen T p.q p.θ p.η

def Enough (ρ x : ℝ) : Prop := r₀ (Y.σ ι) p.θ - ρ * p.η ≤ x

def Reg (i : I) (ω : W.Place) (Δ : ℝ) : Prop :=
  0 < Δ ∧ p.sol T i ω Δ ⊤ ≤ r₀ (Y.σ ι) p.θ + 2 * (p.ε * p.η) ∧ p.sol T i ω Δ ⊥ ≤ r₀ (Y.σ ι) (p.θ + p.η) + 2 * (p.ε * p.η)

variable {i : I} {ω : W.Place} {Δ ρ ρ' : ℝ} {P P' : W.L (Y.Big ι i)}

theorem gen_le (ω) (P) (h : 0 < Δ) : p.gen T i P ≤ p.sol T i ω Δ P := normalisedSectionRank_le_localSolutionRank T p.q_pos h

theorem sol_mono (ω) (hn : Y.n i ≠ 0) (h : 0 < Δ) (le : P ≤ P') : p.sol T i ω Δ P ≤ p.sol T i ω Δ P' :=
  localSolutionRank_mono T hn p.q_pos p.η_pos.le h le

theorem le_of_mul_le {a x : ℝ} (le : x ≤ 1) (h : a * p.η ≤ (p.η + 1 / p.q) * x) : a - p.ε ≤ x :=
  le_of_mul_le_mul_right (by linarith [p.inv_le, mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 1 / p.q) le]) p.η_pos

variable {p T}

theorem Reg.unique (r : p.Reg T i ω Δ) (hn : Y.n i ≠ 0) (h : p.Enough ρ (p.sol T i ω Δ P))
    (h' : p.Enough ρ' (p.sol T i ω Δ P')) : tail (Y.σ ι) p.θ - 5 * p.ε - ρ - ρ' - p.ε ≤ W.meet ω Δ P P' := by
  refine p.le_of_mul_le ((meet_le ..).trans (len_le_one _)) ?_
  have : p.sol T i ω Δ P + p.sol T i ω Δ P' ≤ p.sol T i ω Δ ⊥ + p.sol T i ω Δ ⊤ + _ := localSolutionRank_add_le T hn p.q_pos p.η_pos.le r.1
  unfold Enough at h h'
  linarith [r.2.1, r.2.2, p.slope]

variable (p)

theorem upper' {ω : I → W.Place} {Δ : I → ℝ} (h : ∀ᶠ i in I.𝒰, 0 < Δ i ∧ (T.G i).Regular (W.pri (ω i)))
    (o : OppAt W ω Δ Y.y Y.Λ) : ∀ᶠ i in I.𝒰, p.sol T i (ω i) (Δ i) ⊤ ≤ r₀ (Y.σ ι) p.θ + p.ε * p.η ∧
      p.sol T i (ω i) (Δ i) ⊥ ≤ r₀ (Y.σ ι) (p.θ + p.η) + p.ε * p.η := by
  filter_upwards [h, p.upper T ω Δ h o, n_ne Y] with i h u hn
  exact ⟨u.1, (p.sol_mono T _ hn h.1 bot_le).trans u.2⟩

theorem reg {ω : I → W.Place} {Δ : I → ℝ} (h : ∀ᶠ i in I.𝒰, 0 < Δ i ∧ (T.G i).Regular (W.pri (ω i)))
    (o : OppAt W ω Δ Y.y Y.Λ) : ∀ᶠ i in I.𝒰, p.Reg T i (ω i) (Δ i) := by
  filter_upwards [h, p.upper' h o] with i h ⟨a, b⟩
  have := mul_pos p.ε_pos p.η_pos
  exact ⟨h.1, by linarith, by linarith⟩

end Par

variable {T : Y.Setup ι}

structure IsRegularSetup (T : Y.Setup ι) : Prop where
  size : I.HasSize T.s 0
  regular : ∀ᶠ i in I.𝒰, ∃ p₀, ∀ v : AlgebraicPrime, p₀ < v.p → (T.G i).Regular v

theorem IsRegularSetup.upper (h : IsRegularSetup T) (p : Par ι Y C) : ∀ᶠ i in I.𝒰,
    p.gen T i ⊤ ≤ r₀ (Y.σ ι) p.θ + p.ε * p.η ∧ p.gen T i ⊥ ≤ r₀ (Y.σ ι) (p.θ + p.η) + p.ε * p.η := by
  obtain ⟨p₀, r⟩ := I.skolem h.regular
  choose P le prime using fun i => Nat.exists_infinite_primes (p₀ i + 1)
  have (i : I) : IsProbabilityMeasure (W.above (P i)) := W.weighted_single (.inr (prime i)) ▸ inferInstance
  obtain ⟨ω, o, c⟩ := ((Steps.nearly_oppAt Y (W.load_above P (s := fun _ => 1) (by simp)) .one).and <|
    Index.nearly_of_ae (p := fun i ω => W.char ω = P i) <| .of_forall fun i =>
      ae_restrict_mem (W.law.measurable.fst (measurableSet_singleton (P i)))).exists
  filter_upwards [p.upper' (T := T) ((r.and c).mono fun i k => ⟨one_pos, k.1 _ (by rw [W.underlyingPrime_p_eq_char, k.2]; exact le i)⟩) o] with i u
  exact ⟨(p.gen_le T _ _ one_pos).trans u.1, (p.gen_le T _ _ one_pos).trans u.2⟩

theorem same_iff {Ω : I → Type} {y z : ∀ i, W.Flag (Ω i)} :
    (W.generic I).Same y z ↔ ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i) := by
  have (c : ℝ) (i : I) : dist (((W.generic I).red c i).flag (y i)) (((W.generic I).red c i).flag (z i)) = dist (y i) (z i) :=
    congrArg₂ dist (FiniteCoverTheory.Flags.push_id (y i)) (FiniteCoverTheory.Flags.push_id (z i))
  simp only [Fibre.Same, this, eventually_const]

theorem same_symm {Ω : I → Type} {y z : ∀ i, W.Flag (Ω i)} (h : (W.generic I).Same y z) : (W.generic I).Same z y := by
  simpa only [same_iff, dist_comm] using h

theorem same_trans {Ω : I → Type} {x y z : ∀ i, W.Flag (Ω i)} (h : (W.generic I).Same x y) (k : (W.generic I).Same y z) :
    (W.generic I).Same x z := same_iff.2 fun ε hε => by
  filter_upwards [same_iff.1 h _ (half_pos hε), same_iff.1 k _ (half_pos hε)] with i a b
  linarith [dist_triangle (x i) (y i) (z i)]

variable (C T)

def Computes (f : ℝ → ℝ) (Z : ∀ i, W.Flag (Y.Big ι i)) : Prop :=
  ∀ p : Par ι Y C, ∀ ρ > 0, p.ε ≤ f ρ → ∀ᶠ i in I.𝒰, p.Enough ρ (p.gen T i (step W Z p.θ i))

def Local (f : ℝ → ℝ) (w : I → Weight) (M : ∀ i, AlgebraicPrime → W.Flag (Y.Big ι i)) (Δ : I → AlgebraicPrime → ℝ) : Prop :=
  ∀ p : Par ι Y C, ∀ ρ > 0, p.ε ≤ f ρ → ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰,
    p.Reg T i (ω i) (Δ i (W.pri (ω i))) ∧
    p.Enough ρ (p.sol T i (ω i) (Δ i (W.pri (ω i))) (step W (fun i => M i (W.pri (ω i))) p.θ i))

variable {C T} {f : ℝ → ℝ} {w : I → Weight} {M : ∀ i, AlgebraicPrime → W.Flag (Y.Big ι i)} {s H Δ : I → ℝ}

theorem exists_fits_eventually_enough (fair : IsRegularSetup T) (below : Below T H) (marks : ∀ i, (w i).Marks (M i))
    (law : ∀ v : I → AlgebraicPrime, (∀ i, (w i).d (v i) ≠ 0) → HasLaw W (fun i => M i (v i)) (Y.σ ι))
    (l₁ : Local C T f w M fun i v => H i * (w i).d v) (l₂ : Local C T f w M fun i _ => Δ i)
    (p : Par ι Y C) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4) (hε : p.ε ≤ min (a * a) (f (a * a))) :
    ∃ Q, Fits W w M Δ (fun i => 4 * H i) (Y.σ ι) p.θ (100 * a) Q ∧ ∀ᶠ i in I.𝒰, p.Enough (80 * a) (p.gen T i (Q i)) := by
  obtain ⟨hε, hf⟩ := le_min_iff.1 hε
  have hη := p.η_pos
  have aa := mul_pos ha ha
  have sq : a * a ≤ a := by nlinarith
  have e := mul_le_mul_of_nonneg_right hε hη.le
  have len := I.uniform_mem (P := fun i v => GaussianFoundations.rk ((M i v) (p.θ * √(I.U i)) : W.L (Y.Big ι i)) ≤ tail (Y.σ ι) p.θ + a)
    (fun i => (w i).exists_ne_zero) fun v hv => ((law v hv).tendsto p.θ).eventually (ge_mem_nhds (lt_add_of_pos_right _ ha))
  obtain ⟨Q, hQ⟩ := I.skolem <| below.average p.θ fair.size p.q_pos hη.le (by positivity : 0 < 3 * (a * a) * p.η)
    (X := fun i v => (M i v) (p.θ * √(I.U i))) ha (by linarith) (fun i => (marks i).comp (DFunLike.coe (F := GaussianFoundations.Flag _) · _)) len <|
    (l₁ p _ aa hf).mono fun ω k => k.mono fun i ⟨r, k⟩ => r.2.1.trans (le_trans (by linarith) (add_le_add k le_rfl))
  have full : ∀ᶠ i in I.𝒰, p.Enough (80 * a) (p.gen T i (Q i)) := by
    obtain ⟨ω, k, l⟩ := ((l₁ p _ aa hf).and <|
      below.liouville p.θ fair.size p.q_pos hη.le (mul_pos aa hη) w (fun _ => ⊤) fun _ => W.ht_top _).exists
    filter_upwards [hQ, k, l, n_ne Y] with i hQ ⟨r, k⟩ l hn
    have := ((le_trans k (p.sol_mono T _ hn r.1 le_top)).trans l).trans (add_le_add hQ.2.2 le_rfl)
    rw [show 3 * (a * a) * p.η / a = 3 * a * p.η by field_simp] at this
    unfold Par.Enough Par.gen; linarith [mul_le_mul_of_nonneg_right sq hη.le]
  refine ⟨Q, ⟨hQ.mono fun i k => ⟨k.1.trans ?_, k.2.1⟩, (l₂ p _ aa hf).mono fun ω k => ?_⟩, full⟩
  · have : tail (Y.σ ι) p.θ ≤ 1 := measureReal_le_one
    rw [div_le_iff₀ (by linarith)]; nlinarith
  · filter_upwards [k, full, n_ne Y] with i ⟨r, k⟩ g hn
    exact le_trans (by linarith) (r.unique hn (le_trans g (p.gen_le T _ _ r.1)) k)

def worse (f : ℝ → ℝ) (ρ : ℝ) : ℝ := let a := min ρ 1 / 1000; min (a * a) (f (a * a))

theorem worse_pos (hf : ∀ ρ > 0, 0 < f ρ) : ∀ ρ > 0, 0 < worse f ρ := fun ρ h => lt_min (by positivity) (hf _ (by positivity))

theorem computes_avg (hC : 1 ≤ C) (hf : ∀ ρ > 0, 0 < f ρ) (fair : IsRegularSetup T) (below : Below T H) (marks : ∀ i, (w i).Marks (M i))
    (law : ∀ v : I → AlgebraicPrime, (∀ i, (w i).d (v i) ≠ 0) → HasLaw W (fun i => M i (v i)) (Y.σ ι))
    (l₁ : Local C T f w M fun i v => H i * (w i).d v) (l₂ : Local C T f w M fun i _ => Δ i)
    (le : ∀ᶠ i in I.𝒰, 4 * H i * I.U i ≤ s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) :
    let Z i := W.avg (w i) (s i) (M i)
    HasLaw W Z (Y.σ ι) ∧ W.Light Z (fun i => 4 * H i * I.U i) ∧
      (∀ᶠ ω in I.nearly fun i => W.weighted (w i), W.SameAt ω Δ Z fun i => M i (W.pri (ω i))) ∧
      ∀ Z', (W.generic I).Same Z Z' → Computes C T (worse f) Z' := by
  have fit (p : Par ι Y C) (ρ : ℝ) (h : 0 < ρ) (k : p.ε ≤ worse f ρ) :=
    exists_fits_eventually_enough fair below marks law l₁ l₂ p (a := min ρ 1 / 1000) (by positivity) (by linarith [min_le_right ρ 1]) k
  obtain ⟨a, b, c, d⟩ := Steps.average (s := s) (Δ := Δ) (H := fun i => 4 * H i) marks law
    ((below.pos.mono fun i h => by positivity).and le) fun θ ρ h => by
      obtain ⟨p, rfl, e⟩ := exists_par ι Y hC θ (worse_pos hf ρ h)
      obtain ⟨Q, k, -⟩ := fit p ρ h e.le
      have := min_le_left ρ 1
      exact ⟨Q, k.le.mono fun i k => ⟨by linarith [k.1], k.2⟩, k.meet.mono fun ω k => k.mono fun i k => by linarith⟩
  refine ⟨a, b, c, fun Z' same p ρ h k => ?_⟩
  obtain ⟨Q, F, g⟩ := fit p ρ h k
  have pos : 0 < min ρ 1 / 1000 := by positivity
  filter_upwards [g, d _ _ (by positivity) Q F, ((Steps.same a same).2 p.θ).eventually (ge_mem_nhds pos), n_ne Y]
    with i g d₁ d₂ hn
  have : p.gen T i (Q i) ≤ p.gen T i (step W Z' p.θ i) + _ := normalisedSectionRank_le_add T hn p.q_pos p.η_pos.le (by positivity) le_rfl
    ((GaussianFoundations.excess_triangle₄ _ _ _).trans (add_le_add d₁ ((gap_le_dist' ..).trans d₂))) fun j _ => (GaussianFoundations.excess_self₃ _).le
  have one : p.ε ≤ 1 := (le_min_iff.1 k).1.trans (by nlinarith [min_le_right ρ 1])
  have hη := p.η_pos
  grw [p.inv_le, one] at this
  unfold Par.Enough at *
  nlinarith [min_le_left ρ 1]

end ShtukaTheory.Theta.Sections
