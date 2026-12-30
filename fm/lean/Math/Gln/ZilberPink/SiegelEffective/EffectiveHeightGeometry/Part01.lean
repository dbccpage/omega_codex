import Gln.ZilberPink.SiegelEffective.EffectiveHeightGeometry.ScaleBounds
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Short
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Part02
import Gln.ZilberPink.Siegel.ShortGeneratorsPunctures.Part03
import Gln.ZilberPink.Siegel.ShortGeneratorsPunctures.Part05
import Gln.ZilberPink.Siegel.HeightBound.GenericPoint.Steps.Part01
import Gln.ZilberPink.Siegel.HeightBound.GenericPoint.GridBound
import Gln.ZilberPink.Siegel.HeightBound.GenericPoint.Steps.Part06
set_option autoImplicit false
noncomputable section
section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
theorem effectiveSeparatedPointsBound_of_segmentChainBound : SegmentChainBound → EffectiveChainAvoidingPunctures := by
  intro seg R₀ hR
  refine ⟨80804, SiegelEffective.step0 hR (SiegelEffective.Le.of_le (by norm_num) (SiegelEffective.Le.add (SiegelEffective.Le.lit le_rfl) (SiegelEffective.Le.lit le_rfl))), fun P ρ Y t k hP hn ⟨h0, h1, h2, _⟩ hY hnY hρ ht hk => ?_⟩
  have hρ1 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have e4 : 4 / ρ = 4 * (1 / ρ) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (100 * (P.ncard + 1)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have small : ∀ j : ℕ, j ≤ P.ncard → 2 * j * η ≤ ρ / 50 := fun j hj => by
    have : (j : ℝ) ≤ P.ncard := by exact_mod_cast hj
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁, hk₂⟩ : ∃ k₁ : ℕ, 100 * P.ncard * Real.log (2 + 4 / ρ / η) ≤ k₁ ∧ 1 + k₁ + k₁ + 1 ≤ k := by
    refine ⟨⌈40400 * Y ^ 2⌉₊, le_trans ?_ (Nat.le_ceil _), ?_⟩
    · have a1 : 1 / ρ ≤ Real.exp Y := by
        rw [div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have a2 : (P.ncard : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have a3 : (402 : ℝ) ≤ Real.exp (401 * Y) := by linarith [Real.add_one_le_exp (401 * Y)]
      have a4 : 1 ≤ (P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) hρ1) hρ1
      have a5 : Real.log (2 + 4 / ρ / η) ≤ 404 * Y := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        calc 2 + 4 / ρ / η = 2 + 400 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by rw [hη]; field_simp; ring
          _ ≤ 402 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by linarith
          _ ≤ Real.exp (401 * Y) * (Real.exp Y * Real.exp Y * Real.exp Y) := by gcongr
          _ = _ := by simp only [← Real.exp_add]; congr 1; ring
      calc _ ≤ 100 * (P.ncard : ℝ) * (404 * Y) := by gcongr
        _ ≤ 100 * Y * (404 * Y) := by gcongr
        _ = _ := by ring
    · have a1 := Nat.ceil_lt_add_one (show 0 ≤ 40400 * Y ^ 2 by positivity)
      have a2 : (1 : ℝ) + ⌈40400 * Y ^ 2⌉₊ + ⌈40400 * Y ^ 2⌉₊ + 1 ≤ k := by push_cast at hk; nlinarith
      exact_mod_cast a2
  have seg' : ∀ (a u : ℂ) (x : ℝ), ‖u‖ = 1 → (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im|) → ‖a‖ ≤ 3 * (1 / ρ) →
      |x| ≤ 4 / ρ → Steps (IsShortStepOff P) k₁ a (a + x * u) := by
    intro a u x hu hp ha hx
    have hL : ∀ p ∈ P, ‖p - a‖ ≤ 4 / ρ := fun p hpP => by linarith [norm_sub_le p a, (h2 p hpP).2]
    rcases le_total 0 x with x0 | x0
    · exact seg P a u η _ x k₁ hP hn hu η0 (fun p hpP => ⟨hp p hpP, hL p hpP⟩) x0 (abs_le.1 hx).2 hk₁
    · have := seg P a (-u) η _ (-x) k₁ hP hn (by rwa [norm_neg]) η0
        (fun p hpP => ⟨by rw [map_neg, mul_neg, neg_im, abs_neg]; exact hp p hpP, hL p hpP⟩) (by linarith)
        (by linarith [(abs_le.1 hx).1]) hk₁
      simpa using this
  have hop : ∀ s s' : ℂ, (∀ p ∈ P, ρ / 4 ≤ ‖s - p‖) → ‖s - s'‖ ≤ ρ / 50 → IsShortStepOff P s s' := fun s s' hs hd => by
    refine isShortStepOff_of_norm_sub_le_infDist hP hn (fun h => by have := hs s h; rw [sub_self, norm_zero] at this; linarith) ?_
    have : ρ / 4 ≤ infDist s P := (le_infDist hn).2 fun p hp => by rw [dist_eq_norm]; exact hs p hp
    linarith
  have z4 : ∀ p ∈ P, ρ / 4 ≤ ‖0 - p‖ := fun p hp => by rw [zero_sub, norm_neg]; linarith [(h2 p hp).1]
  obtain ⟨j, hj, hjP⟩ := avoid hP (fun p => p.im - t.im) η η0
  obtain ⟨i, hi, hiP⟩ := avoid hP (fun p => p.re) η η0
  have hy := small j hj
  have hx := small i hi
  have y0 : 0 ≤ 2 * j * η := by positivity
  have x0 : 0 ≤ 2 * i * η := by positivity
  generalize 2 * j * η = y at hy y0 hjP
  generalize 2 * i * η = x at hx x0 hiP
  have ny : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg y0]
  have nx : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg x0]
  have tr := abs_le.1 ((abs_re_le_norm t).trans ht.1)
  have ti := abs_le.1 ((abs_im_le_norm t).trans ht.1)
  have s1 : IsShortStepOff P t (t + y * I) := hop _ _ ht.2 (by rw [sub_add_cancel_left, norm_neg, ny]; exact hy)
  have s2 := seg' (t + y * I) 1 (x - t.re) norm_one (fun p hp => by simpa [sub_sub] using hjP p hp)
    (by linarith [norm_add_le t (y * I), ht.1]) (abs_le.2 ⟨by linarith [tr.2], by linarith [tr.1]⟩)
  have s3 := seg' x I (t.im + y) norm_I (fun p hp => by simpa [abs_sub_comm] using hiP p hp)
    (by linarith) (abs_le.2 ⟨by linarith [ti.1], by linarith [ti.2]⟩)
  have s4 : IsShortStepOff P 0 x := hop _ _ z4 (by rw [zero_sub, norm_neg, nx]; exact hx)
  rw [show (x : ℂ) + ((t.im + y : ℝ) : ℂ) * I = t + y * I + ((x - t.re : ℝ) : ℂ) * 1 from
    Complex.ext (by simp) (by simp)] at s3
  exact ((((steps_one.2 s1).trans s2).trans (s3.symm IsShortStepOff.symm)).trans (steps_one.2 (s4.symm _ _))).pad hk₂
    (hop _ _ z4 (by rw [sub_self, norm_zero]; positivity))
end SiegelZilberPink.SiegelHeightBound
end

section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
theorem shortGenerators_n : AxSchanuelOnArc.J2 → AxSchanuelOnArc.C2d → LineHomotopyMove → EffectiveChainAvoidingPunctures → SvarcMilnorGenerators → LocalLiftsOnDiscs → EffectiveShortBound := by
  classical
  intro j2 c2d move two sm sh1 R₀ hR
  obtain ⟨C, bC, two⟩ := two R₀ hR
  refine ⟨6 * C + 10, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 1) bC)
    refine SiegelEffective.up (SiegelEffective.step (k := 1) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY hnY hρ horb ⟨q₀, hq₀⟩ hj => ?_⟩
  have cv : Cv h S := ⟨fun p hp => (hc.mem p hp).1, c2d g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := sh1 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ partOverLine S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [partOverLine]
  let act := lineFiberAction j2 hc hH b o
  let el : partOverLine S b o Set.univ → El g := fun p => ⟨p.1.1, infDist p.1.1 (zer h b o), fun t => (σ p.1 t).1⟩
  let r : partOverLine S b o Set.univ → partOverLine S b o Set.univ → Prop := fun p q =>
    IsShortStepOff (zer h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : partOverLine S b o Set.univ) s, Steps (IsShortStepOff (zer h b o)) k x.1.1 s →
      ∃ y : partOverLine S b o Set.univ, y.1.1 = s ∧ Steps r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, steps_zero.1 hs, steps_zero.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := steps_succ.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_ball hP hn)⟩, rfl, steps_succ.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, hT1, -, hT3⟩ := horb b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (partOverLine S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : partOverLine S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) hT1, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : partOverLine S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := sm Γ (partOverLine S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ thick (zer h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY hnY hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' cv hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := hT3 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨G1, G2⟩ := key
  have adj : ∀ x y, r x y → Adj (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, Steps r k f₀ (γ • x) → Steps Adj (k + 1) (el f₀) ((el x).map (actV γ.1)) :=
    fun k γ x a => steps_succ.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (G1.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : Fib g e => actV γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
end SiegelZilberPink.SiegelHeightBound
end

section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}
theorem eq1_n : L1 → L2 → EffectiveEquivarianceBound := by
  intro l1 l2 g R₀ hR hg₀
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ siegel g, ∀ x, 0 ≤ hq τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : Sp g) (x : SymplecticIndex g → ℝ), spR ℝ γ *ᵥ (spR ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← eq1_mul, mul_inv_cancel, eq1_one, one_mulVec]
  have hZ : ∀ (γ : Sp g) (B : ℝ), Bd B (spR ℝ γ) → Bd B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hg₀)
    refine SiegelEffective.upR (SiegelEffective.le_E_succ_of_realScaleLe (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), hC, fun τ hτ => ⟨fun γ x => eq1_act l2 γ τ hτ x, eq1_pt τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => eq1_op l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' hE' x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨hZ _ _ ?_, hZ _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (hE' x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (hE' x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change hq _ _ ≤ κ * hq _ _ ∧ hq _ _ ≤ κ * hq _ _
    rw [← hx γ x, eq1_act l2 γ τ hτ, eq1_act l2 γ τ' hτ']
    exact hE _
  · have e : cx τ' = J (Fin g) ℝ * qf τ' := by
      unfold qf
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine eq1_left _ _ (Bd_of_posDef_of_diag_le _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← eq1_diag]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (eq1_diag_le τ B h i) (by linarith))
  · refine eq1_op l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : hq τ _ ≤ κ * hq τ' _ := (hE (spR ℝ γ *ᵥ x)).2
    rw [e, eq1_act l2 γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine eq1_op l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← eq1_act l2 γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
end SiegelZilberPink.SiegelHeightBound
end

section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
theorem heightGeometryBound_n : DiscriminantOnLine → IntegerRootSeparation → LineRestrictionSize → NonvanishingNearHyperplane → BPn := by
  classical
  intro disc sep res bp1 R₀ hR
  refine ⟨14, le_trans (by norm_num) hR, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, hne⟩ := bp1 d h X hX hS h0
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3, n4, n5⟩ := polynomial_le_pow_of_two_le X Z hX hZ
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have hq0 : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq1
  have hqn : 0 < q := by exact_mod_cast hq0
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqn.ne'
  have hqZ : (q : ℝ) ≤ Real.exp Z := hq2.trans (Real.exp_le_exp.2 (by linarith))
  have hZ1 : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have hray : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ UpperHalfPlaneSet₃,
      eval (ray (Real.exp (2 * Real.pi) / q) y u) (intPolynomialToComplex h) ≠ 0 := by
    intro y hy u hu
    refine hne y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ hq0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq1 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : ray (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ hqC]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using hZ1
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos hq0, hZ, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) hq2 hq0.le (Real.exp_pos _).le
  have hb0 := hray _ (mem_ball_self hε) I (by simp [UpperHalfPlaneSet₃])
  obtain ⟨hfin, D, hD0, hDd, hD⟩ := disc _ _ _ hb0
  have hdeg : ((intPolynomialToComplex h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, hoD⟩ := exists_grid_point_eval_ne_zero D hD0
  have hoZ : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((intPolynomialToComplex h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans hDd
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, hray, hD, hoD, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) hdeg, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ hoD (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-ray (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [zer, intPolynomialToComplex]
  · obtain ⟨f, hf1, hf2, hf3⟩ := res _ h X Z q A (fun i => o i) hS hqn hqZ fun i => ⟨hA i, by simpa using hoZ i⟩
    simp only [Int.cast_natCast, ← hb] at hf3
    have hf0 : f ≠ 0 := by
      rintro rfl
      have := hf3 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ hqC) hb0 this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero hf0)
      (Polynomial.natDegree_X_mul hf0).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 n3)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ n4) (by positivity))
      push_cast
      gcongr
    have h6 : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ zer (intPolynomialToComplex h) (ray (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, hf3, show eval _ (intPolynomialToComplex h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => h6 p p' (h7 p hp) (h7 p' hp')⟩
    · have := h6 p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact hb0 (by simpa [zer] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 n5)))
  · have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hmQ : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 n2)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp Z * Real.exp Z := le_mul_of_one_le_right (by positivity) hZ1
    refine ⟨q * Q, fun i => A i * Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log hQ0]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hQ0.le
    · rw [Real.exp_add, Real.exp_log hQ0]
      push_cast
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hQ0, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) hQ0.le
      have a2 : (q : ℝ) * o i * m ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul hqZ (hoZ i) (by positivity) (by positivity)) hmQ (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 hQ0.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
end SiegelZilberPink.SiegelHeightBound
end

section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}
theorem exists_exponent_cube_and_add_pow_le (c₁ C c₀ : ℕ) : ∃ c : ℕ, c = 3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀ ∧ ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, rfl, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem effectiveTopologicalBound_of_parts : AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → AxSchanuelOnArc.C2b → ChainOperations → ZariskiLefschetzLine → EffectiveShortBound → HodgeFormComparison → ChainLengthBound → LocalMonodromyAtPuncture → BranchPeriodicity → NearbyLiftComparison → ExistsAlgIndependentPointNear → BPn → DoublingSiegelSpace → FamilyOfPairsTensor → EffectiveTopologicalBound := by
  classical
  intro j2 _ c2b stp zl short eq1 ch mon1 br near ind bp db2 fam g c₀ R₀ hR hg₀ hc₀₀
  obtain ⟨c₁, b₁, bp⟩ := bp R₀ hR
  obtain ⟨C, b₂, short⟩ := short R₀ hR
  obtain ⟨c, e₁, hc⟩ := exists_exponent_cube_and_add_pow_le c₁ C c₀
  obtain ⟨_, -, E1⟩ := eq1 g
  obtain ⟨_, -, E2⟩ := eq1 (g + g)
  refine ⟨c, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 2) b₁)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 2) b₂)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 2 hc₀₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 2) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun d e _ _ X h S Γ ρ hX hsz hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, n2⟩ := hc X hX
  have hF := fam g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, hne, hD, ho, hfin, hnon, hcard, hsep, hrat⟩ :=
    bp d h X hX hsz (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hne a (mem_ball_self hε) I I_mem_Hc₂
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hY1 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, hok, hc0, hR, hk, hline, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hY1))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (c2b _ _ e _ S Γ hS hcon.nonempty _ hb)
    (zl _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have hY3 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hC3 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have hVk : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hVX : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hVY : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at hVk hVX hVY n1
  generalize X ^ c = W at n1 n2 ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hVW2 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hk3 := (two_pow_mul_three_le_exp_and_sq_add_le_exp k 0 V hVk (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, hv⟩ := db2 g
  have han : ∀ j (D : Set (SymmetricCoordinateSpace (g + g))), AnalyticOnNhd ℂ (prV j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = doublingVector fun j => prV j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (hv v).1]
  have hm : ∀ p ∈ S, ∀ j, prV j p.2.1 ∈ HS g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, prV j (actV γ.1 p.2.1) = actV (ρ j γ) (prV j p.2.1) := fun p hp γ j => by
    have := ((hv _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (hv _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (prV j p.2.1)) (sym (prV j q.2.1)) := fun p hp q hq κ hκ =>
    ((hv _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨ξ₀, h₀⟩ := hline 0 (mem_ball_self hok.1)
  obtain ⟨ε', hε', hnear⟩ := near _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have hney := hne y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : ray r y I ∈ ball (ray r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨hthr, hbr⟩ := br _ d e _ S Γ X r y hS hH hO hney
  obtain ⟨T₀, hT₀, hTS, hTall⟩ := hO (ray r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, Branch S r y β ∧ β I = actF γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', e3⟩ := hnear _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hthr I I_mem_Hc₂ _ (hS.stable γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ hok).1 a' hst).2.1
    rw [hc0, e0] at e2
    have e4 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) e3).2.2.2.1 γ
    rw [← sym_vectorAction_eq_act j2 γ _ (hH _ hq'), ← sym_vectorAction_eq_act j2 γ _ (hH _ hq)] at e4
    have e5 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.stable γ hγ _ hq'))).2 _ h2k e2).2.2.1 3 _ zero_le_three e4
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.stable γ hγ _ hq))).2 _ (by linarith) e5).2.1 _ hk3
  choose β γ hγ hβ hβI hβE using h1
  have h2 := fun i => (hbr _ (hβ i)).2
  choose per T hT hp0 hpX hper using h2
  have hM := fun i j => mon1 g (per i) (fun u => prV j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analyticOnNhd_branch_fst (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (prV j (a₀.β 0)) ∈ siegel g := hm _ h₀
  have hsa : ∀ v ∈ HS g, ∀ δ : Sp g, act δ.1 (sym v) ∈ siegel g := fun v hv δ => by
    rw [← sym_vectorAction_eq_act j2 δ v hv]
    exact ((j2 g).2.2.2 δ v hv).2.1
  have hok' : (a₀.map (prV false)).ok :=
    (((ch _ 0 a₀ hok).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, per, fun i => ⟨T i, hT i⟩, _, a₀.map (prV false), fun j => sym (prV j (a₀.β 0)),
    ⟨hind, hr, hney, hT₀, hβ, fun β' hβ' => ?_, hthr, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨hok', hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ hmQ hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I I_mem_Hc₂
    obtain ⟨δ, hδ, hmem⟩ := hTall _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (hbr _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [hβI, Equiv.symm_apply_apply, ← fibreAction_mul j2 _ _ _ (hH _ hq), actF_inv_actF₂ j2 _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ hok).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ hok').1 _ s1).1).2.1 ((a₀.map (prV false)).map (actV (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := hline t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (stp _ Unit Adj (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((stp _ Unit Adj (fun _ _ => True) k 1 _ _ (a₀.map (prV false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (actV δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ hok).1 _ hδ).2.1
    rw [hc0] at e2
    have e3 : Eqv (2 ^ k) (sym (prV j (a₀.β 0))) (sym (prV j (actV δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.stable δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, sym_vectorAction_eq_act j2 _ _ (hm _ h₀ j)] at e3
    exact (((E1 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ h2k e3).2.1 _
      (le_trans (by linarith) (hk3.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := hline ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (hrat m Q hQ hmQ)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := hrat 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← sym_vectorAction_eq_act j2 α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 n2)
  · have hI := (hβ i).2 I I_mem_Hc₂
    have e1 : Eqv (Real.exp V) (sym (prV j (a₀.β 0))) (sym (prV j (β i I).1)) := hE _ h₀ _ hI _ (hβE i) j
    have hsI : sym (prV j (β i I).1) ∈ siegel g := hm _ hI j
    have hp := (two_pow_mul_three_le_exp_and_sq_add_le_exp k (per i) V hVk (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ per i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((E1 _ (hs₀ j)).2.2.2 _ hsI).2 _ hV1 e1
    have hVV : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((E1 _ hsI).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have e3 := (((E1 _ hsI).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have e4 := (((E1 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ hVV (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le e3
      exact (((E1 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le hVV hV1) e4).2.1 _ hVW
    · have e2 := (((E1 _ hsI).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((per i : ℝ) - 2)]) hp)
      exact (((E1 _ (hs₀ j)).2.2.2 _ hb.1).2 _ hVV (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ hVW2
end SiegelZilberPink.SiegelHeightBound
end
