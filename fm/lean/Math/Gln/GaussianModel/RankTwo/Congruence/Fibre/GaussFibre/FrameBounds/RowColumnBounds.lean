import Gln.GaussianModel.RankTwo.MainComponent.Frames.FarSurface
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Main
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.FrameBounds.BoundedLattice
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.FrameBounds.Subsequences
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.FrameBounds.BlockTransfer
import Gln.GaussianModel.RankTwo.Points.Ruled.Twist
import Gln.GaussianModel.RankTwo.Points.Skew.Main

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Planes Component Heights Filter Points
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [IsRich L] {W : AllFields τ L} {F : Far W} [Tensor Ω] [Complete Ω]
  {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K}

variable (F) in
def IsBounded (X : Samp F.K F.Pt) (a b : ℝ) : Prop :=
  ∃ (A : _) (_ : HasLim A) (φ σ : _), F.gauss.IsMeanExchangeable A ∧ Lines.HasDegrees A φ σ a b ∧ sampledSystem₂ ⊤ (φ.preimage <| A ·) = X ∧ F.gauss X.rank = σ

theorem IsBounded.algebraic {X a b} (h : IsBounded F X a b) : F.Algebraic F.gauss.ae X.kernel (F.gauss X.rank * b) := by
  obtain ⟨A, _, φ, σ, -, h, rfl, rfl⟩ := h
  exact Far.algebraic_samp_kernel_iff.2 (by simpa only [top_inf_eq] using h.preimage.1.mono le_sup_right le_rfl)

theorem columnRule (e : F.Embeds R f) (h : F.surface.Fits (F.sample R f)) {B V a} (r : Levels.Reflects F (Grid.levels W) R (sys ⊤ B))
    (x : S.spanning.Alg (sys ⊤ B)) (tilt : ∀ Λ ≥ 0, (S.height 1).tilt (sys ⊤ B) Λ ≤ a)
    (v : (F.sample R f).Evaluates F.w (sysOver S f (sys ⊤ B)) V) : Grid.ColumnRule F (Grid.levels W) V a := by
  refine r.columnRule x.over e h.generic v fun U u => ?_
  have eq : S.mirror.sysMap (sys ⊤ B) = sys ⊤ (S.mirror B) := by simp
  obtain ⟨-, formula, pos⟩ := Bases.Spanning.alg_sys.1 x
  have m : S.spanning.Alg (sys ⊤ (S.mirror B)) := Bases.Spanning.alg_sys.2 ⟨by simp, S.formula_mirror formula, by simpa [excess_of_ge₂ le_top] using pos⟩
  obtain ⟨A, _, b, -⟩ := exists_both_values h (S.mirror B)
  have rows := (e.rows h.generic F.carries (b := a) ⟨m.over, S.Formula.inf (S.formula_const m.over.source) m.formula,
    fun Λ l => by rw [← eq, Ruled.tilt_mirror]; exact tilt Λ l⟩ (evaluates_top b).isLattice).2.1
  replace b : (F.sample R f).Values F.w _ A := Tracks.of_le b ExactFrameFilter.ae_left
  rw [eq, sysOver_sys, show fnOver S f (⊤ : Ω.Sub Unit) = Fun.const F.K ⊤ by simp [← fnEmb_apply S f ⊤]] at u
  obtain ⟨A', _, b', rfl⟩ := Sample.evaluates_iff.1 u
  obtain ⟨⟨p, s, k⟩, p', s', k'⟩ := And.intro (Samp.exists_perm ⊤ A) (Samp.exists_perm ⊤ A')
  refine Grid.rowRule (g := p * p'⁻¹) rows (by simp only [Samp.mean_rank_sampled]; exact (h.generic.share_eq b' _).trans (h.generic.share_eq b _).symm)
    (by simp [s, s']) (le_antisymm (.trans (F.w.mono fun z => ?_) ((h.generic.mean_dist b b').trans (dist_self _)).le) (F.w.nonneg fun _ => dist_nonneg))
  rw [k, k', ← perm_mul, inv_mul_cancel_right, Emb.dist_eq]; simp

variable (S) in
structure Listed (B : Ω.Sub Unit) (a b : ℝ) : Prop where
  mem : B ∈ (exists_frame_list S).choose
  alg : S.spanning.Alg (sys ⊤ B)
  column : ∀ Λ ≥ 0, (S.height 1).tilt (sys ⊤ B) Λ ≤ a
  row : ∀ Λ ≥ 0, (S.height 0).tilt (sys ⊤ B) Λ ≤ b

theorem Listed.hasDegrees {B a b φ} {A : F.Pt → F.K.Sub Unit} [HasLim A] (h : Listed S B a b) (emb : F.Embeds R f) (fits : F.surface.Fits (F.sample R f))
    (reflects : Levels.Reflects F (Grid.levels W) R (sys ⊤ B)) (basis : IsBasis φ) (v : (F.sample R f).Values (F.surface.w + F.surface.g) (fnOver S f B) A)
    (rank : ∀ z, rk (A z) = rk B) : Lines.HasDegrees A φ (sys ⊤ B).rank a b := by
  have l := evaluates_top v
  refine ⟨basis.1, basis.up, basis.down, h.alg.over.pos, ?_, ?_, ?_⟩
  · simp [rank, excess_of_ge₂ le_top]
  · exact columnRule emb fits reflects h.alg h.column (l.of_le (ExactFrameFilter.ae_left (Q := F.sample R f) (𝓢 := F.surface)))
  simpa only [top_inf_eq] using Far.algebraic_samp_kernel_iff.1 <| (emb.algebraic (fun _ m => (Weight.ae_add_iff ..).2 m) (ExactFrameFilter.type_add fits) h.alg.over
    (S.Formula.inf (S.formula_const h.alg.over.source) h.alg.formula) h.row l.isLattice).mono (l' := F.typicalPt) (fun _ m => (Weight.ae_add_iff ..).1 m) le_rfl

variable (F R f) in
def IsListed (X : Samp F.K F.Pt) (a b : ℝ) : Prop := IsBounded F X a b ∧
  ∃ (B A φ : _) (_ : HasLim A), Listed S B a b ∧ IsBasis φ ∧ (F.sample R f).Values F.gauss (fnEmb S f B) A ∧ sampledSystem₂ ⊤ (φ.preimage <| A ·) = X

variable (R) [ValuedLimits] [HasCopies L] {Θ : Integers.Theta L} [Levels.Reciprocal Θ Y.toRules] [Levels.SmallExcess Y.toRules]
  (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem typical_listed : ∀ᶠ F in typicalFar W, ∀ B ∈ (exists_frame_list S).choose, Levels.Reflects F (Grid.levels W) R (sys ⊤ B) :=
  (eventually_countable_ball (exists_frame_list S).choose_spec.1).2 fun B _ => Levels.typical_reflects (Grid.levels W) R same (sys ⊤ B)

theorem typical_allCutsGainBounded (quadrics : HasQuadrics R) : ∀ᶠ F : Points.Far W in typicalFar W, ∀ [F.Principal], ∀ γ > 0, ∃ C, ∀ a b D : ℝ, 1 ≤ b → C * b ≤ a → a ≤ D →
    ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), ∀ᶠ r in atTop, ∀ B, Listed S B a b → AllCutsGainBounded F R B (.replicate ⌊D / δ⌋₊ (skew δ r).mirror) ((1 + γ) * a / D) γ := by
  filter_upwards [Far.typical_subsequenceFilter ((Lines.typical_wears R).and ((typical_listed R same).and ((Far.typical_fits (R := R) same).and quadrics)))] with F h _ γ p
  have all : ∀ᶠ s in F.subsequenceFilter, ∀ᶠ C in atTop, ∀ a b D : ℝ, 1 ≤ b → C * b ≤ a → a ≤ D → ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), ∀ᶠ r in atTop, ∀ B, Listed S B a b →
      (∃ f, s.far.IsGood R f) ∧ AllCutsGainBounded s.far R B (.replicate ⌊D / δ⌋₊ (skew δ r).mirror) ((1 + γ) * a / D) γ := by
    filter_upwards [h] with s ⟨lines, reflects, fits, f, good⟩
    have : s.far.Principal := ⟨fun _ => Far.Principal.out (F := F) _⟩
    obtain ⟨C, h⟩ := lines f γ p
    filter_upwards [eventually_ge_atTop C] with C' le a b D x y z
    refine (eventually_bind.1 (h a b D x (by nlinarith) z)).mono fun δ h => h.curry.self_of_nhds.mono fun r h B l => ⟨⟨f, good⟩, allCutsGainBounded_of_exists fun f good => ?_⟩
    obtain ⟨A, _, v, rank⟩ := exists_both_values (fits f good) B
    have : s.far.gauss.IsMeanExchangeable A := ExactFrameFilter.generic_values_condition (fits f good).gauss (Tracks.of_le v ExactFrameFilter.ae_right)
    exact ⟨A, ‹_›, Tracks.of_le v ExactFrameFilter.ae_right, fun φ basis => h A φ _ (l.hasDegrees good.embeds (fits f good) (reflects B l.mem) basis v rank)⟩
  obtain ⟨C, h⟩ := (eventually_of_frequently all.frequently).exists
  exact ⟨C, fun a b D x y z => (eventually_of_frequently (h.mono fun _ h => h a b D x y z)).mono fun δ h =>
    (eventually_of_frequently h).mono fun r h B l => allCutsGainBounded_of_frequently (h.mono fun _ h => h B l)⟩

theorem typical_supplied : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → F.surface.Fits (F.sample R f) → Supplied (Q := F.sample R f) F.surface (IsListed F R f) := by
  have list := (exists_frame_list S).choose_spec.2
  filter_upwards [typical_listed R same] with F reflects f emb fits a b a' b' ε pa pb la lb e
  have pick (n : ℕ × Finset (Sys Ω)) : letI η : ℝ := 1 / (n.1 + 1); ∃ N : _ × _, ExactFrameFilter.Absorbs (Q := F.sample R f) F.surface (![b, a] · + η) η n.2 N.1 N.2 ∧
      (1 - η) * (a * b * N.2) * F.w N.1.rank ≤ (N.1.map ValuedField.red).hull F.gauss (a * b * N.2) ∧ (a + η ≤ a' → b + η ≤ b' → IsListed F R f N.1 a' b') := by
    obtain ⟨B, m, κ, h⟩ := list ![b, a] (Fin.forall_fin_two.2 ⟨pb, pa⟩) (1 / (n.1 + 1)) ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩ n.2
    obtain ⟨A, _, v, rank⟩ := exists_both_values fits B
    obtain ⟨φ, basis, up, down, M, eq, pad, flat⟩ := h.exists_basis fits (F.steady_gauss R f) v rank (mul_pos pb pa).le fun _ => le_rfl
    refine ⟨(M, κ), pad, mul_comm b a ▸ flat, fun la lb => ?_⟩
    have listed : Listed S B a' b' := ⟨m, h.alg, fun Λ p => (h.tilt 1 Λ p).trans la, fun Λ p => (h.tilt 0 Λ p).trans lb⟩
    have deg := listed.hasDegrees emb fits (reflects B m) ⟨basis, up, down⟩ v rank
    refine ⟨⟨A, _, φ, _, ExactFrameFilter.generic_values_condition fits.gauss (Tracks.of_le v ExactFrameFilter.ae_right), deg, eq, ?_⟩, B, A, φ, ‹_›, listed, ⟨basis, up, down⟩, Tracks.of_le v ExactFrameFilter.ae_right, eq⟩
    simpa using F.gauss.eq_of_tendsto (f := M.rank) (tendsto_const_nhds (x := (sys ⊤ B).rank) |>.congr' <|
      (deg.preimage.2.filter_mono le_sup_right).mono fun z h => by simp [← eq, excess_of_ge₂ le_top, h])
  choose N pad flat bounded using pick
  have small {c : ℝ} (p : 0 < c) := (tendsto_fst (g := atTop (α := Finset (Sys Ω)))).eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)
  refine Tendsto.frequently (f := N) (l₁ := atTop ×ˢ atTop) (ExactFrameFilter.tendsto_pads.2 fun y ξ p t lt => ?_) (Eventually.frequently ?_)
  · filter_upwards [small p, eventually_all.2 fun i => small (sub_pos.2 (lt i)), tendsto_snd.eventually_ge_atTop t] with n l k sub
    exact ((pad n).mono l sub).mono_degree fun i => ⟨by fin_cases i <;> simp <;> positivity, le_sub_iff_add_le'.1 (k i)⟩
  filter_upwards [small e, small (sub_pos.2 la), small (sub_pos.2 lb)] with n l la lb
  have := (pad n).pos; have : 0 < F.w (N n).1.rank := (pad n).isAlg.pos
  exact ⟨le_trans (by gcongr) (flat n), bounded n (by linarith) (by linarith)⟩

end RankTwoForms.Congruence.Fibre
