import Gln.GaussianModel.RankTwo.Points.Skew.GroundField
import Gln.GaussianModel.RankTwo.Points.Skew.RandomPointTests
import Gln.GaussianModel.RankTwo.Points.Skew.Hulls
import Gln.GaussianModel.RankTwo.Points.Skew.MaximumPrinciple
import Gln.GaussianModel.RankTwo.Points.Skew.Irreducible
import Gln.GaussianModel.RankTwo.MainComponent.Frames.ConstantGaussExponent.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.ConstantOnRows
import Gln.GaussianModel.RankTwo.Points.RandomPoints.FixedRatioExcess
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem
import Gln.GaussianModel.RankTwo.Points.Rows.Main
import Gln.GaussianModel.RankTwo.Points.Grid.RowBezoutBound

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField Component Grid

theorem Skew.pow_pair {P : Type} (w : Weight P) [w.IsMean] (φ : P → P → ℝ) {n} {j k : Fin n} (h : j < k) : (w.pow n fun y => φ (y j) (y k)) = w fun a => w (φ a) := by
  induction n with
  | zero => exact j.elim0
  | succ n i =>
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 h.ne_bot
    rw [Weight.pow_succ_apply]
    cases j using Fin.cases
    exacts [w.congr fun a => by simpa using w.pow_eval (φ a) k, by simp [i (Fin.succ_lt_succ_iff.1 h)]]

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y) (f : SitedFieldEmbedding S.const.lin F.K)

namespace Far

theorem drawMean_pair {n} (r : Fin n) {c c' : Fin n} (l : c < c') (φ : F.Pt → F.Pt → ℝ) : (drawMean F fun ω => φ (ω.pt n r c) (ω.pt n r c')) =
    F.lattice fun Λ => F.slope fun y => F.slope fun x => F.slope fun x' => φ (F.point Λ y x) (F.point Λ y x') := by
  rw [drawMean_apply F fun Λ y x => φ (F.point Λ (y r) (x c)) (F.point Λ (y r) (x c'))]
  refine Weight.congr _ fun Λ => .trans (Weight.congr _ fun y => ?_) (Weight.pow_eval _ _ r)
  exact Skew.pow_pair F.slope (fun x x' => φ (F.point Λ (y r) x) (F.point Λ (y r) x')) l

theorem still_grids [HasModels F] {A : F.Pt → F.K.Sub Unit} {Θ δ} (e : 0 ≤ δ)
    (h : (F.lattice fun Λ => F.slope fun y => F.slope fun x => F.slope fun x' => distMod Θ (A (F.point Λ y x)) (A (F.point Λ y x'))) ≤ δ) :
    F.grids.Still A Θ δ := eventually_grid_all fun _ _ _ n _ r c c' => by
  have k {c c' : Fin n} (l : c < c') := (drawMean_pair r l fun z z' => distMod Θ (A z) (A z')).trans_le h
  rcases lt_trichotomy c c' with l | rfl | l
  exacts [k l, by simpa, (Weight.congr _ fun _ => distMod_comm _ _).trans_le (k l)]

theorem HasVanishingRowGap.stillRows [HasModels F] (h : F.HasVanishingRowGap Y.toRules) : (F.sample R f).StillRows F.grids := fun m Θ p _ e =>
  ((h m Θ p).eventually_le_const e).mono fun r h => by
    simp only [Symmetry.act_member]; rw [rowGap] at h
    have := still_grids (Θ := Θ) (A := fun z => F.value Y.toRules z (m * .of 1 r)) e.le
    exact this h

theorem steady_of_definable {ι : Type} [Finite ι] {A : F.Pt → F.K.Sub ι} (d : F.limit.Definable A) : F.gauss.Steady A := F.gauss.steady_iff.2 fun X => by
  have l := F.isLimit_w.map₂ (Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i))
    fun i z k => F.gaussPt (fun _ => z.1) (fun _ => k) i
  have e : ∀ᶠ θ in 𝓝[>] 0, Red.depth θ = θ := eventually_nhdsWithin_of_forall fun _ => Red.depth_eq
  exact (l.tendsto_apply (f := fun θ z => excMod (Red.depth θ) X (A z)) (fun θ => (ValuedLimit.Definable.const X).measurable_excMod d (Red.depth_pos θ))
    (fun θ _ => (abs_of_nonneg (excMod_nonneg _ _ (Red.depth_pos θ).le)).trans_le (excMod_le_rk _ _ (Red.depth_pos θ)))
    fun z => (tendsto_excMod_zero X (A z)).congr' (e.mono fun _ e => by simp only [e])).congr' (e.mono fun _ e => by simp only [e]; rfl)

theorem steady_gauss : (F.sample R f).Steady F.gauss := fun _ _ p m _ _ C => steady_of_definable ((ValuedLimit.Definable.block (F.definable_value _) p m).image C)

variable {R f} in
theorem Carries.fibreMaximum {G : Grids F.K F.w} {Γ : G.Gauss F.gauss} (c : F.Carries Γ) (h : (F.sample R f).Maximum Γ) :
    (F.sample R f).FibreMaximum F.w F.gauss := by
  have r (s) : ((F.sample R f).plain s).rank = fun _ => (1 / 2) ^ s.card := funext fun _ => Sample.rank_plain _
  have b (s) : Γ.Bezout ((F.sample R f).plain s).kernel (F.w ((F.sample R f).plain s).rank * Member.degree s 0) := by
    simpa [r] using c _ _ (F.algebraic_plain F.typicalPt R f s)
  refine h.fibre (by simpa using (b 0).rowBound (by rw [r]; simp)) (fun s => ⟨Member.degree s 0, .of_forall fun t => ?_⟩) fun s A _ a => steady_of_definable ?_
  · simpa using (b (s.map (· * .of 1 t))).sees (by simp [r])
  obtain ⟨k, u, -, b⟩ := exists_prodKer (R := R) (f := f) s
  have (m : Member) : HasLim (F.value Y.toRules · m) := .of_on Y.countable fun _ => F.on_member ..
  have : HasLim fun z => Stable.prodKer S u (F.value Y.toRules z) := by unfold Stable.prodKer; infer_instance
  obtain ⟨g, -, e⟩ := sample_eq_iff.1 (b.trans a.symm)
  simp only [top_inf_eq] at e
  exact funext e ▸ .perm (.finsetSup (fun _ => (F.definable_value ..).perm _) _) g

variable {R f} in
theorem Embeds.irreducible [HasModels F] (e : F.Embeds R f) (h : (F.sample R f).IsGeneric F.w)
    (col : ∀ s, ∃ a, F.grids.swap.RowBound ((F.sample R f).plain s) a) : (F.sample R f).Irreducible F.gauss :=
  (e.isGeneric_gauss (Γ := F.gaussRows) h fun _ _ _ a => a.bezout.grids).irreducible fun s => exists_tendsto_len (col s).choose_spec

variable (F) in
structure IsSkew [HasModels F] : Prop where
  maximum : (F.sample R f).Maximum F.gaussRows
  fibre : (F.sample R f).FibreMaximum F.w F.gauss
  const : KeepsConst S f
  ranks : (F.sample R f).KeepsRanks F.w
  ranks_gauss : (F.sample R f).KeepsRanks F.gauss
  hulls : (F.sample R f).KeepsHulls F.w
  hulls_gauss : (F.sample R f).KeepsHulls F.gauss
  shares_gauss : (F.sample R f).KeepsShares F.gauss

end Far

theorem typical_preservesLatticeTests : ∀ᶠ F in typicalFar W, ∀ t ∈ Stable.countableTests S, (∀ a, (t.x a).1.isRight) → ∀ f, (F.sample R f).KeepsTest F.w t :=
  (eventually_countable_ball (Set.countable_range _)).2 fun t _ => eventually_imp_distrib_left.2 (Skew.typical_keepsTest R (scattered Y) (fun _ => limitEx_rate _) t)

theorem typical_isSkew {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.HasMembers Y] (same : ∀ p, Θ.primes.div p = W.primes.div p) :
    ∀ᶠ F in typicalFar W, ∀ [HasModels F] f, F.Embeds R f → (F.sample R f).IsGeneric F.w → F.IsSkew R f := by
  filter_upwards [typical_hasUnit Q same, typical_rowGap_tendsto_zero Y, typical_preservesLatticeTests R] with F ⟨_, u⟩ s t _ f e h
  have b : F.Carries F.gaussRows := fun _ _ _ a => a.bezout.grids
  have m := (s.stillRows R f).maximum F.gaussRows
  have c := u.keepsConst e
  have k (x m o) := t x m o f
  have g := e.isGeneric_gauss h b
  have n := b.fibreMaximum m
  exact ⟨m, n, c, h.keepsRanks c k, h.keepsRanks_gauss c k g n, h.keepsHulls c k, h.keepsHulls_gauss c k g n, h.keepsShares_gauss c k g n⟩

end RankTwoForms.Points
