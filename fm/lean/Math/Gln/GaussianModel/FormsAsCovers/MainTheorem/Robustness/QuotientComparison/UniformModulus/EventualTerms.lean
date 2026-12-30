import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.OneTerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.AlmostRegularBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.AbstractTerms

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Summit.Main.AssembledFrameData
open Filter Topology Choices GaussianFoundations.Laurent Grand Grand.Variety
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Prime.Term (TestConstants Query Floor)
open Prime.Rays (IsLow Likens)
open Robustness.Covers (Cvx)
attribute [local instance] Prime.Settled.field
variable {G : Given} {C : Choices G} [C.HasGrids] {𝔸 : C.base.counted.Atlas} {Q H} {F : C.Frame Q H} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η}
  {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {δ : Dials} {m : ℝ} {P : 𝔅.Placing δ m} {S : C.Shared 𝔸} {s : ℚ} {w : Prime.Weight C.Λ} {rows shared : Set Site}
  {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {ρ ι : Type} [Fintype ρ]
open Summit.Prime Prime.Strong Prime.Inner.Folding Prime.Term

theorem isBig_deg (full : F.frame.IsFull) (n) : C.top.IsBig (F.frame.deg 1 n) := by
  obtain ⟨⟨N0, N'0, c0⟩, ⟨R, -, R0, round⟩, _, -, edge⟩ := And.intro (F.pos n) (And.intro F.round F.edge_le)
  have big := F.frame.big.smul c0
  have rest : F.c n • H.1 ≤ (F.frame.rest n).1 := F.rest n ▸ le_add_of_nonneg_left (add_nonneg (F.pad.nonneg _).1 (smul_nonneg N0.le (F.pad.nonneg _).2))
  have pos : ∀ i, 0 ≤ (F.frame.dir i n).1
    | .one => (full.nonneg n).1 | .two => (full.nonneg n).2.1 | .slow => (full.nonneg n).2.2 | .rest => big.nonneg.trans rest
    | .fast => le_of_le_of_eq (smul_nonneg (mul_pos legUnit_pos N'0).le fun _ => Chain.z_nonneg _) (F.fast n).symm
    | .round => le_of_le_of_eq (add_nonneg (fun _ => add_nonneg (R0 _) (mul_nonneg N'0.le (C.classes.near.nonneg _))) (smul_nonneg N'0.le (edge _).1.2)) (round n).symm
  have le : F.c n • H.1 ≤ (F.frame.deg 1 n).1 := rest.trans <| by
    simpa [Products.Lat.Frame.deg] using! Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ .rest)
  exact ⟨F.frame.convex_deg 1 n, big.nonneg.trans le, big.3.trans_le ((Model.Effective.of_nonneg (sub_nonneg.2 le)).vol_le big.convex (F.frame.convex_deg 1 n))⟩

theorem Placing.Term.IsThin.mono {x} {t : P.Term S s w count apart x} {D V V' θ θ' ε} (k : t.IsThin D V θ ε) (p : V ≤ V') (q : θ' ≤ θ) : t.IsThin D V' θ' ε := fun _ _ _ _ cv r le each =>
  (k cv r le each).imp fun _ k => k.mono le.1 (fun Z m => one_smul ℝ Z ▸ Inner.Poles.isConvex _ ((each Z m).1 1 zero_le_one).choose_spec) p q

variable (S s w count apart) in
theorem exists_thin (full : F.frame.IsFull) (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) (D : ℝ) (x : Query.Task P.place) :
    ∃ V > 0, ∃ 𝓢 ∈ F.frame.𝒰, ∀ ε > 0, ∃ θ > 0, ∀ t : P.Term S s w count apart x, t.n ∈ 𝓢 → t.IsThin D V θ ε := by
  generalize eq : D * (2 ^ π.Δ.i : ℕ) + P.k x.toSpot = k
  obtain ⟨K, ⟨V, 𝓢, mem, all⟩, large⟩ := ((Job.eventually_isThin F (ground g) S.B w.symmetries 𝔅.𝕊 (x.job 𝔅.late) (x.given.1.add _) (isBig_deg full)).and (eventually_ge_atTop (2 * |k|))).exists
  refine ⟨max 1 V, by positivity, _, inter_mem mem ((P.place x.toSpot).tiny.1 1 one_pos), fun ε ε0 => (all ε ε0).imp fun θ => .imp_right fun all t m =>
    Placing.Term.IsThin.mono (V := V) (fun 𝓩 r p g cv r0 le each => all t.n m.1 t.T cv t.flows t.fits c r0 ⟨le.1, ?_⟩ each) le_sup_right le_rfl⟩
  have step : Cvx (F.frame.deg 1 t.n - F.frame.deg (Products.Steps.tick .one π.q 1) t.n) := F.frame.convex_le (fun i => by
    cases i <;> simp [Products.Lat.Dir.by, Nat.cast_inv_le_one]) _
  have ch : Cvx (P.tick x t.n) := Weak.isConvex_of_ample ((x.job 𝔅.late).ample t.n).2.1
  refine (((le.2.add (ch.smul (sub_nonneg.2 (le_abs_self k)))).add ((step.add m.2.2).smul (abs_nonneg k))).add ((Cvx.of (F.frame.convex_deg 1 t.n)).smul (sub_nonneg.2 large))).congr ?_
  rw [eq, show P.tick x t.n = F.frame.deg (Products.Steps.tick .one π.q 1) t.n + (P.place x.toSpot).e t.n from (x.job 𝔅.late).step _]; module

theorem exists_low (roomy : P.IsRoomy) {v : Deg H} (low : ∀ᶠ n in F.frame.𝒰, IsLow (2 ^ π.Δ.i • F.frame.deg (Products.Steps.tick .one π.q 1) n) ((2 : ℝ) • v) 1) (x : Query.Task P.place) :
    ∃ γ : ℕ → ℝ, ∀ᶠ n in F.frame.𝒰, 0 < γ (F.L n) ∧ ∀ c ∈ Set.Icc 0 (γ (F.L n)), IsLow (2 ^ π.Δ.i • P.tick x n) (v + c • FormsAsCovers.Tests.Space.polar H) 1 := by
  obtain ⟨⟨α, α0, round⟩, β, strict⟩ := And.intro (P.places x.toSpot).round (roomy.strict x.toSpot)
  refine ⟨fun L => min (α L / 2) (β L), ?_⟩
  filter_upwards [low, round] with n ⟨⟨cv, less⟩, pos, le⟩ round
  refine ⟨lt_min (half_pos (α0 _)) (strict n).1, fun c ⟨c0, l⟩ => ?_⟩
  rw [show P.tick x n = F.frame.deg (Products.Steps.tick .one π.q 1) n + (P.place x.toSpot).e n from (x.job 𝔅.late).step _]
  obtain ⟨⟨ce, e0⟩, -, above⟩ := And.intro ((P.place x.toSpot).tiny.2 n) (strict n)
  have one : 1 ≤ 2 ^ π.Δ.i := Nat.one_le_two_pow
  generalize 2 ^ π.Δ.i = k, F.frame.deg (Products.Steps.tick .one π.q 1) n = h, (P.place x.toSpot).e n = e at *
  refine ⟨⟨((cv.smul one_half_pos.le).add (Cvx.polar.smul c0)).congr, ((((less.add round).add ((Cvx.of ce).smul k.cast_nonneg)).smul one_half_pos.le).add
    (Cvx.polar.smul (sub_nonneg.2 (l.trans inf_le_left)))).congr⟩, fun p => ?_, fun p => ?_⟩
  · have := pos p; change 0 ≤ v.1 p + c * H.1 p; dsimp at this; linarith only [this, mul_nonneg c0 (F.frame.big.nonneg p)]
  have := (mul_le_mul_of_nonneg_right (l.trans inf_le_right) (F.frame.big.nonneg p)).trans ((above p).trans (le_mul_of_one_le_left (e0 p) (Nat.one_le_cast.2 one)))
  replace le : 2 * v.1 p ≤ 1 * k • h.1 p := le p
  change v.1 p + c * H.1 p ≤ 1 * k • (h.1 p + e.1 p)
  rw [nsmul_eq_mul] at le ⊢; linarith only [this, le, show 0 ≤ 2 * v.1 p from pos p]

variable (𝔅 w) in
theorem exists_taken : ∃ (rows shared : Set Site) (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared), rows.Infinite ∧ shared.Infinite ∧
    letI T := (Yoneda.spectators (𝔅.home.ground w.zone count apart)).1 ⁻¹' (rows ∪ shared); T.Infinite ∧ T ⊆ Robustness.Degrees.taken := by
  obtain ⟨rows, _, count, apart, inf, -⟩ := exists_sites
  have up {T : Set Site} (k : T.Infinite) := k.image GaussianFoundations.TestsBoundedBy.even.injective.injOn
  obtain ⟨T, sub, few, many⟩ := (up (up (up (Set.infinite_range_of_injective GaussianFoundations.TestsBoundedBy.even.injective)))).exists_subset_countable_infinite
  obtain ⟨J, same, (range : Set.range J = rowsᶜ)⟩ : ∃ J, (Yoneda.spectators (𝔅.home.ground w.zone count apart)).1 = J ∧ Set.range J = rowsᶜ := ⟨_, rfl, (Yoneda.spectators _).2⟩
  refine ⟨rows, J '' T, (count.mono Set.subset_union_left).union (few.image _), Set.subset_compl_iff_disjoint_left.1 (range ▸ Set.image_subset_range ..), inf, many.image J.injective.injOn, ?_⟩
  have e : J ⁻¹' (rows ∪ J '' T) = T := Set.ext fun t => (or_iff_right (range.le ⟨t, rfl⟩)).trans J.injective.mem_set_image
  rw [← e] at many sub; subst same; exact ⟨many, sub⟩

theorem at_index {T : Type*} {l : Filter ι} {p : ι → Prop} {q : ι → T → Prop} (idx : T → ι) (h : ∀ᶠ n in l, p n) (k : ∀ t, p (idx t) → q (idx t) t) : ∀ᶠ n in l, ∀ t, idx t = n → q n t :=
  h.mono fun _ x t e => by subst e; exact k t x

set_option maxHeartbeats 3200000 in
theorem eventually_polar (x : Query.Task P.place) {few k r} {α : ℝ} (many : shared.Infinite) (le : few + few ≤ letters) (η0 : 0 < η) (pole : ℕ → Fin few → Deg H)
    (below : ∀ L i, Below C.top (beforeFlow C) (pole L i)) : ∀ᶠ n in F.frame.𝒰, ∀ t : P.Term S s w count apart x, t.n = n → ∀ (u) (a : Fin few → _),
    (∀ i, (t.T.V.G.under (.root _)).IsFraction (t.T.V.poles.under (.root _)) {0, pole (F.L n) i} (a i) ∧ Lies (rows ∪ shared) (a i)) →
    Prime.Decide (𝔅.home.tame w.zone count apart) (fun _ : Unit => t.T.V.plain t.T.V.poles) (fun _ => u) (fun _ => a) (2 * (2 * η)) α k {()} r → ∀ β ≥ α,
      ∃ a : Fin letters → _, (∀ i, a i ∈ t.T.V.letters t.T.V.poles ∧ Lies (rows ∪ shared) (a i)) ∧
        Prime.Decide (𝔅.home.tame w.zone count apart) (fun _ : Unit => t.T.V.plain t.T.V.poles) (fun _ => u) (fun _ => a) (2 * η) β k {()} r := by
  refine at_index (fun t : P.Term S s w count apart x => t.n) (Job.eventually_polar F (ground g) S.B w.symmetries 𝔅.𝕊 (x.job 𝔅.late) (P.slow x.toSpot) below) fun t all u a each decide β large => ?_
  have := all t.T (a := a) t.flows t.fits ⟨many, le, (mul_pos two_pos η0).le, t.few⟩ each @decide
  exact this.imp fun _ => .imp_right fun k => @Decide.weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _ @k le_rfl large

end FormsAsCovers.Summit.Main.AssembledFrameData
