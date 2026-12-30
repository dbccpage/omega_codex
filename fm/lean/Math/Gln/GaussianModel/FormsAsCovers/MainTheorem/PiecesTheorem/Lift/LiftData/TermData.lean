import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.MapsOntoFaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.Faces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.FiniteTestHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.EmptyBase

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed

local notation "Cv" => Grand.Limit.IsConvex

open Products.Generic (relations)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {h : Ready E} {ν ν' : Mult ι} {g : Products.Lat.Point}
variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} {inf : rows.Infinite} {J : Job h ν ν'} {κ : Type} [Fintype κ] {θ γ : ℝ} {D α b : ℕ} {n : ι} {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i}
  {Φ : Floor H f home 𝔽} {C : ℕ → ℕ} {e : Products.Lat.Point} {s t : ℚ≥0}

def Job.Data.IsLow (T : J.Data z count apart inf κ θ γ D α b n Φ) (g : Products.Lat.Point) (j k : ℕ) (z₀ u Z Ψ : Deg H) (β₁ : ℕ) : Prop := letI N := Φ.sites z count apart inf
  ∃ (ν : Deg H → ℕ) (R : ∀ a : Deg H, Cv a.1 → N.Row T.bed.L (a + (j • Φ.baseComparison₃.deg 1 + Prime.Ends.corner F g n (Φ.baseComparison₃.legs true))) (ν a)) (β : ℕ) (y : _), k * β ≤ β₁ ∧
    Sites.IsSuited z₀ Z Ψ R β ∧ (Sites.inner R).genericCone.IsRegular ∧ ((Sites.inner R).allPoles N.splits).Mem (Ψ - z₀) y ∧ Sites.IsOpen u R

set_option maxHeartbeats 800000 in
theorem Job.eventually_low (J : Job h ν ν') (pos : 0 < g .fast) : ∀ᶠ n in F.𝒰, ∀ {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i} {Φ : Floor H f home 𝔽} {D α b C inf}
    (T : J.Data z count apart inf κ θ γ D α b n Φ) (_ : Φ.Fits F z count apart inf C n α (J.β n) J.L.f) {j k β₀ β₁ : ℕ}
    {G : Summit.Main.Given} {𝒞 : Summit.Main.Choices G} {a π} {supportCondition : Strong.ConcaveBand 𝒞 a} {z₀ Z Ψ : Deg H} (_ : supportCondition.Suits X π z₀ Z Ψ) (opens : supportCondition.Opens X π z₀ Ψ)
    (_ : Strong.Below X (Φ.baseComparison₃.deg 1) ((𝒞.fast + 𝒞.slow) ∘ π))
    (_ : ∀ i, supportCondition.wanted i ∘ π ⊔ 0 ∈ Deg H ∧ -(supportCondition.wanted i ∘ π) ⊔ 0 ∈ Deg H → Sites.IsPositive (Φ.sites z count apart inf) (supportCondition.wanted i ∘ π)) {Ω : Type} [OpField Ω]
    {ψ : Φ.U.F →ₒ Ω} (_ : Yoneda.Plane Φ.Λ.exchange ψ Φ.baseComparison₃.reserved), (home.ground z count apart).Cell tripleUltrafilter →
    (∀ {ν : Deg H → ℕ} {o} {R : ∀ a : Deg H, Cv a.1 → (Φ.sites z count apart inf).Row T.bed.L (a + o) (ν a)} {𝓑 Ψ β}, (Sites.inner R).IsLean 𝓑 → Sites.IsSuited z₀ Z Ψ R β →
      Sites.IsSuited z₀ Z Ψ R β₀) → k * β₀ ≤ β₁ → ∀ ⦃e : Deg H⦄ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → e.1 = x • 𝒞.fast ∘ π + y • 𝒞.slow ∘ π → T.IsLow g j k z₀ opens.choose Z (Ψ + e) β₁ := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp J.large).eventually_ge_atTop (J.L.f / g .fast : ℝ)]
    with n late _ home Φ _ _ _ _ _ T fits j k β₀ β₁ _ _ _ _ _ z₀ Z Ψ suits opens below positive _ _ _ plane cell tune large e x y x0 y0 eq
  have high : Cv (j • Φ.baseComparison₃.deg 1 + Prime.Ends.corner F g n (Φ.baseComparison₃.legs true) - Φ.baseComparison₃.deg 1).1 := by
    rw [add_sub_assoc]
    exact Limit.Divisors.add_mem ((convex P).Convex.nsmul_mem (Φ.baseComparison₃.isConvex zero_le_one) j)
      (corner_high (T := Φ.baseComparison₃) g fits.fast (by simpa only [Nat.cast_zero, Nat.cast_one] using (fits.same 0 1).2.1) pos late)
  obtain ⟨_, R, bed⟩ := T.bed.exists_isBaseLattice_of_convex high
  have := T.bed.E.plain.space; have regular := Sites.isRegular plane R fits.clears T.bed.E.regular bed.cvx
  have lean : (Sites.inner R).IsLean ⊥ := Sites.isLean R T.bed.E.regular bed.cvx bed.big bed.thick regular T.bed.off fun _ _ m => ⟨1, (Submodule.mem_bot ℚ).1 m ▸ Strong.monomial_one _⟩
  obtain ⟨β, suit⟩ := (suits cell bed lean positive below).exists
  obtain ⟨suit, _, -, root⟩ := suit x0 y0 eq
  exact ⟨_, R, β₀, _, large, tune lean suit, regular, root, opens.choose_spec.2.2 bed lean positive⟩

set_option maxHeartbeats 1600000 in
theorem Job.Data.exists_setting (T : J.Data z count apart inf κ θ γ D α b n Φ) (eq : J.g = g + e ∧ e .slow = 0) (r : Presented ((E.pow ν').pow ν)) (same : J.N₀ = relations r s t) {j : ℕ}
    (am : ∀ x ∈ Prime.Ends.shifts r s t n, Cv (j • Φ.baseComparison₃.deg 1 + Prime.Ends.corner F g n (Φ.baseComparison₃.legs true) + x).1)
 {σ : Bool → Interior.Sect (E.Y n) H} (nef : ∀ i, Cv (σ i).e.1)
    (le : T.V.odd.ker (σ false) ≤ T.V.odd.ker (σ true)) (I : ∀ i, Interior.Face (j • Φ.baseComparison₃.deg 1 + Prime.Ends.corner F g n (Φ.baseComparison₃.legs true)) (T.V.odd.ker (σ i)) (Φ.sites z count apart inf))
    {z₀ u Z Ψ : Deg H} {k β₁} (deep : T.IsLow g j k z₀ u Z Ψ β₁) (cell : (home.ground z count apart).Cell tripleUltrafilter)
    (moves : Rate.Moves (X.self.all.deg H) .univ × Rate.Moves ((E.Y n).all.deg H) .univ) [Algebra ℚ (Op (home.tame z count apart).L)]
    [∀ (c : (home.ground z count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {v : Deg H} {N L : ℕ} (ample : Transport.IsAmple (X.self.all.rich H) v) (ne : ∀ j : ℕ, v + j • Ψ ≠ 0)
    (wall : Cv u.1 ∧ Cv (Ψ - u).1 ∧ Cv (u - Z).1) (long : N ≤ L ∧ d < L ∧ Summit.Far.Lift.huge d ≤ L) (pos : 0 < N ∧ 0 < k) : ∃ S : Prime.Lift.Setting T.V.poles u Z Ψ v N,
      ((∀ m, S.D.n' m = k * S.D.n m ∧ S.D.n' m ≤ β₁ * (m + 1) ∧ S.D.w m + 1 = L * (β₁ * (m + 1))) ∧ (∀ i, S.R i = (I i).inner) ∧ S.corner = F.deg e n) ∧ (∀ i, letI a := Prime.Lift.steps d i • v; Products.Lat.Divides (E.Y n) (S.x i) a (d • a.1)) ∧
      (∀ s ∈ Transport.injective X.self H, S.T.ev s ∈ Transport.injective X.self H) ∧ ∀ {a b : Deg H} {s δ}, Joins a b (fun _ => s) →
        Mx.rk ((S.R false).act (a + S.corner) (b + S.corner) fun _ => s) - Mx.rk ((S.R true).act (a + S.corner) (b + S.corner) fun _ => s) ≤ δ → Prime.Lift.NearlyAnnihilatesKer a b s S.π δ := by
  obtain ⟨_, R, β, _, large, suit, regular, root, chart⟩ := deep
  obtain ⟨link⟩ := T.nonempty_linked eq le (I false) (I true)
  have less (m) : k * (β * (m + 1)) ≤ β₁ * (m + 1) := by grw [← mul_assoc, large]
  obtain ⟨𝔻, depth, deeper, pole'⟩ := Prime.Lift.exists_depths (W := Z) ample wall.1 wall.2.1 ne ⟨suit.dom.1, suit.dom.2⟩ ⟨1, by rw [one_smul]; exact wall.2.2⟩ long pos.1
    (n := fun m => β * (m + 1)) (fun _ => Nat.le_mul_of_pos_left _ pos.2) less fun m => (Nat.mul_pos pos.2 (Nat.mul_pos suit.pos m.succ_pos)).trans_le (less m)
  choose x divides w mem val using fun i => exists_rooted (Y := E.Y n) (v := (Prime.Lift.steps d i • v).1) (Products.Rough.convex_nsmul 𝔻.nef _)
  obtain ⟨site, full, pole, poles, weak, _, halves, even⟩ := Yoneda.exists_setting T.bed (h.taut_pow ν ν' n) (((E.pow ν').pow ν).isTame.regular n) (same ▸ Prime.Ends.isTied_relations r s t n)
    (.inl rfl) (Prime.Ends.finite_shifts r s t n) am I nef link (u := j • Φ.baseComparison₃.deg 1) (Products.Rough.convex_nsmul (Φ.baseComparison₃.isConvex zero_le_one) j) (by rw [← corner_eq (J := J) (n := n) eq]; abel) suit regular root
    chart cell (home.isRoomy z count apart) moves 𝔻 depth (x := x) (fun i l => val i l ▸ Diagonal.PartialClassEmbedding.ground_mem _ (mem i l)) T.V.poles
  exact ⟨{ D := 𝔻, R := (I · |>.inner), corner := _, cv := F.convex_deg e n, site, q := _, π := link.π, eq := rfl, full, y := _, pole, poles, weak, x, halves, T := _, moves
           sec := fun i l => val i l ▸ Diagonal.PartialClassEmbedding.ground_mem _ (mem i l), roomy := home.isRoomy z count apart }, 
    ⟨fun m => ⟨by simp only [depth, deeper], (congrFun deeper m).trans_le (less m), pole' m⟩, fun _ => rfl, rfl⟩, divides, even, link.dies⟩

end FormsAsCovers.Summit.Prime.Term
