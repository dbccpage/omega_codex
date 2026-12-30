import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.InteriorLayout
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.TermData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.EdgeHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.InteriorFaces

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Term.Stand
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed
open Products.Generic (relations)
open Products.Lat (grid)
open FormsAsCovers.Close (flow)

open Interior (Sited View Face value)
open Transport (Dom IsAmple)

local notation "Cv" => Grand.Limit.IsConvex

attribute [local instance] Settled.field

variable (d n₀ : ℕ) [NeZero d] [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)]

set_option maxHeartbeats 3200000 in
theorem exists_testedTerm_bound (N₀ o T q K L R : ℕ) (few : L ⊔ Summit.Generic.reach d ≤ K) : ∃ M : ℕ, ∃ c > (0 : ℝ), ∀ {P : Type} [Limit.Divisors P] {H}
    {ι P₀ : Type} {X : Model P d} {F : Products.Lat.Frame ι X H} {E : Stage F} {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {𝔽 : GaussianFoundations.Flow} {𝓦 : Integers.Cover (thetaCode 𝕃) 𝔽}
    {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} [FormsAsCovers.Graph.Meets 1 P₀] {𝕎 : Counted P₀} {A : 𝕎.Atlas} {pull} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {𝕊 : Settled i₀ κ₀ E}
    {𝒮 : Stand A pull towerLevels 𝕊} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} (x : Query.Task place) {I D₁ D₂ z₁ z₂ β} (Z : Sited I 𝒮.π D₁ D₂ z₁ z₂ β x.toSpot) {J N k : ℕ},
    Z.place = place x.toSpot → I.N = N₀ → M ≤ I.M → I.θ₁ ≤ 1 ∧ I.θ₂ ≤ 1 → J ≤ N ∧ d < N ∧ Summit.Far.Lift.huge d ≤ N → 0 < J ∧ 0 < k →
    ∀ᶠ n in F.𝒰, ∀ {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart} [Algebra ℚ (Op (𝒮.home.tame w.zone count apart).L)]
      [∀ (c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {l} (t : 𝒮.TestedTerm w count apart x l) {z₀ z W Φ : Deg H} {β}, letI Λ := Z.f.layout
      t.n = n → t.T.IsLow x.g t.steps k z₀ z W Φ β → (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter → Rate.Moves (X.self.all.deg H) .univ × Rate.Moves ((𝕊.stage.Y t.n).all.deg H) .univ →
      IsAmple (X.self.all.rich H) (value t.n Λ.g) → (∀ j : ℕ, value t.n Λ.g + j • Φ ≠ 0) → Cv z.1 ∧ Cv (Φ - z).1 ∧ Cv (z - W).1 →
      ∃ (eq : (x.job 𝒮.late).g = x.g + Z.B.corner Z.f.b ∧ Z.B.corner Z.f.b .slow = 0), ∀ {C} (fits : t.Φ.Fits F w.zone count apart t.inf C t.n t.steps ((x.job 𝒮.late).β t.n) (x.job 𝒮.late).L.f),
        ∃ late am, letI V := t.T.view (s := 𝒮.𝒬.s) (t := 𝒮.𝒬.t) fits eq late x.r rfl t.steps am
        ∃ (faces : Z.B.Faces V) (S : Prime.Lift.Setting t.T.V.poles z W Φ (value t.n Λ.g) J),
          (∀ m, S.D.n' m = k * S.D.n m ∧ S.D.n' m ≤ β * (m + 1) ∧ S.D.w m + 1 = N * (β * (m + 1))) ∧
          ((∀ i, S.R i = faces.inner i) ∧ S.corner = F.deg (Z.B.corner Z.f.b) t.n) ∧ (∀ s ∈ Transport.injective X.self H, S.T.ev s ∈ Transport.injective X.self H) ∧
          Λ.Holds o T q K L R c V faces S.x (value t.n Λ.v) (value t.n Λ.e) (value t.n Λ.g) (value t.n Λ.base) ∧ ∀ {a b : Deg H} {s δ}, Joins a b (fun _ => s) →
            Mx.rk ((S.R false).act (a + S.corner) (b + S.corner) fun _ => s) - Mx.rk ((S.R true).act (a + S.corner) (b + S.corner) fun _ => s) ≤ δ → Prime.Lift.NearlyAnnihilatesKer a b s S.π δ := by
  obtain ⟨M, c, c0, holds⟩ := Interior.exists_holds d N₀ o T q L R
  refine ⟨M + 1, c, c0, ?_⟩
  rintro P _ H ι P₀ X F E _ _ _ _ _ _ _ _ _ _ _ _ _ 𝕊 𝒮 place x I _ _ z₁ _ _ Z J N k same rfl large small long pos
  have room := Z.f.layout.room
  let Λ : Z.B.Layout I.k I.T I.A M := { Z.f.layout with room := by grw [Nat.le_of_succ_le large]; exact room }
  have more (n) : Cv (Interior.term n Λ.ξ - Interior.term n Z.B.ν₁).1 := by
    obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 (show 0 < (I.A * 2 ^ 𝒮.π.Δ.i + Z.f.s) * I.k by have := Z.f.pos.2.1; have : 0 < I.A := (by omega); positivity)
    rw [show Λ.ξ = Z.B.ν₁ + (Z.B.ν₂ + Z.κ + j • Z.f.ν) from (smul_smul ..).trans (by rw [e, Z.twist.1]; module), map_add, add_sub_cancel_left]; exact Interior.convex_term ..
  have eq : (x.job 𝒮.late).g = x.g + Z.B.corner Z.f.b ∧ Z.B.corner Z.f.b .slow = 0 := by rw [← Z.corner.1, same]; exact ⟨rfl, by simp [grid]⟩
  filter_upwards [holds Λ Z.f.pos.2.1 (pos_of_mul_pos_right Z.unit_pos zero_le) x.given.1 small.1 small.2 few more,
    eventually_ample x.r x.given.1 x.given.2.2.1 x.given.2.2.2 Z.place.tiny.1 Z.place.ample,
    (tendsto_natCast_atTop_atTop.comp (x.job 𝒮.late).large).eventually_ge_atTop ((x.job 𝒮.late).L.f / x.g .fast : ℝ)] with n holds ⟨θ, θ0, shifts⟩ late
  rintro w _ _ count apart _ _ _ t z₀ z W Φ _ rfl low cell moves ample ne wall
  refine ⟨eq, fun fits => ?_⟩
  have am (y m) := Job.Data.ample_raised (J := x.job 𝒮.late) fits θ0 x.given.2.1 (shifts y m)
  refine ⟨⟨x.given.1 _, late⟩, am, ?_⟩
  let V := t.T.view (s := 𝒮.𝒬.s) (t := 𝒮.𝒬.t) fits eq ⟨x.given.1 _, late⟩ x.r rfl t.steps am
  have faces : Z.B.Faces V := fun _ => View.IsTrue.interior (V := V) ⟨t.T.bed.bed.pencils, t.T.V.taut,
    ((Yoneda.isFed (((𝕊.stage.pow 𝒮.𝒬.ν').pow 𝒮.𝒬.ν).isTame.regular t.n)).quot _).multiple t.T.V.multiple t.T.V.taut.1, let ⟨_, _, _, _, _, k, _⟩ := low; k.bed.base⟩ _
  obtain ⟨S, ⟨depths, same⟩, divides, halves, dies⟩ := t.T.exists_setting (σ := (1 * Z.B.σ · t.n)) eq x.r rfl (fun y m => (am y m).nef) (fun i => by
    rw [one_mul]; exact (Interior.Box.Allows.low (B := Z.B) (i := i) (x := 0) (.inl ⟨by omega, rfl⟩) t.n).1) (by simp only [one_mul]; exact t.T.V.odd.ker_le) faces low cell
    moves ample ne wall long pos
  have key := holds V faces t.T.V.onto t.T.V.isBed.2.2.1 t.T.V.isBed.2.2.2 (by have := (am 0 (.inl rfl)).nef; rwa [add_zero] at this) divides
  exact ⟨faces, S, depths, same, halves, ⟨key.1, key.2, key.3, key.4, key.5⟩, dies⟩

end FormsAsCovers.Summit.Prime.Term.Stand
