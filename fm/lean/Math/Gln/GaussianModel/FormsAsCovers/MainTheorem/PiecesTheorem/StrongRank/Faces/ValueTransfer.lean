import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.GroundRingTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.FaceValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.Twists

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open Filter GaussianFoundations.Laurent
open FormsAsCovers.Summit.Prime.Lift (IsTurned Setting)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F}
  {𝕊 : Products.Generic.Site E} {n : ι} {V : View 𝕊 n} [Algebra ℚ (Op V.A.L)] [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {N N' K : ℕ} {Θ : Strong.Ray X.self H N}
  {Θ' : Strong.Ray X.self H N'} {c : V.B.Cell tripleUltrafilter} {Q : Inner (E.Y n) H V.A} {poles : Q.Poles V.Z.splits} {z W g : Deg H} {I : Lift.Sizes}

omit [Algebra ℚ (Op V.A.L)] [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] in
theorem centre_mono {t v o T q K x p c Ξ δ η} (k : Lift.IsCentre Q t v o T q K x g p c Ξ δ) (le : δ ≤ η) : Lift.IsCentre Q t v o T q K x g p c Ξ η :=
  { k with
    ray := fun n m => (k.ray n m).imp (IsRound.mono · le) (.imp fun _ => .imp_right (le_trans · le))
    tight := fun a m n o => (k.tight a m n o).imp (.imp fun _ => .imp_right (le_trans · le)) (le_trans · le)
    spans := fun a m s => le_trans (k.spans a m s) le }

variable (V Θ c) in
def View.TestValueConditions (U : Products.GradedSubmodules V.M) (p : Products.Lat.Point) (u row : Deg H)
    (s : Summit.Generic.Test (X.self.all.axes H)) (o : Deg H) (ρ v e : ℝ) : Prop := Transport.IsAmple ((E.Y n).all.rich H) u ∧
  V.FaceValueNear Θ c U p u row (s.shifted (E.Y n) o) ρ v e

theorem View.FaceValueNear.worths {U p u row s t k b o a} {ρ v e e' : ℝ} (h : V.FaceValueNear Θ c U p u row (fun _ _ _ _ Q => k * Summit.Generic.Test.shifted t (E.Y n) a Q) ρ v e)
    (turned : IsTurned X Θ.W.1 Θ.z s t k b) (sum : b + o = a) (pos : 0 ≤ Θ.W.1) (am : Transport.IsAmple ((E.Y n).all.rich H) u) (le : e ≤ e') : V.TestValueConditions Θ c U p u row s o ρ v e' :=
  ⟨am, fun J => (h J).mono fun m worth _ Q cast near => by
    have := turned.eq ⟨Θ.le.1, pos⟩ (am.add (nsmul_mem (by exact Θ.cvx) _)) near.1 o
    rw [sum] at this; exact (congrArg (|· - v|) this).trans_le ((worth cast near).trans le)⟩

theorem View.TestValueConditions.setting {U p u row s} {h a o x : Deg H} {ρ v e δ : ℝ} (k : V.TestValueConditions Θ c U p u row s (o - x) ρ v e) (S : Setting poles z W Θ.Φ g K) {i} {J : Face V.o U V.Z}
    (face : S.R i = J.inner) (corner : S.corner = F.deg p n) (ray : (∀ m, S.D.w m + 1 = N * (Θ.β * (m + 1))) ∧ Θ'.z = Θ.z ∧ Θ'.W = Θ.W ∧ Θ'.β = Θ.β) (sum : x + a = row) {w Ξ}
    (centre : Lift.IsCentre J.inner (F.deg p n) w I.o I.T I.q I.K S.x g h a Ξ δ) (le : δ ≤ I.δ) (mem : ∀ l ≤ Summit.Generic.reach d, l • u + x ∈ Ξ) : S.FaceTestValueNear Θ' c I i h a o s ρ v e := by
  refine ⟨w, Ξ, u, x, by rw [face, corner]; exact centre_mono centre le, k.1, mem, ?_⟩
  generalize S.cv = cv; revert cv
  rw [face, corner, sum, ray.2.1, ray.2.2.1, ray.2.2.2]
  exact fun _ => (k.2 J).mono fun m worth => by rw [ray.1]; exact worth

set_option maxHeartbeats 800000 in
theorem Box.Layout.Holds.worths {q N₀ p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {B : Box 𝕊 q N₀ p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {k T A M L R a b : ℕ} {Λ : B.Layout k T A M} {C δ ρ ρ₂ u e₁ e₂ e₃ : ℝ}
    {J} {v e base : Deg H} {S : Setting poles z W Θ.Φ g K} (holds : Λ.Holds I.o I.T I.q I.K L R C V J S.x v e g base) (T0 : 0 < T) (face : ∀ i, S.R i = (J i).inner)
    (corner : S.corner = F.deg (B.corner Λ.b) n) (ray : (∀ m, S.D.w m + 1 = N * (Θ.β * (m + 1))) ∧ Θ'.z = Θ.z ∧ Θ'.W = Θ.W ∧ Θ'.β = Θ.β) (long : Θ'.𝔹.h = k • v + e)
    (small : C * (δ₁ * V.w) ≤ I.δ ∧ C * (δ₂ * V.w) ≤ δ) (large : Summit.Generic.reach d + a + b + d + (Summit.Far.Lift.numbers d).o ≤ L) {t s τ} {u₁ : Fin (d + 1) → ℝ} {y : Bool → ℝ}
    (second : ∀ i, V.TestValueConditions Θ c (V.odd.ker (1 * B.σ false n)) (B.corner Λ.b) g (b • g + i.toNat • value n (flat (Products.Lat.grid q q 0 0, Λ.top))) s (-(b • g)) ρ₂ (y i) e₂)
    (first : ∀ i : Fin (d + 1), V.TestValueConditions Θ c (V.odd.ker (1 * B.σ true n)) (B.corner Λ.b) (k • v + e) (a • (k • v + e) + (i + (Summit.Far.Lift.numbers d).o) • g + base) t
      (-(a • (k • v + e))) ρ (u₁ i) e₁)
    (double : V.TestValueConditions Θ c (V.odd.ker (1 * B.σ true n)) (B.corner Λ.b) (k • v + e + g) (a • (k • v + e) + b • g + base) τ (-(a • (k • v + e) + b • g)) ρ u e₃) :
    Lift.TestValueConditions Θ' S c I δ t s τ base (·.toNat • value n (flat (Products.Lat.grid q q 0 0, Λ.top))) ρ ρ₂ u₁ y u e₁ e₂ e₃ := by
  obtain ⟨w, Ξ, centre, mem⟩ := holds.sees true (y := 0) (x := 0) (a := k) (b := 1) ⟨zero_le, le_rfl, zero_le, (one_mul T).ge.trans' T0⟩
  simp only [zero_smul, one_smul, zero_add] at centre mem
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · obtain ⟨w, Ξ, centre, mem⟩ := holds.ends i
    exact View.TestValueConditions.setting (I := { I with δ }) (x := b • g) (by rw [zero_sub]; exact second i) S (face _) corner ray rfl centre small.2 fun l le => add_smul l b g ▸ mem _ (by omega)
  · rw [long]
    exact View.TestValueConditions.setting (x := a • (k • v + e) + (i + (Summit.Far.Lift.numbers d).o) • g) (by rw [sub_add_cancel_right]; exact first i) S (face _) corner ray rfl centre small.1
      fun l le => by rw [← add_assoc, ← add_smul]; exact (mem _ (by omega)).2 _ (by omega)
  rw [long]
  exact View.TestValueConditions.setting (x := a • (k • v + e) + b • g) (by rw [zero_sub]; exact double) S (face _) corner ray rfl centre small.1
    fun l le => by rw [smul_add l _ g, add_add_add_comm, ← add_smul, ← add_smul]; exact (mem _ (by omega)).2 _ (by omega)

end FormsAsCovers.Summit.Prime.Interior
