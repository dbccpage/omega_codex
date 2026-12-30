import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.TestedTermRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.ChangeOfRowAndCorner

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open Filter GaussianFoundations.Laurent
open FormsAsCovers.Summit.Fibres.Finer.FibreRefinement (DensityRay faceCostConst)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d}

open Model Model.Over Grand.Variety Yoneda in
open FormsAsCovers.Summit.Products (GradedSubmodules) in
theorem Face.nonempty_at {Y : X.Over} {H} {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {E : Exchange Y.C F} {T : NearSectionPair H E} {B : Ground} {A : B.Tame tripleUltrafilter} {Z : Sites T A}
    {o o' : Deg H} {M : Y.Mod H} {U : GradedSubmodules M} (q : Face o U Z)
    {V : GradedSubmodules M} (pencils : T.HasPencils) (taut : IsTaut M) (liftingCondition : IsFed M) (c : Cvx (o' - T.deg 1).1) (calm : Ends.HasSmallDefect V) (fg : ∀ a, (V.1 a).FG) : Nonempty (Face o' V Z) :=
  have t := calm.quot taut fg
  have gen {a : Deg H} (k : Cvx a.1) : T.Generates (t.flat q.big) (a + o') := pencils.of_taut (v := 1) q.big t (liftingCondition.quot V) _ one_pos one_pos (Products.Rough.convex_add k c)
  ⟨q.big, q.clears, q.standard, _, t, GradedSubmodules.proj V, fun _ => Submodule.mkQ_surjective _, fun _ => Submodule.ker_mkQ _, _, (⌈T.limit (Y := Y) (GradedSubmodules.quot V) <| · + o'⌉₊),
    fun _ k => (Z.nonempty_row (gen k) ((gen k).nonempty_limit _).some).some, fun _ => rfl⟩

def View.FaceValueNear {ι : Type} {H} {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F} {S : Products.Generic.Site W} {n N} (V : View S n) [Algebra ℚ (Op V.A.L)]
    [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (Θ : Strong.Ray X.self H N) (c : V.B.Cell tripleUltrafilter) (U : Products.GradedSubmodules V.M) (p : Products.Lat.Point) (g x : Deg H)
    (t : Summit.Generic.Test ((W.Y n).all.axes H)) (ρ v e : ℝ) : Prop := ∀ J : Face V.o U V.Z, ∀ᶠ m : ℕ in hyperfilter ℕ,
  Lift.RoundingTestNear (Summit.Generic.kind (W.Y n) Θ.z ((Θ.β * (m + 1)) • Θ.W)) (g + (N * (Θ.β * (m + 1))) • Θ.Φ) (((J.inner.twist (F.convex_deg p n)).module V.Z.splits c m).twist x) (t ·) ρ v e

theorem abs_le_div {k x L s : ℝ} (pos : 0 < k) (le : |k * x| ≤ L * s) : |x| ≤ L / k * s := by rwa [abs_mul, abs_of_pos pos, ← le_div_iff₀' pos, mul_div_right_comm] at le

section
variable {ι : Type} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F} {S : Products.Generic.Site W}

theorem View.FaceValueNear.rescale {n N} {V : View S n} {_ : Algebra ℚ (Op V.A.L)} {_ : ∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)} {Θ : Strong.Ray X.self H N} {c U p g x}
    {t : Summit.Generic.Test ((W.Y n).all.axes H)} {ρ k L r m m' y δ E B : ℝ}
    (h : V.FaceValueNear Θ c U p g x t ρ (k * (L / k) * (r / L * m * y)) (k * (L / k) * (E * (1 + r / L * B) * ρ + r / L * m * δ))) (k0 : k ≠ 0) (L0 : L ≠ 0) (e : m = m') :
    V.FaceValueNear Θ c U p g x t ρ (r * m' * y) (E * (L + r * B) * ρ + r * m' * δ) := by
  subst e; exact (congrArg₂ (V.FaceValueNear Θ c U p g x t ρ) (by field_simp) (by field_simp)).mp h

variable {q N u₁ u₂ : ℕ} {m δ₁ δ₂ θ₁ θ₂ : ℝ} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {B : Box S q N (Products.Lat.grid u₁ 1 0 0) (Products.Lat.grid u₂ 0 1 0) m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂}
  (U : B.Use) (n : ι)

theorem Box.Use.isAmple : Transport.IsAmple (X.self.all.rich H) (value n (U.step + U.w)) := (U.wide n).imp fun δ => .imp_right fun k =>
  show Cvx (value n (U.step + U.w) - δ • Tests.Space.polar H).1 from Products.Rough.convex_of (convex_plus (b := term n U.ν - δ • Tests.Space.polar H)
    (convex_plus (a := degree F n (point U.step)) (F.convex_deg _ n) (value_convex n U.w)) k) (by rw [map_add, value_flat, point_flat]; abel)

theorem Box.Use.vol_pos : 0 < X.vol (value n (U.step + U.w)) := by
  obtain ⟨δ, pos, k⟩ : ∃ δ > (0 : ℝ), Cvx (value n (U.step + U.w) - δ • Tests.Space.polar H).1 := U.isAmple n
  exact Term.vol_pos F.big pos k

end

variable (X) in
set_option maxHeartbeats 1600000 in
theorem eventually_face_value (N₀ : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ {ι : Type} {H} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {𝒬 : Term.Query E}
    {I π D₁ D₂ z₁ z₂ β} {x : 𝒬.Spot} {s : Sited I π D₁ D₂ z₁ z₂ β x} (R : s.QuotientReading) {lead row}, I.N = N₀ → 4 * (M + lead) ≤ I.M → s.Lands lead R.U row → ∀ᶠ n in F.𝒰,
    ∀ {V : View x.own n} {A' : V.B.Tame tripleUltrafilter} [Algebra ℚ (Op V.A.L)] [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {o o' u v : Deg H} {θ a}
      {ω : DensityRay X (hyperfilter ℕ) (value n (R.U.step + R.U.w)) u v θ a} {p q : ℕ} {M : (E.Y n).Mod H} {K : Products.GradedSubmodules M} {w h size} {𝓥 : Term.Piece V.Z K w o' h size} {j}
      {Λ : Term.RegularPieceModule 𝓥 j} {aim : Λ.AdaptedRay N} {c} {t : Summit.Generic.Test ((E.Y n).all.axes H)} {σ l k η y δ ρ : ℝ}, V.HasCorner o u v p q σ → o + F.deg (s.B.corner s.f.b) n = o' →
      aim.IsLent A' c u v (value n (R.U.step + R.U.w)) aim.Θ.β N t l θ → R.Labels V o ω η y δ → (∀ i, ∃ x y : ℕ, ω.u i + ω.p i = (q + 1) * 2 ^ x ∧ ω.u i = (p + 1) * 2 ^ y) →
      (∃ f : Λ.E.M ⟶ V.M, ∀ a, Function.Surjective (f.app a)) →
      (∀ {σ} (J : Face o' (V.odd.ker σ) V.Z), Cvx σ.e.1 → ∀ {u y}, (Λ.inner.allPoles V.Z.splits).Mem u y → (J.inner.allPoles V.Z.splits).Mem u y) → 0 ≤ k → 0 < η →
      C * (max η (cond R.U.i I.μ₁ I.μ₂) * (x.m * V.w)) ≤ ρ → V.FaceValueNear aim.Θ c (V.odd.ker (1 * s.B.σ R.U.i n)) (s.B.corner s.f.b) (value n (R.U.step + R.U.w)) (value n row)
        (fun _ _ _ _ E => k * t E) ρ (k * l * y) (k * l * (C * (1 + a) * ρ + δ)) := by
  refine (eventually_faceValue_change_row d).mono ?_
  rintro N ⟨count, C, one, moved⟩
  obtain ⟨K, K0, first, second, third, last⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop (2 * C * (middle d + 3))).and ((eventually_ge_atTop (Summit.Strong.rowCost d)).and
    ((eventually_ge_atTop (boxConstCost X N₀)).and ((eventually_ge_atTop (2 * C + 2 * (Summit.Generic.Scale.slack d + 1))).and (eventually_ge_atTop (C + 3 * faceCostConst X))))))).exists
  refine ⟨count + Summit.Generic.reach d + 2 * boxRowCount X N₀ + N₀ + 1, K, K0, ?_⟩
  rintro ι H F E 𝒬 I π D₁ D₂ z₁ z₂ β x s R lead row rfl large lands
  refine (lands.eventually_moves large).mono ?_
  intro n moves V A' _ _ o o' u v θ a ω p q M U w h size 𝓥 j Λ aim c t σ l k η y δ ρ corner eq lent labels dyadic onto poles k0 η0 le J'
  have size : cond R.U.i (I.μ₁ * x.m) (I.μ₂ * x.m) * V.w = cond R.U.i I.μ₁ I.μ₂ * (x.m * V.w) := by cases R.U.i <;> exact mul_assoc ..
  have pos := mul_pos (s.B.pos_tolerance R.U.i) V.pos; have m0 := mul_pos x.pos V.pos; rw [size] at pos
  have μ0 := pos_of_mul_pos_left pos m0.le; have ρ0 : 0 < ρ := le.trans_lt' (by positivity)
  have real := corner.isTrue; have := real.taut.space
  obtain ⟨⟨J⟩, b, below⟩ := And.intro (J'.nonempty_at (o' := o') real.pencils real.taut real.liftingCondition
    (Products.Rough.convex_of (convex_plus corner.below.1 (F.convex_deg (s.B.corner s.f.b) n)) (by rw [← eq]; abel)) (V.odd.isUniformUpTo_ker_and_rest real.taut (1 * s.B.σ R.U.i n) 1).1 (V.odd.fg_ker _)) corner.below.2
  replace moves := moves (ρ := ρ / (2 * C)) J corner eq (by rw [size, le_div_iff₀' (by positivity), ← mul_assoc]; grw [first, ← le, ← le_max_right])
  replace poles := @poles _ J (by rw [one_mul]; exact (R.U.room.2.1.low n).1)
  have small : ρ / (2 * C) ≤ ρ / C ∧ ρ / (2 * C) ≤ ρ / 2 := by constructor <;> gcongr <;> linarith only [one]
  refine (moved (V := V) (ρ := ρ) moves.nef.2.1 lent (labels eq J) dyadic onto poles ρ0
    (fun t m 𝔸 _ e => (moves.round t (Finset.Icc_subset_Icc_right le_self_add m) 𝔸 e).trans small.1) J' (F.convex_deg (s.B.corner s.f.b) n)
    (poles (u := b • V.T.deg 1) (by simpa only [one_pow] using Lift.pole_nsmul ((Term.isOpen_base Λ.R).mem c) b)) (by rw [below, ← eq]; abel) moves.nef.1 moves.nef.2.2 moves.le
    fun t m => (moves.loses t (Finset.Icc_subset_Icc_right le_add_self m)).imp (le_trans · small.2) (le_trans · small.2)).mono fun m worth _ Q cast near => ?_
  have a0 := ω.pos; have l0 := lent.pos
  replace worth := worth cast near
  rw [max_eq_left (max_le (by grw [mul_comm V.w, mul_assoc η, second, ← le, ← le_max_left]) (by grw [size, third, ← le, ← le_max_right]))] at worth
  rw [mul_assoc k, ← mul_sub, abs_mul, abs_of_nonneg k0, mul_assoc k]
  refine mul_le_mul_of_nonneg_left (worth.trans (mul_le_mul_of_nonneg_left ?_ l0.le)) k0
  linarith only [mul_le_mul_of_nonneg_right last.1 ρ0.le, mul_le_mul_of_nonneg_right last.2 (mul_pos a0 ρ0).le]

end FormsAsCovers.Summit.Prime.Interior
