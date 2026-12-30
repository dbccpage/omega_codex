import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.SingleCase

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open Filter Topology GaussianFoundations.Laurent Grand.Variety
open FormsAsCovers.Summit.Products.Lat (grid)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

section
variable {K : Type} [OpField K] [Consts Y.C K] [Serves Y.C K] {Ξ : Yoneda.Exchange Y.C K} {T : Yoneda.NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {Z : Yoneda.Sites T A} {M : Y.Mod H}
  {U : Products.GradedSubmodules M} {o o' a b c g : Deg H} {k : ℕ} {δ : ℝ} (eq : o' + c = k • T.deg 1 + o)
include eq

theorem limit_lower {f : Deg H → ℝ} {x y : ℝ} (p : Tendsto (fun i : ℕ => f (o + T.deg (i, i)) / i ^ 2) atTop (𝓝 x)) (q : Tendsto (fun i : ℕ => f (c + (o' + T.deg (i, i))) / i ^ 2) atTop (𝓝 y)) :
    x = y := by
  replace p := (p.comp (tendsto_add_atTop_nat k)).mul (((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_add 1).pow 2)
  rw [add_zero, one_pow, mul_one] at p
  refine tendsto_nhds_unique_of_eventuallyEq p q ((eventually_gt_atTop 0).mono fun n z => ?_)
  have e : o + T.deg ((n + k : ℕ), (n + k : ℕ)) = c + (o' + T.deg (n, n)) := by
    rw [show (((n + k : ℕ), (n + k : ℕ)) : ℝ × ℝ) = ((n : ℝ), (n : ℝ)) + k • 1 by ext <;> simp, map_add, map_nsmul, eq_sub_of_add_eq eq]; abel
  simp only [Function.comp, e]; push_cast; field_simp

variable [Products.Rough.HasLengths M] (I : Face o U Z) (J : Face o' U Z) (cv : Cvx c.1)
include cv

theorem rank_lower (p : Cvx a.1) (q : Cvx b.1) (le : a ≤ b) : rank I.inner a b = rank J.inner (a + c) (b + c) :=
  limit_lower eq (f := fun x => Split.bar U (a + x) (b + x)) (by simpa only [add_assoc] using I.tendsto_bar p q le) 
    (by simpa only [add_assoc] using J.tendsto_bar (convex_plus p cv) (convex_plus q cv) (add_le_add (α := P → ℝ) le le_rfl))

theorem loses_lower (p : Cvx a.1) (q : Cvx b.1) (le : a ≤ b) (k : Lift.Loses J.inner (a + c) (b + c) δ) : Lift.Loses I.inner a b δ := by
  rwa [Lift.Loses, rank_lower eq I J cv p q le, rank_lower eq I J cv p p le_rfl, rank_lower eq I J cv q q le_rfl]

theorem round_lower (p : Cvx a.1) (q : Cvx g.1) (k : IsRound J.inner g (a + c) δ) : IsRound I.inner g a δ := fun 𝔸 _ e => by
  subst e
  exact (limit_lower eq (f := fun x => Products.Rough.submoduleKoszulLength 𝔸.cen 𝔸.h (Split.whole U) (a + x)) (by simpa only [add_assoc] using I.tendsto_interiorKoszulLength_div_sq (z := 𝔸.cen) 𝔸.mem p q)
    (by simpa only [add_assoc] using J.tendsto_interiorKoszulLength_div_sq (z := 𝔸.cen) 𝔸.mem (convex_plus p cv) q)).trans_le (k 𝔸 rfl)

end

variable [NeZero d] {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F} {S : Products.Generic.Site W} {q N u₁ u₂ : ℕ} {m δ₁ δ₂ θ₁ θ₂ : ℝ} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H}
  {B : Box S q N (grid u₁ 1 0 0) (grid u₂ 0 1 0) m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂}

omit [NeZero d] in
theorem value_convex (n) (r : rows F) : Cvx (value n r).1 := by rw [value_eq, add_right_comm]; exact (r.2.2 n).add ((tiny r).2.2 n).1

namespace Box.Use
variable (U : B.Use)

def Roomy (M : ℕ) : Prop := M * (U.x + U.u) ≤ U.a ∧ B.Allows U.i U.j (U.a + M * (U.x + U.u)) ∧ M * (U.y + U.v) ≤ U.b ∧ U.b + M * (U.y + U.v) + 1 < q

variable {U} in
theorem Roomy.mono {k l} (h : U.Roomy l) (le : k ≤ l) : U.Roomy k := have e (x : ℕ) := Nat.mul_le_mul_right x le
  ⟨(e _).trans h.1, h.2.1.mono (Nat.add_le_add_left (e _) _), (e _).trans h.2.2.1, by grw [e]; exact h.2.2.2⟩

theorem has_flat (x y ν) : B.Has U.i (flat (grid q x y 0, ν)) x y := ⟨rfl, by
  rw [twoFactorBound_flat, smul_zero]; exact add_nonneg (α := P → ℝ) (nsmul_nonneg (by cases U.i; exacts [le_rfl, B.pos.2.2.1]) x) (nsmul_nonneg B.pos.2.2.2 y)⟩

theorem has_stride : B.Has U.i (U.step + U.w) (U.x + U.u) (U.y + U.v) := (U.has_flat ..).add U.has

theorem sect_eq (n) : (1 * cond U.e B.τ 1) n * cond U.e B.ρ (B.σ U.i) n = 1 * B.σ U.i n := by
  cases e : U.e
  · simp
  rw [U.side e]; simpa using (congrFun B.comm.eq n).symm

theorem eventually_round {t : ℕ} (room : U.Roomy (t + 2 * boxRowCount X N + N + 1)) : ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * B.σ U.i n)) V.Z),
    IsRound J.inner (value n (U.step + U.w)) (t • value n (U.step + U.w) + value n U.row) (middle d * (cond U.i δ₁ δ₂ * V.w)) := by
  have round := @(exists_middle d).choose_spec
  rw [← middle_def] at round
  obtain ⟨c, e⟩ := exists_add_of_le (uses_spec X N).1.1
  have far := room.mono (k := t + c + 2 * middle d) (by omega)
  refine (round (S := S) (N := N) (D := cond U.i (D₁ + D₂) D₂) (p := U.step + U.w) (b := flat (grid q U.a U.b 0, U.κ + boxShift X N • U.ν) + (t + c) • (U.step + U.w)) (B.pos_tolerance U.i)
    (by rw [map_add, U.plain, add_zero]; exact U.wide) room.2.1.low ?_ fun j le => ?_).mono fun n k V J => (congrArg (IsRound _ _ · _) ?_).mp (k V J)
  · rw [add_assoc, ← add_smul]; exact ((U.has_flat ..).add (U.has_stride.smul _)).le far.2.1.le (Nat.lt_of_succ_lt far.2.2.2)
  · obtain ⟨⟨-, x, -, y⟩, ⟨-, x', -, y'⟩, a, -, b, -⟩ := And.intro (room.mono (k := t + c + j) (by omega))
      (And.intro (room.mono (k := t + c + j + (N + 1)) (by omega)) (room.mono (k := N) (by omega)))
    rw [add_mul (t + c + j), ← add_assoc] at x' y'
    rw [add_assoc (flat _), ← add_smul, map_add, map_nsmul, U.has_stride.1, point_flat, smul_grid (t + c + j), add_grid, add_comm _ (grid q _ _ 0), ← add_assoc (grid q _ _ 0)]
    exact ⟨x.cleaves y, x'.even y' (le_add_right a) (le_add_right b)⟩
  simp only [value_eq, map_add, map_nsmul, U.plain, point_flat, tiny_flat, twoFactorBound_flat, map_zero, e]; module

theorem eventually_loses {t x y b : ℕ} (room : U.Roomy (t + boxRowCount X N)) {r : rows F} (has : B.Has U.i r x y) (first : x = U.a + boxRowCount X N * (U.x + U.u))
    (second : y + b = U.b + boxRowCount X N * (U.y + U.v)) : ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * B.σ U.i n)) V.Z), letI g := t • value n (U.step + U.w)
    Lift.Loses J.inner (g + degree F n (grid q x y 0 + U.j • grid u₁ 1 0 0) + degree F n (B.corner b)) (g + value n (r + flat (U.j • grid u₁ 1 0 0, 0)) + degree F n (B.corner b))
      (3 * (cond U.i δ₁ δ₂ * V.w)) := by
  refine ((room.2.1.mono (y := t * (U.x + U.u) + x) (le_of_eq (by rw [first]; ring))).loses (b := b) ((U.has_stride.smul t).add (U.has_flat x y 0)) ((U.has_stride.smul t).add has) (tiny r)
    (by simp only [map_add, tiny_flat, add_zero]) (by simp only [map_add twoFactorBound (t • _), twoFactorBound_flat]; exact add_le_add (α := P → ℝ) le_rfl r.2.1) rfl
    (by have := room.2.2.2; rw [add_mul] at this; omega)).mono fun n k V J => (congrArg₂ (Lift.Loses J.inner · · _) ?_ ?_).mp (k V J) <;>
    simp only [map_add, map_nsmul, value_flat, map_zero] <;> abel

structure _root_.FormsAsCovers.Summit.Prime.Interior.Moves {B : Ground} {A : B.Tame tripleUltrafilter} (R : Inner Y H A) (k : ℕ) (g a b c : Deg H) (ρ : ℝ) : Prop where
  nef : Cvx a.1 ∧ Cvx b.1 ∧ Cvx c.1
  le : a ≤ b ∧ a ≤ c
  round : ∀ t ∈ Finset.Icc 1 k, IsRound R g (t • g + b) ρ
  loses : ∀ t ∈ Finset.Icc 1 k, Lift.Loses R (t • g + a) (t • g + b) ρ ∧ Lift.Loses R (t • g + a) (t • g + c) ρ

theorem eventually_moves {k x y b : ℕ} (room : U.Roomy (k + 2 * boxRowCount X N + N + 1)) (high : b ≤ U.b) {r : rows F} (has : B.Has U.i r x y) (first : x = U.a + boxRowCount X N * (U.x + U.u))
    (second : y + b = U.b + boxRowCount X N * (U.y + U.v)) : ∀ᶠ n in F.𝒰, ∀ {V : View S n} {o} {l : ℕ} {ρ} (J : Face o (V.odd.ker (1 * B.σ U.i n)) V.Z)
    (_ : Face V.o (V.odd.ker (1 * B.σ U.i n)) V.Z), V.o + degree F n (B.corner b) = l • V.T.deg 1 + o → (middle d + 3) * (cond U.i δ₁ δ₂ * V.w) ≤ ρ →
    Moves J.inner k (value n (U.step + U.w)) (degree F n (point (U.rest b))) (value n (U.rest b)) (value n (r + flat (U.j • grid u₁ 1 0 0, 0))) ρ := by
  have own := (U.has_flat U.a (U.b - b) (B.ν₁ + B.ν₂ + (U.κ + N • U.ν) + boxShift X N • U.ν)).add (U.has_stride.smul (boxRowCount X N))
  rw [← first, show U.b - b + boxRowCount X N * (U.y + U.v) = y by omega] at own
  refine ((eventually_all_finset (Finset.Icc 1 k)).2 fun t m => have := (Finset.mem_Icc.1 m).2; (U.eventually_round (t := t) (room.mono (by omega))).and
    ((U.eventually_loses (t := t) (room.mono (by omega)) own first second).and (U.eventually_loses (t := t) (room.mono (by omega)) has first second))).mono ?_
  intro n all V o l ρ J J' eq large
  have pos := (mul_pos (B.pos_tolerance U.i) V.pos).le
  have same {r : rows F} (k : B.Has U.i r x y) : point (r + flat (U.j • grid u₁ 1 0 0, 0)) = grid q x y 0 + U.j • grid u₁ 1 0 0 := by rw [map_add, k.1, point_flat]
  have low {r : rows F} {p} (e : point r = p) : degree F n p ≤ value n r := e ▸ fun p => le_add_of_le_of_nonneg (le_add_of_nonneg_right (((tiny r).2.2 n).2 p)) (r.2.1 p)
  have cv (t : ℕ) {a : Deg H} (k : Cvx a.1) : Cvx (t • value n (U.step + U.w) + a).1 := by rw [← map_nsmul]; exact convex_plus (value_convex ..) k
  have down (t : ℕ) {r : rows F} {p} (e : point r = p) :=
    loses_lower (δ := 3 * (cond U.i δ₁ δ₂ * V.w)) eq J J' (F.convex_deg ..) (cv t (a := degree F n p) (F.convex_deg p n)) (cv t (value_convex n r)) (add_le_add (α := P → ℝ) le_rfl (low e))
  have three : 3 * (cond U.i δ₁ δ₂ * V.w) ≤ ρ := by grw [← large]; gcongr; simp
  rw [show point (U.rest b) = _ from same own]
  exact ⟨⟨F.convex_deg .., value_convex .., value_convex ..⟩, ⟨low (same own), low (same has)⟩, fun t m => round_lower eq J J' (F.convex_deg ..) (cv t (value_convex ..)) (value_convex ..) (by
      rw [U.value_rest high, add_assoc, sub_add_cancel]; exact fun 𝔸 _ e => ((all t m).1 V J' 𝔸 e).trans (by grw [← large]; gcongr; simp)),
    fun t m => ⟨(down t (same own) ((all t m).2.1 V J')).trans three, (down t (same has) ((all t m).2.2 V J')).trans three⟩⟩

end Box.Use
end FormsAsCovers.Summit.Prime.Interior
