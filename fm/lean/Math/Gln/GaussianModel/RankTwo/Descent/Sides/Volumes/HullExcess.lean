import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.Cells
import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.SaturatedLattice

noncomputable section
namespace RankTwoForms.Descent.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Samp Points Finset
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f}
  {M M' T : Samp K Q.P} {X Y : Sys (Fun K)} {p : ℝ × ℝ} {q : Sys Ω × ℝ} {a ε Λ L : ℝ} {C : Type} [Fintype C] {c : Lattices.Lat → C} {t : Multiset Member}

theorem hull_lattice₂ (l : Q.IsLattice Q.w X M) (x : X.Over (S.surf.map f).V.const (S.surf.map f).V.field) : M.HasMeanExchangeableKernel Q.w := by
  obtain ⟨_, ⟨N, A, B, _, b, rfl, rfl⟩, i⟩ := l
  obtain ⟨N', R, -, rfl⟩ := iso_iff.1 i
  suffices Q.w.IsMeanExchangeable B from inferInstance
  refine .of_turn fun g ε e => ?_
  obtain ⟨_, k, -, -, d⟩ := (S.surf.map f).V.swaps g ∅ Set.countable_empty (by simp) (Sys.over_sys.1 x).2.1 ε e
  rw [Surf.const_eq] at k
  obtain ⟨Θ, -, rfl⟩ := k
  refine ⟨Θ, (Q.generic.mean_dist (X := turn (Fun.const K Θ) A) ?_ (Tracks.copy b g)).trans_lt d⟩
  have k := Q.values_const Q.w (packAlong Unit Θ)
  rw [Hom.map_packAlong] at k
  unfold turn pack left Lin.Sub.inter
  exact (Tracks.inf k ((Tracks.finsetInf (fun i : Unit => Tracks.comap b (.pull (·, i))) _).comap .fst)).map .snd

variable (S f) in
def padHull (q : Sys Ω × ℝ) (X : Sys (Fun K)) (Λ : ℝ) : ℝ := (sysOver S f q.1 * X).hull (Fun.const K).range (Λ * q.2) / q.2

theorem hull_eq_padHull (l : Q.IsLattice Q.w X M) (flat : Q.IsFlat q T p a ε) (x : 0 < X.rank) (r : 0 < q.1.rank) (k : 0 < q.2) (h : 0 ≤ Λ) :
    (M * T).hull Q.w (Λ * q.2) = X.rank * q.1.rank * padHull S f q X Λ * q.2 := by
  rw [mul_comm M, (flat.lattice.mul l).hull_eq Q.generic (by simp; positivity), padHull]; simp; field_simp

theorem le_padHull {μ : C → ℝ} {δ : ℝ} (sep : ∀ i, Separator Q c t ε i) (l : Q.IsLattice Q.w (sysOver S f q.1 * X) M) (x : 0 < X.rank) (r : 0 < q.1.rank) (k : 0 < q.2)
    (p : ∀ i, 0 ≤ μ i) (h : ∀ i, MultGE (M.map red) (cell Q c i) (X.rank * q.1.rank) (μ i * q.2) δ) :
    ∑ i, μ i * (cell Q c i).mass ≤ padHull S f q (X * sysOver S f (S.prod t)) (∑ i, μ i * (cell Q c i).mass) + (δ + Fintype.card C * ε) * ∑ i, μ i := by
  have a := sum_hull_le_generic sep l (by simp; positivity) fun i => mul_nonneg (p i) k.le
  have b : X.rank * q.1.rank * q.2 * ∑ i, (μ i * (cell Q c i).mass - μ i * δ) ≤ ∑ i, (M.map red).hull (cell Q c i) (μ i * q.2) :=
    (mul_sum ..).trans_le (sum_le_sum fun i _ => le_trans (le_of_eq (by ring)) (h i))
  simp only [mul_right_comm (μ _) q.2, sum_sub_distrib, ← sum_mul, Sys.rank_mul, rank_sysOver, mul_assoc _ X] at a b
  rw [padHull, ← sub_le_iff_le_add, le_div_iff₀ k]
  refine le_of_mul_le_mul_left ?_ (mul_pos x r)
  linarith

theorem padHull_le {α β α' β' : C → ℝ} (sep : ∀ i, Separator Q c t ε i) (flat : Q.IsFlat q T p a ε) (l : Q.IsLattice Q.w X M) (l' : Q.IsLattice Q.w Y M')
    (h : ∀ i, Q.HasRect (M.map red) X.rank (c ⁻¹' {i}) a p (α i) (β i) ε) (h' : ∀ i, Q.HasRect (M'.map red) Y.rank (c ⁻¹' {i}) a p (α' i) (β' i) ε)
    (x0 : 0 < X.rank) (y : Y.Over (S.surf.map f).V.const (S.surf.map f).V.field) (r0 : 0 < q.1.rank) (k0 : 0 < q.2) (a1 : 1 ≤ a) (e0 : 0 < ε) (Λ0 : 0 ≤ Λ) (L0 : 0 < L)
    (pos : ∀ i, 0 ≤ α i ∧ 0 ≤ β i ∧ 0 ≤ α' i ∧ 0 ≤ β' i) (le : ∀ i, (α i + α' i) * (β i + β' i) ≤ Λ) :
    letI E := sysOver S f (S.prod t)
    padHull S f q (X * E) Λ + ∑ i, (2 * ((α i + α' i) * (β i + β' i)) - α i * β i) * ((cell Q c i).mass - 7 * ε) ≤
      padHull S f q (X * E * Y * E) (2 * Λ) + (1 + 3 * Λ / L) * padHull S f q (X * E * Y) L + ε * Λ * (1 + 6 * Fintype.card C + 3 * Fintype.card C ^ 2) := by
  have := hull_lattice₂ l' y
  have y0 := y.pos
  have plain := Q.isLattice_plain Q.w t
  have add {Z r Λ} (k l) := sum_hull_le_hull (Z := Z) (r := r) (Λ := Λ) sep k l
  have E0 : 0 < (sysOver S f (S.prod t)).rank := by rw [rank_members Q]; positivity
  rw [← rank_members Q] at add
  generalize sysOver S f (S.prod t) = E at *
  generalize Q.plain t = N at *
  have ⟨km, km', kn, kt⟩ := And.intro (l.hasRank Q.generic).le <| And.intro (l'.hasRank Q.generic).le <| And.intro (plain.hasRank Q.generic) (flat.lattice.hasRank Q.generic).le
  rw [rank_sysOver] at kt
  have kf := (km.mul kn.le).mul kt
  obtain ⟨Z, G, g, low, high, large, small⟩ := exists_saturated kf (l'.hasRank Q.generic) (dimLE_hull _ Q.w (L * q.2)) (by positivity) y0 e0
  have kz := ((kf.map red).mul (km'.map red)).sub high
  replace large := large (Λ * q.2) (by positivity)
  replace small := small (km'.mul kn.le) (2 * Λ * q.2) (by positivity)
  rw [mul_right_comm _ T M', hull_eq_padHull ((l.mul plain).mul l') flat (by simp only [Sys.rank_mul]; positivity) r0 k0 L0.le, mul_div_mul_right _ _ k0.ne'] at large small
  rw [hull_eq_padHull (l.mul plain) flat (by simp only [Sys.rank_mul]; positivity) r0 k0 Λ0] at large
  rw [show M * N * T * (M' * N) = M * N * M' * N * T by ac_rfl, hull_eq_padHull (((l.mul plain).mul l').mul plain) flat (by simp only [Sys.rank_mul]; positivity) r0 k0 (by positivity),
    Samp.map_mul, show Z * (M'.map red * N.map red) = N.map red * (M'.map red * Z) by ac_rfl] at small
  simp only [Sys.rank_mul] at large small
  have h₁ := add (Λ := Λ * q.2) (((km.map red).mul (km'.map red)).mul (kt.map red)) (by positivity)
  have h₂ := high.hull_le_add Q.w (Λ := Λ * q.2)
  rw [size_mul, size_map, size_map, show (M * N * T).map red * M'.map red = N.map red * (M.map red * M'.map red * T.map red) by simp only [Samp.map_mul]; ac_rfl] at h₂
  have h₃ : _ ≤ ∑ i, Z.hull (cell Q c i) (Λ * q.2) := Z.hull_le_sum_restrict Q.w fun z => ⟨_, mem_univ _, rfl⟩
  have h₄ := add (Λ := 2 * Λ * q.2) ((km'.map red).mul kz) (by positivity)
  have main (i) : Y.rank * (Z.hull (cell Q c i) (Λ * q.2) + X.rank * E.rank * Y.rank * q.1.rank * q.2 *
      ((2 * ((α i + α' i) * (β i + β' i)) - α i * β i) * ((cell Q c i).mass - 7 * ε) - 6 * ε * Λ)) ≤
      (M'.map red * Z).hull (cell Q c i) (2 * Λ * q.2) + Y.rank * E.rank * (M.map red * M'.map red * T.map red).hull (cell Q c i) (Λ * q.2) := by
    have ⟨α0, β0, _, _⟩ := pos i
    have area := le_trans (sides (rect_mul (h i) (h' i)) flat k0 a1 (by positivity) (by positivity)).area (hull_mono _ _ (mul_le_mul_of_nonneg_right (le i) k0.le))
    have s := rect_mul (h i) (rect_zero (((kn.map red).generates E0).mul g))
    simp only [add_zero] at s
    have k := (sides s flat k0 a1 α0 β0).newton (Z := Z) (Λ := Λ) (by convert low using 1; simp only [Samp.map_mul]; ac_rfl) (by convert kz.restrict _ using 1; ring) (h' i)
      (by linarith [le i, mul_nonneg α0 β0]) ⟨by positivity, k0.le, a1, pos i⟩
    linear_combination k + Y.rank * E.rank * area
  replace main := sum_le_sum (s := univ) fun i _ => main i
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at main
  refine le_of_mul_le_mul_left ?_ (show 0 < X.rank * (E.rank * Y.rank) ^ 2 * q.1.rank * q.2 by positivity)
  linear_combination Y.rank * E.rank * (h₁ + h₂ + large + h₃) + E.rank * main + h₄ + small

end RankTwoForms.Descent.Volumes
