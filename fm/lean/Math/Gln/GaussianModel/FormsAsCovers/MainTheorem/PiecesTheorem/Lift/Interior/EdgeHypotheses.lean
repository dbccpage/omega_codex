import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.BoxExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.GroundRingBrackets

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety
open FormsAsCovers.Summit.Products.Lat (Stage grid)
open Rays.Edge (HasTinyBoundary Divided)

namespace Sited
variable [NeZero d] {F : Products.Lat.Frame ι X H} {E : Stage F} {𝒬 : Term.Query E} {I : Numbers} {π : Term.TestConstants d F.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {β : ι → ℕ} {x : 𝒬.Spot}
  (Z : Sited I π D₁ D₂ z₁ z₂ β x) {T : ℕ}

theorem unit_pos (Z : Sited I π D₁ D₂ z₁ z₂ β x) : 0 < I.k * I.T := Z.steps.1 ▸ Z.f.pos.1

theorem narrow (small : T * I.θ₁ ≤ 1 ∧ T * I.θ₂ ≤ 1) (n) : Cvx (I.k • value n Z.f.layout.v - T • (Z.B.ρ n).e).1 := by
  have one : (1 : ℝ) ≤ I.k * 2 ^ π.Δ.i := mod_cast mul_pos Z.f.pos.2.1 (Nat.two_pow_pos _)
  refine convex_add (convex_add (convex_nsmul (convex_add (Z.twist.2 n) (convex_term n Z.B.ν₂) rfl) T) (convex_smul (convex_term n Z.f.ν) (sub_nonneg.2 (small.2.trans one))) rfl)
    (Products.Lat.Frame.convex_sub (F := F) (g := Z.B.k • grid I.u₁ 1 0 0) (e := I.k • grid (I.q₀ * (I.k * I.T)) I.T 0 0) (s := T) (t := 1) (fun o => ?_) n) ?_
  · grw [(NNRat.cast_le (K := ℝ)).2 (nsmul_le_nsmul_left (zero_le (a := grid I.u₁ 1 0 0)) Z.B.le.1 o), (Z.B.small o).1, ← mul_assoc, small.1, smul_grid]
    exact mul_le_mul_of_nonneg_left (NNRat.cast_le.2 (grid_mono Z.unit_pos zero_le o)) zero_le_one
  simp only [show ∀ g, F.deg g n = degree F n g from fun _ => rfl, Z.B.deg n, value_flat, Box.Fit.layout, map_add, map_nsmul]; module

theorem edge_condition (small : T * I.θ₁ ≤ 1 ∧ T * I.θ₂ ≤ 1) {n} {Φ v : Deg H} (pos : 0 ≤ Φ.1) (plus : Cvx (z₁ n).1 ∧ 0 ≤ z₁ n)
    (h : 0 ≤ v ∧ X.Negligible Φ v ∧ Cvx (z₁ n - v).1 ∧ Cvx (F.deg (grid I.u₁ 1 0 0) n - (z₁ n - v)).1) : HasTinyBoundary X (I.k • value n Z.f.layout.v) Φ T (Z.B.k • z₁ n) :=
  ⟨⟨convex_nsmul plus.1 _, nsmul_nonneg plus.2 _⟩, Z.B.k • (z₁ n - v), ⟨convex_nsmul h.2.2.1 _, convex_add (Z.narrow small n)
    (convex_nsmul (convex_add (convex_nsmul h.2.2.2 Z.B.k) (convex_term n Z.B.ν₁) rfl) T) (by rw [(Z.B.deg n).1, map_nsmul (degree F n), show degree F n _ = F.deg (grid I.u₁ 1 0 0) n from rfl]; module)⟩,
    nsmul_le_nsmul_right (sub_le_self (z₁ n) h.1) _, (h.2.1.smul pos h.1 Z.B.k).mono fun _ => by simp; linarith⟩

theorem divided (small : T * I.θ₁ ≤ 1 ∧ T * I.θ₂ ≤ 1) (pos : 0 < T) {j : ℕ} (near : j ∈ Icc 1 I.M) : ∀ᶠ n in F.𝒰, ∀ {B} {A : Ground.Tame B tripleUltrafilter} {Q : Inner (E.Y n) H A} {w γ}, 0 < w →
    I.μ₁ * x.m * w < γ → Sees (GradedSubmodules.quot (x.own.N n)) Q (fun i => F.deg ((x.own.add (Z.B.corner Z.f.b)).far i) n) (x.own.unit n · / w) → letI h := I.k • value n Z.f.layout.v
      Divided Q h (j • h + value n Z.f.layout.base) T γ (Z.B.k • z₁ n) (Z.B.ρ n).e (Z.B.ρ n).s := by
  obtain ⟨⟨y, s, onto, edge⟩, ⟨j0, jM⟩, -, wide, lo, hi⟩ := And.intro Z.B.edges.1 (And.intro (mem_Icc.1 near) Z.f.room)
  have less {θ : ℝ} (l : T * θ ≤ 1) : θ ≤ 1 := by nlinarith only [l, Nat.one_le_cast (α := ℝ) |>.2 pos]
  let ν := (j * I.k) • Z.f.layout.ν + Z.f.layout.ξ
  let a := grid (I.q₀ * (I.k * I.T)) ((j + I.A) * (I.k * I.T)) Z.f.b 0 + Z.B.s • grid I.u₁ 1 0 0 + Z.B.t • grid I.u₂ 0 1 0
  obtain ⟨u, eu⟩ := exists_add_of_le (le_add_right (add_le_add (grid_mono (x := 1) (y := 1) (mul_pos (by omega) Z.unit_pos) (by nlinarith only [lo, j0, jM, Z.f.pos.1]))
    (nsmul_le_nsmul_left zero_le Z.B.le.1)) : _ ≤ a)
  obtain ⟨v, ev⟩ := exists_add_of_le (show a + x.g ≤ ceiling x.own (grid (I.q₀ * (I.k * I.T)) 1 1 0) (I.q₀ * (I.k * I.T)) by
    have fine o := And.intro (NNRat.cast_le.1 ((Z.B.small o).1.trans (mul_le_of_le_one_left (NNRat.cast_nonneg _) (less small.1))))
      (NNRat.cast_le.1 ((Z.B.small o).2.trans (mul_le_of_le_one_left (NNRat.cast_nonneg _) (less small.2))))
    simp only [a, ceiling, smul_add, ← add_assoc]
    grw [show Z.B.s • grid I.u₁ 1 0 0 ≤ _ from (fine · |>.1), show Z.B.t • grid I.u₂ 0 1 0 ≤ _ from (fine · |>.2)]; simp only [smul_grid, add_grid]
    exact le_add_right (le_add_right (add_le_add (grid_mono (by grw [jM, add_comm I.M]; omega) (by omega)) (le_self_nsmul zero_le (by omega)))))
  filter_upwards [onto, eventually_under x.given.1 ν] with n ⟨cs, onto⟩ under B A Q w γ w0 lt sees
  obtain ⟨central, part, _, eq⟩ := edge n
  have cv : Cvx (Z.B.ρ n).e.1 := convex_add part cs
  have deg g : F.deg g n = degree F n g := rfl
  have above : Cvx (j • I.k • value n Z.f.layout.v + value n Z.f.layout.base - (s n).e).1 := convex_add (convex_add (convex_nsmul (Z.narrow small n) j) (convex_value n Z.f.layout.base) rfl)
    (convex_add part (convex_nsmul cv (j * T - 1)) rfl) (by rw [sub_nsmul _ (mul_pos j0 pos)]; module)
  have row : j • I.k • value n Z.f.layout.v + value n Z.f.layout.base + degree F n (Z.B.corner Z.f.b) = degree F n a + term n ν := by
    have split u v : grid (I.q₀ * (I.k * I.T)) u v 0 = u • grid (I.q₀ * (I.k * I.T)) 1 0 0 + v • grid (I.q₀ * (I.k * I.T)) 0 1 0 := by rw [smul_grid, smul_grid, add_grid]; simp
    generalize grid (I.q₀ * (I.k * I.T)) 1 0 0 = e₁, grid (I.q₀ * (I.k * I.T)) 0 1 0 = e₂ at split
    simp only [a, ν, value_flat, Box.corner, split, map_add, map_nsmul]; module
  generalize j • I.k • value n Z.f.layout.v + value n Z.f.layout.base = b at above row
  refine ⟨⟨⟨cv, convex_add (Z.narrow small n) (convex_nsmul cv (T - 1)) (by rw [sub_nsmul _ pos]; module)⟩, (Z.B.ρ n).mem⟩, (s n).e,
    ⟨cs, convex_add (Z.narrow small n) (convex_nsmul part T)⟩, (y n).s, (y n).mem_of congr(($eq).e).le, ?_⟩
  rw [show (y n).s * (Z.B.ρ n).s = (s n).s from (Subring.mem_center_iff.1 central _).symm.trans (congr(($eq).s).trans (one_mul _))]
  refine ⟨(s n).mem, sub_lt_iff_lt_add'.1 (lt.trans_le' (le_of_tendsto ((sees.tendsto_miss above (convex_add above cs) ((s n).mem_of (sub_add_cancel b _).le)).mono_left
    Nat.hyperfilter_le_atTop) (onto.mono fun i h => ?_)))⟩
  rw [← Sect.coker_eq _ (by abel), div_div_eq_mul_div, div_le_iff₀ (Interior.unit_pos n i), mul_right_comm]
  refine mul_le_mul_of_nonneg_right (le_of_eq_of_le (congrArg _ ?_) (h (degree F n a + term n ν) ?_ (convex_add under (F.convex_deg v n) (by simp only [ev, deg, map_add]; abel)))) w0.le
  · rw [← row]; simp only [Products.Generic.Site.far, Products.Generic.Site.add, deg, map_add]; abel
  obtain ⟨c, e⟩ := exists_add_of_le (show 1 ≤ j * I.k * 2 ^ π.Δ.i from mul_pos (mul_pos j0 Z.f.pos.2.1) (Nat.two_pow_pos _))
  refine convex_add part (convex_flat n u (Z.B.ν₂ + Z.κ + c • Z.f.ν + Z.f.layout.ξ)) ?_
  rw [show a = _ from eu, (Z.B.deg n).1, show ν = (j * I.k * 2 ^ π.Δ.i) • Z.f.ν + Z.f.layout.ξ by rw [mul_smul _ (2 ^ _)]; rfl, e, Z.twist.1]; simp only [deg, map_add, map_nsmul]; module

end Sited
end FormsAsCovers.Summit.Prime.Interior
