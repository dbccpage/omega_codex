import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.FaceMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.GridCoordinates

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

open Grand Grand.Variety Topology
open FormsAsCovers.Summit.Products.Lat (Stage grid)
open Lift (IsCentre NearlyAnnihilatesKer steps)

variable [NeZero d] {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {q N : ℕ} {p₁ p₂ : Products.Lat.Point} {m δ₁ δ₂ θ₁ θ₂ : ℝ} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H}
  (B : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂)

structure Box.Layout (k T A M : ℕ) where
  (ν ξ top : twists F) (e g : rows F) (y b : ℕ)
  first : B.Has true e 1 0
  second : B.Has false g 0 y ∧ IsWide (tiny g) ∧ 0 < y
  room : M ≤ A ∧ (A + M) * (k * T) < q ∧ M * y ≤ b ∧ b + M * y + 1 < q

namespace Box.Layout
variable {B} {k T A M : ℕ} (Λ : B.Layout k T A M)

abbrev v := flat (grid q T 0 0, Λ.ν)
abbrev base := flat (grid q (A * (k * T)) 0 0 + B.s • p₁, Λ.ξ)

set_option maxHeartbeats 800000 in
structure Holds (o t u K L R : ℕ) (C : ℝ) {n} (V : View S n) (J : ∀ i, Face V.o (V.odd.ker (1 * B.σ i n)) V.Z) (z : Bool → Fin (d + 1) → Subring.center (W.Y n).Ring)
    (v e g c : Deg H) : Prop where
  sees (i : Bool) {y x a b : ℕ} : y ≤ R ∧ a ≤ k ∧ x ≤ i.toNat * T ∧ b ≤ i.toNat * T → ∃ w Ξ, IsCentre (Y := W.Y n) (J i).inner (F.deg (B.corner Λ.b) n) w o t u K z g (a • v + b • e + g)
    (y • v + x • e + c) Ξ (C * (cond i δ₁ δ₂ * V.w)) ∧ ∀ l ≤ L, l • (a • v + b • e) ∈ Ξ ∧ ∀ j ≤ L, l • (a • v + b • e) + j • g ∈ Ξ
  ends (i : Bool) : ∃ w Ξ, IsCentre (Y := W.Y n) (J false).inner (F.deg (B.corner Λ.b) n) w o t u K z g g (i.toNat • value n (flat (grid q q 0 0, Λ.top))) Ξ (C * (δ₂ * V.w)) ∧ ∀ l ≤ L, l • g ∈ Ξ
  volume (s : Bool) {y x : ℕ} : y ≤ R → x ≤ T → letI b := steps d s • g + (y • v + x • e + c) + F.deg (B.corner Λ.b) n; rank (J true).inner b b ≤ (2 * m + 3 * δ₁) * V.w
  size {y : ℕ} {Q : Inner (W.Y n) H V.A} : y ≤ R → Sees (GradedSubmodules.quot (S.N n)) Q (fun i => F.deg ((S.add (B.corner Λ.b)).far i) n) (S.unit n · / V.w) →
    rank Q (y • v + c) (y • v + c) ≤ 2 * m * V.w
  dies {π : ((J false).inner.twist (F.convex_deg (B.corner Λ.b) n)).Map ((J true).inner.twist (F.convex_deg (B.corner Λ.b) n))} (s : Bool) {y : ℕ} : y ≤ R →
    (letI c := F.deg (B.corner Λ.b) n; ∀ {a b : Deg H} {s δ}, Joins a b (fun _ => s) →
      Mx.rk ((J false).inner.act (a + c) (b + c) fun _ => s) - Mx.rk ((J true).inner.act (a + c) (b + c) fun _ => s) ≤ δ → NearlyAnnihilatesKer a b s π δ) →
    NearlyAnnihilatesKer (steps d s • g + (y • v + c)) (steps d s • g + (y • v + c + (B.ρ n).e)) (B.ρ n).s π (11 * (δ₁ * V.w))

end Box.Layout

set_option maxHeartbeats 1600000 in
theorem exists_holds (d N o t u L R : ℕ) [NeZero d] : ∃ M : ℕ, ∃ C > (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F}
    {S : Products.Generic.Site W} {q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {B : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {k T A K} (Λ : B.Layout k T A M), 0 < k → 0 < T → S.g.Pos →
    θ₁ ≤ 1 → θ₂ ≤ 1 → L ⊔ Summit.Generic.reach d ≤ K → (∀ n, Cvx (term n Λ.ξ - term n B.ν₁).1) →
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J) {Q : (W.Y n).Mod H} (π : Q ⟶ V.M) {z : Bool → _}, IsRegular Q → (∀ a, Function.Surjective (π.app a)) → Cvx V.o.1 →
      (∀ i, letI a := steps d i • value n Λ.g; Products.Lat.Divides (W.Y n) (z i) a (d • a.1)) → 
      Λ.Holds o t u K L R C V J z (value n Λ.v) (value n Λ.e) (value n Λ.g) (value n Λ.base) := by
  obtain ⟨⟨M, C, pos, sees⟩, E, less⟩ := And.intro (exists_sees d N o t u L) (Finite.exists_le (steps d))
  refine ⟨2 * M + R + E + 1, C, pos, ?_⟩
  intro P ι _ X H F W S q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂ B k T A K Λ k0 T0 inner one two big narrow
  obtain ⟨⟨hg, wide, y0⟩, lo, hi, lo', hi'⟩ := And.intro Λ.second Λ.room
  replace hg i : B.Has i Λ.g 0 Λ.y := hg.imp_right (by simp)
  have plain i x y ν : B.Has i (flat (grid q x y 0, ν)) x y :=
    ⟨rfl, (smul_zero q).trans_le (add_nonneg (nsmul_nonneg (by cases i; exacts [le_rfl, B.pos.2.2.1]) _) (nsmul_nonneg B.pos.2.2.2 _))⟩
  have has (i : Bool) (y : ℕ) {x} (l : x ≤ i.toNat * T) : B.Has i (y • Λ.v + x • Λ.e) (y * T + x * 1) (y * 0 + x * 0) := ((plain ..).smul y).add <| by
    cases i; exacts [by obtain rfl : x = 0 := by simpa using l
                        simpa using (plain false 1 0 0).smul 0, Λ.first.smul x]
  have unit := Nat.le_mul_of_pos_left T k0
  have few {i : Bool} {x} (l : x ≤ i.toNat * T) : x ≤ k * T := l.trans (by grw [i.toNat_le]; omega)
  have inside {y x z} (a : y ≤ R) (b : x ≤ k * T) (c : z ≤ 2 * (k * T)) : y * T + x + A * (k * T) + M * z < q := by
    linarith only [hi, Nat.mul_le_mul a unit, b, Nat.mul_le_mul_left M c, Nat.zero_le (E * (k * T))]
  have low : M * Λ.y ≤ Λ.b := by nlinarith only [lo']
  have high {l} (o : l ≤ M + E) : Λ.b + l * Λ.y + 1 < q := by nlinarith only [hi', o]
  have column {y} (l : y ≤ R) : y * T + A * (k * T) < q := by simpa using inside l zero_le zero_le
  have level s := high (le_add_left (less s))
  let a (y : ℕ) s := grid q (y * T + A * (k * T)) (Λ.b + steps d s * Λ.y) 0 + B.s • p₁ + B.t • p₂
  let ν (y : ℕ) s := y • Λ.ν + Λ.ξ + steps d s • tiny Λ.g
  have all {R : ℕ} {p : ℕ → ι → Prop} := ((Set.finite_Iic R).eventually_all (l := F.𝒰) (p := p)).2
  filter_upwards [eventually_all.2 fun i : Bool => all fun y ly => all fun a (la : a ≤ k) => all fun x (lx : x ≤ i.toNat * T) => all fun b (lb : b ≤ i.toNat * T) =>
      have le : a * T + b * 1 ≤ 2 * (k * T) := by nlinarith only [la, few lb]
      sees (j := B.s) (a := A * (k * T)) ((has i y lx).add (plain i 0 0 Λ.ξ)) (has i a lb) (hg i) y0 wide big (by grw [le, ← mul_assoc]; gcongr; omega)
        (.inl ⟨by simpa using inside ly (few lx) le, rfl⟩) low (high le_self_add),
    eventually_all.2 fun i : Bool => sees (j := 0) (a := 0) ((plain false q 0 Λ.top).smul i.toNat) (plain false 0 0 0) (hg false) y0 wide big le_rfl
      (.inr ⟨rfl, by cases i <;> simp, rfl⟩) low (high le_self_add),
    eventually_all.2 fun s => all fun y ly => all fun x (lx : x ≤ T) => Box.Allows.size (j := B.s) (b := Λ.b) (.inl ⟨by simpa using inside ly (lx.trans unit) zero_le, rfl⟩)
      (((has true y (x := x) (by simpa)).add (plain _ (A * (k * T)) 0 Λ.ξ)).add ((hg _).smul (steps d s))) (by omega) (level s),
    all fun y ly => (B.short (.inl ⟨column ly, rfl⟩) (y := Λ.b) (by omega)).tiny B.soft (y • Λ.ν + Λ.ξ).2.1 (y • Λ.ν + Λ.ξ).2.2 B.pos.1,
    eventually_all.2 fun s => all fun y ly => (((B.both (column ly) (level s)).rk_act_sub_rk_act_le B.edges.1 B.comm (B.pos_tolerance true) (near_tiny (ν y s).2.1 _)).and
      (eventually_under inner (ν y s))).and (eventually_all.2 fun i =>
        (Box.Allows.cleaves (B := B) (i := i) (.inl ⟨column ly, rfl⟩) (level s)).loses (near_tiny (ν y s).2.1 _) (0 : twists F).2.1 (0 : twists F).2.2)]
    with n centre ends volume size dies V J Q π z reg onto co div
  have deg g : F.deg g n = degree F n g := rfl
  have val (ν : twists F) : ν.1 n = term n ν := rfl
  have split x y : grid q x y 0 = x • grid q 1 0 0 + y • grid q 0 1 0 := by rw [smul_grid, smul_grid, add_grid]; simp
  generalize grid q 1 0 0 = e₁, grid q 0 1 0 = e₂ at split
  have onto i a : Function.Surjective ((π ≫ (J i).π).app a) := ((J i).onto a).comp (onto a)
  refine ⟨fun i y x a b l => ?_, fun i => ?_, fun s y x ly lx => ?_, fun {y Q} l sees => ?_, fun {f} s y l rule => ?_⟩
  · obtain ⟨w, Ξ, h, mem⟩ := centre i y l.1 a l.2.1 x l.2.2.1 b l.2.2.2 V (J i) _ reg (onto i) co div
    refine ⟨w, Ξ, ?_, fun l o => by simpa only [map_add, map_nsmul] using (mem l o).imp_right And.right⟩
    convert h using 1 <;> simp only [map_add, map_nsmul, value_flat, split, deg, map_zero]; module
  · obtain ⟨w, Ξ, h, mem⟩ := ends i V (J false) _ reg (onto _) co div
    refine ⟨w, Ξ, ?_, (mem · · |>.2.1)⟩
    convert h using 1 <;> simp only [map_add, map_nsmul, value_flat, split, deg, map_zero, cond] <;> module
  · convert volume s y ly x lx V (J true) using 2 <;> simp only [map_add, map_nsmul, value_flat, deg, map_zero, cond] <;> module
  · refine le_of_tendsto (sees.tendsto_row (a := y • value n Λ.v + value n Λ.base) ((convex_nsmul (convex_value n Λ.v) y).add (convex_value n Λ.base))) ((size y l).mono fun i h => ?_)
    rw [div_div_eq_mul_div, div_le_iff₀ (unit_pos n i), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_of_eq_of_le (congrArg _ (by
      simp only [Products.Generic.Site.far, Products.Generic.Site.add, map_add, map_nsmul, value_flat, deg, val, Box.corner, split]; module)) h) V.pos.le
  obtain ⟨⟨rank, under⟩, loses⟩ := dies s y l
  let r := value n (y • Λ.v + Λ.base + steps d s • flat (point Λ.g, tiny Λ.g)); let w := twoFactorBound (steps d s • Λ.g)
  have here : (F.deg (a y s) + (ν y s).1) n = r + F.deg (B.corner Λ.b) n := by
    simp only [Pi.add_apply, val, a, ν, r, map_add, map_nsmul, value_flat, deg, Box.corner, (hg true).1, split]; module
  have there : steps d s • value n Λ.g + (y • value n Λ.v + value n Λ.base) = r + w := by rw [value_eq n Λ.g]; simp only [r, w, map_add, map_nsmul, value_flat]; module
  have cr : Cvx (r + w).1 := there ▸ (convex_nsmul (convex_value n Λ.g) _).add ((convex_nsmul (convex_value n Λ.v) y).add (convex_value n Λ.base))
  have ce : Cvx (B.ρ n).e.1 := (B.deg n).1 ▸ convex_flat ..
  have joins : Joins r (r + (B.ρ n).e) fun _ => (B.ρ n).s := ⟨convex_value .., (convex_value ..).add ce, fun _ => (B.ρ n).mem_of le_rfl⟩
  replace loses i : Lift.Loses ((J i).inner.twist (F.convex_deg (B.corner Λ.b) n)) r (r + w) (3 * (δ₁ * V.w)) := by
    have := loses i V (J i) (u := 0) (v := w); rw [here] at this; simp only [ZeroMemClass.coe_zero, Pi.zero_apply, add_zero, add_right_comm r _ w] at this
    have c := (convex_value n _ : Cvx r.1).add (F.convex_deg (B.corner Λ.b) n); have p := V.pos
    exact (this c c (cr.add (F.convex_deg ..)) le_rfl (steps d s • Λ.g).2.1 (((hg i).smul _).le zero_le (by have := level s; omega))).trans
      (by gcongr; cases i; exacts [B.pos.2.1.2, le_rfl])
  specialize rank V (J false) (J true) ?_ ?_
  · obtain ⟨x, e⟩ := exists_add_of_le (le_add_right (add_le_add (grid_mono (x := 1) (y := 1) (by nlinarith only [lo, unit, T0]) (by nlinarith only [lo', y0]))
      (nsmul_le_nsmul_left zero_le B.le.1)) : _ ≤ a y s)
    exact convex_add (narrow n) (convex_flat n x (y • Λ.ν + steps d s • tiny Λ.g)) (by
      change degree F n (a y s) + term n (ν y s) - _ - degree F n (grid q 1 1 0) = _; rw [show a y s = _ from e, (B.deg n).1]; simp only [ν, map_add]; abel)
  · have small o := And.intro (NNRat.cast_le.1 ((B.small o).1.trans (mul_le_of_le_one_left (NNRat.cast_nonneg _) one)))
      (NNRat.cast_le.1 ((B.small o).2.trans (mul_le_of_le_one_left (NNRat.cast_nonneg _) two)))
    obtain ⟨x, e⟩ := exists_add_of_le (show a y s + S.g ≤ ceiling S (grid q 1 1 0) q by
      simp only [a, ceiling, smul_add, ← add_assoc]; grw [show B.s • p₁ ≤ _ from (small · |>.1), show B.t • p₂ ≤ _ from (small · |>.2)]; simp only [smul_grid, add_grid]
      exact le_add_right (le_add_right (add_le_add (grid_mono (by have := column l; omega) (by have := level s; omega)) (le_self_nsmul zero_le (by omega)))))
    exact convex_add under (F.convex_deg x n) (by change degree F n (ceiling S (grid q 1 1 0) q) - (degree F n (a y s) + term n (ν y s)) = _; rw [e, map_add, map_add, deg]; abel)
  rw [here, add_right_comm r] at rank; rw [← add_assoc _ _ (B.ρ n).e, there, add_right_comm r]
  convert (rule joins rank).carry joins (steps d s • Λ.g).2.1 cr (convex_add cr ce (add_right_comm ..)) (loses false) (loses true) using 1
  exacts [rfl, rfl, by ring]

end FormsAsCovers.Summit.Prime.Interior
