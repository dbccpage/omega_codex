import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.BoxExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.ImageRanks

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
open FormsAsCovers.Summit.Products (xs)

theorem rankMod_one {V : Ends.Wide Y H} (Z : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) (J) :
    Summit.Strong.rankMod Z J (fun _ : Unit => b) (fun _ : Unit => b) (fun _ _ => Y.steady 1) = xs ⊤ (Z b) := by
  have one v : Ends.nearSectionMul V b b 1 v = v := by rw [Ends.nearSectionMul, sub_self, Tests.Filtration.of_one, RamanujanBound.GrMod.act_one]; rfl
  rw [Summit.Strong.rankMod, LinearMap.range_eq_top.2 fun v => ⟨v, funext fun _ => by simp [Ends.nearSectionBlockMap, one, show QuaternionForms.move J (1 : Y.flat.Fn) = 1 from map_one (moveHom _)]⟩,
    ← Submodule.pi_top .univ]
  exact congrArg ENNReal.toReal ((Rk.pi ..).trans (Fintype.sum_unique _))

variable [NeZero d] {F : Products.Lat.Frame ι X H} {E : Stage F} {𝒬 : Term.Query E} {I : Numbers} {π : Term.TestConstants d F.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {β : ι → ℕ} {x : 𝒬.Spot}

theorem View.tendsto_kernel {n} (V : View x.own n) (s : Term.Side E 𝒬.M.q') {σ} (eq : s.σ n = σ) (J : Face V.o (V.odd.ker σ) V.Z) (cv : Cvx σ.e.1) (p : Cvx a.1) :
    Tendsto (fun i => xs ⊤ ((x.kernel s n).1 (a + F.deg (x.own.far i) n)) / (x.own.unit n i / V.w)) atTop (𝓝 (rank J.inner a a)) := by
  let τ : Sect (E.Y n) H := ⟨σ.e, Term.mixed σ 1, by simpa [Term.mixed] using Term.odd_mem σ 0⟩
  have one b : Split.row (V.odd.ker σ) b = τ.rank V.M b := by
    have := Term.odd_ranks (σ := σ) (a := fun _ : Unit => b) (b := fun _ : Unit => b) V.odd fun _ _ => (E.Y n).all.one_mem_sub b
    rwa [LinearMap.range_eq_top.2 fun v => ⟨v, funext fun _ => by simpa [Model.block, Model.Over.mul] using! mul_self (M := V.M) (v ())⟩, ← Submodule.pi_top .univ, Rk.pi, Fintype.sum_unique,
      blockRank_unit] at this
  have _ a : IsLat (E.Y n).flat.C ((𝒬.ready.all 𝒬.ν 𝒬.ν' n).obj a) := (𝒬.stage.isTame.plain n).space a
  have two b : τ.rank (GradedSubmodules.quot (x.own.N n)) b = xs ⊤ ((x.kernel s n).1 b) := by
    have := Term.rankMod_kernel (σ := σ) (a := fun _ : Unit => b) (b := fun _ : Unit => b) (𝒬.ready.taut_pow ..) (𝒬.ready.follows 𝒬.ν 𝒬.ν' x.r 𝒬.s 𝒬.t n).2
      fun _ _ => (E.Y n).all.one_mem_sub b
    rw [rankMod_one, blockRank_unit] at this
    rw [Term.Query.Spot.kernel, Term.Side.pull_eq, eq]; exact this.symm
  rw [tendsto_nhds_unique (J.tendsto_row p) (by simpa only [one, add_assoc] using V.V.tendsto_rank τ p cv)]
  simpa only [two] using V.sees.tendsto_rank τ p cv

omit [NeZero d] in
theorem Box.Layout.near {W : Stage F} {S : Products.Generic.Site W} {q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ k T A M j} {B : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} (Λ : B.Layout k T A M) (room : j ≤ M) (i : Bool) :
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * B.σ false n)) V.Z) {a}, F.deg (B.corner (Λ.b + j * Λ.y) + i.toNat • grid q q 0 0) n = a →
      letI b := j • value n Λ.g + i.toNat • value n (flat (grid q q 0 0, Λ.top)) + F.deg (B.corner Λ.b) n; |rank J.inner b b - rank J.inner a a| ≤ 3 * (δ₂ * V.w) := by
  let r := j • Λ.g + i.toNat • flat (grid q q 0 0, Λ.top)
  have plain u v ν : B.Has false (flat (grid q u v 0, ν)) u v := ⟨rfl, (smul_zero q).trans_le (add_nonneg (nsmul_nonneg le_rfl _) (nsmul_nonneg B.pos.2.2.2 _))⟩
  have has : B.Has false r _ _ := (Λ.second.1.smul _).add ((plain ..).smul _)
  refine (Box.Allows.loses (j := 0) (b := Λ.b) (.inr ⟨rfl, by cases i <;> simp, rfl⟩) (plain _ _ 0) has _ (zero_add _) r.2.1 rfl (by have := Λ.room; grw [room]; omega)).mono
    fun n loses V J a eq => ?_
  rw [← map_nsmul (value n), ← map_nsmul (value n), ← map_add (value n)]
  have low : degree F n (point r) + F.deg (B.corner Λ.b) n = a := (F.deg_add ..).symm.trans <| eq ▸ congrArg (F.deg · n) (by
    rw [has.1, Box.corner, Box.corner, ← add_assoc, add_right_comm _ (B.t • p₂)]; simp [-nsmul_eq_mul, smul_grid, add_grid, add_comm])
  have le : a ≤ value n r + F.deg (B.corner Λ.b) n := low ▸ add_le_add (le_add_of_le_of_nonneg (le_add_of_nonneg_right ((tiny r).2.2 n).2) r.2.1) le_rfl
  have p : Cvx a.1 := eq ▸ F.convex_deg ..; have c : Cvx (value n r + F.deg (B.corner Λ.b) n).1 := (convex_value ..).add (F.convex_deg ..)
  have small : Lift.Loses J.inner a (value n r + F.deg (B.corner Λ.b) n) (3 * (δ₂ * V.w)) := by
    rw [← low, has.1]; simpa only [map_add (value n), value_flat, zero_smul, map_zero, add_zero] using! loses V J
  have u := le_of_tendsto_of_tendsto' (J.tendsto_bar p c le) (J.tendsto_row p) fun _ => div_le_div_of_nonneg_right (Split.bar_le_left ..) (sq_nonneg _)
  have v := le_of_tendsto_of_tendsto' (J.tendsto_bar p c le) (J.tendsto_row c) fun _ => div_le_div_of_nonneg_right (Split.bar_le_right ..) (sq_nonneg _)
  rw [Lift.Loses] at small; exact abs_le.2 ⟨by linarith only [small, v], by linarith only [small, u]⟩

set_option maxHeartbeats 800000 in
theorem Sited.growth (Z : Sited I π D₁ D₂ z₁ z₂ β x) (k : Fin (d + 1)) (room : k + I.o ≤ I.M) (slope : 0 ≤ 𝒬.M.l)
    (N : Term.Neutral (𝒬.site x.r (x.g + grid 𝒬.M.q' 0 (Z.place.side.row k) 0)) 𝒬.M (x.kernel Z.place.side) x.m) (mesh : 0 < 𝒬.M.q) :
    ∀ᶠ n in F.𝒰, ∀ (V : View x.own n) (J : Face (Y := ((E.pow 𝒬.ν').pow 𝒬.ν).Y n) V.o (V.odd.ker (1 * Z.B.σ false n)) V.Z), letI q := I.q₀ * (I.k * I.T)
      letI b (i : Bool) := (k + I.o) • value n Z.f.layout.g + i.toNat • value n (flat (grid q q 0 0, Z.f.layout.top)) + F.deg (Z.B.corner Z.f.b) n
      |rank J.inner (b true) (b true) - 𝒬.M.l * rank J.inner (b false) (b false) - N.γ * V.w| ≤ (4 + 3 * 𝒬.M.l) * (I.μ₂ * x.m * V.w) := by
  have q0 : I.q₀ * (I.k * I.T) ≠ 0 := by have := Z.f.room; omega
  filter_upwards [N.growth _ Z.B.pos.2.1.1, eventually_all.2 (Z.f.layout.near room)] with n growth near V J
  let a (i : Bool) := F.deg (grid 𝒬.M.q' 0 (Z.place.side.row k) 0 + Products.Steps.tick .one 𝒬.M.q (i.toNat * 𝒬.M.q)) n
  replace near i := near i V J (a := a i) (congrArg (F.deg · n) (congrArg₂ _ (Z.corner.2 k).symm (by
    clear * - q0 mesh; generalize I.q₀ * _ = q at q0; cases i <;> simp [grid, Products.Steps.tick, q0, mesh.ne'])))
  have lim i := V.tendsto_kernel (a := a i) Z.place.side (by rw [Z.same.2.2.2.2, one_mul]; rfl) J (by rw [one_mul]; exact convex_of (convex_flat ..) (Z.B.deg n).2) (F.convex_deg ..)
  have key := le_of_tendsto (b := I.μ₂ * x.m * V.w) (((lim true).sub ((lim false).const_mul 𝒬.M.l)).sub_const (N.γ * V.w)).abs (growth.mono fun j h => by
    have p := unit_pos (S := x.own) n j; have := V.pos
    have row i : a i + F.deg (x.own.far j) n = F.deg (((𝒬.site x.r (x.g + grid 𝒬.M.q' 0 (Z.place.side.row k) 0)).row 𝒬.M (i.toNat * 𝒬.M.q)).far j) n :=
      (F.deg_add ..).symm.trans (congrArg (F.deg · n) (by simp only [Products.Generic.Site.far, Products.Generic.Site.add]; abel))
    rw [row, row, show true.toNat * 𝒬.M.q = _ from one_mul _, show false.toNat * 𝒬.M.q = _ from zero_mul _,
      show ∀ u v : ℝ, u / (x.own.unit n j / V.w) - 𝒬.M.l * (v / (x.own.unit n j / V.w)) - N.γ * V.w = (u - 𝒬.M.l * v - N.γ * x.own.unit n j) / x.own.unit n j * V.w from
        fun _ _ => by field_simp, abs_mul, abs_div, abs_of_pos p, abs_of_pos V.pos]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ p).2 h) V.pos.le)
  have join {a b u v γ δ : ℝ} (p : |u - a| ≤ 3 * δ) (q : |v - b| ≤ 3 * δ) (r : |a - 𝒬.M.l * b - γ| ≤ δ) : |u - 𝒬.M.l * v - γ| ≤ (4 + 3 * 𝒬.M.l) * δ := by
    rw [abs_le] at p q r ⊢; exact ⟨by linear_combination p.1 + r.1 + 𝒬.M.l * q.2, by linear_combination p.2 + r.2 + 𝒬.M.l * q.1⟩
  exact join (near true) (near false) key

end FormsAsCovers.Summit.Prime.Interior
