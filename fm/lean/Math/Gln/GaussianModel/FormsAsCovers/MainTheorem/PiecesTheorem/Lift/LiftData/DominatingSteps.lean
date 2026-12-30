import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.StepsAndTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Points

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open Summit.Main Choices Transport Filter
open Grand.Limit (majorant Divisors)
open Products.Lat (grid)
open Summit.Main.Choices.Frame (dir_eq dir_nonneg)
open Products.Rough (convex_add convex_smul convex_nsmul convex_of)

local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {𝒬 : Term.Query E} {I π D₁ D₂ z₁ z₂ β} {x : 𝒬.Spot}
  (Z : Sited I π D₁ D₂ z₁ z₂ β x) (n : ι)

omit [NeZero d] in
theorem ample_value {u : rows F} (h : IsWide (tiny u)) : IsAmple (X.self.all.rich H) (value n u) := by rw [value_eq, add_right_comm, add_comm]; exact (h n).add (u.2.2 n)

theorem Sited.nonzero (Z : Sited I π D₁ D₂ z₁ z₂ β x) : I.q₀ ≠ 0 ∧ I.k ≠ 0 ∧ I.T ≠ 0 := by simpa using Z.f.room.2.1.ne_bot

theorem Sited.second_eq : value n Z.f.layout.g = (2 * I.q₀ : ℝ)⁻¹ • (F.dir .two n + D₂ + F.dir .two n) + term n Z.f.ν := by
  obtain ⟨_, _, _⟩ := Z.nonzero
  change degree F n (grid _ 0 Z.f.y 0 + grid _ 0 Z.f.y 0) + term n (Z.f.ν + 0) + (0 + (Z.f.y / (2 * (I.q₀ * (I.k * I.T) : ℕ)) : ℝ) • D₂) = _
  simp only [add_zero, degree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, grid, F.deg_add, F.deg_by, Z.steps.1]; push_cast; match_scalars <;> field_simp <;> ring

theorem Sited.first_eq : value n Z.f.layout.e = (I.q₀ * (I.k * I.T) : ℝ)⁻¹ • (F.dir .one n + D₁) + term n Z.f.ν ∧
    I.k • value n Z.f.layout.v = (I.q₀ : ℝ)⁻¹ • F.dir .one n + I.k • term n Z.f.layout.ν := by
  obtain ⟨_, _, _⟩ := Z.nonzero
  change degree F n (grid _ 1 0 0) + term n Z.f.ν + ((I.q₀ * (I.k * I.T) : ℕ) : ℝ)⁻¹ • D₁ = _ ∧ _
  simp only [value_flat, degree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, grid, F.deg_add, F.deg_by]; push_cast; constructor <;> match_scalars <;> field_simp <;> ring

theorem Sited.tiny_le : (0 ≤ F.dir .two n → term n Z.f.ν ≤ value n Z.f.layout.g) ∧ (0 ≤ F.dir .one n → term n Z.f.ν ≤ value n Z.f.layout.e ∧ 0 ≤ I.k • value n Z.f.layout.v) := by
  have key {c : ℝ} {u : Deg H} (p : 0 ≤ u) (q : 0 ≤ c := by positivity) : 0 ≤ c • u := fun x => mul_nonneg q (p x)
  rw [Z.second_eq, (Z.first_eq n).1, (Z.first_eq n).2]
  exact ⟨fun p => le_add_of_nonneg_left (key (add_nonneg (add_nonneg p Z.B.pos.2.2.2) p)),
    fun p => ⟨le_add_of_nonneg_left (key (add_nonneg p Z.B.pos.2.2.1)), add_nonneg (key p) (nsmul_nonneg (Z.f.layout.ν.2.2 n).2 _)⟩⟩

theorem Sited.above {r : ℝ} : (2 * I.q₀ ≤ r → Cvx (r • value n Z.f.layout.g - (F.dir .two n + D₂) - F.dir .two n).1) ∧
    (I.q₀ * (I.k * I.T) ≤ r → Cvx (r • (I.k • value n Z.f.layout.v + value n Z.f.layout.e) - (F.dir .one n + D₁) - F.dir .one n).1) := by
  obtain ⟨_, _, _⟩ := Z.nonzero
  refine ⟨fun l => convex_add (convex_smul (convex_value n Z.f.layout.g) (sub_nonneg.2 l)) (convex_nsmul (convex_term n Z.f.ν) (2 * I.q₀)) ?_, fun l =>
    convex_add (convex_smul (convex_value n (I.k • Z.f.layout.v + Z.f.layout.e)) (sub_nonneg.2 l)) (convex_add (convex_nsmul (convex_term n (I.k • Z.f.layout.ν + Z.f.ν)) (I.q₀ * (I.k * I.T)))
      (convex_smul (t := I.k * I.T - 1) (F.convex_deg (Products.Lat.Dir.one.by 1) n) (sub_nonneg.2 (mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)))) rfl) ?_⟩ <;>
    simp only [map_add, map_nsmul, Z.second_eq, Z.first_eq n, F.deg_by] <;> push_cast <;> match_scalars <;> field_simp <;> ring

theorem Sited.corner_le (small : I.θ₂ ≤ 1) {j} (l : j ≤ I.M) : Cvx (F.dir .two n - F.deg (Z.B.corner (Z.f.b + j * Z.f.layout.y)) n).1 := by
  obtain ⟨u, e⟩ := exists_add_of_le (show Z.B.corner (Z.f.b + j * Z.f.layout.y) ≤ Products.Lat.Dir.two.by 1 by
    grw [Box.corner, show Z.B.t • grid I.u₂ 0 1 0 ≤ _ from fun o => NNRat.cast_le.1 ((Z.B.small o).2.trans (mul_le_of_le_one_left (NNRat.cast_nonneg _) small)), add_grid]
    refine (grid_mono (v := 2 * (I.q₀ * (I.k * I.T))) le_rfl (by have : Z.f.b + I.M * Z.f.layout.y + 1 < _ := Z.f.room.2.2.2; grw [l]; omega)).trans_eq ?_
    simp [grid, Z.nonzero])
  exact convex_of (F.convex_deg u n) (by rw [sub_eq_iff_eq_add', ← F.deg_add, ← e, F.deg_by]; simp)

end

variable {G : Given} {C : Choices G} [C.HasGrids] {Q H} {F : C.Frame Q H} {D D' W : C.T.P → ℝ} {ρ r : ℝ} {i : Fin 2}

theorem _root_.FormsAsCovers.Summit.Main.Choices.ExtraPolytope.FactorPolytopeData.round {P : C.ExtraPolytope (ρ • D)} {p} (O : P.FactorPolytopeData F i p) (eq : Q i = W + P.R) (cv : Cvx W) (pos : 0 < ρ) (le : Cvx (D - D')) (n) :
    Cvx ((F.frame.dir (![.two, .one] i) n + O.D).1 - ρ • D' ∘ C.place i) :=
  ((((C.lifting_place i).pulls ((cv.add P.round.1).add (le.const_mul pos.le))).add ((Near.Top.plus_far C i).1.const_mul (F.pos n).1.le)).add
    ((C.convex_points i).2.2.const_mul (F.pos n).2.1.le)).congr fun p => by rw [Submodule.coe_add, dir_eq, O.eq, eq]; dsimp; ring

theorem _root_.FormsAsCovers.Summit.Main.Choices.ExtraPolytope.exists_bound (P : C.ExtraPolytope D) : ∃ B : (Summit.convex (C.T.P × ℝ)).Convex, ∀ {Q H} {F : C.Frame Q H} {p} (O : P.FactorPolytopeData F 1 p) (k : ℕ) (n),
    (k • O.z n).1 ∈ (· ∘ C.place 1) '' {u : C.T.P → ℝ | u ∘ Prod.fst ∈ Deg B ∧ Cvx u ∧ 0 ≤ u} :=
  (eventually_countable_forall.2 fun l => Near.Top.eventually_deg ((Fibres.Lifting.toLine C.total).pulls (P.plus l).1)).exists.imp fun _ h _ _ _ _ O k n =>
    let ⟨l, e⟩ := (O.spare n).1; ⟨k • P.edge l, ⟨nsmul_mem (h l) k, (Summit.convex _).Convex.nsmul_mem (P.plus l).1 k, nsmul_nonneg (P.plus l).2 k⟩, (congrArg (k • ·) e).symm⟩

namespace Sited
variable {E : Products.Lat.Stage F.frame} {𝒬 : Term.Query E} {I : Numbers} {π : Term.TestConstants C.dim F.frame.r₁} {D₁ D₂ z₁ z₂ β} {x : 𝒬.Spot} (Z : Sited I π D₁ D₂ z₁ z₂ β x) {n : F.ι}

theorem wish {y : ℝ} (round : Cvx ((F.frame.dir .one n + D₁).1 - ρ • D ∘ C.place 1)) (cv : Cvx D) (plus : 0 ≤ Q 1) (l : y ≤ ρ / (I.q₀ * (I.k * I.T))) :
    0 ≤ (value n Z.f.layout.e).1 ∧ Cvx ((value n Z.f.layout.e).1 - y • D ∘ C.place 1) :=
  ⟨(Z.f.ν.2.2 n).2.trans ((Z.tiny_le n).2 (dir_nonneg plus n)).1, (((round.const_mul (show 0 ≤ (I.q₀ * (I.k * I.T) : ℝ)⁻¹ by positivity)).add (convex_term n Z.f.ν)).add
    (((C.lifting_place 1).pulls cv).const_mul (sub_nonneg.2 l))).congr fun p => by rw [(Z.first_eq n).1]; dsimp; ring⟩

set_option maxHeartbeats 1600000 in
theorem isShaped {a} (pad : F.IsPadded Z.f.ν) (strict : ∃ δ > (0 : ℝ), δ • majorant ≤ H.1) (cv : Cvx (Q i)) (plus : 0 ≤ Q i)
    (round : Cvx ((F.frame.dir (![.two, .one] i) n + ![D₂, D₁] i).1 - ρ • D ∘ C.place i)) (pos : 0 < ρ) (small : I.θ₂ ≤ 1 ∧ boxRowCount C.top I.N ≤ I.M)
    (large : (ρ⁻¹ + 1) * ![(2 * I.q₀ : ℝ), I.q₀ * (I.k * I.T)] i + (I.A + (I.k + (C.dim + 1)) : ℕ) ≤ r) : Z.IsShaped n i D (C.factorParameters a (some i)).lines r := by
  have c0 : 0 ≤ ![(2 * I.q₀ : ℝ), I.q₀ * (I.k * I.T)] i := by clear * -; fin_cases i <;> dsimp <;> positivity
  have above {r : ℝ} : ![(2 * I.q₀ : ℝ), I.q₀ * (I.k * I.T)] i ≤ r → Cvx (r • Z.stride n i - (F.frame.dir (![.two, .one] i) n + ![D₂, D₁] i) - F.frame.dir (![.two, .one] i) n).1 :=
    match i with | 0 => (Z.above n).1 | 1 => (Z.above n).2
  have flat : Cvx (F.frame.dir (![.two, .one] i) n).1 := convex_of (F.frame.convex_deg ((![.two, .one] i : Products.Lat.Dir).by 1) n) (by rw [F.frame.deg_by, NNRat.cast_one, one_smul])
  have whole : Cvx (F.frame.dir (![.two, .one] i) n + ![D₂, D₁] i).1 := by clear * - Z; fin_cases i; exacts [(Z.f.round n).2, (Z.f.round n).1]
  obtain ⟨u, eq, wide⟩ : ∃ u : rows F.frame, Z.stride n i = value n u ∧ F.IsPadded (tiny u) := by
    clear * - pad; fin_cases i
    exacts [⟨Z.f.layout.g, rfl, (congrArg _ (add_zero Z.f.ν)).mpr pad⟩, ⟨I.k • Z.f.layout.v + Z.f.layout.e, by rw [map_add, map_nsmul]; rfl, pad.add _⟩]
  obtain ⟨⟨γ, low⟩, δ, δ0, le⟩ := And.intro pad.strict strict
  obtain ⟨γ0, low⟩ := low n
  replace low : _ ≤ (Z.stride n i).1 := low.trans <| by
    clear * - plus; fin_cases i
    exacts [(Z.tiny_le n).1 (dir_nonneg plus n), have k := (Z.tiny_le n).2 (dir_nonneg plus n); le_add_of_nonneg_of_le (α := Deg H) k.2 k.1]
  have inv := mul_nonneg (inv_pos.2 pos).le c0; have nat := (I.A + (I.k + (C.dim + 1))).cast_nonneg (α := ℝ)
  refine ⟨eq ▸ ample_value n wide.wide,
    ⟨_, mul_pos γ0 δ0, (mul_smul ..).trans_le ((smul_le_smul_of_nonneg_left le γ0.le).trans low)⟩, fun {Φ} p e => ?_, ?_, fun υ m => ?_, ?_⟩
  · have zero : H.1 = (0 : ℝ) • H.1 := (zero_smul ℝ H.1).symm ▸ F.frame.big.nonneg.antisymm' fun q =>
      nonpos_of_mul_nonpos_right (((low q).trans (le_add_of_nonneg_right (p q))).trans_eq congr(($e).1 q)) γ0
    exact F.frame.big.pos.ne' (by rw [zero, C.top.vol_smul H.2 le_rfl, zero_pow (NeZero.ne _), zero_mul])
  · exact ((((above (r := ρ * r) ((inv_mul_le_iff₀ pos).1 (by linarith only [large, c0, nat]))).add flat).add round).const_mul (inv_pos.2 pos).le).congr fun p => by dsimp; field_simp; ring
  · obtain ⟨line, rest⟩ := Strong.convex_lines C a i υ m
    have under : Cvx ((F.frame.dir (![.two, .one] i) n).1 - F.N n • (υ ⊔ 0)) := ((((C.lifting_place i).pulls cv).add (rest.const_mul (F.pos n).1.le)).add
      ((C.convex_points i).2.2.const_mul (F.pos n).2.1.le)).congr fun p => by rw [dir_eq]; dsimp; ring
    replace line : Cvx (F.N n • (υ ⊔ 0)) := line.const_mul (F.pos n).1.le
    exact ⟨⟨_, Fibres.deg_le (H := ⟨_, flat⟩) (F.frame.dir _ n).2 ⟨1, by rw [one_smul]; exact ⟨flat.add line, under⟩⟩⟩, rfl, line,
      (((above (r := r) (by linarith only [large, inv, nat])).add whole).add under).congr fun p => by dsimp; ring⟩
  have more := convex_add (above (r := r - I.A) (by rw [Nat.cast_add] at large; linarith only [large, inv, (I.k + (C.dim + 1)).cast_nonneg (α := ℝ)])) whole rfl
  replace large : (I.A + (I.k + (C.dim + 1)) : ℕ) ≤ r := by linarith only [large, inv, c0]
  have key {g t w c : Deg H} {j : ℕ} (l : j ≤ I.A) (p : Cvx g.1) (q : Cvx (( r - I.A) • g - w - t + w).1) (x : Cvx c.1) (y : Cvx (t - c).1) :
      Cvx (r • g + (j • g - c)).1 ∧ Cvx (r • g - (j • g - c)).1 :=
    ⟨convex_add (convex_add q y rfl) (convex_nsmul p (I.A + j)), convex_add (convex_add q y rfl) (convex_add (convex_smul p (sub_nonneg.2 (Nat.cast_le.2 l))) (convex_nsmul x 2) rfl)⟩
  have other {v e : Deg H} {j : ℕ} (l : (I.A + j : ℕ) ≤ r) (p : Cvx v.1) (q : Cvx e.1) :
      Cvx (r • (v + e) + (-(I.A • v) + j • e)).1 ∧ Cvx (r • (v + e) - (-(I.A • v) + j • e)).1 := have k := convex_smul (convex_add p q rfl) (sub_nonneg.2 l)
    ⟨convex_add k (convex_add (convex_nsmul p j) (convex_nsmul q (I.A + 2 * j)) rfl), convex_add k (convex_add (convex_nsmul p (2 * I.A + j)) (convex_nsmul q I.A) rfl)⟩
  clear * - more large key other small; fin_cases i
  exacts [key (small.2.trans Z.f.room.1) (convex_value n Z.f.layout.g) more (F.frame.convex_deg ..) (Z.corner_le n small.1 small.2),
    other large (convex_nsmul (convex_value n Z.f.layout.v) _) (convex_value n Z.f.layout.e)]

end Sited
end FormsAsCovers.Summit.Prime.Interior
