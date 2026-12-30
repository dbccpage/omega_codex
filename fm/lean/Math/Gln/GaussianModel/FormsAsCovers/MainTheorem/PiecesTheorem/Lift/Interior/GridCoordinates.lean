import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.TwoInteriors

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
open Fibres.Finer.FibreRefinement (Halves)
open FormsAsCovers.Summit.Products.Rough (pre)

variable {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {q N : ℕ} {p₁ p₂ : Products.Lat.Point} {m δ₁ δ₂ θ₁ θ₂ : ℝ} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H}

theorem IsEven.mono {p g} (h : IsEven S δ₂ N p g) (l : δ₂ ≤ δ₁) : IsEven S δ₁ N p g := fun ν ξ w => (h ν ξ w).mono fun _ h V => (h V).mono (mul_le_mul_of_nonneg_right l V.pos.le)

theorem eventually_under {g : Products.Lat.Point} (pos : g.Pos) (ν : twists F) : ∀ᶠ n in F.𝒰, Cvx (degree F n g - term n ν).1 := by
  obtain ⟨θ, p, le⟩ := Pi.exists_forall_pos_add_lt (x := 0) (y := fun i => (g i : ℝ)) fun i => NNRat.cast_pos.2 (pos i)
  exact (ν.2.1 θ p).mono fun n h => convex_add h.2 (Products.Lat.Frame.convex_sub (F := F) (g := 1) (e := g) (s := θ) (t := 1) (fun i => by simpa using (le i).le) n)
    (by change F.deg g n - ν.1 n = _; module)

def flat : Products.Lat.Point × twists F →+ rows F where
  toFun p := ⟨(p.1, p.2, 0), le_rfl, fun n => (add_zero (degree F n p.1)).symm ▸ F.convex_deg p.1 n⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (by simp)

@[simp] theorem point_flat (p) : point (F := F) (flat p) = p.1 := rfl
@[simp] theorem tiny_flat (p) : tiny (F := F) (flat p) = p.2 := rfl
@[simp] theorem twoFactorBound_flat (p) : twoFactorBound (F := F) (flat p) = 0 := rfl
theorem value_flat (n) (p : _ × twists F) : value n (flat p) = degree F n p.1 + term n p.2 := add_zero _

namespace Box
variable (B : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂) {i : Bool} {x y j : ℕ} {r r' : rows F}

abbrev σ (i : Bool) := cond i (B.ρ * B.τ) B.τ
abbrev corner (y : ℕ) := grid q 0 y 0 + B.t • p₂

def Has (_ : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂) (i : Bool) (r : rows F) (x y : ℕ) : Prop := point r = grid q x y 0 ∧ q • twoFactorBound r ≤ x • cond i D₁ 0 + y • D₂

def Allows (i : Bool) (j x : ℕ) : Prop := x < q ∧ j = B.s ∨ i = false ∧ x ≤ q ∧ j = 0

variable {B}

theorem Has.add {u v} (h : B.Has i r x y) (k : B.Has i r' u v) : B.Has i (r + r') (x + u) (y + v) :=
  ⟨by rw [map_add, h.1, k.1, add_grid], by rw [map_add, smul_add]; exact (add_le_add h.2 k.2).trans_eq (by module)⟩
theorem Has.smul (h : B.Has i r x y) (k : ℕ) : B.Has i (k • r) (k * x) (k * y) :=
  ⟨by rw [map_nsmul, h.1, smul_grid], by rw [map_nsmul, smul_comm]; exact (nsmul_le_nsmul_right h.2 k).trans_eq (by module)⟩

theorem Has.le (h : B.Has i r x y) (a : x ≤ q) (b : y < q) : twoFactorBound r ≤ cond i (D₁ + D₂) D₂ := fun p => by
  have := h.2 p; have x0 : 0 ≤ D₁.1 p := B.pos.2.2.1 p; have y0 : 0 ≤ D₂.1 p := B.pos.2.2.2 p
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos (α := ℝ).2 (zero_le.trans_lt b))
  cases i <;> simp at this ⊢; exacts [by grw [this, b], by grw [this, a, b, mul_add]]

theorem Allows.mono (h : B.Allows i j x) (l : y ≤ x) : B.Allows i j y := h.imp (.imp_left l.trans_lt) (.imp_right (.imp_left l.trans))
theorem Allows.le (h : B.Allows i j x) : x ≤ q := h.elim (·.1.le) (·.2.1)

theorem Allows.cleaves (h : B.Allows i j x) (l : y + 1 < q) : SplitsRowsNear S (B.σ i) (grid q x y 0 + j • p₁ + B.t • p₂) (cond i δ₁ δ₂) fun _ => cond i (D₁ + D₂) D₂ := by
  cases i; · exact B.second (h.imp_right (·.2)) l
  obtain ⟨a, rfl⟩ := h.resolve_right (by simp); exact B.both a l

theorem Allows.even {u v} (h : B.Allows i j (x + (N + 1) * u)) (l : y + (N + 1) * v + 1 < q) (a : N * u ≤ x) (b : N * v ≤ y) :
    IsEven S (cond i δ₁ δ₂) N (grid q u v 0) (grid q x y 0 + j • p₁ + B.t • p₂) := (B.even (h.imp_right (·.2)) l a b).mono (by cases i; exacts [le_rfl, B.pos.2.1.2])

theorem Allows.low (h : B.Allows i j x) (n) : Cvx (B.σ i n).e.1 ∧ Cvx (degree F n (j • p₁ + B.t • p₂) + term n (B.ν₁ + B.ν₂) - (B.σ i n).e).1 := by
  obtain ⟨⟨a, ea⟩, b, eb⟩ := And.intro (exists_add_of_le B.le.1) (exists_add_of_le B.le.2)
  cases i <;> simp only [σ, cond, Pi.mul_apply, Sect.e_mul, B.deg n]
  · exact ⟨convex_flat .., convex_of (convex_flat n (j • p₁ + b • p₂) B.ν₁) (by simp only [eb, map_add, map_nsmul]; module)⟩
  exact ⟨(convex_flat ..).add (convex_flat ..), convex_of (convex_flat n (a • p₁ + b • p₂) (0 : twists F))
    (by simp only [(h.resolve_right (by simp)).2, ea, eb, map_add, map_nsmul, map_zero]; module)⟩

theorem pos_tolerance (B : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂) : ∀ i, 0 < cond i δ₁ δ₂ | false => B.pos.2.1.1 | true => B.pos.2.1.1.trans_le B.pos.2.1.2

theorem Allows.loses {u b} (h : B.Allows i j x) (k : B.Has i r x u) (k' : B.Has i r' x u) (ν) (twist : tiny r + ν = tiny r') (le : twoFactorBound r ≤ twoFactorBound r') (e : u + b = y) (l : y + 1 < q) :
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * B.σ i n)) V.Z), letI a r := value n (r + flat (j • p₁, 0)) + degree F n (B.corner b)
      Lift.Loses J.inner (a r) (a r') (3 * (cond i δ₁ δ₂ * V.w)) := by
  filter_upwards [(h.cleaves l).loses (near_tiny (tiny r).2.1 _) ν.2.1 ν.2.2] with n loses V J
  have eq {r} (k : B.Has i r x u) : value n (r + flat (j • p₁, 0)) + degree F n (B.corner b) = degree F n (grid q x y 0 + j • p₁ + B.t • p₂) + term n (tiny r) + twoFactorBound r := by
    rw [map_add, value_flat, value_eq, k.1, show grid q x y 0 = _ by simpa only [e, add_zero] using (add_grid q x u 0 b).symm]; simp only [map_add, map_zero]; abel
  have cv {r} (k : B.Has i r x u) := eq k ▸ show Cvx (_ + degree F n (B.corner b)).1 from (convex_value n (r + flat (j • p₁, 0))).add (F.convex_deg _ n)
  have up := cv k'
  rw [eq k, eq k']; rw [← twist, map_add (term n), ← add_assoc] at up ⊢
  exact loses V J (convex_flat n _ (tiny r)) (cv k) up r.2.1 le (k'.le h.le (by omega))

theorem Allows.size [NeZero d] {u b} (h : B.Allows i j x) (k : B.Has i r x u) (e : u + b = y) (l : y + 1 < q) : ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * B.σ i n)) V.Z),
    letI a := value n (r + flat (j • p₁, 0)) + degree F n (B.corner b); rank J.inner a a ≤ (2 * m + 3 * cond i δ₁ δ₂) * V.w := by
  filter_upwards [(h.cleaves l).loses (near_tiny (tiny r).2.1 _) (0 : twists F).2.1 (0 : twists F).2.2,
    (B.short (h.imp_right (·.2)) l).tiny B.soft (tiny r).2.1 (tiny r).2.2 B.pos.1] with n loses short V J
  have cv := convex_flat n (grid q x y 0 + j • p₁ + B.t • p₂) (tiny r)
  have eq : value n (r + flat (j • p₁, 0)) + degree F n (B.corner b) = degree F n (grid q x y 0 + j • p₁ + B.t • p₂) + term n (tiny r) + twoFactorBound r := by
    rw [map_add, value_flat, value_eq, k.1, show grid q x y 0 = _ by simpa only [e, add_zero] using (add_grid q x u 0 b).symm]; simp only [map_add, map_zero]; abel
  specialize loses V J (u := 0) (v := twoFactorBound r); simp only [ZeroMemClass.coe_zero, Pi.zero_apply, add_zero] at loses
  have up := eq ▸ show Cvx (_ + degree F n (B.corner b)).1 from (convex_value n (r + flat (j • p₁, 0))).add (F.convex_deg _ n)
  have small : rank V.V.inner _ _ ≤ 2 * m * V.w := le_of_tendsto (V.sees.tendsto_row cv) (short.mono fun i l => by
    rw [div_div_eq_mul_div, div_le_iff₀ (unit_pos n i), mul_right_comm]; exact mul_le_mul_of_nonneg_right l V.pos.le)
  have one := le_of_tendsto_of_tendsto' (J.tendsto_row cv) (V.V.tendsto_row cv) fun _ =>
    div_le_div_of_nonneg_right (Products.Rough.ex_mono le_rfl (V.odd.ker_one.trans_le (bot_le (a := V.odd.ker _)) _)) (sq_nonneg _)
  have two := le_of_tendsto_of_tendsto' (J.tendsto_bar cv up (le_add_of_nonneg_right r.2.1)) (J.tendsto_row cv) fun _ => div_le_div_of_nonneg_right (Split.bar_le_left ..) (sq_nonneg _)
  specialize loses cv cv up le_rfl r.2.1 (k.le h.le (by omega))
  rw [show (F.deg _ + (tiny r).1) n = degree F n _ + term n (tiny r) from rfl] at loses; rw [eq]; linarith

end Box

theorem exists_sees (d N o T k L : ℕ) [NeZero d] : ∃ M : ℕ, ∃ C > (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F}
    {S : Products.Generic.Site W} {q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {B : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {i c e g j u a b x y K}, B.Has i c u 0 → B.Has i e x 0 → B.Has i g 0 y →
    0 < y → IsWide (tiny g) → L ⊔ Summit.Generic.reach d ≤ K → M * x ≤ a → B.Allows i j (u + a + M * x) → M * y ≤ b → b + M * y + 1 < q →
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * B.σ i n)) V.Z) {Q : (W.Y n).Mod H} (π : Q ⟶ J.Q) {z : Bool → _}, IsRegular Q → (∀ a, Function.Surjective (π.app a)) →
      Cvx V.o.1 → (∀ i, letI a := Lift.steps d i • value n g; Products.Lat.Divides (W.Y n) (z i) a (d • a.1)) →
      ∃ v Ξ, Lift.IsCentre J.inner (degree F n (B.corner b)) v o T k K z (value n g) (value n (e + g)) (value n (c + flat (grid q a 0 0 + j • p₁, 0))) Ξ (C * (cond i δ₁ δ₂ * V.w)) ∧
        ∀ k ≤ L, k • value n e ∈ Ξ ∧ k • value n g ∈ Ξ ∧ ∀ j ≤ L, k • value n e + j • value n g ∈ Ξ := by
  obtain ⟨M, R, C, pos, h⟩ := exists_centre d o T k L
  refine ⟨M + N + R + 1, C, pos, ?_⟩
  intro P ι _ X H F W S q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂ B i c e g j u a b x y K hc he hg y0 wide big lo hi lo' hi'
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (exists_add_of_le (show M * x ≤ a by nlinarith only [lo])) (exists_add_of_le (show M * y ≤ b by nlinarith only [lo']))
  refine h (s := j • p₁ + B.t • p₂) (b := point c + grid q a b 0) (N := N) (B.pos_tolerance i) wide big hi.low ?_
    (fun n => convex_add (c.2.2 n) (F.convex_deg (grid q a b 0) n) (by simp only [map_add, twoFactorBound_flat, add_zero]; exact add_right_comm ..))
    (le_of_eq_of_le (by simp only [map_add, twoFactorBound_flat, add_zero]) ((hc.add ((he.add hg).smul R)).le (hi.mono (by nlinarith only)).le (by nlinarith only [hi']))) fun r l t o => ?_
  · simp only [map_add, point_flat, he.1, hg.1, Box.corner]; rw [smul_add, smul_grid, smul_grid]
    have : grid q (M * x + a) 0 0 + grid q 0 (M * y + b) 0 = grid q a b 0 + (grid q (M * x) (M * 0) 0 + grid q (M * 0) (M * y) 0) := by simp [add_grid, add_comm]
    convert congr(point c + (j • p₁ + B.t • p₂) + $this) using 1 <;> abel
  rw [map_add, map_nsmul, map_nsmul, hc.1, he.1, hg.1, add_assoc, add_comm, ← add_assoc, map_add, he.1, hg.1]; simp only [smul_grid, add_grid, mul_zero, add_zero, zero_add]
  replace l := Nat.mul_le_mul_right x l; replace o := Nat.mul_le_mul_right y o
  exact ⟨(hi.mono (by nlinarith only [l])).cleaves (by nlinarith only [hi', o]),
    (hi.mono (by nlinarith only [l])).even (by nlinarith only [hi', o]) (by nlinarith only [lo]) (by nlinarith only [lo'])⟩

theorem Short.cleaves {g D δ} (short : Short S g m) (soft : IsSoft S) (pos : 0 < δ) (zero : D = 0) : SplitsRowsNear S 1 g δ D :=
  have one : HasDeg (W := W) F 1 0 := ⟨(0 : twists F).2.1.congr fun n => sub_eq_zero.2 (map_zero (degree F n)).symm, fun _ => (convex P).Convex.zero_mem⟩
  (Interior.cleaves (g := g) (m := m) (x := gen S 1 g) (δ := δ / 8) soft one one (one_mul 1) (by simp)
    (fun n => by rw [zero, Pi.zero_apply, sub_zero]; exact .of_mem (one.2 n) (Sect.mem 1)) (by positivity) (by simp [short]; positivity)).mono (by linarith)

theorem exists_flat (d N : ℕ) : ∃ M C : ℕ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F}
    {S : Products.Generic.Site W} {q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {B : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {i j a b x y} (e : Bool) {ν : twists F} (ξ : twists F),
    IsWide ν → M * x ≤ a → B.Allows i j (a + M * x) → M * y ≤ b → b + M * y + 1 < q → ∀ᶠ n in F.𝒰, ∀ (V : View S n) (Q : Face V.o (V.odd.ker (1 * cond e B.τ 1 n)) V.Z),
      IsRound Q.inner (degree F n (grid q x y 0) + term n ν) (degree F n (grid q a b 0 + j • p₁ + B.t • p₂) + term n (B.ν₁ + B.ν₂ + M • ν + ξ)) (C * (δ₂ * V.w)) := by
  obtain ⟨C, key⟩ := exists_middle d
  refine ⟨C + N + 1, C, ?_⟩
  intro P ι _ X H F W S q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂ B i j a b x y e ν ξ wide lo hi lo' hi'
  replace hi : B.Allows false j _ := hi.imp_right (⟨rfl, ·.2⟩)
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (exists_add_of_le (show C * x ≤ a by nlinarith only [lo])) (exists_add_of_le (show C * y ≤ b by nlinarith only [lo']))
  refine (key (S := S) (σ := cond e B.τ 1) (D := cond e D₂ 0) (N := N) (g := j • p₁ + B.t • p₂) (κ := B.ν₁ + B.ν₂) (p := flat (grid q x y 0, ν)) (b := flat (grid q a b 0, ν + ξ))
    B.pos.2.1.1 wide (fun n => ?_) ?_ fun l o => ?_).mono fun n h V Q => ?_
  · cases e; exacts [⟨(convex P).Convex.zero_mem, convex_of (convex_flat n _ (B.ν₁ + B.ν₂)) (sub_zero _)⟩, hi.low n]
  · simp only [map_add, map_nsmul, twoFactorBound_flat, smul_zero, add_zero]; cases e; exacts [le_rfl, B.pos.2.2.2]
  · rw [add_comm, ← add_assoc]; simp only [map_add, map_nsmul, point_flat, smul_grid, add_grid]
    have col := hi.mono (y := a + l * x + (N + 1) * x) (by nlinarith only [o]); have row : b + l * y + (N + 1) * y + 1 < q := by nlinarith only [hi', o]
    refine ⟨?_, col.even row (by nlinarith only [lo]) (by nlinarith only [lo'])⟩
    cases e; exacts [(B.short ((col.mono le_self_add).imp_right (·.2)) (by omega)).cleaves B.soft B.pos.2.1.1 rfl, (col.mono le_self_add).cleaves (by omega)]
  convert h V Q using 1 <;> simp only [← add_grid, ← smul_grid, map_add, map_nsmul, value_flat, tiny_flat]; module

set_option maxHeartbeats 1600000 in
theorem exists_close (d N k : ℕ) [NeZero d] : ∃ C K L : ℕ, ∀ r ≥ C, ∃ M : ℕ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F}
    {S : Products.Generic.Site W} {q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {B : Box S q N p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {i e f w j a b x y u v} {ν κ : twists F},
    letI h := flat (grid q x y 0, ν); letI c n := value n (flat (grid q a b 0 + (j • p₁ + B.t • p₂), B.ν₁ + B.ν₂ + κ + L • tiny (h + w)) + r • (h + w)) - r • twoFactorBound w
    letI ρ := 1 * cond e B.τ 1; letI σ := cond e B.ρ (B.σ i); (e → i) → S.g.Pos → B.Has i w u v → 0 < b ∧ (!e).toNat ≤ y → IsWide ν → 0 < θ₂ ∧ θ₂ ≤ θ₁ ∧ θ₁ ≤ 1 / 2 → (∀ n, Cvx (θ₂ • term n ν - term n (B.ν₁ + B.ν₂)).1) →
    cond f (0 < a ∧ i.toNat ≤ x) (i = false ∧ a = 0 ∧ j = 0) → M * (x + u) ≤ a → B.Allows i j (a + M * (x + u)) → M * (y + v) ≤ b → b + M * (y + v) + 1 < q →
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (_ : Face V.o (V.odd.ker (ρ n)) V.Z) (_ : Face V.o (V.odd.ker (ρ n * σ n)) V.Z) (_ : Face V.o (V.odd.rest (ρ n) (σ n)) V.Z)
      {E : (W.Y n).Sheaf H} [HasLengths E.M] (π : E.M ⟶ V.M),
      IsPlain V.M → (∀ a, Function.Surjective (π.app a)) → Halves V.T (pre π (V.odd.ker (ρ n))) (pre π (V.odd.ker (ρ n * σ n))) (pre π (V.odd.rest (ρ n) (σ n))) (c n) (value n h) V.o
        (r • twoFactorBound w) (value n w) (cond e (B.k • z₁) (cond i (B.k • z₁ + B.l • z₂) (B.l • z₂)) n) (2 * (C * ((K + 1) * cond i δ₁ δ₂ * V.w))) k := by
  obtain ⟨L, K, even⟩ := exists_flat d N
  refine (exists_halves d k).imp fun C key => ⟨K, L, fun r large => ⟨L + 2 * (2 * r + k) + 2, ?_⟩⟩
  intro P ι _ X H F W S q p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂ B i e f w j a b x y u v ν κ case inner hw y0 wide ⟨θ0, le, half⟩ narrow flag lo hi lo' hi'
  have ratio : θ₂ ≤ cond i θ₁ θ₂ ∧ cond i θ₁ θ₂ ≤ θ₁ := by cases i <;> simp [le]
  have base : f.toNat ≤ a ∧ i.toNat ≤ x := by cases f; exacts [by simp [flag.1], flag]
  obtain ⟨⟨a', ea⟩, b', eb⟩ := And.intro (exists_add_of_le base.1) (exists_add_of_le (show 1 ≤ b from y0.1))
  let ξ := B.ν₁ + B.ν₂ + κ + (L + r) • (ν + tiny w) + (k + 2) • ν
  have pos := B.pos_tolerance i
  have more : cond i δ₁ δ₂ ≤ (K + 1) * cond i δ₁ δ₂ := le_mul_of_one_le_left pos.le (by simp)
  have weak {n} (V : View S n) : K * (δ₂ * V.w) ≤ (K + 1) * cond i δ₁ δ₂ * V.w := by
    have := V.pos; have := B.pos.2.1.1; rw [← mul_assoc]; gcongr; exacts [by simp, i.rec le_rfl B.pos.2.1.2]
  have part n : Cvx (cond e B.ρ (B.σ i) n).e.1 ∧ Cvx ((B.σ i n).e - (cond e B.ρ (B.σ i) n).e).1 := by
    cases e; · exact ⟨(hi.low n).1, convex_of (a := 0) (convex P).Convex.zero_mem (sub_self _)⟩
    obtain rfl := case rfl
    exact ⟨convex_of (convex_flat ..) (B.deg n).1, convex_of (convex_flat ..) ((add_sub_cancel_left ..).trans (B.deg n).2)⟩
  have range {s t} (l : s ≤ 2 * r + k) (o : t ≤ 2 * r + k) (x u : ℕ) := add_le_add (Nat.mul_le_mul_right x l) (Nat.mul_le_mul_right u o)
  have all {R : ℕ} {p : ℕ → ι → Prop} := ((Set.finite_Iic R).eventually_all (l := F.𝒰) (p := p)).2
  have round := all fun s l => all fun t o => eventually_all.2 fun z : Bool => have p := range l o x u; have p' := range l o y v; have one := z.toNat_le
    even (a := a + (s * x + t * u)) (b := b + (s * y + t * v)) (x := x + z.toNat * u) (y := y + z.toNat * v) (ν := ν + z.toNat • tiny w) e
      (κ + (L * (!z).toNat) • tiny w + (s • ν + t • tiny w)) (fun n => (wide n).add (convex_term n (z.toNat • tiny w))) (by grw [one]; nlinarith only [lo])
      (hi.mono (by grw [one]; nlinarith only [p])) (by grw [one]; nlinarith only [lo']) (by grw [one]; nlinarith only [hi', p'])
  refine ((key r large (S := S) (ρ := 1 * cond e B.τ 1) (σ := cond e B.ρ (B.σ i)) (D := cond i (D₁ + D₂) D₂) (s := grid q a b 0 + (j • p₁ + B.t • p₂)) (g := grid q f.toNat 1 0) (R := q)
    (x := cond e (B.k • z₁) (cond i (B.k • z₁ + B.l • z₂) (B.l • z₂))) (h := flat (grid q x y 0, ν)) (w := w) (κ := B.ν₁ + B.ν₂ + κ + L • tiny (flat (grid q x y 0, ν) + w))
    (by rw [one_mul]; cases e; exacts [.one_left _, B.comm.symm]) (pos.trans_le more) wide rfl ⟨θ0.trans_le ratio.1, ratio.2.trans half⟩
    (.mono (by cases i; exacts [by cases e; exacts [(B.edge f).1, (nomatch case rfl)], by cases f; exacts [(nomatch flag.1), e.rec B.edges.2 B.edges.1]]) more)
    ((B.edge f).2.mono (le_trans (by cases i; exacts [inf_le_right, inf_le_left]) (div_le_div_of_nonneg_right more (θ0.le.trans ratio.1))))
    (fun n => ⟨(part n).1, convex_add (convex_add (hi.low n).2 (part n).2 rfl) (convex_flat n (grid q a' b' 0) (κ + L • tiny (flat (grid q x y 0, ν) + w))) ?_,
      ?_⟩) ?_ fun s l t o => ?_).and ((eventually_under inner ξ).and round)).mono
    fun n ⟨h, under, round⟩ V Q J Z E _ π plain onto => ?_
  · rw [ea, eb, ← add_grid, show F.deg _ n = degree F n (grid q f.toNat 1 0) from rfl]; simp only [map_add]; abel
  · refine convex_add (convex_add (narrow n) (convex_smul (convex_term n ν) (sub_nonneg.2 ratio.1)) rfl) (convex_add (convex_term n (cond i 0 B.ν₁ + cond e B.ν₂ 0))
      (Products.Lat.Frame.convex_sub (F := F) (g := cond i (B.k • p₁) 0 + cond e 0 (B.l • p₂)) (e := grid q x y 0) (s := 1) (t := cond i θ₁ θ₂) (fun o => ?_) n) rfl) ?_
    · have one := (NNRat.cast_le (K := ℝ)).2 (nsmul_le_nsmul_left (zero_le (a := p₁)) B.le.1 o) |>.trans (B.small o).1
      have two := (NNRat.cast_le (K := ℝ)).2 (nsmul_le_nsmul_left (zero_le (a := p₂)) B.le.2 o) |>.trans (B.small o).2
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (NNRat.cast_le.2 ((add_grid q i.toNat 0 0 (!e).toNat).trans_le (grid_mono base.2 (by omega)) o)) (θ0.le.trans ratio.1))
      simp only [Pi.add_apply, NNRat.cast_add, one_mul, mul_add]
      exact add_le_add (by cases i; exacts [by simp; positivity, one]) 
        (by cases e; exacts [two.trans (mul_le_mul_of_nonneg_right ratio.1 (NNRat.cast_nonneg _)), by simp [grid]])
    simp only [show ∀ g, F.deg g n = degree F n g from fun _ => rfl]
    cases i <;> cases e <;> first | cases case rfl; done | simp only [Box.σ, cond, Pi.mul_apply, Sect.e_mul, B.deg n, map_add, map_zero, value_flat] <;> module
  · exact (map_nsmul ..).ge.trans ((hw.smul _).le (hi.mono (by nlinarith only)).le (by nlinarith only [hi']))
  · rw [add_right_comm, ← add_assoc]; simp only [map_add, map_nsmul, point_flat, hw.1, smul_grid, add_grid]
    have col := hi.mono (y := a + (s * x + t * u)) (by nlinarith only [range l o x u]); have row : b + (s * y + t * v) + 1 < q := by nlinarith only [hi', range l o y v]
    have whole := (col.cleaves row).mono more
    cases e <;> simp only [cond_false, cond_true, one_mul]; · exact ⟨whole, whole.parted⟩
    obtain rfl := case rfl; obtain ⟨less, rfl⟩ := col.resolve_right (by simp)
    exact ⟨B.comm.eq ▸ whole, Parts.mono (B.parts less row) more⟩
  dsimp only; rw [map_add (value n), value_flat]
  refine h V Q J Z π (fun s l t o => List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩) plain onto
    (convex_add (convex_add under (convex_nsmul (F.convex_deg S.g n) (q - 1)) rfl) (convex_add (convex_nsmul (F.convex_deg (S.L.up 1 + Products.Lat.Dir.slow.by 1) n) q)
    (Products.Lat.Frame.convex_sub (F := F) (g := grid q a b 0 + r • (grid q x y 0 + point w) + (k + 2) • grid q x y 0 + j • p₁ + B.t • p₂) (e := (q + 1) • grid q f.toNat 1 0)
      (s := 1) (t := 1) (fun o => mul_le_mul_of_nonneg_left (NNRat.cast_le.2 ((?_ : _ ≤ (_ : Products.Lat.Point)) o)) zero_le_one) n) rfl) ?_)
  · convert (round s l t o false V Q).mono (weak V) using 1 <;>
      simp only [← add_grid, ← smul_grid, map_add, map_nsmul, point_flat, tiny_flat, hw.1, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> module
  · convert (round s l t o true V Q).mono (weak V) using 1 <;>
      simp only [← add_grid, ← smul_grid, map_add, map_nsmul, point_flat, tiny_flat, hw.1, Bool.not_true, Bool.toNat_true, Bool.toNat_false] <;> module
  · have small o := And.intro (NNRat.cast_le.1 ((B.small o).1.trans (mul_le_of_le_one_left (NNRat.cast_nonneg _) (by linarith only [half]))))
      (NNRat.cast_le.1 ((B.small o).2.trans (mul_le_of_le_one_left (NNRat.cast_nonneg _) (by linarith only [half, le]))))
    have first : j • p₁ ≤ grid q f.toNat 0 0 := by
      cases f; · simp [flag.2.2]
      obtain ⟨-, rfl⟩ | ⟨-, -, rfl⟩ := hi; exacts [(small · |>.1), by simp]
    grw [first, show B.t • p₂ ≤ _ from (small · |>.2)]; simp only [hw.1, smul_grid, add_grid]
    refine grid_mono ?_ (by nlinarith only [hi'])
    cases f; exacts [by dsimp; nlinarith only [lo, flag.2.1], by dsimp; nlinarith only [hi.le]]
  dsimp only; rw [sub_nsmul _ (by omega), value_flat, value_eq]
  simp only [show ∀ g, F.deg g n = degree F n g from fun _ => rfl, ceiling, ξ, map_add, map_nsmul, point_flat, tiny_flat, twoFactorBound_flat]; module

end FormsAsCovers.Summit.Prime.Interior
