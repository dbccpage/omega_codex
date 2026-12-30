import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Factor

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Summit.Main Robustness
open _root_.FormsAsCovers.Summit.Joint (IsSound core pencils)
open Far.Short (HasFive walls)
open Real (exp exp_pos)
open Robustness.Good (spot dim prime)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Summit.Transport (IsAmple Dom cost cost_twist_constant_pos)

section
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model (P × ℝ) d} {τ : ∀ H : (convex (P × ℝ)).Convex, Transport.Test H} {Q : ℕ → P → ℝ} {Z : P × ℝ → ℝ} {V : P → ℝ}
  {G : ℕ → P × ℝ → ℝ} {ι : ℝ}

variable (X τ Q Z V G ι) in
def BoundsBandWeight : Prop := ∀ b > (0 : ℝ), ∃ a > 0, ∀ᶠ j in atTop, ∀ᶠ H in Fibres.polars (P × ℝ), X.IsBig H.1 → IsNearly X (τ H) ∧ ∀ κ > (0 : ℝ), ∃ l > 0, ∀ ν ∈ Set.Ioc (0 : ℝ) 1, ∀ Δ > 0,
  ∀ᶠ i in atTop, ∀ x ∈ Set.Ioc 0 (ι * ν), ∀ ⦃M⦄, IsConvex M ∧ V⁺ ≤ M → M ∘ Prod.fst ∈ Deg H → ∀ ⦃N : ℕ → ℝ⦄ ⦃q : ℕ → Deg H⦄, (∀ m, 1 ≤ N m * x) → Tendsto N atTop atTop → (∀ m, IsConvex (q m).1) →
    (∀ m, IsConvex fun y => (q m).1 y - (b * Q j y.1 + κ * H.1 y + N m * (Z (y.1, 0) + M y.1 + |y.2| + (ν * (Z y + M y.1) + ν * convexMajorant (G i) y)))) →
      letI D m : Set _ := {N m • x • (G i)⁺}; Transport.Deep X atTop (H := fun _ => H) (N · • τ H) D q a ∧ ExactTestTheory.IsLinear X atTop q D (N · • τ H) l ∧
        ∀ ⦃W u : Deg H⦄, IsConvex W.1 → 0 ≤ W.1 → IsConvex (u.1 - a • W.1) → Transport.Deep X atTop (H := fun _ => H) (N · • τ H) (insert W.1 <| D ·) (q · + u) Δ

theorem BoundsBandWeight.comb {σ} (u : BoundsBandWeight X τ Q Z V G ι) (v : BoundsBandWeight X σ Q Z V G ι) (x y : ℝ) : BoundsBandWeight X (fun H => x • τ H + y • σ H) Q Z V G ι := fun b b0 => by
  obtain ⟨⟨a, a0, u⟩, c, c0, v⟩ := And.intro (u b b0) (v b b0)
  refine ⟨|x| * a + |y| * c + (a + c), by positivity, (u.and v).mono fun j k => (k.1.and k.2).mono fun H k big => ⟨(k.1 big).1.comb (k.2 big).1 x y, fun κ κ0 => ?_⟩⟩
  obtain ⟨⟨l, l0, u⟩, m, m0, v⟩ := And.intro ((k.1 big).2 κ κ0) ((k.2 big).2 κ κ0)
  refine ⟨|x| * l + |y| * m + 1, by positivity, fun ν ν0 Δ Δ0 => ?_⟩
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt Δ0 (|x| + |y|)
  refine ((u ν ν0 δ δ0).and (v ν ν0 δ δ0)).mono fun i k μ μ0 M major mem N q one lim nef above => ?_
  obtain ⟨u, v⟩ := And.intro (k.1 μ μ0 major mem one lim nef above) (k.2 μ μ0 major mem one lim nef above)
  rw [show (fun m => N m • (x • τ H + y • σ H)) = x • (N · • τ H) + y • (N · • σ H) by ext; simp; ring]
  refine ⟨deep_comb u.1 v.1 nef a0.le c0.le (le_add_of_nonneg_right (by positivity)), linear_comb u.2.1 v.2.1 (by simp), fun W e cv pos more => ?_⟩
  have less {t} (l : t ≤ a + c) : IsConvex (e.1 - t • W.1) :=
    (more.add (cv.const_mul (add_nonneg (show 0 ≤ |x| * a + |y| * c by positivity) (sub_nonneg.2 l)))).congr fun _ => by dsimp; ring
  exact deep_comb (u.2.2 cv pos (less (by linarith only [c0]))) (v.2.2 cv pos (less (by linarith only [a0])))
    (fun m => (nef m).add (by simpa using less (add_pos a0 c0).le)) δ0.le δ0.le ((add_mul ..).ge.trans tiny.le)

end

variable {G : Given} {C : Choices G} [C.HasGrids] {a : Choices.signs} {c : ℝ} (short : IsSound (C.shortWing a)) (long : IsSound (C.oneFactorWithLines a)) (five : HasFive (C.oneFactorWithLines a))
  (Θ : Polytopes.Thetas G.n) (s : ℚ)
include short long five

set_option maxHeartbeats 3200000 in
theorem steady (c0 : 0 < c) (sloped : ExactTestTheory.IsSloped C.classes.far.Z c) (β : Bool) : ∀ᶠ e in 𝓝[>] 0,
    BoundsBandWeight C.total.line (fun H => (exp s)⁻¹ • prime C s β H 1) (Θ.Q fun p => (C.pr p).chain) (rounds C a s c) (C.bandData.B s) (core (C.shortWing a) s []) e := by
  obtain ⟨δ, δ0, U, cU, A, A0, own⟩ := exists_linear_bound_of_isBig short long five s β sloped
  obtain ⟨_, pos, low⟩ := C.T.exists_low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem)
  obtain ⟨⟨w, w1, wide⟩, first, cR, R0⟩ := And.intro (exists_ge_ge 1 (2 * c * exp s)) (convex_rounds (c := c) short s)
  obtain ⟨cV, cf, cs⟩ := convex_base (C := C) s
  have w0 := one_pos.trans_le w1; have := cost_twist_constant_pos (dim C.total.line) 1; have least := Far.Short.least_base short s
  have cF : IsConvex fun y => C.classes.far.Z ((spot C s y).1, 0) := Good.pulls_spot s short (convex_fst (convex_mid (Good.convex_wall C)))
  have roofs (i : ℕ) := isConvex_roof_and_dominates (G := core (C.shortWing a) s [] i) (core_eq (C := C) (a := a) s i ▸ convex_strict ((cV.add (cf.const_mul i.cast_nonneg)).congr fun _ => by dsimp; ring) _)
  obtain ⟨ε, ε0, ε₁, ε₂, ε₃⟩ := ((eventually_le_nhds δ0).and ((eventually_le_nhds one_pos).and
    (eventually_le_nhds (inv_pos.2 (one_pos.trans_le (Hecke.one_le_supportFrameCostConst (dim C.total.line))))))).exists_gt
  filter_upwards [Ioc_mem_nhdsGT (show 0 < ε / (2 * w) by positivity)] with ι ⟨_, most⟩ b b0
  obtain ⟨B, B0, hodge⟩ := exists_hodge (X := C.total) (χ := fun p => (C.pr p).chain) (C.T.isShtukas C.atlases.one) Θ pos
    (fun c z => by simpa [Function.comp_def] using low.self_of_nhds 1 (by simp) c z) cU A0 b0 δ⁻¹
  refine ⟨w / exp s * cost (dim C.total.line) 1 * B + B, by positivity, hodge.mono fun j hodge => ?_⟩
  filter_upwards [hodge, eventually_nearly short s β, eventually_swap fun n : ℕ × ℕ => own (n.1 + 1) (by positivity) (n.2 + 1 : ℝ)⁻¹ (by positivity), eventually_deg cF,
    eventually_deg convex_ends, eventually_deg cR, eventually_countable_forall.2 (eventually_deg <| roofs · |>.1)] with H hodge nearly own m₁ m₂ m₃ m₄ big
  refine ⟨nearly.smul _, fun κ κ0 => ?_⟩
  obtain ⟨h, ⟨am, h0, round⟩, hodge⟩ := hodge big
  obtain ⟨u, eu, ample, hodge⟩ := hodge κ κ0
  obtain ⟨R, R1, dom⟩ := ((eventually_ge_atTop (1 : ℝ)).and (ample.eventually h)).exists
  have := cost_twist_constant_pos (dim C.total.line) R
  refine ⟨w / exp s * (A * cost (dim C.total.line) R), by positivity, fun ν ⟨ν0, ν1⟩ Δ Δ0 => ?_⟩
  obtain ⟨m, hodge⟩ := ((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).eventually
    (hodge (Δ / (w / exp s * cost (dim C.total.line) 1)) (by positivity))).exists
  obtain ⟨n, v, less, v0, v₁, v₂, half⟩ : ∃ (n : ℕ) (v : ℝ), 1 / (n + 1) < ν ∧ 0 < v ∧ v ≤ ν ∧ v ≤ 1 / (n + 1) ∧ v = ν / 2 :=
    ⟨⌊1 / ν⌋₊, _, (one_div_lt (by positivity) ν0).2 (Nat.lt_floor_add_one _), half_pos ν0, half_le_self ν0.le,
      (le_one_div (half_pos ν0) (by positivity)).2 (by grw [Nat.floor_le (by positivity)]; field_simp; linarith only [ν1]), rfl⟩
  refine (own (n, m)).mono fun i own x ⟨x0, light⟩ M major mM N q large top nef above => ?_
  have thin : w * x ≤ ε * v := by grw [light, most, half]; exact le_of_eq (by field_simp)
  have one : w * x ≤ 1 := by grw [thin, ε₂, v₁, ν1, one_mul]
  have N1 (m) : 1 ≤ N m / w := (one_le_div w0).2 (le_of_mul_le_mul_right (one.trans (large m)) x0)
  have N0 (m) := zero_le_one.trans (N1 m)
  obtain ⟨Z, eZ⟩ : ∃ Z : Deg H, ∀ y, Z.1 y = C.classes.far.Z ((spot C s y).1, 0) + 2 * c * exp s * |y.2| + 1 / (n + 1) * (rounds C a s c y + M y.1) + v * convexMajorant (core (C.shortWing a) s [] i) y :=
    ⟨⟨_, m₁⟩ + (2 * c * exp s) • ⟨_, m₂⟩ + (1 / (n + 1) : ℝ) • ⟨_, add_mem m₃ mM⟩ + v • ⟨_, m₄ i⟩, fun _ => rfl⟩
  obtain ⟨z, ez⟩ : ∃ z : Deg H, z.1 = (w * x) • (core (C.shortWing a) s [] i)⁺ := ⟨(w * x) • ⟨_, mem_of_dominates (roofs i).2 (m₄ i)⟩, rfl⟩
  have flat := cF.add (convex_ends.const_mul (c := 2 * c * exp s) (by positivity))
  have rest {f} (k : IsConvex f) {t : ℝ} (z : 0 ≤ t) := ((k.add (convex_fst major.1)).const_mul (c := 1 / (n + 1)) (by positivity)).add ((roofs i).1.const_mul z)
  have cZ : IsConvex Z.1 := (flat.add (rest cR v0.le)).congr fun _ => by rw [eZ]; dsimp; ring
  have small {t : ℝ} (l : ε ≤ t) : (convex _).Dominates (t • Z.1) z := have t0 := ε0.trans_le l; ez ▸ dominates_of (roofs i).2 (by positivity)
    (((flat.add (rest cR (t := v - w * x / t) (sub_nonneg.2 ((div_le_iff₀' t0).2 (by grw [thin, l]))))).const_mul t0.le).congr fun _ => by rw [Pi.smul_apply, eZ]; dsimp; field_simp; ring)
  have tiny {g : Deg H} (cv : IsConvex g.1) {t : ℝ} (l : ε ≤ t) (m) : Dom (C.total.line.self.all.rich H) (t • (g + (N m / w) • Z)) ((N m / w) • z) :=
    have k := dominates_of (E := (t • (g + (N m / w) • Z)).1) (small l) (N0 m) ((cv.const_mul (ε0.le.trans l)).congr fun _ => by dsimp; ring); ⟨k.1, k.2⟩
  have fine {g : Deg H} (cv : IsConvex g.1) (m) : Transport.AreSmall C.total.line.self {((N m / w) • z).1} ((Hecke.supportFrameCostConst (dim C.total.line))⁻¹ • (g + (N m / w) • Z)) :=
    forall_eq.2 ⟨smul_nonneg (N0 m) (ez ▸ smul_nonneg (by positivity) (posPart_nonneg _)), _, rfl, tiny cv ε₃ m⟩
  have lower (y) : Polytopes.legs (fun p => (C.pr p).chain) y.1 + (n + 1) * (2 * c * exp s) * |y.2| ≤ (n + 1) * Z.1 y := by
    have M0 : 0 ≤ M y.1 := (posPart_nonneg _).trans (major.2 y.1)
    have one : -M y.1 ≤ convexMajorant (core (C.shortWing a) s [] i) y := le_add_of_nonneg_of_le (posPart_nonneg _) (neg_le_neg (core_eq (C := C) (a := a) s i ▸ (sub_le_self _ (le_max_right ..)).trans
      ((sub_le_self _ (mul_nonneg i.cast_nonneg ((C.shortWing a).grid.first.nonneg y))).trans ((le_posPart _).trans (major.2 y.1)))))
    have two : Polytopes.legs (fun p => (C.pr p).chain) y.1 ≤ rounds C a s c y := le_add_of_nonneg_of_le (add_nonneg (le_max_of_le_left (C.classes.far.nonneg _)) (C.classes.far.nonneg _))
      (le_trans (by simp [Polytopes.legs, pencils, Choices.fast, Choices.slow, Infinity.Pole.legs_det]) (least.2.1 y))
    grw [eZ, ← one, ← two, ← show 0 ≤ C.classes.far.Z _ from C.classes.far.nonneg ((spot C s y).1, 0), mul_neg, v₂]; exact le_of_eq (by field_simp; ring)
  have legs0 (p) : 0 ≤ Polytopes.legs (fun p => (C.pr p).chain) p := Polytopes.legs_nonneg _ p
  have Z0 : 0 ≤ Z.1 := fun y => nonneg_of_mul_nonneg_right ((add_nonneg (legs0 _) (by positivity)).trans (lower y)) (by positivity)
  obtain ⟨linear, edge⟩ := own big (h := h) (Z := Z) (z := z) (N := (N · / w)) ⟨N1, am, ((flat.add (rest least.1.1 v0.le)).const_mul n.cast_add_one_pos.le).congr fun _ => by
      dsimp; rw [eZ, rounds]; dsimp; field_simp; ring, (rest cR v0.le).congr fun y => by
      rw [eZ, show |(spot C s y).2| = exp s * |y.2| from (abs_mul ..).trans (by rw [Real.abs_exp]; rfl)]; dsimp; ring, fun m g e => Subtype.ext e ▸ one_smul ℝ (h + (N m / w) • Z) ▸ tiny am.nef ε₂ m⟩
    (top.atTop_div_const w0) h0 round Z0 (((flat.add (rest first v0.le)).const_mul n.cast_add_one_pos.le).congr fun _ => by dsimp; rw [eZ, rounds]; dsimp; field_simp; ring)
    (by positivity) ez (small ε₁)
  obtain ⟨deep, edge⟩ := hodge (c := (1 + (2 * c * exp s)⁻¹) * (n + 1)) (top.atTop_div_const w0) cZ Z0 (fun y => by
    have := legs0 y.1
    grw [mul_assoc (1 + _), ← lower, mul_add, ← show (1 : ℝ) ≤ n + 1 by simp, ← mul_assoc (1 + _)]
    exact add_le_add (le_mul_of_one_le_left this (le_add_of_nonneg_right (by positivity))) (le_mul_of_one_le_left (abs_nonneg _)
      (by rw [one_mul, add_mul, inv_mul_cancel₀ (by positivity)]; exact le_add_of_nonneg_left (by positivity))))
    (fun m => ⟨Set.finite_singleton _, fine ample.nef m⟩) (linear.deep fun m => ⟨am.add (cZ.const_mul (N0 m)), fine am.nef m⟩) edge
  have more (m) : IsConvex (q m - (u + (N m / w) • Z)).1 :=
    have := N0 m; have gap := sub_nonneg.2 w1
    ((above m).add ((((cF.const_mul (c := 2 * w + (w - 1)) (by positivity)).add ((convex_fst ((cf.add cs).add major.1)).const_mul w0.le)).add ((convex_ends.const_mul (sub_nonneg.2 wide)).add
      (((cR.add (convex_fst major.1)).const_mul (sub_nonneg.2 (less.le.trans (le_mul_of_one_le_left ν0.le w1)))).add
        ((roofs i).1.const_mul (sub_nonneg.2 (v₁.trans (le_mul_of_one_le_left ν0.le w1))))))).const_mul this)).congr fun y => by
      dsimp; rw [eZ, eu, rounds_mid, show (spot C s y).1 = Summit.Exact.place C.k (-s) y.1 from rfl]; field_simp; ring
  have kills (m) : N m • x • (core (C.shortWing a) s [] i)⁺ = ((N m / w) • z).1 := by rw [Submodule.coe_smul, ez, smul_smul, smul_smul]; congr 1; field_simp
  simp only [kills]
  rw [show (fun m => N m • (exp s)⁻¹ • prime C s β H 1) = (w / exp s) • fun m => prime C s β H (N m / w) by ext; simp [ExactTestTheory.exact]; field_simp]
  refine ⟨Fine.deep_more deep (.of_forall fun m => ⟨(ample.add (cZ.const_mul (N0 m))).nef, more m⟩) B0.le (by positivity) (le_add_of_nonneg_right B0.le), ?_, fun W e cv pos k =>
    Fine.deep_more (edge cv pos) (.of_forall fun m => ⟨(IsConvex.add (u := u.1) ample.nef (cv.const_mul B0.le)).add (cZ.const_mul (N0 m)),
      (((more m).add k).add (cv.const_mul (c := w / exp s * cost (dim C.total.line) 1 * B) (by positivity))).congr fun _ => by dsimp; ring⟩) (by positivity) (by positivity)
        (mul_div_cancel₀ _ (by positivity)).le⟩
  have under (m) : Dom (C.total.line.self.all.rich H) (R • q m) (h + (N m / w) • Z) := (Dom.refl (am.add (cZ.const_mul (N0 m))).nef).mono
    (((((more m).const_mul (zero_le_one.trans R1)).add dom.2).add ((cZ.const_mul (N0 m)).const_mul (sub_nonneg.2 R1))).congr fun _ => by dsimp; ring)
  have k := ExactTestTheory.IsLinear.wider (q := q) (a := A * cost (dim C.total.line) R) (linear.imp fun _ => .imp_right fun k θ o => (k θ o).mono fun m k _ _ _ _ E has =>
    (k has).trans (by grw [Transport.size_le (nef m) (under m) E, mul_assoc])) R1 fun m => ⟨nef m, under m⟩
  simpa only [zero_smul, add_zero] using linear_comb k k (x := w / exp s) (y := 0) (by rw [abs_of_pos (by positivity), abs_zero, zero_mul, add_zero])

set_option maxHeartbeats 1600000 in
theorem exists_steady {M} (major : IsConvex M ∧ (C.bandData.B s)⁺ ≤ M) {P : Type} [Divisors P] {d} {X : Summit.Model P d} {π} (f : C.total.Hom X (· ∘ π)) {𝒞 : Cone P} {z : ℂ} (sign : z ∈ ({1, .I} : Finset ℂ))
    (units : Tests.Flat.IsUnits fun p => (C.pr (π p)).chain) (fading : Generic.HasNarrowDenominators X (C.fast ∘ π) (Fibres.sharp fun p => C.pr (π p))) (some : (Fibres.sharp fun p => C.pr (π p)).Nonempty)
    (base : ∀ u ∈ [fun p => C.classes.far.Z (Summit.Exact.place C.k (-s) p, 0), -C.bandData.B s, C.fast, C.slow, M], u ∘ π ∈ 𝒞.1) :
    ∃ T : Factor X C.total (fun p => C.pr (π p)) (Fibres.weightOf C.N (z • G.φ) (Fibres.cutoffAt G.n C.bandData.ρ s)) (-s) π (C.bandData.B s) C.fast (Θ.Q fun p => (C.pr p).chain) 𝒞,
      (T.ζ = C.bandData.ζ z s ∧ T.r = exp s) ∧ ∃ a c M, (IsConvex (rounds C a s c) ∧ 0 ≤ rounds C a s c ∧ 0 ≤ c) ∧ (IsConvex M ∧ (C.bandData.B s)⁺ ≤ M) ∧ T.Z = rounds C a s c + M ∘ Prod.fst ∧
      ∃ ι > 0, BoundsBandWeight C.total.line (fun H => T.r⁻¹ • lineTest (dim C.total) T.ζ (C.bandData.B s) T.r H) (Θ.Q fun p => (C.pr p).chain) (rounds C a s c) (C.bandData.B s)
        (fun i => strict (C.bandData.B s - (i : ℝ) • C.fast) T.r) ι := by
  obtain ⟨⟨c, c0, sloped⟩, x, y, -, mix⟩ := And.intro ((eventually_gt_atTop 0).and (ExactTestTheory.eventually_sloped (Good.convex_wall C))).exists (C.classes.mix z s)
  obtain ⟨cV, cf, -⟩ := convex_base (C := C) s
  simp only [List.forall_mem_cons] at base
  obtain ⟨ι, ⟨first, second⟩, ι0⟩ := (((steady short long five Θ s c0 sloped true).and (steady short long five Θ s c0 sloped false)).and self_mem_nhdsWithin).exists
  refine ⟨⟨f, C.bandData.ζ z s, exp s, rounds C a s c + M ∘ Prod.fst, exp_pos _, ⟨Divisors.add_mem (convex_rounds short s).2.1 (convex_fst major.1), cV, cf⟩,
    fun p => (C.shortWing a).grid.first.nonneg (p, 0), fun j => (Polytopes.isHull_hull (C.T.isShtukas C.atlases.one).units (Θ.finite j) (Θ.nonempty j) _).convex, ?_, ?_, units,
    (C.bandData.classes s z sign).pull (fun _ => f.isPull.convex) units, fading, ⟨some, fun p m => (Infinity.Pole.legs_det _).1.trans m⟩,
    𝒞.congr (add_mem (add_mem (𝒞.smul (c := 3) base.1) (add_mem base.2.2.1 base.2.2.2.1)) base.2.2.2.2.1) (funext fun p => congrArg (· + _) (rounds_mid s (π p)).symm), base.2.1, base.2.2.1⟩,
    ⟨rfl, rfl⟩, a, c, M, (convex_rounds short s).2.imp_right (⟨·, c0.le⟩), major, rfl, ι, ι0, ?steady⟩
  case steady =>
    dsimp only; convert first.comb second x y using 2 with H i
    · rw [Choices.bandData, mix, lineTest_comb, C.classes.class_params_eq.2.2.2, smul_add, smul_comm _ x, smul_comm _ y]
      simp only [lineTest, prime, ExactTestTheory.exact, one_smul, Summit.Exact.Class.pull_pull]; rfl
    exact (core_eq s i).symm
  · convert (bounds short long five Θ s major c0 sloped true).comb (bounds short long five Θ s major c0 sloped false) x y using 2 with H i
    · rw [Choices.bandData, mix, lineTest_comb, C.classes.class_params_eq.2.2.2, smul_add, smul_comm _ x, smul_comm _ y]
      simp only [lineTest, prime, ExactTestTheory.exact, one_smul, Summit.Exact.Class.pull_pull]; rfl
    exact (core_eq s i).symm
  filter_upwards [eventually_terms short s true, eventually_terms short s false] with H u v j
  rw [Choices.bandData, mix, C.classes.class_params_eq.2.2.2]
  simp only [Summit.Exact.Class.pull_add, Summit.Exact.Class.pull_smul, Summit.Exact.Class.pull_pull, Summit.Exact.Class.add_poly, Summit.Exact.Class.smul_poly]
  exact MvPolynomial.mem_supported.1 (add_mem (Subalgebra.smul_mem _ (MvPolynomial.mem_supported.2 (u j)) x) (Subalgebra.smul_mem _ (MvPolynomial.mem_supported.2 (v j)) y))

end FormsAsCovers.Summit.Prime.Strong
