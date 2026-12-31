import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.LinearBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.HodgeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.LineExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.HeightBoundsTranslates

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

variable {G : Given} {C : Choices G} [C.HasGrids] {a : Choices.signs} {M : C.T.P → ℝ} {c : ℝ}

variable (C a) in
def rounds (s c : ℝ) : C.T.P × ℝ → ℝ := ExactTestTheory.half C.classes.far.Z c ∘ spot C s + C.classes.far.Z ∘ spot C s + ((walls (C.shortWing a) s).sum + pencils (C.shortWing a))

theorem core_eq (s) (i : ℕ) : core (C.shortWing a) s [] i = strict (C.bandData.B s - (i : ℝ) • C.fast) (exp s) := funext fun p => by
  rw [Choices.bandData, C.classes.class_params_eq.2.2.2]
  change C.classes.V (spot C s p).1 - (max (exp s * p.2) 0 + 0) - i • C.fast p.1 = C.classes.V (spot C s p).1 - i * C.fast p.1 - _
  ring

theorem rounds_mid (s p) : rounds C a s c (p, 0) = 3 * C.classes.far.Z (Summit.Exact.place C.k (-s) p, 0) + (C.fast p + C.slow p) := by
  simp [rounds, ExactTestTheory.half, walls, pencils, Joint.place, Joint.units, Joint.spare]; ring

variable (short : IsSound (C.shortWing a))
include short

theorem convex_rounds (s) : IsConvex (ExactTestTheory.half C.classes.far.Z c ∘ spot C s + C.classes.far.Z ∘ spot C s) ∧ IsConvex (rounds C a s c) ∧ 0 ≤ rounds C a s c :=
  have cW := Good.convex_wall C; have low := (Far.Short.least_base short s).1
  have k := Good.pulls_spot s short (Divisors.add_mem (Divisors.sup_mem cW ((convex_fst (convex_mid cW)).add (convex_snd c))) cW)
  ⟨k, Divisors.add_mem k low.1, add_nonneg (fun _ => add_nonneg (le_max_of_le_left (C.classes.far.nonneg _)) (C.classes.far.nonneg _)) low.2.1⟩

omit short in
theorem convex_base (s) : IsConvex (-C.bandData.B s) ∧ IsConvex C.fast ∧ IsConvex C.slow :=
  ⟨C.classes.class_params_eq.2.2.2 s ▸ Summit.Exact.pulls_place _ (C.classes.outer.own.basic.convex C.classes.family.dets (zero_mem _)), convex_mid (C.shortWing ⟨1, by simp [Choices.signs]⟩).grid.first.convex,
    convex_mid (Ω := C.slow ∘ Prod.fst) ((C.shortWing ⟨1, Finset.mem_insert_self ..⟩).grid.segment (1 : Fin 2)).convex⟩

variable (long : IsSound (C.oneFactorWithLines a)) (five : HasFive (C.oneFactorWithLines a)) (Θ : Polytopes.Thetas G.n) (s : ℚ) (major : IsConvex M ∧ (C.bandData.B s)⁺ ≤ M)
include long five major

set_option maxHeartbeats 3200000 in
theorem bounds (c0 : 0 < c) (sloped : ExactTestTheory.IsSloped C.classes.far.Z c) (β : Bool) :
    Bounds C.total.line (fun H => (exp s)⁻¹ • prime C s β H 1) (Θ.Q fun p => (C.pr p).chain) (rounds C a s c + M ∘ Prod.fst) (core (C.shortWing a) s []) := fun b b0 => by
  obtain ⟨δ, δ0, U, cU, A, A0, own⟩ := exists_linear_bound_of_isBig short long five s β sloped
  obtain ⟨_, pos, low⟩ := C.T.exists_low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem)
  obtain ⟨B, B0, hodge⟩ := exists_hodge (X := C.total) (χ := fun p => (C.pr p).chain) (C.T.isShtukas C.atlases.one) Θ pos
    (fun c z => by simpa [Function.comp_def] using low.self_of_nhds 1 (by simp) c z) cU A0 b0 δ⁻¹
  obtain ⟨⟨w, w1, wide⟩, first, cR, R0⟩ := And.intro (exists_ge_ge 1 (2 * c * exp s)) (convex_rounds (c := c) short s)
  obtain ⟨cV, cf, cs⟩ := convex_base (C := C) s
  have w0 := one_pos.trans_le w1; have := cost_twist_constant_pos (dim C.total.line) 1; have least := Far.Short.least_base short s
  have cF : IsConvex fun y => C.classes.far.Z ((spot C s y).1, 0) := Good.pulls_spot s short (convex_fst (convex_mid (Good.convex_wall C)))
  have roofs (i : ℕ) := isConvex_roof_and_dominates (G := core (C.shortWing a) s [] i) (core_eq (C := C) (a := a) s i ▸ convex_strict ((cV.add (cf.const_mul i.cast_nonneg)).congr fun _ => by dsimp; ring) _)
  refine ⟨w / exp s * cost (dim C.total.line) 1 * B + B, by positivity, hodge.mono fun j hodge => ?_⟩
  filter_upwards [hodge, eventually_nearly short s β, eventually_swap fun n : ℕ × ℕ => own (n.1 + 1) (by positivity) (n.2 + 1 : ℝ)⁻¹ (by positivity), eventually_deg cF,
    eventually_deg convex_ends, eventually_deg (cR.add (convex_fst major.1)), eventually_countable_forall.2 (eventually_deg <| roofs · |>.1)] with H hodge nearly own m₁ m₂ m₃ m₄ big
  refine ⟨nearly.smul _, fun κ κ0 => ?_⟩
  obtain ⟨h, ⟨am, h0, round⟩, hodge⟩ := hodge big
  obtain ⟨u, eu, ample, hodge⟩ := hodge κ κ0
  obtain ⟨R, R1, dom⟩ := ((eventually_ge_atTop (1 : ℝ)).and (ample.eventually h)).exists
  have := cost_twist_constant_pos (dim C.total.line) R
  refine ⟨w / exp s * (A * cost (dim C.total.line) R), by positivity, fun ν ν0 Δ Δ0 => ?_⟩
  obtain ⟨m, hodge⟩ := ((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).eventually
    (hodge (Δ / (w / exp s * cost (dim C.total.line) 1)) (by positivity))).exists
  obtain ⟨n, less⟩ := exists_nat_one_div_lt ν0
  refine (own (n, m)).mono fun i own μ μ0 => ?_
  obtain ⟨v, v0, v₁, v₂⟩ : ∃ v > 0, v ≤ μ ∧ v ≤ 1 / (n + 1) := ⟨_, lt_min μ0 (by positivity), min_le_left .., min_le_right ..⟩
  obtain ⟨ε, ε0, ε₁, ε₂, ε₃⟩ := ((eventually_le_nhds δ0).and ((eventually_le_nhds one_pos).and
    (eventually_le_nhds (inv_pos.2 (one_pos.trans_le (Hecke.one_le_supportFrameCostConst (dim C.total.line))))))).exists_gt
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((eventually_mul_le w (mul_pos ε0 v0)).and (eventually_mul_le w one_pos))] with x (x0 : 0 < x) ⟨thin, one⟩ N q large top nef above
  have N1 (m) : 1 ≤ N m / w := (one_le_div w0).2 (le_of_mul_le_mul_right (one.trans (large m)) x0)
  have N0 (m) := zero_le_one.trans (N1 m)
  obtain ⟨Z, eZ⟩ : ∃ Z : Deg H, ∀ y, Z.1 y = C.classes.far.Z ((spot C s y).1, 0) + 2 * c * exp s * |y.2| + 1 / (n + 1) * (rounds C a s c y + M y.1) + v * convexMajorant (core (C.shortWing a) s [] i) y :=
    ⟨⟨_, m₁⟩ + (2 * c * exp s) • ⟨_, m₂⟩ + (1 / (n + 1) : ℝ) • ⟨_, m₃⟩ + v • ⟨_, m₄ i⟩, fun _ => rfl⟩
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
        ((roofs i).1.const_mul (sub_nonneg.2 (v₁.trans (le_mul_of_one_le_left μ0.le w1))))))).const_mul this)).congr fun y => by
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

omit short long five major in
theorem lineTest_comb {P : Type} [Divisors P] {d} (ζ ξ : Summit.Exact.Class P) (x y : ℝ) (V r H) :
    lineTest d (x • ζ + y • ξ) V r H = x • lineTest d ζ V r H + y • lineTest d ξ V r H := by
  simp only [lineTest, Fibres.hilbertTest, ← LinearMap.comp_smul, ← LinearMap.comp_add, Summit.Exact.Class.pull_add, Summit.Exact.Class.pull_smul]
  congr 1; ext; simp

set_option maxHeartbeats 1600000 in
theorem nonempty_factor {P : Type} [Divisors P] {d} {X : Summit.Model P d} {π} (f : C.total.Hom X (· ∘ π)) {𝒞 : Cone P} {z : ℂ} (sign : z ∈ ({1, .I} : Finset ℂ))
    (units : Tests.Flat.IsUnits fun p => (C.pr (π p)).chain) (fading : Generic.HasNarrowDenominators X (C.fast ∘ π) (Fibres.sharp fun p => C.pr (π p))) (some : (Fibres.sharp fun p => C.pr (π p)).Nonempty)
    (base : ∀ u ∈ [fun p => C.classes.far.Z (Summit.Exact.place C.k (-s) p, 0), -C.bandData.B s, C.fast, C.slow, M], u ∘ π ∈ 𝒞.1) :
    Nonempty (Factor X C.total (fun p => C.pr (π p)) (Fibres.weightOf C.N (z • G.φ) (Fibres.cutoffAt G.n C.bandData.ρ s)) (-s) π (C.bandData.B s) C.fast (Θ.Q fun p => (C.pr p).chain) 𝒞) := by
  obtain ⟨⟨c, c0, sloped⟩, x, y, -, mix⟩ := And.intro ((eventually_gt_atTop 0).and (ExactTestTheory.eventually_sloped (Good.convex_wall C))).exists (C.classes.mix z s)
  obtain ⟨cV, cf, -⟩ := convex_base (C := C) s
  simp only [List.forall_mem_cons] at base
  refine ⟨f, C.bandData.ζ z s, exp s, rounds C a s c + M ∘ Prod.fst, exp_pos _, ⟨Divisors.add_mem (convex_rounds short s).2.1 (convex_fst major.1), cV, cf⟩,
    fun p => (C.shortWing a).grid.first.nonneg (p, 0), fun j => (Polytopes.isHull_hull (C.T.isShtukas C.atlases.one).units (Θ.finite j) (Θ.nonempty j) _).convex, ?_, ?_, units,
    (C.bandData.classes s z sign).pull (fun _ => f.isPull.convex) units, fading, ⟨some, fun p m => (Infinity.Pole.legs_det _).1.trans m⟩,
    𝒞.congr (add_mem (add_mem (𝒞.smul (c := 3) base.1) (add_mem base.2.2.1 base.2.2.2.1)) base.2.2.2.2.1) (funext fun p => congrArg (· + _) (rounds_mid s (π p)).symm), base.2.1, base.2.2.1⟩
  · convert (bounds short long five Θ s major c0 sloped true).comb (bounds short long five Θ s major c0 sloped false) x y using 2 with H i
    · rw [Choices.bandData, mix, lineTest_comb, C.classes.class_params_eq.2.2.2, smul_add, smul_comm _ x, smul_comm _ y]
      simp only [lineTest, prime, ExactTestTheory.exact, one_smul, Summit.Exact.Class.pull_pull]; rfl
    exact (core_eq s i).symm
  filter_upwards [eventually_terms short s true, eventually_terms short s false] with H u v j
  rw [Choices.bandData, mix, C.classes.class_params_eq.2.2.2]
  simp only [Summit.Exact.Class.pull_add, Summit.Exact.Class.pull_smul, Summit.Exact.Class.pull_pull, Summit.Exact.Class.add_poly, Summit.Exact.Class.smul_poly]
  exact MvPolynomial.mem_supported.1 (add_mem (Subalgebra.smul_mem _ (MvPolynomial.mem_supported.2 (u j)) x) (Subalgebra.smul_mem _ (MvPolynomial.mem_supported.2 (v j)) y))

end FormsAsCovers.Summit.Prime.Strong
