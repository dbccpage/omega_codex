import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CommonBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.BaseMajorant

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main.Scene
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Summit.Fibres.Finer
open FormsAsCovers.Infinity.True (IsBasic)

variable {G : Given} (X : Scene G) (o : ℕ) {u : X.T.P → ℝ}

theorem base_ball : ∃ k C, ∀ f p, |(X.T.place p).1.det.G f| ≤ f.gauge k * (C * X.base.size p) :=
  have tame := X.T.isTame X.target.square.full; let ⟨C, _, ball⟩ := tame.ball
  (X.T.exists_bestSize X.target.square.full).choose_spec.2 ⟨_, ⟨tame.convex, tame.nonneg, tame.le, tame.limit, tame.bound⟩, ball.exists.imp fun _ l => ⟨C, l⟩⟩

theorem base_chains : IsChains (chainOf X.base) := let ⟨k, C, le⟩ := X.base_ball
  ⟨fun _ => X.T.places.dets.fixed _, (isLow_toBase _).unit, k, C, fun f p => (le f p.1).trans_eq ((mul_left_comm ..).trans (mul_assoc ..).symm)⟩

variable {X} in
theorem isLimit_of_basic (h : IsBasic (X.T.place · |>.1.det) 0 u) : Counted.IsLimit X.base.val u := by
  have two {f : ℝ → ℝ → ℝ} {u v} (a : Counted.IsLimit X.base.val u) (b : Counted.IsLimit X.base.val v) (lip : ∀ x y x' y', |f x y - f x' y'| ≤ |x - x'| + |y - y'|)
      (poly : ∀ {A B : Val X.base.source.E → ℝ}, IsPolytope A → IsPolytope B → IsPolytope fun v => f (A v) (B v)) : Counted.IsLimit X.base.val fun p => f (u p) (v p) := fun ε z =>
    let ⟨_, i, x⟩ := a _ (half_pos z); let ⟨_, j, y⟩ := b _ (half_pos z); ⟨_, poly i j, fun p => (lip ..).trans (by linarith only [x p, y p])⟩
  induction h with
  | unit f =>
    obtain ⟨φ, e⟩ := Fibres.Finer.exists_exponent f
    exact (congrArg _ (funext fun p => (X.T.val_lowExp X.target.square.full p φ 0).trans (by simp [e]))).mp (X.base.descends_unit (X.T.lowExp _ φ 0)).limit
  | line t => simpa using! (X.base.descends_unit 0).limit
  | add _ _ a b => exact two (f := (· + ·)) a b (fun _ _ _ _ => by rw [add_sub_add_comm]; exact abs_add_le ..) .add
  | @smul _ t pos _ a =>
    intro ε z
    obtain ⟨δ, z, small⟩ := exists_pos_mul_lt z t
    obtain ⟨Δ, i, l⟩ := a δ z
    have down : X.base.Descends fun p => Δ (X.base.val p) := by
      obtain ⟨s, ne, rfl⟩ := i
      refine (congrArg _ (funext (Finset.sup'_apply ne fun ψ p => X.base.val p ψ))).mp (Finset.sup'_induction ne _ (fun _ a _ b => ?_) fun ψ _ => X.base.descends_unit ψ)
      exact a.combine (f := max) b (max_self _) (fun _ _ _ _ => (abs_max_sub_max_le_max ..).trans (by simp)) .sup (Divisors.sup_mem a.1 b.1)
    obtain ⟨Δ', j, e⟩ := (down.smul pos).limit _ (sub_pos.2 small)
    exact ⟨Δ', j, fun p => by grw [abs_sub_le _ (t * Δ (X.base.val p)), show |t * _ - _| ≤ _ from e p, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg pos, l]; linarith⟩
  | sup _ _ a b => exact two (f := max) a b (fun _ _ _ _ => (abs_max_sub_max_le_max ..).trans (by simp)) .sup
  | limit v _ near a => exact fun ε z => (a _ (half_pos z) _ (half_pos z)).imp fun Δ => .imp_right fun l p => by grw [abs_sub_le _ (v (ε / 2) p), near _ (half_pos z), l, le_weak]; linarith

structure IsLean (u : X.T.P → ℝ) : Prop where
  basic : IsBasic (X.T.place · |>.1.det) 0 u
  descends : X.base.Descends u
  le : ∃ M, ∀ p, ∀ x ≥ 0, (∀ f, |(X.T.place p).1.det.G f| ≤ f.gauge o * x) → |u p| ≤ M * x

def least : X.T.P → ℝ := (Exact.exists_least (υ := 0) X.T.places.dets (o ⊔ X.base_ball.choose)).choose

variable {X o} in
theorem isLean_of (basic : IsBasic (X.T.place · |>.1.det) 0 u) : (∃ M, ∀ p, |u p| ≤ M * X.least o p) → X.IsLean o u := by
  obtain ⟨⟨-, pos, least, -⟩, C, ball⟩ := And.intro (Exact.exists_least (υ := 0) X.T.places.dets (o ⊔ X.base_ball.choose)).choose_spec X.base_ball.choose_spec
  rintro ⟨M, le⟩
  replace le {k} (l : k ≤ o ⊔ X.base_ball.choose) (p x) (z : x ≥ 0) (h : ∀ f, |(X.T.place p).1.det.G f| ≤ f.gauge k * x) : |u p| ≤ |M| * x := (le p).trans
    (mul_le_mul (le_abs_self M) (least p x z fun f => (h f).trans (mul_le_mul_of_nonneg_right (f.gauge_mono l) z)) (pos p) (abs_nonneg M))
  exact ⟨basic, ⟨basic.convex X.T.places.dets (zero_mem _), isLimit_of_basic basic, |M| * |C|, fun p => (le le_sup_right p _ (mul_nonneg (abs_nonneg C) (X.base.nonneg p)) fun f =>
    (ball f p).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (X.base.nonneg p)) (f.gauge_nonneg _))).trans_eq (mul_assoc ..).symm⟩, _, le le_sup_left⟩

theorem least_spec : IsBasic (X.T.place · |>.1.det) 0 (X.least o) ∧ (∀ p, 0 ≤ X.least o p) ∧ ∃ l, ∃ C > 0, ∀ f p, |(X.T.place p).1.det.G f| ≤ C * f.gauge l * X.least o p :=
  (Exact.exists_least (υ := 0) X.T.places.dets (o ⊔ X.base_ball.choose)).choose_spec.imp_right (.imp_right And.right)

def Basic (_ : ℕ) := X.T.P

def cut : (X.Basic o → ℝ) →ₗ[ℝ] X.T.P → ℝ := .pi fun p => if X.least o p = 0 then 0 else .proj (φ := fun _ : X.Basic o => ℝ) p

theorem cut_cases (p) : (X.least o p = 0 ∧ (X.T.place p).1.det.G = 0 ∧ ∀ u, X.cut o u p = 0) ∨ X.least o p ≠ 0 ∧ ∀ u, X.cut o u p = u p :=
  (em _).imp (fun e => ⟨e, LinearMap.ext fun f => let ⟨_, _, _, l⟩ := (X.least_spec o).2.2; by simpa [e] using l f p, by simp [cut, e]⟩) fun e => ⟨e, by simp [cut, e]⟩

def top (p : X.Basic o) : ℝ := if X.least o p = 0 then 1 else X.least o p

theorem cut_le {u M} (h : ∀ p, |u p| ≤ M * X.top o p) (p) : |X.cut o u p| ≤ M * X.least o p := by
  obtain e | e := X.cut_cases o p; exacts [by simp [e], by simpa [e, top] using h p]

theorem top_ball : ∃ l C, ∀ f (p : X.Basic o), |(X.T.place p).1.det.G f| ≤ C * f.gauge l * X.top o p := let ⟨l, C, pos, le⟩ := (X.least_spec o).2.2
  ⟨l, C, fun f p => (le f p).trans (mul_le_mul_of_nonneg_left (by unfold top; split_ifs with e <;> simp [e]) (mul_nonneg pos.le (f.gauge_nonneg l)))⟩

instance : Divisors (X.Basic o) where
  majorant := X.top o
  units := (LinearMap.pi fun p : X.Basic o => (X.T.place p).1.det.G).range
  cone := {u | IsBasic (X.T.place · |>.1.det) 0 (X.cut o u) ∧ ∃ M, ∀ p, |u p| ≤ M * X.top o p}
  nonempty := Divisors.nonempty (P := X.T.P)
  majorant_pos p := by unfold top; split_ifs with e; exacts [one_pos, ((X.least_spec o).2.1 p).lt_of_ne' e]
  majorant_mem := ⟨by convert (X.least_spec o).1; ext p; obtain e | e := X.cut_cases o p <;> simp [e, top], 1, fun p => by
    unfold top; split_ifs <;> simp [abs_of_nonneg ((X.least_spec o).2.1 p)]⟩
  unit_mem := by
    rintro _ ⟨f, rfl⟩
    exact ⟨by convert IsBasic.unit f; rename_i p; obtain e | e := X.cut_cases o p <;> simp [e], let ⟨_, _, l⟩ := X.top_ball o; ⟨_, l f⟩⟩
  exists_le := And.right
  add_mem := fun ⟨a, M, x⟩ ⟨b, N, y⟩ => ⟨map_add (X.cut o) .. ▸ a.add b, M + N, fun p => by grw [Pi.add_apply, abs_add_le, x, y, add_mul]⟩
  smul_mem {_ c} z := fun ⟨a, M, x⟩ => ⟨map_smul (X.cut o) .. ▸ a.smul z, |c| * M, fun p => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, x, mul_assoc]⟩
  sup_mem := fun ⟨a, M, x⟩ ⟨b, N, y⟩ => ⟨by convert a.sup b; ext p; obtain e | e := X.cut_cases o p <;> simp [e], M + N, fun p =>
    abs_max_le_max_abs_abs.trans ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (by grw [x, y, add_mul]))⟩
  limit_mem {u} h := by
    choose! v mem near using h
    obtain ⟨C, top⟩ := Divisors.exists_le ((X.least_spec o).1.convex X.T.places.dets (zero_mem _))
    choose! δ δ0 small using fun (ε : ℝ) z => exists_pos_mul_lt (a := ε) z C
    refine ⟨.limit (X.cut o <| v <| δ ·) (fun ε z => (mem _ (δ0 ε z)).1) fun ε z p => ?_, ?_⟩
    · have := δ0 ε z; have := Divisors.majorant_pos p
      grw [← Pi.sub_apply, ← map_sub, X.cut_le o (u := u - _) (near _ (δ0 ε z)), le_of_abs_le (top p), ← small ε z]; linarith
    obtain ⟨M, l⟩ := (mem 1 one_pos).2
    exact ⟨1 + M, fun p => by linarith [l p, near 1 one_pos p, abs_sub_abs_le_abs_sub (u p) (v 1 p)]⟩

abbrev det (p : X.Basic o) := (X.T.place p).1.det

theorem basic_chains : IsChains (X.det o) := ⟨X.T.places.dets.fixed, fun f => ⟨f, rfl⟩, X.top_ball o⟩

variable {X o} in
theorem isLean_cut {u : X.Basic o → ℝ} (c : IsConvex u) : X.IsLean o (X.cut o u) := isLean_of c.1 (c.2.imp fun _ => X.cut_le o)

theorem follows_cut : Follows (X.det o) (X.T.place · |>.1.det) (X.cut o) := fun p =>
  (X.cut_cases o p).symm.imp (⟨p, rfl, ·.2⟩) fun e => ⟨by ext φ; simp [Chain.val_apply, e.2.1], e.2.2⟩

end FormsAsCovers.Summit.Main.Scene
