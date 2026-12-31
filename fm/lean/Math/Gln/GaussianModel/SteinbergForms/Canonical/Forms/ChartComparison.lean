import Gln.GaussianModel.SteinbergForms.Canonical.Forms.CommonPresentation
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.SidesMeetInDivisor

noncomputable section
namespace SteinbergForms.Canonical.Forms
open CategoryTheory GaussianFoundations RankTwoForms Filter Topology Filling Lifting

set_option linter.unusedSectionVars false

variable {m W : ℕ} [NeZero m] {v w : Width} {S : Set Site} {c t δ : ℝ} {q : ℕ}

namespace ChartWithDepth
variable {τ} (C : ChartWithDepth m τ) 

theorem close (F : C.seq) (u : C.bounded) (r : C.strict) (full : ∀ k, C.θ - δ * C.θ ≤ C.size C.θ (u.1 k))
    (l : ∀ k, C.length C.θ !![F.1 k * u.1 k; r] ≤ min (C.size C.θ r) (C.size C.θ (F.1 k * u.1 k)) + δ * C.θ) :
    1 - δ ≤ γ (C.ore.map u) ∧ C.joint (C.cls F * C.ore.map u) (C.ofStrict r) ≤ min (γ (C.ofStrict r)) (C.norm (C.cls F * C.ore.map u)) + δ := by
  obtain ⟨R, k, e⟩ : ∃ R : C.seq, (∀ k, R.1 k = r) ∧ C.ofStrict r = C.cls R := ⟨C.toSeq ⟨fun _ => r, r.2.imp fun _ => C.const_wide⟩, fun _ => rfl, rfl⟩
  have := le_of_tendsto_of_tendsto' (C.tendsto_gauss !![F * C.toSeq u; R]) (((C.tendsto_norm R).min (C.tendsto_norm (F * C.toSeq u))).add_const (δ * C.θ)) fun i => by
    rw [k, Subring.coe_mul, Pi.mul_apply]; exact (l i).trans_eq' (congrArg _ (Matrix.ext (by simp [k]; rfl)))
  rw [← min_mul_of_nonneg _ _ C.pos.le, ← add_mul, C.cls.map_mul, ← e] at this
  exact ⟨le_of_mul_le_mul_right ((one_sub_mul ..).trans_le (ge_of_tendsto' (C.tendsto_norm (C.toSeq u)) full)) C.pos,
    (le_of_mul_le_mul_right this C.pos).trans' (Len.sub _ id 0 (by simp [e, toFn]))⟩

end ChartWithDepth

def bulk (C : Chart (m + 1)) : ℝ := letI := C.datum; C.Y.unit * (C.scale 0 * C.scale 1) ^ m

theorem ChartWithDepth.unit_eq {τ} (C : ChartWithDepth m τ) : C.unit = C.θ * bulk C.toChart := by
  let := C.datum; simp [unit, bulk, Frames.rk_frame, Divisor.volume, scaled_apply, (C.scale_pos _).le, mul_pow]

theorem bulk_pos (C : Chart (m + 1)) : 0 < bulk C := let := C.datum; mul_pos C.Y.unit_pos (pow_pos (mul_pos (C.scale_pos 0) (C.scale_pos 1)) m)

abbrev _root_.SteinbergForms.Canonical.Chart.Far.wide {C : Chart (m + 1)} [letI := C.datum; HasRationals C.K] {Z} (F : C.Far Z S q W c) : letI := C.datum; C.Y.Wide Z S q W c 1 :=
  letI := C.datum; ⟨F.G.A, F.G.parts, F.G.φ.codRestrict _ F.G.germ, fun h => by simpa [Divisor.hodge] using F.G.mem_hom 0 h, by simpa using F.G.unit, ⟨_, F.G.pos, F.power⟩, F.F, F.side⟩

namespace Setting.SeparatedRationalCut
variable {X : Setting m Bool} [∀ p, letI := (X.C p).datum; HasRationals (X.C p).K] {Z} (P : X.SeparatedRationalCut Z t) {r : ℝ} (z : 0 ≤ r) {p} (F : (X.C p).Far (Z p) S q W c) (κ : Set.Icc (-1 : ℝ) 1)

def far := P.fibre (T := 1) z F.wide (σ := (X.C p).steps) (κ := κ) (eq := fun _ => funext fun _ => by simp [ChartWithDepth.real])

theorem far_eq (deep) (b : letI := (X.C p).datum; (X.C p).Y.Arrow S) (x) : letI := (X.C p).datum; ∀ h : b.form ∈ (X.slab p).integral w, b.source = (X.C p).div v →
    b.target = (X.C p).div (v + w) → 0 ≤ v → 0 ≤ w → letI Y := P.far z F κ deep; letI M := (slice (F.G.hom b) X.θ).mod
    letI β := Langton.arrow₁ (𝔉 := (plain (X.slab p).Form).bundles) (v + x) (v + x + w) (ChartWithDepth.ofStrict _ ⟨_, _, h⟩)
    Y.α (Y.ranks (Y.L.twist 0 (-x)) β) = κ * (F.F M.ranks / X.θ / bulk (X.C p)) ∧
      ∀ U, Y.A.defect U (Abelian.image ((Y.M (Y.L.twist 0 (-x))).map β)) = F.G.A.defect U M / X.θ / bulk (X.C p) := by
  let := (X.C p).datum
  intro h source target i j
  let Y := P.far z F κ deep
  have e : Y.ranks (Y.L.twist 0 (-x)) (Langton.arrow₁ (𝔉 := (plain (X.slab p).Form).bundles) (v + x) (v + x + w) (ChartWithDepth.ofStrict _ ⟨_, _, h⟩)) =
      (X.slab p).unit⁻¹ • (slice (F.G.hom b) X.θ).mod.ranks := funext fun B => by
    let := B.left; let := B.right
    obtain ⟨off, e⟩ := ((X.slab p).ranks_image F.G b h source target).2 B
    refine .trans ?_ ((eq_inv_mul_iff_mul_eq₀ (X.slab p).unit_pos.ne').2 e.symm)
    exact (X.factor p).ranks_eq (v := v) (W := w) (by rw [sub_neg_eq_add]; exact Langton.pure_cells _) (by rw [sub_neg_eq_add, add_right_comm v w]; exact Langton.pure_cells _) ⟨i, j⟩
      (fun a c => congr($(mat_plain (u := v + x) (v := v + x + w) ((X.slab p).ofStrict_mem (f := ⟨_, _, h⟩) h)) a c)) ⟨fun _ => Langton.Scale.d_nonneg _ _, fun _ => Langton.Scale.d_nonneg _ _⟩
      (fun a c => widen (A := (X.slab p).Form) (Y.mem (B.mem a c)) (congrArg₂ (· - ·) (width_plain _) (width_plain _)).le)
      ((lies_sub.1 (((X.slab p).lies_strict (f := ⟨_, _, h⟩)).2 b.on)).of fun _ e => congrArg (ChartWithDepth.ofStrict _) e) off
  simp only [div_div, ← (X.slab p).unit_eq, div_eq_inv_mul _ (X.slab p).unit]
  exact ⟨(congrArg _ e).trans (congrArg (κ.1 * ·) (F.F.smul ..)), Nets.defect_of_ranks ((Y.ranks_image _ _ _ _ (Abelian.image.fac _)).trans e)⟩

end Setting.SeparatedRationalCut

set_option maxHeartbeats 1000000 in
theorem slices (large : m ≤ W) : ∃ s₀, ∀ {C : Bool → Chart (m + 1)} [∀ p, letI := (C p).datum; HasRationals (C p).K] {Q : Rational C} {q : Bool → ℕ} [∀ p, NeZero (q p)] {Z}
    {c : Bool → ℝ}, Q.Spans → Aligned C q → (∀ p k, s₀ ≤ (C p).scale k) → (C true).scale 0 = (C true).scale 1 → Q.Cuts Z → (∀ p, ∃ w s, (C p).Separates (Z p) 1 w s) →
    (∀ p, 0 < c p) → ∀ v ≥ 0, ∀ w ≥ 0, ∀ ε > 0, ∃ U : ℕ, ∃ δ > 0, ∀ {S : Bool → Set Site} (F : ∀ p, (C p).Far (Z p) (S p) (q p) W (c p))
      (b : ∀ p, letI := (C p).datum; (C p).Y.Arrow (S p)), ∀ θ ≥ 1, Q.ShadowsAt (fun p => letI := (C p).datum; (b p).form) δ θ →
      (∀ p, letI := (C p).datum; (b p).source = (C p).div v ∧ (b p).target = (C p).div (v + w) ∧ (C p).Y.Integral ((C p).div w) (b p).form ∧
        (F p).G.A.defect U (slice ((F p).G.hom (b p)) θ).mod / θ ≤ δ) →
          letI x p := letI := (C p).datum; (F p).F (slice ((F p).G.hom (b p)) θ).mod.ranks / θ / (C p).factor (q p); |x true - x false| ≤ ε := by
  obtain ⟨r, z, r₀, z₀, main⟩ := Langton.exists_near (m + 1) W (2 * m + 1)
  refine ⟨r₀⁻¹, fun {C _ Q q _ Z c} spans aligned big equal cuts apart hc v hv w hw ε e => ?_⟩
  have pos := (NeZero.pos m).trans_le large
  choose _ _ sep using apart
  let x p := (C p).steps.slant (q p) 1 ^ m
  have ne p : x p ≠ 0 := pow_ne_zero _ (Langton.Scale.slant_ne _ _ _)
  obtain ⟨t, t0, ⟨-, t1⟩, shallow, κ⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) <|
    (eventually_all.2 fun p => small (f := fun t => t) (g := fun _ => c p / W) (div_pos (hc p) (by simpa))).and
      (eventually_all.2 fun p => small (f := (|· / x p|)) (g := fun _ => 1) (by simp))).pos
  let d (T : ℕ) := (C true).steps.d fun _ => T
  let n p := (C p).steps.d fun _ => m + 1
  obtain ⟨T, late, far⟩ := ((eventually_ge_atTop (m + 1)).and <| eventually_all.2 fun p => eventually_all.2 fun s =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const ((C true).steps.pos s)).eventually_ge_atTop (n p s)).exists
  obtain ⟨U, main⟩ := main (c := (C · |>.steps)) (ν := fun p => (t / x p) • farSides (m + 1) (q p)) (T := fun _ => T)
    (Langton.Scale.agree _ _ aligned ((div_mul_cancel₀ _ (ne _)).trans (div_mul_cancel₀ _ (ne _)).symm))
    (have k s : (C true).scale s = (C true).scale 1 := by fin_cases s <;> simp [equal]
      congrArg (·⁻¹) ((k _).trans (k _).symm)) (fun p _ => inv_le_of_inv_le₀ z₀ (big p _)) (fun _ _ => Submodule.smul_mem _ _ (farSides_mem large _ _)) (fun _ => late) _ (mul_pos t0 e)
  have η := Round.η_pos U
  have start p k : 0 < (v + n p) k := add_pos_of_nonneg_of_pos (hv k) (mul_pos (by positivity) ((C p).steps.pos k))
  let V := w ⊔ (v + d T + 1)
  obtain ⟨a, a0, ⟨-, a1⟩, nearly⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) <| Setting.exists_nearly (m := m) (u := v + d T) (w := (v + n ·)) (R := v + d T + dg U)
    (e := Round.η U / 5) (fun p => ⟨start p, add_le_add_right (far p) v⟩) (le_add_of_nonneg_right fun _ => by simp) (by positivity) (V + V)).pos
  choose a' a'0 span using fun p => spans _ (start p) a a0
  obtain ⟨δ, d0, ⟨-, d1⟩, d2, d3⟩ := (Eventually.and (Ioo_mem_nhdsGT a0) <| (eventually_all.2 fun p => small (f := fun t => t) (g := fun _ => a' p) (a'0 p)).and
    (eventually_all.2 fun p => small (f := (· / bulk (C p))) (g := fun _ => Round.η U) (by rwa [zero_div]))).pos
  refine ⟨U, δ, d0, fun {S} F b θ deep shadow h => ?_⟩
  choose source target int defect using h
  choose f near low on u form full close using fun k => shadow _ (tiny_pos k)
  obtain ⟨slab, rfl⟩ : ∃ slab : Bool → ChartWithDepth m ⟨θ, deep⟩, (slab · |>.toChart) = C := ⟨(⟨C ·⟩), rfl⟩
  let X : Setting m Bool := ⟨_, slab, Q, spans⟩
  let P := X.parting cuts sep t0 t1.le
  let g : X.near := ⟨f, X.near_of (tendsto_tiny.mono_right nhdsWithin_le_nhds) fun k => ⟨near k, fun p y => SteinbergRankThree.Divisible.mono (low k p y) (by simp [(tiny_pos k).le]), on k⟩⟩
  have wide p : (fun k => (⟨u k p, dg δ, (form k p).1⟩ : (X.slab p).strict)) ∈ (X.slab p).wide (dg δ) := fun _ d =>
    .of_forall fun k => (X.slab p).integral_mono (le_add_of_nonneg_right fun _ => d.le) (form k p).1
  let y : X.A := fun p => (X.slab p).ore.map ⟨_, _, wide p⟩
  let s : X.A := fun p => ChartWithDepth.ofStrict _ ⟨_, w, int p⟩
  have hy : y ∈ Forms.form (dg δ) := fun p => Ore.Frac.of (wide p)
  have hs : s ∈ Forms.form w := fun p => ChartWithDepth.ofStrict_mem _ (int p)
  replace close p := (X.slab p).close (X.toSeq p g) ⟨_, _, wide p⟩ ⟨_, w, int p⟩ (full · p) (close · p)
  obtain ⟨A, B, h, lines, pure, k⟩ := nearly (y := y) hw (widen hy) hs (fun p => (close p).1.trans' (by linarith)) fun j =>
    Setting.offers (f := g) (start j · |>.le) (span j θ deep) hy (widen hs le_sup_left) (le_sup_of_le_right (add_le_add_left (add_le_add_right (far j) v) 1)) ⟨a0.le, a1.le⟩ (d2 j) d1.le close
  have eq p := P.far_eq (v := v) (w := w) z.le (F p) ⟨t / x p, abs_le.1 (κ p).le⟩ (by simpa using (shallow p).le) (b p) (d T) (int p) (source p) (target p) hv hw
  have := main (fun p => P.far z.le (F p) ⟨t / x p, abs_le.1 (κ p).le⟩ (by simpa using (shallow p).le)) X.divisible ((theory_extends _).cells (base _)) (theory_extends _).passes
    (X.factor · |>.theory_extends.dim) h (fun p => Langton.arrow₁ (𝔉 := (plain (X.slab p).Form).bundles) (v + d T) (v + d T + w) (s p)) lines
    ⟨_, le_add_of_le_of_nonneg (le_add_of_nonneg_left hv) fun _ => a0.le, pure⟩ fun p => (k p).imp fun _ ⟨i, j, k⟩ =>
      ⟨((eq p).2 U).trans_le ((div_le_div_of_nonneg_right (defect p) (bulk_pos _).le).trans (d3 p).le), fun x l => (i x l.1 (add_le_add_right l.2 _)).trans (by linarith),
        by rw [add_sub_add_left_eq_sub, sub_eq_neg_add] at j; exact j.trans (by linarith),
        fun x l => (k x ⟨add_assoc v _ x ▸ add_nonneg hv (neg_le_iff_add_nonneg'.1 l.1), add_le_add_right l.2 _⟩).trans (by linarith)⟩
  replace this := congr(|$((eq true).1) - $((eq false).1)|).ge.trans this
  have e p (y : ℝ) : t / x p * (y / bulk (X.C p)) = t * (y / (X.C p).factor (q p)) := by simp only [x, bulk, Chart.factor, Nat.add_sub_cancel]; ring
  refine le_of_mul_le_mul_left (this.trans' ?_) t0
  erw [e, e, ← mul_sub, abs_mul, abs_of_pos t0]

end SteinbergForms.Canonical.Forms
