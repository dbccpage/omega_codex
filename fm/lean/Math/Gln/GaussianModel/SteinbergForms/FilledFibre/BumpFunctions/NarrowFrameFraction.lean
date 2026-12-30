import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.LeafFractions
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.BumpProduct

noncomputable section
namespace SteinbergForms.Leaf.Bumps
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite Setting Filling.Cells Filling.Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {T Z : Set Site} {g : Equiv.Perm Site} {k s t θ δ ε η μ ρ : ℝ}

theorem _root_.SteinbergForms.Filling.Stage.FractionConstructionData.le_count {X : Type} {J t : X → Bop K} (κ : FractionConstructionData T Z g J t μ δ ε) {x} {a u : Bop K} (oa : a.On Zᶜ) (ou : u.On Zᶜ)
    (j : J x * a = a) (d : Deep (-s) u) (h : Bop.Small θ (η * μ) (t x - u * a)) (l : δ < θ) : 1 - (η + 2 * ε) ≤ (κ.frac κ.small.gen x a).count (s + δ) := by
  replace h := κ.small_cut ((κ.off (κ.on_frame x)).sub (ou.mul oa)) h
  replace j := (κ.cut_mul (κ.off (κ.on_jets x)) a).trans congr(κ.cut * g • $j)
  replace d := κ.proj_cut.deep.mul (θ := -s) (d.perm g)
  rw [smul_sub, mul_sub, ← κ.cut_mul ou] at h; rw [FractionConstructionData.frac_apply, Trivial.form_apply]
  generalize κ.small = τ; generalize κ.cut * g • a = a at *; generalize κ.cut * g • u = u at *
  have r := small_of_rank (θ := θ - δ) ((rank_mul_le_right (τ.inv x * u) _).trans ((rank_mul_le_left _ (a * τ.gen)).trans (τ.right x)))
  rw [sub_mul, ← mul_assoc _ a, j] at r
  have e := κ.copies.small_blow (a := κ.cut * κ.unit - τ.inv x * u * (κ.cut * g • t x) * τ.gen * (κ.cut * κ.unit) * (τ.inv x * (a * τ.gen)))
    ((((small_of_rank (τ.left x)).add ((h.mul_left (θ := θ - δ) (τ.deep_inv x)).mul_right (θ := θ - δ) τ.deep_gen)).add r).of_eq
      (by rw [mul_assoc _ τ.gen (κ.cut * κ.unit), τ.gen_mul]; noncomm_ring))
  rw [map_sub, ← Copies.blow_mul, Copies.blow_self] at e
  have A := e.count_le (t := 0)
  have B := (κ.copies.deep_blow ((((τ.deep_inv x).mul d le_rfl).mul (τ.deep_frame x) le_rfl).mul τ.deep_gen le_rfl)).count_mul_left (θ := 0) (t := s + δ)
    (κ.copies.blow (τ.inv x * (a * τ.gen)))
  have := (count_le_add 0 1 _).trans (add_le_add B A)
  rw [IsProj.one.count le_rfl, rank_one] at this
  linarith [congr(κ.size * ε * $κ.rank_cut), congr((η + 2 * ε) * $κ.size_mul)]

variable [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {f : Pt n → Cl}
  {φ : L.Fun} {A : Set G} {V Y : Set (Pt n)}

def IsFn (f : Pt n → Cl) : Prop := ∃ (s : Stage) (C : ℝ≥0), f ∈ s.fns n ∧ ∀ z, ‖f z‖₊ ≤ C

omit [NeZero n] in
theorem analytic_pull (γ : SL(n, ℚ_[ℓ])) (l : ∀ z ∈ V, γ • z ∈ Y) : Analytic Y f → Analytic V fun z => f (γ • z)
  | ⟨s, h⟩ => (s.exists_comp γ.1 1).imp fun _ k => by simp only [Shtuka.translate_one] at k; exact (k Y f h).subset l

namespace IsFn

omit [NeZero n] in
theorem pull (γ : SL(n, ℚ_[ℓ])) : IsFn f → IsFn fun z => f (γ • z)
  | ⟨s, C, m, b⟩ => (Labelled.exists_comp_translate_mem_functions s γ.1 1).imp fun _ k => ⟨C, by simp only [Shtuka.translate_one] at k; exact k.2 f m, fun _ => b _⟩

omit [NeZero n] in
theorem indicator (h : ∀ᶠ s : Stage in atTop, s.Fixes (· ∈ Y)) : IsFn f → IsFn (Y.indicator f)
  | ⟨s, C, m, b⟩ => (h.and (eventually_ge_atTop s)).exists.imp fun _ ⟨h, l⟩ =>
    ⟨C, fun τ y z c => by have := h c; have := Stage.functions_mono l m c; by_cases y ∈ Y <;> simp_all, fun z => by by_cases z ∈ Y <;> simp [*]⟩

variable (h : IsFn f) (p : 0 < k)
include h p

theorem le {v w} (l : φ.IsBoundedByPow A Y v) (e : ∀ z ∈ Y, ‖f z‖₊ ^ k⁻¹ * v z ≤ w z) : (L.root f k φ).IsBoundedByPow A Y w :=
  let ⟨_, _, m, b⟩ := h; (l.root m b p).mono inter_subset_left le_rfl e

theorem zero (φ : L.Fun) (e : ∀ z ∈ Y, f z = 0) {w} : (L.root f k φ).IsBoundedByPow A Y w :=
  h.le p (φ.exists_le.choose_spec.mono le_top le_top fun _ _ => le_rfl) fun z m => by simp [e z m, p.ne']

theorem low (l : Low φ A Y t) (e : ∀ z ∈ Y, ‖f z‖₊ = pw s ^ k) : Low (L.root f k φ) A Y (t + s) :=
  h.le p l fun z m => by rw [e z m, NNReal.rpow_rpow_inv p.ne', ← pw_add, add_comm]

theorem analytic (a : φ.Analytic Y) : Analytic Y f → (L.root f k φ).Analytic Y
  | ⟨_, e⟩ => let ⟨_, _, m, b⟩ := h; a.mul (isRow_root (Stage.functions_mono le_sup_left m) b p) (.of_forall fun _ => (e.mono le_sup_right).pow _)

theorem «on» (o : φ.On T) : (L.root f k φ).On T := let ⟨_, _, m, b⟩ := h; o.mul (isRow_root m b p)

theorem left {c : Bop K} (o : c.On L.sitesᶜ) (φ) : L.left c (L.root f k φ) = L.root f k (L.left c φ) :=
  let ⟨_, _, m, b⟩ := h; congr($((commute_left_mul o (isRow_root m b p)).eq) φ)

theorem act (γ φ) : L.act γ (L.root f k φ) = L.root (fun z => f ((L.toSL γ)⁻¹ • z)) k (L.act γ φ) :=
  let ⟨_, _, m, b⟩ := h; congr($(act_mul_fun (L := L) (isRow_root m b p) γ) φ)

theorem exists_inverse (a : Analytic Y f) (e : ∀ z ∈ Y, ‖f z‖₊ = pw s ^ k) : ∃ F, IsFn F ∧ Analytic Y F ∧ (∀ z ∈ Y, ‖F z‖₊ = pw (-s) ^ k) ∧
    ∀ φ, (L.root F k (L.root f k φ) - φ).IsBoundedByPow univ Y 0 := by
  obtain ⟨S, C, m, b⟩ := h
  let F (z) := if ‖f z‖₊ = pw s ^ k then (f z)⁻¹ else 0
  have pos : 0 < pw s ^ k := NNReal.rpow_pos (negPower_pos s)
  have i : F ∈ S.fns n := fun τ y z c => by simp [F, m c, apply_ite τ]
  have l (z) : ‖F z‖₊ ≤ (pw s ^ k)⁻¹ := by unfold F; split <;> simp [*]
  refine ⟨F, ⟨S, _, i, l⟩, a.imp fun _ a => (a.inv pos (e · · |>.ge)).congr fun z m => by simp [F, e z m],
    fun z m => by simp [F, e z m, negPower_neg, NNReal.inv_rpow], fun φ => ?_⟩
  have u := isRow_root (σ := σ) i l p; have v := isRow_root (σ := σ) m b p
  have o : IsRow S fun (_ : σ) (_ : Unit) => (1 : Pt n → Cl) := .const (one_mem _)
  have r := isRow_add (u.mul v) (g := fun _ _ => -1) ⟨.of_forall fun _ _ => neg_mem (one_mem _), 1, by simp⟩
  have q := mul_fun_add (L := L) (F := (fun i => F ^ ⌈σ.N i / k⌉₊) * (fun i => f ^ ⌈σ.N i / k⌉₊) + -1) (F' := 1) r o
  rw [neg_add_cancel_right, mul_fun_mul u v, mul_fun_one] at q
  rw [show L.root F k (L.root f k φ) = _ from congr($q φ), LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_right]
  exact ((φ.exists_le.choose_spec.subset (subset_univ Y)).mul (v := 0) r (.of_forall fun _ z m => by
    simp [F, e z m, nnnorm_pos.1 (e z m ▸ pos)])).mono le_top le_rfl (by simp)

end IsFn

variable {P : CellParameters G} {S : Shape} {D : Discs S} {x : G × Pt n}

theorem IsFn.exists_divide (h : IsFn f) (p : 0 < k) (c : Cell L P D Z μ x) {F} (fit : Fits P S Y F) (m : x.2 ∈ Y) (a : Analytic (P.ball x.2 S.wide) f)
    (e : ∀ z ∈ P.ball x.2 S.wide, ‖f z‖₊ = pw s ^ k) (tame : Tamed P D x.2 t φ) :
    ∃ u : Bop K, u.On Z ∧ Deep (-(s + 3 * P.loss)) u ∧ Deep (t + P.err * P.depth - 5 * P.loss) (c.core * c.read φ - u * c.read (L.root f k φ)) := by
  obtain ⟨⟨F, H, A, E, inv⟩, ⟨χ, i, near⟩, _⟩ := And.intro (h.exists_inverse (L := L) p a e) (And.intro tame.near P.loss_pos)
  have sub := P.ball_mono x.2 D.outer_le
  replace near := h.low p near e; rw [map_sub] at near
  have T : Tamed P D x.2 (t + s) (L.root f k φ) :=
    ⟨⟨_, h.analytic p i a, near.of_le .rfl .rfl⟩, h.low p tame.outer (e · <| sub ·), (h.low p tame.wide e).of_le .rfl .rfl⟩
  refine ⟨c.core * c.read (L.root F k c.lift), c.on_core.mul (c.on_read le_rfl (H.on p c.on_lift)),
    c.proj_core.deep.mul (c.deep_of_ball fit m ((H.low p c.low_lift (E · <| sub ·)).of_le (subset_univ _) .rfl le_rfl)), ?_⟩
  have X := c.deep_core_near fit m ⟨_, H.analytic p ((h.analytic p i a).sub ((c.analytic _).smul (c.read (L.root f k φ)))) A, by
      rw [← map_sub, sub_sub_sub_cancel_right]; exact (H.low p near E).of_le .rfl .rfl⟩
    (H.low p ((c.low_sub fit m T).of_le (smul_set_mono P.leaves.core_subset) (fit.tube_anti (sub_le_self _ P.loss_pos.le)) le_rfl)
      (E · <| fit.tube_subset m _ D.inner_lt.le ·))
  have Y := c.proj_core.deep.mul (c.deep_of_ball (t := t + P.err * P.depth - 5 * P.loss) fit m ((inv φ).of_zero (subset_univ _) sub)) (zero_add _).ge
  exact (Deep.sub X.mono Y).of_eq (by simp only [map_sub, map_smul, op_smul_eq_mul]; noncomm_ring)

theorem IsFn.le_count {b : Back L} {e u : Bop K} (h : IsFn f) (p : 0 < k) (M : SectionFractionData b P D T Z g e Y ρ δ ε) (m : x.2 ∈ Y)
    (a : Analytic (P.ball (b.rep x).2 S.wide) f) (q : ∀ z ∈ P.ball (b.rep x).2 S.wide, ‖f z‖₊ = pw s ^ k) (tame : Tamed P D (b.rep x).2 t M.narrow)
    (o : φ.On Zᶜ) (cut : L.left e φ = φ) (d : Deep 0 u) (r : (1 - u).rank ≤ ε * (e.rank * M.rank))
    (l : Low (φ - op u • L.root f k M.narrow) ((b.rep x).1 • P.leaves.supp) (P.ball (b.rep x).2 D.outer) (θ + s + 3 * P.loss))
    (big : θ ∈ Ioc δ (t + P.err * P.depth - 5 * P.loss)) : 1 - 4 * ε ≤ (M.frac M.fractionConstruction.small.gen x φ).count (s + 3 * P.loss + δ) := by
  let y : G × Y := (x.1, ⟨x.2, m⟩)
  obtain ⟨v, ov, dv, H⟩ := h.exists_divide p (M.cell y) M.fits (b.rep_mem m) a q tame
  have A := (H.mul (θ := θ) d (by linarith [big.2])).sub (dv.mul (M.deep_read y l))
  have B := small_of_rank (θ := θ) ((rank_mul_le_left _ ((M.cell y).read M.narrow)).trans (M.rank_margin y))
  rw [sub_mul, mul_assoc (M.cell y).core, M.jets_read M.cut_narrow] at B
  rw [M.frac_eq m]
  refine le_of_eq_of_le (by ring) (M.fractionConstruction.le_count (η := 2 * ε) (M.off_read o y) (M.fractionConstruction.off (ov.mono M.subset.2)) (M.jets_read cut y) dv ?_ big.1)
  exact (((A.small le_rfl).add B).add (small_of_rank ((rank_mul_le_right ((M.cell y).core * (M.cell y).read M.narrow) _).trans r))).mono.of_eq
    (by simp only [map_sub, map_smul, op_smul_eq_mul]; noncomm_ring)

end SteinbergForms.Leaf.Bumps
