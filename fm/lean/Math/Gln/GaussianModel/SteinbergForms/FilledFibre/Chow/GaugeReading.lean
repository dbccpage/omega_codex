import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AnalyticGauge
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.JetInvariance
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.ConstantBounds

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Cells MeasureTheory MulOpposite
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Pt Setting IsRow IsTest pw)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G Λ : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {s : Leaf.Stage} {Ω Y I O : Set (Pt n)} {A : Set G} {t δ Θ : ℝ} {φ : L.Fun} {R : Set Site}

section
variable {f : ∀ i, L.Idx i → Pt n → Cl}

theorem isRow_cut (o : s.Fixes (· ∈ Ω)) (h : ∀ i u, s.Analytic Ω (f i u) ∧ Val Ω (t * σ.N i) (f i u)) : IsRow s fun i u => Ω.indicator (f i u) :=
  ⟨.of_forall fun i u => (h i u).1.indicator_mem o, pw t, .of_forall fun i u z => by by_cases m : z ∈ Ω <;> simp [m, val_iff.1 (h i u).2 z]⟩

end

theorem exists_analytic {w} (a : φ.Near Ω w) (o : φ.On Rᶜ) (c : R.Countable) (d : Disjoint R L.sites) : ∃ χ : L.Fun, χ.Analytic Ω ∧ (φ - χ).IsBoundedByPow univ Ω w ∧ χ.On Rᶜ := by
  obtain ⟨χ, a, e⟩ := a
  obtain ⟨T, t, k⟩ := φ.exists_on
  obtain ⟨U, u, j⟩ := χ.exists_on
  obtain ⟨g, C, far⟩ := exists_copies Unit ((t.mono (inter_subset_left (t := Rᶜ))).union L.countable) c u (by sites)
  have fix (s) (m : s ∈ T ∩ Rᶜ ∪ L.sites) : (g ())⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (C.fix () s m).symm
  have h (s) (m : s ∈ L.sites) := fix s (.inr m)
  refine ⟨(L.copy _ h).map χ, by simpa using (L.copy _ h).analytic_iff.2 a, ?_, ((L.copy _ h).on_iff.2 j).mono (image_subset_iff.2 fun s m => .inl fun r =>
    (far ()).notMem_of_mem_left m ⟨_, r, by simp⟩)⟩
  rw [← (k.inter o).copy_eq h fun s m => fix s (.inl m), ← map_sub]; exact (Setting.le_copy h).2 e

theorem exists_rows {D : ℝ} (a : φ.Near Ω fun _ => pw D) (b : Low φ univ Ω t) (l : t ≤ D) (p : 0 < δ) (o : φ.On Rᶜ) (c : R.Countable) (d : Disjoint R L.sites)
    (fix : s.Fixes (· ∈ Ω)) (lev : L.level ≤ s.2) : ∃ (J : Type) (_ : Fintype J) (f : J → _) (x : J → Bop K),
      (∀ j, (IsRow s (f j) ∧ ∀ i u, s.Analytic Ω (f j i u) ∧ Val Ω 0 (f j i u)) ∧ Deep (t - δ) (x j) ∧ (x j).On Rᶜ) ∧
        Low (φ - ∑ j, op (x j) • L.ofRow s (f j)) univ Ω D := by
  classical
  obtain ⟨χ, a, e, o⟩ := exists_analytic a o c d
  have k : Low (op (Bop.power K (δ - t)).1 • χ) univ Ω δ := by simpa using Low.mul_deep (b.sub (Low.of_le e le_rfl le_rfl l)) (.power (δ - t))
  obtain ⟨J, _, f, x, h, eq⟩ := (o.smul (Bop.on_power _ (δ - t))).exists_sum c d
    (k.mem_inf fix lev p (Λ := fun _ => ⟨(ofStage s Ω).toAddSubmonoid, fun c _ => Leaf.Stage.Analytic.mul (.const c.2.1)⟩) ((a.smul (Bop.power K (δ - t)).1).mem_span fix))
  let g (j i) := if ∀ u, s.Analytic Ω (f j i u) ∧ Val Ω 0 (f j i u) then f j i else 0
  have same (j) : ∀ᶠ i in σ.𝒰, f j i = g j i := (h j).2.1.mono fun i h => (ite_eq_left fun u => ⟨(h u).1, zero_mul (σ.N i : ℝ) ▸ val_iff.2 (h u).2⟩).symm
  have rows (j) : IsRow s (g j) := ⟨(h j).1.mem.mp ((same j).mono fun _ e => e ▸ id), (h j).1.bdd.imp fun _ h => h.mp ((same j).mono fun _ e => e ▸ id)⟩
  have congr (j) : L.ofRow s (f j) = L.ofRow s (g j) := by
    obtain ⟨r, e⟩ := (rowGraph L s).sub_mem (x := (f j, L.ofRow s (f j))) (y := (g j, L.ofRow s (g j))) ⟨(h j).1, rfl⟩ ⟨rows j, rfl⟩
    exact sub_eq_zero.1 (e.symm.trans (Setting.Fun.le_ofRow r ((same j).mono fun i e => by simp [e])).eq_zero)
  refine ⟨J, ‹_›, g, (x · * (Bop.power K (δ - t))⁻¹.1), fun j => ⟨⟨rows j, fun i => ?_⟩, (Bop.deep_zero_iff.2 (h j).2.2.1).mul (.power_inv _),
    (h j).2.2.2.mul ((Bop.on_power ..).of_mul_eq_one (Units.mul_inv _))⟩, ?_⟩
  · simp only [g]; split; exacts [‹_›, fun _ => ⟨.const (zero_mem _), fun _ _ => by simp⟩]
  simp only [op_mul, mul_smul, ← Finset.smul_sum, ← congr, ← eq]
  rwa [smul_smul, ← op_mul, Units.mul_inv, op_one, one_smul]

variable [NeZero n] [Fintype Λ] {P : CellParameters G} {S : Shape} {D : Discs S} {Z : Set Site} {μ : ℝ} {x : G × Pt n} {F : Set (Matrix.SpecialLinearGroup (Fin n) ℚ_[ℓ])}
  {f : Λ → ∀ i, L.Idx i → Pt n → Cl} {M : ∀ i, Matrix (Λ × L.Idx i) (Λ × L.Idx i) Cl}

variable (L M) in
def block (k l : Λ) : Bop K := ordOp K L.chart fun i => .of fun u v => M i (k, u) (l, v)

theorem measurable_supp (L : Setting K n Γ G) (P : CellParameters G) (g : G) : MeasurableSet (g • P.leaves.supp) :=
  have := L.topGroup; have := L.borel; (P.leaves.isOpen_supp.smul g).measurableSet

theorem read_mul_cut (c : Cell L P D Z μ x) (f) : c.read (L.ofRow s f) * L.cut s.2 (x.1 • P.leaves.supp) = c.read (L.ofRow s f) := by
  have m := measurable_supp L P x.1
  rw [← op_smul_eq_mul, ← map_smul, ← Setting.only_ofRow m, ← sub_eq_zero, ← map_sub]
  refine Bop.ext (Divisible.eq_zero fun t => Bop.deep_iff.1 (c.deep (Setting.Fun.IsBoundedByPow.mono ((Setting.Fun.le_only (Z := univ) m).1 ?_) (by simp) subset_rfl fun _ _ => le_rfl)))
  rw [map_sub, ← Module.End.mul_apply, ← Setting.only_inter m m, inter_self, sub_self]; exact .zero

namespace Gauges
variable (h : Gauges s Ω O I Θ (fun i (p : Λ × _) => f p.1 i p.2) M) (c : Cell L P D Z μ x) (r : ∀ l, IsRow s (f l) ∧ ∀ i u, s.Analytic Ω (f l i u) ∧ Val Ω 0 (f l i u))
  (sub : P.ball x.2 S.wide ⊆ Ω) (fits : Cells.Fits P S Y F) (mem : x.2 ∈ Y)
include h r sub fits mem

theorem exists_factor (fix : s.Fixes (· ∈ Ω)) (o : S.tube x.2 P.loss D.outer ⊆ O) (i : S.tube x.2 P.depth D.inner ⊆ I) : ∃ m : Λ → Bop K, (∀ k, Deep 0 (m k) ∧ (m k).On Z) ∧
    ∀ l, Deep (Θ - (1 - P.err) * P.depth) (c.core * (c.read (L.ofRow s (f l)) - ∑ k, m k * block L M k l)) := by
  obtain ⟨g, B, b, e⟩ := h.lift
  have row (k) := isRow_cut (L := L) (f := fun i u => g i (k, u)) fix fun i u => ⟨(e ..).1, (e ..).2.1⟩
  have ord (k l) : Ordinary fun i => .of fun u v => M i (k, u) (l, v) := .of_int s.1 fun _ _ _ => h.mem ..
  refine ⟨fun k => c.read (L.ofRow s fun i u => Ω.indicator (g i (k, u))), fun k => ⟨c.deep (low_ofRow (row k) b <| .of_forall fun i u z m => ?_),
    c.on_read subset_rfl Setting.Fun.on_ofRow⟩, fun l => ?_⟩
  · simpa [sub (fits.tube_subset mem _ D.outer_le m)] using (e i (k, u)).2.2.1 z (o m)
  have mul (k) := isRow_mul (row k) (ord k l) (.of_forall fun _ _ _ => (h.mem ..).1)
  let w (k i v) := ∑ u, Matrix.of (fun u v => M i (k, u) (l, v)) u v • Ω.indicator (g i (k, u))
  obtain ⟨diff, val⟩ : (f l - ∑ k, w k, L.ofRow s (f l) - ∑ k, L.ofRow s (w k)) ∈ rowGraph L s :=
    (rowGraph L s).sub_mem (x := (f l, L.ofRow s (f l))) (y := (∑ k, w k, ∑ k, L.ofRow s (w k))) ⟨(r l).1, rfl⟩ (by rw [prod_mk_sum]; exact sum_mem fun k _ => ⟨mul k, rfl⟩)
  have this (k : Λ) : c.read (L.ofRow s fun i u => Ω.indicator (g i (k, u))) * block L M k l = c.read (L.ofRow s (w k)) := by
    rw [Setting.ofRow_mul (row k) (ord k l), map_smul]; rfl
  dsimp only at val; simp only [this, ← map_sum, ← map_sub, ← val]
  have eq (i u) : EqOn (f l i u - ∑ v, M i v (l, u) • g i v) ((f l - ∑ k, w k) i u) Ω := fun z m => by simp [w, m, Fintype.sum_prod_type]
  exact c.deep_core (Setting.Fun.analytic_ofRow diff (.of_forall fun i u => ((((r l).2 i u).1.sub (sum_mem (S := ofStage s Ω) fun v _ =>
    Leaf.Stage.Analytic.mul (.const (h.mem ..).1) (e ..).1)).congr (eq i u)).subset sub))
    (low_ofRow diff b <| .of_forall fun j u z m => eq j u (sub (fits.tube_subset mem _ D.inner_lt.le m)) ▸ (e j (l, u)).2.2.2 z (i m))

theorem relation (lev : L.level ≤ s.2) (i : I ⊆ S.tube x.2 (P.depth - P.loss) D.inner) {y : Λ → Bop K} (d : ∀ l, Deep t (y l))
    (z : Deep (t + P.depth) (∑ l, c.read (L.ofRow s (f l)) * y l)) (k) : Deep (t + P.depth - 5 * P.loss - Θ) (∑ l, block L M k l * (L.cut s.2 (x.1 • P.leaves.supp) * y l)) := by
  classical
  obtain ⟨q, e⟩ := h.test
  have m := measurable_supp L P x.1
  obtain ⟨p, test, same⟩ := Leaf.exists_test (fun _ => (ofStage s Ω).toSubmodule) (fun i f (u : L.Idx i) => q i (k, u) f) (isWide_below s I Θ)
    (.of_forall fun i f a => ⟨fun _ _ => by ext; simp, fun _ _ => by ext; simp, fun u => ((e ..).2 f a).imp_right fun h l => h (val_iff.2 l)⟩)
  have low : Low (∑ l, op (y l) • L.ofRow s (f l)) univ Ω t :=
    .sum fun l _ => by simpa using (low_ofRow (A := univ) (t := 0) (r l).1 0 <| .of_forall fun i u => by simpa using ((r l).2 i u).2).mul_deep (d l)
  have := c.low_sub fits mem ⟨(Setting.Fun.Analytic.sum fun l _ => (Setting.Fun.analytic_ofRow (r l).1 (.of_forall fun i u => ((r l).2 i u).1.subset sub)).smul _).near,
    low.of_le le_rfl ((P.ball_mono _ D.outer_le).trans sub), low.of_le le_rfl sub (sub_le_self _ D.rise_nonneg)⟩
  have := P.loss_pos
  have := ‹Low (_ - _) _ _ _›.add ((c.low_lift.mul_deep z).of_le (subset_univ _) (fits.tube_subset mem _ D.inner_le))
  simp only [map_sum, map_smul, op_smul_eq_mul, sub_add_cancel] at this
  rw [Deep, ← power_coe]
  refine le_of_eq_of_le (congrArg _ ?_) (Setting.Fun.IsBoundedByPow.read (r := pw (t + P.depth - 5 * P.loss - Θ)) (w := fun _ => pw Θ)
    (this.mono inter_subset_left i fun _ _ => by rw [← Leaf.pw_add, sub_add_cancel]) m h.fixes (fun _ _ _ o => by simp only [indicator, h.fixes o])
    ⟨_, Leaf.negPower_pos Θ, fun _ _ => le_rfl⟩ lev test (same.mono fun i h f _ => h.2 f))
  simp only [map_sum, map_smul, op_smul_eq_mul, Finset.mul_sum, Setting.read_ofRow test (r _).1, mul_assoc, (Setting.commute_cut _).left_comm]
  congr! 2 with l
  · exact ordOp_congr _ (same.mono fun i h => by ext u v; simp only [Matrix.of_apply, h.1 _ ((r l).2 i v).1]; exact ((e ..).1 (l, v)).symm)
  · rw [← mul_assoc, ← Setting.cut_inter m .univ, inter_univ]

end Gauges
end SteinbergForms.Filling.Chow
