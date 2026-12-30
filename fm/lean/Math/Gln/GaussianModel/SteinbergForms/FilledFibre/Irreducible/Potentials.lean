import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.BumpProduct

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open SteinbergForms.Leaf.Potential hiding coe_power₂
open Cells (apart)
open Chow (HasFlatMinorants analyticOn)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {I O : Type} {𝒰 : Ultrafilter I} {out : I → O}
  {D : Divisor (m + 1)} {W : Finset (Wall (m + 1))} {a : I → G × Pt (m + 1) → Bop K} {B : Set (Pt (m + 1))}

theorem close_box (b : Leaf.Bounded B) (k) : ∀ᶠ p in close B, (p.1 ∈ box m k → p.2 ∈ box m (k + 1)) ∧ (p.2 ∈ box m k → p.1 ∈ box m (k + 1)) := by
  have e : Slow _ fun z : Pt (m + 1) => ‖z.entry‖₊ := .of_max fun q => slow_vertical b ((Leaf.Runge.vertical_apart (.torsion _ 0) q).congr fun z _ => by
    rw [show (Leaf.Shtuka.torsion _ 0 : Pt (m + 1)).entry = 0 from funext₂ fun _ _ => zero_smul ℚ_[ℓ] _, sub_zero])
  have l : (1 / ((k + 1 : ℕ) + 1) : ℝ) < 1 / (k + 1) := by gcongr; simp
  filter_upwards [(e.map NNReal.continuous_coe).stays (sub_lt_sub_left l 1),
    ((Slow.of_max fun q => slow_vertical b (Leaf.vertical_log q)).map NNReal.continuous_coe).stays l] with p x y
  exact ⟨fun h => ⟨(x.1 h.1).le, le_of_not_ge fun l => (y.2 l).not_ge h.2⟩, fun h => ⟨(x.2 h.1).le, le_of_not_ge fun l => (y.1 l).not_ge h.2⟩⟩

theorem exists_boxCover (b : Stage.Back L) (k) : ∃ t : Set _, t.Finite ∧ (∀ T ∈ t, Chow.Plain T ∧ T ⊆ box m (k + 1) ∧ ∀ γ ∈ b.moves, ∃ V ∈ boxAtlas b k, γ • T ⊆ V) ∧
    ∀ᶠ U in fine (box m k), ∃ T ∈ t, T ∈ around U := by
  have h := bounded_box (m := m) k
  obtain ⟨t, f, a, -, c⟩ := exists_cover h ((fine_subset (U := box m (k + 1)) (close_mem.mp ((close_box h k).mono fun _ => And.left))).and
    (fine_smul (p := fun T => ∃ V ∈ boxAtlas b k, T ⊆ V) h b.isCompact
      ((Chow.exists_plain (h.compact_smul b.isCompact) 1).choose_spec.2.2.mono fun _ => .imp fun _ => .imp_right subset_of_around)))
  refine ⟨t, f, fun T m => (a T m).imp_left fun aff => ?_, (Chow.fine_around c).mono fun _ ⟨_, n, T, m, l⟩ => ⟨T, m, mem_of_superset n l⟩⟩
  obtain ⟨V, m, l⟩ := (a T m).2.2 1 b.one_mem
  have p := ((Chow.exists_plain (h.compact_smul b.isCompact) 1).choose_spec.2.1 V m).1
  rw [one_smul] at l; exact ⟨aff, fun k => (p.factor k).imp fun _ h => h.subset l, p.chart.subset l⟩

def boxCharts (b : Stage.Back L) (k : ℕ) : Set (Set (Pt (m + 1))) := {U | ∃ T ∈ (exists_boxCover b k).choose, T ∈ around U}
theorem boxCharts_mem (b : Stage.Back L) (k) : ∀ᶠ U in fine (box m k), U ∈ boxCharts b k := (exists_boxCover b k).choose_spec.2.2

def stdCharts (b : Stage.Back L) : Set (Set (Pt (m + 1))) := {U | ∀ k, ∀ z ∈ U ∩ box m k, ∃ j ≤ k + 1, U ∈ boxCharts b j}

theorem eventually_box {R c : ℝ} (l : R < 1) (p : 0 < c) : ∀ᶠ k in atTop, ∀ z : Pt (m + 1), ‖z.entry‖ ≤ R ∧ c ≤ ‖Leaf.Roots.log z.base‖ → z ∈ box m k :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (lt_min (sub_pos.2 l) p)).mono fun _ e _ h =>
    ⟨h.1.trans (le_sub_comm.1 (e.trans inf_le_left)), (e.trans inf_le_right).trans h.2⟩

theorem stdCharts_mem (b : Stage.Back L) (h : Leaf.Bounded B) : stdCharts b ∈ fine B := by
  have ⟨R, l, c, p, bd⟩ := h
  obtain ⟨n, sub⟩ := (eventually_box (m := m) l p).exists
  have H (k) : ∀ᶠ U in fine B, ∀ z ∈ U ∩ box m k, U ∈ boxCharts b (k + 1) := by
    obtain ⟨N, n, f⟩ := fine_iff.1 (boxCharts_mem b (k + 1))
    exact fine_iff.2 ⟨_, inter_mem (close_box h k) (mem_inf_of_right (mem_inf_principal.1 ((inf_comm (𝓟 _) _).ge n))),
      fun x _ U o z m => have := (o z m.1).1.2 m.2; f x this U fun y m => (o y m).2 this⟩
  filter_upwards [fine_mono (fun z m => sub z (bd z m)) (boxCharts_mem b n), (finite_lt_nat n).eventually_all.2 fun k _ => H k] with U x y k z m
  exact (lt_or_ge k n).elim (⟨_, le_rfl, y k · z m⟩) fun l => ⟨n, l.step, x⟩

open Chow in
theorem exists_between_affinoid {U V N : Set (Pt (m + 1))} (h : Leaf.Affinoid U) (l : V ⊆ U) (k : N ∈ affinoidFilter V) : ∃ Ω, (Leaf.Affinoid Ω ∧ V ⊆ Ω) ∧ Ω ⊆ U ∩ N :=
  (hasBasis_biInf_principal' (p := fun Ω => Leaf.Affinoid Ω ∧ V ⊆ Ω) (s := fun Ω => Ω)
    (fun _ a _ b => ⟨_, ⟨a.1.inter b.1, subset_inter a.2 b.2⟩, inter_subset_left, inter_subset_right⟩) ⟨U, h, l⟩).mem_iff.1 (inter_mem (mem_affinoidFilter h l le_rfl) k)

open Chow in
theorem exists_off_walls {U : Set (Pt (m + 1))} (h : Plain U) (W : Stokes.Walls m) {c} (p : 0 < c) : ∀ᶠ k : ℕ in atTop,
    ∀ᶠ z in affinoidFilter {z ∈ U | ∀ l ∈ W, c ≤ z.wall l.1 l.2}, ∀ l ∈ W, (1 / (k + 1) : ℝ≥0) ≤ z.wall l.1 l.2 := by
  simp only [W.eventually_all]; intro l x
  have b := h.affinoid.bounded
  obtain ⟨i, r, q, lo⟩ := h.factor l.1
  obtain ⟨C, o, hi⟩ := (b.gens_factor l.1 i).exists_le
  have e (z) (m : z ∈ U) := (z.leg_column (b.log_ne m) l.1 i (algebraMap _ _ ∘ l.2)).trans congr($((z.wall_eq (b.log_ne m) l.1 l.2).symm) * _)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (div_pos (half_pos (mul_pos p q)) o)] with d k
  filter_upwards [mem_affinoidFilter h.affinoid (sep_subset ..) le_rfl, (eventually_leading (V := {z ∈ U | ∀ l ∈ W, c ≤ z.wall l.1 l.2}) h.affinoid (sep_subset ..)
    (b.leading_column l.1 i (algebraMap _ _ ∘ l.2)) (half_lt_self (mul_pos p q))).2 fun z j => by simpa [e z j.1] using mul_le_mul' (j.2 l x) (lo z j.1)] with z m t
  exact k.trans ((div_le_iff₀ o).2 (t.trans (by simp [e z m]; gcongr; exact hi z m)))

namespace Levels
variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {Z : Levels C 𝒰 out} (V : ValuedPow 𝒰 1 K) [IsScaled V]

variable [(m + 1).AtLeastTwo] {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (R : Z.Orders) (centre : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o))

theorem Orders.hasLengths {v} (h : R.Frac v W D a) {q : I → _ → Bop K} {c : ℝ} (eq : ∀ i x t, (q i x).len t = (a i x).len (t + c)) :
    ∃ W, Atom.HasLengths ((R.twigs centre).filled V) (stdCharts R.back) W q := by
  classical
  obtain ⟨⟨W, psh⟩, δ, δ0, off⟩ := And.intro h.psh.exists Z.off
  refine ⟨W ∪ .image (Function.uncurry Wall.coord) .univ, fun r r1 d d0 H ε e => ?_⟩
  obtain ⟨k, inside, small⟩ := ((eventually_box (m := m) r1 δ0).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const d0)).exists
  obtain ⟨k', big, walls⟩ := ((eventually_ge_atTop (k + 2)).and ((finite_le_nat (k + 1)).eventually_all.2 fun j _ =>
    have h := (exists_boxCover R.back j).choose_spec
    h.1.eventually_all.2 fun T x => exists_off_walls (h.2.1 T x).1 (fence W) (c := 1 / ((k + 1 : ℕ) + 1)) (by positivity))).exists
  obtain ⟨_, psh⟩ := psh k' (H + |c|)
  filter_upwards [psh ε e, off, Z.fine (p := fun _ N => 1 ≤ N.depth) fun _ => (eventually_ge_atTop 1).mono fun _ h => .of_forall fun _ => .of_forall fun _ _ _ => h]
    with i ⟨size, psh⟩ off one U chart aff sub g w ⟨N, n, hw⟩ bd
  obtain rfl | ⟨z, x⟩ := U.eq_empty_or_nonempty; · exact ⟨0, ⟨_, n, .const 0⟩, by simp⟩
  replace inside (z) (x : z ∈ U) := inside z ⟨(sub z x).1, off _ (Z.disc_subset i (sub z x).2.1)⟩
  obtain ⟨j, le, T, mT, near⟩ := chart k z ⟨x, inside z x⟩
  obtain ⟨plain, inT, chart⟩ := (exists_boxCover R.back j).choose_spec.2.1 T mT
  have zone (z) (x : z ∈ U) : z ∈ (Z.plan i).zone W k := Outline.mem_zone.2 ⟨(Z.plan i).mem_set.2 ((sub z x).2.1.1.trans (Leaf.negPower_anti (by grind))),
    fun l m => small.trans ((sub z x).2.2 l (by simpa using m)), (inside z x).1⟩
  obtain ⟨T', ⟨aff', TT⟩, off⟩ := exists_between_affinoid plain.affinoid (sep_subset ..) (walls j le T mT)
  obtain ⟨f, lead, dist⟩ := Chow.leading_dist aff'.bounded (Z.plan i).area.centre
  obtain ⟨μ, μ₁, μ₂⟩ := exists_between (show (2 + ((Z.level i).depth - 1 : ℕ) : ℝ) < 2 + (Z.level i).depth by simp; omega)
  obtain ⟨Ω, ⟨affΩ, TΩ⟩, l⟩ := exists_between_affinoid aff' (sep_subset ..) ((Chow.eventually_leading (V := {z ∈ T' | z.base ∈ (Z.plan i).area.set μ}) aff' (sep_subset ..) lead
    (Leaf.powNeg_lt_powNeg_iff.2 (add_lt_add_right μ₁ (Z.plan i).area.depth))).1 fun z m => (dist z).trans_le m.2.1)
  have o : Ω ∈ around U := by
    filter_upwards [near, Chow.around_mono (fun z x => mem_sep (zone z x) (sub z x).2.1) (zone_around k one), around_base aff.bounded (sub · · |>.2.1) μ₂]
      with z a b c using TΩ ⟨TT ⟨a, b.1.1.2⟩, c⟩
  obtain ⟨ψ, p, b⟩ := psh Ω (fun γ m => (chart γ m).imp fun _ h => ⟨.inr (mem_iUnion₂.2 ⟨j, by omega, h.1⟩), (smul_set_mono fun _ m => (off (l m).1).1).trans h.2⟩) affΩ
    (fun z m => have d := (dist z).ge.trans (l m).2
      ⟨⟨⟨(Z.plan i).mem_set.2 (d.trans (Leaf.negPower_anti (by linarith [((Z.level i).depth - 1).cast_nonneg (α := ℝ)]))), (off (l m).1).2⟩,
        (inT (off (l m).1).1).1.trans (by gcongr; omega)⟩, (Z.plan i).mem_set.2 d⟩)
    (Ω ∩ (N ∩ {z | |w z| ≤ H})) inter_subset_left (w · + c)
    (.add (by simpa using hw.smul (U := Ω ∩ (N ∩ {z | |w z| ≤ H})) 1 (by simp +contextual)) (.const c)) (fun z => (abs_add_le ..).trans (add_le_add_left z.2.2.2 _)) g
  have mem := inter_mem o (inter_mem n bd)
  refine ⟨Function.extend Subtype.val ψ 0, ⟨_, mem, by simpa only [Subtype.val_injective.extend_apply] using p⟩, fun z x => ?_⟩
  have := (b ⟨z, subset_of_around mem x⟩).2 (sub z x).2.1
  rwa [← Subtype.val_injective.extend_apply ψ 0, ← eq] at this

theorem Orders.potentials : Atom.Potentials ((R.twigs centre).filled V) := by
  refine ⟨fun i => ⟨_, ((Z.plan i).frameCircle (Z.level i).depth).depth, Set.ext fun _ => (Z.plan i).mem_disc⟩, _, fun _ => stdCharts_mem R.back, ?_⟩
  rintro D _ ⟨τ, a, reg, rfl⟩ int
  let T : Z.stages.Twigs := (R.twigs centre).toTwigs
  have wt (x : I → G × Pt (m + 1)) : ((R.twigs centre).filled V).weight x D = Z.stages.weight (1, 0) x D := by
    change Finsupp.linearCombination ℝ (limOrd 𝒰 x) D = _; simp [RegularFormGerms.weight, limMetric_gauss]
  obtain ⟨_, sub, -, on⟩ := Z.stages.exists_on reg
  have deep : Deep (-Z.stages.height (1, 0) D) (Z.stages.value V (1, 0) a) := by
    obtain ⟨_, k, -, e, d⟩ := T.exists_rep V (v := (1, 0)) ⟨Z.stages.isForm V reg, int.le.mono fun x h => le_of_eq_of_le (by simp [limFun_perm]; rfl)
      (h.trans_eq (congrArg _ (wt x)))⟩ Z.stages.countable le_rfl (Stages.Twigs.off V fun i x => (on i x).mono sub)
    rwa [← Z.stages.val_eq V k e, Z.stages.val_eq V reg .rfl] at d
  obtain ⟨p, unit, s⟩ := T.exists_unit V (A := Unit) (fun _ => reg) fun _ => deep
  obtain ⟨s, frac, eq⟩ := s ()
  obtain ⟨_, -, Q⟩ := (Z.tower centre).mem_proper.1 (eq.and (T.deep_limFun V frac))
  refine ⟨τ • p, ⟨⟨τ, p, unit.1, rfl⟩, ((R.twigs centre).mem_units V unit.1).2 unit⟩, τ • s, ⟨τ, s, T.mem frac, rfl⟩, R.hasLengths V centre frac (c := 0) (by simp), fun x h k => ?_⟩
  obtain ⟨e, d⟩ := Q _ h fun l _ => k l trivial
  simp only [limFun_perm, Pi.smul_apply, ← smul_mul']
  exact ⟨congrArg _ e, (d.perm τ).trans_eq (congrArg _ ((neg_neg _).trans (wt x).symm))⟩
end Levels

variable (L) in
theorem exists_filled {𝒦 : Ultrafilter ℕ} {P : Sheets.Power K 𝒦} (two : 2 ≤ m) (dense : DenseRange L.toSL) (F : Sheets.Fibre P) :
    ∃ X : Over (L.toG.prod L.toSL).range F, X.filled.Stationary ∧ X.filled.Irreducible ∧ Atom.Potentials X.filled :=
  have := L.topGroup; have := L.locallyCompact; have := L.second; have : (m + 1).AtLeastTwo := ⟨two.step⟩
  let ⟨_, _, h⟩ := exists_common two le_rfl L.isOpen_window L.nonempty_window
  let ⟨X, _, R, _, e⟩ := h.exists_orders Classical.ofNonempty F
  ⟨⟨X, (R.twigs e).filled _⟩, (R.twigs e).stationary _, R.irreducible e _ dense, R.potentials _ e⟩

end SteinbergForms.Filling.Limit
