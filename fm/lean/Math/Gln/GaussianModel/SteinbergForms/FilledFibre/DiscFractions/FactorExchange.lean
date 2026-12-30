import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.Action

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (deg Ample)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {P : Outline} {D E : Divisor (m + 1)} {W : Finset (Wall (m + 1))}

omit [SteinbergRankThree.Datum] in
theorem len_twists_le {N : ℕ} {f : Fin N → Bop K} {x y s t : ℝ} (l : s ≤ t + x + y) :
    len (twist x (twist y (Finset.univ.sup (f · |>.lattice)))) (ball s) ≤ len (Finset.univ.sup (f · |>.lattice)) (ball t) := by
  have w : Finset.univ.sup (f · |>.lattice) ≲ ball 0 := Finset.sup_induction (p := (· ≲ ball 0)) (by within) (fun _ _ _ _ => by within) fun i _ => (f i).lattice_within
  generalize Finset.univ.sup (f · |>.lattice) = M at w
  rw [twist_twist, len_twist_left _ M (ball s), twist_ball]
  exact len_mono_right M (show (ball t : K.Mod Unit) ≤ ball _ by gcongr; linarith)

namespace DiscFractionData
variable {s : Spec m P} {b : Back L} {d : Design G} {q Q : ℕ} {T Z : Set Site} {e y : Bop K} (t : DiscFractionData b s d q Q T Z e) (M N : Probes L s d q T) {φ ψ χ : L.Fun} {θ Θ ρ : ℝ}

abbrev read (φ : L.Fun) (x : G × s.set q) : Bop K := (t.fractionData.cell x).read φ

structure Integral (φ : L.Fun) : Prop where
  «on» : φ.On T
  cut : L.left e φ = φ
  probe (j) : Deep 0 (M.read j φ)
  cell (j) : Deep 0 (t.read φ (M.pt j))

variable {t M N}

theorem off_read (o : φ.On T) (x) : (t.read φ x).On Zᶜ := t.fractionData.fractionConstruction.off (t.fractionData.on_read o .rfl x)

theorem Integral.cells (h : t.Integral M φ) (ψ) : (M.reading ψ).Cells Z (fun x => e * (t.fractionData.cell x).jets) (t.read φ) :=
  ⟨fun _ => off_read h.on _, h.cell, fun _ => t.fractionData.jets_read h.cut _⟩

theorem Integral.valid (h : t.Integral M φ) (l : (∑ j, M.block j).rank ≤ ρ) : (M.reading φ).Valid T Z ρ := M.valid h.on t.fractionData.fractionConstruction.disjoint l h.probe

variable (t M N) in
structure Swaps (Θ ρ : ℝ) (φ ψ χ : L.Fun) : Prop where
  rank : (∑ j, M.block j).rank ≤ ρ ∧ (∑ j, N.block j).rank ≤ ρ
  fst : t.Integral M φ ∧ t.Integral N φ
  snd : t.Integral M ψ ∧ t.Integral N ψ
  on_frame : χ.On T
  fills : (∑ j, N.block j).rank - (N.reading χ).jets.count s.loss ≤ s.err * ρ
  deep (j) : Deep P.slack (t.read χ (M.pt j)) ∧ Deep (-P.slack) (M.read j t.fractionData.narrow)
  flat (u y) : Deep 0 u → Deep 0 y → (N.reading φ).times (t.swap • t.read ψ ·) * u = (N.reading χ).times (t.swap • t.read t.fractionData.narrow ·) * y → ∀ x,
    Spec.Flat d x Θ (op (t.swap • ((t.fractionData.cell x).core * t.read φ x * u)) • ψ - op (t.swap • ((t.fractionData.cell x).core * t.read χ x * y)) • t.fractionData.narrow)

theorem Swaps.len_le (h : t.Swaps M N Θ ρ φ ψ χ) (p : 0 ≤ θ) (l : θ + 2 ≤ Θ) (i : Deep 0 y) : ((M.reading ψ).times (t.swap • t.read φ ·) * t.swap • y).len θ ≤
    ((N.reading φ).times (t.swap • t.read ψ ·) * y).len θ + e.rank * t.fractionData.rank * (5 * s.err * Θ * ρ) := by
  have := s.loss_le; have := s.err_le; have pe := s.err_pos; have := t.fractionData.rank_pos; have := e.rank_nonneg; have := (Bop.rank_nonneg _).trans h.rank.1
  have o {φ : L.Fun} (o : φ.On T) (x) := t.fractionData.fractionConstruction.off_copy ((t.fractionData.fractionConstruction.off ((t.fractionData.cell x).on_core.mono t.fractionData.subset.2)).mul (t.off_read o x))
  have A := t.fractionData.fractionConstruction.len_le (Θ := Θ) (q' := fun x => (t.fractionData.cell x).core * t.read φ x) (h.fst.2.valid h.rank.2) (h.snd.1.valid h.rank.1) (h.snd.2.cells φ) p
    (by linarith) pe.le (by nlinarith) ⟨_, (M.reading t.fractionData.narrow).times fun x => t.swap • ((t.fractionData.cell x).core * t.read χ x),
      ⟨t.fractionData.fractionConstruction.off (.sum fun j _ => N.on_read j h.on_frame), N.sum_mul χ, h.fills⟩, M.times_eq (o h.on_frame) _ ▸ .sum fun j _ =>
      (M.blocks.proj j).deep.mul ((((t.fractionData.cell _).proj_core.deep.mul (h.deep j).1 le_rfl).perm _).mul (h.deep j).2 le_rfl), fun u w a b c => by
        rw [M.times_eq (o h.on_frame), M.times_eq (o h.fst.1.on), Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact .sum fun j _ => ((M.blocks.proj j).deep.mul (θ := Θ) (M.deep j (h.flat u w a b c _))).of_eq (by
          simp only [_root_.map_sub, _root_.map_smul, op_smul_eq_mul, smul_mul' _ _ u, smul_mul' _ _ w, mul_sub,
            ((M.on_read j h.snd.1.on).commute (o h.fst.1.on _) disjoint_compl_right).left_comm,
            ((M.on_read j t.fractionData.on_narrow).commute (o h.on_frame _) disjoint_compl_right).left_comm]
          simp only [mul_assoc])⟩
    (fun j => (t.fractionData.cell _).proj_core.deep.mul (h.fst.1.cell j)) i
  have k (j) := (t.fractionData.fractionConstruction.off_copy (t.off_read h.fst.1.on (M.pt j))).sub (o h.fst.1.on (M.pt j))
  have D := ((M.blocks.deep fun j => ((h.fst.1.cell j).perm t.swap).sub (((t.fractionData.cell (M.pt j)).proj_core.deep.mul (θ := 0) (h.fst.1.cell j)).perm t.swap)).mul (θ := 0)
    (h.snd.1.valid h.rank.1).int |>.mul (θ := 0) (i.perm t.swap)).len_le p
  grw [sub_zero, Bop.count_le_rank, Bop.rank_mul_le_left, Bop.rank_mul_le_left, M.blocks.rank_le k fun j => le_trans (by
    rw [← smul_sub, Bop.rank_perm, read, ← t.fractionData.jets_read h.fst.1.cut, ← mul_assoc, ← sub_mul]; exact Bop.rank_mul_le_left ..) (t.fractionData.rank_margin (M.pt j)), h.rank.1] at D
  have B := Bop.len_le_add θ ((M.reading ψ).times (t.swap • t.read φ ·) * t.swap • y)
    ((M.reading ψ).times (fun x => t.swap • ((t.fractionData.cell x).core * t.read φ x)) * t.swap • y)
  rw [← sub_mul, ← sub_mul, mix_sub] at B
  linarith [mul_le_mul_of_nonneg_right (show θ ≤ Θ by linarith) (show 0 ≤ ρ * (s.err * (e.rank * t.fractionData.rank)) by positivity)]

theorem Swaps.le_total (h : t.Swaps M N Θ ρ (op (power K P.slack).1 • t.fractionData.narrow) ψ χ) (p : 0 ≤ θ) (l : θ + 3 ≤ Θ) (o : y.On Zᶜ) (i : Deep 0 y) :
    e.rank * t.fractionData.rank * ((M.reading ψ).jets * y).len θ ≤ (N.reading 0).total θ (t.read ψ · * y) + e.rank * t.fractionData.rank * (8 * s.err * Θ * ρ) := by
  have := s.loss_le; have := s.err_le; have := s.le_loss; have ps := P.slack_pos; have pe := s.err_pos; have := (Bop.rank_nonneg _).trans h.rank.1
  have := t.fractionData.rank_pos; have := e.rank_nonneg
  let κ := t.fractionData.fractionConstruction
  have A := κ.plain.le_len_times (Θ := Θ) κ.rank_le (κ.disjoint.mono_right κ.subset) (κ.valid (h.snd.1.valid h.rank.1)) p (by linarith) pe.le (by nlinarith)
    (o.mono (compl_subset_compl.2 κ.subset)) i
  have B := h.len_le (θ := θ + P.slack) (by linarith) (by linarith) (i.perm t.swap)
  have C := N.blocks.len_le (fun j => κ.off_copy ((t.off_read h.snd.1.on (N.pt j)).mul o)) (h.fst.2.valid h.rank.2).int (θ + P.slack)
  rw [κ.copy_copy, BlockJetReading.times.eq_1 (N.reading _), ((Bop.On.sum fun j _ => N.on_read j h.fst.1.on).commute (κ.off_copy o) disjoint_compl_right).right_comm,
    mix_mul _ _ (t.swap • y), show (M.reading ψ).times (t.swap • t.read (op (power K P.slack).1 • t.fractionData.narrow) ·) * y =
      (M.reading ψ).times (t.swap • t.read t.fractionData.narrow ·) * y * (power K P.slack).1 by
        simp only [BlockJetReading.times, read, _root_.map_smul, op_smul_eq_mul, smul_mul', (Bop.on_power ∅ _).fixed (K := K) (g := t.swap) nofun, ← mix_mul, mul_assoc,
          ((Bop.on_power ∅ _).central (K := K) _).eq], len_mul_power, add_sub_cancel_right] at B
  simp only [← smul_mul', Bop.len_perm] at B C; rw [κ.rank_unit] at A
  have D := N.blocks.total_le (θ := θ) (q := fun j => t.read ψ (N.pt j) * y * (power K (-P.slack)).1) (z := fun j => t.read ψ (N.pt j) * y) (x := 1) (y := 1)
    (ε := s.err * Θ * (e.rank * t.fractionData.rank)) h.rank.2 (fun j => by
      grw [one_mul, one_mul, len_mul_power, sub_neg_eq_add, len_add_depth (((h.snd.2.cells 0).mul_right o i).rank_le (fun _ => κ.rank_jets _) j) _ ps.le]
      gcongr; nlinarith) (by have : 0 ≤ Θ := (by linarith); positivity)
  simp only [BlockJetReading.total, total, len_mul_power, sub_neg_eq_add] at D ⊢; linarith

end DiscFractionData

namespace Spec
variable (s : Spec m P) (b : Back L) (v : Norm m)

theorem eventually_integral (w : E.support ⊆ s.walls) : ∀ᶠ d in s.designs G, ∀ᶠ Q in atTop, ∀ {q T Z e} (t : DiscFractionData b s d q Q T Z e) (M : Probes L s d q T) {φ h},
    P.Sharp v q Q s.walls E 0 e φ → φ.On T → (∀ j, P.weight v (M.pt j).2 E + P.slack ≤ h) → t.Integral M (op (power K h).1 • φ) := by
  obtain ⟨Q₀, H⟩ := s.eventually_low b v w
  filter_upwards [s.of_shape (.of_forall fun _ => H), s.eventually_read b v w] with d H k
  filter_upwards [k, eventually_ge_atTop Q₀] with Q k l q T Z e t M φ h n o i
  replace n := n.smul (θ := h) (.power h)
  exact ⟨o.smul (Bop.on_power ..), n.cut, fun j => M.deep j ((H Q l n.le _ (M.pt j).2.2 1 b.one_mem).of_le (subset_univ _) (by simp) (by linarith [i j])),
    fun j => (k t n.le _).mono (by linarith [i j])⟩

theorem eventually_narrow : ∀ᶠ d in s.designs G, ∀ᶠ Q in atTop, ∀ {q T Z e} (t : DiscFractionData b s d q Q T Z e) (M : Probes L s d q T) j, Deep (-P.slack) (M.read j t.fractionData.narrow) := by
  obtain ⟨Q₀, h⟩ := P.exists_larger b.isCompact s.walls s.size
  obtain ⟨H, k⟩ := (Outline.eventually_le (P.slow_ordAt (hasPoles_std (W := s.walls) 1) Q₀)).exists
  filter_upwards [s.of_shape (.of_forall fun _ => h), s.of_width (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (((continuous_mul_const H).tendsto' 0 0 (zero_mul H)).eventually_le_const P.slack_pos)))] with d h ⟨p, w⟩
  refine (eventually_ge_atTop Q₀).mono fun Q l q T Z e t M j => M.deep j ?_
  replace h := h q _ (M.pt j).2.2.1 (M.pt j).2.2.2 1 b.one_mem; rw [one_smul] at h
  refine t.narrow.le.mono (subset_univ _) (fun z i => P.zone_mono l (h z i.1)) fun z i => Leaf.negPower_anti ?_
  rw [P.rise_eq i.2, show ordAt z (.std _ fun _ => d.width) = d.width * ordAt z (.std _ 1) by simp [ordAt, Divisor.std_apply, mul_add]]
  linarith [mul_le_mul_of_nonneg_left (le_of_abs_le (k z (h z i.1))) (mem_Ioi.1 p).le]

theorem _root_.SteinbergForms.Filling.Limit.Rig.fills {v V} {X : L.Listing v V} {T e} (R : Rig P X T e E) {φ} {h ρ : ℝ} (l : (∑ j, R.block j).rank ≤ ρ)
    (k : (∑ j, R.block j).rank - (R.read φ).count (P.slack - h) ≤ (4 * m + 3) * P.slack * (∑ j, R.block j).rank) {r} (o : r ≤ h + 3 * P.slack := by linarith) :
    (∑ j, R.block j).rank - (∑ j, (R.jets j).read (op (power K r).1 • φ)).count s.loss ≤ s.err * ρ := by
  have := (∑ j, R.block j).rank_nonneg; have := s.err_pos
  grw [← l, ← s.le_err, ← k, ← LinearMap.sum_apply, _root_.map_smul, op_smul_eq_mul, count_mul_power]
  exact sub_le_sub_left (Bop.count_mono _ (by linarith [s.le_loss])) _

end Spec
end SteinbergForms.Filling.Limit
