import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.JetsAtLongPoints.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.JetsAtLongPoints.AffineChange
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.UniformRows
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Circles

noncomputable section
namespace RankTwoForms.Integers.Dense.Windows
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Finset Orbits
open Far (rank)
open GaussianFoundations.Motives (Qbar)

theorem small_of_leaves {f : G → ℝ} {δ C} (c : Continuous f) (i : ∀ g, f g ∈ Set.Icc 0 C) (h : ∀ g, ∫ θ in Adele.cell 1, f (g * Lattices.slide (0 + θ)) ≤ δ) : Small δ f :=
  have b : Bdd f := ⟨C, fun g => (abs_of_nonneg (i g).1).trans_le (i g).2⟩
  ⟨c.measurable, b, fun g => (i g).1, .of_forall fun R => Rows.integral_le_of_leaves R c.measurable b
    ((MeasureTheory.integral_nonneg fun _ => (i _).1).trans (h 1)) (by simpa using h)⟩

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {P : F.Chart} {B : Bounds} {α : Type}
  {σ δ M r : ℝ} {A : F.Pt → F.K.Sub Unit} {T : F.K.Sub (Unit ⊕ Unit)}

theorem sum_le_torsion {x : Orbits.Row α P.low} {w D A} (h : P.Collision w D A x) (p : 0 ≤ σ) : ∑ k ∈ D.support, D k * (1 - σ - rk (A k))⁺ ≤ x.torsion A D σ := by
  classical
  let E := D.filter fun k => 0 ≤ 1 - σ - rk (A k)
  obtain ⟨z, l⟩ : 0 ≤ E ∧ E ≤ D := forall_and.1 fun k => by have : 0 ≤ D k := h.nonneg k; simp only [E, Finsupp.filter_apply]; split <;> simpa
  grw [← x.torsion_mono h.on z p l, ← sub_le_iff_le_add'.2 (x.count_le p (mass_nonneg z)), x.count_of_mass_le h.on z le_rfl, mass, mul_sum, ← sum_sub_distrib,
    Finsupp.support_filter, sum_filter]
  refine sum_le_sum fun k _ => ?_
  simp only [E, Finsupp.filter_apply, posPart_eq_ite]; split <;> linarith

theorem continuous_window (h : P.System A B) (x : Orbits.Row ℕ P.low) {D} (z : 0 ≤ D) (a) (m : ℕ) :
    Continuous fun g => x.window (Fin m) (fun k => A (F.fixed g k)) D a m := by
  refine (Lin.Map.continuous_preimage _).comp (.sup (continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun η p => ?_) continuous_const)
  obtain ⟨ω, p, l⟩ := exists_pos_mul_lt p (mass D)
  filter_upwards [(continuous_mul_const g⁻¹).tendsto' g 1 (by simp) (B.moves_mem p)] with g' i
  have e (g g') := x.excess_relations_le (fun k => h.off (F.fixed g k)) z (fun k => h.off (F.fixed g' k)) (le_card_ceil _)
  refine ((Spec.dist_le ..).trans ((add_le_add (e g' g) (e g g')).trans ?_)).trans_lt l
  rw [← sum_add_distrib, mass, sum_mul]
  exact sum_le_sum fun k _ => (mul_add ..).symm.trans_le (mul_le_mul_of_nonneg_left (show dist (A _) (A _) ≤ ω by simpa using h.near g _ p i) (z k))

variable (h : P.System A B) (const : ∀ z, rk (A z) = r) (o : On P.low.sitesᶜ T)
include h const o

theorem exists_error (z : 0 ≤ M) (α) : ∃ e, Small (4 * (B.b + 1)) e ∧ ∀ g (x : Orbits.Row α P.low) w D, P.Collision w D (fun k => T.relImage (A (F.dir g (w k)))) x →
    Thin (B.piece.order M 1) D → mass D ≤ M → x.error (fun k => T.relImage (A (F.dir g (w k)))) D (rank (fun z => T.relImage (A z)) g) ≤ e g := by
  obtain ⟨U, V, s, u, v, sum⟩ := Far.exists_other_pieces o
  obtain ⟨k, u, v⟩ := And.intro (h.relImage o) (And.intro (h.relImage u) (h.relImage v))
  have small {A} (h : P.System A B.piece) : Small (B.b + 1) (P.torsion α (B.piece.order M 1) M A) := small_of_leaves (Far.Chart.continuous_torsion h z)
    (fun _ => ⟨Far.Chart.torsion_nonneg h, Far.Chart.torsion_le h z⟩) (Far.Chart.integral_torsion h z one_pos · 0)
  refine ⟨_, ((small k).add (((small k).add (small u)).add (small v))).mono (by linarith), fun g x w D c t m => add_le_add (Far.Chart.le_torsion k c t m) ?_⟩
  have c' {A} (h : P.System A B.piece) : P.Collision w D (fun k => A (F.dir g (w k))) x := ⟨c.int, c.pt, fun _ => h.off _, c.nonneg⟩
  have le {A} (h : P.System A B.piece) := (sum_le_torsion (c' h) (Far.Chart.rank_nonneg h g)).trans (Far.Chart.le_torsion h (c' h) t m)
  have lim := ((Far.Chart.system_rk k g).add (Far.Chart.system_rk u g)).add (Far.Chart.system_rk v g)
  simp only [sum, const, tendsto_const_nhds_iff] at lim
  refine le_trans ?_ (add_le_add_three (le k) (le u) (le v))
  simp only [← mul_add, ← sum_add_distrib]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (t k).1
  have a (a b c : ℝ) (e : a + b + c = 0) : |a| ≤ a⁺ + b⁺ + c⁺ := abs_le.2 <| by
    constructor <;> linarith only [e, le_posPart a, le_posPart b, le_posPart c, posPart_nonneg a, posPart_nonneg b, posPart_nonneg c]
  rw [dist_comm]; exact a _ _ _ (by linarith only [lim, sum (A (F.dir g (w k))), const (F.dir g (w k))])

theorem exists_dist_window (m : ℕ) (p : 0 < δ) : ∃ s > 0, ∀ M : ℝ, ∀ᶠ ε in 𝓝[>] 0, ∃ N : ℕ, ∀ α, ∃ e, Small δ e ∧ ∀ g (x : Orbits.Row α P.low) w D (f : Fin N ↪ α) a,
    P.Collision w D (fun k => T.relImage (A (F.dir g (w k)))) x → (∀ k, w (f k) = fun i => k.1 * intEmb (F.p i).gen) → Thin ε D → mass D ≤ M → s ≤ a → a + s ≤ mass D →
      dist (x.window (Fin m) (fun k => T.relImage (A (F.dir g (w k)))) D a m) (P.jets (fun z => T.relImage (A z)) m g) ≤ e g := by
  obtain ⟨s, pos, l, big⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop (m : ℝ)).and
    (((tendsto_id.const_div_atTop (m : ℝ)).mul_const (24 * B.b + 32)).eventually_le_const (u := δ) (by simpa)))).exists
  refine ⟨s, pos, fun M => ?_⟩
  filter_upwards [(h.circles P.points_pt const o).uniform (s + s), Ioo_mem_nhdsGT (half_pos (B.piece.order_pos (|M| + (s + s)) one_pos))] with ε near ⟨z, thin⟩
  obtain ⟨N, many⟩ := exists_nat_gt ((s + s) / ε)
  obtain ⟨E, t, total⟩ : ∃ E : Fin N →₀ ℝ, Thin ε E ∧ mass E = s + s := by
    have : (0 : ℝ) < N := lt_trans (by positivity) many
    refine ⟨Finsupp.equivFunOnFinite.symm fun _ => (s + s) / N, fun _ => ⟨div_nonneg (by positivity) this.le, (div_le_comm₀ z this).1 many.le⟩, ?_⟩
    simp [mass_eq_sum (subset_univ _), mul_div_cancel₀ _ this.ne']
  have t' := thin_embDomain Fin.valEmbedding t z.le
  have small := small_of_leaves ((continuous_window (h.relImage o) P.points t'.nonneg s m).dist (Far.Chart.continuous_jets (h.relImage o) m))
    (fun _ => ⟨dist_nonneg, dist_le_card ..⟩)
    (near _ t' (by rw [mass_embDomain, total]) m.cast_nonneg (by simp) pos l le_rfl (by rw [mass_embDomain, total]) · 0)
  refine ⟨N, fun α => ?_⟩
  obtain ⟨e, small', error⟩ := exists_error h const o (M := |M| + (s + s)) (by positivity) α
  refine ⟨_, (((small'.const_mul (c := m / s) (by positivity)).const_mul zero_le_four).add small).mono (by dsimp at big; linarith only [big]),
    fun g x w D f a c fixed u v i j => (dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)⟩
  have t' := thin_embDomain f t z.le
  rw [← mass_embDomain f] at total
  grw [← error g x w _ ⟨c.int, c.pt, c.on, (u.add t').nonneg⟩ ((u.add t').mono (by linarith only [thin])) (by grw [mass_add, total, v, ← le_abs_self]),
    ← x.dist_window_le (κ := Fin m) c.on c.nonneg (Far.Chart.rank_nonneg (h.relImage o) g) m.cast_nonneg (by simp) pos l t'.nonneg i j le_rfl total.ge]
  exact (congrArg _ (window_embDomain _ _ (fun k => funext fun i => by rw [c.pt, fixed, P.points_pt, inv_mul_eq_div]; rfl) fun k => by rw [fixed]; rfl)).le

end RankTwoForms.Integers.Dense.Windows
