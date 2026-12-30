import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Paths
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.RapidlyThinningCells
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Cover Lifting _root_.SteinbergForms.Cycle MeasureTheory
open Filling.Divisor (hodge poles)
variable {G : DimGroup} {Ω N : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {V : Variety Ω G P} {F : V.Ground} {S U W R : Set Site} {β : ℕ → Cell G}
set_option linter.unusedSectionVars false

def Line.scale (ℓ : Line F W) (β : ℕ → Cell G) (L : ℕ) : ℝ := (β 0).area * ∏ t ∈ Finset.range (L + 1), (ℓ.T t).unit * (β (t + 1)).area

variable (V) in
theorem eventually_thin_cell_and_star : ∀ᶠ α : Cell G in G.thin, Cyc.FitsUnitWidthFrames V α ∧ Cyc.FitsUnitWidthFrames V α.star := by
  have := V.bound_pos
  refine Cell.eventually_thin.2 ⟨_, inter_mem V.nhd_mem (inv_mem_nhds_one _ V.nhd_mem), 1 / (2 * V.bound), by positivity, fun α _ sub le => ?_⟩
  replace le (a) := (le_div_iff₀' (by positivity)).1 (le a)
  exact ⟨⟨fun _ m => (sub m).1, le⟩, fun _ m => by simpa using (sub (α.supp_star_eq.le m)).2, α.peak_star ▸ le⟩

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {Y : Fibre n K} {Z : Y.Pt → Bool} {D E : Filling.Divisor n}
  {μ : Mapping G Y} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {L : ℕ} {y : Cyc N F} {X : ℕ → K.Sub Unit} {e : G → ℝ} {w big : ℝ}

namespace Mapping.Over
variable (o : μ.Over F) (A : Acting S q Y Z) (ℓ : Line F W) (room : Room S U W Y) (three : 2 < n) (long : max n (2 * G.m) < L)

variable (𝒰) in
def Numbers (y : Cyc N F) (X : ℕ → K.Sub Unit) (E : Filling.Divisor n) (f : G → ℝ) : Prop := ∀ g, ∃ x,
  HasNumber 𝒰 (fun _ => Y) (fun _ => Z) q (total fun i => μ.covering.parts (o.frame y.frame) (y.cell.about g) (X i)) E x ∧
    y.frame.unit * f g = Y.unit * x - (1 - rk y.frame.space) * (A.gauge.frames E).number A.cut.number

variable (late : Late μ.var.toGround w 𝒰 (o.frame y.frame) y.cell X) (valid : ∀ i, (y.at' (X i)).Valid R) (count : R.Countable) (off : Disjoint (U ∪ W) R)

include room three late valid off in
theorem exists_numbers (big : n ^ 3 • μ.orders w ≤ Divisor.deg E) : ∃ f, o.Numbers 𝒰 A y X E f := by
  have d : Disjoint Y.sites R := by have := room.sub; grind
  choose x _ h using fun g => (late.split_about (fun _ => μ.covering) three μ.pos (fun _ => μ.stretch) tendsto_id
    (fun i => ⟨d.symm.mono_left ((o.sites_eq y.mem).trans_subset (valid 0).sites), On.compl (valid i).on d⟩) fun _ => g).exists_number (fun _ => A.hasCut) big
  exact ⟨_, fun g => ⟨_, h g, mul_div_cancel₀ _ y.frame.unit_pos.ne'⟩⟩

include late valid count off

theorem tendsto_meets {M : Frame Ω G P} (wide : μ.Wide D) (far : Cyc.Wide F M (max 1 ‖y.frame.width‖) (U ∪ W ∪ R))
    (eq : Divisor.deg E = Divisor.deg D + μ.Φ (M.width + (L + 1) • ℓ.ω)) (big : n ^ 3 • μ.orders w ≤ Divisor.deg E) {f} (has : o.Numbers 𝒰 A y X E f) {x : (ℕ → Cell G) → G → ℝ}
    (h : ∀ᶠ β in nested G.thin, ∃ slim, ∀ g, (o.path (β := β) A ℓ room three wide long slim).Meets 𝒰 y X (alone M) g (x β g)) :
    ∃ b, ∀ᶠ β in nested (nested G.thin), ∀ g, (∀ m ≥ Scheme.Cut.bound n q, |x (β m) g / ℓ.scale (β m) L| ≤ b) ∧ Tendsto (fun m => x (β m) g / ℓ.scale (β m) L) atTop (𝓝 (f g)) := by
  have inside (r) : (o.row ℓ room.inside).U r ⊆ W := Set.iUnion₂_subset fun t _ => ℓ.sub t
  have one : 1 ≤ M.width := fun k => le_of_max_le_left (far.le k)
  have d := far.off; have sub := room.sub
  simp only [Set.disjoint_union_left] at d off
  let ρ := ((o.row ℓ room.inside).cons (o.mem far.mem) M.countable (o.sites_eq far.mem).le (by grind) fun r => d.1.2.symm.mono_right (inside r)).cons (o.mem y.mem) count
    ((o.sites_eq y.mem).trans_subset (valid 0).sites) (by grind) fun r => r.casesOn d.2 fun r => d.2.union_right (off.2.symm.mono_right (inside r))
  have on (i) : On (ρ.U 0) (X i) := (valid i).on
  have le : y.frame.width ≤ M.width := fun k => ((le_abs_self _).trans (norm_le_pi_norm y.frame.width k)).trans (le_of_max_le_right (far.le k))
  have fits := (valid 0).fits.of_width_le (F.subset far.mem) le
  have fits' := o.fits far.mem fits
  obtain ⟨E', sum, same⟩ : ∃ E', E' = D + poles n (μ.Φ (M.width + (L + 1) • ℓ.ω)) ∧ Divisor.deg E = Divisor.deg E' := ⟨_, rfl, by simp [eq]⟩
  have more : Divisor.deg D + μ.Φ M.width ≤ Divisor.deg E' := by simpa [← same, eq] using μ.nonneg (nsmul_nonneg (fun a => zero_le_one.trans (ℓ.bounds a).1) (L + 1))
  obtain ⟨b, lim⟩ := ρ.fast_limit (𝒢 := A.gauge) (D := D) (E := E') late on three A.countable A.cut.isLong_number (L + 1)
    (by rw [sum, Finset.sum_range_succ', add_comm M.width]; simp [ρ, o.width, ℓ.mem, far.mem, ℓ.width])
    ⟨⟨fun k => (add_pos_of_pos_of_nonneg (wide.ample k) (μ.nonneg M.width_pos.le k)).trans_le (more k), fits'.small, fits'.wide.trans ((o.width far.mem).trans_le
      ((μ.width_eq _).ge.trans (μ.width_mono ((le_add_of_nonneg_left (wide.ample · |>.le)).trans more))))⟩, o.fits y.mem (valid 0).fits, fits'⟩ wide.le (same ▸ big)
  have unit {T} (m : T ∈ F.frames) : (o.frame T).unit = T.unit := by simpa using o.unit_eq m
  have area (β L) : ρ.area β (L + 1 + 1) = M.unit * ℓ.scale β L := by
    induction L with
    | zero => simp [Row.area, Line.scale, ρ, unit, far.mem, ℓ.mem, mul_assoc]
    | succ L h => rw [Row.area, h, Line.scale, Line.scale, Finset.prod_range_succ _ (L + 1), ← unit (ℓ.mem (L + 1))]; simp only [mul_assoc]; rfl
  have space (L) : (o.row ℓ room.inside).chain.source L ⊓ (o.emb (alone M).space ⊓ o.emb y.frame.space) = ρ.space (L + 1) := by
    induction L with
    | zero => simp [Chain.source, o.map_space, far.mem, y.mem, inf_comm, ρ]
    | succ L h => rw [Chain.source, inf_right_comm, h]; rfl
  have rel {β} (slim : ∀ t, Cyc.FitsUnitWidthFrames V (β t)) (i g) : ρ.space (L + 2) ⊓ ((y.at' (X i)).term o.emb).null o.emb (M.translate g⁻¹) ⊔
      Field.diagonals o.emb (ρ.space (L + 2)) (Cycle.links (ℓ.stop β L) (ℓ.path β L) (alone M) 1) = (ρ.links (cells (y.cell.about g) β) (on i)).rel (L + 2) := by
    have last (L) : (ℓ.path β L).getLastD (ℓ.stop β L) = ℓ.stop β 0 := by induction L <;> simp only [Line.path, List.getLastD_cons, List.getLastD_nil, *]
    have first : ((y.at' (X i)).term o.emb).null o.emb (M.translate g⁻¹) = (ρ.links (cells (y.cell.about g) β) (on i)).rel 1 := by
      have m := F.translate_mem far.mem g⁻¹
      have := o.map_D m y.mem (d.2.symm.mono_right (valid 0).sites) (fits.translate _) (valid 0).fits
      rw [Cyc.Term.null]; erw [this]
      simp [Cyc.term, Cyc.Term.top, Chain.Links.rel, Chain.source, ρ, cells, o.map_space y.mem, o.map_space far.mem, o.frame_translate far.mem, Frame.D_translate_left]
    rw [ρ.rel_eq _ (L + 1), first, Finset.range_add_one', Finset.sup_insert, Finset.sup_map, Cycle.links, last]
    erw [← o.map_edges ℓ slim, ← show _ = (ρ.links (cells (y.cell.about g) β) (on i)).Δ (0 + 1) from o.emb_relations_alone (ℓ.mem 0) far.mem (ℓ.one_le 0) one (d.1.2.mono_left (ℓ.sub 0)) (slim 0)]
    simp [Field.diagonals]; rfl
  have p := y.frame.unit_pos
  refine ⟨b / y.frame.unit, ?_⟩
  filter_upwards [lim, nested_forall fun _ => h] with β lim h g
  obtain ⟨bound, lim⟩ := lim g (fun m => M.unit * (y.frame.unit * x (β m) g)) fun m => by
    obtain ⟨slim, h⟩ := h m
    obtain ⟨a, b, ha, hb, sum⟩ := h g
    erw [(o.map_spaces ℓ room.inside (L + 1)).2, space] at ha hb
    obtain ⟨s, reg, lim⟩ : (A.frames wide.ample).Tends 𝒰 (fun _ : ℕ => top Y D (ρ.space (L + 2))) a := by
      convert ha; exact funext fun a => by simp [Field.Frames.mix, A.frame_eq]
    obtain ⟨t, reg', lim'⟩ : (A.frames wide.ample).Tends 𝒰 (fun i => ρ.pathRelations (cells (y.cell.about g) (β m)) (on i) D (L + 2)) b := by
      convert hb with i; exact funext fun a => (congrArg₂ (· ⊓ Lin.Sub.pow _ · ⊔ _) (A.frame_eq wide.ample a) (rel (slim · |>.1) i g)).symm
    exact ⟨s 0, t, fun W => ⟨tendsto_const_nhds_iff.1 (reg W), reg' W⟩, (show M.unit * _ = a - b by simpa [Tuple.unit] using sum) ▸ lim.sub lim'⟩
  obtain ⟨z, has, e⟩ := has g
  specialize lim _ (ρ.loses_congr on A.countable A.cut.isLong_number same (ρ.loses_zero late on three A.countable A.cut.isLong_number A.hasCut big has))
  rw [show rk (ρ.T 0).space = rk y.frame.space from (congrArg rk (o.map_space y.mem)).symm.trans (o.emb.rk_eq (F.const_space y.mem)), ← e] at lim
  simp only [area, mul_div_mul_left _ _ M.unit_pos.ne', mul_div_assoc y.frame.unit, abs_mul, abs_of_pos p, ← le_div_iff₀' p] at bound lim
  exact ⟨bound, by simpa [p.ne'] using lim.const_mul y.frame.unit⁻¹⟩

theorem tendsto_one {D : Bool → Filling.Divisor n} (wide : ∀ c, μ.Wide (D c)) {τ : Width} (far : ∀ k, max 1 (max big ‖y.frame.width‖) ≤ τ k)
    (step : Divisor.deg (D true) = Divisor.deg (D false) + μ.Φ τ) (eq : Divisor.deg E = Divisor.deg (D true) + μ.Φ ((L + 1) • ℓ.ω))
    (large : n ^ 3 • μ.orders w ≤ Divisor.deg E) {f} (has : o.Numbers 𝒰 A y X E f) (int : Integrable e) {z : Bool → _ → ℝ}
    (h : ∀ c, ∀ᶠ β in nested G.thin, ∀ slim, (o.path (β := β) A ℓ room three (wide c) long slim).One 𝒰 e big y X (z c β)) :
    Tendsto (fun β => z true β / ℓ.scale β L) (nested G.thin) (𝓝 (∫ g, e g * f g)) := by
  set t := max 1 (max big ‖y.frame.width‖)
  have pos : 0 < t := by positivity
  have slim := nested_forall fun _ => eventually_thin_cell_and_star V
  have poly (c) : ∀ᶠ β in nested G.thin, ∃ p : G → MvPolynomial (Unit × Fin 2) ℝ, ∃ slim,
      (∀ M g, Cyc.Wide F (M.frame ()) (max 1 (max big ‖y.frame.width‖)) (U ∪ sitesOf (ℓ.path β (L + 1)) ∪ R) →
        (o.path (β := β) A ℓ room three (wide c) long slim).Meets 𝒰 y X M g ((p g).eval ((M.frame ()).width ·.2))) ∧
      (∀ g k, (p g).degreeOf k ≤ G.m) ∧ Integrable (fun g => e g * (p g).eval 0) ∧ z c β = ∫ g, e g * (p g).eval 0 :=
    ((h c).and slim).mono fun β k => ((k.1 k.2).off valid count).imp fun _ h => ⟨k.2, h⟩
  choose p hp using fun c => (poly c).choice
  obtain ⟨k, a, sum⟩ := exists_weights (Unit × Fin 2) G.m t
  choose f' has' using fun j : Fin k => o.exists_numbers A room three late valid off (E := E + poles n (μ.Φ ((t + j) • 1)))
    (large.trans (by simpa [-map_smul] using μ.nonneg (smul_nonneg (by positivity : 0 ≤ t + j) zero_le_one)))
  have key (c) {x s : Width} {f} (le : ∀ k, t ≤ x k) (nn : 0 ≤ s) (e : x = cond c 0 τ + s) (has : o.Numbers 𝒰 A y X (E + poles n (μ.Φ s)) f) : ∃ b, ∀ᶠ β in nested (nested G.thin), ∀ g,
      (∀ m ≥ Scheme.Cut.bound n q, |(p c (β m) g).eval (x ·.2) / ℓ.scale (β m) L| ≤ b) ∧ Tendsto (fun m => (p c (β m) g).eval (x ·.2) / ℓ.scale (β m) L) atTop (𝓝 (f g)) := by
    obtain ⟨M, m, width, d⟩ := F.exists_tuple (w := fun _ : Unit => x) ((room.countable.union room.countable').union count) fun _ k => pos.trans_le (le k)
    replace d := d.mono_right (M.subset_sites ())
    obtain rfl := width ()
    have far : Cyc.Wide F (M.frame ()) (max 1 ‖y.frame.width‖) (U ∪ W ∪ R) := ⟨m (), fun k => (max_le_max le_rfl (le_max_right ..)).trans (le k), d⟩
    have sum : Divisor.deg (E + poles n (μ.Φ s)) = Divisor.deg (D c) + μ.Φ ((M.frame ()).width + (L + 1) • ℓ.ω) := by
      rw [e, map_add, Divisor.deg_poles, eq, μ.Φ.map_add, μ.Φ.map_add]
      cases c <;> simp only [step, Bool.cond_true, Bool.cond_false, μ.Φ.map_zero] <;> abel
    have h := o.tendsto_meets A ℓ room three long late valid count off (x := fun β g => (p c β g).eval ((M.frame ()).width ·.2)) (wide c) far sum
      (large.trans (by rw [map_add, Divisor.deg_poles]; exact le_add_of_nonneg_right (μ.nonneg nn))) has <| (hp c).mono fun β ⟨slim, h, _⟩ =>
        ⟨slim, fun g => by
          have := h (alone (M.frame ())) g ⟨m (), le, d.mono_left (Set.union_subset_union_left _ (Set.union_subset_union_right _ (ℓ.sites_path β (L + 1))))⟩
          dsimp only [alone] at this ⊢
          with_reducible exact this⟩
    exact h
  have nn (j : Fin k) : (0 : Width) ≤ (t + j) • 1 := smul_nonneg (by positivity) zero_le_one
  obtain ⟨_, first⟩ := key false far le_rfl (add_zero _).symm (f := f) (by simpa using has)
  choose _ next using fun j : Fin k => key false (x := fun k => τ k + (t + j)) (fun k => le_add_of_le_of_nonneg (far k) (by positivity)) (nn j) (by ext; simp) (has' j)
  choose b lim using fun j : Fin k => key true (x := fun _ => t + j) (fun _ => le_add_of_nonneg_right j.1.cast_nonneg) (nn j) (by ext; simp) (has' j)
  refine tendsto_of_nested ?_
  filter_upwards [first, eventually_all.2 next, eventually_all.2 lim, nested_forall fun _ => eventually_all.2 hp] with β first next lim h
  choose _ _ deg meas eq using h
  have poly (c m g x) : (p c (β m) g).eval x / ℓ.scale (β m) L = ∑ j, a j * ((p c (β m) g).eval (fun s => x s + (t + j)) / ℓ.scale (β m) L) := by
    simp only [← sum _ (deg m c g) x, Finset.sum_div, mul_div_assoc]
  simp only [eq, ← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence (fun g => |e g| * ∑ j, |a j| * b j) (.of_forall fun m => ((meas m true).div_const _).1)
    ((eventually_ge_atTop (Scheme.Cut.bound n q)).mono fun m le => .of_forall fun g => ?_) (int.abs.mul_const _) (.of_forall fun g => ?_)
  all_goals simp only [mul_div_assoc, poly true _ g 0, Pi.zero_apply, zero_add]
  · grw [Real.norm_eq_abs, abs_mul, Finset.abs_sum_le_sum_abs]; gcongr with j; grw [abs_mul, (lim j g).1 m le]
  rw [tendsto_nhds_unique ((first g).2.congr fun m => poly ..) (tendsto_finsetSum _ fun j _ => (next j g).2.const_mul (a j))]
  exact (tendsto_finsetSum _ fun j _ => (lim j g).2.const_mul (a j)).const_mul _

end Mapping.Over
end SteinbergForms.Sections
