import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.Incidence
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.LabelHaarMeasure
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.UnitsLargeSets
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.SeparatedSetLabels
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.IntegralTranslates

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filter Topology Cover.Points
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree (Bop)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {G : Type} [Group G] {b : SL(n, ℚ_[ℓ])}
set_option linter.unusedSectionVars false

theorem inv_integral (h : ∀ i j, ‖b.1 i j‖ ≤ 1) (i j) : ‖b⁻¹.1 i j‖ ≤ 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, show b.1 = PadicInt.Coe.ringHom.mapMatrix (.of fun i j => ⟨_, h i j⟩) from rfl, ← RingHom.map_adjugate]; exact Subtype.prop (p := (‖·‖ ≤ 1)) _

theorem smul_root_le {c : ℚ_[ℓ]} (h : ‖c‖ ≤ 1) (x : Leaf.Roots SteinbergRankThree.Half.Cl) : ‖c • x‖₊ ≤ ‖x‖₊ := by
  simpa only [← Leaf.Roots.nnnorm_up (K := SteinbergRankThree.Half.Cl), map_smul] using Leaf.Curve.nnnorm_smul_le (c := c) h (Leaf.Roots.up x)

theorem lattice_add_deep {a c : Bop K} (h : a.lattice = ball 0) (k : c.lattice ≤ ball (ℓ : ℝ)⁻¹) : (a + c).lattice = ball 0 := by
  have step : ball 0 ≤ (a + c).lattice ⊔ ball (ℓ : ℝ)⁻¹ := by grw [← h, ← k]; simpa using Bop.lattice_add_le (a + c) (-c)
  have (N : ℕ) : ball 0 ≤ (a + c).lattice ⊔ ball (N * (ℓ : ℝ)⁻¹) := by
    induction N with
    | zero => simp
    | succ N ih => exact step.trans (sup_le le_sup_left (le_trans (by simpa [add_mul, add_comm] using (twist (ℓ : ℝ)⁻¹).mono ih)
        (sup_le_sup_right (twist_le (t := (ℓ : ℝ)⁻¹) _ (by positivity)) _)))
  have e := (lack_eq zero_le_one (a + c).lattice).symm.trans (len_of_le (by simpa [Limit.pos.ne'] using this ℓ))
  exact Limit.lattice_eq_ball (Bop.norm_le_iff.2 <| (Bop.lattice_add_le ..).trans (sup_le h.le (k.trans (ball_le_ball (by positivity))))) (sub_eq_zero.1 e).symm

section
variable {Y : Fibre n K} (T : Y.Toric G)

include T in
theorem ord_nonneg {l : Wall n} (h : ‖l.form‖ ≤ 1) : ∀ᶠ y in Y.large, 0 ≤ Y.ord y l := by
  obtain ⟨k, v, ne⟩ := l
  refine Finset.sum_induction (fun i => Pi.single i (v i)) (fun v => ∀ l : Wall n, l.side = k → l.form = v → ∀ᶠ y in Y.large, 0 ≤ Y.ord y l) (fun a b x y l s e => ?_)
    (fun l _ e => (l.3 e).elim) (fun i _ l s e => ?_) _ rfl (Finset.univ_sum_single v).symm
  · obtain rfl | p := eq_or_ne a 0; exact y l s (by simpa using e)
    obtain rfl | q := eq_or_ne b 0; exact x l s (by simpa using e)
    filter_upwards [x ⟨k, a, p⟩ rfl rfl, y ⟨k, b, q⟩ rfl rfl, T.ord_add (l := ⟨k, a, p⟩) (l' := ⟨k, b, q⟩) rfl s e] with _ x y z using (le_min x y).trans z
  filter_upwards [T.ord_smul (l := .coord k i) (c := v i) s (by simp [e, Wall.coord, ← Pi.single_smul]), Y.ord_coord] with y e c
  exact e ▸ add_nonneg (mul_nonneg (mod_cast (Padic.norm_le_one_iff_val_nonneg _).1 ((norm_le_pi_norm v i).trans h)) (T.size_pos _).le) ((c k).2 ⟨i, rfl⟩)

variable (int : ∀ i j, ‖b.1 i j‖ ≤ 1)
include int

theorem metric_zero : ∀ᶠ y in Y.large, ∀ k, (T.vertex b 0).metric k y = 0 := eventually_all.2 fun k => by
  have one (j : Fin n) : ‖(Wall.coord k j).form‖ = 1 := (Pi.norm_single (G := fun _ => ℚ_[ℓ]) 1).trans norm_one
  filter_upwards [Y.ord_coord, eventually_all.2 fun j => ord_nonneg T ((Atom.norm_smul_wall int _).trans (one j)).le, eventually_all.2 fun j =>
    (T.ord_move (1, b) (b⁻¹ • .coord k j)).and ((T.tendsto_move (1, b)).eventually
      (ord_nonneg T (l := b⁻¹ • .coord k j) (by rw [← Atom.norm_smul_wall int, smul_inv_smul, one])))] with y c p q
  obtain ⟨j, e⟩ := (c k).1
  exact le_antisymm (T.metric_eq .. ▸ ciSup_le fun j => by simpa using p j) (by simpa [(q j).1, e] using (q j).2)

theorem same_vertex : (T.vertex b 0).lattice = Y.gauss.lattice ∧ (∀ k i, Y.gauss.height (.single (b • .coord k i) 1) = 0) ∧
    ∀ (g) {D a}, a ∈ Y.forms D → ∀ s t, Y.gauss.length s t (a ∘ T.move (g, b)) = Y.gauss.length s t a := by
  have h : ∀ᶠ y in Y.large, (T.vertex 1 0).weight y = (T.vertex b 0).weight y :=
    (metric_zero T int).mono fun y h => funext fun D => by simp [Frames.List.weight, h, T.vertex_zero, Y.gauss_metric]
  have le {b c} (h : ∀ᶠ y in Y.large, (T.vertex b 0).weight y = (T.vertex c 0).weight y) :
      (T.vertex b 0).lattice ≤ (T.vertex c 0).lattice ∧ ∀ l, (T.vertex b 0).height (.single l 1) ≤ (T.vertex c 0).height (.single l 1) :=
    ⟨fun D => by simpa using T.lattice_le (b := b) (r := 0) (D := D) (c := 0) ((((T.vertex c 0).ae_weight D).and ((T.vertex c 0).ae_le h)).mono fun y h => by rw [h.2, h.1, add_zero]),
      fun l => let ⟨_, x, y, z⟩ := (((T.vertex c 0).ae_weight (.single l 1)).and ((T.vertex c 0).ae_le (h.and (Atom.height_le_weight (T.vertex b 0) l)))).exists; x ▸ y ▸ z⟩
  have x := le h; have y := le (h.mono fun _ => Eq.symm)
  rw [← T.vertex_zero]
  refine ⟨y.1.antisymm x.1, fun k i => ((x.2 _).antisymm (y.2 _)).trans (T.height_eq ..), fun g D a m s t => ?_⟩
  rw [← T.length_move (g, b) 1 0 s t m, mul_one]; exact Atom.length_of_metric _ _ h (x.1.antisymm y.1) (T.move_mem _ m) s t

end

variable {I O : Type} [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [FirstCountableTopology G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {pt} {Y : Filled Γ V out pt} {J : Finset ℕ} {A : Set (G × SL(n, ℚ_[ℓ]))} (h : Tubular Y J)
include h

theorem ae_core : ∀ᶠ y in Y.gauss.mean.ae, Core Y J y := deep_zero Y.toric ▸ h.core (.inl rfl)

theorem ae_turn (int : ∀ i j, ‖b.1 i j‖ ≤ 1) (g) : ∀ᶠ y in Y.gauss.mean.ae, Core Y J (Y.toric.move (g, b) y) ∧ At Y J (Y.toric.move (g, b) y) (label Y J y * (g, 1)) := by
  filter_upwards [ae_core h, ((Y.toric.tendsto_move (g, b)).eventually (tendsto_coords Y)).filter_mono Y.gauss.ae_le, (metric_zero Y.toric int).filter_mono Y.gauss.ae_le,
    eventually_all.2 fun k : Fin 2 => (Y.gauss.ae_weight (.single (b • Wall.coord k (0 : Fin n)) 1)).and ((Y.toric.ord_move (g, b) (.coord k 0)).filter_mono Y.gauss.ae_le)] with y c ⟨proper, coords⟩ zero ord
  have a := h.at_label c
  have same : ∀ᶠ i in 𝒰, ∀ j ∈ J, (Y.pt y i).2 ∈ Leaf.Shtuka.tube _ n j ∧ ‖((Y.pt y i).2.translate b.1).incidence j‖₊ = ‖(Y.pt y i).2.incidence j‖₊ := a.placed.mono fun i p j m =>
    have t : (Y.pt y i).2 ∈ Leaf.Shtuka.tube _ n j := by simpa only [Leaf.Shtuka.sl_smul_mem_tube] using (p j m).1
    And.intro t (Leaf.Shtuka.incidence_translate int (inv_integral int) t fun e => t.1 (by
      obtain ⟨C, l⟩ := Leaf.Shtuka.norm_log_base_le SteinbergRankThree.Half.Cl n (r := ‖(Y.pt y i).2.entry‖) (by simp [pi_norm_lt_iff, Leaf.Roots.norm_lt_one])
      simpa [e] using l _ le_rfl))
  refine ⟨⟨proper, fun k => ?_, fun j m => (c.incidence j m).congr' (same.mono fun i e => by simp only [Y.pt_move]; exact (e j m).2.symm)⟩,
    by simpa [Y.pt_move] using a.leaf.mul_const g, (a.placed.and same).mono fun i ⟨p, e⟩ j m => ⟨(Leaf.Shtuka.sl_smul_mem_tube ..).2 ?_, fun r l => ?_⟩⟩
  · have : Y.ord y (b • .coord k 0) = 0 := by simpa [Frames.List.weight, Forms.weight, Y.gauss_metric] using (ord k).1.trans ((same_vertex Y.toric int).2.1 k 0)
    simpa [(ord k).2, this, zero k] using coords k 0
  · simpa [Y.pt_move, Leaf.Shtuka.tube, Leaf.Shtuka.base_translate, show ‖((Y.pt y i).2.translate b.1).incidence j‖ = ‖(Y.pt y i).2.incidence j‖ from
      congrArg NNReal.toReal (e j m).2] using (e j m).1
  have := (p j m).2 r
  rw [Y.pt_move, Prod.snd_mul, mul_one, show (label Y J y).2⁻¹ • (Y.pt y i).2.translate b.1 = ((label Y J y).2⁻¹ • (Y.pt y i).2).translate b.1 from (Leaf.Shtuka.translate_smul ..).symm]
  simp only [Leaf.Shtuka.base_translate, b.det_coe, one_smul, Leaf.Shtuka.entry_translate, Finset.smul_sum, ← NNReal.le_sqrt_iff_sq_le] at this ⊢
  exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun k _ => le_trans (by rw [smul_comm]; exact smul_root_le (int k l) _) (this k)

variable [MeasurableSpace (G × SL(n, ℚ_[ℓ]))] [OpensMeasurableSpace (G × SL(n, ℚ_[ℓ]))] {μ : MeasureTheory.Measure (G × SL(n, ℚ_[ℓ]))} [MeasureTheory.IsProbabilityMeasure μ]
  (s : Spreads Γ μ) (i : OfLabels Γ J (· ∈ A))
include s i

theorem prob_label (null : μ (frontier A) = 0) : Y.gauss.mean.prob (label Y J ⁻¹' A) = μ.real A := deep_zero Y.toric ▸ h.prob_eq s (.inl rfl) i null

theorem labelled (null : μ (frontier A) = 0) {Z} (eq : ∀ y, Z y = true ↔ label Y J y ∈ A) : Labelled Y.toFibre Z (ℓ : ℝ)⁻¹ := by
  have (p : Bool) := h.exists_isLabel s (A := cond p A Aᶜ) (p.rec (i.comp Not) i) (by cases p <;> simpa) Set.countable_empty
  choose e int _ l using this
  refine ⟨_, e, int, (eventually_all.2 fun p => (l p).values le_rfl).filter_mono (by simp [ray, deep, ← Y.toric.vertex_zero, Pi.zero_def]) |>.mono fun y k => ?_⟩
  have a := (k (Z y)).1 (by specialize eq y; cases z : Z y <;> simp_all only <;> simpa using eq)
  have b := (k (!Z y)).2 (by specialize eq y; cases z : Z y <;> simp_all only <;> simpa using eq)
  refine ⟨b, .trans ?_ (lattice_add_deep a b)⟩; cases Z y <;> simp [add_comm]

open Classical in
theorem mean_turn (int : ∀ i j, ‖b.1 i j‖ ≤ 1) {g} (null : μ (frontier A) = 0) (null' : μ ((· * (g, 1)) ⁻¹' frontier A) = 0) {D a} (m : a ∈ Y.forms D) (u t) :
    letI f y := if label Y J y ∈ A then lenIn u t (a y) else 0; Y.gauss.mean (fun y => f (Y.toric.move (g, b) y)) = Y.gauss.mean f := by
  obtain ⟨e, form, -, k⟩ := h.exists_label i.interior isOpen_interior Set.countable_empty
  have off {g : G} (null : μ ((· * (g, 1)) ⁻¹' frontier A) = 0) : ∀ᶠ y in Y.gauss.mean.ae, label Y J y * (g, 1) ∉ frontier A :=
    (Weight.ae_iff _).2 (le_antisymm (by
      rw [← deep_zero Y.toric]; refine le_of_le_of_eq ?_ ((congrArg ENNReal.toReal null).trans ENNReal.toReal_zero)
      simpa only [not_not] using! h.prob_le s (.inl rfl) (C := (· * (g, 1)) ⁻¹' frontier A)
        (fun γ m k l w => by simpa [Prod.mul_def, mul_assoc] using i.frontier γ m k l (w.1 * g, w.2)) (isClosed_frontier.preimage (by fun_prop))) (Weight.prob_nonneg ..))
  have low {D a} (m : a ∈ Y.forms D) : ∀ᶠ T in atBot, ∀ᶠ y in Y.gauss.mean.ae, (a y).lattice ≤ ball T :=
    let ⟨T, h⟩ := Y.gauss.exists_ae_le m; (eventually_le_atBot T).mono fun _ l => h.mono fun _ h => h.trans (ball_le_ball l)
  obtain ⟨T, bound⟩ := ((low m).and (low (Y.toric.move_mem (g, b) m))).exists
  obtain ⟨N, big⟩ := Archimedean.arch (t - T) (inv_pos.2 Limit.pos)
  have eq := k.mono fun y k (c : Core Y J y) w (is : At Y J y w) (o : w ∉ frontier A) (l : (a y).lattice ≤ ball T) =>
    show (if label Y J y ∈ A then lenIn u t (a y) else 0) = lenIn u t ((a * e ^ N) y) by
      rw [h.apply_eq i (h.at_label c) is, Pi.mul_apply, Pi.pow_apply]; split_ifs with m
      · have one := (k c).1.antisymm (((k c).2 w is).1 (not_not.1 (o ⟨subset_closure m, ·⟩)))
        unfold lenIn; congr 2; clear big
        induction N with | zero => simp | succ N ih => rwa [pow_succ, ← mul_assoc, Bop.lattice_mul, one]
      have deep := ((k c).2 w is).2 fun c => o ⟨closure_mono interior_subset c, (m <| interior_subset ·)⟩
      refine (len_of_le (inf_le_of_left_le (le_trans ?_ (ball_le_ball (sub_le_iff_le_add.1 big))))).symm; clear big
      induction N with
      | zero => simpa
      | succ N ih => grw [pow_succ, ← mul_assoc, Bop.lattice_mul, deep]; simpa [Bop.lattice, ← act_twist, add_mul, add_comm, add_left_comm, add_assoc] using (twist (ℓ : ℝ)⁻¹).mono ih
  refine (Y.gauss.mean.congr_ae ?_).trans (((same_vertex Y.toric int).2.2 g (Y.ring.mul_mem ⟨_, m⟩ (Y.ring.pow_mem ⟨_, form.mem⟩ N)).choose_spec u t).trans (Y.gauss.mean.congr_ae ?_).symm)
  · filter_upwards [((Y.toric.tendsto_move (g, b)).eventually eq).filter_mono Y.gauss.ae_le, ae_turn h int g, off null', bound.2] with y e c o l using e c.1 _ c.2 o l
  filter_upwards [Y.gauss.ae_le eq, ae_core h, off (g := 1) (by simpa [← Prod.one_eq_mk]), bound.1] with y e c o l using e c _ (h.at_label c) (by simpa [← Prod.one_eq_mk] using o) l

end SteinbergForms.Crossing.Diagonal
