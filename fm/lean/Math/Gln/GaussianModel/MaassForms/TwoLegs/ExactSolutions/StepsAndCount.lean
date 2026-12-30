import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Exchange
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.StepInvariance
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Legs.Exact
open GaussianFoundations Finset Filter Topology
open scoped Classical
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} (T : Polys 𝓜)
  {X : Marked F L} {s η D D' : ℝ} {a : F} {R : Set Site}

theorem on_sols (o : ∀ b, On R (X b)) : On (R ∪ T.sites) (T.sols X s) :=
  Class.inf _ (On.inr (T.on_K _)) (Class.finsetInf _ fun b _ => Class.sup _ (On.inr (T.on_K _)) (On.inl (o b)))

theorem on_jets (o : ∀ b, On R (X b)) : On (R ∪ T.sites) (T.jets X s a η D) :=
  Class.HasMap.image (On.inr (T.on_cut ..)) (Class.inf _ (on_sols T o) (On.inr (T.on_low _)))

theorem jets_le_low : T.jets X s a η D ≤ T.low η := T.range_cut a η ▸ Lin.Map.image_mono _ le_top

theorem le_of_inf_le {Y Z Q : L.Sub Unit} (h : Y ⊓ Q ≤ Z) (q : On R Q) (y : On Rᶜ Y) (z : On Rᶜ Z) (n : rk Q ≠ 0) : Y ≤ Z :=
  (inf_pow_le_iff (On.indep_compl q y).symm (On.indep_compl q z).symm (by simpa using n)).1 (by simpa)

theorem step_of_nonpos (l : D ≤ 0) : step 𝓜 X s a D = ⊥ := sSup_eq_bot.2 fun _ ⟨T, _, _, w, _⟩ => (T.width_pos.not_ge (w.trans l)).elim

theorem rk_step_mono : Monotone fun t => rk (step 𝓜 X s a t) := fun _ _ l => rk_mono (step_mono l)

theorem le_of_steps {r G : ℝ → ℝ} (c : ℝ) (g : Continuous G) (p : 0 < D)
    (h : ∀ x ≥ 0, ∀ η > 0, x + η ≤ D → r (x + η) - r x ≤ G (x + c * η + η) - G (x + c * η)) : r D - r 0 ≤ G D - G 0 := by
  have k : Continuous fun η => G (D + c * η) - G (c * η) := by fun_prop
  refine ge_of_tendsto ((k.tendsto' 0 _ (by simp)).comp (tendsto_const_div_atTop_nhds_zero_nat D)) ((eventually_gt_atTop 0).mono fun m z => ?_)
  have e : m * (D / m) = D := by field
  have := sum_le_sum (s := range m) fun j l => h (j * (D / m)) (by positivity) (D / m) (by positivity) (by
    rw [← add_one_mul]; exact le_of_le_of_eq (by gcongr; exact mod_cast mem_range.1 l) e)
  simp only [add_right_comm _ (c * _), ← add_one_mul, ← Nat.cast_add_one] at this
  rw [sum_range_sub fun j => r (j * (D / m)), sum_range_sub fun j => G (j * (D / m) + c * (D / m))] at this
  simpa [e] using this

section
variable (o : ∀ b, On T.sitesᶜ (X b)) (top : X a = ⊤)
include o top

theorem jets_le_step (p : 0 ≤ η) (q : 0 ≤ D) (l : D + #X.support * η < D') : T.jets X s a η D ≤ step 𝓜 X s a D' := by
  have z : 0 ≤ D + #X.support * η := by positivity
  obtain ⟨T', rfl, o', d⟩ := X.exists_frame 𝓜 (z.trans_lt l) T.countable
  obtain ⟨η', p', l⟩ := exists_pos_mul_lt (sub_pos.2 l) (#X.support + 1)
  have on : On T'.sitesᶜ (T.jets X s a η D) := On.mono (on_jets T o') (by sites)
  refine le_sSup ⟨T', η', ⟨p', by nlinarith⟩, le_rfl, o', on, fun x m => ?_⟩
  obtain ⟨y, n, e⟩ := Lin.Map.mem_image.1 (exchange T T' d.symm o o' top p p'.le q (by linarith) le_rfl ⟨T'.cut_mem a η' on m.1, T'.cut_mem_low ..⟩)
  exact Lin.Sub.mem_sup.2 ⟨y, n.1, x - y, T'.mem_K_single.2 ⟨T'.K_le_whole 0 (sub_mem m.2 n.1.1), by simp [e]⟩, by simp⟩

theorem step_le_jets (p : 0 ≤ η) (l : D + (#X.support + 1) * η < D') (w : D' ≤ T.width) : step 𝓜 X s a D ⊓ T.low η ≤ T.jets X s a η D' := by
  suffices step 𝓜 X s a D ≤ (T.cut a η).preimage (T.jets X s a η D') from fun x m => T.cut_of_mem a m.2 ▸ Lin.Map.mem_preimage.1 (this m.1)
  obtain ⟨R, sub, c, r⟩ := X.exists_on o
  have on : On R (step 𝓜 X s a D) := on_step r
  rw [step, sSup_eq_iSup'] at on ⊢
  generalize e : Set.ofPred _ = S at on ⊢
  obtain ⟨J, cJ, e'⟩ := exists_countable_iSup fun Y : S => Y.1
  choose T' η' m le h using fun Y : S => e.ge Y.2
  choose S' cS oS using fun Y : S => exists_on Y.1
  obtain ⟨g, f, d⟩ := exists_copy c ((cJ.biUnion fun Y _ => (T' Y).countable.union (cS Y)).mono (Set.sdiff_subset (t := R))) T.countable Set.disjoint_sdiff_right
  rw [← On.fixed on f, ← e']; simp only [Emb.map_iSup]; refine iSup₂_le fun Y j => ?_
  replace d : Disjoint T.sites (g '' ((T' Y).sites ∪ S' Y)) := Set.disjoint_right.2 <| Set.forall_mem_image.2 fun x m => by
    by_cases r : x ∈ R; exacts [(f x r).symm ▸ sub r, Set.disjoint_right.1 d ⟨x, ⟨Set.mem_biUnion j m, r⟩, rfl⟩]
  rw [Set.image_union, Set.disjoint_union_right, ← Polys.sites_move] at d
  obtain ⟨o', y, h⟩ := reads_move (fun b => On.fixed (r b) f) (h Y)
  have y' := On.compl (On.image (oS Y) g) d.2
  obtain ⟨ε, p', l⟩ := exists_pos_mul_lt (sub_pos.2 l) #X.support
  have pos := lt_min p' (m Y).1
  suffices perm g Y.1 ⊓ T.low η ≤ T.jets X s a η D' from fun x m => Lin.Map.mem_preimage.2 (this ⟨T.cut_mem _ _ y' m, T.cut_mem_low ..⟩)
  replace le : ((T' Y).move g).width ≤ D := le Y
  have thin : min ε (η' Y) ≤ ((T' Y).move g).width := min_le_of_right_le (m Y).2
  generalize (T' Y).move g = U at *
  refine le_of_inf_le (Q := U.low (min ε (η' Y))) (fun x m => ?_) (U.on_low _) (Class.inf _ y (On.compl (T.on_low _) d.1.symm))
    (On.mono (on_jets T o') (Set.union_subset le_rfl d.1.subset_compl_right)) (by rw [U.rk_low pos.le thin]; exact (mul_pos U.unit_pos pos).ne')
  refine exchange U T d.1 o' o top pos.le p U.width_pos.le (by grw [min_le_left]; linarith) w ⟨?_, m.1.2⟩
  obtain ⟨y, n, z, k, rfl⟩ := Lin.Sub.mem_sup.1 (h ⟨m.1.1, U.K_zero ▸ U.low_le_whole _ m.2⟩)
  refine Lin.Map.mem_image.2 ⟨y, ⟨n, U.low_width ▸ U.K_le_whole _ n.1⟩, ?_⟩
  simpa [(U.mem_K_single.1 (U.K_anti (Finsupp.single_mono (min_le_right ε _)) k)).2] using U.cut_of_mem a m.2

theorem rk_jets (q : 0 ≤ D) (p : 0 ≤ η) (l : D + η ≤ T.width) :
    rk (T.sols X s ⊓ T.low (D + η)) - rk (T.sols X s ⊓ T.low D) = rk (T.jets X s a η (D + η)) := by
  rw [← (T.cut a η).rk_exact, inf_assoc, ← T.image_shift a q p l, inf_comm, ← Lin.Map.image_inf_preimage, T.rk_shift a q p l inf_le_left, Polys.jets,
    sub_eq_iff_eq_add', add_left_inj, inf_comm]
  congr 1; ext x; refine and_congr_left fun m => Lin.Map.mem_preimage.trans ((T.mem_sols o).trans (.trans ?_ (T.mem_sols o).symm))
  refine and_congr (iff_of_true (T.low_le_whole _ (T.shift_spec a q p l m).1) (T.low_le_whole _ m)) (forall_congr' fun b => ?_)
  obtain rfl | n := eq_or_ne a b
  exacts [by simp [top], ⟨T.cut_mem_of_shift a q p l m (o b) n, T.cut_shift_mem a q p l m (o b)⟩]

theorem rk_sols_eq_integral (q : 0 ≤ D) (l : D ≤ T.width) : rk (T.sols X s ⊓ T.low D) = T.unit * ∫ t in 0..D, rk (step 𝓜 X s a t) := by
  obtain rfl | q := q.eq_or_lt; simp
  have m := rk_step_mono (𝓜 := 𝓜) (X := X) (s := s) (a := a)
  have i x y := m.intervalIntegrable (μ := MeasureTheory.volume) (a := x) (b := y)
  let G x := T.unit * ∫ t in 0..x, rk (step 𝓜 X s a t)
  have g : Continuous G := (intervalIntegral.continuous_primitive i 0).const_mul _
  have e x {η} (p : 0 < η) (l : η ≤ T.width) : G (x + η) - G x ∈ Set.Icc (rk (step 𝓜 X s a x ⊓ T.low η)) (rk (step 𝓜 X s a (x + η) ⊓ T.low η)) := by
    have e y : rk (step 𝓜 X s a y ⊓ T.low η) = T.unit * ∫ _ in x..x + η, rk (step 𝓜 X s a y) := by
      rw [(On.indep_compl (T.on_low η) (on_step o)).symm.rk_inf, T.rk_low p.le l]; simp; ring
    rw [e, e, ← mul_sub, intervalIntegral.integral_interval_sub_left (i ..) (i ..)]
    constructor <;> refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith) (by simp [i]) (by simp [i]) fun t h => ?_) T.unit_pos.le
    exacts [m h.1, m h.2]
  have up := le_of_steps (r := fun x => rk (T.sols X s ⊓ T.low x)) (#X.support + 2) g q fun x q η p k => by
    grw [rk_jets T o top q p.le (k.trans l), ← (e _ p (by linarith)).1]
    exact rk_mono (le_inf (jets_le_step T o top p.le (by positivity) (by linarith)) (jets_le_low T))
  have down := le_of_steps (r := fun x => -rk (T.sols X s ⊓ T.low x)) (G := (-G ·)) (-(#X.support + 2)) g.neg q fun x q η p k => by
    grw [← neg_sub', ← neg_sub', neg_le_neg_iff, rk_jets T o top q p.le (k.trans l), (e _ p (by linarith)).2]
    exact rk_mono (step_le_jets T o top p.le (by linarith) (k.trans l))
  simp [G] at up down; linarith

end

theorem count_of_nonpos (l : D ≤ 0) : count 𝓜 X s D = 0 :=
  @Real.iSup_of_isEmpty _ ⟨fun T => T.1.width_pos.not_ge (T.2.1.trans_le l)⟩ _

theorem integral_step (D) (top : X a = ⊤) : ∫ t in 0..D, rk (step 𝓜 X s a t) = count 𝓜 X s D := by
  obtain l | p := le_or_gt D 0
  · rw [count_of_nonpos l, intervalIntegral.integral_congr (g := 0) fun t m => rk_eq_zero.2 (step_of_nonpos (m.2.trans (by simpa)))]; simp
  obtain ⟨T, w, o, -⟩ := X.exists_frame 𝓜 p Set.countable_empty
  have : Nonempty {T : Polys 𝓜 // T.width = D ∧ ∀ b, On T.sitesᶜ (X b)} := ⟨T, w, o⟩
  refine ((iSup_congr fun ⟨T, w, o⟩ => ?_).trans ciSup_const).symm
  rw [div_eq_iff T.unit_pos.ne', mul_comm, ← rk_sols_eq_integral T o top p.le w.ge, inf_eq_left.2]
  exact w ▸ inf_le_left.trans (by simp)

theorem _root_.Maass.Legs.Marked.exists_top (X : Marked F L) : ∃ a, X a = ⊤ := by simpa using X.support.exists_notMem

theorem rk_sols_low (o : ∀ b, On T.sitesᶜ (X b)) (q : 0 ≤ D) (l : D ≤ T.width) : rk (T.sols X s ⊓ T.low D) = T.unit * count 𝓜 X s D :=
  X.exists_top.elim fun _ top => by rw [rk_sols_eq_integral T o top q l, integral_step _ top]

theorem rk_sols (o : ∀ b, On T.sitesᶜ (X b)) : rk (T.sols X s) = T.unit * count 𝓜 X s T.width := by
  rw [← rk_sols_low T o T.width_pos.le le_rfl, inf_eq_left.2]; exact inf_le_left.trans (by simp)

theorem count_eq (p : 0 < s) (l : s * #X.support ≤ D) : count 𝓜 X s D = D - s * #X.support * (1 - X.mean) := by
  have z : 0 ≤ s * #X.support := by positivity
  obtain rfl | q := (z.trans l).eq_or_lt; simp [count_of_nonpos, l.antisymm z]
  obtain ⟨T, rfl, o, -⟩ := X.exists_frame 𝓜 q Set.countable_empty
  suffices rk (T.sols X s) = T.unit * (T.width - s * ∑ b ∈ X.support, (1 - rk (X b))) by
    simpa [Marked.mean, mul_assoc, mul_sub] using mul_left_cancel₀ T.unit_pos.ne' ((rk_sols T o).symm.trans this)
  let d (S : Finset F) : F →₀ ℝ := ∑ b ∈ S, .single b s
  have val S b : d S b = if b ∈ S then s else 0 := by simp [d, Finsupp.single_apply]
  have r (S : Finset F) (l : s * #S ≤ T.width) : rk (T.K (d S)) = T.unit * (T.width - s * #S) := by
    rw [T.rk_K (sum_nonneg fun _ _ => Finsupp.single_nonneg.2 p.le), ← Finsupp.sum_finsetSum_index (by simp) (by simp)]; simp [mul_comm _ s, l]
  rw [Polys.sols]; clear z; generalize X.support = S at l
  induction S using Finset.cons_induction with
  | empty => simp [T.rk_whole]
  | cons b S n k =>
    have l' : s * #S ≤ T.width := l.trans' (by gcongr; exact subset_cons _)
    have thin : s ≤ T.width := l.trans' (le_mul_of_one_le_right p.le (by simp))
    specialize k l'
    rw [inf_cons, inf_left_comm]
    have le : T.K (d S) ≤ T.K 0 ⊓ S.inf fun a => T.K (.single a s) ⊔ X a := le_inf (by simp [T.K_le_whole]) <| Finset.le_inf fun a m =>
      le_sup_of_le_left (T.K_anti (single_le_sum (f := (Finsupp.single · s)) (fun _ _ => Finsupp.single_nonneg.2 p.le) m))
    set A := T.K 0 ⊓ S.inf _
    have onto : (T.cut b s).image A = T.low s := eq_of_le_of_rk_le (T.range_cut b s ▸ Lin.Map.image_mono _ le_top) <| by
      have := (T.cut b s).rk_exact (T.K (d S))
      nth_rw 1 [← inf_eq_left.2 (T.K_le_whole _)] at this
      rw [inf_assoc, ← T.K_single, ← T.K_sup, show d S ⊔ .single b s = d (cons b S n) by ext; simp [val, Finsupp.single_apply]; grind, r _ l, r _ l', card_cons] at this
      grw [← le, T.rk_low p.le thin]; push_cast at this; linarith
    have e : (T.K (.single b s) ⊔ X b) ⊓ A = A ⊓ (T.cut b s).preimage (X b) := Lin.Sub.ext fun x =>
      and_comm.trans (and_congr_right fun m => (T.mem_K_sup (o b) (T.K_le_whole 0 m.1)).trans Lin.Map.mem_preimage.symm)
    have := (T.cut b s).rk_exact A
    rw [e, ← (T.cut b s).rk_exact, Lin.Map.image_inf_preimage, inf_assoc A, inf_eq_right.2 ((T.cut b s).preimage_mono (bot_le (a := X b))), onto,
      (On.indep_compl (T.on_low s) (o b)).rk_inf, sum_cons, T.rk_low p.le thin]
    rw [onto, T.rk_low p.le thin] at this; linarith

end Maass.Legs.Exact
