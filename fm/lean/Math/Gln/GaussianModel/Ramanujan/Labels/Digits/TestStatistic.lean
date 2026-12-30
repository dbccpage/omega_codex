import Gln.GaussianModel.Ramanujan.Labels.Digits.Ramps
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Fintype.Sort

noncomputable section

namespace RamanujanBound.Labels.Digits
open GaussianFoundations GaussianFoundations.Galois Gauss Finset Real MeasureTheory Filter Topology

variable {L : Lin} [Ranked L] {ι : Type} [Fintype ι] {C : Class L}

theorem chance_sub_le (T : Test L) (ψ φ : Density L) : T.chance ψ - T.chance φ ≤ ψ.distance φ := by
  let p (Z : L.Sub Unit) (i) := rk (Z ⊓ T.F (i + 1)) - rk (Z ⊓ T.F i)
  have a (ψ : Density L) (Z) := integrable_inf ψ (antitone_const (c := Z))
  have b (ψ : Density L) (i) : IntegrableOn (fun t => p (ψ.step t) i) (Set.Ioi 0) := (a ψ _).sub (a ψ _)
  have c (ψ : Density L) := integrable_finsetSum {i ∈ range T.n | T.guess i} fun i _ => b ψ i
  have e (ψ : Density L) : T.chance ψ = ∫ t in Set.Ioi 0, ∑ i ∈ range T.n with T.guess i, p (ψ.step t) i := by
    rw [integral_finsetSum _ fun i _ => b ψ i]; exact sum_congr rfl fun i _ => (integral_sub (a ψ _) (a ψ _)).symm
  rw [e, e, ← integral_sub (c ψ) (c φ)]
  refine integral_mono ((c ψ).sub (c φ)) (integrable_dist ψ φ) fun t => ?_
  dsimp only
  generalize ψ.step t = Y, φ.step t = Z
  have m {Y Z} (l : Y ≤ Z) (i) : p Y i ≤ p Z i := by linarith [Flag.rectangle l (T.mono i.le_succ)]
  calc _ ≤ ∑ i ∈ range T.n with T.guess i, (p Y i - p (Y ⊓ Z) i) := by rw [← sum_sub_distrib]; gcongr with i; exact m inf_le_right i
    _ ≤ ∑ i ∈ range T.n, (p Y i - p (Y ⊓ Z) i) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _ => sub_nonneg.2 (m inf_le_left i)
    _ = exc Y Z := by
      rw [sum_sub_distrib, sum_range_sub fun i => rk (Y ⊓ T.F i), sum_range_sub fun i => rk (Y ⊓ Z ⊓ T.F i)]; simp [T.zero, T.last, excess_eq_rank_sub_rank_inf₂]
    _ ≤ _ := excess_le_dist₂ ..

theorem exists_test_bits (Z : ι → L.Sub Unit) (h : ∀ i, C (Z i)) (E : Set (Set ι)) : ∃ T : Test L, (∀ k, C (T.F k)) ∧
    ∀ {X : Type} [MeasurableSpace X] {u : Label L X} (s : X → Set ι), Measurable s → (∀ i, Z i = u {x | i ∈ s x}) →
      ∀ {ψ φ}, Weighs u ψ φ → T.chance ψ = ∫ x in s ⁻¹' E, φ x ∂u.law := by
  classical
  obtain ⟨n, c, inj, anti, lt⟩ : ∃ (n : ℕ) (c : Set ι → ℕ), c.Injective ∧ Antitone c ∧ ∀ s, c s < n := by
    have : Fintype (LinearExtension (Set ι)ᵒᵈ) := inferInstanceAs (Fintype (Set ι))
    have e := (monoEquivOfFin (LinearExtension (Set ι)ᵒᵈ) rfl).symm
    exact ⟨_, fun s => e (toLinearExtension (OrderDual.toDual s)), fun _ _ h => e.injective (Fin.ext h),
      fun _ _ l => e.monotone (toLinearExtension.monotone l), fun _ => Fin.isLt _⟩
  let F (k) := ({s | c s < k} : Finset _).sup fun s => s.toFinset.inf Z
  refine ⟨⟨n, F, fun _ _ l => sup_mono fun s => by simp; omega, by simp [F], top_unique (le_sup_of_le (b := ∅) (by simp [lt]) (by simp)),
    fun k => k ∈ c '' E⟩, fun k => by dsimp only [F]; in_class, fun {X _ u} s m e ψ φ w => ?_⟩
  have ms (p : Set ι → Prop) : MeasurableSet {x | p (s x)} := m (Set.toFinite {s | p s}).measurableSet
  have a (t : Finset ι) : t.inf Z = u {x | ↑t ⊆ s x} := by
    induction t using Finset.induction with
    | empty => simp
    | insert i t _ ih => rw [inf_insert, ih, e, ← u.inter (ms (i ∈ ·)) (ms _)]; congr 1; ext; simp [Set.insert_subset_iff]
  have b (A : Finset (Set ι)) : (A.sup fun s => s.toFinset.inf Z) = u {x | ∃ t ∈ A, t ⊆ s x} := by
    induction A using Finset.induction with
    | empty => simp
    | insert i A _ ih => rw [sup_insert, ih, a, ← u.union (ms _) (ms (∃ t ∈ A, t ⊆ ·))]; congr 1; ext; simp
  have d (k) : F k = u {x | c (s x) < k} := (b _).trans <| congrArg u.event <| Set.ext fun x =>
    ⟨fun ⟨t, h, l⟩ => (anti l).trans_lt (by simpa using h), fun h => ⟨s x, by simpa using h, le_rfl⟩⟩
  have f (k) : ψ.mass (F (k + 1)) - ψ.mass (F k) = ∫ x in {x | c (s x) = k}, φ x ∂u.law := by
    rw [d, d, w.mass (ms (c · < _)), w.mass (ms (c · < _)), sub_eq_iff_eq_add,
      ← setIntegral_union (by simp +contextual [Set.disjoint_left]) (ms (c · < k)) w.2.integrableOn w.2.integrableOn]
    congr 2; ext; simp; omega
  simp only [Test.chance, f]
  rw [← integral_biUnion_finset _ (fun k _ => ms (c · = k)) (fun _ _ _ _ n => Set.disjoint_left.2 fun _ a b => n (Eq.trans (Eq.symm a) b))
    fun _ _ => w.2.integrableOn]
  congr 2; ext; simp [lt, inj.eq_iff]

theorem exists_tests_tendsto_integral (y : ι → GaussianFoundations.Flag (L.Sub Unit)) (h : ∀ i, (y i).In (C ·)) {E : Set (ι → ℝ)} (cl : IsClosed E) :
    ∃ T : Finset ℚ → Test L, (∀ q k, C ((T q).F k)) ∧ ∀ {X : Type} [MeasurableSpace X] {u : Label L X} (g : X → ι → ℝ),
      (∀ i, HasWeight u (y i) (g · i)) → ∀ {ψ φ}, Weighs u ψ φ → Tendsto (fun q => (T q).chance ψ) atTop (𝓝 (∫ x in g ⁻¹' E, φ x ∂u.law)) := by
  let bits (q : Finset ℚ) (g : ι → ℝ) : Set (ι × q) := {p | p.2.1 ≤ g p.1}
  choose T on e using fun q : Finset ℚ => exists_test_bits (fun p : ι × q => y p.1 p.2.1) (fun _ => h _ _) (bits q '' E)
  refine ⟨T, on, fun {X _ u} g hg ψ φ w => ?_⟩
  have m (q) : Measurable fun x => bits q (g x) :=
    measurable_set_iff.2 fun p => measurableSet_setOfPred.1 (measurableSet_le measurable_const (hg p.1).1)
  have ms (q) := m q (Set.toFinite (bits q '' E)).measurableSet
  simp only [fun q => e q _ (m q) (fun p => (hg p.1).step _) w, ← integral_indicator (ms _),
    ← integral_indicator (measurable_pi_iff.2 (fun i => (hg i).1) cl.measurableSet)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun q => (w.1.indicator (ms q)).aestronglyMeasurable)
    (.of_forall fun q => .of_forall fun x => norm_indicator_le_norm_self ..) w.2.norm (.of_forall fun x => tendsto_nhds_of_eventually_eq ?_)
  by_cases k : g x ∈ E
  · exact .of_forall fun q => by rw [Set.indicator_of_mem (by exact ⟨_, k, rfl⟩), Set.indicator_of_mem (by exact k)]
  obtain ⟨ε, pos, ball⟩ := Metric.isOpen_iff.1 cl.isOpen_compl _ k
  choose a a₁ a₂ using fun i => exists_rat_btwn (sub_lt_self (g x i) pos)
  choose b b₁ b₂ using fun i => exists_rat_btwn (lt_add_of_pos_right (g x i) pos)
  filter_upwards [eventually_ge_atTop (univ.image a), eventually_ge_atTop (univ.image b)] with q qa qb
  rw [Set.indicator_of_notMem, Set.indicator_of_notMem (by exact k)]
  rintro ⟨z, hz, e⟩
  refine ball ((dist_pi_lt_iff pos).2 fun i => ?_) hz
  have s : (a i : ℝ) ≤ z i := (Set.ext_iff.1 e (i, ⟨a i, qa (by simp)⟩)).2 (a₂ i).le
  have t : ¬(b i : ℝ) ≤ z i := mt (Set.ext_iff.1 e (i, ⟨b i, qb (by simp)⟩)).1 (b₁ i).not_ge
  exact abs_lt.2 ⟨by linarith [a₁ i], by linarith [b₂ i]⟩

theorem integral_tilt_le {v : ι → ℝ} (p : ∀ e, 0 ≤ v e) {c : ι → ℝ} (d : ι → ℝ) {k : ℝ} {W : Set (ι → ℝ)} (m : MeasurableSet W)
    (h : ∀ g ∈ W, k ≤ d ⬝ᵥ g) (l : form v (c + d) - form v c ≤ 2 * k - 20) : ∫ g in W, tilt v c g ∂normal v < 1 / 6 := by
  refine (setIntegral_mono_on (integrable_exp_sub p _ _).integrableOn (integrable_exp_sub p (c + d) (form v c / 2 + k)).integrableOn m
    fun g m => exp_le_exp.2 (by linarith [h g m, add_dotProduct c d g])).trans_lt
    ((setIntegral_le_integral (integrable_exp_sub p _ _) (.of_forall fun _ => exp_nonneg _)).trans_lt ?_)
  rw [integral_exp_sub p, ← neg_sub, exp_neg, one_div]
  exact inv_strictAnti₀ (by simp) (lt_of_lt_of_le (by linarith) (add_one_le_exp _))

theorem exists_test_reads [Complete L] {X : Type} [Fintype X] (M : Gauss.Model L X) (h : ∀ P, (M.flag P).In (C ·)) {β V : ℝ} {w : ℕ} (hβ : 0 < β)
    (hw : 0 < w) (large : 80 ≤ β ^ 2 * V) (A B : ℕ → Var X) (n : ℕ) : ∃ T : Test L, (∀ k, C (T.F k)) ∧
      ∀ yes D, Reads A B n V yes D → T.chance (state M β w fun _ => D) ∈ bif yes then Set.Ioi (5 / 6) else Set.Iio (1 / 6) := by
  let E : Set (Fin n ⊕ Fin n → ℝ) := {g | β * V / 2 ≤ ∑ i, (g (.inr i) - g (.inl i))}
  obtain ⟨T, on, lim⟩ := exists_tests_tendsto_integral (C := C) (Sum.elim (fun i : Fin n => M.flag (A i)) fun i : Fin n => M.flag (B i)) (by simp [h])
    (E := E) (isClosed_le continuous_const (by fun_prop))
  suffices ∀ᶠ q in atTop, ∀ yes D, Reads A B n V yes D →
    (T q).chance (state M β w fun _ => D) ∈ bif yes then Set.Ioi (5 / 6) else Set.Iio (1 / 6) from this.exists.elim fun q h => ⟨T q, on q, h⟩
  simp only [eventually_all]
  rintro yes D ⟨κ, _, _, P, o, e, c, hV, rfl, ye, AB⟩
  obtain ⟨v, u, p, law, s, var⟩ := exists_grading M c
  let one (a : κ) (x : κ × Fin n) : ℝ := if x.1 = a then 1 else 0
  have b (a) : below n (if · = a then n else 0) = one a := by ext x; by_cases h : x.1 = a <;> simp [below, one, h]
  have l (a ν : κ) : (if ν = a then n else 0) ≤ n := by split_ifs <;> simp
  have vo : one o ⬝ᵥ v = V := by rw [← b, var _ (l o)]; simpa [apply_ite (P _), apply_ite Var.H, c.zero]
  have D : ⨆ ν, P ν (if ν = e then n else 0) = P e n :=
    le_antisymm (iSup_le fun ν => by split_ifs with h <;> simp [h, c.zero]) (le_iSup_of_le e (by simp))
  have W := weighs_state M p law hβ hw (fun _ => P e n) (fun _ => one e) fun _ _ => by simpa only [b, D] using s _ (l e)
  rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ (by positivity)] at W
  let g (x : κ × Fin n → ℝ) := Sum.elim (fun i : Fin n => below n (fun _ => i) ⬝ᵥ x) fun i : Fin n => below n (if · = o then i + 1 else i) ⬝ᵥ x
  have t := lim g (by
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, AB]
    exacts [s _ fun _ => i.2.le, s _ fun _ => by split_ifs <;> omega]) W
  have z : ∑ i : Fin n, (below n (if · = o then i + 1 else i) - below n fun _ => i) = one o := by
    ext x
    rw [Finset.sum_apply]
    by_cases h : x.1 = o
    · simp only [Pi.sub_apply, below, one, h, ite_true]
      rw [Fin.sum_univ_eq_sum_range fun i => (if x.2.1 < i + 1 then (1 : ℝ) else 0) - if x.2.1 < i then 1 else 0,
        sum_range_sub fun i => if x.2.1 < i then (1 : ℝ) else 0]
      simp
    · simp [below, one, h]
  rw [law, show g ⁻¹' E = {x | β * V / 2 ≤ one o ⬝ᵥ x} by simp only [← z, sum_dotProduct, sub_dotProduct]; rfl] at t
  have m : MeasurableSet {x | β * V / 2 ≤ one o ⬝ᵥ x} := measurableSet_le measurable_const (by unfold dotProduct; fun_prop)
  have f (r : ℝ) : form v (β • one e + r • one o) - form v (β • one e) = (r ^ 2 + if e = o then 2 * β * r else 0) * V := by
    simp only [← vo, form, dotProduct, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one]; split_ifs <;> first | ring1 | grind only
  cases yes
  · refine t.eventually_lt_const (integral_tilt_le p ((β / 2) • one o) (k := β / 2 * (β * V / 2)) m (fun x l => by simpa [hβ] using l) ?_)
    rw [f, ite_eq_right (by simpa using ye)]; linarith
  · have a := integral_tilt_le p (c := β • one e) (-(β / 2) • one o) (k := -(β / 2) * (β * V / 2)) m.compl
      (fun x l => by simpa [hβ] using le_of_not_ge (α := ℝ) (Set.notMem_of_mem_compl l))  (by rw [f, ite_eq_left (ye.1 rfl)]; linarith)
    have b := integral_add_compl m W.2
    rw [W.total, law] at b
    exact t.eventually_const_lt (by linarith)

end RamanujanBound.Labels.Digits
