import Gln.GaussianModel.Foundations.Galois.Label.JointLabel

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory ProbabilityTheory Filter Topology Set

theorem exists_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ∀ x, μ {x} = 0) : ∃ f : ℝ → unitInterval, Measurable f ∧ μ.map f = volume := by
  have c : Continuous (cdf μ) := continuous_iff_continuousAt.2 fun x => by
    rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
    exact ((cdf μ).mono.leftLim_le le_rfl).antisymm (by simpa [measure_cdf, n] using (cdf μ).measure_singleton x)
  let f x : unitInterval := ⟨cdf μ x, cdf_nonneg .., cdf_le_one ..⟩
  have m : Measurable f := (c.subtype_mk _).measurable
  refine ⟨f, m, Measure.ext_of_Iic _ _ fun t => ?_⟩
  rw [Measure.map_apply m measurableSet_Iic, unitInterval.volume_Iic]
  change μ {x | cdf μ x ≤ t} = _
  obtain e | l := t.2.2.eq_or_lt; · simp [e, cdf_le_one]
  obtain e | e := {x | cdf μ x ≤ t}.eq_empty_or_nonempty
  · rw [e, measure_empty, ENNReal.zero_eq_ofReal]
    exact ge_of_tendsto' (tendsto_cdf_atBot μ) fun x => le_of_not_ge fun h => e.subset h
  obtain ⟨b, h⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt l).exists
  obtain ⟨x, g⟩ : ∃ x, IsGreatest {x | cdf μ x ≤ t} x :=
    ⟨_, (isClosed_le c continuous_const).isGreatest_csSup e ⟨b, fun x k => ((cdf μ).mono.reflect_lt (lt_of_le_of_lt k h)).le⟩⟩
  rw [show {x | cdf μ x ≤ t} = Iic x from subset_antisymm (fun _ h => g.2 h) fun y h => ((cdf μ).mono h).trans g.1, ← ofReal_cdf]
  exact congrArg _ (le_antisymm g.1 (ge_of_tendsto (c.continuousWithinAt (s := Ioi x) (x := x))
    (eventually_nhdsWithin_of_forall fun y h => le_of_not_ge fun k => (g.2 k).not_gt h)))

variable {L : Lin} [Tensor L] {k : SubField L} {R : Set Site}

theorem SubField.HasPackings.exists_coin (p : k.HasPackings) (c : R.Countable) :
    ∃ b : Label L Bool, b.In k.toClass ∧ b.In (On Rᶜ) ∧ ∀ t, rk (b {t}) = 2⁻¹ := by
  obtain ⟨Φ, q, m⟩ := p Bool
  let X (t : Bool) : L.Sub Bool := ker (.pull fun _ : Unit => t)
  have i t : Indep (X t) Φ := (Apart Φ).comap (Apart Φ).bot
  have r t : rk (pack Φ (X t)) = 2⁻¹ := by
    have : (⊤ : L.Sub Bool).map (.pull fun _ : Unit => t) = ⊤ := top_unique fun x _ => ⟨fun _ => x (), trivial, by simp⟩
    rw [q.rk_pack (i t), rk_comap, this]; norm_num
  have : X true ⊔ X false = ⊤ := top_unique fun x _ => mem_sup_iff_sub.2 ⟨fun t => bif t then 0 else x t, by simp [X, funext_iff]⟩
  obtain ⟨b, e⟩ := Label.exists_of_finite (fun t => pack Φ (X t)) (by simp [← q.packs.pack_sup (i _).base (i _).base, this, q.packs.pack_top])
    (by simp [r])
  obtain ⟨S, cS, o⟩ := b.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint cS c
  exact ⟨b.image (perm g), .perm_mem (Label.in_of_finite fun t => e t ▸ k.pack m (k.comap k.bot)) g, (o.copy g).subset d.subset_compl_left,
    by simp only [Label.image_apply, Emb.rk_eq, e, r, implies_true]⟩

variable [Complete L]

theorem SubField.HasPackings.exists_atomless (p : k.HasPackings) : ∃ u : Label L (ℕ → Bool), u.In k.toClass ∧ ∀ x, u.law {x} = 0 := by
  let D (n : ℕ) (V : Set (ℕ → Bool)) := ∀ x y, (∀ i < n, x i = y i) → (x ∈ V ↔ y ∈ V)
  have cl {n V} (h : D n V) : IsClosed V := ⟨isOpen_iff_forall_mem_open.2 fun x m =>
    ⟨PiNat.cylinder x n, fun y e => (h y x e).not.2 m, PiNat.isOpen_cylinder .., PiNat.self_mem_cylinder x n⟩⟩
  have cyl x n : D n (PiNat.cylinder x n) := by simp +contextual [D, PiNat.mem_cylinder_iff]
  have step n (w : {w : Label L (ℕ → Bool) // w.In k.toClass}) : ∃ w' : {w : Label L (ℕ → Bool) // w.In k.toClass},
      (∀ V, D n V → w'.1 V = w.1 V) ∧ ∀ x, rk (w'.1 (PiNat.cylinder x (n + 1))) = rk (w.1 (PiNat.cylinder x n)) * 2⁻¹ := by
    obtain ⟨S, c, o⟩ := w.1.exists_on
    obtain ⟨b, m, o', r⟩ := p.exists_coin c
    have i V V' : Indep (w.1 V) (b V') := On.indep_compl (o V) (o' V')
    refine ⟨⟨(w.1.prod b i).map (fun p => Function.update p.1 n p.2) measurable_update', (w.2.prod i m k.closed).map⟩, fun V h => ?_, fun x => ?_⟩
    · conv_rhs => rw [← w.1.prod_fst b i (m := measurable_fst)]
      simp only [Label.map_apply _ (cl h).measurableSet]
      exact congrArg _ (Set.ext fun p => h _ _ fun j l => by simp [l.ne])
    · rw [Label.map_apply _ (cl (cyl _ _)).measurableSet, ← r (x n), w.1.rk_eq (cl (cyl _ _)).measurableSet, b.rk_eq .of_discrete,
        ← measureReal_prod_prod, ← w.1.law_prod b i, ← Label.rk_eq _ ((cl (cyl _ _)).measurableSet.prod .of_discrete)]
      congr 2; ext; simp only [mem_preimage, PiNat.mem_cylinder_iff, Nat.forall_lt_succ_right, Set.mem_prod]; grind
  choose next same half using step
  obtain ⟨b, m, -⟩ := p.exists_coin countable_empty
  let w (n : ℕ) : {w : Label L (ℕ → Bool) // w.In k.toClass} := n.rec ⟨b.map fun _ _ => true, m.map⟩ next
  let 𝒜 := {V | ∀ᶠ n in atTop, D n V}
  have mem {n V} (h : D n V) : V ∈ 𝒜 := (eventually_ge_atTop n).mono fun j l x y e => h x y fun i k => e i (k.trans_le l)
  have meas {V} (h : V ∈ 𝒜) : MeasurableSet V := (cl (Eventually.exists h).choose_spec).measurableSet
  have ex V (h : V ∈ 𝒜) : ∃ X, ∀ᶠ n in atTop, (w n).1 V = X := by
    obtain ⟨N, h⟩ := eventually_atTop.1 h
    exact ⟨(w N).1 V, eventually_atTop.2 ⟨N, Nat.le_induction rfl fun n l e => (same n _ V (h n l)).trans e⟩⟩
  choose! e E using ex
  have a : IsSetAlgebra 𝒜 := ⟨by simp [𝒜, D], fun V h => Eventually.mono h fun n h x y e => (h x y e).not,
    fun V W h k => (Eventually.and h k).mono fun n h x y e => (h.1 x y e).or (h.2 x y e)⟩
  have gen : (inferInstance : MeasurableSpace (ℕ → Bool)) = .generateFrom 𝒜 := by
    refine le_antisymm (iSup_le fun n => ?_) (MeasurableSpace.generateFrom_le fun _ => meas)
    rintro _ ⟨V, -, rfl⟩; exact .basic _ (mem (n := n + 1) fun x y e => by simp [e n])
  obtain ⟨u, h⟩ := Label.exists_of_compact a gen e
    (fun V v W h => let ⟨n, x, y, z⟩ := ((E V v).and ((E W h).and (E _ (a.union_mem v h)))).exists; x ▸ y ▸ z ▸ (w n).1.union (meas v) (meas h))
    (fun V v W h => let ⟨n, x, y, z⟩ := ((E V v).and ((E W h).and (E _ (a.inter_mem v h)))).exists; x ▸ y ▸ z ▸ (w n).1.inter (meas v) (meas h))
    (by simpa [eq_comm] using (E _ a.empty_mem).exists) (by simpa [eq_comm] using (E _ a.univ_mem).exists)
    fun V v ε p => ⟨V, v, cl (Eventually.exists v).choose_spec, by simp [p.le]⟩
  have inK {V} (v : V ∈ 𝒜) : k (u V) := let ⟨n, x⟩ := (E V v).exists; h V v ▸ x ▸ (w n).2 V
  refine ⟨u, u.in_of_generators gen k.closed fun V v => ⟨inK v, inK (a.compl_mem v)⟩, fun x => ?_⟩
  rw [← u.eq_bot_iff (.singleton x), ← rk_eq_zero]
  refine (rk_nonneg _).antisymm' (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)) fun n => ?_)
  have r n : rk ((w n).1 (PiNat.cylinder x n)) = 2⁻¹ ^ n := by
    induction n with
    | zero => simp
    | succ n q => rw [pow_succ, ← q]; exact half ..
  obtain ⟨N, l, q⟩ := ((eventually_ge_atTop n).and (E _ (mem (cyl x n)))).exists
  have : ∀ N, n ≤ N → (w N).1 (PiNat.cylinder x n) = (w n).1 (PiNat.cylinder x n) :=
    Nat.le_induction rfl fun N l e => (same N _ _ fun y z e => cyl x n y z fun i k => e i (k.trans_le l)).trans e
  rw [← r, ← this N l, q, ← h _ (mem (cyl x n))]
  exact rk_mono (u.mono (cl (cyl x n)).measurableSet (by simp))

theorem SubField.HasPackings.exists_label (p : k.HasPackings) {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] (c : R.Countable) :
    ∃ (a : Label L T) (S : Set Site), a.law = μ ∧ a.In k.toClass ∧ S.Countable ∧ Disjoint R S ∧ a.In (On S) := by
  have := μ.nonempty_of_neZero
  obtain ⟨u, m, n⟩ := p.exists_atomless
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (ℕ → Bool)
  obtain ⟨f, hf, q⟩ := exists_uniform (u.map e he.measurable).law fun x => by
    rw [Label.law_map, he.map_apply]
    obtain h | ⟨y, h⟩ := (subsingleton_singleton (a := x) |>.preimage he.injective).eq_empty_or_singleton <;> simp [h, n]
  obtain ⟨g, hg, r⟩ := μ.exists_measurable_map_eq
  obtain ⟨S, cS, o⟩ := u.exists_on
  obtain ⟨π, d⟩ := Site.exists_disjoint cS c
  exact ⟨(((u.image (perm π)).map e he.measurable).map f).map g, _, by rw [← r, ← q]; rfl, (m.perm_mem π).map.map.map, cS.image π, d,
    (o.copy π).map.map.map⟩

end GaussianFoundations.Galois
