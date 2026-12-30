import Gln.GaussianModel.QuaternionForms.Galois.DirectIntegral
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed

noncomputable section
namespace QuaternionForms.Periods
open GaussianFoundations GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology
open GaussianFoundations.Galois (SubField SitedFieldEmbedding)
variable {k E T : Type} [OpField k] [OpField E] [MeasurableSpace T] {Λ : Lin} [Tensor Λ] [Complete Λ]

theorem hasIntegral_graph [Products Λ] {u : Label (Op Λ) T} {b : T → Op Λ} (h : u.Integrand b) :
    u.events.HasIntegral (fun t => (b t).graph) (u.directIntegral₂ b).graph := by
  have ind {x : Op Λ} (p : x ⫫ u) (V) : Indep x.graph (u.events V) := by
    obtain ⟨S, l, r⟩ := (Label.apply_apart (B := V) p.symm).symm
    exact On.indep_compl (Op.lies_iff.1 l) (Class.map _ (Op.lies_iff.1 r))
  obtain ⟨s, a, -⟩ := h.exists_approx
  have i : u.events.HasIntegral (fun t => (b t).graph) _ :=
    ⟨⟨Op.continuous_graph.comp_stronglyMeasurable h.measurable, fun t => ind (h.apart.apply t)⟩, rfl⟩
  refine ⟨i.1, tendsto_nhds_unique (i.tendsto_sum (C := fun n => (s n).map Op.graph) (fun n t => ind (a.apart n t))
    fun t => (Op.continuous_graph.tendsto _).comp (a.tendsto t)) (((Op.continuous_graph.tendsto _).comp (h.tendsto a)).congr fun n => .symm ?_)⟩
  refine eq_of_le_of_rk_le ((Galois.Label.sum_le_iff _).2 fun t v m => ?_) ?_
  · have e : (s n).map Op.graph ⁻¹' {(s n).map Op.graph t} = s n ⁻¹' {s n t} := by ext; simp
    have g (x : Op Λ) : v ∈ x.graph ↔ x (v (.inl ())) = v (.inr ()) :=
      Iff.trans (by rw [Lin.Sub.Rel, Sum.elim_comp_inl_inr]) (Op.rel_graph (x := x) (v := v ∘ .inl) (w := v ∘ .inr))
    rw [e, Lin.Sub.mem_inf, Lin.Sub.mem_pow] at m
    have f := (Op.mem_range_idem (u.idem _)).1 (m.2 (.inl ()))
    have q := Label.Riemann.mul_sum (u := u) (s := s n) ((s n).measurableSet_fiber (s n t)) fun _ => id
    rw [(Label.Riemann.commute (a.apart n) _).eq, (Label.apply_apart (a.apart n t).symm).commute.eq] at q
    exact (g _).2 (Eq.trans (by simpa [f] using congr($q (v (.inl ())))) ((g (s n t)).1 m.1))
  · rw [Galois.Label.rk_sum _ fun t => ind (a.apart n t)]; simp

variable [AlgClosed k] (c : k →ₒ E)

theorem isClosure_range : Galois.IsClosure c.toLin.range c.toLin.range := by
  refine Nullstellensatz.Imaginaries.isClosure_range Products.out.rich (fun F g ι _ X => ?_) _
  obtain ⟨Y, -, e⟩ := (algClosed_op.1 (.of_surjective (toOp_surjective (R := k)))).2 F.Ω F.j ⊤ g.top (X := X) trivial
  exact ⟨Y, e⟩

theorem mem_of_continuous [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [BorelSpace T] {u : Label E T} {b : T → E}
    (full : u.law.IsOpenPosMeasure) (h : Continuous b) (p : b ⫫ u) (m : u.directIntegral₂ b ∈ range c) (t : T) : b t ∈ range c := by
  have i : u.Integrand b := ⟨h.stronglyMeasurable, p⟩
  have j := hasIntegral_graph (i.image (toOp E))
  rw [← i.map_directIntegral] at j
  obtain ⟨S, l, r⟩ := p.symm
  let A t := (toOp E (b t)).graph
  have roots : c.toLin.range.IsRoots (range A) := ⟨⟨(u.image (toOp E)).events, full⟩, A, by fun_prop, by simp [A],
    .of_hasIntegral (U := S) (Label.events_in.2 fun V => Op.lies_iff.1 ((toOp E).lies_iff.2 (l.of fun g e => congr($e V))))
      (fun t => Op.lies_iff.1 ((toOp E).lies_iff.2 (r.apply t))) j (c.range_toLin.2 m), rfl⟩
  have mem t : (c.toLin.range ⊔ ⨆ t, .single (A t) : SubField (lin E)) (A t) :=
    SubField.sup_right (SubField.mem_iSup (F := fun t => .single (A t)) t (SubField.single_self _))
  exact c.range_toLin.1 ((isClosure_range c).le (SubField.Splits.isGaloisExt ⟨le_sup_left, fun F l k => sup_le l (iSup_le fun t =>
    SubField.single_le.2 (k roots (forall_mem_range.2 mem) _ ⟨t, rfl⟩))⟩ (Products.out.packings.image _)) (mem t))

theorem ae_mem_range {u : Label E T} {b : T → E} {S : Set E} (h : u.Integrand b) (s : IsCompact S) (r : ∀ t, b t ∈ S) (m : u.directIntegral₂ b ∈ range c) :
    ∀ᵐ t ∂u.law, b t ∈ range c := by
  classical
  borelize E
  obtain ⟨U, l, o⟩ := h.apart.symm.exists_countable
  let C := S ∩ lying E U
  have : CompactSpace C := isCompact_iff_compactSpace.1 (s.inter_right (isClosed_lying U))
  let g t : C := ⟨b t, r t, o.2.apply t⟩
  have mg : Measurable g := h.measurable.measurable.subtype_mk
  let R := (u.law.map g).support
  have cl : IsClosed R := Measure.isClosed_support
  have : CompactSpace R := isCompact_iff_compactSpace.1 cl.isCompact
  have ae : ∀ᵐ t ∂u.law, g t ∈ R := ae_of_ae_map mg.aemeasurable Measure.support_mem_ae
  obtain ⟨t₀, m₀⟩ := ae.exists
  let f t : R := ⟨if g t ∈ R then g t else g t₀, by split <;> assumption⟩
  have mf : Measurable f := (Measurable.ite (mg cl.measurableSet) mg measurable_const).subtype_mk
  have eq : ∀ᵐ t ∂u.law, (f t).1 = g t := ae.mono fun t m => by simp [f, m]
  have p : (fun x : R => x.1.1) ⫫ u := Apart.symm ⟨Uᶜ, o.1, by
    rw [compl_compl]; exact (lies_iff l).2 fun g e => funext fun x => Lies.fixed x.1.2.2 e⟩
  have cont : Continuous fun x : R => x.1.1 := by fun_prop
  have i : u.Integrand fun t => (f t).1.1 := ⟨cont.stronglyMeasurable.comp_measurable mf, p.of fun _ e => funext fun t => congrFun e (f t)⟩
  have := mem_of_continuous c (u := u.map f mf) ⟨?_⟩ cont (by apart) ?_
  · exact eq.mono fun t e => by simpa only [e] using this (f t)
  · rintro _ ⟨V, op, rfl⟩ ⟨x, y⟩ z
    refine ((Measure.mem_support_iff_forall _).1 x.2 V (op.mem_nhds y)).ne' ?_
    rw [Label.law_map, Measure.map_apply mf (measurable_subtype_coe op.measurableSet)] at z
    rw [Measure.map_apply mg op.measurableSet, ← z]
    exact measure_congr (eq.mono fun t e => congr($e.symm ∈ V))
  · convert m using 1
    rw [Label.Integrand.directIntegral_map cont.stronglyMeasurable p, ← sub_eq_zero, ← i.directIntegral_sub h, ← norm_eq_zero, (i.sub h).norm_directIntegral]
    exact integral_eq_zero_of_ae (eq.mono fun t e => by simp [e, g])

end QuaternionForms.Periods
