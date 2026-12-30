import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Defs
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Grading.RefinementLimit
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.Main
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Main
import Gln.GaussianModel.RationalPoints.Construction.Reading.LabelledGrading

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology MeasureTheory Galois Poincare
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {I I' : Type} {𝒰 : Ultrafilter I}

section
variable {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {W₀ W : Stages c U I} {D : Degeneration W₀ W}

theorem Degeneration.Framed.repeated {𝒰' : Ultrafilter I'} {f} (h : D.Framed 𝒰) (t : Tendsto f 𝒰' 𝒰) : (D.repeated f).Framed 𝒰' :=
  let ⟨⟨i, A, a⟩, j, B, b⟩ := h
  ⟨⟨fun _ => i _, A, a.size.comp t, a.moments.imp fun _ h q p => t.eventually (h q p)⟩,
    fun _ => j _, B, b.size.comp t, b.moments.imp fun _ h q p => t.eventually (h q p)⟩

theorem Degeneration.Framed.ofChains (h : D.Framed 𝒰) {C : I' → W.Chain} (keeps : ∀ m, (C m).Keeps 𝒰) {N} (ends) (𝒱) :
    (Refinement.ofChains C N ends).Framed (D.repeated _root_.Prod.snd) (iterated 𝒱 𝒰) := by
  obtain ⟨i, B, size, g, h⟩ := h.right
  refine ⟨fun n p x => have o := i n.2 p.1 x; have l := (Refinement.ofChains C N ends).between n p
    ⟨o.outer, (W.graded C N n p).subq x, o.bot_le.trans l.1, l.2.trans o.le_top, o.on_bot, (W.graded C N).on_lo n p, (W.graded C N).on_hi n p, o.on_top⟩,
    B, (size.comp tendsto_snd_iterated).congr fun ⟨m, n⟩ => .trans ?_ ((C m).size_eq (N m) 1 n).symm, (1 + (1 : NNReal) : ℝ) • g,
    fun q d => eventually_iterated.2 (.of_forall fun m => ?_)⟩
  · rw [NNReal.coe_one, one_mul]
    exact (W n).sum_congr fun j => by rw [(ends m n j).1, (ends m n j).2, excess_of_ge₂ (W n j).lo_le_hi]; rfl
  obtain ⟨q', d', keeps⟩ := keeps m (N m) 1 q d
  filter_upwards [keeps, h q' d'] with n keeps ⟨E, good, size, moments, same⟩
  obtain ⟨E', f, i, e⟩ := keeps E good.weaklyRegularCover_of_good
  exact ⟨E', ⟨f.toSmall, i.regular good.regular, f.on, f.centre⟩, i.size.trans_le (by simpa), i.moments moments,
    fun p => ⟨(e p).1.trans (same p.1).1, (e p).2.trans (same p.1).2⟩⟩

end

variable {k : Type} [Field k] [Ground k] [Uncountable k] [Module k L.M] [Scalars k L] [c.Equipped k] {E : Type} [AddCommGroup E] [Module ℝ E]
  [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {W₀ W : Stages c (_root_.Fin 2 → E) I} [Unbounded (𝒰 : Filter I)]

theorem Link.exists_graded {R₀ : W₀.Marked k 𝒰} {R : W.Marked k 𝒰} {x v e} (D : Link R₀ R x v e) (framed : D.Framed 𝒰) {y₀ : FlatSheafReading Unit R₀.sheaf}
    {y : FlatSheafReading Unit R.sheaf} {m} (test : y₀.Testable y R₀.label R.label D.spec m)
    (neutral : ∀ H j x, R₀.sheaf.Neutral x (y₀.div H fun p => line (p j))) (u : E) :
    ∃ (𝒰' : Ultrafilter (ℕ × I)) (_ : Unbounded (𝒰' : Filter (ℕ × I))) (W₀' W₁ W' : Stages c (_root_.Fin 2 → E) (ℕ × I)) (R₀' : W₀'.Marked k 𝒰')
      (R₁ : W₁.Marked k 𝒰') (R' : W'.Marked k 𝒰') (D' : Link R₀' R₁ x v e) (G : Regrading R₁ R') (y₀' : FlatSheafReading Unit R₀'.sheaf)
      (y₁ : FlatSheafReading Unit R₁.sheaf) (y' : FlatSheafReading Unit R'.sheaf) (η₀ η : _),
      D'.Framed 𝒰' ∧ G.Framed D'.toDegeneration 𝒰' ∧ R₀'.label.law = R₀.label.law ∧ R₁.label.law = R.label.law ∧
        y₀'.Testable y₁ R₀'.label R₁.label D'.spec m ∧ y₁.Induces G.spec.toLax y' ∧ y₀'.Labelled u η₀ ∧ η₀.law = .dirac 0 ∧ y'.Labelled u η ∧
        y'.eta 1 1 ⊤ u = y.eta 1 1 ⊤ u ∧ W₁.sites = W.sites := by
  obtain ⟨𝒢, -, main⟩ := y.exists_gradings (R.gives.isFlat D.flat.choose_spec) u
  choose C keeps tends ends using fun m => R.gives.exists_exact (Curve.Equipped.swaps k) (𝒢 m)
  have t := tendsto_snd_iterated (𝒱 := hyperfilter ℕ) (𝒰 := 𝒰)
  obtain ⟨R₀', φ₀, r₀⟩ := R₀.exists_repeats D.flat₀.choose_spec t
  obtain ⟨R₁, φ, r⟩ := R.exists_repeats D.flat.choose_spec t
  obtain ⟨gr, -, to_gr⟩ := (D.repeated _root_.Prod.snd).exists_gr R₀'.limit R₁.limit
  have := r₀.scalars; have := r.scalars
  obtain ⟨y₀', i₀⟩ := y₀.exists_induces (fun _ => .of_emb φ₀ _) (fun h => (r₀.ht_le h).1) r₀.neutral
  obtain ⟨y₁, i⟩ := y.exists_induces (fun _ => .of_emb φ _) (fun h => (r.ht_le h).1) r.neutral
  have framed' := framed.ofChains keeps ends (hyperfilter ℕ)
  obtain ⟨R', G, same, -⟩ := (Refinement.ofChains C _ ends).exists_regrading R₁ framed'.choose_spec.choose_spec.isFlat
  obtain ⟨γ, induced⟩ := Stages.exists_graded tends R'.gives
  obtain ⟨y', η, i', labelled, height⟩ := main _ Nat.hyperfilter_le_atTop _ _ γ (R'.gives.isFlat G.flat.choose_spec)
  refine ⟨_, inferInstance, _, _, _, R₀', R₁, R', ⟨D.repeated _root_.Prod.snd, D.flat₀.imp fun _ h => h.repeated t, D.flat.imp fun _ h => h.repeated t,
    r₀.chern ▸ D.centred₀.repeated t, r.chern ▸ D.centred.repeated t, gr, (to_gr ·)⟩, G, y₀', y₁, y', Carry.const _ 0, η, framed.repeated t, same ▸ framed',
    by simp [r₀.label], by simp [r.label], ?_, fun H _ _ A => ?_, FlatSheafReading.labelled_zero (fun H j x => by rw [i₀ H]; exact r₀.neutral (neutral H j x)) u,
    rfl, labelled, height, rfl⟩
  · rw [r₀.label, r.label]
    exact test.induces i₀ i (fun _ => r₀.neutral) (fun _ => r.neutral) fun Y =>
      let ⟨_, t⟩ := R₀.limit.exists_to Y; (to_gr (r₀.lim t)).unique (r.lim (D.to_gr t))
  · obtain ⟨X, t⟩ := R.limit.exists_to (y.div H A)
    have k := G.to_gr (r.lim t)
    rw [same] at k
    rw [i' H, i H]; exact (induced fun _ _ => t).unique k

end GaussianFoundations.Points.Construction.Flat.Stages
