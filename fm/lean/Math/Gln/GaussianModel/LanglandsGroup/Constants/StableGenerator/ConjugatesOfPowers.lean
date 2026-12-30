import Gln.GaussianModel.LanglandsGroup.Constants.StableGenerator.Defs
import Gln.GaussianModel.Foundations.Galois.NormalBasis.Frame

namespace LanglandsGroupTheory.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Galois.Action Lin.Sub Filter Topology Set Metric MeasureTheory

variable {L : Lin} [Tensor L] [Complete L] {G : Type*} [Group G] [MetricSpace G] {ρ : Action G L} {ι κ : Type} [Finite ι] [Finite κ]
  {A : L.Sub ι} {Φ : L.Sub (ι ⊕ Unit)} {T : Set Site} {π : ℕ → Equiv.Perm Site} {δ ε : ℝ}

theorem rk_span_pack {Ψ : L.Sub (ι ⊕ κ)} {Q} (p : Packs Ψ Q) (m : ρ.fixed Ψ) (i : Indep A Q) (V) :
    rk (ρ.span V (pack Ψ A)) = rk (ρ.span V A) * rk Q := by
  obtain ⟨S, o, q⟩ := i
  rw [← ρ.map_span (f := pack Ψ) continuous_pack o p.pack_bot (fun _ _ x y => p.pack_sup ⟨S, x, q⟩ ⟨S, y, q⟩) (by simp [ρ.fixed_apply.1 m]),
    p.rk_pack ⟨S, ρ.on_span o, q⟩]

theorem exists_isPower (p : IsPacking Φ) (m : ρ.fixed Φ) (i : Indep A Φ) (c : Copies ∅ T π) (a : On T A) (o : On T Φ) (s : Finset ℕ)
    {Y : L.Sub κ} (y : IsPower A Y) (off : ∀ n ∈ s, On (π n '' T)ᶜ Y) : ∃ (μ : Type) (_ : Finite μ) (X : L.Sub μ) (r : ℝ), IsPower A X ∧
      ∀ V, rk (ρ.span V (Y ⊓ (power π s (pack Φ A)).pow κ)) = rk (ρ.span V X) * r := by
  induction s using Finset.induction_on generalizing κ with
  | empty => exact ⟨κ, ‹_›, Y, 1, y, by simp [power]⟩
  | insert n s new ih =>
    have far k (h : k ∈ s) := c.pairwise (ne_of_mem_of_not_mem h new)
    have y' := off n (by simp)
    have o' := On.image o (π n)
    have i₁ : Indep Y (perm (π n) Φ) := (On.indep_compl o' y').symm
    have i₂ := i.perm (π n)
    have i₃ : Indep (power π s (pack Φ A)) (perm (π n) Φ) := On.indep (on_power ((On T).pack o a)) o' (disjoint_iUnion₂_left.2 far)
    obtain ⟨μ, _, X, r, x, e⟩ := ih (y.tens (.copy (π n)) (On.indep_compl (On.image a _) y').symm) fun k h =>
      Class.tens _ (off k (by simp [h])) (On.compl (On.image a _) (far k h))
    refine ⟨μ, ‹_›, X, r * rk (packBase (perm (π n) Φ)), x, fun V => ?_⟩
    have q := (p.perm (π n)).along κ
    rw [← mul_assoc, ← e, ← rk_span_pack q (ρ.fixed.packAlong (ρ.fixed.perm_mem _ m)) (Indep.base (by indep)),
      q.pack_inf_pow (Indep.of_apart (Class.packAlong _ i₃.symm.apart)), (p.perm _).pack_tens i₁]
    simp [power, pow_inf, inf_assoc]

variable [IsTopologicalGroup G] [CompactSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

theorem exists_separated {A : L.Sub Unit} (t : ρ.Tame A) (n : A ≠ ⊥) (l : ∀ g, ρ g A = A → g = 1) (c : Copies ∅ T π) (o : On T A) (d : 0 < δ) :
    ∃ s, ∀ V V', (∀ g ∈ V, ∀ g' ∈ V', δ ≤ dist g g') → rk (ρ.span V (power π s A) ⊓ ρ.span V' (power π s A)) ≤ δ * rk (power π s A) := by
  classical
  have d5 : 0 < δ / 5 := by positivity
  obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun c : G => closedBall c (δ / 5)) fun _ => closedBall_mem_nhds _ d5
  let U (a : Set s) := ⋃ c ∈ a, closedBall c.1 (δ / 5)
  have compact a : IsCompact (U a) := a.toFinite.isCompact_biUnion fun _ _ => isCompact_closedBall ..
  have : ∀ᶠ m in atTop, ∀ a b, (∀ g ∈ U a, ∀ g' ∈ U b, ρ g A ≠ ρ g' A) →
      rk (ρ.span (U a) (power π (.range m) A) ⊓ ρ.span (U b) (power π (.range m) A)) ≤ δ * rk A ^ m := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => eventually_imp_distrib_left.2 fun h => ?_
    obtain ⟨t, ⟨C, h⟩, t0, t1⟩ := ((separates c o t n (compact a) (compact b) h).and (Ioo_mem_nhdsLT one_pos)).exists
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1).const_mul C).eventually_le_const (u := δ) (by simpa)] with m l
    have := rk_nonneg A
    grw [h, Finset.card_range, mul_pow, ← mul_assoc, l]
  obtain ⟨m, h⟩ := this.exists
  refine ⟨.range m, fun V V' far => ?_⟩
  have sub (V : Set G) : V ⊆ U {c | ∃ g ∈ V, dist g c ≤ δ / 5} := fun g m =>
    let ⟨c, k, d⟩ := mem_iUnion₂.1 (cover.ge (mem_univ g)); mem_iUnion₂.2 ⟨⟨c, k⟩, ⟨g, m, d⟩, d⟩
  rw [rk_power c o, Finset.card_range]
  refine (rk_mono (inf_le_inf (ρ.span_mono (sub V) le_rfl) (ρ.span_mono (sub V') le_rfl))).trans (h _ _ fun g a g' b e => ?_)
  obtain ⟨c, ⟨v, hv, _⟩, a⟩ := mem_iUnion₂.1 a
  obtain ⟨c', ⟨v', hv', _⟩, b⟩ := mem_iUnion₂.1 b
  obtain rfl := mul_inv_eq_one.1 (l (g * g'⁻¹) (by simp [mul_apply, e]))
  rw [mem_closedBall] at a b
  linarith [far v hv v' hv', dist_triangle4 v c c' v', dist_triangle c.1 g c', dist_comm v' c', dist_comm g c]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem exists_even (packings : ρ.fixed.HasPackings) (t : ρ.Tame A) (n : A ≠ ⊥) (l : ∀ g, ρ g A = A → g = 1) (e : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ), IsPower A X ∧ 0 < rk (ρ.span univ X) ∧
      ∀ V, rk (ρ.span V X) / rk (ρ.span univ X) ≤ μ.real (cthickening ε V) + ε := by
  have : Nonempty ι := not_isEmpty_iff.1 fun _ => n (bot_unique fun _ _ => mem_bot.2 (Subsingleton.elim ..))
  obtain ⟨Φ, p, m, i⟩ : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ ρ.fixed Φ ∧ Indep A Φ :=
    let ⟨Φ, p, m⟩ := packings ι; let ⟨π, i⟩ := exists_indep A Φ; ⟨_, p.perm π, ρ.fixed.perm_mem π m, i⟩
  have act g : ρ g (pack Φ A) = pack Φ (ρ g A) := by simp [ρ.fixed_apply.1 m]
  have tame : ρ.Tame (pack Φ A) := fun ε q => by
    obtain ⟨O, m, r⟩ := t.exists_nhds (mul_pos q (Nat.cast_pos.2 (Nat.card_pos (α := ι))))
    refine ⟨pack Φ (ρ.span O A), ?_, mem_of_superset m fun g m => (act g).trans_le (pack_mono (ρ.le_span m))⟩
    grw [p.rk_pack i, p.rk_pack (i.imp fun _ o => ⟨ρ.on_span o.1, o.2⟩), r]; simp [add_div, Nat.card_pos.ne']
  have ne : pack Φ A ≠ ⊥ := fun z => by simpa [z, n, Nat.card_pos.ne'] using (p.rk_pack i).symm
  obtain ⟨T, cT, a, o⟩ := Site.exists_large ((eventually_on A).and (eventually_on Φ))
  obtain ⟨π, c, -⟩ := exists_copies ℕ countable_empty cT cT (empty_disjoint _)
  obtain ⟨δ, d, uniform⟩ := Normal.exists_uniform μ e
  obtain ⟨s, far⟩ := exists_separated tame ne (fun g k => l g (by
    simpa [← act, k, Nat.card_pos.ne'] using (p.dist_pack (i.imp fun _ o => ⟨(ρ g).on o.1, o.2⟩) i).symm)) c ((On T).pack o a) d
  obtain ⟨κ, _, X, r, x, same⟩ := exists_isPower p m i c a o s .top fun _ _ => Class.top _
  simp only [top_inf_eq, pow_unit] at same
  have pos : 0 < rk (power π s (pack Φ A)) := rk_power c ((On T).pack o a) ▸ pow_pos (by simpa using rk_strictMono ne.bot_lt) _
  generalize power π s (pack Φ A) = P at *
  have le := rk_mono (ρ.self_le_span (A := P) (mem_univ _))
  replace pos := pos.trans_le le
  have near : Normal.NearAdditive δ fun V => rk (ρ.span V P) / rk (ρ.span univ P) := by
    refine ⟨fun _ _ l => by gcongr, by simp, div_self pos.ne', fun V V' => by grw [span_union, rk_sup_le, add_div],
      fun _ _ => by rw [rk_span_mul], fun {V V' U} a b h => ?_⟩
    have := rk_mono (ρ.span_mono (union_subset a b) (le_refl P))
    rw [span_union] at this; field_simp
    linarith [far V V' h, rk_sup_add_inf (ρ.span V P) (ρ.span V' P), mul_le_mul_of_nonneg_left le d.le]
  have z := mul_ne_zero_iff.1 (same _ ▸ pos.ne')
  exact ⟨κ, ‹_›, X, x, (rk_nonneg _).lt_of_ne' z.1, fun V => by simpa only [same, mul_div_mul_right _ _ z.2] using uniform _ near V⟩

end LanglandsGroupTheory.Powers
