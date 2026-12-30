import Gln.GaussianModel.Foundations.Galois.NormalBasis.SeparatingConjugates
import Gln.GaussianModel.Foundations.Galois.NormalBasis.NearlyHaar
import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main

noncomputable section
namespace GaussianFoundations.Galois.Action
open Lin.Sub Filter Topology Set Metric MeasureTheory
variable {L : Lin} [Tensor L] [Complete L] {G : Type*} [Group G] [MetricSpace G] {ρ : Action G L} {δ ε : ℝ} {O : Set G}

structure IsFrame [MeasurableSpace G] (ρ : Action G L) (μ : Measure G) (ε : ℝ) (P : L.Sub Unit) : Prop where
  large : 1 - ε ≤ rk (ρ.span univ P)
  small (V) : rk (ρ.span V P) ≤ μ.real (cthickening ε V) + ε

variable [IsTopologicalGroup G] [CompactSpace G]

theorem Faithful.exists_tame_unit (f : ρ.Faithful) (p : ρ.fixed.HasPackings) (h : O ∈ 𝓝 1) :
    ∃ A : L.Sub Unit, ρ.Tame A ∧ A ≠ ⊥ ∧ ∀ g, ρ g A = A → g ∈ O := by
  obtain ⟨ι, _, A, t, n, l⟩ := f.exists_tame h
  have : Nonempty ι := not_isEmpty_iff.1 fun _ => n (bot_unique fun _ _ => mem_bot.2 (Subsingleton.elim ..))
  obtain ⟨Φ, p, m, i⟩ : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ ρ.fixed Φ ∧ Indep A Φ :=
    let ⟨Φ, p, m⟩ := p ι; let ⟨π, i⟩ := exists_indep A Φ; ⟨_, p.perm π, ρ.fixed.perm_mem π m, i⟩
  have e g : ρ g (pack Φ A) = pack Φ (ρ g A) := by simp [ρ.fixed_apply.1 m]
  refine ⟨pack Φ A, fun ε q => ?_, fun z => ?_, fun g k => l g ?_⟩
  · obtain ⟨O, m, r⟩ := t.exists_nhds (mul_pos q (Nat.cast_pos.2 (Nat.card_pos (α := ι))))
    refine ⟨pack Φ (ρ.span O A), ?_, mem_of_superset m fun g m => (e g).trans_le (pack_mono (ρ.le_span m))⟩
    grw [p.rk_pack i, p.rk_pack (i.imp fun _ o => ⟨ρ.on_span o.1, o.2⟩), r]; simp [add_div, Nat.card_pos.ne']
  · simpa [z, n, Nat.card_pos.ne'] using (p.rk_pack i).symm
  · simpa [← e, k, Nat.card_pos.ne'] using (p.dist_pack (i.imp fun _ o => ⟨(ρ g).on o.1, o.2⟩) i).symm

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem Faithful.exists_separated (f : ρ.Faithful) (p : ρ.fixed.HasPackings) (d : 0 < δ) : ∃ X : L.Sub Unit, 0 < rk X ∧
    ∀ V V', (∀ g ∈ V, ∀ g' ∈ V', δ ≤ dist g g') → rk (ρ.span V X ⊓ ρ.span V' X) ≤ δ * rk X := by
  classical
  have d5 : 0 < δ / 5 := by positivity
  obtain ⟨A, t, n, l⟩ := f.exists_tame_unit p (ball_mem_nhds 1 d5)
  have pos : 0 < rk A := by simpa using rk_strictMono n.bot_lt
  obtain ⟨T, cT, o⟩ := exists_on A
  obtain ⟨π, c, -⟩ := exists_copies ℕ countable_empty cT cT (empty_disjoint _)
  obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun c : G => closedBall c (δ / 5)) fun _ => closedBall_mem_nhds _ d5
  let U (a : Set s) := ⋃ c ∈ a, closedBall c.1 (δ / 5)
  have compact a : IsCompact (U a) := a.toFinite.isCompact_biUnion fun _ _ => isCompact_closedBall ..
  have : ∀ᶠ m in atTop, ∀ a b, (∀ g ∈ U a, ∀ g' ∈ U b, ρ g A ≠ ρ g' A) →
      rk (ρ.span (U a) (power π (.range m) A) ⊓ ρ.span (U b) (power π (.range m) A)) ≤ δ * rk A ^ m := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => eventually_imp_distrib_left.2 fun h => ?_
    obtain ⟨t, ⟨C, h⟩, t0, t1⟩ := ((separates c o t n (compact a) (compact b) h).and (Ioo_mem_nhdsLT one_pos)).exists
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1).const_mul C).eventually_le_const (u := δ) (by simpa)] with m l
    grw [h, Finset.card_range, mul_pow, ← mul_assoc, l]
  obtain ⟨m, h⟩ := this.exists
  refine ⟨power π (.range m) A, by rw [rk_power c o]; positivity, fun V V' far => ?_⟩
  have sub (V : Set G) : V ⊆ U {c | ∃ g ∈ V, dist g c ≤ δ / 5} := fun g m =>
    let ⟨c, k, d⟩ := mem_iUnion₂.1 (cover.ge (mem_univ g)); mem_iUnion₂.2 ⟨⟨c, k⟩, ⟨g, m, d⟩, d⟩
  rw [rk_power c o, Finset.card_range]
  refine (rk_mono (inf_le_inf (ρ.span_mono (sub V) le_rfl) (ρ.span_mono (sub V') le_rfl))).trans (h _ _ fun g a g' b e => ?_)
  obtain ⟨c, ⟨v, hv, _⟩, a⟩ := mem_iUnion₂.1 a
  obtain ⟨c', ⟨v', hv', _⟩, b⟩ := mem_iUnion₂.1 b
  have : dist g g' < δ / 5 := by simpa [← dist_mul_right _ 1 g'] using l (g * g'⁻¹) (by simp [mul_apply, e])
  rw [mem_closedBall] at a b
  linarith [far v hv v' hv', dist_triangle4 v c c' v', dist_triangle4 c.1 g g' c', dist_comm v' c', dist_comm g c]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem Faithful.exists_frame (f : ρ.Faithful) (r : ρ.fixed.Rich) (p : 0 < ε) : ∃ P, ρ.IsFrame μ ε P := by
  obtain ⟨δ, d, uniform⟩ := Normal.exists_uniform μ (half_pos p)
  obtain ⟨X, pos, far⟩ := f.exists_separated r.1 d
  obtain ⟨S, c, o⟩ := exists_on X
  have le := rk_mono (ρ.self_le_span (A := X) (mem_univ _))
  replace pos := pos.trans_le le
  have near : Normal.NearAdditive δ fun V => rk (ρ.span V X) / rk (ρ.span univ X) := by
    refine ⟨fun _ _ l => by gcongr, by simp, div_self pos.ne', fun V V' => by grw [span_union, rk_sup_le, add_div],
      fun _ _ => by rw [rk_span_mul], fun {V V' U} a b h => ?_⟩
    have := rk_mono (ρ.span_mono (union_subset a b) (le_refl X))
    rw [span_union] at this; field_simp
    linarith [far V V' h, rk_sup_add_inf (ρ.span V X) (ρ.span V' X), mul_le_mul_of_nonneg_left le d.le]
  obtain ⟨α, _, Ψ, Q, m, q, dom, fn, size, ker⟩ := SubField.rescale le_rfl r.1 r.2 (ρ.fixed_span (A := X)) (fun e => by simp [e] at pos) c
    (ρ.on_span o) (half_pos p)
  have i {Y : L.Sub Unit} (o : On S Y) : Indep (Y.right α) Q := On.indep_compl ((On S).right o) q
  have span V : Ψ.relImage ((ρ.span V X).right α) = ρ.span V (Ψ.relImage (X.right α)) := by
    refine ρ.map_span (f := fun Y => Ψ.relImage (Y.right α)) (by fun_prop) o (by simpa [relImage_bot]) (fun Y Z y z => ?_)
      (by simp [ρ.fixed_apply.1 m])
    refine le_antisymm (fun w h => ?_) (sup_le (by gcongr; exact le_sup_left) (by gcongr; exact le_sup_right))
    obtain ⟨x, h, rel⟩ := mem_relImage.1 h
    obtain ⟨a, ha, b, hb, rfl⟩ := Lin.Sub.mem_sup.1 ((sup_inf_pow (i y) (i z)).le
      (Lin.Sub.mem_inf.2 ⟨right_sup (κ := α) Y Z ▸ h, dom ▸ mem_map_fst.2 ⟨_, rel⟩⟩))
    obtain ⟨v, e⟩ := mem_map_fst.1 (dom.ge ha.2)
    exact Lin.Sub.mem_sup.2 ⟨v, mem_relImage.2 ⟨a, ha.1, e⟩, w - v, mem_relImage.2 ⟨b, hb.1, by simpa using rel.sub e⟩, by simp⟩
  have rank V := rk_relImage Ψ ((ρ.span V X).right α)
  simp only [span, dom, fn, rk_inf_pow (i (ρ.on_span o)), rk_right, rk_bot] at rank
  rw [abs_le] at size
  refine ⟨Ψ.relImage (X.right α), by linarith [rank univ], fun V => ?_⟩
  have a := mul_le_mul_of_nonneg_right size.2 (near.nonneg V)
  rw [sub_mul, mul_assoc, mul_div_cancel₀ _ pos.ne'] at a
  linarith [rank V, rk_nonneg ((ρ.span V X).right α ⊓ Ψ.comap .inl), uniform _ near V, mul_le_of_le_one_right (half_pos p).le (near.le_one V),
    measureReal_mono (μ := μ) (cthickening_mono (half_le_self p.le) V)]

end GaussianFoundations.Galois.Action
