import Gln.GaussianModel.MaassForms.Descent.Ideals.RationalIdeals
import Gln.GaussianModel.MaassForms.Descent.Ideals.PlaceDetermination
import Gln.GaussianModel.Foundations.Places.QuotientProducts

namespace Maass.Descent.Ideals
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory Filter Topology Set

variable {G : HaarGroup} {k₀ R : Lin} [Tensor k₀] [Complete k₀] [Tensor R] {𝒯 : Tame G k₀ R} {α ι : Type} [Finite ι] {K : Set G}

namespace View
variable (V : View 𝒯)

def pt (g : G) : V.P := V.e.symm g • V.x

def above (K : Set G) : Set V.Ω.Place := placesAt V.v V.x (V.e.symm '' K)

theorem mem_above {p} : p ∈ V.above K ↔ ∃ g ∈ K, HasValues V.v p (V.pt g) := exists_mem_image

theorem isClosed_above (c : IsCompact K) : IsClosed (V.above K) := isClosed_placesAt V.W (c.image (map_continuous _))

theorem rational_pt (g) : V.v.Rational (V.pt g) := V.rational.smul _

theorem neutral (b : k₀.Sub ι) : Neutral (V.ρ (𝒯.const b)) := V.realises.realisation.neutral b

theorem far_eq : 𝒯.far = comap V.pt (far G V.P) := by
  simpa [farAt, Filter.comap_comap, Function.comp_def, Filter.comap_id'] using! congrArg (Filter.comap V.e.symm) V.realises.far_eq.symm

include V in
theorem neBot : 𝒯.far.NeBot := by
  obtain ⟨g, t⟩ := exists_tendsto_far G V.x
  exact V.far_eq ▸ (tendsto_comap_iff (f := V.e ∘ g).2 (t.congr (by simp [pt]))).neBot

theorem tendsto_value (A : R.Sub ι) : Tendsto (fun g => dist (V.v.val (V.pt g) (V.ρ A)) (V.ρ (𝒯.const (𝒯.value A g)))) 𝒯.far (𝓝 0) := by
  simpa [𝒯.frob.pow_zero, Function.comp_def, pt] using
    (V.realises.reads 0 A).tendsto.comp (f := V.e.symm) (tendsto_comap_iff.2 (V.far_eq ▸ tendsto_comap : Tendsto V.pt 𝒯.far (far G V.P)))

theorem tr_eq (g) (A : R.Sub ι) : V.ρ (𝒯.tr g A) = V.v.tr (V.e.symm g) (V.ρ A) := by simp [V.realises.tr_eq]

theorem val_tr (g h) (A : R.Sub ι) : V.v.val (V.pt h) (V.ρ (𝒯.tr g A)) = V.v.val (V.pt (g * h)) (V.ρ A) := by
  simp only [tr_eq, V.v.val_tr _ _ (V.W.field _), pt, map_mul, mul_smul]

theorem eventually_dist_lt {A : R.Sub ι} {b h t} (l : dist (V.v.val (V.pt h) (V.ρ A)) (V.ρ (𝒯.const b)) < t) :
    ∀ᶠ g in 𝓝 h, ∀ p, HasValues V.v p (V.pt g) → dist (val p (V.ρ A)) (val p (V.ρ (𝒯.const b))) < t :=
  (((((V.v.continuous_val (V.W.field _) V.x).comp (map_continuous V.e.symm)).dist continuous_const).tendsto h).eventually_lt_const l).mono
    fun g l _ k => (k.dist_eq V.W (V.rational_pt g) _ (V.neutral b)).trans_lt l

theorem separates {F : Lin} [Tensor F] (q : PPoint V.v.field F)
    (s : ∀ (ι : Type) [Finite ι] (X Y : V.Ω.Sub ι), Neutral X → Neutral Y → q (X ⊔ Y) = q X ⊔ q Y) (h : G)
    (t : ∀ A : R.Sub Unit, Tendsto (fun g => dist (q (V.ρ (𝒯.tr (g * h⁻¹) A))) (q (V.ρ (𝒯.const (𝒯.value A g))))) 𝒯.far (𝓝 0)) (X : V.Ω.Sub ι) :
    q X = q (V.v.val (V.pt h) X) := by
  have f {ι : Type} [Finite ι] := V.W.field (ι := ι)
  let σ := (q.restrict V.v.const_le).toPartialFieldEmb fun ι _ X Y a b => by
    simp only [PPoint.restrict_apply]; rw [← s ι X Y (V.W.neutral_iff.2 a) (V.W.neutral_iff.2 b), q.rk_eq (f _)]
  have c {ι : Type} [Finite ι] {X : V.Ω.Sub ι} (k : V.v.const X) : V.v.tr (V.e.symm h)⁻¹ X = X := V.v.val_const _ k
  have := V.realises.separates F (q.comp (V.v.val ((V.e.symm h)⁻¹ • V.v.pt)) fun _ _ _ _ => f _) σ ⟨V.v.const_le, fun k => congrArg _ (c k)⟩ ?_ ι
    (V.v.tr (V.e.symm h) X) (f _)
  · simpa only [PPoint.comp_apply, ← V.v.tr_apply, V.v.tr_tr _ _ (f _), mul_inv_cancel, V.v.tr_one (f _), V.v.val_tr _ V.x (f _),
      c (V.v.const_val (V.rational.smul _) (f _)), pt] using this
  rintro _ ⟨A, rfl⟩
  have u := ((t A).add (V.tendsto_value A)).comp (V.realises.far_eq ▸ tendsto_comap : Tendsto V.e (farAt G V.x) 𝒯.far)
  refine squeeze_zero (fun _ => dist_nonneg) (fun g => ?_) (add_zero (0 : ℝ) ▸ u)
  simp only [PPoint.comp_apply, ← V.v.tr_apply, V.v.tr_tr _ _ (f _), c (V.v.const_val (V.rational.smul _) (f _)), Function.comp_apply, tr_eq, pt,
    map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
  exact (dist_triangle_right ..).trans (add_le_add_right (q.dist_le (f _) (f _)) _)

theorem pt_eq (V' : View 𝒯) {g h} (e : V.pt g = V.pt h) : V'.pt g = V'.pt h := by
  have c {ι : Type} [Finite ι] {X : V'.Ω.Sub ι} (n : Neutral X) := V'.v.val_const (V'.pt g) (V'.W.neutral_iff.1 n)
  have m (k) : V.pt (k * h⁻¹ * g) = V.pt k := by unfold pt at e ⊢; simp [mul_smul, e]
  have u : Tendsto (· * h⁻¹ * g) 𝒯.far 𝒯.far := by rw [V.far_eq]; exact tendsto_comap_iff.2 (tendsto_comap.congr fun k => (m k).symm)
  refine eq_of_val_eq fun X => (V'.separates (V'.v.val (V'.pt g)) (fun _ _ _ _ a b => by rw [c a, c b, c (Neutral.sup a b)]) h (fun A => ?_) X).trans
    (V'.v.val_const _ (V'.v.const_val (V'.rational_pt h) (V'.W.field X)))
  have t := ((V'.tendsto_value A).comp u).add (((V.tendsto_value A).comp u).add (V.tendsto_value A))
  simp only [add_zero, Function.comp_apply, m] at t
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) t
  rw [val_tr, c (V'.neutral _)]
  exact (dist_triangle ..).trans (add_le_add_right (le_trans (by simp) (dist_triangle_left ..)) _)

theorem corank_sup₂ (A B : R.Sub Unit) : sheafCorank (sheaf (V.ρ A) ⊔ sheaf (V.ρ B)) = 1 - rk (A ⊔ B) := by
  rw [sheafCorank_unit, Hom.map_sup, sat_sheaf (V.finiteHeight_rho A), sat_sheaf (V.finiteHeight_rho B), ← Hom.map_sup, Emb.rk_eq]

end View

structure Cuts (V : α → View 𝒯) (s : ∀ i, Set (V i).Ω.Place) : Prop where
  isClosed (i) : IsClosed (s i)
  rational {J} : Rational V J → Rational V fun i => (s i).indicator (J i)

variable {V : α → View 𝒯} {J Q : ∀ i, (V i).Ω.Place → ℝ} {s s' : ∀ i, Set (V i).Ω.Place}

theorem _root_.Maass.Descent.IsIdeal.indicator {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {J : Ω.Place → ℝ} (h : IsIdeal J) {s}
    (m : MeasurableSet s) : IsIdeal (s.indicator J) := ⟨h.1.indicator m, h.2.mono fun _ n => indicator_apply_nonneg fun _ => n⟩

namespace Cuts

protected theorem empty : Cuts V fun _ => ∅ := ⟨by simp, fun _ => by simpa using! Rational.zero⟩

protected theorem univ : Cuts V fun _ => univ := ⟨by simp, by simp⟩

protected theorem inter (h : Cuts V s) (h' : Cuts V s') : Cuts V fun i => s i ∩ s' i :=
  ⟨fun i => (h.1 i).inter (h'.1 i), fun r => by simpa only [indicator_indicator] using h.2 (h'.2 r)⟩

protected theorem union (h : Cuts V s) (h' : Cuts V s') : Cuts V fun i => s i ∪ s' i :=
  ⟨fun i => (h.1 i).union (h'.1 i), fun {J} r => ((h.2 r).sup (h'.2 r)).congr fun i => (r.isIdeal i).2.mono fun p (n : 0 ≤ J i p) => by
    by_cases a : p ∈ s i <;> by_cases b : p ∈ s' i <;> simp [a, b, n]⟩

variable [Finite α]

protected theorem iInter {β : Type*} {s : β → ∀ i, Set (V i).Ω.Place} (h : ∀ b, Cuts V (s b)) : Cuts V fun i => ⋂ b, s b i := by
  have cl (i) := isClosed_iInter fun b => (h b).1 i
  refine ⟨cl, fun {J} r => ?_⟩
  have (i : α) : ∃ t : Set β, t.Countable ∧ ∀ᵐ p, J i p ≠ 0 → (∀ b ∈ t, p ∈ s b i) → ∀ b, p ∈ s b i := by
    obtain ⟨u, mu, z, _⟩ := (r.isIdeal i).1.aefinStronglyMeasurable.exists_set_sigmaFinite
    obtain ⟨D, l, c, k⟩ := (volume.restrict u).exists_ae_subset_biUnion_countable (C := range fun b => (s b i)ᶜ)
      (forall_mem_range.2 fun b => ((h b).1 i).measurableSet.compl)
    choose f e using fun d : D => l d.2
    have := c.to_subtype
    refine ⟨range f, countable_range f, ?_⟩
    have a := ae_forall_of_isClosed (P := fun b p => p ∈ s b i) (mu.inter (isClosed_iInter fun d => (h (f d)).1 i).measurableSet) (fun b => (h b).1 i)
      fun b => ((ae_restrict_iff' mu).1 (k _ ⟨b, rfl⟩)).mono fun p k m => by_contra fun n =>
        let ⟨d, a, b⟩ := k m.1 n; (e ⟨d, a⟩).ge b (mem_iInter.1 m.2 _)
    filter_upwards [a, (ae_restrict_iff' mu.compl).1 z] with p a z n m using a ⟨by_contra fun u => n (z u), mem_iInter.2 fun d => m _ ⟨d, rfl⟩⟩
  choose t c e using this
  have := (countable_iUnion c).to_subtype
  have k (u : Finset (⋃ i, t i)) : Cuts V fun i => ⋂ b ∈ u, s b i := by
    classical induction u using Finset.induction with
    | empty => simpa using Cuts.univ
    | insert b u _ k => simpa only [Finset.set_biInter_insert] using (h b).inter k
  refine .of_eventually (l := atTop) (fun u => (k u).2 r) (fun i => (r.isIdeal i).indicator (cl i).measurableSet) r.isIdeal
    (fun i u => (r.isIdeal i).2.mono fun p n => indicator_apply_le' (fun _ => le_rfl) fun _ => n) fun i => (e i).mono fun p e => ?_
  by_cases! m : ∀ b ∈ t i, p ∈ s b i
  · by_cases z : J i p = 0
    · classical simp [indicator_apply, z]
    · simp [e z m]
  obtain ⟨b, m, n⟩ := m
  filter_upwards [eventually_ge_atTop {⟨b, mem_iUnion_of_mem i m⟩}] with u l
  rw [indicator_of_notMem fun a => n (mem_iInter₂.1 a _ (l (Finset.mem_singleton_self _))), indicator_of_notMem fun a => n (mem_iInter.1 a b)]

end Cuts

variable [Finite α]

theorem Rational.support (r : Rational V J) (q : Rational V Q) (m : ∀ i, MeasurableSet (s i)) (e : ∀ i, ∀ᵐ p, 0 < Q i p ↔ p ∈ s i) :
    Rational V fun i => (s i).indicator (J i) := by
  refine .of_eventually (l := atTop) (fun n => r.inf (.sum (s := .range n) fun _ _ => q)) (fun i => (r.isIdeal i).indicator (m i)) r.isIdeal
    (fun _ _ => .of_forall fun _ => inf_le_left) fun i => ?_
  filter_upwards [e i, (r.isIdeal i).2, (q.isIdeal i).2] with p e (n : 0 ≤ J i p) (o : 0 ≤ Q i p)
  obtain z | o := o.eq_or_lt'
  · simp [z, n, ← e]
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const o).eventually_ge_atTop (J i p)] with n l
  simpa [e.1 o]

theorem cuts_ball (A B : R.Sub Unit) (t : ℝ) : Cuts V fun i => {p | dist (val p ((V i).ρ A)) (val p ((V i).ρ B)) ≤ t} := by
  obtain l | l := le_or_gt (dist A B) t
  · convert Cuts.univ (V := V) with i
    exact eq_univ_of_forall fun p => ((val p).dist_le ..).trans (by simpa)
  have c (i) := continuous_dist_val ((V i).ρ A) ((V i).ρ B)
  refine ⟨fun i => isClosed_le (c i) continuous_const, fun {J} r => ?_⟩
  obtain ⟨u, -, m, lim⟩ := exists_seq_strictAnti_tendsto' l
  have (n : ℕ) : Rational V fun i => {p | dist (val p ((V i).ρ A)) (val p ((V i).ρ B)) < u n}.indicator (J i) := by
    have k (i) : sheafCorank (sheaf ((V i).ρ A) ⊔ sheaf ((V i).ρ B)) < 1 - rk (A ⊔ B) + (dist A B - u n) / 2 := by linarith [(V i).corank_sup₂ A B, (m n).2]
    refine r.support (.quantile ((tameSheaf V A).sup (tameSheaf V B)) k) (fun i => (isOpen_lt (c i) continuous_const).measurableSet) fun i => ?_
    filter_upwards [ae_lt_quantile_iff (sheaf ((V i).ρ A) ⊔ sheaf ((V i).ρ B)), ae_tail_zero (sheaf ((V i).ρ A) ⊔ sheaf ((V i).ρ B))] with p q z
    have := share_sub_cork_eq_dist_sub_dist_val ((V i).finiteHeight_rho A) ((V i).finiteHeight_rho B) p
    rw [View.corank_sup₂, Emb.dist_eq] at this
    rw [q _ (k i) 0 le_rfl, z]; constructor <;> intro <;> linarith
  refine .of_eventually (l := atTop) this (fun i => (r.isIdeal i).indicator (isClosed_le (c i) continuous_const).measurableSet) r.isIdeal
    (fun i u => (r.isIdeal i).2.mono fun p n => indicator_apply_le' (fun _ => le_rfl) fun _ => n) fun i => .of_forall fun p => ?_
  obtain a | a := le_or_gt (dist (val p ((V i).ρ A)) (val p ((V i).ρ B))) t
  · simp [a, a.trans_lt (m _).1]
  · exact (lim.eventually_le_const a).mono fun n b => by simp [a.not_ge, b.not_gt]

theorem cuts_above (c : IsCompact K) : Cuts V fun i => (V i).above K := by
  suffices ∀ j, ∀ p ∉ (V j).above K, ∃ s, Cuts V s ∧ (∀ i, (V i).above K ⊆ s i) ∧ p ∉ s j by
    convert Cuts.iInter fun s : {s // Cuts V s ∧ ∀ i, (V i).above K ⊆ s i} => s.2.1 with j
    exact (subset_iInter fun s => s.2.2 j).antisymm fun p m => by_contra fun n => let ⟨s, a, b, c⟩ := this j p n; c (mem_iInter.1 m ⟨s, a, b⟩)
  intro j p n
  simp only [subset_def, View.mem_above, forall_exists_index, and_imp]
  refine c.induction_on (p := fun K => ∃ s, Cuts V s ∧ (∀ i q, ∀ g ∈ K, HasValues (V i).v q ((V i).pt g) → q ∈ s i) ∧ p ∉ s j) ⟨_, .empty, by simp⟩
    (fun _ _ l ⟨s, a, b, c⟩ => ⟨s, a, fun i q g m => b i q g (l m), c⟩) (fun _ _ ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ =>
      ⟨_, a.union a', fun i q g m k => m.imp (b i q g · k) (b' i q g · k), not_or_intro c c'⟩) fun h m => ?_
  obtain ⟨A, t⟩ := not_forall.1 fun t => n ((V j).mem_above.2 ⟨h, m,
    ⟨(V j).separates (Point.toPPoint ⟨val p, val_perm p⟩ _) (fun _ _ _ _ => val_sup p) h t⟩⟩)
  obtain ⟨ε, q, t⟩ := by simpa only [Metric.nhds_basis_closedBall.tendsto_right_iff, not_forall, not_eventually] using t
  obtain ⟨g, a, b⟩ := (t.and_eventually (eventually_all.2 fun i => ((V i).tendsto_value A).eventually_lt_const q)).exists
  exact ⟨_, nhdsWithin_le_nhds (eventually_all.2 fun i => (V i).eventually_dist_lt (A := 𝒯.tr (g * h⁻¹) A) (by simpa [View.val_tr] using b i)), _,
    cuts_ball (𝒯.tr (g * h⁻¹) A) (𝒯.const (𝒯.value A g)) ε, fun i q _ m k => (m i q k).le, by simpa using a⟩

end Maass.Descent.Ideals
