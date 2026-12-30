import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.OperatorGaloisTheory

noncomputable section

namespace GaussianVarieties.Tate
open GaussianFoundations GaussianFoundations.Laurent Filter Topology MeasureTheory TopologicalSpace

variable {F T β β' J : Type} [OpField F] [MeasurableSpace T] (u : Label F T)

def simple (s : SimpleFunc T β) (y : β → F) : F := ∑ b ∈ s.range, u (s ⁻¹' {b}) * y b

theorem simple_map (s : SimpleFunc T β) (f : β → β') (y : β' → F) : simple u (s.map f) y = simple u s (y ∘ f) := by
  classical
  rw [simple, SimpleFunc.range_map]
  refine Finset.sum_image' _ fun b _ => ?_
  rw [Finset.sum_congr rfl (g := fun c => u (s ⁻¹' {c}) * y (f b)) (by simp +contextual), ← Finset.sum_mul,
    u.sum (fun _ _ => s.measurableSet_fiber _) (Set.pairwiseDisjoint_fiber ..)]
  congr 2; ext; simp

theorem norm_simple_sub (s s' : SimpleFunc T β) (y : β → F) (a : ∀ b A, y b ⫫ u A) : ‖simple u s y - simple u s' y‖ ≤ ∫ t, ‖y (s t) - y (s' t)‖ ∂u.law := by
  rw [show simple u s y = _ from simple_map u (s.pair s') Prod.fst y, show simple u s' y = _ from simple_map u (s.pair s') Prod.snd y, simple, simple, ← Finset.sum_sub_distrib]
  have m := (s.pair s').measurableSet_fiber
  calc _ ≤ ∑ b ∈ (s.pair s').range, ∫ t, (s.pair s' ⁻¹' {b}).indicator (fun _ => ‖y b.1 - y b.2‖) t ∂u.law := norm_sum_le_of_le _ fun b _ => by
        rw [← mul_sub, integral_indicator_const _ (m b), ← u.rank (m b)]; exact ((a b.1 _).sub (a b.2 _)).symm.rank_mul.le
    _ = _ := by
      classical
      rw [← integral_finsetSum _ fun b _ => (integrable_const _).indicator (m b)]
      congr with t
      simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Finset.sum_ite_eq, SimpleFunc.mem_range_self]; rfl

theorem tendsto_simple_sub [TopologicalSpace β] {I : Type} {l : Filter I} [l.IsCountablyGenerated] {s s' : I → SimpleFunc T β} {y : β → F} (c : Continuous y)
    (a : ∀ b A, y b ⫫ u A) {f : T → β} (h : ∀ t, Tendsto (s · t) l (𝓝 (f t))) (h' : ∀ t, Tendsto (s' · t) l (𝓝 (f t))) :
    Tendsto (fun i => dist (simple u (s i) y) (simple u (s' i) y)) l (𝓝 0) :=
  squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_eq_norm ..).trans_le (norm_simple_sub u _ _ y a)) <| by
    simpa using tendsto_integral_filter_of_norm_le_const (μ := u.law) (F := fun i t => ‖y (s i t) - y (s' i t)‖)
      (.of_forall fun i => (((s i).pair (s' i)).map fun b : β × β => ‖y b.1 - y b.2‖).aestronglyMeasurable) ⟨1, by simp [Laurent.rank_le_one]⟩
      (.of_forall fun t => (((c.tendsto _).comp (h t)).sub ((c.tendsto _).comp (h' t))).norm)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem exists_quotient [TopologicalSpace β] [MetrizableSpace β] {x : G → β} (c : Continuous x) :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : MeasurableSpace H) (_ : CGroup H) (q : G →ₜ* H) (y : C(H, β)), Function.Surjective q ∧ ∀ g, y (q g) = x g := by
  let _ := metrizableSpaceMetric β
  let f : C(G, C(G × G, β)) := .curry ⟨fun p => x (p.2.1 * p.1 * p.2.2), by fun_prop⟩
  let r : Con G := ⟨.ker f, fun {a b c d} h k => ContinuousMap.ext fun p => by
    have A := congr($h (p.1, c * p.2)); have B := congr($k (p.1 * b, p.2))
    simp only [f, ContinuousMap.curry_apply, ContinuousMap.coe_mk, mul_assoc] at A B ⊢
    exact A.trans B⟩
  have e (a b : G) : (a : G ⧸ r.mk'.ker) = b ↔ f a = f b := QuotientGroup.eq.trans (by rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]; exact r.eq)
  let y : C(G ⧸ r.mk'.ker, _) := ⟨Quotient.lift f fun a b h => (e a b).1 (Quotient.sound h), f.continuous.quotient_lift _⟩
  have := (y.continuous.isClosedEmbedding (by rintro ⟨a⟩ ⟨b⟩; exact (e a b).2)).metrizableSpace
  let _ := borel (G ⧸ r.mk'.ker)
  have : BorelSpace (G ⧸ r.mk'.ker) := ⟨rfl⟩
  exact ⟨G ⧸ r.mk'.ker, inferInstance, inferInstance, ‹_›, {}, quotHom _, ⟨(y · 1), by fun_prop⟩, QuotientGroup.mk_surjective, fun g => congrArg x (by simp)⟩

theorem exists_integral {K : Type} [OpField K] {φ : K →ₒ F} {ρ : OpAction G F} (o : ρ.Over φ) (f : ρ.Faithful) [Countable J] {x : G → J → F} (c : Continuous x)
    {S : Set Site} (s : S.Countable) (l : ∀ g j, Lies S (x g j)) :
    ∃ (ι : ℕ → Type) (_ : ∀ n, Fintype (ι n)) (e : ∀ n, ι n → F) (g : ∀ n, ι n → G) (z : J → F), (∀ n, CompleteOrthogonalIdempotents (e n) ∧ ∀ i, Lies Sᶜ (e n i)) ∧
      (∀ j, Tendsto (fun n => ∑ i, e n i * x (g n i) j) atTop (𝓝 (z j))) ∧ ∀ h j k, (∀ g, ρ h (x g j) = x (h * g) k) → ρ h (z j) = z k := by
  obtain ⟨H, _, _, _, _, q, y, onto, hy⟩ := exists_quotient (c.comp continuous_inv)
  obtain ⟨U, mov⟩ := o.exists_label f q
  obtain ⟨a, ha⟩ : ∃ a : Frame, Lies Sᶜ a := have ⟨_, _, h⟩ := (Lies.of_fixed (x := (0 : F)) smul_zero).exists_copy s (Nominal.lies (default : Frame)); ⟨_, h⟩
  have off : ∀ A, Lies Sᶜ (U a A) := Label.lies_iff.1 (ha.of fun g h => by rw [← map_smul, h])
  have ap (j) : ∀ b A, y b j ⫫ U a A := onto.forall.2 fun g A => ⟨S, hy g ▸ l _ j, off A⟩
  have cy (j) : Continuous (y · j) := by fun_prop
  have m : StronglyMeasurable (id : H → H) := stronglyMeasurable_id
  choose z hz using fun j => cauchySeq_tendsto_of_complete (u := fun n => simple (U a) (m.approx n) (y · j)) <| cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_simple_sub _ (cy j) (ap j) (fun t => (m.tendsto_approx t).comp tendsto_fst) fun t => (m.tendsto_approx t).comp tendsto_snd
  choose r hr using onto
  have hx (b) : x (r b)⁻¹ = y b := (hy _).symm.trans (congrArg y (hr b))
  refine ⟨fun n => (m.approx n).range, inferInstance, fun n i => U a (m.approx n ⁻¹' {i.1}), fun _ i => (r i)⁻¹, z,
    fun n => ⟨⟨⟨fun _ => Label.idem .., fun i k h => ?_⟩, ?_⟩, fun _ => off _⟩, fun j => (hz j).congr fun n => ?_, fun h j k e => ?_⟩
  · beta_reduce
    rw [Label.mul _ (SimpleFunc.measurableSet_fiber ..) (SimpleFunc.measurableSet_fiber ..), (Disjoint.preimage _ (by simpa using h)).inter_eq, Label.empty]
  · rw [Finset.sum_coe_sort _ fun i => U a (m.approx n ⁻¹' {i}), Label.sum _ (fun _ _ => SimpleFunc.measurableSet_fiber ..) (Set.pairwiseDisjoint_fiber ..)]
    exact (congrArg _ (by ext; simp)).trans (U a).univ
  · simp only [hx]; exact (Finset.sum_coe_sort ..).symm
  let t (n) := ((m.approx n).comp (· * q h) (by fun_prop)).map (· * (q h)⁻¹)
  refine tendsto_nhds_unique (((ρ h).continuous.tendsto _).comp (hz j)) (((hz k).congr_dist (tendsto_simple_sub (s' := t) _ (cy k) (ap k) m.tendsto_approx
    fun b => by simpa [t] using (m.tendsto_approx (b * q h)).mul_const (q h)⁻¹)).congr fun n => ?_)
  rw [simple_map, Function.comp_apply, simple, simple, map_sum]
  refine Finset.sum_congr (Finset.coe_injective (by simpa using (mul_right_surjective (q h)).range_comp (m.approx n))) fun b _ => ?_
  rw [map_mul, ← Label.image_apply, mov, Label.map_apply _ (SimpleFunc.measurableSet_fiber ..), ← hx, e]
  exact congrArg _ (by simpa [hr] using congr($(hy (r b * h⁻¹)) k))

end GaussianVarieties.Tate
