import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.Factors
import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.UltraproductLimits

namespace GaussianFoundations.Nullstellensatz
open Galois Set Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Sited (K i)] {Ω : Lin} [Tensor Ω] {Λ : SitedUltraproduct 𝒰 K Ω} [Λ.Termwise] {ε δ : ℝ}
  {R R' S : Set Site} {g : Equiv.Perm Site} {T U G : Type} [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [CompactSpace T] [MetricSpace U]
  [MeasurableSpace U] [BorelSpace U] [CompactSpace U] [Group G] [MetricSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {c : Label Ω G}

theorem Rough.isCocycle_ofLabel (x : c.IsCocycle S g) (p : 0 < δ) :
    ∃ η > 0, ∀ f : SimpleFunc G G, (∀ t, dist (f t) t ≤ η) → (ofLabel c f).IsCocycle δ S g := by
  obtain ⟨η, q, unif⟩ := Metric.uniformContinuous_iff_le.1 (CompactSpace.uniformContinuous_of_continuous (continuous_mul (M := G))) _ (half_pos p)
  refine ⟨min η (δ / 2), by positivity, fun f near => ⟨x.countable, x.disjoint, fun _ _ => x.on _, (errorLe_ofLabel ..).mono p.le, fun h k t => ?_⟩⟩
  simp only [le_min_iff] at near
  obtain ⟨w, a, b, d⟩ := x.mul h k t
  let F := ((f.comp (Prod.fst : G × G → G) measurable_fst).pair (f.comp _ measurable_snd)).pair (f.comp (fun p => p.1 * p.2) (by fun_prop))
  have cover (s : Finset _) : w (F ⁻¹' (s : Finset _)) = s.sup fun t => w (F ⁻¹' {t}) := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert t s _ ih => rw [Finset.sup_insert, ← ih, Finset.coe_insert, ← w.union (F.measurableSet_preimage _) (F.measurableSet_preimage _)]; rfl
  refine le_trans (by simp [p.le]) (rk_mono ((cover F.range).trans_le (Finset.sup_le (F.forall_mem_range.2 fun y => ?_))))
  refine le_trans ?_ (Rough.le _ (t := ((f y.1, f y.2), f (y.1 * y.2))) (by simp [ofLabel]) ?_)
  · change _ ≤ c (f ⁻¹' {f y.1}) ⊓ c.image (perm h) (f ⁻¹' {f y.2}) ⊓ c.image (perm k) (f ⁻¹' {f (y.1 * y.2)})
    rw [← b, ← d, ← a]
    simp only [Label.map_apply _ (f.measurableSet_preimage _)]
    refine le_inf (le_inf ?_ ?_) ?_ <;> refine w.mono ((f.measurableSet_preimage _).preimage (by fun_prop)) fun z (e : F z = F y) => ?_
    exacts [congrArg (·.1.1) e, congrArg (·.1.2) e, congrArg (·.2) e]
  · exact (dist_triangle_right _ _ (y.1 * y.2)).trans
      ((add_le_add (@unif (f y.1, f y.2) y (max_le (near _).1 (near _).1)) (near _).2).trans (add_halves δ).le)

namespace SitedUltraproduct

theorem Lifts.isCocycle {v} {w : Rough Ω G} (l : Λ.Lifts v w) (x : w.IsCocycle δ S g) (o : ∀ i t, On (S ∪ g '' S) ((v i).part t)) (lt : δ < ε) :
    ∀ᶠ i in 𝒰, (v i).IsCocycle ε S g := by
  obtain ⟨h, k, t⟩ := Rough.exists_third x.countable x.disjoint
  filter_upwards [l.errorLe x.error lt, (((l.prod (l.copy h)).prod (l.copy k)).tendsto_rk _).eventually_const_le
    ((sub_lt_sub_left lt 1).trans_le (x.mul h k t))] with i e m
  exact .of_third x.countable x.disjoint (fun t _ => o i t) e t (m.trans (rk_mono (Rough.mono _ fun _ m => le_trans m lt.le)))

variable (Λ) in
theorem exists_rough_cocycle [∀ i, Complete (K i)] [Unbounded (𝒰 : Filter I)] (x : c.IsCocycle S g) : ∃ v : ∀ i, Rough (K i) G,
    Λ.Tends (v ·) c ∧ (∀ i t, On (S ∪ g '' S) ((v i).part t)) ∧ ∀ δ > 0, ∀ᶠ i in 𝒰, (v i).IsCocycle δ S g :=
  exists_rough_with (fun V => lying_of_on (x.on V)) ((x.countable.union (x.countable.image g)).mono (by simp)) (fun δ _ v => v.IsCocycle δ S g) .mono
    fun _ p => (Rough.isCocycle_ofLabel x (half_pos p)).imp fun _ h => ⟨h.1, fun f n _ l o => l.isCocycle (h.2 f n) o (half_lt_self p)⟩

variable [Complete Ω]

theorem Tends.prod {v : ∀ i, Rough (K i) T} {v' : ∀ i, Rough (K i) U} {u u'} (h : Λ.Tends (v ·) u) (h' : Λ.Tends (v' ·) u')
    (s : ∀ V, Families.supported K fun i => (v i).prod (v' i) V) (top : Λ.lim (fun i => (v i).prod (v' i) univ) = ⊤) :
    ∃ w : Label Ω (T × U), w.map Prod.fst = u ∧ w.map Prod.snd = u' ∧ Λ.Tends (fun i => (v i).prod (v' i)) w :=
  h.exists_joint h' s (fun _ => Rough.unions _) top (fun _ _ _ => Rough.prod_fst_le ..) fun _ _ _ => Rough.prod_snd_le ..

theorem Tends.isCocycle_rough {v : ∀ i, Rough (K i) G} (t : Λ.Tends (v ·) c) (r : R.Countable) (o : ∀ i, (v i).In (On R))
    (x : ∀ δ > 0, ∀ᶠ i in 𝒰, (v i).IsCocycle δ S g) : c.IsCocycle S g := by
  obtain ⟨_, y⟩ := (x 1 one_pos).exists
  refine ⟨y.countable, y.disjoint, t.on ((x 1 one_pos).mono fun _ y => Rough.mem _ y.on), fun h k third => ?_⟩
  have o₂ i := ((o i).subset subset_union_left).prod (((o i).copy h).subset subset_union_right)
  have o₃ i := ((o₂ i).subset subset_union_left).prod (((o i).copy k).subset subset_union_right)
  have s₂ V := supported_of_on (r.union (r.image h)) fun i => Rough.mem _ (o₂ i) V
  have s₃ V := supported_of_on ((r.union (r.image h)).union (r.image k)) fun i => Rough.mem _ (o₃ i) V
  have top δ (p : 0 < δ) := lim_eq_top (Λ := Λ) (s₃ {p | dist (p.1.1 * p.1.2) p.2 ≤ δ}) fun η q => (x _ (lt_min p q)).mono fun i y =>
    (sub_le_sub_left (min_le_right δ η) 1).trans ((y.mul h k third).trans (rk_mono (Rough.mono _ (by simp +contextual))))
  have all := top_unique ((top 1 one_pos).ge.trans (Λ.lim_mono (s₃ _) (s₃ univ) (.of_forall fun _ => Rough.mono _ (subset_univ _))))
  obtain ⟨w, a, b, t₂⟩ := t.prod (v' := fun i => (v i).image (perm h)) (by simpa only [Rough.coe_image] using t.copy h) s₂
    (top_unique (all.ge.trans (Λ.lim_mono (s₃ _) (s₂ _) (.of_forall fun _ => Rough.prod_fst_le (V := univ) ..))))
  obtain ⟨W, rfl, d, t₃⟩ := t₂.prod (v' := fun i => (v i).image (perm k)) (by simpa only [Rough.coe_image] using t.copy k) s₃ all
  refine ⟨_, a, b, ?_⟩
  rw [← d, Label.map_map]
  have near (n : ℕ) : ∀ᵐ p ∂W.law, dist (p.1.1 * p.1.2) p.2 ≤ 1 / (n + 1) := by
    have c : IsClosed {p : (G × G) × G | dist (p.1.1 * p.1.2) p.2 ≤ 1 / (n + 1)} := isClosed_le (by fun_prop) continuous_const
    exact (W.eq_bot_iff c.measurableSet.compl).1 (by
      simpa only [top_unique ((top _ Nat.one_div_pos_of_nat).ge.trans (t₃.le c)), top_inf_eq] using (W.isCompl c.measurableSet).inf_eq_bot)
  exact Label.map_congr_ae ((ae_all_iff.2 near).mono fun p l => dist_le_zero.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat l))

theorem Tends.isCocycle {v : ∀ i, Label (K i) G} (t : Λ.Tends (v ·) c) (x : ∀ i, (v i).IsCocycle S g) : c.IsCocycle S g :=
  have y := x (nonempty_of_neBot 𝒰.1).some
  have n := y.countable.union (y.countable.image g)
  ⟨y.countable, y.disjoint, t.on (.of_forall fun i => (x i).on), fun h k third =>
    t.isMul (b := fun i => (v i).image (perm h)) (c := fun i => (v i).image (perm k)) (t.copy h) (t.copy k) (n.union (n.image h))
      (fun i => (x i).on.subset subset_union_left) (fun i => ((x i).on.copy h).subset subset_union_right) fun i => (x i).mul h k third⟩

theorem Tends.solves {v w : ∀ i, Label (K i) G} {u} (t : Λ.Tends (v ·) c) (t' : Λ.Tends (w ·) u) (x : ∀ i, (v i).IsCocycle S g)
    (s : ∀ i, (w i).Solves (v i) S g) : u.Solves c S g :=
  have y := x (nonempty_of_neBot 𝒰.1).some
  ⟨t'.on (.of_forall fun i => (s i).1), t.isMul (b := fun i => (w i).image (perm g)) (t'.copy g) t' (y.countable.union (y.countable.image g))
    (fun i => (x i).on) (fun i => ((s i).1.copy g).subset subset_union_right) fun i => (s i).2⟩

end SitedUltraproduct
end GaussianFoundations.Nullstellensatz
