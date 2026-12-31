import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.BoxChoice
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Values

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open RankTwoForms (Fun)

theorem swaps_range {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] {k F : SubField Ω} {k' : SubField Ω'} (σ : PartialFieldEmb F Ω') (l : k ≤ F) (s : k.Swaps F)
    (c : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, k X → k' (σ X)) : k'.Swaps σ.range := by
  have : (k.preimage F.incl).Swaps ⊤ := .of_image F.incl (s.mono (fun _ _ X x => let ⟨Y, e⟩ := F.exists_incl (l x); ⟨Y, by simpa [e], e⟩)
    fun _ _ _ ⟨X, _, e⟩ => e ▸ F.incl_mem X)
  refine (this.image (σ.after F.incl fun _ _ => F.incl_mem)).mono (fun _ _ _ ⟨X, x, e⟩ => e ▸ c x) fun _ _ _ ⟨X, x, e⟩ => ?_
  obtain ⟨Y, rfl⟩ := F.exists_incl x
  exact ⟨Y, trivial, e⟩

theorem Base.Packings.nonempty_ruling {G : HaarGroup} {B : Base G} (R : B.Packings) : Nonempty B.Ruling := by
  obtain ⟨v⟩ := R.nonempty_values
  choose h m r using fun i => R.exists_height (1 - i)
  have rescales (i) : R.flow.Rescales (h i) := fun X x s Λ l => by
    obtain ⟨N, A, rfl⟩ := X.exists_rep
    obtain ⟨n, a : B.v.field A, -⟩ := Sys.over_sys.1 x
    replace n : B.v.field N := B.V.le n
    have := r i s Λ Λ (N ⊓ A) (Class.inf _ n a) l l
    have n' := (R.flow.fn s).field n; have a' := (R.flow.fn s).field a
    rw [Norms.skewHt_self, Norms.skewHt_self, PHom.map_inf _ n a, (h i).emb.map_inf n a, (h i).emb.map_inf n' a'] at this
    rw [Flow.sys, Sys.map_sys _ n a, (h i).tilt_sys n a, ← mul_div_assoc, ← this, ← (R.flow.fn s).emb.exc_apply_apply n a]
    exact (h i).tilt_sys n' a' _
  have onto {ι : Type} [Finite ι] (Y : (Fun B.k).Sub ι) : (Fun.const B.k).range Y ↔ ∃ X, B.V.const X ∧ v.emb X = Y := by
    change _ ↔ ∃ X, B.v.const X ∧ _
    rw [B.const_eq]
    exact ⟨fun ⟨X, _, e⟩ => ⟨_, B.const.range_self X, (v.emb_const X).trans e⟩, by rintro ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact ⟨X, trivial, (v.emb_const X).symm⟩⟩
  obtain ⟨V, const, field, ht, skew, box, lim⟩ := exists_variety v.emb onto (Fun.const B.k).rich_range.packings
    (swaps_range v.emb B.V.le B.V.swaps fun c => (onto _).2 ⟨_, c, rfl⟩) fun _ => R.isBoxFamilyOfDegree_boxes m rescales
  have height {M A} (i) (x : B.V.Finite (sys M A)) := ht i _ (Class.inf _ (B.V.le (Sys.over_sys.1 x.over).1) (Sys.over_sys.1 x.over).2.1) ((m i).bdl x)
  refine ⟨R, v, ⟨V, const, fun y => ?_⟩, ⟨fun y => field.le y, fun y => field.ge y⟩, fun i x => (height i x).1, fun i x => (height i x).2.trans ((m i).ht x),
    fun i s y p q => by rw [skew _ _ _ _ y, skew _ _ _ _ ((R.flow.fn s).field y), r i s _ _ _ y p q], fun {a ε} s p e => ?_⟩
  · let N : SubField (Fun B.k) := ⟨V.Subsheaf.closure, Class.closed_closure _, fun g _ h =>
      map_mem_closure (perm g).continuous h fun X h => ⟨V.field.perm_mem g h.1, fun i => (V.height i).emb.map_perm g h.1 ▸ (subbundle_perm_iff g).2 (h.2 i)⟩⟩
    have sub {ι : Type} [Finite ι] {X : B.Ω.Sub ι} (c : B.v.const X) : V.Subsheaf (v.emb X) :=
      have c : V.const (v.emb X) := const ▸ (onto _).2 ⟨X, c, rfl⟩; ⟨V.le c, fun i => ((V.height i).neutral c).1⟩
    obtain ⟨X, x, rfl⟩ := field.le y
    refine PartialFieldEmb.mem_of_adjoin (M := N) v.emb (fun _ c => Class.le_closure _ (sub c)) (fun T => Metric.mem_closure_iff.2 fun ε e => ?_) x
    have a : B.v.field (T.1.1.K B.v.pt T.2) := B.v.const.adjoin_self (fun p : B.v.frames × Profile G => p.1.1.K B.v.pt p.2) T
    obtain ⟨C, c, d, f⟩ := B.v.tower.exists_finite a e
    refine ⟨v.emb C, ?_, (v.emb.dist_eq a c).trans_lt d⟩
    obtain z | z := (exc_nonneg ⊤ C).eq_or_lt'
    · exact sub (top_le_iff.1 (excess_eq_zero₂.1 z) ▸ Class.top _)
    · exact ⟨field.ge (v.emb.range_self c), fun i => by simpa using (height i (f ⊤ (Class.top _) z)).1⟩
  · obtain ⟨𝒰, le, lim⟩ := lim a p
    refine R.exists_box (P := fun X κ => (∃ W, Height.IsBox V.height W a ε ε ∧ ∏ i, W i = X.map v.emb.toPPoint) ∧ ∀ q ∈ s, q.1.Over B.v.const B.v.field →
      0 ≤ q.2 → |(X * q.1).hull B.v.const (q.2 * κ) / κ - V.hull (q.1.map v.emb.toPPoint) a q.2| ≤ ε) (.filter_mono (Eventually.frequently ?_) le) e
    filter_upwards [le ((R.isBoxFamilyOfDegree_boxes m rescales p).isBox e), s.eventually_all.2 fun x _ => eventually_all.2 fun o => eventually_all.2 fun n =>
      (lim x.1 o x.2 n).eventually (Metric.closedBall_mem_nhds _ e)] with q ⟨b, _⟩ c
    exact ⟨⟨_, box b, (Sys.map_prod _ B.V.le fun i _ => b.over i).symm⟩, c⟩

end SteinbergRankThree.Descent
