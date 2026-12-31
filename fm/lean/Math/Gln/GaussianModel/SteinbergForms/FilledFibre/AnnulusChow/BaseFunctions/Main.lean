import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.BaseFunctions.HalfGraph
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.ConjugateCombination

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField MeasureTheory Filter Topology Set
open SteinbergForms.Filling.Stokes SteinbergForms.Filling.Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Copies IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open Crossing.Fibres (Shares Sliced)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]
  {S : Shared L} {B : Fin 2 → Built X.𝒦 S} (P : Passage B X) {c : Fin 2 → Rim} {Z T : Set Site} {ε : ℝ}

theorem _root_.SteinbergForms.Filling.Stokes.Passage.exists_const {v : Bop K} (d : ‖v‖ ≤ 1) (o : v.On (L.sites ∪ X.sites)ᶜ) :
    ∃ a ∈ P.annulus.sec 0, ∀ i, P.annulus.res i a =ᶠ[(B i).fibre.large] fun _ => limitBoundedOperator (B i).V fun _ => v :=
  ⟨_, Region.mem_sec (c := countable_empty) (zero_mem _) (Region.ge_anti (fun _ => by simp) (Region.const_mem o (o.mono (by simp)) (Bop.deep_zero_iff.2 d))), P.res_const v o⟩

variable (st : Stocks S.back X) (gen : ∀ i, (B i).IsGeneric (c i)) (sur : ∀ i, Surrounds X.A (c i) (inward (m + 1)))
include st gen sur

theorem Samples.graph {a f} (h : Samples B Z a f) (dZ : Disjoint Z (L.sites ∪ X.sites)) : Shares P.annulus fun n _ => (limitBoundedOperator (B n).V (f n)).val.graph := by
  obtain ⟨U, H, pU, rU, -, off⟩ := exists_halves (K := K) (h.countable.union (L.countable.union X.countable))
  obtain ⟨T, cT, on⟩ := Discs.exists_many (eventually_all.2 fun j => (Discs.many_on (H.v j)).and (Discs.many_on (H.w j)))
  have half := h.half P st gen sur H pU rU (cT.mono inter_subset_left) (fun j => ⟨(on j).1.inter (off j).1, (on j).2.inter (off j).2⟩)
    (dZ.union_right (disjoint_right.2 fun _ x y => x.2 (.inl y))) (disjoint_left.2 fun _ x y => x.2 (.inr y))
  have o (u v) := (off u).1.mul (off v).2
  have l := h.limited
  refine .graph (e := fun n u v => limitBoundedOperator (B n).V fun _ => H.v u * H.w v) (half.congr fun n => .of_forall fun _ => ?_) (fun n u v x y => ?_) (fun n => ?_) (fun n u v => ?_)
    fun u v => P.exists_const (Bop.deep_zero_iff.1 ((H.deep_v u).mul (H.deep_w v))) ((o u v).mono (compl_subset_compl.2 subset_union_right))
  · rw [← limitBoundedOperator_mul _ (l n), ← limitBoundedOperator_add _ (.const _) ((l n).mul (.const _))]
  · rw [← limitBoundedOperator_mul _, mul_assoc, ← mul_assoc (H.w v), H.w_mul_v]; split <;> simp [H.mul_w]
  · rw [← limitBoundedOperator_add _, ← Fin.sum_univ_two fun j => H.v j * H.w j, H.sum, limitBoundedOperator_one]
  · rw [Commute, SemiconjBy, ← limitBoundedOperator_mul _ (l n), ← limitBoundedOperator_mul _ (.const _) (l n)]
    exact congrArg _ (funext fun i => (o u v).commute (h.term n i).1 (disjoint_compl_left_iff_subset.2 subset_union_left))

variable {Q : Fin 2 → Sheets.Power K X.𝒦} {F : ∀ i, Sheets.Fibre (Q i)} {ι : Type} [Fintype ι]

theorem _root_.SteinbergForms.Filling.Stokes.Passage.exists_sliced (ext : ∀ n, SitedFieldEmbedding (Q n).V.K (B n).V.K) (π : ∀ n, (B n).I → ℕ × (Q n).J)
    (tend : ∀ n, Tendsto (π n) (B n).𝒰 (uiter X.𝒦 (Q n).inner))
    (lim : ∀ n (Y : _ → K.Sub (Unit ⊕ Unit)) [HasLim (K := fun _ => K) Y], ext n ((Q n).V.lim Y) = (B n).V.lim fun i => Y (π n i))
    (pt : ∀ n, ∀ᶠ i in (B n).𝒰, (B n).index ((B n).out i) = (π n i).1 ∧ (B n).pt ((B n).out i) = (F n).pt (π n i))
    {τ} (tr : (F 0).IsTransport (F 1) τ) {Y : (Q 0).V.K.Sub ι} (mem : (F 0).field Y) (off : GaussianFoundations.On (L.sites ∪ X.sites)ᶜ Y) (pε : 0 < ε) :
    ∃ R, Sliced P.annulus R ∧ dist (ext 0 Y) (R 0) < ε ∧ dist (ext 1 (τ Y)) (R 1) < ε := by
  obtain ⟨E, ⟨α, β, _, _, f, p, ⟨A, eA⟩, eE⟩, near, near'⟩ := (F 0).exists_expr mem pε
  choose Z cZ oZ using fun u : α × β × ℕ => (Sheets.holo_le_terms (A u.1 u.2.1 u.2.2).2).2
  obtain ⟨U, sU, cU, oU⟩ := off
  obtain ⟨g, fix, dj⟩ := Crossing.Fibres.exists_clear (L.countable.union X.countable) cU (countable_iUnion cZ) (subset_compl_iff_disjoint_right.1 sU)
  have on (u v k z) (i : z ∈ Sheets.disc k) : (((A u v).move g k).1 z).On (g '' ⋃ u, Z u) :=
    (Bop.On.mono (oZ (u, v, k) ⟨z, i⟩) (subset_iUnion Z _)).perm g
  have s (u v) : Samples B _ ((A u v).move g) fun n i => ((F n).sample ((A u v).move g)).1 (π n i) := ⟨(countable_iUnion cZ).image g, on u v,
    fun n i => ⟨on u v _ _ ((F n).level_mem ..), Bop.deep_iff.2 (((F n).sample _).2.1 _)⟩, fun n => (pt n).mono fun i e => by rw [e.1, e.2]; rfl⟩
  refine ⟨fun n => ext n (perm g (E ⟨Q n, F n⟩)), ((Sliced.kerOf fun u v => .of_shares ((s u v).graph P st gen sur dj)).map p).congr fun n => ?_, ?_, ?_⟩
  · have e (u v) : (limitBoundedOperator (B n).V fun i => ((F n).sample ((A u v).move g)).1 (π n i)).val.graph = ext n (g • (F n).value (A u v)).val.graph := by
      obtain ⟨t, _, x, y⟩ := Sheets.to_limOp (Q n).V ((F n).sample ((A u v).move g))
      have := ((s u v).limited n).tame.sites
      have : HasLim (K := fun _ => K) fun i => (t (π n i)).graph := let ⟨T, c, o⟩ := ‹HasLim fun i => (t i).graph›; ⟨T, c, fun _ => o _⟩
      rw [← (((s u v).limited n).tends _).lim, ← Sheets.Fibre.value_move]
      exact .trans ((B n).V.lim_congr (((tend n).eventually x).mono fun _ e => by rw [e])) ((lim n fun i => (t i).graph).symm.trans (congrArg _ y))
    simp only [e, eE, ← eA, Crossing.Fibres.ker_toMap]; simp [Crossing.Fibres.kerOf]
  · rw [← oU g fix]; simpa using near
  · rw [← GaussianFoundations.On.fixed (τ.on mem ⟨U, .rfl, cU, oU⟩) fix]; simpa using near' tr

omit gen sur in
theorem _root_.SteinbergForms.Filling.Stokes.Passage.exists_sliced_of {J : ∀ n, SteinbergForms.Filling.Indexed (F n)} {V : ∀ n, SteinbergForms.Filling.Limit.Levels S.toCommon (uiter X.𝒦 (J n).power.inner) (J n).outer}
    {O : ∀ n, (V n).Orders} {d : ∀ n, ∃ t, ∀ o, ((V n).outline o).area.depth = t} {b : ∀ n, (O n).back = S.back}
    {e : ∀ n o, ((V n).outline o).area.centre = Roots.up ((J n).pt o)} (P : Passage (fun n => .of (J n) (V n) (O n) (d n) (b n) (e n)) X)
    (gen : ∀ n, (Built.of (J n) (V n) (O n) (d n) (b n) (e n)).IsGeneric (c n)) (sur : ∀ i, Surrounds X.A (c i) (inward (m + 1))) {τ}
    (tr : (J 0).base.IsTransport (J 1).base τ) {Y : (J 0).power.V.K.Sub ι} (mem : (J 0).base.field Y) (off : GaussianFoundations.On (L.sites ∪ X.sites)ᶜ Y) (pε : 0 < ε) :
    ∃ R : ∀ n, (J n).power.V.K.Sub ι, Sliced P.annulus R ∧ dist Y (R 0) < ε ∧ dist (τ Y) (R 1) < ε :=
  P.exists_sliced st gen sur (Q := (J · |>.power)) (F := (J · |>.base)) (fun _ => .id _) (fun _ => id) (fun _ => tendsto_id) (fun _ _ _ => rfl)
    (fun n => (J n).pt_outer.mono fun i h => ⟨congr($((J n).index_outer i).1), h⟩) tr mem off pε

end SteinbergForms.Filling.Chow
