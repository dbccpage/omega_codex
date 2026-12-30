import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.CommonValuedField
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Main

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology MeasureTheory
open SteinbergRankThree (Bop)
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} {ι : Type} [Finite ι] {S : Set Position}

namespace Approach.Limit
variable [SteinbergRankThree.Datum] {A : Approach X 𝒱} (L : A.Limit) {Z : A.Side}

theorem side_iff (h : A.Cuts S Z) : ∀ᶠ x in L.fibre.gauss.mean.ae, L.side Z x ↔ L.gauss.pos x ∈ S := by
  refine Eventually.mp ((Weight.ae_iff _).2 ((Weight.prob_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_))) (L.ae_side h)
  obtain ⟨U, sub, o, l⟩ := Set.exists_isOpen_lt_of_lt (μ := Position.haar) (frontier S) (.ofReal ε) (by simpa [h.null])
  simpa using! (FunctionFieldWithConstants.prob_le_of_law L.law isClosed_frontier o sub).trans (ENNReal.toReal_le_of_le_ofReal p.le l.le)

variable [IsRich E'] [IsRich Fn] [𝓜.S.Generating]

theorem separates (h : A.Cuts S Z) (sees : A.Sees (· ∈ S)) (s b) : (L.target s).funs.Separates L.fibre.gauss.mean {x | L.side Z x = b} := by
  have inv (i) := ((L.coverings s).maps.framed i).choose_spec
  have atoms := L.atoms s inv
  intro θ p ε e
  refine ((L.isMatch s (X.hasSpecialPoints ∅)).separates (A := cond b S Sᶜ) (L.homogeneous s _) atoms inv (by cases b <;> simp [h.null])
    (fun _ _ t => by have := sees.twin t; cases b <;> simp_all) θ p ε e).imp fun _ => .imp_right <| .imp_right <| le_of_eq_of_le <| Weight.congr_ae _ <| (L.side_iff h).mono fun x k => ?_
  congr 1; cases b <;> simp [← k]

end Approach.Limit

namespace TransportedApproach
variable (R : TransportedApproach X 𝒱)

abbrev Side := letI := R.datum; R.A.Side

abbrev ratio : ℕ := letI := R.datum; R.A.ratio

instance : NeZero R.ratio := letI := R.datum; inferInstanceAs (NeZero R.A.ratio)

structure Cuts (S : Set Position) (Z : R.Side) : Prop where
  cuts : letI := R.datum; R.A.Cuts (R.f.symm ⁻¹' S) Z
  sees : R.Sees (· ∈ S)

variable {R} in
theorem Cuts.null {Z} (h : R.Cuts S Z) : Position.haar (frontier S) = 0 := letI := R.datum
  ((R.law.symm R.f.toMeasurableEquiv).measure_preimage_equiv _).symm.trans ((congrArg _ (R.f.symm.preimage_frontier S)).trans h.cuts.null)

instance (L : R.Limit) : letI := L.chart.datum; Filling.HasRationals L.chart.K := letI := R.datum; L.sequence.hasRationals

variable {R} in
abbrev Limit.side (L : R.Limit) (Z : R.Side) : L.chart.Pt → Bool := letI := R.datum; Approach.Limit.side L Z

variable [IsRich E'] [IsRich Fn] [𝓜.S.Generating]

variable {R} in
abbrev Limit.twinned (L : R.Limit) : L.chart.Twinned := letI := R.datum; Approach.Limit.twinned L R.s

namespace Ground
variable {R : Bool → TransportedApproach X 𝒱} {L : ∀ p, (R p).Limit} (G : Ground L) (h : Linked R)

def common : Common (L · |>.chart) := (Sampled.common (C := (L · |>.chart)) Position.haar (h.sampled L) (fun _ => rfl) (L · |>.law) G.comm G.scales G.flips).restrict
  fun p => letI := (R p).datum; (L p).twinned.X.funs.piecewise (L p).chart.mean

instance : (G.common h).Full := ⟨fun _ => trivial⟩

theorem mem (B : Fn.Sub ι) : (G.common h).Mem fun p x => (L p).gauss.val x B :=
  ⟨⟨.of_forall fun q => (h.sampled L).isLocal G.comm q B, (exists_on B).imp fun _ => .imp_right fun o _ _ => Point.on _ o⟩,
    fun p => letI := (R p).datum; (((L p).isMatch (R p).s (X.hasSpecialPoints ∅)).val_mem B).piecewise⟩

theorem carries : (G.common h).Carries 𝓜.v (L · |>.twinned) := fun N m => by
  obtain ⟨B, -, e⟩ := 𝓜.const_eq.le (𝓜.v.const_space m)
  replace e : 𝓕.const B = _ := e
  refine ⟨G.incl B, _, trivial, G.incl.on (𝓕.const.on_iff.1 (e ▸ N.on_space)), (G.incl.rk_eq B).trans (e ▸ (𝓕.const.rk_eq B).symm), fun β => G.mem h (N.K 𝓜.v.pt β), fun p => ?_⟩
  let := (R p).datum
  have k := (L p).isMatch (R p).s (X.hasSpecialPoints ∅)
  have := ((L p).coverings (R p).s).carries (L p).fibre m (k.space N m) k.dominates
  simp only [← e, Approach.Limit.const_eq, Approach.Limit.val_coverings] at this
  exact (show (G.common h).emb p (G.incl B) = _ from congr($(G.comm p) B)) ▸ this

theorem cuts {Z} (k : ∀ p, (R p).Cuts S ((Z : ∀ p, (R p).Side) p)) : (G.common h).rational.Cuts fun p => (L p).side (Z p) := fun b ε pos => by
  classical
  let A {K : Lin} [Tensor K] (c : Bool) := (if c = b then 1 else 0 : K.Map Unit Unit).graph
  have emb (p c) : G.emb p (A c) = A c := by unfold A; split <;> simp [Hom.map_graph]
  refine (Common.Mem.near (Q := G.common h) (A := fun p x => A ((L p).side (Z p) x)) ⟨⟨(measure_eq_zero_iff_ae_notMem.1 (k true).null).mono fun q f δ z =>
    (IsLocal.const (coord := X.coord) (𝒢 := (L · |>.gauss)) (e := G.emb) (q := q) (A (q ∈ S)) δ z).imp fun _ near p => ?_,
    ∅, by simp, fun p _ => by simp only [A]; split; exacts [(.one : (1 : Bop (L p).chart.K).On ∅), (.zero : (0 : Bop (L p).chart.K).On ∅)]⟩, fun p => letI := (R p).datum
      ⟨Bool, inferInstance, (L p).side (Z p), fun c _ => A c, (L p).separates (k p).cuts (k p).sees _, fun _ => FunctionFieldWithConstants.const .., fun _ => rfl⟩⟩).mono (half_pos pos).le
    fun _ _ => by simp only [A]; split <;> simp
  let := (R p).datum
  have : ∀ᶠ r in 𝓝 q, r ∈ S ↔ q ∈ S := by
    obtain m | m := (compl_frontier_eq_union_interior (s := S)).le f <;>
      exact mem_of_superset (mem_interior_iff_mem_nhds.1 m) fun _ _ => by have := interior_subset m; simp_all only [Set.mem_compl_iff, Set.mem_ofPred]
  filter_upwards [((L p).side_iff (k p).cuts).filter_mono inf_le_left, (this.comap (L p).gauss.pos).filter_mono inf_le_right, near p] with x a c near
  rwa [show (L p).side (Z p) x = decide (q ∈ S) from Bool.eq_iff_iff.2 (by simpa using a.trans c), ← emb]

end Ground
end TransportedApproach
end SteinbergForms.Canonical
