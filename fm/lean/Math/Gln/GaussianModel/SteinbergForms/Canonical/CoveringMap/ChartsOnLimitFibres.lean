import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.LatticeDetection
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.LimitFrames
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.Main

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub PairedFactors
open SteinbergForms.Sections (Covering onField onField_K)
variable {n : ℕ} [n.AtLeastTwo] {ι : Type} {C : ι → Chart n} {Q : Common C} {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P]
  {S : Variety Ω G P} {v : S.Var} {T : Frame Ω G P}

structure Target.Carries [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (X : Target Y) (T : Frame Ω G P) (space : K.Sub Unit)
    (A : Cell G → Y.Pt → K.Sub Unit) : Prop where
  stalk : ∃ N ∈ X.V.frames, ∃ cell, Tendsto cell G.thin X.G.thin ∧ N.width = T.width ∧ N.sites = T.sites ∧ N.space = space ∧
    ∀ β, N.unit * (cell β).area = T.unit * β.area ∧ ∀ y, N.K (X.pt y) (cell β) = A β y
  sees : ∀ e > 0, ∀ᶠ β in G.thin, ∀ B ≤ space, β.area / G.vol T.width * (rk B - e) ≤ Y.gauss.mean fun y => exc B (A β y)

variable (Z : ∀ p, (C p).Twinned)

variable (Q v) in
def Common.Carries : Prop := ∀ T ∈ v.frames, ∃ (space : Q.F.Sub Unit) (A : Cell G → Family C Unit), Q.k space ∧ On T.sites space ∧ rk space = rk T.space ∧ (∀ β, Q.Mem (A β)) ∧
  ∀ p, letI := (C p).datum; (Z p).X.Carries T (Q.emb p space) (A · p)

variable {Z} [Finite ι]

theorem Common.Carries.exists_frameWithKernels (h : Q.Carries v Z) {δ} (m : T ∈ v.frames) (w : T.width = fun _ => δ) (off : ∀ p, Disjoint (C p).sites T.sites) :
    ∃ t : FrameWithKernels Q, (∀ p, t.From (Z p) δ) ∧ t.sites = T.sites := by
  obtain ⟨space, A, rational, o, rank, mem, h⟩ := h T m
  choose N mN cell thin width sites eq unit K using fun p => letI := (C p).datum; (h p).stalk
  let s := {β | ∀ p, letI := (C p).datum; (Z p).X.V.Fits (N p) (cell p β)}
  have fits : s ∈ G.thin := eventually_all.2 fun p => letI := (C p).datum; (thin p).eventually <| by
    filter_upwards [Cell.thin_support (Z p).X.nhd_mem, thin_peak (Z p).X (a := 0) (N p).width_pos] with _ a b using ⟨mN p, a, fun k => by simpa using b k⟩
  have fam (β : s) (p) : letI := (C p).datum; Fam (C p).Y T.sites (A β p) := by
    let := (C p).datum
    rw [← funext (K p β), ← sites p]; exact ⟨(Z p).X.reads (β.2 p) (sites p ▸ off p), fun _ => (N p).on_K ..⟩
  have pv := G.vol_pos T.width_pos; have pu := T.unit_pos
  refine ⟨{
    sites := T.sites, countable := T.countable, off, space, rational, Cell := s, thin := G.thin.comap (↑), neBot := .comap_of_range_mem inferInstance (by simpa)
    μ β := T.unit * β.1.area, small := by simpa using (Cell.tendsto_area_thin.comp tendsto_comap).const_mul T.unit
    K := (A ·), on_space := o, on β p := letI := (C p).datum; (fam β p).on, le β p y := by simp [← K, ← eq], mem := (mem ·)
    old β p := letI := (C p).datum; (fam β p).old, reads β p := letI := (C p).datum; (fam β p).reads
    exc_eq := (Cell.thin_ne_zero.comap _).mono fun β z => ⟨mul_pos pu (Cell.area_pos.2 z), fun p y => by let := (C p).datum; rw [← K, ← eq, (Z p).X.exc_K (β.2 p), unit]⟩
    list e pos := ?_ }, fun p => ⟨N p, mN p, _, (thin p).comp tendsto_comap, (width p).trans w, sites p, eq p, .of_forall (K p ·)⟩, rfl⟩
  obtain ⟨η, pη, lt, small⟩ := ((eventually_lt_nhds one_pos).and (eventually_le_nhds (show 0 < e * (T.unit * G.vol T.width) / 3 by positivity))).exists_gt
  filter_upwards [Cell.thin_ne_zero.comap _, (Cell.tendsto_area_thin.eventually_le_const pv).comap _,
    (eventually_all.2 fun p => letI := (C p).datum; (h p).sees _ (pow_pos pη 2)).comap _] with β z one sees p
  let := (C p).datum
  have pa := Cell.area_pos.2 z
  obtain ⟨c, k⟩ := Map.list_of_ranks (fam β p) T.countable (off p) ((Q.emb p).on o) ⟨div_pos pa pv, (div_le_one pv).2 one⟩ pη lt (sees p)
  refine ⟨c / rk space, fun d q Λ l => ?_⟩
  have w : Λ ≲ ball 0 := l.trans_within (by within)
  replace k := k d q (twist d Λ) (by simpa using (twist d).mono l)
  have same (X) : len (twist d Λ) (ball d ⊔ sub X) = len Λ (ball 0 ⊔ sub X) := by simpa using len_twist d Λ (ball 0 ⊔ sub X)
  simp only [same, show len (twist d Λ) (ball d) = _ by simpa using same ⊥] at k
  refine le_trans ?_ k
  grw [small, rank, T.rk_space]; exact le_of_eq (by field_simp)

def Twigs.of (h : Q.Carries v Z) : Twigs Q where
  Fun B := Q.Mem B ∧ ∀ p, letI := (C p).datum; HodgeMetricFramesVote.Approx (C p).Y {(C p).Y.gauss.mean} (B p)
  mem := And.left
  Line w η B := Q.Mem B ∧ ∀ p, letI := (C p).datum; HodgeMetricFramesVote.Approx (C p).Y {(C p).Y.gauss.mean} (B p) ∧ (Z p).X.IsLine w η (B p)
  line_mono h l := ⟨h.1, fun p => let ⟨a, _, L, χ, k, _, f, fit, d, w, r, s, m⟩ := h.2 p
    ⟨a, _, L, χ, k, ‹_›, f, fit, d, fun i => ⟨by grw [(w i).1, l], (w i).2.trans l⟩, by grw [r, l], s, m.trans l⟩⟩
  line h := ⟨h.1, (h.2 · |>.1)⟩
  reads p h := letI := (C p).datum; (h.2 p).reads
  frames δ := {T | ∀ p, T.From (Z p) δ}
  exists_frame u δ pos := by
    obtain ⟨T, m, w, d⟩ := v.exists_frame_off (w := fun _ => δ) (u.union (Set.countable_iUnion fun p => letI := (C p).datum; (C p).Y.countable)) fun _ => pos
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
    obtain ⟨t, k, e⟩ := h.exists_frameWithKernels m w fun p => (d.2 p).symm
    exact ⟨t, k, e ▸ d.1.symm⟩
  few m _ a _ b := eventually_all.2 fun p => (m p).eventually_hasFewSections a b
  product_line_bound w _ a _ b _ c := (eventually_all.2 fun p => FrameWithKernels.From.product_line_bound Q (Z p) w a b c).mono fun _ k T m _ B l p U u d e o =>
    letI := (C p).datum; k p T (m p) (B p) U (l.2 p).2 ((l.2 p).1.reads u d o) u d e o

theorem Twigs.of_slow (h : Q.Carries v Z) (pure : (of h).Pure) (sep : ∀ p {a : Type} [Finite a] {B : Family C a}, Q.Mem B → letI := (C p).datum; (Z p).X.Tells (B p)) :
    (of h).Slow := (of h).slow Z pure id (fun l p => (l.2 p).2) sep

namespace Sequence
variable [IsRich Ω] [SteinbergRankThree.Datum] {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} (𝒴 : Sequence n V)
  (Φ : Width →L[ℝ] Width)

variable (v) in
structure Coverings where
  map (i) : Covering v (𝒴.Y i)
  pulls (i) : (map i).Pulls Φ
  bound_eq (i) : (map i).V.bound = S.bound
  nhd_eq (i) : (map i).V.nhd = S.nhd
  dim : G.m + 1 = n

namespace Coverings
variable {𝒴 Φ} (c : 𝒴.Coverings v Φ) (L : 𝒴.Limit)

abbrev maps : 𝒴.Maps G Φ := ⟨_, (c.map · |>.V), (c.map · |>.φ.pt), _, _, c.bound_eq, c.nhd_eq, c.dim, (c.pulls · |>.framed)⟩

def val (x : L.Pt) ⦃κ : Type⦄ [Finite κ] (A : Ω.Sub κ) : V.K.Sub κ := V.lim fun i => (c.map i).φ.emb (L.pt x i) (onField (c.map i).hom A)

theorem approx {A : Ω.Sub Unit} (m : v.field A) : HodgeMetricFramesVote.Approx L.toFibre {L.gauss.mean} (c.val L · A) := (spanning_emb c.pulls m).approx L

theorem carries {j : PartialFieldEmb v.const V.K} (m : T ∈ v.frames) (e : j T.space = V.lim fun i => (c.map i).hom.emb T.space) (h : Map.Dominates v j L.gauss.mean (c.val L)) :
    (c.maps.target L).Carries T (j T.space) fun β x => c.val L x (T.K v.pt β) := by
  refine ⟨?_, fun _ => h.thin m⟩
  have mem (i) := (c.map i).var.subset ((c.map i).hom.mem m)
  obtain ⟨N, l, width, unit, sites⟩ := c.maps.exists_isLim L (T := fun i => (c.map i).hom.frame T) (w := T.width) (r := T.unit) T.countable fun i =>
    ⟨(c.map i).V.subset_full (mem i), (c.pulls i).framed.choose.algebraic (mem i), by simpa using (c.map i).hom.width_eq m, by simpa using (c.map i).hom.unit_eq m,
      ((c.map i).hom.sites_eq m).le⟩
  refine ⟨N, ⟨_, l⟩, id, tendsto_id, width, sites, by simp only [e, ← l.space, (c.map _).hom.map_space m], fun β => ⟨unit ▸ rfl, fun x => (l.K x β).symm.trans ?_⟩⟩
  simp only [val, onField_K _ m, (c.map _).φ.emb_K ((c.map _).φ.generic _) ((c.map _).hom.mem m)]

end Coverings
end Sequence

end SteinbergForms.Canonical
