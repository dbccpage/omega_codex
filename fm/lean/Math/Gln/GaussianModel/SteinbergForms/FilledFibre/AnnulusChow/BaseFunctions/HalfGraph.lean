import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.BaseFunctions.ColumnsNearGraph
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.BaseFunctions.LinearSections
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Main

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

variable (B Z) in
structure Samples (a : Sheets.Form K) (f : ∀ n, (B n).I → Bop K) : Prop where
  countable : Z.Countable
  «on» (k) : ∀ z ∈ Sheets.disc k, ((a k).1 z).On Z
  term (n i) : (f n i).On Z ∧ Deep 0 (f n i)
  eq (n) : ∀ᶠ i in (B n).𝒰, f n i = (a ((B n).index ((B n).out i))).1 (Sheets.level ((B n).index ((B n).out i)) ((B n).pt ((B n).out i)))

theorem Samples.limited {a f} (h : Samples B Z a f) (n) : Limited (B n).𝒰 (f n) := ⟨⟨Z, h.countable, (h.term n · |>.1)⟩, _, .of_forall (h.term n · |>.2)⟩

omit [MeasureSpace G] [m.AtLeastTwo] in
theorem Lines.member {l : Lines K} {α} (h : l.Solves α) (k) :
    (l.level m G k).Member {Q | ∃ (k : ℕ) (l : Lines K), l.level m G k = Q} (inward _) (fun _ _ => 1) 1 α 0 :=
  ⟨⟨k, l, rfl⟩, rfl, fun _ sub t => l.fills h (fun z i => abscissa_le k z (sub i)) fun r p => by
    obtain ⟨δ, p, h⟩ := near_abscissa k p
    obtain ⟨s, near, q⟩ := ((Cells.base_near t p).and self_mem_nhdsWithin).exists
    exact ⟨s, q, fun z i y a => h _ _ (near z i y a)⟩⟩

omit [m.AtLeastTwo] in
theorem Surrounds.mem {A c 𝒟} (h : Surrounds A c 𝒟) {z : Pt (m + 1)} (i : z.base ∈ A.set 0 ∨ ‖z.base - c.centre‖₊ ≤ Leaf.pw c.depth) : z ∈ 𝒟 :=
  let ⟨_, _, _, a, b, inside, dom⟩ := h.disc
  dom z ((i.elim (inside _) (·.trans (Leaf.negPower_anti (mod_cast b.le)))).trans (Leaf.negPower_anti (mod_cast a.le)))

omit [AdicField σ K] in
theorem len_range_le {p y : Bop K} (a : Deep 0 p) (b : Deep 0 y) (θ) : len y.lattice (lat p.val.range ⊔ ball θ) ≤ (y - p * y).len θ := by
  have l : (p * y).lattice ≤ lat p.val.range := (Bop.lattice_mul_le _ (Bop.deep_zero_iff.1 b)).trans (le_inf (p.span_lattice ▸ le_sub_span _) (Bop.deep_iff.1 a))
  have w := (y - p * y).lattice_within_ball θ; have : lat p.val.range ≤ ball 0 := inf_le_right
  refine (len_mono_left (show y.lattice ≤ (y - p * y).lattice ⊔ (lat p.val.range ⊔ ball θ) by
    simpa using (Bop.lattice_add_le (y - p * y) (p * y)).trans (sup_le_sup_left (le_sup_of_le_left l) _)) _).trans ?_
  rw [len_sup]; exact len_mono_right _ le_sup_right w

variable (st : Stocks S.back X) (gen : ∀ i, (B i).IsGeneric (c i)) (sur : ∀ i, Surrounds X.A (c i) (inward (m + 1))) {U : Bop K} (H : Copies 2 U 1) (pU : IsProj U)
  (rU : U.rank = 2⁻¹) (cT : T.Countable) (oH : H.On T) (dZ : Disjoint Z (L.sites ∪ X.sites ∪ T)) (dT : Disjoint T (L.sites ∪ X.sites))
include st gen sur pU rU cT oH dZ dT

set_option maxHeartbeats 400000 in
theorem Samples.exists_element {a f} (h : Samples B Z a f) (pε : 0 < ε) (n) : ∃ w, ∀ᶠ θ : ℕ in atTop, ∃ x ∈ X.ge countable_empty (low ·.2 (pole m w)),
    ∃ g : ∀ i, (B i).fibre.Pt → (B i).I → Bop K, (∀ i y, Limited (B i).𝒰 (g i y) ∧ ∀ k, Deep 0 (g i y k)) ∧
      (2⁻¹ - 4 * ε) * θ ≤ (B n).fibre.gauss.mean (fun y => (limitBoundedOperator (B n).V (g n y)).len θ) ∧ ∀ i, ∀ᶠ y in (B i).fibre.gauss.mean.ae,
        ((P.res i).res x y).lattice = (limitBoundedOperator (B i).V (g i y)).lattice ∧ ∀ᶠ k in (B i).𝒰, (graphKernelOperator H (f i k) * g i y k).len θ ≤ ε * θ := by
  obtain ⟨μ, pμ, holds⟩ := P.exists_holds gen n
  obtain ⟨tiny, ⟨cen, small, -⟩, ρ, ⟨pρ, ρε⟩, _, _, -, freq, serves⟩ :=
    (uniform_lines K L.toG L.toSL).exists_serves (b := S.back) Nat.AtLeastTwo.prop (sur n) pμ (generic_holds holds) pε
  obtain ⟨N, -, serves⟩ := serves _ (half_pos pρ)
  obtain ⟨w, pw, serves⟩ := serves (fun _ _ => 1) one_pos le_rfl
  obtain ⟨Y, int, sub⟩ := P.exists_interior gen
  obtain ⟨C, serves⟩ := (serves Y int).exists
  replace freq := freq.and_eventually <| Eventually.filter_mono (inf_le_left.trans inf_le_left) <|
    Setting.eventually_generic (p := fun _ z => z ∈ inward (m + 1)) fun _ e => Finset.mem_singleton.1 e ▸
      ((tendsto_generic tiny).eventually (generic_mem tiny (c n).centre)).mono fun _ e => (sur n).mem (.inr (e.trans_le (by simpa [Rim.size, cen] using small.le)))
  use w; filter_upwards [serves, (tendsto_natCast_atTop_atTop.const_mul_atTop pε).eventually_ge_atTop 1] with θ ⟨_, _, serves⟩ large
  have pθ := pos_of_mul_pos_right (one_pos.trans_le large) pε.le
  choose l sT dj sol δ pδ pin using fun k => exists_pin (m := m) (G := G) H pU rU (a k) (L.countable.union X.countable) cT h.countable oH (h.on k) dZ dT (half_pos pρ) pθ N
  have rank : (H.v 0 * H.w 0).rank = 2⁻¹ := rU ▸ le_antisymm (by grw [Bop.rank_mul_le_right, ← H.mul_w, Bop.rank_mul_le_left])
    (by simpa [← mul_assoc, H.w_mul_v, H.mul_w] using (Bop.rank_mul_le_left (H.w 0 * (H.v 0 * H.w 0)) (H.v 0)).trans (Bop.rank_mul_le_right ..))
  obtain ⟨p, flat, b, mem, serves⟩ := st.exists_form (Q := fun k => (l k).level m G k) countable_empty (fun k => (dj k).mono_right (by simp)) pw.le fun k =>
    serves (Lines.member (sol k) k) ((dj k).mono_right subset_union_left) <| freq.mono fun R ⟨⟨p, _⟩, inside⟩ => ⟨p, fun E _ d => ⟨H.v 0 * H.w 0,
      ((oH 0).1.mul (oH 0).2).mono fun _ i => Or.rec id (d.notMem_of_mem_left (sT k i)), H.orth.proj 0, one_mul _, mul_one _, by simp [rank, pρ.le], fun y h =>
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((pin k (h j).2.1 (inside j _ (R.point_mem j).2) (h j).1.deep).1 (h j).2.2) (by have := R.covolume_pos; unfold Setting.Listing.share; positivity)).trans (by
          rw [R.sum_share fun _ => _, Finset.sum_singleton]; linarith)⟩⟩
  obtain ⟨x, ge, E, g, cE, col, long, same⟩ := st.exists_element P gen countable_empty flat.1 flat.2 mem serves sub
  refine ⟨x, ge, fun i y k => g ((B i).index ((B i).out k)) (y k), fun _ _ =>
    ⟨⟨⟨_, cE, fun _ => (col ..).on.mono sdiff_subset⟩, _, .of_forall fun _ => (col ..).deep⟩, fun _ => (col ..).deep⟩, by linarith, fun i => ?_⟩
  filter_upwards [(same i).2, (B i).ae_points] with y e at'
  have piece (k) := (mem_points (at' k)).2
  use e; filter_upwards [h.eq i, (same i).1, sub i, (B i).levels.base_mem _ (.of_forall piece), (B i).levels.fine
    (p := fun o N => (Leaf.pw (((B i).levels.outline o).frameCircle N.depth).depth : ℝ) ≤ δ ((B i).index o)) fun o =>
      (((B i).levels.outline o).tendsto_pw_rim_depth.eventually (Ioc_mem_nhdsGT (pδ _))).mono fun _ h => .of_forall fun _ => .of_forall fun _ _ _ => h.2] with k eq afford sub base tiny
  obtain ⟨ν, pν, -, _, -, zone⟩ := int
  rw [eq]; exact ((pin _ (afford _ (at' k)) ((sur n).mem (.inl (set_anti _ pν.le (zone (sub (piece k))).1))) (col ..).deep).2 _
    ((B i).centre _ ▸ (Limit.Outline.mem_disc.1 base).trans tiny)).trans (by linarith [mul_le_mul_of_nonneg_right ρε pθ.le])

theorem Samples.half {a f} (h : Samples B Z a f) :
    Shares P.annulus fun n _ => (limitBoundedOperator (B n).V fun i => H.v 0 * H.w 0 + f n i * (H.v 1 * H.w 0)).val.range := by
  have l := h.limited
  have dp (n i) : Deep 0 (H.v 0 * H.w 0 + f n i * (H.v 1 * H.w 0)) := (H.orth.proj 0).deep.add ((h.term n i).2.mul ((H.deep_v 1).mul (H.deep_w 0) le_rfl))
  have lp (n) : Limited (B n).𝒰 fun i => H.v 0 * H.w 0 + f n i * (H.v 1 * H.w 0) := .add (.const _) ((l n).mul (.const _))
  have dq (n) : Deep 0 _ := norm_limitBoundedOperator_le (B n).V (.of_forall (dp n))
  refine .of_spans (κ := Fin 2 × Unit) (fun n η p => ⟨0, Unit, inferInstance, .of fun _ _ _ => limitBoundedOperator (B n).V fun i => H.v 0 * H.w 0 + f n i * (H.v 1 * H.w 0),
    fun _ _ => ⟨(_root_.map_zero (Divisor.std (m + 1))).symm ▸ .const (Bop.deep_zero_iff.1 (dq n)), fun _ => on_limitBoundedOperator _ (.of_forall fun i => ?_)⟩, by simpa⟩) fun η p => ?_
  · have o (j) := ((oH j).1.mul (oH 0).2).mono dT.subset_compl_right
    exact ((o 0).add (((h.term n i).1.mono (dZ.mono_right subset_union_left).subset_compl_right).mul (o 1))).mono
      (compl_subset_compl.2 ((P.holds n).sites.trans subset_union_right))
  choose w k using h.exists_element P st gen sur H pU rU cT oH dZ dT (div_pos p (show 0 < 9 by simp))
  obtain ⟨W, big⟩ := Finite.exists_le w
  refine ⟨W, Filter.skolem.1 <| show ∀ᶠ θ : ℕ in atTop, ∃ a : Matrix Unit (Fin 2 × Unit) X.B, (∀ u v, a u v ∈ P.annulus.sec (.std _ fun _ => W)) ∧
    ∀ i, ((B i).fibre.gauss.mean fun y => dist (Crossing.Fibres.cols θ (Crossing.Fibres.valueAt P.annulus a i y))
      (redMod θ (limitBoundedOperator (B i).V fun k => H.v 0 * H.w 0 + f i k * (H.v 1 * H.w 0)).val.range)) ≤ η from ?_⟩
  filter_upwards [eventually_all.2 k, eventually_gt_atTop 0] with θ k pθ
  choose x ge g lim long k using k
  let Q : Problem K (m + 1) G := ⟨∅, ∅, countable_empty, .rfl, 1, one_pos, fun _ _ _ _ => ∅, fun _ => .rfl, False.elim, False.elim, 1, .one, .one⟩
  refine (P.exists_matrix (Q := fun _ => Q) (α := fun _ => 2⁻¹) (ε := η / 9) (v := fun _ (_ : Unit) => 1) (g := fun i n => g n i)
    (V := fun i _ => (limitBoundedOperator (B i).V fun k => H.v 0 * H.w 0 + f i k * (H.v 1 * H.w 0)).val.range) countable_empty (Nat.cast_pos.2 pθ) big (fun _ => empty_disjoint _)
    (fun _ => ⟨fun _ => ⟨.one, .one, mul_one _⟩, 1, fun _ => .one, by simp [Q]⟩) ge (fun i n y => (lim n i y).1) (fun i n y k => ⟨(lim n i y).2 k, one_mul _⟩)
    (fun i n => (k n i).mono fun _ => And.left) (fun n => Weight.le_const _ fun _ => ?_) long fun i n _ => ?_).imp fun a h =>
      ⟨fun u v => Region.mem_sec (std_mem _) (h.1 u v), fun i => (h.2 i).trans (by simp [field])⟩
  · have a := Bop.rank_mul_le_right (limitBoundedOperator (B n).V fun i => H.v 0 * H.w 0 + f n i * (H.v 1 * H.w 0)) (limitBoundedOperator _ fun _ => H.v 0 * H.w 0)
    have b := (Bop.rank_mul_le_left ((limitBoundedOperator (B n).V fun _ => H.v 0 * H.w 1) * (1 - limitBoundedOperator _ fun _ => H.v 0 * H.w 0)) (limitBoundedOperator _ fun _ => H.v 1 * H.w 0)).trans
      (Bop.rank_mul_le_right ..)
    rw [Bop.rank_one_sub (by rw [← limitBoundedOperator_mul _, (H.orth.proj 0).idem]), ← limitBoundedOperator_one (B n).V, ← limitBoundedOperator_sub _, ← limitBoundedOperator_mul _, ← limitBoundedOperator_mul _] at b
    rw [← limitBoundedOperator_mul _ (lp n)] at a
    have e (i j x) : H.w i * (H.v j * x) = if i = j then U * x else 0 := by simp [← mul_assoc, H.w_mul_v]
    simp [add_mul, mul_sub, mul_assoc, e, H.mul_w] at a b; exact a.trans (by simp; linarith)
  have := bdd_len (a := fun y => limitBoundedOperator (B i).V (g n i y)) (fun y => norm_limitBoundedOperator_le _ (.of_forall (lim n i y).2))
    (M := fun _ => lat (limitBoundedOperator (B i).V fun k => H.v 0 * H.w 0 + f i k * (H.v 1 * H.w 0)).val.range ⊔ ball θ) (fun _ => le_sup_right) θ.cast_nonneg
  simp only [one_mul]
  refine (Weight.mono_ae _ (g := fun _ => η / 9 * θ) ((k n i).mono fun y ⟨_, k⟩ => ?_)).trans (by simp)
  obtain ⟨lg, dg⟩ := lim n i y
  refine (len_range_le (dq i) (norm_limitBoundedOperator_le _ (.of_forall dg)) θ).trans ?_
  rw [← limitBoundedOperator_mul _ (lp i) lg, ← limitBoundedOperator_sub _ lg ((lp i).mul lg)]
  refine le_of_tendsto (tendsto_len_limitBoundedOperator _ θ (lg.sub ((lp i).mul lg))) (k.mono fun j k => (((H.deep_v 1).neg.len_mul_left (θ := θ) (t := θ) _).trans k).trans_eq' ?_)
  have sum := H.sum; rw [Fin.sum_univ_two] at sum
  have com := ((h.term i j).1.commute (oH 1).1 (dZ.mono_right subset_union_right)).eq
  exact congrArg (Bop.len · (θ : ℝ)) (by rw [graphKernelOperator]; linear_combination (norm := noncomm_ring) sum * g n i y j + com * (H.w 0 * g n i y j))

end SteinbergForms.Filling.Chow
