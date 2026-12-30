import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.Defs
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.ExternalProduct
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.TwoEdgeBounds
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.Main

noncomputable section
namespace SteinbergForms.Sections.Mapping.Over.Pairing
open GaussianFoundations Maass Filter Topology Filling Finset Crossing.Diagonal MeasureTheory
open RankTwoForms (ValuedField)
open Lifting.Nets (window)
open Lifting.Field (diagonals)
open Filling.Divisor (poles deg)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type}
  [MulAction G P] {X : Variety Ω G P} {F : X.Ground} {Y : Fibre n K} {μ : Mapping G Y} {o : μ.Over F} {𝒰 : Ultrafilter ℕ} {e : G → ℝ} {Z : Bool → Y.Pt → Bool} {q : Bool → ℕ}
  [∀ c, NeZero (q c)] {D : Bool → Filling.Divisor n} {x : ℝ} (p : o.Pairing 𝒰 e Z q D x) {V : ℕ} {M : Frame Ω G P} {β : ℕ → Cell G}
set_option linter.unusedSectionVars false

abbrev deal (β : ℕ → Cell G) (c : Bool) (t : ℕ) : Cell G := β (t.bit c)

theorem forall_bit {k} {Q : ℕ → Prop} : (∀ r < 2 * k, Q r) ↔ ∀ c, ∀ t < k, Q (t.bit c) :=
  ⟨fun h c t l => h _ (by cases c <;> simp <;> omega), fun h r l => r.bit_bodd_div2 ▸ h _ _ (by rw [Nat.div2_val]; omega)⟩

theorem eventually_two {α : Type} {l : Filter α} {Q : α → α → Prop} (h : ∀ᶠ a in l, ∀ᶠ b in l, Q a b) : ∀ᶠ x in soon l 0 2, Q (x 0) (x 1) :=
  Eventually.mp (p := fun x => ∀ᶠ b in l, Q (x 0) b) (soon_le le_rfl two_pos (eventually_next.2 fun _ => h.mono fun _ h _ e _ => e ▸ h)) <| soon_le zero_le_one one_lt_two <|
    eventually_next.2 fun x => (eventually_imp_distrib_left.2 (id (α := ∀ᶠ b in l, Q (x 0) b))).mono fun _ h _ e k => by rwa [e, k 0 one_pos]

variable (μ) in
theorem eventually_slender : ∀ᶠ β in nested G.thin, Slender μ β :=
  (nested_forall fun _ => (eventually_thin_cell_and_star μ.V).and Cell.thin_ne_zero).mono fun _ h t => and_assoc.1 (h t)

include o in
theorem slim_deal_of_slender (h : Slender μ β) (c t) : Cyc.FitsUnitWidthFrames X (deal β c t) ∧ Cyc.FitsUnitWidthFrames X (deal β c t).star :=
  have k {α} (h : Cyc.FitsUnitWidthFrames μ.V α) : Cyc.FitsUnitWidthFrames X α := ⟨o.nhd_eq ▸ h.1, o.bound_eq ▸ h.2⟩; ⟨k (h _).1, k (h _).2.1⟩

theorem fix_line (c) : ∀ s ∈ p.W c, cond c 1 p.π s = s := fun s m => by cases c; exacts [p.fix _ s (.inr m), rfl]

abbrev path (h : Slender μ β) (c) := (o.path (p.A c) (p.ℓ c) (p.room c) p.three (p.wide c) p.long (slim_deal_of_slender (o := o) h c)).moved fun s m =>
  p.fix_line c s ((p.ℓ c).sites_path (deal β c) (p.L + 1) m)

abbrev home : Set Site := Y.sites ∪ {s | p.π s ≠ s}

def div (c : Bool) (t : ℕ) : Filling.Divisor n := D c + poles n (μ.Φ ((p.L + 1 - t) • (p.ℓ c).ω))

theorem nonneg (c) (t : ℕ) : 0 ≤ μ.Φ (t • (p.ℓ c).ω) := μ.nonneg (nsmul_nonneg (fun a => zero_le_one.trans ((p.ℓ c).bounds a).1) t)

theorem wide_div (c t) : μ.Wide (p.div c t) := (p.wide c).wider (by rw [div, map_add, Divisor.deg_poles]; exact le_add_of_nonneg_right (p.nonneg _ _))

variable (V M) in
structure Suits (B : ScaledJetEmbedding p.A) : Prop where
  mem : M ∈ F.frames
  one : 1 ≤ M.width
  apart (c) : Disjoint M.sites (p.W c)
  off (c) : Disjoint B.sites (M.sites ∪ p.W c)
  perm (c) : (B.E c).π = cond c 1 p.π
  bears (c) : B.Bears μ c V (p.div c 0) (max 2 ‖M.width‖)

namespace Suits
variable {p} {B : ScaledJetEmbedding p.A} (h : p.Suits V M B) (g : G)

def zip : Zip μ V (2 * p.L + 1 + 1) (max 2 ‖M.width‖) B :=
  have sub (c t) := (o.sites_eq ((p.ℓ c).mem t)).trans_subset ((p.ℓ c).sub t)
  have w (a) : (o.frame M).width a ∈ Set.Icc 1 (max 2 ‖M.width‖) := (o.width h.mem).symm ▸ ⟨h.one a, le_max_of_le_right ((le_abs_self _).trans (norm_le_pi_norm M.width a))⟩
  have d := (h.off true).mono_right ((o.sites_eq h.mem).trans_le le_sup_left)
  { T r := r.casesOn ((o.frame M).translate g) fun r => r.casesOn (o.frame M) fun r => o.frame ((p.ℓ r.bodd).T r.div2)
    D r := p.div r.bodd r.div2
    c := Nat.bodd
    succ := Nat.bodd_succ
    mem r := r.casesOn (μ.var.translate_mem (o.mem h.mem) g) fun r => r.casesOn (o.mem h.mem) fun _ => o.mem (Line.mem ..)
    width r := r.casesOn w fun r => r.casesOn w fun r a => by
      dsimp only; rw [o.width (Line.mem ..)]; exact (Line.width_mem ..).imp_right le_max_of_le_left
    off r := r.casesOn d fun r => r.casesOn d fun r => (h.off r.bodd).mono_right (le_sup_of_le_right (sub ..))
    apart {s r} l := by
      have d := (h.apart _).mono (o.sites_eq h.mem).le (sub r.bodd r.div2)
      obtain _ | _ | s := s; exacts [d, d, by
        have ne : s.div2.bit s.bodd ≠ r.div2.bit r.bodd := by simp only [Nat.bit_bodd_div2]; omega
        change Disjoint (o.frame ((p.ℓ s.bodd).T s.div2)).sites (o.frame ((p.ℓ r.bodd).T r.div2)).sites
        generalize s.bodd = a, r.bodd = b at ne
        obtain rfl | ne := eq_or_ne a b
        · rw [o.sites_eq (Line.mem ..), o.sites_eq (Line.mem ..)]; exact (p.ℓ a).apart (mt (congrArg _) ne)
        have d := p.apart.mono le_sup_right le_sup_right
        refine .mono (sub ..) (sub ..) ?_; cases a <;> cases b; exacts [(ne rfl).elim, d.symm, d, (ne rfl).elim]]
    base := .inr rfl
    step {r} l := by
      change _ = _ + poles n (μ.Φ (o.frame ((p.ℓ r.bodd).T r.div2)).width)
      rw [o.width (Line.mem ..), Line.width, show (r + 2).bodd = r.bodd by simp, div, div, add_assoc, ← map_add, ← map_add, ← succ_nsmul]
      congr 4; simp only [Nat.div2_val]; omega
    wide _ := p.wide_div ..
    bears r :=
      have l : B.div r.bodd (p.div r.bodd r.div2) (fun _ => V + n) ≤ B.div r.bodd (p.div r.bodd 0) fun _ => V + n := add_le_add (add_le_add le_rfl (by
        obtain ⟨t, e⟩ := Nat.exists_eq_add_of_le (Nat.sub_le (p.L + 1) r.div2)
        conv_rhs => rw [Nat.sub_zero, e, add_nsmul, map_add, map_add]
        exact le_add_of_nonneg_right (by
          rw [poles, LinearMap.sum_apply]; exact sum_nonneg fun k _ => Finsupp.single_nonneg.2 (p.nonneg _ _ k)))) le_rfl
      ⟨(Divisor.deg_le l).trans (h.bears _).1, fun T m w d ψ s E k => (h.bears _).2 T m w d ψ s E (k.trans l)⟩ }

theorem T_bit (c t) : (h.zip g).T (Nat.bit c t + 2) = o.frame ((p.ℓ c).T t) := show o.frame ((p.ℓ (t.bit c).bodd).T (t.bit c).div2) = _ by rw [Nat.bodd_bit, Nat.div2_bit]

theorem start (β) : (h.zip g).whole 0 = B.whole (!true) (p.div false 0) (p.div true 0) (o.frame M).space ∧
    (h.zip g).null β 0 = B.null μ (!true) (p.div false 0) (p.div true 0) (o.frame M).space ⊥ ((o.frame M).translate g) (o.frame M) (β 0) (β 1) := by
  have e : (h.zip g).space 0 = (o.frame M).space := by simp only [Zip.space, range_add_one, inf_insert, range_zero, inf_empty, inf_top_eq]; exact inf_idem _
  rw [Zip.whole, Zip.null, e]; exact ⟨rfl, rfl⟩

theorem area_eq (L) : (h.zip g).area β (2 * L + 1 + 1) = ∏ c, (p.ℓ c).scale (deal β c) L := by
  have u (c t) : ((h.zip g).T (Nat.bit c t + 2)).unit = ((p.ℓ c).T t).unit := by simpa [h.T_bit] using o.unit_eq ((p.ℓ c).mem t)
  have k (L) : (h.zip g).area β (2 * L) = ∏ c, (deal β c 0).area * ∏ t ∈ range L, ((p.ℓ c).T t).unit * (deal β c (t + 1)).area := by
    induction L with
    | zero => simp [Zip.area, mul_comm, deal]
    | succ L ih => rw [Nat.mul_succ, Zip.area_succ, Zip.area_succ, ih]; simp only [Fintype.prod_bool, prod_range_succ, ← u _ L, deal, Nat.bit_true, Nat.bit_false]; ring_nf
  exact k (L + 1)

theorem space_eq : (h.zip g).space (2 * p.L + 1 + 1) =
    o.emb (Cycle.spaces ((p.ℓ true).path (deal β true) (p.L + 1))) ⊓ o.emb (alone M).space ⊓ o.emb (Cycle.spaces ((p.ℓ false).path (deal β false) (p.L + 1))) := by
  have k (c L A) : A ≤ o.emb (Cycle.spaces ((p.ℓ c).path (deal β c) L)) ↔ ∀ t < L, A ≤ (o.frame ((p.ℓ c).T t)).space := by
    rw [(o.map_spaces _ (p.room c).inside L).2]
    induction L with
    | zero => simp [Chain.source]
    | succ L ih => rw [Nat.forall_lt_succ_right, ← ih]; exact le_inf_iff
  refine eq_of_forall_le_iff fun A => ?_
  simp only [Zip.space, Finset.le_inf_iff, mem_range, le_inf_iff, k, space_alone, o.map_space h.mem]
  rw [Nat.forall_lt_succ_left, Nat.forall_lt_succ_left]; erw [forall_bit (k := p.L + 1)]
  simp only [h.T_bit, Bool.forall_bool]
  exact ⟨fun h => ⟨⟨h.2.2.2, h.1⟩, h.2.2.1⟩, fun h => ⟨h.1.2, h.1.2, h.2, h.1.1⟩⟩

theorem rel_eq (s : Slender μ β) : letI l (c g) := Cycle.links ((p.ℓ c).stop (deal β c) p.L) ((p.ℓ c).path (deal β c) p.L) (alone M) g
    (h.zip g⁻¹).rel β (2 * p.L + 1 + 1) = diagonals o.emb ((h.zip g⁻¹).space (2 * p.L + 1 + 1)) (l true 1 ++ l false g) := by
  rw [Zip.rel]; generalize (h.zip g⁻¹).space (2 * p.L + 1 + 1) = C
  refine eq_of_forall_ge_iff fun A => ?_
  have le (l) : diagonals o.emb C l ≤ A ↔ ∀ x ∈ l, C ⊓ o.emb x ≤ A := by simp [diagonals]
  have last (c L) : ((p.ℓ c).path (deal β c) L).getLastD ((p.ℓ c).stop (deal β c) L) = (p.ℓ c).stop (deal β c) 0 := by
    induction L <;> simp only [Line.path, List.getLastD_cons, List.getLastD_nil, *]
  have k (c u) (e : (h.zip g⁻¹).T (Nat.bit c 0) = (o.frame M).translate u⁻¹) :
      (∀ x ∈ Cycle.links ((p.ℓ c).stop (deal β c) p.L) ((p.ℓ c).path (deal β c) p.L) (alone M) u, C ⊓ o.emb x ≤ A) ↔
        ∀ t < p.L + 1, C ⊓ ((h.zip g⁻¹).T (t.bit c + 2)).D ((h.zip g⁻¹).T (t.bit c)) (β (t.bit c)) ≤ A := by
    have tie := o.emb_relations_alone ((p.ℓ c).mem 0) (F.translate_mem h.mem u⁻¹) (Line.one_le _ _) h.one ((h.apart c).symm.mono_left (Line.sub ..)) (slim_deal_of_slender (o := o) s c 0).1
    rw [o.frame_translate h.mem, Scaling.one_aut, ← e] at tie
    rw [Cycle.links, List.forall_mem_append, ← le, o.map_edges _ (slim_deal_of_slender (o := o) s c · |>.1), last, Nat.forall_lt_succ_left, and_comm]
    simp only [List.forall_mem_singleton, Finset.sup_le_iff, mem_range, h.T_bit, ← tie]
    simp [Cycle.Stop.edgeDiagonal, deal, show ∀ t, Nat.bit c (t + 1) = t.bit c + 2 by cases c <;> exact fun _ => rfl, h.T_bit]
  rw [le, List.forall_mem_append, k true 1 (by simp; rfl), k false g rfl, and_comm]
  simp only [Finset.sup_le_iff, mem_range]
  exact (forall_bit (k := p.L + 1)).trans Bool.forall_bool

end Suits

theorem exists_reads : ∃ b > 0, ∃ W : ℕ, ∀ᶠ V in atTop, ∀ {M B} (h : p.Suits V M B) {β} (s : Slender μ β) {g y}, p.R.Pairs 𝒰 (p.path s true) (p.path s false) (alone M) g y →
    letI w := (h.zip g⁻¹).whole (2 * p.L + 1 + 1); letI z := (h.zip g⁻¹).null β (2 * p.L + 1 + 1)
    (∀ t δ, B.Holds V w z t δ → |B.ratio * M.unit * y - t| ≤ b * δ) ∧ |B.ratio * M.unit * y| ≤ W * ∑ d ∈ window _ (V + n), exc (w d) (z d) := by
  obtain ⟨b, pos, W, k⟩ := exists_unpacks p.A μ
  refine ⟨b, pos, W, k.mono ?_⟩
  rintro V k M B h β s g y ⟨a, b, x, z, e⟩
  set Z := h.zip g⁻¹
  have T (c) : Z.T (Nat.bit c p.L + 2) = _ := h.T_bit ..
  have E (c) : Z.D (Nat.bit c (p.L + 1)) = D c := show p.div _ _ = _ by rw [Nat.bodd_bit, Nat.div2_bit]; simp [div]
  have eq : Z.whole (2 * p.L + 1 + 1) = B.whole (!true) (D false) (D true) (Z.space (2 * p.L + 1 + 1)) ∧ Z.null β (2 * p.L + 1 + 1) = B.null μ (!true) (D false) (D true)
      (Z.space (2 * p.L + 1 + 1)) (Z.rel β (2 * p.L + 1 + 1)) (o.frame ((p.ℓ false).T p.L)) (o.frame ((p.ℓ true).T p.L)) (deal β false (p.L + 1)) (deal β true (p.L + 1)) := by
    rw [← T, ← T, ← E, ← E, ← show Z.c (2 * p.L + 1 + 1) = !true from Nat.bodd_bit false (p.L + 1)]; exact ⟨rfl, rfl⟩
  rw [eq.1, eq.2, (Zip.swap ..).2, (Zip.swap (μ := μ) _ _ _ _ ⊥ (Z.T 0) (Z.T 0) 0 0).1, mul_assoc, show M.unit * y = a - b by simpa [Tuple.unit] using e]
  simp only [Lifting.Field.Frames.frame_moved, Acting.frame_eq] at x z
  refine k B p.R (𝒰 := 𝒰) (T := fun c => o.frame ((p.ℓ c).T p.L)) (α := (deal β · (p.L + 1))) (fun c => ⟨h.perm c, ?_, T c ▸ ⟨Z.mem _, Z.off _⟩⟩) (Z.on_inf fun t _ => Z.off t)
    (On.mono Z.rel_succ.1 (Set.compl_subset_compl.2 le_sup_left)) (Finset.sup_le fun _ _ => inf_le_left) ?_ ?_
  · have := (Z.bears (Nat.bit c (p.L + 1))).1
    rwa [E, show Z.c _ = c from Nat.bodd_bit ..] at this
  · rw [h.space_eq (β := β)]; exact x
  rw [h.rel_eq g s, h.space_eq (β := β)]; exact z

variable (pure : Pure μ) (all : μ.V.frames ⊆ μ.var.frames) {θ : ℝ} (deep : 0 < θ) (labels : ∀ i, HasLabel Y μ.V μ.φ.pt {y | Z false y = i} θ) (sides : ∀ c, Labelled Y (Z c) θ)
  (toric : ∀ c, D c ∈ Cover.Points.toric n) {f : G → ℝ} (bound : ∀ g, |f g| ≤ 1)
  (turn : ∀ g, e g ≠ 0 → ∃ u, Turns μ (Z false) g⁻¹ u ∧ Y.gauss.mean.prob {y | Z true y ∧ Z false (μ.T.move u y)} = f g)
include pure all deep labels sides toric bound turn

set_option maxHeartbeats 800000 in
theorem mem_fading {g₀} (ne : e g₀ ≠ 0) (m : Cyc.Wide F M 1 (p.home ∪ ⋃ c, (p.S c)ᶜ ∪ p.W c)) {y : _ → G → ℝ}
    (pairs : ∀ β (s : Slender μ β) g, p.R.Pairs 𝒰 (p.path s true) (p.path s false) (alone M) g (y β g)) :
    (fun β g => y β g / (∏ c, (p.ℓ c).scale (deal β c) p.L) - crossing q μ * f g) ∈ fading G.thin (2 * p.L + 4) (Slender μ) e.support := by
  have off := m.off
  simp only [Set.disjoint_union_left (s := p.home), Set.disjoint_iUnion_left, Set.disjoint_union_left (t := p.W _)] at off
  have home (c) : Disjoint p.home ((p.S c)ᶜ ∪ p.W c) := ((Set.disjoint_compl_right_iff_subset.2 (p.A c).action.le).union_right
    (Set.disjoint_right.2 fun _ m => ((p.room c).inside m).2)).union_left (Set.disjoint_right.2 fun s m h => h (p.fix c s m))
  obtain ⟨b, pos, W, reads⟩ := p.exists_reads
  obtain ⟨V, reads, ⟨c, pos', chain⟩, cross⟩ := (reads.and ((eventually_chain p.A μ).and (eventually_crossing p.A μ p.three pure all deep labels sides (W := p.home)
    (U := M.sites ∪ ⋃ c, p.W c) ((Y.countable.union p.countableNonfixed).union (M.countable.union (Set.countable_iUnion (p.room · |>.countable')))) le_sup_left
      (fun c => Set.disjoint_compl_right_iff_subset.1 ((home c).mono_right le_sup_left)) (fun _ h => not_not.1 (h <| .inr ·)) p.away (p.apart.mono le_sup_left le_sup_left)))).exists
  replace cross {g u} := cross (D := (p.div · 0)) (g := g) (u := u) (max 2 ‖M.width‖) (fun c => ⟨add_mem (toric c) (by
    rw [poles, LinearMap.sum_apply]; exact sum_mem fun k _ => Finsupp.single_mem_supported _ _ ⟨k, _, rfl⟩), p.wide_div ..⟩) (o.mem m.mem)
    ((o.width m.mem).symm ▸ m.le) ((o.sites_eq m.mem).trans_subset <| Set.subset_sdiff.2 ⟨Set.subset_inter le_sup_left
      (Set.subset_iInter fun c => Set.disjoint_compl_left_iff_subset.1 (off.2 c).1), off.1.symm⟩)
  have suits {B : ScaledJetEmbedding p.A} (h : ∀ c, (B.E c).π = cond c 1 p.π ∧ (B.E c).home ⊆ p.home ∧ Disjoint (B.E c).spare (p.home ∪ (M.sites ∪ ⋃ c, p.W c)) ∧
      B.Bears μ c V (p.div c 0) (max 2 ‖M.width‖)) : p.Suits V M B := ⟨m.mem, m.le, (off.2 · |>.2.symm), fun c => Set.disjoint_iUnion_left.2 fun k =>
    (((off.1.union_right ((home c).mono_right le_sup_right)).mono_left (h k).2.1).union_left
      ((h k).2.2.1.mono_right (le_sup_of_le_right (Set.union_subset_union_right _ (Set.subset_iUnion p.W c))))).union_left ((off.2 k).1.union_right (by
        have own := Set.disjoint_compl_left_iff_subset.2 ((p.room c).inside.trans Set.sdiff_subset)
        cases k <;> cases c; exacts [own, p.apart.symm.mono le_sup_left le_sup_right, p.apart.mono le_sup_left le_sup_right, own])), (h · |>.1), (h · |>.2.2.2)⟩
  have unit : (o.frame M).unit = M.unit := by simpa using o.unit_eq m.mem
  refine ⟨fun g ne => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε small => eventually_inf_principal.2 ?_, ?_⟩
  · obtain ⟨u, t, eq⟩ := turn g ne
    obtain ⟨B, h, base⟩ := cross t (ε / (b * c ^ (2 * p.L + 1 + 1))) (by positivity)
    replace h := suits h
    have r := mul_pos B.ratio_pos M.unit_pos
    filter_upwards [soon_mono le_rfl (by omega) (eventually_two base),
      soon_mono (Nat.zero_le 2) le_rfl (chain (h.zip g⁻¹) (B.ratio * M.unit * (crossing q μ * f g)) (B.ratio * M.unit * (ε / (b * c ^ (2 * p.L + 1 + 1)))) (by positivity))] with β base k s
    have a := (h.zip g⁻¹).area_pos (r := 2 * p.L + 1 + 1) s
    have := (reads h s (pairs β s g)).1 _ _ ((k s).1 (by
      rw [(h.start _ β).1, (h.start _ β).2, (Zip.swap ..).2, (Zip.swap (μ := μ) _ _ _ _ ⊥ (o.frame M) (o.frame M) 0 0).1]
      convert base using 1 <;> simp only [Zip.area, prod_range_zero, unit, eq] <;> ring))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, ← h.area_eq g⁻¹]
    generalize B.ratio * M.unit = ρ at r this
    refine le_of_mul_le_mul_left ?_ (mul_pos r a)
    nth_rw 1 [← abs_of_pos (mul_pos r a)]; rw [← abs_mul]
    convert this using 1; congr 1; all_goals field_simp
  obtain ⟨u, t, -⟩ := turn g₀ ne
  obtain ⟨B, h, -⟩ := cross t 1 one_pos
  replace h := suits h
  have r := mul_pos B.ratio_pos M.unit_pos
  have thick (r) (d : window (Bool × Fin 2) (V + n)) := (Divisor.deg_le (B.div_mono _ _ d.2)).trans ((h.zip 1).bears r).1
  have est {β} (s : Slender μ β) (g) (C : window (Bool × Fin 2) (V + n) → ℝ) (k : ∀ d : window (Bool × Fin 2) (V + n), exc ((h.zip g⁻¹).whole (2 * p.L + 1 + 1) d) ((h.zip g⁻¹).null β (2 * p.L + 1 + 1) d) ≤
      C d * (h.zip g⁻¹).area β (2 * p.L + 1 + 1)) : |y β g / (∏ c, (p.ℓ c).scale (deal β c) p.L) - crossing q μ * f g| ≤ W * (∑ d, C d) / (B.ratio * M.unit) + |crossing q μ| := by
    have a := (h.zip g⁻¹).area_pos (r := 2 * p.L + 1 + 1) s
    have := (reads h s (pairs β s g)).2
    grw [← sum_coe_sort, sum_le_sum fun d _ => k d, ← sum_mul, abs_mul, abs_of_pos r] at this
    grw [abs_sub, abs_mul, bound, mul_one, add_le_add_iff_right, ← h.area_eq g⁻¹, abs_div, abs_of_pos a, div_le_div_iff₀ a r]; linarith
  constructor
  · choose C star using fun d => B.exists_star (c := false) (p.wide_div false 0) (p.wide_div true 0) (thick 0 d) (thick 1 d) (μ.var.subset (o.mem m.mem))
      ((h.zip 1).width 1 · |>.1) ((h.zip 1).off 1)
    refine ⟨_, fun g => (Eventually.and (p := fun β => ∀ d ψ, Cyc.FitsUnitWidthFrames μ.V ψ → Cyc.FitsUnitWidthFrames μ.V ψ.star → exc (B.whole false (p.div false 0) (p.div true 0) (o.frame M).space d.1)
        (B.null μ false (p.div false 0) (p.div true 0) (o.frame M).space ⊥ ((o.frame M).translate g⁻¹) (o.frame M) ψ (β 1) d.1) ≤ C d * (ψ.area * (β 1).area))
      (soon_le (r := 1) le_rfl (by omega) (eventually_next.2 fun _ => (eventually_all.2 (star · g⁻¹)).mono fun _ h β e _ => e.symm ▸ h))
      (soon_mono one_le_two le_rfl (chain (h.zip g⁻¹) 0 1 one_pos))).mono fun β k s => est s g (C · + (2 * p.L + 1 + 1 : ℕ)) fun d => (k.2 s).2 d d.2 _ ?_⟩
    rw [(h.start _ β).1, (h.start _ β).2, Zip.area, prod_range_zero, mul_one]; exact k.1 d _ (s 0).1 (s 0).2.1
  choose C prod using fun d => B.exists_product (c := true) (p.wide_div true 0) (p.wide_div false 1) (thick 1 d) (thick 2 d) (μ.var.subset (o.mem m.mem))
    ((h.zip 1).width 1 · |>.1) ((h.zip 1).off 1) (μ.var.subset ((h.zip 1).mem 2)) ((h.zip 1).width 2 · |>.1) ((h.zip 1).off 2) ((h.zip 1).apart (r := 0) one_lt_two)
  refine ⟨fun ψ => W * (∑ d, (C d + (2 * p.L + 1 : ℕ)) / (ψ.area * ((h.zip 1).T 2).unit)) / (B.ratio * M.unit) + |crossing q μ|, ?_⟩
  filter_upwards [eventually_slender μ, (tendsto_nested (strictMono_id.add_const 1)).eventually (nested_le_soon (chain (h.zip 1).tail 0 1 one_pos))] with β s k g
  refine est s g _ fun d => ((h.zip g⁻¹).excess_whole_null_succ_le_tail rfl d).trans (((k fun _ => s _).2 d d.2 (C d) ?_).trans_eq ?_)
  · have e : (h.zip 1).tail.space 0 = (o.frame M).space ⊓ ((h.zip 1).T 2).space := by simp [Zip.space, range_add_one]; exact inf_comm ..
    rw [Zip.whole, Zip.null, e, Zip.area, prod_range_zero, mul_one]; exact prod d (s 1).1 (s 2).1
  have := Cell.area_pos.2 (s 0).2.2; have := ((h.zip 1).T 2).unit_pos
  rw [h.area_eq, ← h.area_eq 1, Zip.area, Zip.area, prod_range_succ' _ (2 * p.L + 1)]; dsimp only [id]; field_simp

theorem eq_crossing (p : o.Pairing 𝒰 e Z q D x) (int : Integrable e) (meas : AEStronglyMeasurable f) : x = crossing q μ * ∫ g, e g * f g := by
  have two (β) : ∃ Q : G → MvPolynomial (Unit × Fin 2) ℝ, (∀ g i, (Q g).degreeOf i ≤ G.m) ∧ ∀ s : Slender μ β,
      Q = (p.two (deal β) (slim_deal_of_slender (o := o) s) p.fix_line).off.choose := by
    by_cases s : Slender μ β; exacts [⟨_, (p.two (deal β) (slim_deal_of_slender (o := o) s) p.fix_line).off.choose_spec.2.1, fun _ => rfl⟩, ⟨0, by simp, (s · |>.elim)⟩]
  choose Q deg eq using two
  have h (β) (s : Slender μ β) := (eq β s).symm ▸ (p.two (deal β) (slim_deal_of_slender (o := o) s) p.fix_line).off.choose_spec
  choose pairs _ integ eq using h
  obtain ⟨k, a, sum⟩ := Cycle.exists_weights (Unit × Fin 2) G.m (max 1 p.big)
  have one : ∑ j, a j = 1 := by simpa using sum 1 (by simp) 0
  have fine := (int.mul_bdd meas (.of_forall bound)).const_mul (crossing q μ)
  let u (β g) := (Q β g).eval 0 / (∏ c, (p.ℓ c).scale (deal β c) p.L) - crossing q μ * f g
  have split (β g) : e g * u β g = e g * (Q β g).eval 0 / (∏ c, (p.ℓ c).scale (deal β c) p.L) - crossing q μ * (e g * f g) := by ring
  suffices Tendsto (fun β => ∫ g, e g * u β g) (nested G.thin) (𝓝 0) from tendsto_nhds_unique
    (p.tendsto.comp (f := deal) (tendsto_pi.2 fun c => tendsto_nested fun _ _ _ => by cases c <;> simpa)) (tendsto_sub_nhds_zero_iff.1 (this.congr' <|
      (eventually_slender μ).mono fun β s => by
        simp only [split]; rw [integral_sub ((integ β s).div_const _) fine, integral_div, integral_const_mul, ← eq β s]; rfl))
  by_cases! zero : ∀ g, e g = 0; simp [zero]
  refine tendsto_fading (k := 2 * p.L + 4) ?_ int ((eventually_slender μ).mono fun β s => ⟨s, by simpa only [split] using! ((integ β s).div_const _).sub fine⟩)
  have each (j : Fin k) : (fun β g => (Q β g).eval (fun _ => max 1 p.big + j) / (∏ c, (p.ℓ c).scale (deal β c) p.L) - crossing q μ * f g) ∈
      fading G.thin (2 * p.L + 4) (Slender μ) e.support := by
    obtain ⟨M, m, w, d⟩ := F.exists_tuple (w := fun (_ : Unit) _ => max 1 p.big + j)
      (((Y.countable.union p.countableNonfixed).union (Set.countable_iUnion fun c => (p.A c).countable.union (p.room c).countable')).union
        (Set.countable_iUnion fun c => ((p.room c).countable.image (cond c 1 p.π : Equiv.Perm Site)).union (p.room c).countable')) fun _ _ => by positivity
    replace d := Set.disjoint_union_left.1 (d.mono_right (M.subset_sites ()))
    have le (i) : max 1 p.big ≤ (M.frame ()).width i := by simp [w, -sup_le_iff]
    refine p.mem_fading pure all deep labels sides toric bound turn zero.choose_spec ⟨m (), (le_of_max_le_left <| le ·), d.1⟩ fun β s g => ?_
    have off (c) := (Set.disjoint_iUnion_left.1 d.2 c).mono_left (Set.union_subset_union_right _ ((p.ℓ c).sites_path (deal β c) (p.L + 1)))
    have := pairs β s (alone (M.frame ())) g ⟨m (), le, (off true).union_left (off false)⟩
    rwa [show (alone (M.frame ())).frame () = M.frame () from rfl, w] at this
  convert Submodule.sum_smul_mem _ (t := univ) a fun j _ => each j
  ext β g
  simp only [u, ← sum _ (deg β g) 0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul, sum_div, mul_div_assoc, Pi.zero_apply, zero_add]

end SteinbergForms.Sections.Mapping.Over.Pairing
