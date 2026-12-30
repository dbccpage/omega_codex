import Gln.GaussianModel.SteinbergForms.Cycles.GeneralSections.ThinStars
import Gln.GaussianModel.SteinbergForms.Cycles.GeneralSections.WidthEstimate
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.MinimalCohomology

noncomputable section
namespace SteinbergForms.Cycle.Good
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.FrameWithGenericSections
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P α : Type} [MulAction G P] [Fintype α] [LinearOrder α] {S : Variety Ω G P} {F : S.Ground}
  {R : Frame Ω G P} {t : α → FrameWithGenericSections Ω G P} {V ε c : ℝ} {s e : Finset α} {ρ : α → ℕ} {n : ℕ}
set_option linter.unusedSectionVars false

variable (t s e) in
def twigs : Twigs G (Option (s ∪ e :)) (s ∪ e :) e := ⟨⟨fun _ => none, some, (t · |>.cell), Option.some_injective _, Option.elim' 0 1, by simp⟩, univ,
  fun i => {⟨i, mem_union_right _ i.2⟩}, by simp, fun _ _ n => by simpa using n, by simp⟩

variable (R t s) in
def frames : Option s → Frame Ω G P := Option.elim' R (t · |>.frame)

variable (R t s e ρ) in
def zeros : ℝ := exc (span R t s ⊓ e.inf fun a => (t a).gen (ρ a) ⊓ FrameWithGenericSections.frameDiagonalSum R t (insert a s)) (FrameWithGenericSections.frameDiagonalSum R t s)

theorem twigs_unit {w : Width} (p : w.Pos) : (twigs t s e).unit (frames R t _) w = G.vol w * unit R t (s ∪ e) := by
  have := (G.vol_pos p).ne'
  rw [Twigs.unit, Fintype.prod_option, mul_assoc, twigs, ← prod_mul_distrib, unit, ← prod_coe_sort (s ∪ e), ← mul_assoc, mul_comm (G.vol w)]
  congr! 2; simp only [frames, Option.elim'_some, FrameWithGenericSections.size]; field_simp

theorem unit_union (d : Disjoint s e) : unit R t (s ∪ e) = unit R t s * ∏ a ∈ e, (t a).size := by rw [unit, prod_union d, ← mul_assoc]; rfl

namespace IsThin
variable (h : IsThin F R t V ε)
include h

theorem excess_inf_finsetInf_eq_mul_prod {y} {X Y : Ω.Sub Unit} (w : Within t y) (d : Disjoint s e) (a : ∀ U, R.sites ⊆ U → (∀ a ∈ s, (t a).sites ⊆ U) → On U X)
    (b : ∀ U, R.sites ⊆ U → (∀ a ∈ s, (t a).sites ⊆ U) → On U Y) : exc (X ⊓ e.inf y) Y = exc X Y * ∏ a ∈ e, rk (y a) := by
  obtain ⟨U, r₁, r₂, o⟩ := h.exists_sites w d
  have := SteinbergRankThree.Picard.Modules.excess_finsetInf (s := e) h.apart fun b _ => ⟨(w b).2, Class.bot _⟩
  simp only [sup_bot, excess_bot₂] at this
  rw [← this]; exact Cycle.excess_inf_eq_mul_rank (a _ r₁ r₂) (b _ r₁ r₂) o

theorem wide : (twigs t s e).Wide S.toFrames (frames R t _) := have k := h.isStar (s ∪ e)
  ⟨⟨Option.forall.2 ⟨k.mem, (k.fits · |>.mem)⟩, by rintro (_ | a) (_ | b) n; exacts [(n rfl).elim, k.root b, (k.root a).symm, k.leaves (by simpa using n)]⟩,
    fun a => ⟨1, 1, .inl fun _ m => by simpa using (h.fits a).small m⟩, Option.forall.2 ⟨by simpa [Forest.load, twigs, frames] using k.wide,
      fun a => by simpa [Forest.load, twigs, frames, sum_filter] using (h.fits a).wide⟩⟩

variable (mem : ∀ a, (t a).frame ∈ F.frames) (rank : ∀ a, rk ((t a).gen (ρ a)) = ρ a * (t a).size) (le : ∀ a, ρ a ≤ n) (card : Fintype.card α ≤ n) {θ : ℝ}
  (small : (n + 1) ^ (n + 1) * ((2 * V + 10) * ε) ≤ θ)
include mem rank le card small

attribute [-instance] Subtype.instDecidableEq in
set_option maxHeartbeats 600000 in
theorem cube {p} (coh : (twigs t s e).CohLe (frames R t _) (ρ ·) p c) (d : Disjoint s e) : letI U := unit R t (s ∪ e); ∃ H : ℕ → ℝ, (∀ k, 0 ≤ H k) ∧ p.sum H ≤ c + θ * U ∧
    |∑ k ∈ range (#e + 1), (-1) ^ k * H k - euler G (t · |>.frame.width) ρ e (R.width + width t s) * U| ≤ θ * U ∧ |zeros R t s e ρ - H 0| ≤ θ * U ∧
      exc (span R t (s ∪ e)) (FrameWithGenericSections.frameDiagonalSum R t (s ∪ e) ⊔ e.sup fun a => (t a).gen (ρ a)) ≤ H #e + θ * U := by
  have wide := h.wide (s := s) (e := e); have pos := h.unit_pos (s ∪ e); have := h.pos
  have v : 0 ≤ V := nonneg_of_mul_nonneg_left ((exc_nonneg ..).trans (h.rank_le s)) (h.unit_pos s)
  have q : 0 < θ * unit R t (s ∪ e) := mul_pos (small.trans_lt' (by positivity)) pos
  have few := (card_le_univ e).trans card
  have pow : ∏ a ∈ e, (1 + ρ a : ℝ) ≤ (n + 1) ^ n := by norm_cast; exact (prod_le_pow_card _ _ (n + 1) fun a _ => by grind).trans (by gcongr)
  set X := twigs t s e; set T := frames R t (s ∪ e)
  have sites (i) : X.sites T i = (t i).frame.sites := by simp only [Twigs.sites, X, twigs, mem_singleton, Set.iUnion_iUnion_eq_left]; rfl
  have space (i) : X.space T i = (t i).frame.space := inf_singleton
  have jets (i) : X.jets T i = (t i).size := prod_singleton ..
  have joint : Frame.joint T = span R t (s ∪ e) := eq_of_forall_le_iff fun _ => by simp [Frame.joint, span, T, frames, Option.forall]
  have rel (c : Finset e) : X.rel T c = FrameWithGenericSections.frameDiagonalSum R t (s ∪ c.map (.subtype _)) := eq_of_forall_ge_iff fun _ => by
    simp only [Twigs.rel, FrameWithGenericSections.frameDiagonalSum, Finset.sup_le_iff, Subtype.forall]; refine forall_congr' fun a => ?_
    have : a ∈ s → a ∉ e := (disjoint_left.1 d ·); by_cases m : a ∈ e <;> simp_all [X, twigs, T, frames, Forest.diag] <;> clear * - m <;> grind
  have top {y : α → _} (w : ∀ a, y a ≤ (t a).frame.space) (c) (l : c ⊆ e) : span R t (s ∪ e) ⊓ (e \ c).inf y = span R t (s ∪ c) ⊓ (e \ c).inf y := by
    conv_lhs => rw [← union_sdiff_of_subset l, ← union_assoc, span, inf_union, union_sdiff_of_subset l, ← inf_assoc, inf_assoc, inf_eq_right.2 (inf_mono_fun fun a _ => w a)]
    rfl
  have corner (y : α → Ω.Sub Unit) (c : Finset e) : cᶜ.inf (y ·) = (e \ c.map (.subtype _)).inf y := eq_of_forall_le_iff fun _ => by simp +contextual
  have mono (y : e → Ω.Sub Unit) : Monotone fun c : Finset e => Frame.joint T ⊓ cᶜ.inf y := fun _ _ l => inf_le_inf_left _ (inf_mono (compl_subset_compl.2 l))
  have zero {y : α → _} (w : ∀ a, y a ≤ (t a).frame.space) : X.coh T (y ·) 0 = exc (span R t s ⊓ e.inf fun a => y a ⊓ FrameWithGenericSections.frameDiagonalSum R t (insert a s)) (FrameWithGenericSections.frameDiagonalSum R t s) := by
    rw [Twigs.coh, Cube.coh_zero (mono (y ·)) (X.rel_mono T), corner, joint, top w _ (by simp)]; simp only [rel, Finset.map_empty, union_empty]
    congr 1; exact eq_of_forall_le_iff fun _ => by simp [forall_and, and_assoc]
  have k₁ : ∀ v, F.const (T v).space := Option.forall.2 ⟨F.const_space h.mem, fun a => F.const_space (mem a)⟩
  have k₂ (a) : F.const (X.diag T a (X.cell a)) := F.const_D h.mem (mem a) ((h.off a).mono_right (t a).subset) ⟨F.subset h.mem, (h.fits a).small,
    h.load.trans' (smul_le_smul_of_nonneg_left (single_le_sum (f := (t · |>.cell.peak)) (fun _ _ => Cell.peak_nonneg _) (mem_univ a.1)) S.bound_pos.le)⟩ (h.fits a)
  have far (a i) : Disjoint (t a).frame.sites ((t i).sites \ (t i).frame.sites) := by
    obtain rfl | n := eq_or_ne a i; exacts [Set.disjoint_sdiff_right, (h.apart n).mono (t a).subset Set.sdiff_subset]
  have ours : X.CohLe T (ρ ·) {0} (zeros R t s e ρ) := fun δ p => ⟨⟨fun i => (t i).gen (ρ i), fun i => (t i).sites \ (t i).frame.sites,
    fun i => (t i).countable.mono Set.sdiff_subset, fun i j => sites i ▸ far i j, fun _ _ n => (h.apart (Subtype.coe_ne_coe.2 n)).mono Set.sdiff_subset Set.sdiff_subset,
    fun i => On.mono ((t i).on_gen _) (by simp [sites]), fun i => space i ▸ (t i).gen_le _, fun i => jets i ▸ rank i⟩,
    Option.forall.2 ⟨fun i => (h.off i).mono_right Set.sdiff_subset, fun a i => far a i⟩, by
      rw [sum_singleton]; exact (zero fun a => (t a).gen_le (ρ a)).trans_le (le_add_of_nonneg_right p.le)⟩
  have := Twigs.general_neBot wide.sites F.rich k₁ coh.le_rk
  obtain ⟨x, a, b, off⟩ := ((coh.eventually wide.sites k₁ k₂ q).and ((ours.eventually wide.sites k₁ k₂ q).and
    (Choice.eventually_fresh (R.countable.union (Set.countable_iUnion (t · |>.countable)))))).exists
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at off
  let u (a) : FrameWithGenericSections Ω G P := { t a with
    sites := (t a).sites ∪ ⋃ m, x.spare ⟨a, m⟩
    countable := (t a).countable.union (Set.countable_iUnion fun _ => x.countable _)
    subset := (t a).subset.trans Set.subset_union_left
    on_gen r := On.inl ((t a).on_gen r) }
  have h' : IsThin F R u V ε := { h with
    best a r := (h.best a r).mono Set.subset_union_left le_rfl
    off a := (h.off a).union_right (Set.disjoint_iUnion_right.2 fun _ => (off _).1)
    apart a b n := ((h.apart n).union_right (Set.disjoint_iUnion_right.2 fun _ => (off _).2 a)).union_left
      (Set.disjoint_iUnion_left.2 fun _ => ((off _).2 b).symm.union_right (Set.disjoint_iUnion_right.2 fun _ => x.disjoint (by simpa))) }
  obtain ⟨y, w, same⟩ : ∃ y, Within u y ∧ x.sub = fun i : e => y i := ⟨fun a => if m : a ∈ e then x.sub ⟨a, m⟩ else ⊥, fun a => by
    dsimp only; split_ifs with m
    exacts [⟨space ⟨a, m⟩ ▸ x.le _, On.mono (x.on_sub _) (Set.union_subset_union ((sites _).trans_subset (t a).subset) (Set.subset_iUnion_of_subset m le_rfl))⟩,
      ⟨bot_le, Class.bot _⟩], by simp⟩
  have ry (a) (m : a ∈ e) : rk (y a) = rk ((u a).gen (ρ a)) := by simpa only [same, jets, ← rank] using x.rk_sub ⟨a, m⟩
  rw [same] at a b; rw [sum_singleton] at b
  have err : #e * ((2 * V + 10) * ε * (unit R t (s ∪ e) * (n + 1) ^ n)) ≤ θ * unit R t (s ∪ e) := by
    grw [← small, few.trans n.le_succ]; push_cast; exact le_of_eq (by ring)
  refine ⟨X.coh T (y ·), fun _ => Cube.coh_nonneg .., a, ?_, abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ?_, by linarith⟩, ?_⟩
  · have sum (f : Finset α → ℝ) : e.powerset.sum f = ∑ c : Finset e, f (c.map (.subtype _)) :=
      (sum_nbij (·.map (.subtype _)) (by simp +contextual [subset_iff]) (Finset.map_injective _).injOn
        (fun c m => ⟨c.subtype _, by simp, subtype_map_of_mem (mem_powerset.1 m)⟩) fun _ _ => rfl).symm
    rw [← Fintype.card_coe e]; simp only [Twigs.coh]; rw [Cube.sum_coh (mono (y ·)) (X.rel_mono T)]; simp only [corner, rel, joint]
    have k := sum fun c => (-1) ^ #c * exc (span R t (s ∪ e) ⊓ (e \ c).inf y) (FrameWithGenericSections.frameDiagonalSum R t (s ∪ c)); simp only [card_map] at k
    rw [← k, euler, sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun c => (∏ _ ∈ c, (1 : ℝ)) * (∏ a ∈ e \ c, (ρ a : ℝ)) * (2 * ε * unit R t (s ∪ e))) fun c m => ?_).trans ?_)
    · rw [mem_powerset] at m
      have d : Disjoint (s ∪ c) (e \ c) := disjoint_union_left.2 ⟨d.mono_right sdiff_subset, disjoint_sdiff⟩
      have z := unit_union (R := R) (t := t) d; rw [union_assoc, union_sdiff_of_subset m] at z
      have k := h'.excess_inf_finsetInf_eq_mul_prod w d (fun _ a b => (on_star a b).1) fun _ a b => (on_star a b).2
      rw [prod_congr rfl fun a m => (ry a (mem_sdiff.1 m).1).trans (rank a), prod_mul_distrib] at k
      have p := mul_nonneg (prod_nonneg (s := e \ c) fun a _ => (ρ a).cast_nonneg) (prod_pos (s := e \ c) fun a _ => h.size a).le
      rw [top (w · |>.1) c m]; erw [k]
      refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right (h.rank (s ∪ c)) p).trans_eq (by rw [z, prod_const_one]; ring))
      conv_rhs => rw [← abs_of_nonneg p, ← abs_mul, ← one_mul |_|, ← abs_neg_one_pow #c, ← abs_mul]
      rw [z, width, width, sum_union (‹Disjoint s e›.mono_right m), add_assoc]; congr 1
      change _ * (exc (span R t _) (FrameWithGenericSections.frameDiagonalSum R t _) * _) - _ = _; ring
    · rw [← sum_mul, ← prod_add]; grw [pow, ← small]; rw [← mul_assoc]; gcongr <;> linarith
  · rw [zero (w · |>.1)]; refine (h'.kernel_le w ry d).trans (add_le_add le_rfl (err.trans' ?_))
    gcongr _ * (_ * ?_); grw [← pow]; rw [unit_union d, mul_assoc, ← prod_mul_distrib]
    exact (congrArg _ (prod_congr rfl fun a _ => by erw [rank]; change (t a).size + _ = _; ring)).le
  · have k := Cube.coh_top (fun c => Frame.joint T ⊓ cᶜ.inf fun i : e => y i) (X.rel T); rw [Fintype.card_coe] at k
    refine (h'.coker_le (s := s ∪ e) w ry subset_union_right).trans (add_le_add (k.trans' ?_) (err.trans' ?_))
    · refine excess_mono₃ (by simp [joint]; rfl) (sup_le_sup ((rel _).trans_le (sup_mono (by simp [attach_map_val]))) (Finset.sup_le fun i _ => ?_))
      rw [compl_compl, inf_singleton]; exact inf_le_of_right_le (le_sup i.2)
    · gcongr _ * (_ * ?_); exact le_mul_of_one_le_right pos.le (one_le_pow₀ (by simp))

omit h mem rank le card small in
theorem abs_sum_le {H : ℕ → ℝ} (k : ∀ k, 0 ≤ H k) (p : Finset ℕ) : |∑ k ∈ p, (-1) ^ k * H k| ≤ p.sum H :=
  (abs_sum_le_sum_abs ..).trans (by simp [abs_of_nonneg (k _)])

theorem regular (coh : (twigs t s e).CohLe (frames R t _) (ρ ·) (range #e) c) (d : Disjoint s e) :
    exc (span R t (s ∪ e)) (FrameWithGenericSections.frameDiagonalSum R t (s ∪ e) ⊔ e.sup fun a => (t a).gen (ρ a)) ≤
      ((-1) ^ #e * euler G (t · |>.frame.width) ρ e (R.width + width t s) + 3 * θ) * unit R t (s ∪ e) + c := by
  obtain ⟨H, k, a, b, -, c⟩ := h.cube mem rank le card small coh d
  have := abs_le.1 (abs_sum_le k (range #e))
  rw [sum_range_succ, abs_le] at b; obtain z | z := neg_one_pow_eq_or ℝ #e <;> rw [z] at b ⊢ <;> linarith

theorem positive (coh : (twigs t s e).CohLe (frames R t _) (ρ ·) (Icc 1 #e) c) (d : Disjoint s e) :
    |zeros R t s e ρ - euler G (t · |>.frame.width) ρ e (R.width + width t s) * unit R t (s ∪ e)| ≤ c + 3 * θ * unit R t (s ∪ e) := by
  obtain ⟨H, k, a, b, c, -⟩ := h.cube mem rank le card small coh d
  have := abs_sum_le k (Icc 1 #e)
  rw [show range (#e + 1) = insert 0 (Icc 1 #e) by grind, sum_insert (by simp)] at b; rw [abs_le] at *; constructor <;> linarith

end IsThin
end SteinbergForms.Cycle.Good
