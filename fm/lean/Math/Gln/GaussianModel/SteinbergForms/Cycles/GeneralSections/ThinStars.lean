import Gln.GaussianModel.SteinbergForms.Cycles.GeneralSections.HallExchange
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.ScalarSectionAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.KernelPreservingMaps

noncomputable section
namespace SteinbergForms.Cycle.Good
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.FrameWithGenericSections
open SteinbergForms.Minors.Modules (Plain Cuts Factors on_D excess_le_add_inf₂)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P α : Type} [MulAction G P] [Fintype α] [DecidableEq α] {S : Variety Ω G P} {F : S.Ground}
  {R : Frame Ω G P} {t : α → FrameWithGenericSections Ω G P} {V ε : ℝ} {s e : Finset α} {a : α} {x y : α → Ω.Sub Unit} {U : Set Site} {ρ : α → ℕ}
set_option linter.unusedSectionVars false

variable (F R t V ε) in
structure IsThin : Prop where
  mem : R ∈ F.frames
  fits : ∀ a, S.Fits (t a).frame (t a).cell
  size : ∀ a, 0 < (t a).size
  best : ∀ a r, Best F (t a).sites (ε * (t a).size) (t a).frame (t a).cell ((t a).gen r)
  off : ∀ a, Disjoint R.sites (t a).sites
  apart : Pairwise fun a b => Disjoint (t a).sites (t b).sites
  load : S.bound • ∑ a, (t a).cell.peak ≤ R.width
  near : ∀ (s) {c : ℝ}, |c| ≤ S.bound → |G.vol (R.width + ∑ a ∈ s, ((t a).frame.width + c • (t a).cell.peak)) - G.vol (R.width + width t s)| ≤ ε
  vol : ∀ s, G.vol (R.width + width t s) + 2 * ε ≤ V
  pos : 0 < ε

def Within (t : α → FrameWithGenericSections Ω G P) (x : α → Ω.Sub Unit) : Prop := ∀ a, x a ≤ (t a).frame.space ∧ On (t a).sites (x a)

theorem Within.piecewise (a : Within t x) (b : Within t y) (s : Finset α) : Within t (s.piecewise x y) := fun i => by unfold Finset.piecewise; split; exacts [a i, b i]

theorem le_of_steps (w : Within t y) (eq : ∀ a ∈ e, rk (y a) = rk ((t a).gen (ρ a))) {Φ : (α → Ω.Sub Unit) → ℝ} {c : ℝ} (k : ∀ x y, (∀ a ∈ e, x a = y a) → Φ x = Φ y)
    (h : ∀ x, Within t x → (∀ a ∈ e, rk (x a) = rk ((t a).gen (ρ a))) → ∀ a ∈ e, Φ (Function.update x a ((t a).gen (ρ a))) ≤ Φ (Function.update x a (y a)) + c) :
    Φ (fun a => (t a).gen (ρ a)) ≤ Φ y + #e * c := by
  suffices ∀ s ⊆ e, Φ (s.piecewise (fun a => (t a).gen (ρ a)) y) ≤ Φ y + #s * c from (k _ _ (by simp +contextual)).trans_le (this e le_rfl)
  intro s l; induction s using Finset.induction with
  | empty => simp
  | insert a s n i =>
    rw [insert_subset_iff] at l
    have := h _ (Within.piecewise (fun a => ⟨(t a).gen_le (ρ a), (t a).on_gen _⟩) w s) (fun b m => by unfold piecewise; split; exacts [rfl, eq b m]) a l.1
    rw [← piecewise_eq_of_notMem s (fun a => (t a).gen (ρ a)) y n, Function.update_eq_self] at this
    rw [piecewise_insert, card_insert_of_notMem n]; push_cast; linarith [i l.2]

theorem update_erase (x : α → Ω.Sub Unit) (A) {b} (m : b ∈ e.erase a) : Function.update x a A b = x b := by simp [ne_of_mem_erase m]

theorem span_insert : span R t (insert a s) = span R t s ⊓ (t a).frame.space := by simp only [span, inf_insert]; ac_rfl
theorem diagonalSum_insert : FrameWithGenericSections.frameDiagonalSum R t (insert a s) = FrameWithGenericSections.frameDiagonalSum R t s ⊔ R.D (t a).frame (t a).cell := by simp only [FrameWithGenericSections.frameDiagonalSum, sup_insert, sup_comm]
theorem unit_insert (n : a ∉ s) : unit R t (insert a s) = unit R t s * (t a).size := by simp only [unit, prod_insert n]; ring

theorem on_star (r : R.sites ⊆ U) (l : ∀ a ∈ s, (t a).sites ⊆ U) : On U (span R t s) ∧ On U (FrameWithGenericSections.frameDiagonalSum R t s) :=
  ⟨Class.inf _ (On.mono R.on_space r) (Class.finsetInf _ fun a m => On.mono (Frame.on_space _) ((t a).subset.trans (l a m))),
    Class.finsetSup _ fun a m => on_D r ((t a).subset.trans (l a m))⟩

namespace IsThin
variable (h : IsThin F R t V ε)
include h

theorem unit_pos (s) : 0 < unit R t s := mul_pos R.unit_pos (prod_pos fun a _ => h.size a)

theorem isStar (s : Finset α) : S.IsStar R (fun a : s => (t a).frame) (t · |>.cell) :=
  ⟨F.subset h.mem, h.load.trans' (smul_le_smul_of_nonneg_left ((sum_coe_sort s (t · |>.cell.peak)).trans_le (sum_le_univ_sum_of_nonneg fun _ => Cell.peak_nonneg _)) S.bound_pos.le),
    (h.fits ·), fun a => (h.off a).mono_right (t a).subset, fun a b n => (h.apart (Subtype.coe_ne_coe.2 n)).mono (t a).subset (t b).subset⟩

theorem rank (s) : |exc (span R t s) (FrameWithGenericSections.frameDiagonalSum R t s) - G.vol (R.width + width t s) * unit R t s| ≤ 2 * ε * unit R t s := by
  have a := S.star_le (h.isStar s)
  obtain ⟨n, β, -, -, b⟩ := S.lists R.width _ (fun a : s => (t a).cell) R.width_pos (fun a : s => (t a).frame.width_pos) ε h.pos
  obtain ⟨x, b⟩ := b 1 Width.pos_one R _ (by simpa only [Cell.one_scale] using h.isStar s) (one_mul _).symm fun _ => (one_mul _).symm
  replace b := b.trans (excess_mono₃ le_rfl (Finset.le_inf fun _ _ => le_sup_left))
  have hi := (abs_le.1 (h.near s (abs_of_pos S.bound_pos).le)).2; have lo := (abs_le.1 (h.near s (c := -S.bound) (by rw [abs_neg, abs_of_pos S.bound_pos]))).1
  have p := (h.unit_pos s).le
  replace hi := mul_le_mul_of_nonneg_right hi p; replace lo := mul_le_mul_of_nonneg_right lo p; have := mul_nonneg h.pos.le p
  simp only [Cell.one_scale, show G.vol 1 = 1 by simp [DimGroup.vol]] at b
  simp only [span, FrameWithGenericSections.frameDiagonalSum, unit, FrameWithGenericSections.size, ← s.sum_coe_sort, ← s.prod_coe_sort, ← s.sup_attach, ← s.inf_attach, ← univ_eq_attach, neg_smul, ← sub_eq_add_neg] at hi lo this ⊢
  rw [abs_le]; constructor <;> linarith

theorem rank_le (s) : exc (span R t s) (FrameWithGenericSections.frameDiagonalSum R t s) ≤ V * unit R t s := by nlinarith [(abs_le.1 (h.rank s)).2, h.vol s, h.unit_pos s]

theorem exists_list (u) : ∃ (κ : Type) (_ : Fintype κ) (y : κ → P) (γ : κ → Cell G), letI Z (s : Finset α) (j) := R.K (y j) (γ j) ⊔ s.sup fun a => (t a).frame.K (y j) (t a).cell
    (∀ s, ∑ j, exc (span R t s) (Z s j) ≤ V * unit R t s) ∧ exc (span R t u ⊓ univ.inf (Z u)) (FrameWithGenericSections.frameDiagonalSum R t u) ≤ 3 * ε * unit R t u ∧
      exc (span R t u ⊓ FrameWithGenericSections.frameDiagonalSum R t u) (univ.inf (Z u)) ≤ 7 * ε * unit R t u := by
  have p := h.unit_pos u
  obtain ⟨κ, _, y, γ, -, area, -, near⟩ := Stars.exists_thin_list (h.isStar u) univ_mem (lt_min h.pos (mul_pos h.pos p)) rfl rfl
  have hi := (abs_le.1 (h.near u (abs_of_pos S.bound_pos).le)).2; have lo := (abs_le.1 (h.near u (c := -S.bound) (by rw [abs_neg, abs_of_pos S.bound_pos]))).1
  simp only [← u.sum_coe_sort, neg_smul, ← sub_eq_add_neg] at hi lo
  let Z (s : Finset α) (j) := R.K (y j) (γ j) ⊔ s.sup fun a => (t a).frame.K (y j) (t a).cell
  have sum (s) : ∑ j, exc (span R t s) (Z s j) ≤ (G.vol (R.width + width t u) + 2 * ε) * unit R t s := by
    refine (sum_le_sum (g := fun j => (γ j).area * unit R t s) fun j _ => ?_).trans (by
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (ε * unit R t u)]) (h.unit_pos s).le)
    have o (a) := (t a).subset.trans (h.off a).subset_compl_left
    rw [span, Split.excess_inf_sup_eq_mul₅ R.on_space (R.on_K ..) (Class.finsetInf _ fun a _ => On.mono (Frame.on_space _) (o a)) (Class.finsetSup _ fun a _ => On.mono (Frame.on_K ..) (o a)),
      SteinbergRankThree.Picard.Modules.excess_finsetInf h.apart fun a _ => ⟨On.mono (Frame.on_space _) (t a).subset, On.mono (Frame.on_K ..) (t a).subset⟩, unit, ← mul_assoc, mul_comm _ R.unit]
    simp only [S.exc_K (h.fits _)]; exact mul_le_mul_of_nonneg_right (R.excess_space_le₂ ..) (prod_pos fun a _ => h.size a).le
  replace near : exc (span R t u ⊓ univ.inf (Z u)) (FrameWithGenericSections.frameDiagonalSum R t u) ≤ 3 * ε * unit R t u := by
    rw [mul_right_comm, show R.unit * Stars.jets _ _ = unit R t u from congrArg _ (prod_coe_sort u (t · |>.size))] at near
    simp only [span, FrameWithGenericSections.frameDiagonalSum, Z, ← u.sup_attach, ← u.inf_attach]; exact near.trans (by nlinarith [min_le_right ε (ε * unit R t u)])
  refine ⟨κ, _, y, γ, fun s => (sum s).trans (mul_le_mul_of_nonneg_right (h.vol u) (h.unit_pos s).le), near, ?_⟩
  have b := ((excess_mono₃ (Finset.le_inf (s := univ) (f := fun _ : κ => span R t u) fun _ _ => le_rfl) le_rfl).trans (GaussianFoundations.exc_finsetInf_le_sum₂ ..)).trans (sum u)
  have r := (abs_le.1 (h.rank u)).1
  change exc _ (univ.inf (Z u)) ≤ _
  rw [excess_eq_rank_sub_rank_inf₂] at near b r ⊢; rw [inf_right_comm]; linarith

theorem exists_sites (w : Within t x) (d : Disjoint s e) : ∃ U, R.sites ⊆ U ∧ (∀ a ∈ s, (t a).sites ⊆ U) ∧ On Uᶜ (e.inf x) :=
  ⟨{z | ∀ b ∈ e, z ∉ (t b).sites}, fun _ m b _ => Set.disjoint_left.1 (h.off b) m,
    fun a i _ m b k => Set.disjoint_left.1 (h.apart (i := a) (j := b) (by rintro rfl; exact disjoint_left.1 d i k)) m,
    Class.finsetInf _ fun b m => On.mono (w b).2 fun _ k n => n b m k⟩

theorem cut (w : Within t x) {u l A} (k : A = R.D (t a).frame (t a).cell ∨ A ≤ (t a).frame.space ∧ On (t a).sites A) :
    span R t u ⊓ (FrameWithGenericSections.frameDiagonalSum R t s ⊔ Finset.sup l x ⊔ A) = span R t u ⊓ (FrameWithGenericSections.frameDiagonalSum R t s ⊔ l.sup x) ⊔ span R t u ⊓ A := by
  let T : Factors Ω (Option α) := ⟨Option.elim' R.space (t · |>.frame.space), Option.elim' R.sites (t · |>.sites),
    Option.forall.2 ⟨R.on_space, fun a => On.mono (Frame.on_space _) (t a).subset⟩, by
      rintro (_ | a) (_ | b) n; exacts [(n rfl).elim, h.off b, (h.off a).symm, h.apart (by simpa using n)]⟩
  have d (a) : Plain T (R.D (t a).frame (t a).cell) := .of <| Option.forall.2 ⟨.inl (Frame.D_le_left ..), fun b => (eq_or_ne a b).imp
    (by rintro rfl; exact Frame.D_le_right ..) fun n => on_D (h.off b).subset_compl_right ((t a).subset.trans (h.apart n).subset_compl_right)⟩
  have g {a A} (w : A ≤ (t a).frame.space ∧ On (t a).sites A) : Plain T A :=
    .of fun b => (eq_or_ne (some a) b).imp (by rintro rfl; exact w.1) fun n : some a ≠ b => On.mono w.2 (T.disjoint n).subset_compl_right
  have c : Cuts T (span R t u) := .inf (.frame T none) (.finsetInf fun a _ => .frame T (some a))
  exact (c (.sup (.finsetSup fun a _ => d a) (.finsetSup fun a _ => g (w a)))).2 (k.elim (· ▸ d a) g)

set_option maxHeartbeats 500000 in
theorem replace (w : Within t x) (w' : Within t y) (n : a ∉ s) (d : Disjoint (insert a s) e) {l} (sub : l ⊆ s) {r} (eq : rk (y a) = rk ((t a).gen r)) {X}
    (ox : On (t a).sitesᶜ X) (le : X ≤ span R t s ⊓ e.inf x) : letI J := FrameWithGenericSections.frameDiagonalSum R t s ⊔ l.sup x ⊔ R.D (t a).frame (t a).cell
      exc (X ⊓ y a) J ≤ exc (X ⊓ (t a).gen r) J + (2 * V + 10) * ε * (unit R t (insert a s) * rk (e.inf x)) := by
  obtain ⟨κ, _, p, γ, sum, into, onto⟩ := h.exists_list (insert a s)
  let Z (j) := R.K (p j) (γ j) ⊔ s.sup fun a => (t a).frame.K (p j) (t a).cell
  have ons {U} (r : R.sites ⊆ U) (k : ∀ b ∈ s, (t b).sites ⊆ U) : On U (span R t s) ∧ On U (FrameWithGenericSections.frameDiagonalSum R t s ⊔ l.sup x) ∧ ∀ j, On U (Z j) :=
    ⟨(on_star r k).1, Class.sup _ (on_star r k).2 (Class.finsetSup _ fun b m => On.mono (w b).2 (k b (sub m))), fun j =>
      Class.sup _ (On.mono (R.on_K ..) r) (Class.finsetSup _ fun b m => On.mono (Frame.on_K ..) ((t b).subset.trans (k b m)))⟩
  obtain ⟨os, oy, oz⟩ := ons (h.off a).subset_compl_right fun b m => (h.apart (ne_of_mem_of_not_mem m n)).subset_compl_right
  have o₀ := Class.inf _ os (Class.finsetInf _ fun b (m : b ∈ e) => On.mono (w b).2 (h.apart (j := a) (by grind [disjoint_left])).subset_compl_right)
  obtain ⟨U, r₁, r₂, ob⟩ := h.exists_sites w d
  obtain ⟨us, uy, uz⟩ := ons r₁ fun b m => r₂ b (mem_insert_of_mem m); obtain ⟨ua, ut⟩ := on_star r₁ r₂
  have cut := (h.cut (s := s) (a := a) (u := insert a s) (l := l) w (.inl rfl)).trans_le
    (sup_le_sup inf_le_right (inf_le_inf_left _ (le_sup_right.trans (diagonalSum_insert (s := s)).ge)))
  have size := (excess_mono₃ le_rfl (le_sup_left (b := l.sup x))).trans (h.rank_le s)
  have tl : FrameWithGenericSections.frameDiagonalSum R t (insert a s) ≤ FrameWithGenericSections.frameDiagonalSum R t s ⊔ l.sup x ⊔ R.D (t a).frame (t a).cell := diagonalSum_insert.trans_le (sup_le_sup_right le_sup_left _)
  have ei : (fun j => R.K (p j) (γ j) ⊔ (insert a s).sup fun a => (t a).frame.K (p j) (t a).cell) = fun j => Z j ⊔ (t a).frame.K (p j) (t a).cell :=
    funext fun j => by rw [sup_insert, sup_comm _ (s.sup _), sup_assoc]
  replace sum : ∑ j, exc (span R t s) (Z j) ≤ _ := sum s
  dsimp only at into onto cut ⊢; rw [ei] at into onto; clear ei ons
  generalize FrameWithGenericSections.frameDiagonalSum R t s ⊔ l.sup x = Y, e.inf x = B, R.D (t a).frame (t a).cell = D at *; clear_value Z
  set I := univ.inf fun j => Z j ⊔ (t a).frame.K (p j) (t a).cell
  have ui : On U I := Class.finsetInf _ fun j _ => Class.sup _ (uz j) (On.mono (Frame.on_K ..) ((t a).subset.trans (r₂ a (by simp))))
  have top {A} (k : A ≤ (t a).frame.space) : X ⊓ A ≤ span R t (insert a s) ⊓ B := by rw [span_insert, inf_right_comm]; exact inf_le_inf le k
  have e₁ : exc (span R t (insert a s) ⊓ B ⊓ (Y ⊔ span R t s ⊓ B ⊓ I)) (Y ⊔ D) ≤ 3 * ε * unit R t (insert a s) * rk B := by
    have all : ∀ i, On (t a).sitesᶜ (Sum.elim (cond · Y (span R t s ⊓ B)) Z i) := Sum.forall.2 ⟨Bool.forall_bool.2 ⟨o₀, oy⟩, oz⟩
    choose Q far c o using (On.exists_countable <| all ·)
    obtain ⟨f, z, range, fix⟩ := (Split.roomy_on (Split.not_countable_compl (Set.countable_iUnion c))).exists_proj
      (On.mono (t a).frame.on_space ((t a).subset.trans (Set.subset_compl_comm.1 (Set.iUnion_subset far))))
    have keep (i : Bool ⊕ κ) {v : Unit → Ω.M} := Split.apply_mem (x := v) (On.indep_compl (On.mono (o i) (Set.subset_iUnion Q i)) z).symm
    refine (excess_mono₃ (c := Y ⊔ span R t (insert a s) ⊓ I ⊓ B) (fun v m => ?_) le_rfl).trans ?_
    · obtain ⟨u, k, j⟩ := Split.mem_sup_iff.1 m.2
      rw [span_insert] at m ⊢
      refine Split.mem_sup_iff.2 ⟨f u, have b := keep (.inl false) k.1; ⟨⟨⟨b.1, range u⟩, mem_finsetInf.2 fun j i => ?_⟩, b.2⟩, by simpa [fix v m.1.1.2] using keep (.inl true) j⟩
      obtain ⟨b, x, y⟩ := Split.mem_sup_iff.1 (mem_finsetInf.1 k.2 j i)
      exact Split.mem_sup_iff.2 ⟨b, x, by simpa [fix b (Frame.K_le _ _ _ x)] using keep (.inr j) y⟩
    have := rk_nonneg B
    grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left (a := Y)), zero_add, ← tl, Cycle.excess_inf_eq_mul_rank (Class.inf _ ua ui) ut ob, into]
  have e₂ : exc (span R t (insert a s) ⊓ B ⊓ (Y ⊔ D)) (Y ⊔ span R t s ⊓ B ⊓ I) ≤ 7 * ε * unit R t (insert a s) * rk B := by
    have := rk_nonneg B; have o := Class.inf _ ua ut
    rw [inf_right_comm _ B (Y ⊔ D)]
    grw [cut, Indep.sup_inf (On.indep_compl uy ob) (On.indep_compl o ob), excess_sup_sup, excess_eq_zero₂.2 (inf_le_left (a := Y)), excess_inf_le₂,
      excess_eq_zero₂.2 (inf_le_inf_right B (inf_le_of_left_le (span_insert.trans_le inf_le_left))), Cycle.excess_inf_eq_mul_rank o ui ob, onto, zero_add, zero_add]
  obtain ⟨W, ow, k⟩ := Split.roomy_on (Split.not_countable_compl (t a).countable) (Class.inf _ ox oy)
  have sum' : X ⊓ Y ⊔ W ⊓ X = X := by rw [← sup_inf_assoc_of_le _ inf_le_left, k.sup_eq_top, top_inf_eq]
  have small : rk (W ⊓ X) ≤ V * unit R t s * rk B := ((excess_mono₃ le le_rfl).trans ((Cycle.excess_inf_eq_mul_rank us uy ob).trans_le (mul_le_mul_of_nonneg_right size (rk_nonneg _)))).trans' <| by
    have := rk_sup_add_inf (X ⊓ Y) (W ⊓ X); rw [sum', ← inf_assoc, k.inf_eq_bot, bot_inf_eq, rk_bot] at this; rw [excess_eq_rank_sub_rank_inf₂]; linarith
  replace ow := Class.inf _ ow ox; generalize W ⊓ X = W at ow sum' small
  obtain ⟨C, oc, crowd⟩ := (h.best a r).crowd p ow o₀ oy oz
  rw [show span R t s ⊓ B ⊓ (univ.inf fun j => span R t s ⊓ B ⊓ (Z j ⊔ (t a).frame.K (p j) (t a).cell)) = span R t s ⊓ B ⊓ I from
    eq_of_forall_le_iff fun _ => by simp +contextual [I]] at oc crowd
  have m {X : Ω.Sub Unit} (o : On (t a).sitesᶜ X) : On ((t a).sitesᶜ ∪ (t a).frame.sites) X := On.inl o
  replace oc : On (t a).sitesᶜ C := On.mono (oc _ (Class.inf _ (Class.inf _ (m ow) (Class.sup _ (m oy) (Class.inf _ (m o₀)
    (Class.finsetInf _ fun j _ => Class.sup _ (m (oz j)) (On.inr (Frame.on_K ..)))))) (On.inr (Frame.on_space _)))) fun _ m => m.1.resolve_right m.2
  have c₁ := excess_le_add_inf₂ (top (w' a).1) (Y ⊔ span R t s ⊓ B ⊓ I) (Y ⊔ D); have c₂ := excess_le_add_inf₂ (top ((t a).gen_le r)) (Y ⊔ D) (Y ⊔ span R t s ⊓ B ⊓ I)
  have yj : Y ≤ Y ⊔ span R t s ⊓ B ⊓ I := le_sup_left
  generalize Y ⊔ span R t s ⊓ B ⊓ I = J at e₁ e₂ crowd c₁ c₂ yj
  have form {A} (l : A ≤ (t a).frame.space) (o : On (t a).sites A) : exc (X ⊓ A) J = rk W * rk A - rk (W ⊓ J ⊓ (t a).frame.space ⊓ A) := by
    rw [inf_assoc (W ⊓ J), inf_eq_right.2 l, inf_right_comm, ← (On.indep_compl o ow).symm.rk_inf, ← excess_eq_rank_sub_rank_inf₂, ← sum',
      Indep.sup_inf (On.indep_compl o (Class.inf _ ox oy)).symm (On.indep_compl o ow).symm, exc, exc, sup_comm (X ⊓ Y ⊓ A), sup_assoc,
      sup_eq_right.2 (inf_le_of_left_le (inf_le_of_right_le yj))]
  rw [form (w' a).1 (w' a).2, eq] at c₁; rw [form ((t a).gen_le r) ((t a).on_gen r)] at c₂
  have b := (excess_mono₃ (a := W ⊓ J ⊓ (t a).frame.space ⊓ C) (inf_le_inf_right C inf_le_right) le_rfl).trans_eq (Cycle.excess_inf_eq_mul_rank (On.mono (Frame.on_space _) (t a).subset) (w' a).2 oc)
  rw [excess_of_ge₂ (w' a).1, excess_eq_rank_sub_rank_inf₂, eq] at b
  simp only [Cycle.excess_inf_eq_mul_rank us (uz _) ob, ← sum_mul] at crowd
  have pos := (mul_pos h.pos (h.size a)).le; rw [unit_insert n] at e₁ e₂ ⊢
  linarith [rk_mono (inf_le_inf_right (y a) (inf_le_left : W ⊓ J ⊓ (t a).frame.space ⊓ C ≤ _)),
    mul_le_mul_of_nonneg_left (add_le_add small (mul_le_mul_of_nonneg_right sum (rk_nonneg B))) pos]

variable (w : Within t y) (eq : ∀ a ∈ e, rk (y a) = rk ((t a).gen (ρ a)))
include w eq

theorem coker_le (l : e ⊆ s) : exc (span R t s) (FrameWithGenericSections.frameDiagonalSum R t s ⊔ e.sup fun a => (t a).gen (ρ a)) ≤
    exc (span R t s) (FrameWithGenericSections.frameDiagonalSum R t s ⊔ e.sup y) + #e * ((2 * V + 10) * ε * unit R t s) := by
  refine le_of_steps (Φ := fun x => exc (span R t s) (FrameWithGenericSections.frameDiagonalSum R t s ⊔ e.sup x)) w eq (fun _ _ k => by rw [sup_congr rfl k]) fun x z _ a m => ?_
  have k := h.replace z w (notMem_erase a s) (disjoint_empty_right _) (erase_subset_erase a l) (eq a m)
    (on_star (s := s.erase a) (h.off a).subset_compl_right fun b m => (h.apart (ne_of_mem_erase m)).subset_compl_right).1 (by simp)
  have f {A} (b : A ≤ (t a).frame.space) (o : On (t a).sites A) : exc (span R t s) (FrameWithGenericSections.frameDiagonalSum R t s ⊔ e.sup (Function.update x a A)) =
      exc (span R t s) (FrameWithGenericSections.frameDiagonalSum R t s ⊔ (e.erase a).sup x) - exc (span R t (s.erase a) ⊓ A) (FrameWithGenericSections.frameDiagonalSum R t s ⊔ (e.erase a).sup x) := by
    have top : span R t (s.erase a) ⊓ A = span R t s ⊓ A := by conv_rhs => rw [← insert_erase (l m), span_insert, inf_assoc, inf_eq_right.2 b]
    conv_lhs => rw [← insert_erase m, sup_insert, Function.update_self, sup_congr rfl fun _ => update_erase (e := e) (a := a) x A, sup_comm A, ← sup_assoc]
    have := rk_sup_add_inf (span R t s ⊓ (FrameWithGenericSections.frameDiagonalSum R t s ⊔ (e.erase a).sup x)) (span R t s ⊓ A)
    rw [← h.cut z (.inr ⟨b, o⟩), ← inf_inf_distrib_left, inf_comm (_ ⊔ _) A, ← inf_assoc] at this; simp only [top, excess_eq_rank_sub_rank_inf₂]; linarith
  rw [sup_right_comm, ← diagonalSum_insert, insert_erase (l m), inf_empty] at k
  rw [f (w a).1 (w a).2, f ((t a).gen_le _) ((t a).on_gen _)]; simp only [rk_top, Nat.card_unique, Nat.cast_one] at k; linarith

theorem kernel_le (d : Disjoint s e) : letI Φ (x : α → _) := exc (span R t s ⊓ e.inf fun a => x a ⊓ FrameWithGenericSections.frameDiagonalSum R t (insert a s)) (FrameWithGenericSections.frameDiagonalSum R t s)
    Φ (fun a => (t a).gen (ρ a)) ≤ Φ y + #e * ((2 * V + 10) * ε * (unit R t s * ∏ a ∈ e, ((t a).size + rk ((t a).gen (ρ a))))) := by
  refine le_of_steps w eq (Φ := fun x => exc (span R t s ⊓ e.inf fun a => x a ⊓ FrameWithGenericSections.frameDiagonalSum R t (insert a s)) (FrameWithGenericSections.frameDiagonalSum R t s))
    (fun _ _ k => by rw [inf_congr rfl fun a m => congrArg (· ⊓ _) (k a m)]) fun x z ranks a m => ?_
  have n := disjoint_right.1 d m
  have o {u : Finset α} (n : a ∉ u) := on_star (R := R) (t := t) (s := u) (h.off a).subset_compl_right fun b m => (h.apart (ne_of_mem_of_not_mem m n)).subset_compl_right
  let X := span R t s ⊓ (e.erase a).inf fun a => x a ⊓ FrameWithGenericSections.frameDiagonalSum R t (insert a s)
  have ox : On (t a).sitesᶜ X := Class.inf _ (o n).1 (Class.finsetInf _ fun b m => Class.inf _ (On.mono (z b).2 (h.apart (ne_of_mem_erase m)).subset_compl_right) (o (by grind)).2)
  have k := h.replace (e := e.erase a) z w n (by grind [disjoint_left]) (empty_subset _) (eq a m) ox (inf_le_inf_left _ (inf_mono_fun fun _ _ => inf_le_left))
  have f {A} (b : On (t a).sites A) : exc (span R t s ⊓ e.inf fun b => Function.update x a A b ⊓ FrameWithGenericSections.frameDiagonalSum R t (insert b s)) (FrameWithGenericSections.frameDiagonalSum R t s) =
      exc X (FrameWithGenericSections.frameDiagonalSum R t s) * rk A - exc (X ⊓ A) (FrameWithGenericSections.frameDiagonalSum R t (insert a s)) := by
    rw [← Cycle.excess_inf_eq_mul_rank ox (o n).2 (by simpa), ← Split.excess_inf_eq_sub₃ (le_sup_left.trans diagonalSum_insert.ge)]
    conv_lhs => rw [← insert_erase m, inf_insert, Function.update_self, inf_congr rfl fun b k => congrArg (· ⊓ FrameWithGenericSections.frameDiagonalSum R t (insert b s)) (update_erase (e := e) (a := a) x A k)]
    congr 1; simp only [X]; ac_rfl
  rw [sup_empty, sup_bot_eq, ← diagonalSum_insert] at k
  rw [f (w a).2, f ((t a).on_gen _), eq a m]
  have b : unit R t (insert a s) * rk ((e.erase a).inf x) ≤ unit R t s * ∏ a ∈ e, ((t a).size + rk ((t a).gen (ρ a))) := by
    have := SteinbergRankThree.Picard.Modules.excess_finsetInf (s := e.erase a) h.apart fun b _ => ⟨(z b).2, Class.bot _⟩
    simp only [sup_bot, excess_bot₂] at this
    rw [unit_insert n, this, ← mul_prod_erase _ _ m, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right (rk_nonneg _)) (prod_le_prod₀ (fun _ _ => rk_nonneg _) fun b m =>
      le_add_of_nonneg_of_le (h.size b).le (ranks b (mem_of_mem_erase m)).le) (prod_nonneg fun _ _ => rk_nonneg _) (add_nonneg (h.size a).le (rk_nonneg _))) (h.unit_pos s).le
  have v : 0 ≤ V := nonneg_of_mul_nonneg_left ((exc_nonneg ..).trans (h.rank_le s)) (h.unit_pos s); have := h.pos
  linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2 * V + 10) * ε)]

end IsThin
end SteinbergForms.Cycle.Good
