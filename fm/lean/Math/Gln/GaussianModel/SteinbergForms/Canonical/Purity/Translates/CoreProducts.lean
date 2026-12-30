import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.BoundedTranslations
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SpannedFamilies
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.FunctionSequenceRing
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FrameFarNumber

noncomputable section
namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Finset Filling Filling.FilledFibreForms PairedFactors
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)
open Cover.Lengths (sections Reads value)
open Lin.Map (image_le_iff image_mono)

variable [SteinbergRankThree.Datum] {n m m' : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {α : Type} [Fintype α] {U U' : Set Site}
  {v w w' : Fin 2 → ℝ} {B B' θ e e' : ℝ} {a b F F' : Y.Pt → Bop K} {A A' : Y.Pt → K.Sub Unit} {V V' : K.Sub Unit} {D E : Filling.Divisor n}
set_option linter.unusedSectionVars false

theorem rank_add_le (a b) : Y.gauss.rank (a + b) ≤ Y.gauss.rank a + Y.gauss.rank b :=
  (Weight.mono _ fun y => Map.rk_add_le (Bop.val (a y)) (Bop.val (b y)) ⊤).trans_eq (Weight.map_add ..)

theorem rank_mul_le (a b) : Y.gauss.rank (a * b) ≤ Y.gauss.rank a ∧ Y.gauss.rank (a * b) ≤ Y.gauss.rank b :=
  ⟨Weight.mono _ fun y => (Map.rk_mul_le (Bop.val (a y)) (Bop.val (b y))).1, Weight.mono _ fun y => (Map.rk_mul_le (Bop.val (a y)) (Bop.val (b y))).2⟩

theorem le_rank_mul (a b) : Y.gauss.rank a + Y.gauss.rank b ≤ Y.gauss.rank (a * b) + 1 := by
  simpa [Frames.List.rank] using Y.gauss.mean.mono (f := fun y => (a y).rank + (b y).rank) (g := fun y => (a y * b y).rank + 1) fun y => Map.le_rk_mul (Bop.val (a y)) (Bop.val (b y))

theorem rank_sub_le (a b) : Y.gauss.rank (a - b) ≤ Y.gauss.rank a + Y.gauss.rank b := by grw [sub_eq_add_neg, rank_add_le, ← neg_one_mul, (rank_mul_le _ _).2]

@[simp] theorem rank_zero : Y.gauss.rank 0 = 0 := by simp [Frames.List.rank, Bop.rank, Lin.Map.range]

theorem rank_sum_le (a : α → _) : Y.gauss.rank (∑ l, a l) ≤ ∑ l, Y.gauss.rank (a l) := le_sum_of_subadditive _ rank_zero.le rank_add_le ..

theorem length_mul (h : Y.gauss.Integral (std n v) a) (k : Y.gauss.Integral (std n w) b) (p : 0 ≤ θ) :
    Y.gauss.length 0 θ a + Y.gauss.length 0 θ b ≤ Y.gauss.length 0 θ (a * b) + θ := by
  suffices h : _ by simpa [Frames.List.length] using Y.gauss.mean.mono_ae (f := fun y => lenIn 0 θ (a y) + lenIn 0 θ (b y)) (g := fun y => lenIn 0 θ (a y * b y) + θ) h
  filter_upwards [h.vanishes.ae, k.vanishes.ae] with y h k
  simp only [flat, sub_zero] at h k
  have e : (a y * b y).lattice = (Bop.val (a y)).act (b y).lattice := by simp [Bop.lattice, act_mul]
  have l : (a y * b y).lattice ≤ (a y).lattice := e.trans_le (act_mono _ k)
  have x := len_push (Bop.val (a y)) (M := ball 0) (N := (b y).lattice ⊔ ball θ) (N' := (a y * b y).lattice ⊔ ball θ)
    ((act_sup ..).trans_le (sup_le_sup e.ge ((act_ball ..).trans_le (by simpa using! (twist θ).mono h)))) (by within)
  have z := len_eq_of_le_left k (ball θ)
  rw [len_ball_ball p] at z; simp at z
  rw [lenIn_eq h, lenIn_eq k, lenIn_eq (l.trans h), len_eq_of_le_left l _ (h.trans_within (by within))]
  rw [← Bop.lattice] at x; linarith

theorem support_mul {P : Type} {a b : P → Bop K} : (∃ S : Set Site, S.Countable ∧ ∀ y, (a y).On S) → (∃ S : Set Site, S.Countable ∧ ∀ y, (b y).On S) →
    ∃ S : Set Site, S.Countable ∧ ∀ y, ((a * b) y).On S :=
  fun ⟨_, c, o⟩ ⟨_, d, p⟩ => ⟨_, c.union d, fun y => ((o y).mono Set.subset_union_left).mul ((p y).mono Set.subset_union_right)⟩

theorem rk_finsetSup_le {ι : Type} [Finite ι] (s : Finset α) (Z : α → K.Sub ι) : rk (s.sup Z) ≤ ∑ l ∈ s, rk (Z l) := by
  simpa using exc_finsetSup_le_sum (s := s) (a := Z) (b := fun _ => ⊥)

theorem sections_mono (a : Reads Y A V) (b : Reads Y A' V') (l : V ≤ V') : sections Y D A ≤ sections Y D A' := by
  rw [sections, sections, a.value_eq, b.value_eq]
  exact inf_le_inf_left _ (iInf_mono fun _ => Lin.Map.preimage_mono _ fun _ m => mem_pow.2 fun _ => l (mem_pow.1 m _))

theorem image_sections (r : Reads Y A V) (s : Reads Y A' V') (h : Y.Acts D E a) (l : ∀ y, (Bop.val (a y)).image (A y) ≤ A' y) :
    (Y.act D E a).image (sections Y D A) ≤ sections Y E A' :=
  image_le_iff.2 ((r.sections_mono (Sections.reads_form ⟨⟨_, h.mem⟩, h.off⟩ s).2 fun y => image_le_iff.1 (l y)).trans ((s.sections_preimage h).trans_le inf_le_right))

theorem rk_row (r : Reads Y A V) {z : α → _} (h : ∀ l, Y.Acts D E (z l)) (s : Finset α) :
    letI x := Y.gauss.mean fun y => rk (s.sup fun l => (Bop.val (z l y)).image (A y)); letI Z := s.sup fun l => (Y.act D E (z l)).image (sections Y D A)
    rk Z ≤ rk (Y.frame E) * x ∧ #s * rk (sections Y D A) - rk Z ≤ rk (Y.frame D) * (#s * Y.gauss.mean (fun y => rk (A y)) - x) := by
  have reads := Reads.finsetSup fun l => (Sections.reads_form ⟨⟨_, (h l).mem⟩, (h l).off⟩ r).1
  have le (s) := Finset.sup_le fun l m => image_sections r (reads s) (h l) fun _ => le_sup_of_le m le_rfl
  refine ⟨(rk_mono (le s)).trans (reads s).rk_sections_le, ?_⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons l s _ ih =>
    have key {ι κ : Type} [Finite ι] [Finite κ] (f : K.Map ι κ) (X Z) : rk (f.image X ⊔ Z) = rk Z + rk X - rk (X ⊓ f.preimage Z) := by
      have := excess_preimage₄ f X Z
      simp only [exc] at this; linarith [rk_sup_add_inf X (f.preimage Z), rk_sup_add_inf (f.image X) Z]
    have back := (Sections.reads_form ⟨⟨_, (h l).mem⟩, (h l).off⟩ (reads s)).2
    have inf {A' V'} (k : Reads Y A' V') : (sections Y D fun y => A y ⊓ A' y) = sections Y D A ⊓ sections Y D A' :=
      eq_of_forall_le_iff fun _ => by simp [sections, (r.inf k).value_eq, r.value_eq, k.value_eq, pow_inf, Lin.Map.preimage_inf, forall_and]; tauto
    have := (r.inf back).rk_sections_le (D := D)
    grw [inf back, (reads s).sections_preimage (h l), ← inf_assoc, inf_eq_left.2 (show sections Y D A ≤ _ from inf_le_left), ← le s] at this
    simp [key]; linarith

theorem rank_cosection (f z d : α → Bop K) (A : K.Sub Unit) : letI x := ∑ l, exc (Bop.val (f l)).range A - (∑ l, z l * f l).rank
    0 ≤ x + rk (univ.sup fun l => (Bop.val (z l)).image A) ∧ rk (univ.sup fun l => (Bop.val (d l)).image A) ≤ x + Fintype.card α * rk A + (∑ l, d l * f l).rank := by
  set C := (Lin.Map.tuple fun l => Bop.val (f l)).range
  have row (z : α → Bop K) : (univ.sup fun l => (Bop.val (z l)).image A) = (Lin.Map.cotuple fun l => Bop.val (z l)).image (.pi fun _ => A) := by
    classical
    refine le_antisymm (fun x m => ?_) (image_le_iff.2 fun x m => ?_)
    · obtain ⟨y, k, rfl⟩ := exists_sum_eq m
      choose x k e using fun l => Lin.Map.mem_image.1 (k l)
      exact Lin.Map.mem_image.2 ⟨fun p => x p.1 p.2, by simpa, by ext; simp [e]⟩
    · simp only [Lin.Map.mem_preimage, Lin.Map.cotuple_apply, ← Finset.sum_apply]
      exact sum_mem fun l k => le_sup (f := fun l => (Bop.val (z l)).image A) k (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pi.1 m l, rfl⟩)
  have col (z : α → Bop K) : (∑ l, z l * f l).rank = rk ((Lin.Map.cotuple fun l => Bop.val (z l)).image C) := by
    rw [← Lin.Map.image_comp]; exact congrArg (fun f : K.Map _ _ => rk f.range) (by ext; simp)
  have l : exc C (.pi fun _ => A) ≤ ∑ l, exc (Bop.val (f l)).range A := (excess_mono₃ (image_le_iff.2 fun x _ => by simp) le_rfl).trans_eq (excess_pi₂ ..)
  have swap {ι : Type} [Finite ι] (X Z : K.Sub ι) : rk X + exc Z X = rk Z + exc X Z := by simp only [exc, sup_comm X, inf_comm X]; ring
  simp only [row, col]
  generalize (Lin.Map.cotuple fun l => Bop.val (z l)) = r, (Lin.Map.cotuple fun l => Bop.val (d l)) = s
  have := swap C (.pi fun _ => A); simp only [rk_pi, sum_const, card_univ, nsmul_eq_mul] at this
  generalize (Lin.Sub.pi fun _ : α => A) = Z at *
  exact ⟨by linarith [swap (r.image C) (r.image Z), exc_nonneg (r.image Z) (r.image C), show exc (r.image C) (r.image Z) ≤ _ from Lin.Map.excess_image_le₄ ..],
    by linarith [swap (s.image C) (s.image Z), exc_nonneg (s.image C) (s.image Z), show exc (s.image Z) (s.image C) ≤ _ from Lin.Map.excess_image_le₄ ..,
      show rk (r.image C) ≤ _ from Lin.Map.rk_image_le ..]⟩

theorem isExpr_inf (a : IsExpr X A) (b : IsExpr X A') : IsExpr X fun y => A y ⊓ A' y := fun e p => by
  obtain ⟨ι, _, T, ψ, R, f, a⟩ := a _ (half_pos p)
  obtain ⟨κ, _, N, χ, S, g, b⟩ := b _ (half_pos p)
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim T N, Sum.elim ψ χ, (relOfMat (.pull fun _ => ())).relSymm.relComp ((R.relProd S).relComp (relOfMat (.pull (Equiv.sumProdDistrib ι κ Unit))).relSymm),
    Sum.rec f g, le_trans ?_ ((add_le_add a b).trans_eq (add_halves e))⟩
  rw [← Weight.map_add]; refine Weight.mono _ fun y => ?_
  have : (Stalk.block (Sum.elim T N) (Sum.elim ψ χ) (X.pt y)).comap (.pull (Equiv.sumProdDistrib ι κ Unit)) = (Stalk.block T ψ (X.pt y)).prod (Stalk.block N χ (X.pt y)) := by
    ext; simp [Stalk.block]
  have e (A B : K.Sub Unit) : (A.prod B).comap (.pull fun _ => ()) = A ⊓ B := by ext; simp
  simp only [relImage_relComp, relImage_relSymm, relPreimage_relOfMat, this, relImage_relProd, e]; exact dist_inf_inf ..

theorem walls_nonneg (I : Fin 2 → Fin n) : 0 ≤ walls I := sum_nonneg fun _ _ => Finsupp.single_nonneg.2 zero_le_one

@[simp] theorem deg_walls (I : Fin 2 → Fin n) : deg (walls I) = 1 := by ext k; fin_cases k <;> simp [walls]

theorem std_mono (l : v ≤ w) : std n v ≤ std n w := by simpa using Filling.Divisor.std_nonneg (n := n) (sub_nonneg.2 l)

theorem widen (h : Y.gauss.Integral (std n v) a) (l : v ≤ w) : Y.gauss.Integral (std n w) a := (h.vanishes.change (s := 0) (Y.forms_mono (std_mono l) h.mem) (by simp)).integral

theorem card_mul_rk_sections_le_bulk {u p} {f : α → Y.Pt → Bop K} {z : Fin n → α → _} (r : Reads Y A V) (pB : 0 ≤ B) (mem : ∀ b l, z b l ∈ Y.forms (B • walls (fun _ => b) + std n (u - v)) ∧ Off Y.sites (z b l))
    (close : ∀ b, Y.gauss.rank (∑ l, z b l * f l - p) ≤ e) (large : 1 - e ≤ Y.gauss.rank p)
    (thin : Fintype.card α * Y.gauss.mean (fun y => rk (A y)) + ∑ l, Y.gauss.mean (fun y => exc (Bop.val (f l y)).range (A y)) ≤ 1 + e) :
    Fintype.card α * rk (sections Y (std n v) A) ≤ Y.unit * (bulk n u + 3 * e * bulk n v + 5 * e * bulk n (u + (B • 1 + B • 1))) := by
  obtain ⟨i, j, ne⟩ := (Fin.nontrivial_iff_two_le.2 (Nat.AtLeastTwo.prop (n := n))).exists_pair_ne
  let P (b : Fin n) := B • walls fun _ => b
  let E := std n u + (P j + P i)
  have side (b c) (eq : std n u + P b + P c = E) (l) : Y.Acts (std n v) E (z b l) ∧ ∀ S, (Y.act (std n v) E (z b l)).image S ≤ Y.part E (P c) := by
    have x : Y.Acts (std n v) (std n u + P b) (z b l) := .of_mem (mem b l).1 (mem b l).2 (by simp only [P, map_sub, map_add]; abel)
    have y : Y.Acts (std n u + P b) E 1 := .one (eq ▸ le_add_of_nonneg_right (smul_nonneg pB (walls_nonneg _)))
    rw [← one_mul (z b l), y.act_mul x, Frames.part_eq eq]
    exact ⟨y.mul x, fun _ => (Lin.Map.image_comp ..).trans_le (image_mono _ le_top)⟩
  have left := side i j (by simp only [E]; abel)
  have right := side j i (add_assoc ..)
  have meet : rk (Y.part E (P j) ⊓ Y.part E (P i)) ≤ rk (Y.frame (std n u)) := by
    have e (b : Fin n) : Filling.Divisor.mono .coord (fun _ => Pi.single b B.toNNReal) = P b := by
      simp only [P, walls, smul_sum]; exact sum_congr rfl fun k _ => (Fintype.sum_eq_single b fun _ ne => by simp [ne]).trans (by simp [pB])
    have := Y.graded.distrib E {fun _ => Pi.single j B.toNNReal} fun _ => Pi.single i B.toNNReal
    rw [sup_singleton, sup_singleton, show (fun _ : Fin 2 => Pi.single j B.toNNReal) ⊔ (fun _ => Pi.single i B.toNNReal) = (fun _ => (Pi.single j B.toNNReal : Fin n → NNReal)) + fun _ => Pi.single i B.toNNReal from
      funext₂ fun _ k => by by_cases x : k = i <;> simp [x, ne], Filling.Divisor.mono_add, e, e] at this
    rw [this, Frames.part_eq rfl, ← (Frames.Acts.one (le_add_of_nonneg_right (add_nonneg (smul_nonneg pB (walls_nonneg _)) (smul_nonneg pB (walls_nonneg _))))).image_frame]
    exact Lin.Map.rk_image_le ..
  have kernel := (rk_row r (left · |>.1) univ).2
  have error := (rk_row r (fun l => (left l).1.sub (right l).1) univ).1
  generalize sections Y (std n v) A = S at *
  have inside := Finset.sup_le (s := univ) fun l _ => (left l).2 S
  have near : (univ.sup fun l => (Y.act (std n v) E (z i l)).image S) ≤ Y.part E (P i) ⊔ univ.sup fun l => (Y.act (std n v) E (z i l - z j l)).image S :=
    Finset.sup_le fun l k => le_trans (image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, _, Lin.Map.mem_image.2 ⟨x, m, rfl⟩,
      by rw [(left l).1.act_sub (right l).1]; simp⟩)) (sup_le_sup ((right l).2 S) (le_sup_of_le k le_rfl))
  have total {ι : Type} [Finite ι] {A B C Z : K.Sub ι} (a : A ≤ B) (b : A ≤ C ⊔ Z) : rk A ≤ rk (B ⊓ C) + rk Z := by
    linarith [rk_sup_add_inf A C, rk_mono (inf_le_inf_right C a), rk_mono (sup_le b le_sup_left), rk_sup_add_inf C Z, rk_nonneg (C ⊓ Z)]
  have point (y) := rank_cosection (f · y) (z i · y) (fun l => (z i l - z j l) y) (A y)
  have x := Y.gauss.mean.mono (point · |>.1)
  have y := Y.gauss.mean.mono (point · |>.2)
  have full := rank_sub_le (∑ l, z i l * f l) (∑ l, z i l * f l - p)
  have agree := rank_sub_le (∑ l, z i l * f l - p) (∑ l, z j l * f l - p)
  grw [sub_sub_cancel, close, ← large] at full
  grw [sub_sub_sub_cancel_right, close, close] at agree
  simp [Frames.List.rank, sub_mul] at x y full agree
  rw [card_univ] at kernel
  replace kernel := kernel.trans (mul_le_mul_of_nonneg_left (c := 3 * e) (by linarith) (rk_nonneg _))
  replace error := error.trans (mul_le_mul_of_nonneg_left (c := 5 * e) (by simp; linarith) (rk_nonneg _))
  rw [Y.rk_frame, volume_eq] at kernel error meet
  rw [show deg E = u + (B • 1 + B • 1) by simp [E, P]] at error
  rw [Filling.Divisor.deg_std] at kernel meet
  linarith [total inside near]

structure Slider (X : Target Y) (m : ℕ) (U : Set Site) (w : Fin 2 → ℝ) (B θ e : ℝ) (F : Y.Pt → Bop K) where
  α : Type
  [fintype : Fintype α]
  c : α → Bop K
  (f g : α → Y.Pt → Bop K)
  z : Fin n → α → Y.Pt → Bop K
  (p d : Y.Pt → Bop K)
  A : Y.Pt → K.Sub Unit
  card : Fintype.card α = m
  fam : Fam Y U A
  expr : IsExpr X A
  on (l : α) : (c l).On U ∧ ∀ y, (f l y).On U
  lies (y : Y.Pt) : (F y).On U
  mem (l) : f l ∈ Y.forms (std n w) ∧ ∀ b, z b l ∈ Y.forms (B • walls (fun _ => b) + std n (e • 1 - w))
  integral : Y.gauss.Integral (std n w) F
  unit : (1 - e) * θ ≤ Y.gauss.length 0 θ F
  eq : F =ᶠ[Y.large] ∑ l, (fun _ => c l) * f l
  inside (l) : (Y.gauss.mean fun y => exc (Bop.val (f l y)).range (A y)) ≤ 0
  thin : (Y.gauss.mean fun y => |m * rk (A y) - 1|) ≤ e
  agree (b : Fin n) : Y.gauss.rank (∑ l, z b l * g l - p) ≤ e
  full : 1 - e ≤ Y.gauss.rank p
  narrow : d ∈ Y.forms (std n (e • 1)) ∧ 1 - e ≤ Y.gauss.rank d
  divide (l : α) : Y.gauss.rank (d * g l - f l) ≤ e
  support (l : α) : ∃ S : Set Site, S.Countable ∧ ∀ y, (g l y).On S

namespace Slider
attribute [instance] fintype

def one (p : 0 ≤ θ) : Slider X 1 U 0 0 θ 0 1 where
  α := Unit; c := 1; f := 1; g := 1; d := 1; z := 1; p := 1; A _ := ⊤
  card := rfl
  fam := .of .top fun _ => Class.top _
  expr _ p := ⟨Empty, inferInstance, Empty.elim, Empty.elim, ⊤, nofun, by
    simpa [show ∀ B : K.Sub (Empty × Unit), (⊤ : K.Sub (_ ⊕ Unit)).relImage B = ⊤ from fun B => top_unique fun _ _ => mem_relImage.2 ⟨0, zero_mem _, by simp [Lin.Sub.Rel]⟩] using p.le⟩
  on _ := ⟨.one, fun _ => .one⟩
  lies _ := .one
  mem _ := by simpa using! Y.const_mem 1
  integral := by simpa using .one
  unit := by simpa [Frames.List.depth] using (Y.gauss.depth_one p).ge
  eq := .of_forall (by simp)
  inside _ := by simp
  thin := by simp
  agree _ := by simp
  full := by simp [Frames.List.rank, Bop.rank, Lin.Map.range]
  narrow := by simpa [Frames.List.rank, Bop.rank, Lin.Map.range] using! Y.const_mem 1
  divide _ := by simp
  support _ := Y.exists_on (Y.const_mem 1)

variable (h : Slider X m U w B θ e F)
include h

theorem nonneg : 0 ≤ e := (Y.gauss.rank_nonneg _).trans (h.agree 0)

def mono (p : 0 ≤ θ) (sub : U ⊆ U') (wide : w ≤ w') (far : B ≤ B') (le : e • 1 - w ≤ e' • 1 - w') : Slider X m U' w' B' θ e' F :=
  have l : e ≤ e' := by have := le 0; simp at this; linarith [wide 0]
  { h with
    fam := h.fam.mono sub
    on l := ⟨(h.on l).1.mono sub, fun y => ((h.on l).2 y).mono sub⟩
    lies y := (h.lies y).mono sub
    mem l := ⟨Y.forms_mono (std_mono wide) (h.mem l).1, fun b => Y.forms_mono (add_le_add (smul_le_smul_of_nonneg_right far (walls_nonneg _)) (std_mono le)) ((h.mem l).2 b)⟩
    integral := widen h.integral wide
    unit := h.unit.trans' (by gcongr)
    thin := h.thin.trans l
    agree b := (h.agree b).trans l
    full := h.full.trans' (by gcongr)
    narrow := ⟨Y.forms_mono (std_mono fun _ => by simpa) h.narrow.1, h.narrow.2.trans' (by gcongr)⟩
    divide j := (h.divide j).trans l }

def move {g : Equiv.Perm Site} (fix : ∀ s ∈ Y.sites, g s = s) : Slider X m (g '' U) w B θ e (g • F) where
  α := h.α; c := (g • h.c ·); f := (g • h.f ·); z := (g • h.z · ·); p := g • h.p; g := (g • h.g ·); d := g • h.d; A y := perm g (h.A y)
  card := h.card
  fam := h.fam.perm fix
  expr ε p := by
    obtain ⟨κ, _, T, ψ, R, f, l⟩ := h.expr ε p
    refine ⟨κ, ‹_›, (T · |>.move g), ψ, perm g R, fun i => ⟨X.move_mem (f i).1 g, (f i).2, (f i).3⟩, le_of_eq_of_le (congrArg _ (funext fun y => ?_)) l⟩
    rw [← (perm g).dist_eq (R.relImage _)]; simp [Stalk.block]
  on l := ⟨on_perm (fun _ : Unit => (h.on l).1) g (), on_perm (h.on l).2 g⟩
  lies := on_perm h.lies g
  mem l := ⟨Y.perm_mem g (h.mem l).1, fun b => Y.perm_mem g ((h.mem l).2 b)⟩
  integral := h.integral.perm g
  unit := by simpa using h.unit
  eq := h.eq.mono fun y e => by simp [e, smul_sum]
  inside l := (h.inside l).trans_eq' (congrArg _ (funext fun y => by rw [← (perm g).excess_hom_eq]; simp [Bop.val_perm]))
  thin := by simpa using h.thin
  agree b := by simpa only [← smul_mul', ← smul_sum, ← smul_sub, Frames.List.rank_perm] using h.agree b
  full := by simpa using h.full
  narrow := ⟨Y.perm_mem g h.narrow.1, by simpa using h.narrow.2⟩
  divide l := by simpa only [← smul_mul', ← smul_sub, Frames.List.rank_perm] using h.divide l
  support l := let ⟨_, c, o⟩ := h.support l; ⟨_, c.image g, on_perm o g⟩

theorem exists_off (c : U'.Countable) (d : Disjoint U' U) :
    ∃ (h : Slider X m U w B θ e F) (S : Set Site), S.Countable ∧ Disjoint U' S ∧ (∀ l y, (h.g l y).On S) ∧ Off U' h.d ∧ ∀ b l, Off U' (h.z b l) := by
  obtain ⟨R, cR, of⟩ := Y.exists_sites fun l => ⟨_, (h.mem l).1⟩
  obtain ⟨Z, cZ, oz⟩ := Y.exists_sites (a := Option.elim' h.d (Function.uncurry h.z)) (Option.rec ⟨_, h.narrow.1⟩ fun p => ⟨_, (h.mem _).2 _⟩)
  choose S cS og using h.support
  have count := cZ.union (Set.countable_iUnion cS)
  obtain ⟨g, keep, away⟩ := exists_copy (cR.mono (Set.inter_subset_left (t := U))) (count.mono Set.sdiff_subset) c Set.disjoint_sdiff_right
  have fix (l) : g • h.f l = h.f l := funext fun y => ((of l y).inter ((h.on l).2 y)).fixed keep
  have off : Disjoint U' (g '' (Z ∪ ⋃ l, S l)) := Set.disjoint_right.2 <| by
    rintro _ ⟨s, m, rfl⟩
    by_cases k : s ∈ R ∩ U
    exacts [(keep s k).symm ▸ d.notMem_of_mem_right k.2, away.notMem_of_mem_right ⟨s, ⟨m, k⟩, rfl⟩]
  have o (j) := off_of_on (on_perm (fun y => (oz j y).mono Set.subset_union_left) g) off
  exact ⟨{ h with
    z := (g • h.z · ·), p := g • h.p, g := (g • h.g ·), d := g • h.d, full := by simpa using h.full
    mem l := ⟨(h.mem l).1, fun b => Y.perm_mem g ((h.mem l).2 b)⟩
    agree b := by simpa only [smul_sub, smul_sum, smul_mul'] using (Y.gauss.rank_perm g).trans_le (h.agree b)
    narrow := ⟨Y.perm_mem g h.narrow.1, by simpa using h.narrow.2⟩
    divide l := by simpa only [smul_sub, smul_mul', fix] using (Y.gauss.rank_perm g).trans_le (h.divide l)
    support l := ⟨_, (cS l).image g, on_perm (og l) g⟩ }, _, count.image g, off,
    fun l => on_perm (fun y => (og l y).mono (Set.subset_union_of_subset_right (Set.subset_iUnion S l) _)) g, o none, fun b l => o (some (b, l))⟩

theorem mul (k : Slider X m' U' w' B' θ e' F') (p : 0 ≤ θ) (c : U'.Countable) (d : Disjoint U U') :
    Nonempty (Slider X (m * m') (U ∪ U') (w + w') (B + B') θ (e + e' + m * e') (F * F')) := by
  obtain ⟨h, S, cS, away, og, -⟩ := h.exists_off c d.symm
  obtain ⟨k, -, -, -, -, od, off⟩ := k.exists_off cS away.symm
  have pe := mul_nonneg m.cast_nonneg k.nonneg
  have on {a b : Bop K} (x : a.On U) (y : b.On U') := (x.mono Set.subset_union_left).mul (y.mono (Set.subset_union_right (s := U)))
  have sum {S} {z f : h.α → Y.Pt → Bop K} {z' f' : k.α → Y.Pt → Bop K} (p : ∀ l y, (f l y).On S) (o : ∀ l, Off S (z' l)) :
      ∑ l : _ × _, z l.1 * z' l.2 * (f l.1 * f' l.2) = (∑ l, z l * f l) * ∑ l, z' l * f' l := by
    rw [Fintype.sum_prod_type, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => ((o j).commute (p i)).mul_mul_mul_comm ..
  have near (x y a b) : Y.gauss.rank (x * y - a * b) ≤ Y.gauss.rank (x - a) + Y.gauss.rank (y - b) := by
    grw [show x * y - a * b = (x - a) * y + a * (y - b) by noncomm_ring, rank_add_le, (rank_mul_le _ _).1, (rank_mul_le _ _).2]
  refine ⟨h.α × k.α, fun l => h.c l.1 * k.c l.2, fun l => h.f l.1 * k.f l.2, fun l => h.g l.1 * k.g l.2, fun b l => h.z b l.1 * k.z b l.2, h.p * k.p, h.d * k.d,
    _, by simp [h.card, k.card], h.fam.inl.inf k.fam.inr,
    isExpr_inf h.expr k.expr, fun l => ⟨on (h.on _).1 (k.on _).1, fun y => on ((h.on _).2 y) ((k.on _).2 y)⟩, fun y => on (h.lies y) (k.lies y),
    fun l => ⟨Y.mul_mem' (h.mem _).1 (k.mem _).1 (by simp), fun b => Y.forms_mono ?_ (Y.mul_mem ((h.mem _).2 b) ((k.mem _).2 b))⟩, h.integral.mul k.integral (by simp),
    by linarith [length_mul h.integral k.integral p, h.unit, k.unit, mul_nonneg pe p], (h.eq.mul k.eq).trans (.of_eq (sum (h.on · |>.2) fun l => off_of_on (fun _ => (k.on l).1) d).symm),
    fun (i, j) => ?_, ?_, fun b => ?_, by linarith [le_rank_mul h.p k.p, h.full, k.full], ⟨Y.forms_mono (by rw [← map_add]; exact std_mono fun _ => by simpa) (Y.mul_mem h.narrow.1 k.narrow.1),
      by linarith [le_rank_mul h.d k.d, h.narrow.2, k.narrow.2]⟩, fun l => ?_, fun _ => support_mul (h.support _) (k.support _)⟩
  · refine (le_add_of_nonneg_right (smul_nonneg pe (Filling.Divisor.std_nonneg (n := n) zero_le_one))).trans_eq ?_
    simp only [map_sub, map_add, map_smul]; module
  · refine le_trans ?_ (add_nonpos (h.inside i) (k.inside j))
    rw [← Weight.map_add]; refine Weight.mono _ fun y => (excess_mono₃ (le_inf ?_ ?_) le_rfl).trans (excess_inf_inf ..)
    on_goal 2 => rw [← (off_of_on (k.on j).2 d).commute (h.on i).2]
    all_goals exact (Map.range_mul ..).trans_le (image_mono _ le_top)
  · refine (Weight.mono _ (g := fun y => |m * rk (h.A y) - 1| + m * |m' * rk (k.A y) - 1|) fun y => ?_).trans (by simp; grw [h.thin, k.thin]; linarith [k.nonneg])
    have := h.fam.on y; have := k.fam.on y
    grw [show ↑(m * m') * rk (h.A y ⊓ k.A y) - 1 = m * rk (h.A y) - 1 + m * rk (h.A y) * (m' * rk (k.A y) - 1) by rw [Indep.rk_inf (by sites)]; push_cast; ring,
      abs_add_le, abs_mul, abs_of_nonneg (mul_nonneg m.cast_nonneg (rk_nonneg (h.A y)))]
    gcongr; exact mul_le_of_le_one_right m.cast_nonneg (rk_le_one _)
  · grw [sum og (off b), near, h.agree, k.agree]; linarith
  · grw [(od.commute (og _)).mul_mul_mul_comm, near, h.divide, k.divide]; linarith

theorem hasFewSections_product (off : Off Y.sites h.d ∧ ∀ b l, Off Y.sites (h.z b l)) (pB : 0 ≤ B) (u) :
    m * rk (sections Y (std n (w + u)) h.A) ≤ Y.unit * (bulk n u + 3 * ((2 * m + 1) * e) * bulk n (w + u - e • 1) + 5 * ((2 * m + 1) * e) * bulk n (u + (B • 1 + B • 1))) +
      m * (Y.unit * bulk n (w + u) - Y.unit * bulk n (w + u - e • 1) * (1 - e)) := by
  have more : e ≤ (2 * m + 1) * e := le_mul_of_one_le_left h.nonneg (by simp)
  have acts : Y.Acts (std n (w + u - e • 1)) (std n (w + u)) h.d := .of_mem h.narrow.1 off.1 (by simp)
  have key {ι κ : Type} [Finite ι] [Finite κ] (f : K.Map ι κ) (X Z) : rk (X ⊓ f.preimage Z) + rk (f.image X ⊔ Z) = rk Z + rk X := by
    have := excess_preimage₄ f X Z
    simp only [exc] at this; linarith [rk_sup_add_inf X (f.preimage Z), rk_sup_add_inf (f.image X) Z]
  have := card_mul_rk_sections_le_bulk (u := u) (v := w + u - e • 1) (Sections.reads_form ⟨⟨_, acts.mem⟩, off.1⟩ h.fam.reads).2 pB (fun b l => ⟨by convert (h.mem l).2 b using 4; abel, off.2 b l⟩)
    (h.agree · |>.trans more) (h.full.trans' (sub_le_sub_left more _)) <| by
      have x := Y.gauss.mean.mono (f := fun y => rk ((Bop.val (h.d y)).preimage (h.A y)) + (h.d y).rank) (g := fun y => rk (h.A y) + 1) fun y =>
        (add_le_add_right (rk_mono le_sup_left) _).trans (by simpa using (key (Bop.val (h.d y)) ⊤ (h.A y)).le)
      have y := (Y.gauss.mean.mono fun y => le_abs_self (m * rk (h.A y) - 1)).trans h.thin
      have z (l) : (Y.gauss.mean fun y => exc (Bop.val (h.g l y)).range ((Bop.val (h.d y)).preimage (h.A y))) ≤ e + 0 := by
        refine le_trans ?_ (add_le_add (h.divide l) (h.inside l))
        rw [Frames.List.rank, ← Weight.map_add]; refine Weight.mono _ fun y => ?_
        rw [excess_preimage₄, ← Map.range_mul]
        exact (excess_triangle₄ _ (Bop.val (h.f l y)).range _).trans (add_le_add_left (Lin.Map.excess_image_le_rk_sub ..) _)
      have full := h.narrow.2
      grw [sum_le_sum fun l _ => z l]
      simp [h.card, Frames.List.rank] at x y full ⊢; nlinarith [m.cast_nonneg (α := ℝ)]
  have x := key (Y.act (std n (w + u - e • 1)) (std n (w + u)) h.d) (Y.frame _) (sections Y _ h.A)
  have y := rk_mono (sup_le (acts.image_le (Y.frame _)) (show sections Y _ h.A ≤ _ from inf_le_left))
  have z := mul_nonneg (rk_nonneg (Y.frame (std n (w + u - e • 1)))) h.nonneg
  rw [← h.fam.reads.sections_preimage acts] at x
  rw [Y.rk_frame, volume_eq, Filling.Divisor.deg_std] at x y z
  grw [← this, h.card, ← mul_add]; gcongr; linarith

end Slider

variable (X) in
theorem eventually_slides (s : Scales) (m : ℕ) (k b) {η} (pB : 0 ≤ B) (pθ : 0 < θ) (pη : 0 < η) : ∀ᶠ e in 𝓝 0, ∀ {m' U F}, m' ≤ m → Disjoint Y.sites U →
    Slider X m' U (deg (level s n k)) B θ e F → Slides X s U m k b η F := by
  let v (t : ℝ) (k) := s.scale k * t
  filter_upwards [(isCompact_Icc (a := 0) (b := b)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun e t => ∀ j : Fin (m + 1), Y.unit * (bulk n (v t) +
    3 * ((2 * j + 1) * e) * bulk n (v k + v t - e • 1) + 5 * ((2 * j + 1) * e) * bulk n (v t + (B • 1 + B • 1))) +
    j * (Y.unit * bulk n (v k + v t) - Y.unit * bulk n (v k + v t - e • 1) * (1 - e)) < Y.unit * bulk n (v t) * (1 - e) + η) fun t _ =>
      eventually_all.2 fun _ => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)] with e small m' U F le d h
  rw [show deg (level s n k) = v k from Filling.Divisor.deg_std _] at h
  obtain ⟨h, -, -, -, -, off⟩ := h.exists_off Y.countable d
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := h.α) (β := Fin m) (by simpa [h.card])
  let c := Function.extend j h.c 0
  have cases (i) : c i = 0 ∨ ∃ l, c i = h.c l := (em' (∃ l, j l = i)).imp (Function.extend_apply' _ _ _) fun ⟨l, e⟩ => ⟨l, e ▸ j.injective.extend_apply ..⟩
  refine ⟨c, h.A, fun i => (cases i).elim (· ▸ .zero) fun ⟨l, e⟩ => e ▸ (h.on l).1, h.fam, h.expr, fun t mem => ?_⟩
  suffices key : ∀ D, D = std n (v k + v t) → dist (univ.sup fun l => (Y.act D D fun _ => c l).image (sections Y D h.A)) (Y.act (std n (v t)) D F).range ≤ η from
    key _ (congrArg (std n) (funext fun _ => mul_add ..))
  rintro _ rfl
  have acts {f} (m : f ∈ Y.forms (std n (v k))) (o : ∀ y, (f y).On U) : Y.Acts (std n (v t)) (std n (v k + v t)) f := .of_mem m (off_of_on o d) (by simp)
  have const (l) := Frames.Acts.const (Y := Y.toFrames) (D := std n (v k + v t)) ((h.on l).1.mono d.subset_compl_left)
  have f (l) := acts (h.mem l).1 (h.on l).2
  have lower := Y.gauss.le_rk_act (acts h.integral.mem h.lies)
  grw [← show 1 - e ≤ Y.gauss.rank F from le_of_mul_le_mul_right (by linarith [Y.gauss.length_le pθ.le F, h.unit]) pθ, Y.rk_frame, volume_eq, Filling.Divisor.deg_std] at lower
  swap; exact rk_nonneg _
  have upper : rk (univ.sup fun l => (Y.act _ (std n (v k + v t)) fun _ => h.c l).image (sections Y (std n (v k + v t)) h.A)) ≤ m' * rk (sections Y (std n (v k + v t)) h.A) :=
    (rk_finsetSup_le ..).trans ((sum_le_sum fun _ _ => Lin.Map.rk_image_le ..).trans (by simp [h.card]))
  rw [show (univ.sup fun l => (Y.act _ (std n (v k + v t)) fun _ => c l).image (sections Y (std n (v k + v t)) h.A)) =
    univ.sup fun l => (Y.act _ (std n (v k + v t)) fun _ => h.c l).image (sections Y (std n (v k + v t)) h.A) from
      le_antisymm (Finset.sup_le fun i _ => by obtain e | ⟨l, e⟩ := cases i <;> rw [e]; exacts [by simp [← Pi.zero_def], le_sup_of_le (mem_univ l) le_rfl])
        (Finset.sup_le fun l _ => le_sup_of_le (mem_univ (j l)) (by simp only [c, j.injective.extend_apply, le_rfl])), _root_.dist_comm, dist_of_le]
  · linarith [small t (Set.Ioc_subset_Icc_self mem) ⟨m', by omega⟩, h.hasFewSections_product off pB (v t)]
  rw [Y.gauss.act_congr (acts h.integral.mem h.lies) (.sum fun l _ => (const l).mul (f l)) h.eq, Frames.Acts.act_sum fun l _ => (const l).mul (f l)]
  refine image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ?_
  rw [Lin.Map.sum_apply]
  refine sum_mem fun l m => le_sup (f := fun l => (Y.act _ (std n (v k + v t)) fun _ => h.c l).image (sections Y (std n (v k + v t)) h.A)) m
    (Lin.Map.mem_image.2 ⟨Y.act (std n (v t)) _ (h.f l) x, ?_, by simp [(const l).act_mul (f l)]⟩)
  have r := (Sections.reads_form ⟨⟨_, (f l).mem⟩, (f l).off⟩ .top).1
  have := (image_sections .top r (f l) fun _ => le_rfl).trans (sections_mono r h.fam.reads (excess_eq_zero₂.1 (((r.excess_eq_gauss_mean h.fam.reads).trans_le (h.inside l)).antisymm (exc_nonneg ..))))
  rw [show (sections Y (std n (v t)) fun _ => ⊤) = Y.frame _ by simp [sections, Reads.top.value_eq], (f l).image_frame] at this
  exact this (Lin.Map.mem_image.2 ⟨x, by simp⟩)

end SteinbergForms.Canonical.Folding.Based
