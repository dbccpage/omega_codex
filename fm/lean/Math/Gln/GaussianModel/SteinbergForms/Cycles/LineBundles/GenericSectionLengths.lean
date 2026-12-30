import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StarSequenceAxioms

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {X : Stage G ι}

set_option linter.unusedSectionVars false

variable (X) in
class Rooted : Prop where
  out {w : ι → Width} : (∀ j, (w j).Pos) → ∃ R : X.Root, R.width = w

@[simps] def Leaf.star (t : X.Leaf) : X.Star Unit := ⟨fun _ => t, Subsingleton.pairwise⟩

@[simp] theorem Leaf.pad_star (t : X.Leaf) : t.star.pad = t.toPad := by simp [Star.pad, Pad.prod]

theorem exists_star (X : Stage G ι) (j : α → ι) {w : α → Width} {U : Set Site} (p : ∀ a, 0 ≤ w a) (u : U.Countable) :
    ∃ t : X.Star α, (∀ a, (t.leaf a).factor = j a) ∧ (∀ a, (t.leaf a).width = w a) ∧ Disjoint U t.pad.sites := by
  choose t f e using fun a => X.exists_width (j a) (p a)
  obtain ⟨g, c, d⟩ := exists_copies α Set.countable_empty (Set.countable_iUnion (t · |>.countable)) u (by simp)
  have s (a) : ((t a).move (g a)).sites ⊆ g a '' ⋃ a, (t a).sites := ((t a).sites_move _).trans_subset (Set.image_mono (Set.subset_iUnion_of_subset a le_rfl))
  exact ⟨⟨_, fun a b n => (c.pairwise n).mono (s a) (s b)⟩, f, e, by rw [Pad.sites_prod]; exact Set.disjoint_iUnion₂_right.2 fun a _ => (d a).mono_right (s a)⟩

namespace Star
variable (t : X.Star α) (R : X.Root)

theorem len_le {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {x : Matrix a b (Op X.Big)} (m : ∀ p q, x p q ∈ forms t.pad.ev t.pad.space)
    (f : Matrix c a (Op X.Big)) : R.len x ≤ R.len (f * x) + widthVolume G (R.width + t.width) * (marking₂ x - marking₂ (f * x)) :=
  have ⟨_, d⟩ := R.exists_move t.pad.countable
  by simpa only [R.len_move] using! (t.sees d).len_le_add m f

theorem len_row_le_volumes_width_add {κ : Type} [Fintype κ] {y : κ → Op X.Big} (m : ∀ q, y q ∈ forms t.pad.ev t.pad.space) : R.len (row y) ≤ widthVolume G (R.width + t.width) := by
  have : 0 < widthVolume G (R.width + t.width) := prod_pos fun j _ => G.vol_pos ((R.width_pos j).add (t.width_nonneg j))
  grw [t.len_le R (x := row y) (fun _ => m) (0 : Matrix Unit Unit _), Matrix.zero_mul, show R.len 0 = 0 from R.length.zero, matrixRank_eq_zero_iff _ |>.2 rfl, marking₂, rk_le_one]
  simp

theorem rk_gens (r : ℕ) (s : Finset α) : ∀ᶠ i in X.𝒰, rk (s.inf (t.starSequenceFrame i · |>.gen r)) = r ^ #s * ∏ a ∈ s, (t.starSequenceFrame i a).size :=
  (eventually_all.2 (t.leaf · |>.rk_gen r)).mono fun i h => by
    simpa [h, prod_mul_distrib] using excess_prod₂ t.disjoint (t.leaf · |>.on_gen r i) (K := fun _ => ⊥) (by simp) s

theorem exists_widthVolume_le_len_row : ∃ (κ : Type) (_ : Fintype κ) (y : κ → Op X.Big), (∀ q, y q ∈ t.gen.ops) ∧ widthVolume G (R.width + t.width) ≤ R.len (row y) := by
  obtain ⟨g, d⟩ := R.exists_move t.pad.countable
  obtain ⟨v, h⟩ := (t.exists_rank d).exists
  obtain ⟨κ, _, y, m, s⟩ := t.exists_spans (X.rank v) univ
  have l (i) : univ.inf (t.starSequenceFrame i · |>.gen (X.rank v)) ≤ t.pad.space i := inf_mono_fun fun _ _ => Leaf.gen_le ..
  refine ⟨κ, _, _, m, ((t.sees d).le_len (α := Unit) (r := X.rank v ^ #(univ : Finset α)) (fun _ i => ⟨Class.finsetInf _ fun _ _ => Leaf.const_gen ..,
    Class.finsetInf _ fun a _ => On.mono (Leaf.on_gen ..) (t.subset a), l i⟩) (fun _ => .and ?_ s) (h _ (fun _ => le_rfl) l) (by simp)).trans_eq (R.len_move ..)⟩
  filter_upwards [t.rk_gens (X.rank v) univ] with i e
  grw [e, mul_left_comm, t.le_one univ i]; simp

theorem inf_le_relations_sup_gen {R : X.Root} (d : Disjoint R.sites t.pad.sites) (s : Finset α) (i) : (t.starSequenceRelations R i ⊔ s.sup (t.starSequenceFrame i · |>.gen 1)) ⊓ (t.pad.space i ⊓ (R.tuple i).space) ≤
    t.starSequenceRelations R i ⊔ s.sup fun a => (t.starSequenceFrame i a).gen 1 ⊓ (t.pad.space i ⊓ (R.tuple i).space) := by
  have o (a) := On.mono (t.starSequenceFrame i a).frame.on_space (FrameWithGenericSections.subset _)
  have r (j a) := (t.off d i a).mono_left (Tuple.subset_sites _ j)
  have := sup_inf_inf (Q := Sum.elim (t.starSequenceFrame i · |>.frame.space) ((R.tuple i).frame · |>.space))
    (Z := Sum.elim (fun a => ((R.tuple i).frame (t.leaf a).factor).D (t.starSequenceFrame i a).frame (t.starSequenceFrame i a).cell) (t.starSequenceFrame i · |>.gen 1)) (by
      rintro (a | j) (b | k) n
      exacts [On.indep (o a) (o b) (t.pairwise i (by simpa using n)), On.indep (o a) (Frame.on_space _) (r k a).symm, On.indep (Frame.on_space _) (o b) (r j b),
        On.indep (Frame.on_space _) (Frame.on_space _) ((R.tuple i).disjoint (by simpa using n))]) (by
      rintro (a | a) (b | j)
      · exact (eq_or_ne a b).imp (by rintro rfl; exact Frame.D_le_right ..) fun n =>
          On.indep (Frame.on_D ..) (o b) ((r _ b).union_left ((t.pairwise i n).mono_left (FrameWithGenericSections.subset _)))
      · exact (eq_or_ne (t.leaf a).factor j).imp (by rintro rfl; exact Frame.D_le_left ..) fun n =>
          On.indep (Frame.on_D ..) (Frame.on_space _) (((R.tuple i).disjoint n).union_left ((r j a).symm.mono_left (FrameWithGenericSections.subset _)))
      · exact (eq_or_ne a b).imp (by rintro rfl; exact FrameWithGenericSections.gen_le ..) fun n => On.indep (FrameWithGenericSections.on_gen ..) (o b) (t.pairwise i n)
      exact .inr (On.indep (FrameWithGenericSections.on_gen ..) (Frame.on_space _) (r j a).symm)) (univ.disjSum s) (univ.disjSum univ)
  simp only [sup_disjSum, inf_disjSum, Pad.prod_space, Leaf.space_eq] at this ⊢
  exact this.trans (sup_le_sup_right (sup_mono_fun fun _ _ => inf_le_left) _)

theorem regular {x : α → Op X.Big} (u : ∀ a, (t.leaf a).Gens fun _ : Fin 1 => x a) (s : Finset α) :
    ∃ (κ : Type) (_ : Fintype κ) (y : κ → Op X.Big), (∀ q, ∃ a ∈ s, ∃ z ∈ (∏ b ∈ univ.erase a, (t.leaf b).gen).ops, x a * z = y q) ∧
      widthVolume G (R.width + t.width) - diff (widthVolume G) (fun a => Pi.single (t.leaf a).factor (t.leaf a).width) s (R.width + t.width) ≤ R.len (row y) := by
  wlog d : Disjoint R.sites t.pad.sites generalizing R
  · obtain ⟨g, d⟩ := R.exists_move t.pad.countable
    simpa only [R.len_move] using! this _ d
  obtain ⟨v, h, k⟩ := ((t.exists_rank d).and (eventually_all.2 fun a => (t.sub (· ≠ a)).exists_rank (R := R) (by simp_all))).exists
  generalize X.rank v = r at h k
  choose κ _ z m sp using fun a => t.exists_spans r (univ.erase a)
  choose y e o sy using u
  obtain ⟨f, lim, le⟩ := t.excess_starSequence_le d s
  have off {a b} (m : b ∈ univ.erase a) := t.disjoint (ne_of_mem_erase m).symm
  let C (a i) := (univ.erase a).inf (t.starSequenceFrame i · |>.gen r)
  have ec (a i) : univ.inf ((t.sub (· ≠ a)).starSequenceFrame i · |>.gen r) = C a i := eq_of_forall_le_iff (by simp [C, starSequenceFrame])
  have lc (a i) : C a i ≤ (t.sub (· ≠ a)).pad.space i := ec a i ▸ inf_mono_fun fun _ _ => Leaf.gen_le ..
  have cc (a i) : (X.vars i).const (C a i) := Class.finsetInf _ fun _ _ => Leaf.const_gen ..
  have oc (a i) : On (t.leaf a).sitesᶜ (C a i) := Class.finsetInf _ fun _ m => On.compl (Leaf.on_gen ..) (off m)
  have sp' (a i) : t.pad.space i = (t.leaf a).space i ⊓ (t.sub (· ≠ a)).pad.space i := eq_of_forall_le_iff (by simp; grind)
  have n (a i) : t.pad.n i = (t.leaf a).n i * (t.sub (· ≠ a)).pad.n i := Fintype.prod_eq_mul_prod_subtype_ne ..
  replace lim := ((h t.pad.space (fun i => inf_mono_fun fun _ _ => Leaf.gen_le ..) fun _ => le_rfl).sub lim).sub (tendsto_finsetSum s fun a _ =>
    (k a _ (fun i => (ec a i).trans_le (lc a i)) fun _ => le_rfl).sub (k a _ (fun i => (ec a i).le) (lc a)))
  simp only [sub_self, sum_const_zero, sub_zero, ← sub_mul] at lim
  refine ⟨Σ a : s, Fin 1 × κ a, inferInstance, fun q => limOp X.𝒰 (y q.1 q.2.1 * z q.1 q.2.2), fun q => ⟨_, q.1.2, _, m _ q.2.2, by simp [e]⟩,
    (t.sees d).le_len (α := s) (B := fun a i => (t.starSequenceFrame i a).gen 1 ⊓ C a i) (r := r ^ (Fintype.card α - 1)) (fun a i =>
      ⟨Class.inf _ (Leaf.const_gen ..) (cc a i), Class.inf _ (On.mono (Leaf.on_gen ..) (t.subset a))
        (Class.finsetInf _ fun a _ => On.mono (Leaf.on_gen ..) (t.subset a)), sp' a i ▸ inf_le_inf (Leaf.gen_le ..) (lc a i)⟩) (fun a => ?_) lim ?_⟩
  · filter_upwards [t.rk_gens r (univ.erase a), (t.leaf a).rk_gen 1, sy a, sp a] with i p q h k
    refine ⟨?_, ?_⟩
    · grw [(On.indep_compl (Leaf.on_gen ..) (oc a i)).rk_inf, p, q, Nat.cast_one, one_mul, mul_left_comm (FrameWithGenericSections.size _),
        mul_prod_erase univ (t.starSequenceFrame i · |>.size) (mem_univ _), mul_left_comm, t.le_one univ i]; simp
    rw [Pad.prod_ev, ← mul_prod_erase _ _ (mem_univ a.1)]
    exact (h.mul k (X.vars i).rich (fun q => (o a q i).2) (cc a i) (On.mono (oc a i) (by simpa using Pad.subset ..))).mono
      (Set.range_subset_iff.2 fun q => ⟨⟨a, q⟩, rfl⟩)
  filter_upwards [le, eventually_all.2 (t.leaf · |>.rk_gen 1)] with i le q
  set B := (univ.sup fun a : s => (t.starSequenceFrame i a).gen 1 ⊓ C a i) ⊓ (R.tuple i).space
  have err (a) (m : a ∈ s) : t.pad.n i * exc ((t.starSequenceFrame i a).gen 1 ⊓ (t.pad.space i ⊓ (R.tuple i).space)) (B ⊔ t.starSequenceRelations R i) ≤
      (t.sub (· ≠ a)).pad.n i * exc ((t.sub (· ≠ a)).pad.space i ⊓ (R.tuple i).space) ((t.sub (· ≠ a)).starSequenceRelations R i) -
        (t.sub (· ≠ a)).pad.n i * exc (C a i ⊓ (R.tuple i).space) ((t.sub (· ≠ a)).starSequenceRelations R i) := by
    have j := (d.mono (R.subset i) (t.subset a)).symm
    have o₁ := On.compl (Tuple.on_space _) j; have o₂ := oc a i; have o₃ := (t.leaf a).on_gen 1 i
    have o₄ : On (t.leaf a).sitesᶜ ((t.sub (· ≠ a)).pad.space i) := Class.finsetInf _ fun b _ => On.compl (Pad.on_space ..) (t.disjoint b.2.symm)
    have o₅ : On (t.leaf a).sitesᶜ ((t.sub (· ≠ a)).starSequenceRelations R i) := Class.finsetSup _ fun b _ =>
      On.compl (Frame.on_D ..) ((j.mono_right (Tuple.subset_sites ..)).union_right ((t.disjoint b.2.symm).mono_right (Leaf.frame_subset ..)))
    have l : (t.starSequenceFrame i a).gen 1 ⊓ (C a i ⊓ (R.tuple i).space ⊔ (t.sub (· ≠ a)).starSequenceRelations R i) ≤ B ⊔ t.starSequenceRelations R i := by
      rw [Indep.inf_sup (On.indep_compl o₃ (by in_class)) (On.indep_compl o₃ o₅), ← inf_assoc]
      exact sup_le_sup (inf_le_inf_right _ (le_sup_of_le (mem_univ ⟨a, m⟩) le_rfl))
        (inf_le_of_right_le (Finset.sup_le fun b _ => le_sup_of_le (mem_univ b.1) le_rfl))
    grw [← l, sp' a, inf_le_right (a := (t.leaf a).space i), excess_inf_left₄ o₃ (by in_class) (by in_class), q, n a, Nat.cast_mul, Nat.cast_one, one_mul,
      mul_mul_mul_comm, mul_le_of_le_one_left (by simp [mul_nonneg, -Pad.prod_n]) ((t.leaf a).le_one i), Jets.excess_sup_eq_sub₄, sup_eq_left.2 (inf_le_inf_right _ (lc a i)), mul_sub]
  grw [← sum_le_sum err, ← le, ← mul_sum, ← mul_sub, ← mul_sub, ← Stars.excess_inf_eq_sub₄ le_sup_left, inf_comm, t.inf_le_relations_sup_gen d, sup_comm, Jets.excess_sup_self₈,
    excess_triangle₄ (s.sup _) (B ⊔ t.starSequenceRelations R i), excess_finsetSup_le₂, Jets.excess_sup_self₈, add_sub_cancel_left]

end Star

theorem tendsto_ratio (a b : Width) (c : ℝ) : Tendsto (fun k : ℝ => (G.vol (a + fun _ => k) - c) / G.vol (b + fun _ => k)) atTop (𝓝 1) := by
  have : ContinuousAt (fun x : ℝ => (G.vol (x • a + 1) - x ^ (2 * G.m) * c) / G.vol (x • b + 1)) 0 := by fun_prop (disch := simp)
  refine (by simpa [G.m_pos.ne'] using this.tendsto.comp tendsto_inv_atTop_zero : Tendsto (_ ∘ fun k : ℝ => k⁻¹) atTop (𝓝 (1 : ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k p
  have e (a : Width) : k⁻¹ • a + 1 = k⁻¹ • (a + fun _ => k) := by ext; simp [p.ne', mul_add]
  simp only [Function.comp, e, G.vol_smul, ← mul_sub]; exact mul_div_mul_left _ _ (by positivity)

theorem Leaf.Gens.norm_eq [X.Rooted] {t : X.Leaf} {x} (u : t.Gens fun _ : Fin 1 => x) : ‖x‖ = 1 := by
  refine le_antisymm (rk_le_one _) (le_of_tendsto (tendsto_ratio (G := G) 0 t.width 0) ?_)
  filter_upwards [eventually_gt_atTop 0] with k p
  replace p := Width.pos_const.2 p
  obtain ⟨R, w⟩ := Rooted.out (X := X) fun _ => p
  obtain ⟨κ, _, y, m, l⟩ := t.star.regular R (fun _ => u) {()}
  obtain rfl : (fun _ => x) = y := funext (by simpa using m)
  replace l := l.trans ((le_of_eq_of_le (congrArg R.len (by ext1; simp [Matrix.mul_apply])) (R.length.mul_le (row fun _ : Unit => x) (g := row fun _ : κ => 1)
    fun _ _ => op_one)).trans (t.star.len_le R (by simpa using (u.mem 0).1) (0 : Matrix Unit Unit _)))
  rw [← insert_empty, diff_insert _ _ (notMem_empty _), zero_mul, show R.len 0 = 0 from R.length.zero] at l
  have e : ∏ j ∈ {t.factor}ᶜ, G.vol ((fun _ => k) + (Pi.single t.factor t.width : ι → _) j) = ∏ j ∈ {t.factor}ᶜ, G.vol fun _ => k :=
    prod_congr rfl (by simp +contextual)
  simp [Star.width, w, widthVolume, Fintype.prod_eq_mul_prod_compl t.factor, e, -DimGroup.vol_const, -prod_const, ← Op.rk_range, rk_bot] at l
  rw [div_le_iff₀ (G.vol_pos (add_comm t.width _ ▸ p.add t.width_nonneg)), zero_add, add_comm]
  exact le_of_mul_le_mul_right (by rw [← Op.rk_range]; linarith) (prod_pos (s := {t.factor}ᶜ) fun _ _ => G.vol_pos p)

end SteinbergForms.Twigs.Stage
