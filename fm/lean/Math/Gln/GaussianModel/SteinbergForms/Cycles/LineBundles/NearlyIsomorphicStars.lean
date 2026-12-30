import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.InverseByJointKernel

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)
open scoped Pointwise

variable {G : DimGroup} {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {X : Stage G ι} {R : X.Root} {j : ι}
  {ε c : ℝ} {v : ℕ} {B B' : X.Seq Unit} {P Q : X.Pad} {U : Set Site} {t : X.Star α} {ν : X.Star β}

set_option linter.unusedSectionVars false

theorem _root_.SteinbergForms.Twigs.exists_sets {l : Filter ℕ} {f : Filter γ} {p : ℕ → γ → Prop} (h : ∀ᶠ i in l, ∀ᶠ a in f, p i a) :
    ∃ Z : ℕ → Set γ, (∀ i, Z i ∈ f) ∧ ∀ᶠ i in l, ∀ a ∈ Z i, p i a :=
  ⟨fun i => {a | (∀ᶠ a in f, p i a) → p i a}, fun _ => eventually_imp_distrib_left.2 id, h.mono fun _ h _ m => m h⟩

theorem Leaf.tendsto_kernel [X.Rooted] (t : X.Leaf) : Tendsto (fun i => t.n i * rk ((t.twig i).gen 2 ⊓ t.ker i)) X.𝒰 (𝓝 1) := by
  obtain ⟨x, g⟩ := t.exists_gens 1
  obtain ⟨ξ, h, l⟩ := Pad.exists_gives (x := row fun _ : Unit => x 0) (fun _ _ => g.mem_forms 0) Set.countable_empty (by simp) (by simp) (t.on_gen 1) (t.gen_le 1)
  have k := h.tendsto_quotRank_range_matrixRank
  rw [matrixRank_unit_eq_norm, show ‖row _ () ()‖ = 1 from Gens.norm_eq (t := t) (x := x 0) (by convert g)] at k
  replace k := tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun i => t.n i * exc ((t.twig i).gen 2) (t.ker i)) k t.tendsto
    (fun i => by dsimp only; grw [l, excess_pow₄, FrameWithGenericSections.gen_one_le]; simp) fun i => by dsimp only; grw [t.gen_le]
  rw [show (1 : ℝ) = 2 * 1 - 1 by norm_num]
  exact ((t.tendsto_size.const_mul 2).sub k).congr' ((t.rk_gen 2).mono fun i e => by simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, e]; ring)

namespace Star

variable (ν P B) in
structure Inside : Prop where
  const (i : ℕ) : (X.vars i).const (B i)
  on (i : ℕ) : On (ν.pad.sites ∪ P.sites) (B i)
  le (i : ℕ) : B i ≤ ν.core i ⊓ P.space i
  tendsto (a : β) : Tendsto (fun i => ν.pad.n i * (P.n i * exc (B i) ((ν.leaf a).ker i ⊔ P.ker i))) X.𝒰 (𝓝 0)

namespace Inside
variable (h : Inside B P ν)
include h

theorem mul (d : Disjoint P.sites Q.sites) (o : Disjoint ν.pad.sites Q.sites) : Inside (fun i => B i ⊓ Q.space i) (P.mul Q d) ν :=
  ⟨fun i => Class.inf _ (h.const i) (Q.const i), fun i => by rw [Pad.sites_mul]; sites [h.on i, Q.on_space i], fun i => by grw [h.le, inf_assoc]; rfl, fun a =>
    (zero_mul (1 : ℝ) ▸ (h.tendsto a).mul Q.tendsto).congr fun i => by
      rw [Pad.mul_ker, ← sup_assoc, excess_inf_sup_of_on_compl₂ (h.on i) (Class.sup _ (On.inl (On.mono (Pad.on_ker ..) (ν.subset a))) (On.inr (P.on_ker i)))
        (On.compl (Q.on_space i) (o.union_left d)) (On.compl (Q.on_ker i) (o.union_left d)), Pad.mul_n, Nat.cast_mul]; ring⟩

theorem sup (k : Inside B' P ν) : Inside (fun i => B i ⊔ B' i) P ν :=
  ⟨fun i => Class.sup _ (h.const i) (k.const i), fun i => Class.sup _ (h.on i) (k.on i), fun i => sup_le (h.le i) (k.le i), fun a =>
    squeeze_zero (fun _ => by simp [mul_nonneg, -Pad.prod_n]) (fun _ => by grw [excess_sup_le₂, mul_add, mul_add]) (add_zero (0 : ℝ) ▸ (h.tendsto a).add (k.tendsto a))⟩

end Inside

variable (h : t.Over j) (k : ν.Over j) (d : Disjoint ν.pad.sites t.pad.sites) (o : Disjoint R.sites (ν.pad.sites ∪ t.pad.sites))

include h k d o in
theorem Inside.eventually_excess_div_unit_le (b : Inside B t.pad ν) (s : t.Suits R j v ν 0) (l : G.vol (R.width j + t.total - ν.total) + (v : ℝ)⁻¹ < c) :
    ∀ᶠ i in X.𝒰, ν.pad.n i * (t.pad.n i * exc (B i ⊓ (R.frame j i).space) (t.tied R j i) / (R.frame j i).unit) ≤ c := by
  have small (a) : Tendsto (fun i => ν.pad.n i * (t.pad.n i * exc (B i ⊓ (R.frame j i).space) ((ν.leaf a).star.tied R j i ⊔ t.tied R j i) / (R.frame j i).unit))
      X.𝒰 (𝓝 0) := by
    refine tendsto_zero (fun i => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (exc_nonneg ..)) (Frame.unit_pos _).le))
      fun δ p => ?_
    obtain ⟨V, z, l⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (G.vol (R.width j + ((ν.leaf a).star.sum t (t.apart ν d a)).total)))).exists
    obtain ⟨ε, p, e⟩ := exists_pos_mul_lt p (V * (1 + 2 ^ #(univ.erase a)))
    filter_upwards [(Over.sum (t := (ν.leaf a).star) (fun _ => k a) h _).thin_le (off_sum d o a) l p, ν.mul_rk_le (univ.erase a),
      (b.tendsto a).eventually_le_const p] with i x n m
    obtain ⟨ψ, x⟩ := x.exists
    replace x := x ((univ.erase a).inf (ν.starSequenceFrame i · |>.gen 2)) _ (Class.finsetInf _ fun _ _ => Leaf.const_gen ..)
      (Class.inf _ (b.const i) ((X.vars i).const_space (R.mem i j))) (Class.finsetInf _ fun c m => by
        rw [sites_sum, Leaf.pad_star]; sites [(ν.leaf c).on_gen 2 i, ν.subset c, ν.disjoint (ne_of_mem_erase m)]) (by
        grw [b.le, pad_sum, Pad.mul_space, Leaf.pad_star, core, ← insert_erase (mem_univ a), inf_insert, (ν.leaf a).gen_le, insert_erase (mem_univ a)]; order)
    have r := o.symm.mono_right ((Tuple.subset_sites _ j).trans (R.subset i))
    have := (R.frame j i).unit_pos; have := ψ.area_nonneg; have := exc_nonneg (B i) ((ν.leaf a).ker i ⊔ t.pad.ker i)
    rw [tied_sum, pad_sum, Pad.mul_ker, Pad.mul_n, Leaf.pad_star, excess_inf_sup_of_on_compl₂ (b.on i) (Class.sup _ (On.inl (On.mono (Pad.on_ker ..) (ν.subset a)))
      (On.inr (t.pad.on_ker i))) (On.compl (Frame.on_space _) r) (On.compl (Frame.on_K ..) r)] at x
    grw [Frame.excess_space_le₂, ← mul_assoc, mul_div_assoc _ (_ * ψ.area), div_self_le_one] at x
    replace x := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg ((Pad.prod _ ν.disjoint (univ.erase a)).n i))
    rw [show ν.pad.n i = (ν.leaf a).n i * (Pad.prod _ ν.disjoint (univ.erase a)).n i from (mul_prod_erase _ _ (mem_univ a)).symm, Nat.cast_mul] at m ⊢
    rw [Nat.cast_mul] at x
    linear_combination x + V * m + V * ε * n + e
  obtain ⟨c', l, e⟩ := exists_between l
  filter_upwards [t.eventually_excess_kernel_le ν s d o l, ((tendsto_finsetSum univ fun a _ => small a).add_const c').eventually_le_const (u := c) (by simpa)] with i l e
  have := (R.frame j i).unit_pos
  grw [← e, ← l, excess_triangle₄ _ (t.kern ν R j i), mul_add, add_div, mul_add, ← mul_sum, ← sum_div, ← mul_sum, ← Jets.excess_finsetInf_le_sum₈]
  rw [kern, ← inf_assoc, inf_comm _ (univ.inf _), excess_inf_eq_of_le₂ (by grw [b.le]; order)]

include h k d o in
theorem exists_cells {w : Width} (p : 0 ≤ w) (s : t.Suits R j v ν w)
    (l : c < (G.vol (R.width j + (t.total + w) - ν.total) - (v : ℝ)⁻¹) / G.vol (R.width j + (t.total + w))) :
    ∃ Z : ℕ → Set (Cell G), (∀ i, Z i ∈ G.thin) ∧ ∀ (q : X.Leaf) (d : Disjoint q.sites t.pad.sites), q.factor = j →
      (∀ i, (q.twig i).frame = R.frame j i ∧ (q.twig i).cell ∈ Z i) →
        ∃ B, Inside B (q.mul t.pad d) ν ∧ ∀ᶠ i in X.𝒰, c ≤ ν.pad.n i * ((q.mul t.pad d).n i * exc (B i) ((q.mul t.pad d).ker i)) := by
  obtain ⟨c', e, l⟩ := exists_between l
  choose ε z n using fun i : ℕ => exists_pos_mul_lt (Nat.one_div_pos_of_nat (n := i)) (ν.pad.n i * t.pad.n i : ℝ)
  obtain ⟨Z, m, x⟩ := exists_sets (thin_kern h k d o p s l)
  refine ⟨_, fun i => inter_mem (m i) (eventually_all.2 fun a => (Over.sum (t := (ν.leaf a).star) (fun _ => k a) h _).thin_tied (off_sum d o a) i (z i)),
    fun q d' f y => ?_⟩
  classical
  let B (i) := if (X.vars i).const (t.kern ν R j i) then t.kern ν R j i else ⊥
  have le (i) : B i ≤ t.kern ν R j i := by dsimp only [B]; split <;> simp
  have ker (i) : (q.mul t.pad d').ker i = t.pad.ker i ⊔ (R.frame j i).K ((X.vars i).var j).pt (q.twig i).cell := by rw [Pad.mul_ker, q.ker_eq, f, (y i).1, sup_comm]
  refine ⟨B, ⟨fun i => by dsimp only [B]; split; exacts [‹_›, Class.bot _], fun i => ?_, fun i => by grw [le, kern, Pad.mul_space, q.space_eq, (y i).1]; order,
    fun a => squeeze_zero (fun _ => by simp [mul_nonneg, -Pad.prod_n, -Pad.mul_n]) (fun i => ?_) X.tendsto_inv⟩, ?_⟩
  · dsimp only [B]; split
    exacts [by rw [Pad.sites_mul]; sites [t.on_kern (R := R) (j := j) ν i, (y i).1 ▸ q.frame_subset i], Class.bot _]
  · have x := (y i).2.2 a
    rw [tied_sum, pad_sum, Pad.mul_ker, Leaf.pad_star, sup_assoc] at x
    have := z i
    grw [le, ker, show t.kern ν R j i ≤ (R.frame j i).space ⊓ _ from inf_le_inf inf_le_left (inf_le_of_right_le (inf_le (mem_univ a))), x, ← n,
      ← mul_one (_ * ε i), ← q.le_one i, FrameWithGenericSections.size, (y i).1, Pad.mul_n, Nat.cast_mul]
    exact le_of_eq (by ring)
  filter_upwards [x, const_kern h k d o, (q.tendsto_size.const_mul c').eventually_const_le (u := c) (by simpa)] with i x a e
  have := q.size_pos i; have := (R.frame j i).unit_pos; have := Cell.area_pos.2 (q.ne_zero i)
  grw [e, x _ (y i).2.1, ker, show B i = _ from ite_eq_left a, FrameWithGenericSections.size, (y i).1, Pad.mul_n, Nat.cast_mul]
  exact le_of_eq (by field_simp)

variable [X.Rooted]

theorem exists_pad (ν : X.Star β) (u : U.Countable) (d : Disjoint U ν.pad.sites) : ∃ P : X.Pad, P.space = ν.core ∧ P.n = ν.pad.n ∧ ν.pad.sites ⊆ P.sites ∧
    Disjoint U P.sites ∧ ∀ {Q B} {c c' : ℝ}, Inside B Q ν → Q.sites ⊆ U → c < c' → (∀ᶠ i in X.𝒰, c' ≤ ν.pad.n i * (Q.n i * exc (B i) (Q.ker i))) →
      ∀ᶠ i in X.𝒰, c ≤ (P.n i * Q.n i : ℕ) * exc (B i) (P.ker i ⊔ Q.ker i) := by
  let N (i) := ν.core i ⊓ univ.inf (ν.leaf · |>.ker i)
  have ok (a i) := On.mono ((ν.leaf a).on_ker i) (ν.subset a)
  have on (i) : On Uᶜ (N i) := On.compl (Class.inf _ (ν.on_core i) (Class.finsetInf _ fun a _ => ok a i)) d
  have lim : Tendsto (fun i => ν.pad.n i * rk (N i)) X.𝒰 (𝓝 1) := by
    have e (i) := excess_prod₂ ν.disjoint (fun a => Class.inf _ ((ν.leaf a).on_gen 2 i) (Pad.on_ker _ i)) (K := fun _ => ⊥) (by simp) univ
    simp only [sup_bot, excess_bot₂, ← Pi.inf_def, inf_inf] at e
    simpa [N, core, e, prod_mul_distrib] using tendsto_finsetProd univ fun a _ => (ν.leaf a).tendsto_kernel
  have size (i) : exc (ν.pad.space i) (ν.pad.ker i) = ∏ a, (ν.starSequenceFrame i a).size :=
    (excess_prod₂ ν.disjoint (fun _ => Pad.on_space ..) (fun _ => Pad.on_ker ..) _).trans (by simp only [Leaf.exc_space_ker_eq_size])
  choose C cc oc _ r e using fun i => exists_general_off (A := N i) (t := 1 - exc (ν.pad.space i) (ν.pad.ker i)) (X.vars i).rich u
    ((X.vars i).le_old (Class.inf _ ((X.vars i).const_le (ν.const_core i)) (Class.finsetInf _ fun _ _ => Pad.field ..))) (Class.top _) (on i) (Class.top _)
    (sub_nonneg.2 ((excess_le_rk₂ ..).trans (rk_le_one _))) (by simp)
  have le (i) : exc (ν.core i) (C i) ≤ exc (ν.pad.space i) (ν.pad.ker i) := by grw [le_top (a := ν.core i), excess_of_ge₂ le_top, r]; simp
  have lim' : Tendsto (fun i => ν.pad.n i * exc (N i) (C i)) X.𝒰 (𝓝 1) := (min_self (1 : ℝ) ▸ lim.min ν.pad.tendsto).congr fun i => by
    rw [← mul_min_of_nonneg _ _ (Nat.cast_nonneg _), excess_swap₂ (C i), e, r, excess_of_ge₂ le_top]; congr 1; simp only [rk_top, Nat.card_unique]; grind
  choose E c s j using fun i => show ∃ E, IsChart (X.vars i).field E (ν.core i) (C i) (ν.pad.n i) ∧ ν.pad.sites ⊆ E.sites ∧ Disjoint U E.sites from
    have ⟨W, l, w, o⟩ := On.exists_countable (oc i)
    (exists_isChart (X.vars i).rich_field ((X.vars i).const_le (ν.const_core i)) ((X.vars i).const_le (cc i)) u (ν.pad.countable.union w) (by sites)
      (On.inl (ν.on_core i)) (On.inr o) (by grw [le, size, ν.le_one])).imp fun _ h => ⟨h.1, Set.subset_union_left.trans h.2.1, h.2.2⟩
  refine ⟨⟨E, _, C, _, c, ν.const_core, fun i => (X.vars i).const_le (cc i), tendsto_of_tendsto_of_tendsto_of_le_of_le lim' ν.pad.tendsto
    (fun i => by dsimp only [N]; grw [inf_le_left]) fun i => by dsimp only; grw [le]⟩, rfl, rfl, Set.subset_iUnion_of_subset 0 (s 0), Set.disjoint_iUnion_right.2 j,
    fun {Q B c c'} b q l h => ?_⟩
  filter_upwards [h, ((tendsto_finsetSum univ fun a _ => b.tendsto a).add ((lim.sub lim').mul Q.tendsto)).eventually_le_const (u := c' - c) (by simpa)] with i h k
  have z := On.mono (Q.on_ker i) q
  have i' {A : (X.E i).Sub Unit} (o : On Uᶜ A) := (On.indep_compl z o).symm
  have split {A A' : (X.E i).Sub Unit} (o : On Uᶜ A) (o' : On Uᶜ A') : exc (B i) (A ⊓ A' ⊔ Q.ker i) ≤ exc (B i) (A ⊔ Q.ker i) + exc (B i) (A' ⊔ Q.ker i) := by
    grw [← pow_unit (Q.ker i), inf_sup_pow (i' o) (i' o'), excess_inf_le₂]
  have all (s : Finset β) : exc (B i) (s.inf (ν.leaf · |>.ker i) ⊔ Q.ker i) ≤ ∑ a ∈ s, exc (B i) ((ν.leaf a).ker i ⊔ Q.ker i) := by
    induction s using Finset.cons_induction with
    | empty => simp [exc]
    | cons a s n h => grw [inf_cons, sum_cons, split (On.compl (ok a i) d) (Class.finsetInf _ fun a _ => On.compl (ok a i) d), h]
  have x := excess_sup_pow_le_add_mul (Class.inf _ (on i) (oc i)) (Class.bot _) (On.mono (Q.on_space i) q) z (Y := B i) (by grw [b.le]; simp)
  rw [pow_unit, bot_sup_eq, excess_bot₂] at x
  grw [split (on i) (oc i), split (On.compl (ν.on_core i) d) (Class.finsetInf _ fun a _ => On.compl (ok a i) d), all,
    excess_eq_zero₂.2 (le_sup_of_le_left ((b.le i).trans inf_le_left))] at x
  grw [x] at h
  rw [← mul_sum, ← mul_sum, excess_eq_rank_sub_rank_inf₂ (N i)] at k
  rw [Nat.cast_mul]; linarith

end Star
end SteinbergForms.Twigs.Stage
