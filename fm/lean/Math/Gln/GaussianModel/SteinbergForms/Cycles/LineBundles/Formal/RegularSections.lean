import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.FiniteGeneration

noncomputable section
namespace SteinbergForms.Twigs.Base
open GaussianFoundations GaussianFoundations.Galois Maass Finset Filter Topology Line
open GaussianFoundations.Laurent (Op)
open scoped Matrix Pointwise

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {G : DimGroup} {ι a b : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] [DecidableEq b]
  {B : Base K G ι}

set_option linter.unusedSectionVars false

theorem length_iso {L E : b → B.Line} {f g : Matrix a b (Op K)} {u : b → (Op K)ˣ} {v : (Op K)ˣ} (i : ∀ j, (E j).Iso (L j) (u j)) (e : ∀ p j, f p j * u j = v * g p j) :
    length L f = length E g := by
  classical
  have le {L E : b → B.Line} {f g : Matrix a b (Op K)} {u : b → Op K} (v) (m : ∀ j, u j ∈ (E j).Hom (L j)) (e : ∀ p j, g p j = v * (f p j * u j)) :
      length E g ≤ length L f := le_of_eq_of_le (congrArg _ (by ext1; simp [e]))
    ((length_left (.diagonal fun _ => v)).trans (length_right (h := .diagonal u) fun i j => by by_cases e : i = j <;> simp [e, m]))
  exact (le v (i · |>.2) (by simp [← mul_assoc, ← e])).antisymm (le v⁻¹.1 (i · |>.1) (by simp [e]))

theorem exists_regular_stars {P : b → Gen K} {w : b → ι → Width} (p : ∀ i, IsStar B.twigs (P i) (w i)) (d : Pairwise fun i j => Disjoint (P i).sites (P j).sites) :
    ∃ x : b → Op K, (∀ i, x i ∈ (P i).ops ∧ IsUnit (x i)) ∧ ∀ (s : Finset b) {Q v}, IsStar B.twigs Q v → (∀ i, Disjoint (P i).sites Q.sites) → ∀ n,
      (B.len n).size (ones (⋃ i ∈ s, x i • (Q * ∏ j ∈ s.erase i, P j).ops)) =
        widthVolume G (root n + (v + ∑ i ∈ s, w i)) - diff (widthVolume G) w s (root n + (v + ∑ i ∈ s, w i)) := by
  classical
  choose α _ t f e we using p
  have (i : b) (s : Finset (α i)) : ∃ x, (∏ a ∈ s, (f i).point a).ops = {x} ∧ IsUnit x := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s n h =>
      obtain ⟨x, e, u⟩ := h
      rw [prod_insert n, Gen.ops_mul (by simpa [Gen.sites_prod] using fun _ m => (f i).disjoint (ne_of_mem_of_not_mem m n).symm), e]
      simpa using (isUnit_of_norm (B.twig ((f i).mem a)).2.2.ge).mul u
  choose x ex unit using (this · univ)
  refine ⟨x, fun i => ⟨e i ▸ (f i).mono_anti (e := univ) (u := univ) (empty_subset _) (by simp [Family.mono, ex]), unit i⟩, ?_⟩
  rintro s _ _ ⟨β, _, r, g, rfl, rfl⟩ off n
  have sub (i a) : (t i a).gen.sites ⊆ (P i).sites := by rw [← e, Gen.sites_prod]; exact Set.subset_iUnion₂_of_subset a (mem_univ a) le_rfl
  have h := g.sum (t := fun a : Σ i, α i => t a.1 a.2) ⟨fun _ => (f _).mem _, fun ⟨i, a⟩ ⟨j, c⟩ k => by
    obtain rfl | n := eq_or_ne i j; exacts [(f i).disjoint (by simpa using k), (d n).mono (sub ..) (sub ..)]⟩
    (by rw [Gen.sites_prod _ fun a : Σ i, α i => _]; exact Set.disjoint_iUnion₂_right.2 fun a _ => (off a.1).symm.mono_right (sub ..))
  refine (congrArg _ (congrArg _ (Set.iUnion₂_congr fun i m => ?_))).trans ((h.size_ideal n s (fun i => disjSum ∅ (.sigma {i} fun _ => univ))
    (univ.disjSum (s.sigma fun _ => univ)) (by simp +contextual [subset_iff]) (by simp +contextual)).trans (by simp [sum_sigma, we]))
  rw [Family.mono, prod_disjSum, prod_sigma, ← mul_prod_erase _ _ m, mul_left_comm,
    prod_congr rfl (g := P) (s₁ := s.erase i) (f := fun j => ∏ a, ite _ _ _) (by simp +contextual [e])]
  simp only [inl_mem_disjSum, inr_mem_disjSum, mem_sigma, mem_singleton, mem_univ, and_self, notMem_empty, ↓reduceIte]
  refine Set.singleton_mul.symm.trans (ex i ▸ (Gen.ops_mul ?_).symm)
  rw [show (∏ a, (f i).point a).sites = (P i).sites by simp [← e, Gen.sites_prod]]
  exact (off i).union_right (by simpa [Gen.sites_prod] using fun j n _ => d (Ne.symm n))

theorem exists_sequence (L : b → B.Line) (ok : (∏ i, L i).ok) (p : ∀ i, 0 ≤ (L i).width) : ∃ (U : b → Set Site) (x : b → Op K),
    (∀ i, (U i).Countable ∧ (L i).sites ⊆ U i ∧ On (U i) (x i).graph ∧ x i ∈ Line.Hom 1 (L i) ∧ IsUnit (x i)) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ (s : Finset b) (E : B.Line), E.ok → 0 ≤ E.width → (∀ i ∈ s, Disjoint (U i) E.sites) →
        vol G (E.width + ∑ i ∈ s, (L i).width) - length (fun i : s => E * ∏ j ∈ s.erase i, L j) (row (x ·)) =
          ∑ t ∈ s.powerset, (-1) ^ #(s \ t) * vol G (E.width + ∑ i ∈ t, (L i).width) := by
  have part (s : Finset b) := (prod_mul_prod_compl s L ▸ ok :).1
  obtain ⟨Z, z, dz⟩ := exists_spares (L · |>.countable) (fun i j n => (prod_pair (f := L) n ▸ part {i, j} :).2.2) Set.countable_empty (by simp)
  have (i : b) : ∃ P u, IsStar B.twigs P (L i).width ∧ P.sites ⊆ Z i ∧ (B.line P (L i).width).Iso (L i) u ∧ On (Z i) u.1.graph := by
    obtain ⟨P, u, x, -, j, -⟩ := Line.exists_star (L := L i) (by simpa using part {i}) (p i) Set.countable_empty (by simp)
    obtain ⟨W, c, o⟩ := exists_on u.1.graph
    obtain ⟨g, e, l⟩ := exists_perm_into (L i).countable (P.countable.union c) (z i).2.1
    rw [Set.union_eq_right.2 (z i).1, Set.image_union, Set.union_subset_iff] at l
    replace j := j.imp (Line.smul_mem g) (Line.smul_mem g)
    rw [Line.smul_eq e, show g • B.line P _ = B.line (g • P) (L i).width from Line.ext smul_pair rfl (propext (iff_of_true x.pos (x.smul g).pos))] at j
    exact ⟨_, moveUnit g u, x.smul g, l.1, j, by simpa using On.mono (On.image o g) l.2⟩
  choose P u star sub iso on using this
  obtain ⟨x, hx, size⟩ := exists_regular_stars star fun i j n => (dz n).mono (sub i) (sub j)
  refine ⟨Z, fun i => u i * x i, fun i => ⟨(z i).2.2.1, (z i).1, op_mul (on i) (On.mono ((P i).on (hx i).1) (sub i)),
    comp_mem (iso i).1 ((hom_line (star i).pos).ge (subset_cl (hx i).1)), (u i).isUnit.mul (hx i).2⟩, dz, fun s E e w off => ?_⟩
  obtain ⟨Q, q, dq⟩ := B.exists_star w (Set.countable_iUnion (z · |>.2.2.1))
  rw [Set.disjoint_iUnion_left] at dq
  obtain ⟨v, iv, ov⟩ := Line.exists_iso (L := B.line Q _) q.pos e rfl (s.countable_toSet.biUnion fun i _ => (z i).2.2.1) (by simp +contextual [dq, off])
  let W (t : Finset b) := t.noncommProd u (fun i _ j _ n => Units.ext (commute (on i) (On.compl (on j) (dz n)))) * v
  have step {i t} (n : i ∉ t) : W (insert i t) = u i * W t := (congrArg (· * v) (noncommProd_insert_of_notMem _ _ _ _ n)).trans (mul_assoc ..)
  have all (t) (l : t ⊆ s) : IsStar B.twigs (Q * ∏ j ∈ t, P j) (E.width + ∑ j ∈ t, (L j).width) ∧
      (B.line (Q * ∏ j ∈ t, P j) (E.width + ∑ j ∈ t, (L j).width)).Iso (E * ∏ j ∈ t, L j) (W t) ∧
      ∀ i ∈ s, i ∉ t → On (Z i)ᶜ (W t).1.graph ∧ Disjoint (Z i) ((Q * ∏ j ∈ t, P j).sites ∪ (E * ∏ j ∈ t, L j).sites) := by
    induction t using Finset.induction with
    | empty => 
      simpa +contextual [show W ∅ = v from one_mul v, q, iv, dq, off] using fun (i : b) (m : i ∈ s) =>
        On.mono ov (Set.compl_subset_compl.2 (Set.subset_biUnion_of_mem (u := Z) (mem_coe.2 m)))
    | insert i t n h =>
      obtain ⟨a, j, k⟩ := h (insert_subset_iff.1 l).2
      rw [prod_insert n, prod_insert n, sum_insert n, mul_left_comm Q, mul_left_comm E, add_left_comm, step n]
      generalize Q * ∏ j ∈ t, P j = Y, E * ∏ j ∈ t, L j = M at a j k
      obtain ⟨o, d⟩ := k i (l (by simp)) n
      have := sub i; have := (z i).1; have := on i
      have x := (iso i).twist (j.1.2 fun z => by simpa [z, ← Op.rk_range, rk_bot] using congr(marking₂ (row fun _ : Unit => $((W t).mul_inv)))).2 (by rw [sites_line]; sites) (by sites)
      replace j := j.twist (N := B.line (P i) _) (star i).pos (by simp only [sites_line]; sites) (by rw [sites_line]; sites)
      rw [mul_comm, mul_comm M, ← line_mul (star i).pos a.pos (by sites)] at j
      refine ⟨(star i).mul a (by sites), ⟨comp_mem x.1 j.1, comp_mem j.2 x.2⟩, fun r m h => ?_⟩
      obtain ⟨o, d⟩ := k r m (by grind)
      have := @dz r i (by grind)
      exact ⟨op_mul (by sites) o, by rw [Gen.sites_mul, sites_mul]; sites⟩
  replace all (i : s) := all _ (s.erase_subset i.1)
  have pos (t) : 0 ≤ E.width + ∑ i ∈ t, (L i).width := add_nonneg w (sum_nonneg fun i _ => p i)
  rw [length_iso (v := W s) (g := row (x ·.1)) (all · |>.2.1) fun _ i => ?_, length_eq (r := widthVolume G _ - diff (widthVolume G) (L · |>.width) s _)
    (((tendsto_volume_root_add (E.width + ∑ i ∈ s, (L i).width)).sub (tendsto_finsetSum _ fun t _ => (tendsto_volume_root_add (E.width + ∑ i ∈ s, (L i).width - _)).const_mul _)).congr fun n => ?_)]
  · simp only [vol, vol_eq (pos _), _root_.sub_sub_cancel]
    refine sum_nbij' (s \ ·) (s \ ·) ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [inter_eq_right.2, add_sub_assoc]
  · simp only [← add_sub_assoc]
    rw [lenOn_line (all · |>.1), ← diff, ← size s q fun i => (dq i).mono_left (sub i)]
    congr 1; ext; simp [axes, ones, Set.mem_smul_set, Laurent.unit_fun_eq, Set.image_iUnion]
  conv_rhs => rw [show W s = _ from (congrArg W (insert_erase i.2)).symm.trans (step (notMem_erase _ _))]
  simp [mul_assoc, (commute (On.mono ((P i).on (hx i).1) (sub i)) ((all i).2.2 i i.2 (notMem_erase _ _)).1).eq]

end SteinbergForms.Twigs.Base
