import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.LocalOperators
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.SectionsOfCopies
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Lam.Label

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Set
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K Hs Γ G) {V Z : Set G} {x y : Bop K}

theorem cut_mul_move (m : MeasurableSet Z) (γ z) : L.cut Z * L.move γ z = L.move γ z * L.cut (γ⁻¹ • Z) := by
  rw [L.move_cut γ z (m.const_smul _), smul_inv_smul]

abbrev narrow (o : IsOpen V) (n : V.Nonempty) (l : V ⊆ L.window) : Label K Hs Γ G :=
  haveI v := o.measurableSet
  haveI a (γ : Γ) := (v.const_smul γ⁻¹).inter v
  { L with
    window := V
    isOpen_window := o
    bounded := L.bounded.of_isClosed_subset isClosed_closure (closure_mono l)
    nonempty := n
    cut Z := L.cut (Z ∩ V)
    cut_window := by simp
    cut_inter m k := by rw [inter_inter_distrib_right, L.cut_inter (m.inter v) (k.inter v)]
    cut_union m k d := by rw [union_inter_distrib_right, L.cut_union (m.inter v) (k.inter v) (d.mono inter_subset_left inter_subset_left)]
    on_cut _ := L.on_cut _
    norm_cut _ := L.norm_cut _
    rank_cut m := by simpa only [inter_assoc, inter_eq_left.2 l] using L.rank_cut (m.inter v)
    move γ z := L.move γ z * L.cut (γ⁻¹ • V ∩ V)
    on_move γ z := (L.on_move γ z).mul (L.cut_on_allSites _)
    move_one z := by rw [L.move_one, L.cut_inter .univ v]; simp
    move_cut γ z Z m := by
      have k := (m.const_smul γ).inter v
      rw [← mul_assoc, L.cut_mul_move k, mul_assoc, mul_assoc, ← L.cut_inter (a γ) (m.inter v), ← L.cut_inter (k.const_smul _) (a γ),
        smul_set_inter, inv_smul_smul]
      exact congrArg (_ * L.cut ·) (by ext; simp only [mem_inter_iff]; tauto)
    move_mul γ δ z := by
      have k := ((a γ).const_smul δ⁻¹).inter (a δ)
      rw [mul_assoc, ← mul_assoc (L.cut _), L.cut_mul_move (a γ), mul_assoc, ← L.cut_inter ((a γ).const_smul _) (a δ), ← mul_assoc, L.move_mul,
        mul_assoc, mul_assoc, ← L.cut_inter (L.measurable_window.const_smul _) k, ← L.cut_inter (a _) (a δ), smul_set_inter, mul_inv_rev, mul_smul]
      exact congrArg (_ * L.cut ·) ((inter_eq_right.2 fun _ m => smul_set_mono l m.2.1).trans (by ext; simp only [mem_inter_iff]; tauto))
    cut_move γ z := by rw [univ_inter, ← mul_assoc, L.cut_mul_move v, mul_assoc, ← L.cut_inter (v.const_smul _) (a γ), ← inter_assoc, inter_self]
    tame γ R := ((L.tame γ R).mul_const (L.on_cut _) L.disjoint (L.norm_cut _)).mono (union_self _).le fun _ => le_rfl }

structure Inner (x : Bop K) : Prop where
  left : L.cut univ * x = x
  right : x * L.cut univ = x

theorem inner_cut (m : MeasurableSet Z) : L.Inner (L.cut Z) := ⟨by simp [← L.cut_inter .univ m], by simp [← L.cut_inter m .univ]⟩

theorem inner_move (γ z) : L.Inner (L.move γ z) := ⟨L.cut_move .., by rw [L.move_cut γ z .univ, smul_set_univ, L.cut_move]⟩

theorem rank_cut_le : (L.cut univ).rank ≤ L.unit * volume.real L.window := le_of_tendsto' (L.rank_cut .univ) fun i => by
  classical
  have := Fintype.card_le_of_injective (fun u v => Fin.mk _ (L.deg_lt i u v)) fun _ _ e =>
    (L.deg i).injective (Finsupp.ext fun v => congr(($e v).1))
  rw [Fintype.card_fun, Fintype.card_fin] at this
  rw [univ_inter]
  exact mul_le_of_le_one_right (mul_nonneg L.unit_pos.le measureReal_nonneg) (div_le_one_of_le₀ (mod_cast this) (by positivity))

structure Second where
  (u v : Bop K)
  sites : Set Site
  countable : sites.Countable
  subset : L.sites ⊆ sites
  disjoint : Disjoint sites L.chart.sites
  on_u : u.On sites
  on_v : v.On sites
  norm_u : ‖u‖ ≤ 1
  norm_v : ‖v‖ ≤ 1
  mul : v * u = L.cut univ
  cut_u : L.cut univ * u = 0
  v_cut : v * L.cut univ = 0

theorem nonempty_second (h : (L.cut univ).rank ≤ 2⁻¹) : Nonempty L.Second := by
  have i := (L.inner_cut .univ).left
  have n := L.norm_cut univ
  have o := L.cut_on_allSites univ
  have k := (L.on_cut univ).mono L.disjoint.subset_compl_right
  obtain z | z := (L.cut univ).rank_nonneg.eq_or_lt'
  · exact ⟨0, 0, _, L.countable, le_rfl, L.disjoint, .zero, .zero, by simp, by simp, by simp [Bop.rank_eq_zero.1 z], mul_zero _, zero_mul _⟩
  set e := L.cut univ
  have r : 0 < 1 - e.rank := by linarith
  have b : ‖1 - e‖ ≤ 1 := by grw [sub_eq_add_neg, IsUltrametricDist.norm_add_le_max]; simp [n]
  have mul {x y : Bop K} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) := (norm_mul_le_of_le a b).trans_eq (one_mul 1)
  obtain ⟨p, t, -⟩ := L.exists_part (div_pos z r) ((div_le_one r).2 (by linarith)) countable_empty
  have q := p.on_op.mono (p.disjoint.mono_left subset_union_right).subset_compl_left
  have k' := Bop.On.one.sub k
  obtain ⟨v, u, ov, ou, nv, nu, eq⟩ := Bop.exists_mul_mul_eq L.chart.sites.countable_toSet (k'.mul q) k
    (by rw [p.mul_mul (Bop.On.one.sub o), (IsIdempotentElem.one_sub i).eq]) (mul b p.norm_le) n
    (by rw [(Bop.On.one.sub o).rank_mul p.on_op p.disjoint, Bop.rank_one_sub i, t, mul_div_cancel₀ _ r.ne'])
  obtain ⟨A, a, c, x⟩ := k'.mul (q.mul ou)
  obtain ⟨B, a', c', y⟩ := ov.mul k'
  refine ⟨(1 - e) * (p.op * u), v * (1 - e), L.sites ∪ (A ∪ B), L.countable.union (c.union c'), subset_union_left,
    L.disjoint.union_left (subset_compl_iff_disjoint_right.1 (union_subset a a')), ⟨A, fun _ => .inr ∘ .inl, c, x⟩, ⟨B, fun _ => .inr ∘ .inr, c', y⟩,
    mul b (mul p.norm_le nu), mul nv b, Eq.trans ?_ eq, ?_, ?_⟩
  · simp only [mul_assoc, ← mul_assoc (1 - e) (1 - e), (IsIdempotentElem.one_sub i).eq]
  · rw [← mul_assoc, IsIdempotentElem.mul_one_sub_self i, zero_mul]
  · rw [mul_assoc, IsIdempotentElem.one_sub_mul_self i, mul_zero]

namespace Second

variable {L} (J : L.Second)

def twice (x : Bop K) : Bop K := x + J.u * x * J.v

theorem cut_twice (h : L.Inner x) : L.cut univ * J.twice x = x := by simp [twice, mul_add, ← mul_assoc, J.cut_u, h.left]

theorem v_twice (h : L.Inner x) : J.v * J.twice x = x * J.v := by
  have : J.v * x = 0 := by rw [← h.left, ← mul_assoc, J.v_cut, zero_mul]
  simp [twice, mul_add, ← mul_assoc, J.mul, h.left, this]

theorem twice_mul (h : L.Inner x) (k : L.Inner y) : J.twice x * J.twice y = J.twice (x * y) := by
  have : x * J.twice y = x * y := by rw [← h.right, mul_assoc, J.cut_twice k, h.right]
  rw [twice, add_mul, this, mul_assoc, J.v_twice k]; simp only [twice, mul_assoc]

theorem on_twice {S} (o : x.On S) (l : J.sites ⊆ S) : (J.twice x).On S := o.add (((J.on_u.mono l).mul o).mul (J.on_v.mono l))

theorem rank_twice (h : L.Inner x) (i : x * x = x) : (J.twice x).rank = x.rank * 2 := by
  have a : J.v * (J.u * x * J.v) = x * J.v := by simp only [← mul_assoc, J.mul, h.left]
  have b := (Bop.rank_mul_le_left _ J.u).trans (Bop.rank_mul_le_right J.v (J.u * x * J.v))
  rw [a, mul_assoc, J.mul, h.right] at b
  rw [twice, Bop.rank_add_of_orthogonal i, b.antisymm' ((Bop.rank_mul_le_left ..).trans (Bop.rank_mul_le_right ..)), mul_two]
  · rw [mul_assoc, a, ← mul_assoc, mul_assoc J.u, i]
  · rw [← mul_assoc, ← mul_assoc, ← h.right, mul_assoc x, J.cut_u]; simp
  · rw [mul_assoc, ← h.left, ← mul_assoc J.v, J.v_cut]; simp

abbrev label : Label K Hs Γ G :=
  { L with
    sites := J.sites
    countable := J.countable
    disjoint := J.disjoint
    cut Z := J.twice (L.cut Z)
    cut_window := by rw [L.cut_window]
    cut_inter m k := by rw [J.twice_mul (L.inner_cut m) (L.inner_cut k), L.cut_inter m k]
    cut_union m k d := by simp only [L.cut_union m k d, twice, mul_add, add_mul, add_add_add_comm]
    on_cut Z := J.on_twice ((L.on_cut Z).mono J.subset) le_rfl
    norm_cut Z := (IsUltrametricDist.norm_add_le_max ..).trans <| max_le (L.norm_cut Z) <| by
      simpa using norm_mul_le_of_le (norm_mul_le_of_le J.norm_u (L.norm_cut Z)) J.norm_v
    unit := L.unit * 2
    unit_pos := mul_pos L.unit_pos two_pos
    rank_cut m := by
      rw [J.rank_twice (L.inner_cut m) (by rw [← L.cut_inter m m, inter_self])]
      exact ((L.rank_cut m).mul_const _).congr fun _ => by ring
    move γ z := J.twice (L.move γ z)
    on_move γ z := J.on_twice ((L.on_move γ z).mono (union_subset_union_left _ J.subset)) subset_union_left
    move_one z := by rw [L.move_one]
    move_cut γ z Z m := by
      rw [J.twice_mul (L.inner_move ..) (L.inner_cut m), J.twice_mul (L.inner_cut (m.const_smul γ)) (L.inner_move ..), L.move_cut γ z m]
    move_mul γ δ z := by
      rw [J.twice_mul (L.inner_move ..) (L.inner_move ..), J.twice_mul (L.inner_move ..) (L.inner_cut (L.measurable_window.const_smul _)), L.move_mul]
    cut_move γ z := by rw [J.twice_mul (L.inner_cut .univ) (L.inner_move ..), L.cut_move]
    tame γ R _ _ _ R' d _ z _ _ k s := by
      simpa only [twice, add_mul, mul_assoc, Pi.add_def] using (L.tame γ R R' d z (k.mono_left J.subset) s).add <|
        ((L.tame γ R).mul_const J.on_v J.disjoint J.norm_v R' d z (k.mono_left (union_subset J.subset le_rfl)) s).mul_left J.norm_u
          (J.on_u.mono (Disjoint.subset_compl_right (by simpa [J.disjoint] using k))) }

end Second

end SteinbergRankThree.Lam.Label
