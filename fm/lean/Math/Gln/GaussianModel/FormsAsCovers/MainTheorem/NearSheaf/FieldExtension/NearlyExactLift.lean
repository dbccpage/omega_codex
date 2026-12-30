import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.RankLift
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Heart

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Near.Copy

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Lines Real Slicing FormsAsCovers.Hall
open Grand (FineAxes)
open scoped ENNReal

variable {r : ℕ} [NeZero r] (s : Scale r)

section

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (σ : Stability D) (θ : ℝ) {A B C : D} {f : A ⟶ B} {g : B ⟶ C}

noncomputable def about := cohomology σ.toSlicing (θ - π / 2)

instance : (about σ θ).Additive := by unfold about; infer_instance

instance : (about σ θ).IsHomological := by unfold about; infer_instance

theorem len_about (A) : len ((about σ θ).obj A) = σ.rk θ A := by rw [about, len_cohomology, sub_add_cancel]

attribute [irreducible] about

theorem mass_le_rk {w} (l : w ≤ π / 2) (h : σ.Between (θ - w) (θ + w) A) : σ.mass A * cos w ≤ σ.rk θ A := by
  rw [σ.rk_eq_proj h.mono]; exact σ.mass_mul_cos_le h (by linarith [pi_pos])

theorem rk_le_rank (t : IsTri f g) : σ.rk θ B ≤ rank ((about σ θ).map f) + σ.rk θ C := by
  rw [← len_about, ← len_about, len_of_isTri _ t]; grw [rank_le_tgt ((about σ θ).map g)]

end

noncomputable def cost : ℝ := s.K * ((exists_esize_le r s.b₀).choose * 2 ^ r * (exists_hrank_up_le r).choose : ℕ) / cos (6 / 5)

theorem cos_pos : 0 < cos (6 / 5 : ℝ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩

theorem cost_lift_constant_nonneg : 0 ≤ cost s := by have := cos_pos; unfold cost; positivity

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R]
  {σ : Stability (𝔸.Mod R)} {E X Y I : 𝔸.Mod R}

noncomputable def rowRank (f : X ⟶ Y) : ℝ := ∑ n ∈ .Icc s.b₀ s.b₁, (Large.hrank f.hom (n • 𝔸.h) 0).toReal

omit [NeZero r] in
theorem hrank_ne_top (f : X ⟶ Y) (a j) : Large.hrank f.hom a j ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) X.property.ne)
  ((Large.hrank_le_src ..).trans ((ENNReal.le_tsum j).trans ((𝔸.exists_tsum_cohomologyLength_le a).choose_spec R _)))

variable {s}

theorem mass_hi_le (st : Standard s σ) {u : E ⟶ X} {f : X ⟶ Y} {p : X ⟶ I} (t : IsTri u f) (k : IsTri (σ.loι (1 / 4) E ≫ u) p) (reg : X.obj.hsum s (.Ioi 0) = 0) :
    σ.mass (σ.hi (-21 / 10) I) ≤ cost s * rowRank s f := by
  have := s.pos; have := s.le; have := pi_gt_three; have := pi_lt_d2
  let U := FinPart.map (𝔸.U R)
  let τ := s.lines R
  have trunc (j) (M : (lines r).Mod R) : ∃ (A V : _) (i : A ⟶ M) (q : M ⟶ V), IsTri i q ∧ BoxCohomologyVanishesAbove s.b₀ j A.obj ∧ BoxCohomologyVanishesBelow s.b₀ (j + 1) V.obj ∧
      esize V.obj ≤ (exists_esize_le r s.b₀).choose * ∑ a ∈ box r s.b₀, ∑' n, if n ≤ j then 0 else M.obj.hl a n := by
    obtain ⟨A, V, i, q, t, le, ge⟩ := exists_trunc s.b₀ j M.obj
    obtain ⟨N, -, b⟩ := exists_box M s.b₀
    have e a m := cohomologyLength_trunc_right t.isExt le ge (a := a) m
    have l := (exists_esize_le r s.b₀).choose_spec R V _ N ge fun a m n l => (e a m n).trans (ite_eq_left_iff.2 fun _ => b a m n l)
    rw [Finset.sum_congr rfl fun a m => tsum_congr (e a m)] at l
    have fin : isFin _ V := l.trans_lt <| ENNReal.mul_lt_top (by simp) <| ENNReal.sum_lt_top.2 fun a _ => lt_of_le_of_lt
      ((ENNReal.tsum_le_tsum fun _ => by split <;> simp).trans (((lines r).exists_tsum_cohomologyLength_le a).choose_spec R M.obj)) (ENNReal.mul_lt_top (by simp) M.2)
    exact ⟨⟨A, t.isExt.fin₁ M.2 fin⟩, ⟨V, fin⟩, ObjectProperty.homMk i, ObjectProperty.homMk q, FinPart.isTri_iff.2 t, le, ge, l⟩
  obtain ⟨A, V, i, q, c, le, ge, -⟩ := trunc 0 (U.obj E)
  obtain ⟨C, g, cone⟩ := IsTri.cone (i ≫ U.map u)
  obtain ⟨l, e⟩ := ((σ.isTri (1 / 4) E).map U).lift i ((s.below_of_box (θ := 1 / 8) le).perp (st.turns_U.above (σ.above_hi (1 / 4) E)) (by linarith) _)
  obtain ⟨w, through⟩ := cone.desc (U.map p) (by rw [← e]; simp only [Category.assoc, ← U.map_comp]; rw [← Category.assoc, k.zero]; simp)
  obtain ⟨L, W, _, _, x, low, -, small⟩ := trunc (-1) C
  have size : ‖W‖ ≤ ((exists_esize_le r s.b₀).choose * 2 ^ r * (exists_hrank_up_le r).choose : ℕ) * rowRank s f := by
    rw [rowRank, ← ENNReal.toReal_sum fun _ _ => hrank_ne_top _ _ _, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.2 fun _ _ => hrank_ne_top _ _ _)) (small.trans ?_)
    grw [Finset.sum_le_card_nsmul _ _ _ fun a m => le_trans ?_ (hrank_U_le s f.hom (.inl rfl) m 0)]
    · simp [Lines.box, mul_assoc]
    obtain ⟨d, next⟩ := (FinPart.isTri_iff.1 cone).rot
    have top (n) (l : 0 ≤ n) : C.obj.hl a n ≤ Large.hrank g.hom a n := by
      grw [Large.cohomologyLength_eq_hrank_add next, Large.hrank_le_tgt d, Large.cohomologyLength_shift₂, le a m _ (by omega), add_zero]
    rw [tsum_eq_single 0 fun n z => ite_eq_left_iff.2 fun l => le_zero_iff.1 <| (top n (by omega)).trans <| (Large.hrank_le_src ..).trans
      (cohomologyLength_underlying_eq_zero s reg (.inl rfl) m (show 0 < n by omega)).le, ite_eq_right (by omega)]
    refine (top 0 le_rfl).trans ((Large.hrank_le_comp_add' (FinPart.isTri_iff.1 (t.map U)) g.hom a 0).trans ?_)
    grw [Large.hrank_le_comp_add' (FinPart.isTri_iff.1 c) (_ ≫ g.hom), Large.hrank_le_tgt q.hom, ge a m 0 (by omega), ← Category.assoc,
      show (i.hom ≫ (U.map u).hom) ≫ g.hom = 0 from congrArg (·.hom) cone.zero]
    simp; rfl
  have all : τ.rk (-1) (U.obj I) ≤ τ.mass W := by
    obtain ⟨_, next⟩ := (k.map U).rot
    grw [rk_le_rank τ _ next, τ.rk_of_below ((st.turns_U.below (σ.below_lo (1 / 4) E)).shift (θ := -13 / 5) 1), ← through, Functor.map_comp, rank_comp_le_mid, len_about, τ.rk_le₂ x.isExt,
      τ.rk_of_below (s.below_of_box (θ := -3) low (by push_cast; linarith [pi_gt_d2])), τ.rk_le_mass, zero_add, add_zero]
  have below : σ.below (1 / 10) I := k.isExt.rot.below₂ (st.below_of_U (below_U s reg)).mono ((σ.below_lo ..).shift 1)
  have b := below.between_hi (-21 / 10)
  have key := mass_le_rk τ (-1) (by linarith : (6 / 5 : ℝ) ≤ _) (A := U.obj (σ.hi (-21 / 10) I)) ⟨(st.turns_U.above b.above).mono, (st.turns_U.below b.below).mono⟩
  grw [τ.rk_le₂ ((σ.isExt _ I).map U).rot, all, τ.rk_of_below ((st.turns_U.below (σ.below_lo (-21 / 10) I)).shift (θ := -3) 1), (s.mass_le_K W).1, size] at key
  rw [cost, div_mul_eq_mul_div, le_div_iff₀ cos_pos]
  have := cos_pos; grw [st.mass_le_U]; linarith

variable {A : Type} [Ring A] [FineAxes 𝔸] {𝔽 : FormsAsCovers.Near.Lift.Frame A 𝔸} {ν} (D : FormsAsCovers.Near.Lift.DeformedStability 𝔽 R s ν) {N V Z : D.Q.FullSubcategory}

theorem formula_le (reg : V.obj.obj.hsum s (.Ioi 0) = 0) (a : N ⟶ V) (b : N ⟶ Z) {W} (i : V ⟶ W) (j : Z ⟶ W) :
    len (cokernel (subformula (about D.τ 0) a b)) ≤ 2 * cost s * (rowRank s (𝟙 V.obj) + rowRank s b.hom - rowRank s (a ≫ i + b ≫ j).hom) := by
  have := pi_lt_d2; have := cost_lift_constant_nonneg s
  obtain ⟨E, u, t⟩ := IsTri.cocone b
  obtain ⟨Y, f, c⟩ := IsTri.cone (u ≫ a).hom
  let l : ⟨_, D.lo (1 / 4) _ E.2⟩ ⟶ E := ObjectProperty.homMk (D.σ.loι _ _)
  obtain ⟨I, p, k⟩ := IsTri.cone (l ≫ u ≫ a)
  have rows : rowRank s f ≤ rowRank s (𝟙 V.obj) + rowRank s b.hom - rowRank s (a ≫ i + b ≫ j).hom := by
    simp only [rowRank, le_sub_iff_add_le, ← Finset.sum_add_distrib, ← ENNReal.toReal_add (hrank_ne_top _ _ _) (hrank_ne_top _ _ _)]
    refine Finset.sum_le_sum fun n _ => ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hrank_ne_top _ _ _, hrank_ne_top _ _ _⟩) ?_
    have e : (D.Q.ι.map u).hom ≫ (a ≫ i + b ≫ j).hom.hom = (u ≫ a).hom.hom ≫ i.hom.hom :=
      congrArg (·.hom.hom) (show u ≫ (a ≫ i + b ≫ j) = (u ≫ a) ≫ i by simp [reassoc_of% t.zero])
    grw [Large.hrank_le_comp_add' (FinPart.isTri_iff.1 (t.map D.Q.ι)) (a ≫ i + b ≫ j).hom.hom, e, Large.hrank_comp_le_left _ i.hom.hom, ← add_assoc,
      add_comm (Large.hrank f.hom ..), ← Large.cohomologyLength_eq_hrank_add (FinPart.isTri_iff.1 c)]
    rfl
  have cut : IsExt (D := D.Q.FullSubcategory) ⟨_, D.lo (-21 / 10) _ I.2⟩ I
      ⟨D.σ.hi (-21 / 10) I.obj, D.Q.ext_of_isTriangulatedClosed₃ _ (D.σ.isTri (-21 / 10) I.obj).choose_spec (D.lo _ _ I.2) I.2⟩ := (isExt_map_iff D.Q.ι).1 (D.σ.isExt ..)
  have small := D.τ.rk_le₂ cut 0
  grw [D.τ.rk_of_below (E := ⟨_, D.lo (-21 / 10) _ I.2⟩) (D.turns.below (E := ⟨_, D.lo _ _ I.2⟩) (θ := -21 / 10) (D.σ.below_lo _ I.obj))
   , D.τ.rk_le_mass _ ⟨D.σ.hi _ _, _⟩, D.mass_le, show D.σ.mass (D.σ.hi _ I.obj) ≤ _ from mass_hi_le D.standard c (k.map D.Q.ι) reg, rows] at small
  have sub : rank ((about D.τ 0).map (l ≫ u ≫ a)) ≤ rank (subformula (about D.τ 0) a b) := by
    rw [← Category.assoc, Functor.map_comp, ← kernel.lift_ι ((about D.τ 0).map b) ((about D.τ 0).map (l ≫ u)) (by
      rw [← Functor.map_comp, Category.assoc, t.zero, comp_zero, Functor.map_zero]), Category.assoc]
    exact rank_comp_le_right ..
  rw [len_cokernel, len_about]; linarith [rk_le_rank D.τ 0 k]

noncomputable def lowRank (f : X ⟶ Y) : ℝ := ∑ n ∈ .range (r + 1), (Large.hrank f.hom (n • 𝔸.h) 0).toReal

omit [NeZero r] [FineAxes 𝔸] in
theorem norm_cone_le {u : E ⟶ X} {f : X ⟶ Y} (t : IsTri u f) : ‖Y‖ + 2 * lowRank u ≤ ‖E‖ + ‖X‖ := by
  rw [lowRank, ← ENNReal.toReal_sum fun _ _ => hrank_ne_top _ _ _, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul, FinPart.norm_def, FinPart.norm_def, FinPart.norm_def,
    ← ENNReal.toReal_add E.2.ne X.2.ne, ← ENNReal.toReal_add Y.2.ne (ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun _ _ => hrank_ne_top _ _ _))]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨E.2.ne, X.2.ne⟩) ?_
  have size (X : 𝔸.Mod R) : esize X.obj = ∑ n ∈ .range (r + 1), ∑' j, X.obj.hl (n • 𝔸.h) j := by classical exact (ite_eq_or_eq ..).resolve_right X.2.ne
  simp only [size, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  replace t := FinPart.isTri_iff.1 t
  obtain ⟨g, k⟩ := id t
  have x := isTri_of_mem (Pretriangulated.rot_of_distTriang _ k)
  have y := isTri_of_mem (Pretriangulated.rot_of_distTriang _ (Pretriangulated.rot_of_distTriang _ k))
  have e (j) : E.obj.hl (n • 𝔸.h) (j + 1) = Large.hrank g (n • 𝔸.h) j + Large.hrank u.hom (n • 𝔸.h) (j + 1) := by simpa using Large.cohomologyLength_eq_hrank_add y (n • 𝔸.h) j
  have shift (F : ℤ → ℝ≥0∞) : ∑' j, F (j + 1) = ∑' j, F j := (Equiv.addRight 1).tsum_eq F
  rw [← shift (E.obj.hl _), tsum_congr e, tsum_congr (Large.cohomologyLength_eq_hrank_add t _), tsum_congr (f := Y.obj.hl _) (Large.cohomologyLength_eq_hrank_add x _)]
  simp only [ENNReal.tsum_add, shift (Large.hrank u.hom _)]
  grw [ENNReal.le_tsum (f := Large.hrank u.hom _) 0]
  exact le_of_eq (by simp only [Pretriangulated.Triangle.rotate_mor₁, Pretriangulated.Triangle.rotate_mor₂, Pretriangulated.Triangle.mk_mor₂, Pretriangulated.Triangle.mk_mor₃]; ring)

theorem homology_le {M : ℕ → D.Q.FullSubcategory} (reg : ∀ i, D.τ.Between (0 - π / 2) (0 + π / 2) (M i)) (d : ∀ i, M i ⟶ M (i + 1)) (z : ∀ i, d i ≫ d (i + 1) = 0)
    {i k : ℕ} (l : i + 1 < k) : D.τ.rk 0 (M (i + 1)) - rank ((about D.τ 0).map (d i)) - rank ((about D.τ 0).map (d (i + 1))) ≤
      2 * s.C * (∑ j ∈ .range (k + 1), ‖(M j).obj‖ - 2 * ∑ j ∈ .range k, lowRank (d j).hom) := by
  have := s.one_le_C
  set H := about D.τ 0
  suffices ∃ (T : _) (e : T ⟶ M (k + 1)), D.τ.below (0 + π / 2) T ∧ e ≫ d _ = 0 ∧ (∃ p, p ≫ e = d k) ∧ rank (H.map e) ≤ rank (H.map (d k)) ∧
      ‖T.obj‖ ≤ ∑ j ∈ .range (k + 1), ‖(M j).obj‖ - 2 * ∑ j ∈ .range k, lowRank (d j).hom ∧ (k = i + 1 → D.τ.rk 0 (M (i + 1)) - rank (H.map (d i)) ≤ D.τ.rk 0 T) ∧
      (i + 1 < k → ∃ θ ≤ -π, D.τ.rk 0 (M (i + 1)) - rank (H.map (d i)) - rank (H.map (d (i + 1))) ≤ D.τ.rk θ T) by
    obtain ⟨T, -, -, -, -, -, x, -, y⟩ := this
    obtain ⟨θ, -, y⟩ := y l
    grw [y, D.τ.rk_le_mass, D.mass_le, D.standard.mass_le, x, mul_assoc]
  clear l
  induction k with
  | zero => exact ⟨M 0, d 0, (reg 0).below, z 0, ⟨𝟙 _, by simp⟩, le_rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T, e, low, zero, ⟨q, eq⟩, le, norm, now, old⟩ := ih
    obtain ⟨C, p, t⟩ := IsTri.cone e
    obtain ⟨f, next⟩ := t.desc _ zero
    refine ⟨C, f, t.isExt.rot.below₂ (reg _).below (low.shift 1), t.cancel_right ((low.shift (θ := 0 - π / 2) 1).perp (reg _).above le_rfl) (by simp [reassoc_of% next, z]), ⟨p, next⟩, ?_, ?_, ?_, fun l => ?_⟩
    · obtain ⟨_, t⟩ := t.rot
      have a := rk_le_rank D.τ 0 t
      have b := rank_sylvester (H.map p) (H.map f)
      rw [D.τ.rk_of_below (low.shift (θ := -π / 2) 1)] at a; rw [← H.map_comp, next, len_about] at b; linarith
    · have : lowRank (d k).hom ≤ lowRank e.hom := Finset.sum_le_sum fun n _ => ENNReal.toReal_mono (hrank_ne_top _ _ _) (eq ▸ Large.hrank_comp_le_right ..)
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ k]
      rw [Finset.sum_range_succ] at norm ⊢
      linarith [show ‖C.obj‖ + 2 * lowRank e.hom ≤ ‖T.obj‖ + ‖(M (k + 1)).obj‖ from norm_cone_le (t.map D.Q.ι)]
    · rintro ⟨⟩; linarith [rk_le_rank D.τ 0 t]
    obtain rfl | l := (Nat.le_of_lt_succ l).eq_or_lt
    · obtain ⟨g, t⟩ := t.inv
      have a := len_of_isTri H t
      have b := rank_le_src (H.map g)
      rw [len_about] at a b; rw [D.τ.rk_shift] at b
      exact ⟨_, by simp, le_trans (by linarith [now rfl]) b⟩
    obtain ⟨θ, l, x⟩ := old l
    exact ⟨θ - π, by linarith [pi_pos], x.trans ((D.τ.rk_le₁ t.isExt θ).trans (by rw [D.τ.rk_of_above (reg _).above, zero_add]))⟩

end FormsAsCovers.Summit.Near.Copy
