import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.ExactPairs
import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.Lattices

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Contact Finset

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {R : S.Laws} {T₀ T T' : Frame Ω G P} {a b A B : Profile G} {z : Ω.Sub Unit → L.Sub Unit} {δ : ℝ}

theorem Contact.le_of_powers {M r a c : ℝ} (p : 0 < a) (q : 0 ≤ r) (h : ∀ n ≥ 1, a * M ^ n ≤ (n * c) ^ 2 * r ^ (n : ℕ)) : M ≤ r := by
  by_contra! l
  have m := q.trans_lt l
  have := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg q m.le) ((div_lt_one m).2 l)).const_mul (c ^ 2)
  refine p.not_ge ((ge_of_tendsto this ((eventually_ge_atTop 1).mono fun n k => ?_)).trans (mul_zero _).le)
  exact ((le_div_iff₀ (pow_pos m n)).2 (h n k)).trans_eq (by rw [div_pow]; ring)

theorem Contact.inf_finsetSup_le {I J : Type*} {Q : I → Ω.Sub Unit} (q : Pairwise fun i j => Indep (Q i) (Q j)) (s : Finset I) (t : Finset J)
    {D : J → Ω.Sub Unit} (h : ∀ i ∈ s, ∀ j, D j ≤ Q i ∨ Indep (D j) (Q i)) : s.inf Q ⊓ t.sup D ≤ t.sup fun j => D j ⊓ s.inf Q := by
  classical
  induction s using Finset.cons_induction generalizing D with
  | empty => simp only [inf_empty, top_inf_eq, inf_top_eq, le_refl]
  | cons i s m ih =>
    simp only [inf_cons, ← inf_assoc (D _)]
    refine le_trans ?_ (ih fun k n j => (h k (by simp [n]) j).imp inf_le_of_left_le (·.inf_left (q (ne_of_mem_of_not_mem n m).symm)))
    rw [inf_comm (Q i), inf_assoc, inf_comm (Q i)]
    refine inf_le_inf_left _ ?_
    conv_lhs => rw [← t.filter_union_filter_not_eq (D · ≤ Q i)]
    have u (X : Ω.Sub Unit) : X.pow Unit = X := by ext; simp
    have e := finsetSup_inf_pow (s := t.filter (¬D · ≤ Q i)) fun j k => (h i (by simp) j).resolve_left (mem_filter.1 k).2
    rw [u] at e
    rw [sup_union, sup_inf_assoc_of_le _ (Finset.sup_le fun j k => (mem_filter.1 k).2), e]
    exact sup_le (Finset.sup_le fun j k => le_sup_of_le (mem_filter.1 k).1 (le_inf le_rfl (mem_filter.1 k).2)) (sup_mono (filter_subset ..))

theorem Contact.lower_eq {u : G} (p : 0 ≤ δ) (m : u ∈ tsupport (A.lower δ)) : A.lower δ u = A u - δ := by
  have : δ ≤ A u := closure_minimal (t := {u | δ ≤ A u}) (fun u k => le_of_lt (by simpa [p] using k)) (isClosed_le (by fun_prop) (by fun_prop)) m
  simpa [p]

theorem Contact.le_lower (p : 0 ≤ δ) (u : G) : A u - δ ≤ A.lower δ u := by rw [lower_apply, max_eq_left p]; exact le_max_left ..

namespace Surface

theorem Laws.Fits.of_peak (f : R.Fits T A) (s : tsupport a ⊆ R.V) (l : a.peak ≤ A.peak) : R.Fits T a := ⟨s, le_trans (by have := R.pos; gcongr) f.wide⟩

theorem Laws.triangle (R : S.Laws) {h : ℝ} (sa : tsupport a ⊆ R.V) (sb : tsupport B ⊆ R.V) (sA : tsupport A ⊆ R.V) (pa : a.peak ≤ h) (pb : B.peak ≤ h)
    (pA : A.peak ≤ h) (l : ∀ u ∈ tsupport a, ∀ w ∈ tsupport B, a u + B w < A (w * u)) (k : Frame.Apart v.frames (9 * R.C * h) [T₀, T, T']) :
    T₀.D T' A ⊓ T.space ≤ T₀.D T a ⊔ T.D T' B :=
  R.ideals.triangle (sa.trans R.inner) (sb.trans R.inner) (sA.trans R.inner) l
    ⟨fun T m => v.subset (k.mem T m), fun T m => le_trans (by nlinarith [R.pos, a.peak_nonneg]) (k.wide T m), k.sites⟩

namespace Var
variable (h : v.IsExact z) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : R.Fits T A) (f' : R.Fits T' A)
  (sa : tsupport a ⊆ R.V) (pa : a.peak ≤ A.peak) (le : B ≤ A) (l : ∀ u ∈ tsupport a, ∀ w ∈ tsupport B, a u + B w < A (w * u))
include m m' d f f' sa pa le l

theorem tree_le {n : ℕ} {g : Fin n → Equiv.Perm Site} (m₀ : T₀ ∈ v.frames) (w₀ : T₀.width = n * T.width) (wide : T.width ≤ T₀.width)
    (copies : Copies ∅ (T.sites ∪ T'.sites) g) (off : ∀ i, Disjoint T₀.sites (g i '' (T.sites ∪ T'.sites))) :
    exc (T₀.space ⊓ univ.inf fun i => perm (g i) (T.space ⊓ T'.space)) (univ.sup fun i => T₀.D (T.move (g i)) a ⊔ perm (g i) (T.D T' B)) ≤
      T₀.unit * ((n * (T.width + (T.width + S.bound * a.peak + (T'.width + S.bound * A.peak)))) ^ 2 * (T.unit * a.area * (T'.unit * A.area)) ^ n) := by
  have fa := (f.of_peak sa pa).fits m
  let F : Fin n ⊕ Fin n → Frame Ω G P := Sum.elim (fun i => T.move (g i)) fun i => T'.move (g i)
  let α : Fin n ⊕ Fin n → Profile G := Sum.elim (fun _ => a) fun _ => A
  have apart := copies.pairwise
  simp only [Pairwise, Set.image_union, Set.disjoint_union_left, Set.disjoint_union_right] at off apart
  have cross i j : Disjoint (g i '' T.sites) (g j '' T'.sites) := by
    obtain rfl | k := eq_or_ne i j; exacts [(Set.disjoint_image_iff (g i).injective).2 d, (apart k).2.1]
  have star : S.IsStar T₀ F α := by
    refine ⟨v.subset m₀, ?_, Sum.forall.2 ⟨fun _ => fa.move _, fun _ => (f'.fits m').move _⟩, Sum.forall.2 ⟨fun i => (off i).1, fun i => (off i).2⟩, ?_⟩
    · have : S.bound * (a.peak + A.peak) ≤ T.width := by nlinarith [f.wide, R.le, S.bound_pos, a.peak_nonneg]
      simp [α, w₀]; nlinarith [n.cast_nonneg (α := ℝ)]
    · rintro (i | i) (j | j) k
      exacts [(apart (by simpa using k)).1.1, cross i j, (cross j i).symm, (apart (by simpa using k)).2.2]
  have distrib := inf_finsetSup_le (Q := fun i => (F (.inl i)).space) (D := fun j => T₀.D (F j) (α j))
    (fun i j k => On.indep (F _).on_space (F _).on_space (star.leaves (by simpa))) univ univ fun i _ j => by
      obtain rfl | k := eq_or_ne j (.inl i)
      exacts [.inl (by simp), .inr (On.indep (T₀.on_D ..) (F _).on_space (.union_left (star.root _) (star.leaves k)))]
  set N := univ.inf fun i => perm (g i) (T.space ⊓ T'.space)
  have below j : N ≤ (F j).space := (Finset.inf_le (mem_univ (j.elim id id))).trans (by cases j <;> simp [F])
  refine le_trans ?_ (((excess_mono₃ (inf_le_inf_left _ (Finset.le_inf fun j _ => below j)) le_rfl).trans (S.star_le star)).trans_eq ?_)
  · rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    refine sub_le_sub_left (rk_mono (le_inf inf_le_left ((le_trans (inf_le_inf_right _
      (inf_le_of_right_le (Finset.le_inf fun i _ => below _))) distrib).trans (Finset.sup_le fun j _ => ?_)))) _
    obtain i | i := j <;> refine le_sup_of_le (mem_univ i) ?_
    · exact le_sup_of_le_left inf_le_left
    rw [← Frame.D_move]
    exact (inf_le_inf_left _ (Finset.inf_le (mem_univ i))).trans <|
      R.triangle (v := v) (T₀ := T₀) (T := T.move (g i)) (T' := T'.move (g i)) sa (f.mono le).small f.small pa (peak_mono le) le_rfl l
        ⟨by simp [m₀, v.move_mem m, v.move_mem m'], by simp [f.wide, f'.wide, f.wide.trans wide], by simp [off, cross]⟩
  · simp only [Fintype.sum_sum_type, Fintype.prod_sum_type, F, α, Sum.elim_inl, Sum.elim_inr, Frame.move_width, Frame.move_unit, prod_const,
      sum_const, card_fin, nsmul_eq_mul, w₀]
    ring

namespace IsExact
include h

theorem excess_jets_le₅ (i : b.Inside a) :
    exc (z T.space ⊓ z T'.space) (z (T.K v.pt b) ⊔ z (T.D T' B)) ≤ T.unit * a.area * (T'.unit * A.area) := by
  obtain ⟨β, ig, ne, fβ⟩ := (i.inGraphs.and (thin_ne_zero.and (S.thin_fits (v.subset m)))).exists
  refine le_of_powers (c := T.width + (T.width + S.bound * a.peak + (T'.width + S.bound * A.peak))) (area_pos.2 ne)
    (mul_nonneg (mul_nonneg T.unit_pos.le a.area_nonneg) (mul_nonneg T'.unit_pos.le A.area_nonneg)) fun n one => ?_
  have wide : T.width ≤ n * T.width := le_mul_of_one_le_left T.width_pos.le (by simpa)
  obtain ⟨T₀, m₀, w₀⟩ := v.exists_frame (T.width_pos.trans_le wide)
  rw [← w₀] at wide
  obtain ⟨g, copies, off⟩ := exists_copies (Fin n) Set.countable_empty (T.countable.union T'.countable) T₀.countable (by simp)
  have fa := (f.of_peak sa pa).fits m
  replace fβ := fβ.of_width_le (v.subset m₀) wide
  have root i := (off i).mono_right (Set.image_mono Set.subset_union_left)
  have cD i := v.const_D m₀ (v.move_mem m (g i)) (root i) (fa.of_width_le fβ.mem wide) (fa.move _)
  have cB := v.const_D m m' d ((f.mono le).fits m) ((f'.mono le).fits m')
  have cS := v.const.inf (v.const_space m) (v.const_space m')
  have cN i := v.const.perm_mem (g i) cS
  have cE i := v.const.sup (cD i) (v.const.perm_mem (g i) cB)
  have rb := regular_K m (fa.mono i.le)
  have rβ := regular_K m₀ fβ
  have oN := h.on (.inl cS) ((On _).inf (On.inl T.on_space) (On.inr T'.on_space))
  have oE := (On _).sup (On.inl (h.on rb (T.on_K ..))) (h.on (.inl cB) (T.on_D ..))
  have out {X : L.Sub Unit} (o : On (T.sites ∪ T'.sites) X) i (_ : i ∈ univ) : On T₀.sitesᶜ (perm (g i) X) := On.compl (On.image o (g i)) (off i)
  have e := excess_inf_sup_of_on_compl₂ (h.on (regular_space m₀) T₀.on_space) (h.on rβ (T₀.on_K ..)) ((On _).finsetInf (out oN)) ((On _).finsetSup (out oE))
  rw [excess_finsetInf_eq_prod copies.pairwise (fun i => On.image oN (g i)) fun i => On.image oE (g i), h.excess_kernel_of_isValue m₀ fβ] at e
  have k := (h.excess_value_le_of_regular (.inl (v.const.inf (v.const_space m₀) (v.const.finsetInf fun i _ => cN i))) (.inl (v.const.finsetSup fun i _ => cE i))).trans
    (tree_le m m' d f f' sa pa le l m₀ w₀ wide copies off)
  rw [h.map_inf (v.const_space m₀) (v.const.finsetInf fun i _ => cN i), h.map_finsetInf cN, h.map_finsetSup cE] at k
  simp only [Emb.excess_hom_eq, prod_const, card_fin, h.map_perm _ (.inl cS)] at e k
  refine le_of_mul_le_mul_left (le_trans ?_ k) T₀.unit_pos
  rw [← mul_assoc, ← h.map_inf (v.const_space m) (v.const_space m'), ← e]
  refine excess_mono₃ le_rfl (Finset.sup_le fun i _ => le_trans ?_ (sup_le_sup_left (Finset.le_sup (mem_univ i)) _))
  rw [Hom.map_sup, ← sup_assoc, h.map_sup (cD i) (v.const.perm_mem _ cB), h.map_perm _ (.inl cB), ← h.map_perm _ rb]
  exact sup_le_sup_right (h.D_le (cD i) rβ (regular_perm _ rb) (root i) ig) _

theorem le_excess_diagonal_value : T.unit * a.area * rk (T'.K v.pt A) ≤ exc (z (T.D T' B)) (z (T.K v.pt a)) := by
  have fa := (f.of_peak sa pa).fits m
  have t := (((tendsto_area_lower a).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul T.unit).mul_const (rk T'.space)
  refine le_trans (by rw [S.rk_K (f'.fits m'), T'.rk_space]; linarith)
    (le_of_tendsto (t.sub_const (T.unit * a.area * (T'.unit * A.area))) (eventually_nhdsWithin_of_forall fun δ p => ?_))
  have k := h.excess_jets_le₅ m m' d f f' sa pa le l (inside_lower a p)
  have r := regular_K m (fa.lower δ)
  refine le_trans ?_ (excess_mono₃ le_rfl (h.mono (regular_K m fa) r (T.K_anti _ (lower_le_self a δ))))
  have e := excess_inf_sup_of_on_compl₂ (h.on (regular_space m) T.on_space) (h.on r (T.on_K ..)) (h.on (regular_space m') (On.compl T'.on_space d)) (On _).bot
  rw [h.excess_kernel_of_isValue m (fa.lower δ), excess_bot₂, h.rk_eq (regular_space m'), sup_bot_eq] at e
  have u (N K D : L.Sub Unit) : exc N K ≤ exc N (K ⊔ D) + exc D K := (excess_triangle₄ N (K ⊔ D) K).trans (by simpa using excess_sup_le₂ K D K)
  linarith [u (z T.space ⊓ z T'.space) (z (T.K v.pt (a.lower δ))) (z (T.D T' B))]

end IsExact
end Var
end Surface
end SteinbergRankThree
