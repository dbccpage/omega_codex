import Gln.GaussianModel.MaassForms.Curve.Slopes
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic

noncomputable section

namespace Maass.Ideals

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Function

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ] {E B : Divisor G P}

theorem excess_map_eq_excess_comap₅ [Ranked Ω] (f : Mat ι κ) (S : Ω.Sub ι) (Z) : exc (S.map f) Z = exc S (Z.comap f) := by
  rw [exc, excess_eq_rank_sub_rank_inf₂]; linarith [rk_fibre f S Z]

theorem excess_sup_eq_add₂ [Ranked Ω] (X Y Z : Ω.Sub ι) : exc (X ⊔ Y) Z = exc X (Y ⊔ Z) + exc Y Z := by simp [exc, sup_assoc]

variable [World Ω] {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {X Y : Ω.Sub ι}

variable (v) in
theorem exists_frame_off (w : ℝ) (X : Ω.Sub ι) : ∃ T ∈ v.frames, T.width = w ∧ On T.sitesᶜ X :=
  let ⟨_, c, o⟩ := exists_on X; (v.exists_frame w c).imp fun _ h => ⟨h.1, h.2.1, On.compl o h.2.2⟩

theorem div_sum {I : Type*} {E : I → Divisor G P} (d : ∀ i, v.Div (E i)) (s : Finset I) : v.Div (∑ i ∈ s, E i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) v.div_zero fun i _ => d i

theorem le_of_h1 (b : v.Subbundle₃ Y) {r s : ℝ} (c : ℝ) (h : ∀ w, r ≤ s + c * v.h1 Y w) : r ≤ s := by
  simpa using ge_of_tendsto' (((v.tendsto_h1 b).const_mul c).const_add s) h

theorem marks_range (T : Frame Ω G P) (E : κ → Divisor G P) (Z : κ → Ω.Sub ι) :
    T.marks (.range fun k => (E k, Z k)) = (T.K 0).pow ι ⊓ inter fun k => T.mark (E k) (Z k) := by
  rw [Frame.marks, iInf_range]; congr 1; exact eq_of_forall_le_iff (by simp [inter])

theorem Γ_graph (m : T ∈ v.frames) (a : v.dom T Y) (f : Mat ι κ) : v.Γ T (Y.map (.pair (1 : Mat ι ι) f)) = (v.Γ T Y).map (.pair (1 : Mat ι ι) f) := by
  refine le_antisymm (fun x h => ?_) (v.map_Γ_le ..)
  have g := v.Γ_mono T (Lin.Sub.map_mono _ le_top) h
  rw [v.Γ_const m (by in_class) (by in_class)] at g
  obtain ⟨y, -, rfl⟩ := Lin.Sub.mem_map.1 g.1
  have e : (Y.map (.pair (1 : Mat ι ι) f)).map .fst = Y := by ext; simp
  exact ⟨y, e ▸ v.map_Γ_le T .fst _ ⟨_, h, by simp⟩, rfl⟩

variable (W : v.IsFunctionFieldOf)

section

include W

theorem dom (o : On T.sitesᶜ X) : v.dom T X := ⟨W.field X, o⟩
theorem h1_nonneg (b : Bdl X) (w) : 0 ≤ v.h1 X w := W.h1_eq b ▸ GaussianFoundations.h1_nonneg (isSubbundlePair_bot b) w
theorem h1_anti (b : Bdl X) : Antitone (v.h1 X) := W.h1_eq b ▸ GaussianFoundations.h1_anti (isSubbundlePair_bot b)

theorem h1_map_le (b : Bdl X) (f : Mat ι κ) (w) : v.h1 (X.map f) w ≤ v.h1 X w := by
  simpa [← W.h1_eq b, ← W.h1_eq (Bdl.map b)] using GaussianFoundations.h1_map_le f (isSubbundlePair_bot b) w

end

theorem rk_Γ_box {E : ι → Divisor G P} (m : T ∈ v.frames) (d : ∀ i, v.Div (E i)) (b : Bdl X) (o : On T.sitesᶜ X) :
    rk (v.Γ T X ⊓ box fun i => T.K (E i)) = T.unit * (hn fun i => -W.div (E i)).h0 ⊥ X T.width := by
  let M : Marking Ω G P ι := .range fun i => (E i, ker (.pull fun _ : Unit => i))
  have k : v.IsMarking M := ⟨Set.finite_range _, Set.forall_mem_range.2 d, Set.forall_mem_range.2 fun _ => v.const.comap (Class.bot _)⟩
  have e : T.marks M = box fun i => T.K (E i) := by
    simp only [M, marks_range, T.mark_comap (Class.bot _)]
    ext x
    simp only [Frame.mark, bot_inf_eq, sup_bot_eq, Lin.Sub.mem_inf, mem_inter, Lin.Sub.mem_comap, Lin.Sub.mem_pow, mem_box, Mat.pull_app]
    exact ⟨fun h i => (h.2 i).1 (), fun h => have z i := T.K_le _ (h i); ⟨z, fun i => ⟨fun _ => h i, z⟩⟩⟩
  have a := W.field X
  rw [← e, v.rk_Γ_marks k m (Set.forall_mem_range.2 fun _ => Class.comap _ (Class.bot _)) ⟨a, o⟩]
  refine congrArg _ (le_antisymm ?_ (HarderNarasimhanLattice.h0_le _ (isSubbundlePair_bot b) fun Z z _ l => ?_))
  · have s := v.bdl_stepm_of_field k a T.width
    refine le_trans ?_ (HarderNarasimhanLattice.le_h0 _ (isSubbundlePair_bot b) (W.bdl_iff.2 s) bot_le (v.stepm_le k a _) _)
    rw [← v.h0m_stepm_of_le k a le_rfl, v.h0m_stepm_of_ge k a le_rfl, W.deg_eq d s, deg_bot, rk_bot]; linarith
  · rw [W.deg_eq d (W.bdl_iff.1 z), deg_bot, rk_bot]
    linarith [v.mul_rk_sub_h0m_le_markedHeight k (W.bdl_iff.1 z) T.width, v.h0m_mono k (W.field Z) a subset_rfl l T.width]

theorem vol_sub_excess_mem_Icc {E : ι → Divisor G P} (m : T ∈ v.frames) (d : v.Div B) (l : ∀ i, E i ≤ B) (b : Bdl X) (o : On T.sitesᶜ X) :
    -vol (fun i => -W.div (E i)) X - exc (v.Γ T X) (box fun i => T.K (E i)) / T.unit ∈
      Set.Icc 0 (v.h1 X (T.width - B.mass) - v.h1 X T.width) := by
  rw [excess_eq_rank_sub_rank_inf₂, rk_Γ_box W m (fun i => d.mono (l i)) b o, v.rk_Γ m (dom W o), ← mul_sub, mul_div_cancel_left₀ _ T.unit_pos.ne', ← W.h1_eq b, ← W.h0_eq b]
  set D := fun i => -W.div (E i)
  have s := isSubbundlePair_bot b
  have p : h1 ⊥ X T.width ≤ (hn D).h1 ⊥ X T.width := h1_le s fun Z z _ h => by
    have := vol_sub_le_of_le (D := D) (V := 0) (fun i => neg_nonpos.2 (W.div_nonneg _)) h
    refine le_trans ?_ (HarderNarasimhanLattice.le_h1 _ s z bot_le h _)
    simp only [deg, map_zero] at this ⊢; linarith
  have q : (hn D).h1 ⊥ X T.width ≤ h1 ⊥ X (T.width - B.mass) := HarderNarasimhanLattice.h1_le _ s fun Z z _ h => by
    have := le_vol_sub_of_le (D := D) (fun i => neg_le_neg (W.div_mono (l i))) h
    refine le_trans ?_ (le_h1 s z bot_le h _)
    simp only [deg, map_neg, W.divisorDegree_div d] at this ⊢; linarith
  have e := h0_sub_h1 ⊥ X T.width
  have e' := (hn D).h0_sub_h1 ⊥ X T.width
  simp only [deg, vol_bot] at e'
  constructor <;> linarith

theorem lenAt_sub_excess_mem_Icc (m : T ∈ v.frames) (d : v.Div E) (b : Bdl Y) (o : On T.sitesᶜ Y) (f : Mat ι κ) :
    lenAt (W.div E) f Y - exc ((v.Γ T Y).map f) ((T.K E).pow κ) / T.unit ∈ Set.Icc 0 (v.h1 Y (T.width - E.mass) - v.h1 Y T.width) := by
  have e : (Y.map (.pair (1 : Mat ι ι) f)).map .fst = Y := by ext; simp
  have h (w) : v.h1 (Y.map (.pair (1 : Mat ι ι) f)) w = v.h1 Y w :=
    (h1_map_le W b _ w).antisymm (by simpa only [e] using h1_map_le W (Bdl.map (f := .pair (1 : Mat ι ι) f) b) .fst w)
  have := vol_sub_excess_mem_Icc W (E := Sum.elim (fun _ : ι => 0) fun _ : κ => E) (X := Y.map (.pair (1 : Mat ι ι) f)) m d (by simp) (Bdl.map b) (Class.map _ o)
  rw [h, h, Γ_graph m (dom W o)] at this
  convert this using 3
  · rw [lenAt]; congr 2; funext i; cases i <;> simp
  · rw [excess_map_eq_excess_comap₅, excess_map_eq_excess_comap₅, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; ext x
    simpa using fun h _ => Lin.Sub.mem_pow.1 (v.Γ_le T Y h)

variable [Sheaves Ω]

theorem len_eq_lenAt {V : Ω.Div} (p : 0 ≤ V) (a : Bdl X) (b : Bdl Y) :
    len (sheaf X) (sheaf Y ⊔ (ideal V).pow ι) = lenAt V (.fst + .snd) (X.prod Y) - ddeg V * rk Y := by
  rw [lenAt_eq_len p _ (Bdl.prod a b), sheaf_prod a b, ← Lin.Sub.sup_eq_map, len_sup_eq, len_reduction p b, add_sub_cancel_right]

theorem divisorDegree_mul_excess_red [Reductions Ω] {V : Ω.Div} (p : 0 ≤ V) (a : Bdl X) (b : Bdl Y) :
    ddeg V * exc (red V X) (red V Y) = len (sheaf X) (sheaf Y ⊔ (ideal V).pow ι) := by
  rw [len_eq_lenAt p a b, ← mul_rk_map_red p, Lax.map_prod, ← Lin.Sub.sup_eq_map, exc, Spec.rk_eq, mul_sub]

theorem length_sub_excess_mem_Icc {Z : Ω.Sub κ} (m : T ∈ v.frames) (d : v.Div E) (b : Bdl Y) (o : On T.sitesᶜ Y) (z : Bdl Z) (o' : On T.sitesᶜ Z) (f : Mat ι κ) :
    len ((sheaf Y).map f) (sheaf Z ⊔ (ideal (W.div E)).pow κ) - exc ((v.Γ T Y).map f) (v.Γ T Z ⊔ (T.K E).pow κ) / T.unit ∈
      Set.Icc (-v.h1 Z (T.width - E.mass)) (v.h1 Y (T.width - E.mass)) := by
  have h := lenAt_sub_excess_mem_Icc W m d (Bdl.prod b z) (Class.prod _ o o') (f.comp .fst + .snd)
  have e (w) : v.h1 (Y.prod Z) w = v.h1 Y w + v.h1 Z w := by
    simp only [Curve.Var.h1, v.h0_prod (W.field Y) (W.field Z), v.ht_prod (W.bdl_iff.1 b) (W.bdl_iff.1 z), rk_prod]; ring
  have r : exc (v.Γ T Z) ((T.K E).pow κ) / T.unit = E.mass * rk Z + v.h1 Z T.width - v.h1 Z (T.width - E.mass) := by
    rw [excess_eq_rank_sub_rank_inf₂, ← v.Γ_sub m (dom W o') d, v.rk_Γ m (dom W o'), v.rk_Γ (v.sub_mem m d) (dom W o'), div_eq_iff T.unit_pos.ne']
    simp only [Curve.Var.h1, Frame.sub_unit, Frame.sub_width]; ring
  have fibre {L : Lin} (X : L.Sub ι) (Z : L.Sub κ) : (X.prod Z).map (f.comp .fst + .snd) = X.map f ⊔ Z := by
    ext x; simp [Lin.Sub.mem_sup, Sum.exists_sum, and_assoc]
  rw [lenAt_eq_len (W.div_nonneg E) _ (Bdl.prod b z), sheaf_prod b z, v.Γ_prod m (dom W o) (dom W o'), fibre, fibre, len_sup_eq, excess_sup_eq_add₂,
    add_div, r, e, e, len_reduction (W.div_nonneg E) z, W.divisorDegree_div d] at h
  constructor <;> linarith [h.1, h.2, h1_nonneg W b T.width, h1_nonneg W z T.width]

theorem len_sub_jets {Z : Ω.Sub ι} (m : T ∈ v.frames) (d : v.Div E) (l : E.mass ≤ T.width) (b : Bdl Y) (o : On T.sitesᶜ Y) (c : v.const Z)
    (o' : On T.sitesᶜ Z) : len (sheaf Y) (sheaf Z ⊔ (ideal (W.div E)).pow ι) - T.jets E (v.Γ T Y) Z ∈ Set.Icc 0 (v.h1 Y (T.width - E.mass)) := by
  have z : v.h1 Z (T.width - E.mass) = 0 := by simp [Curve.Var.h1, v.h0_const c, (v.const_iff.1 c).2, l]
  have := length_sub_excess_mem_Icc W m d b o (Neutral.bdl (W.neutral_iff.2 c)) o' 1
  rwa [z, neg_zero, Lin.Sub.map_one, Lin.Sub.map_one, v.Γ_const m c o', sup_comm (Z ⊓ _)] at this

omit [Sheaves Ω] in
include W in
theorem excess_add_excess_le₂ {M N : Ω.Sub ι} (m : T ∈ v.frames) (d : v.Div E) (d' : v.Div B) (j : Disjoint E B) (b : Bdl Y) (o : On T.sitesᶜ Y)
    (l : (T.K E).pow ι ≤ M) (l' : (T.K B).pow ι ≤ N) :
    exc (v.Γ T Y) M + exc (v.Γ T Y) N ≤ exc (v.Γ T Y) (M ⊓ N) + T.unit * v.h1 Y (T.width - (E + B).mass) := by
  have r {E} (d : v.Div E) : rk (v.Γ T Y ⊓ (T.K E).pow ι) = T.unit * v.h0 Y (T.width - E.mass) :=
    v.Γ_sub m (dom W o) d ▸ v.rk_Γ (v.sub_mem m d) (dom W o)
  have r₀ := v.rk_Γ m (dom W o)
  generalize v.Γ T Y = S at r r₀ ⊢
  have a := rk_sup_add_inf (S ⊓ M) (S ⊓ N)
  have a' := rk_sup_add_inf (S ⊓ (T.K E).pow ι) (S ⊓ (T.K B).pow ι)
  have c := rk_mono (sup_le_sup (inf_le_inf_left S l) (inf_le_inf_left S l'))
  rw [← inf_inf_distrib_left] at a a'
  rw [show (T.K E).pow ι ⊓ (T.K B).pow ι = (T.K (E + B)).pow ι by ext; simp [T.K_add j, forall_and], r d, r d', r (d.add d')] at a'
  have p := mul_le_mul_of_nonneg_left (add_le_add (h1_nonneg W b (T.width - E.mass)) (h1_anti W b (sub_le_self T.width B.mass_nonneg))) T.unit_pos.le
  simp only [excess_eq_rank_sub_rank_inf₂, Curve.Var.h1, Divisor.mass_add] at p a' ⊢; linarith

theorem markedHeight_eq_add_sum_length [Fintype κ] {E : κ → Divisor G P} {Z : κ → Ω.Sub ι} (d : ∀ k, v.Div (E k)) (j : Pairwise (Disjoint on E)) (c : ∀ k, v.const (Z k))
    (b : Bdl Y) : v.htm (.range fun k => (E k, Z k)) Y = v.ht Y + ∑ k, len (sheaf Y) (sheaf (Z k) ⊔ (ideal (W.div (E k))).pow ι) := by
  refine eq_of_abs_sub_nonpos (le_of_h1 (W.bdl_iff.1 b) (2 * Fintype.card κ + 1) fun w => ?_)
  obtain ⟨R, r, o⟩ := exists_on_family fun k : Option κ => k.elim Y Z
  obtain ⟨T, m, e, dis⟩ := v.exists_frame (max w 0 + (∑ k, E k).mass) r
  have o' (k) : On T.sitesᶜ (Z k) := On.compl (o (some k)) dis
  replace o : On T.sitesᶜ Y := On.compl (o none) dis
  have le (k) : E k ≤ ∑ k, E k := Finset.single_le_sum (by simp) (by simp)
  have small {A} (l : A ≤ ∑ k, E k) : v.h1 Y (T.width - A.mass) ≤ v.h1 Y w := h1_anti W b (by linarith [Divisor.mass_mono l, le_max_left w 0])
  have k : v.IsMarking (.range fun k => (E k, Z k)) := ⟨Set.finite_range _, Set.forall_mem_range.2 d, Set.forall_mem_range.2 c⟩
  have cost := v.cost_markedHeight_union_sub_h0m_mem_Icc (M := ∅) ⟨by simp, by simp, by simp⟩ k (div_sum d .univ) (by simp) (Set.forall_mem_range.2 le) (W.bdl_iff.1 b) T.width
  simp only [Set.empty_union, v.markedHeight_empty, v.h0m_empty] at cost
  have add (s : Finset κ) : ∑ k ∈ s, T.jets (E k) (v.Γ T Y) (Z k) - exc (v.Γ T Y) (s.inf fun k => T.mark (E k) (Z k)) / T.unit ∈
      Set.Icc 0 (s.card * v.h1 Y w) := by
    induction s using Finset.cons_induction with
    | empty => simp [exc]
    | cons k s n ih =>
      have p := excess_add_excess_le₂ W (M := T.mark (E k) (Z k)) (N := s.inf fun k => T.mark (E k) (Z k)) m (d k) (div_sum d s)
        (Divisor.disjoint_sum_right.2 fun i h => j (by grind)) b o le_sup_left (Finset.le_inf fun i h => le_sup_of_le_left fun x m =>
          Lin.Sub.mem_pow.2 fun j => T.K_anti (Finset.single_le_sum (by simp) h) (Lin.Sub.mem_pow.1 m j))
      have q := div_le_div_of_nonneg_right (excess_inf_le₂ (v.Γ T Y) (T.mark (E k) (Z k)) (s.inf fun k => T.mark (E k) (Z k))) T.unit_pos.le
      replace p := div_le_div_of_nonneg_right p T.unit_pos.le
      have := small (Finset.sum_le_sum_of_subset (f := E) (s.cons k n).subset_univ)
      simp only [add_div, mul_div_cancel_left₀ _ T.unit_pos.ne', Finset.sum_cons, Finset.inf_cons, Finset.card_cons, Nat.cast_succ, Frame.jets] at *
      constructor <;> linarith [ih.1, ih.2]
  have x : exc (v.Γ T Y) (Finset.univ.inf fun k => T.mark (E k) (Z k)) / T.unit = v.h0 Y T.width - v.h0m (.range fun k => (E k, Z k)) Y T.width := by
    rw [div_eq_iff T.unit_pos.ne', mul_comm, mul_sub, ← v.rk_Γ m (dom W o), ← v.rk_Γ_marks k m (Set.forall_mem_range.2 o') (dom W o), marks_range,
      ← inf_assoc, inf_eq_left.2 (v.Γ_le T Y), excess_eq_rank_sub_rank_inf₂]
    congr 3; ext; simp
  have y (k) := len_sub_jets W m (d k) (by linarith [Divisor.mass_mono (le k), le_max_right w 0]) b o (c k) (o' k)
  have y₁ := Finset.univ.sum_nonneg fun k _ => (y k).1
  have y₂ := Finset.univ.sum_le_sum fun k _ => (y k).2.trans (small (le k))
  have a := add .univ
  simp only [x, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at y₁ y₂ a
  rw [abs_le]; constructor <;> linarith [a.1, a.2, cost.1, cost.2.trans (small le_rfl)]

end Maass.Ideals
