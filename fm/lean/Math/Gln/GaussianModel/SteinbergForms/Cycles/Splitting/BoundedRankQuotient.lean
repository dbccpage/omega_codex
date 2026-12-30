import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Flags
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.MayerVietoris

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {I J C : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] {ε δ : ℝ}
set_option linter.unusedSectionVars false

theorem excess_finsetSup_le₃ {m : Type} [Finite m] (s : Finset C) (A : C → Ω.Sub m) (B) : exc (s.sup A) B ≤ ∑ a ∈ s, exc (A a) B := by
  induction s using cons_induction with
  | empty => simp [excess_eq_zero₂.2]
  | cons a s _ ih => grw [sup_cons, sum_cons, excess_sup_le₂, ih]

theorem finsetInf_inf_sup {Z : C → Set Site} {A B : C → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (Z i) (Z j)) (a : ∀ i, On (Z i) (A i))
    (b : ∀ i, On (Z i) (B i)) {s t : Finset C} (l : t ⊆ s) : s.inf A ⊓ t.sup B ≤ t.sup (s.inf A ⊓ B ·) := by
  classical
  induction t using cons_induction with
  | empty => simp
  | cons i t n ih =>
    have := inf_sup_le' (a i) (b i) (Class.finsetInf (s := s.erase i) _ fun j h => On.compl (a j) (d (by grind)))
      (Class.finsetSup (s := t) _ fun j h => On.compl (b j) (d (by grind)))
    rw [← inf_insert, insert_erase (cons_subset.1 l).1] at this
    rw [sup_cons, sup_cons]
    refine this.trans (sup_le_sup ?_ (ih (cons_subset.1 l).2))
    rw [inf_right_comm, ← inf_insert, insert_erase (cons_subset.1 l).1]

variable (Ω J) in
structure Fan extends Flags Ω J where
  (V B : Ω.Sub Unit)
  tie : J → Ω.Sub Unit
  on_V (j) : On (sites j)ᶜ V
  on_B (j) : On (sites j)ᶜ B
  on_tie {i j} : i ≠ j → On (sites j)ᶜ (tie i)

namespace Fan
variable (F : Fan Ω J) (x : J → Ω.Sub Unit) (t s : Finset J)

def top : Ω.Sub Unit := F.V ⊓ F.corner x s
def bot : Ω.Sub Unit := F.B ⊔ s.sup F.tie
def rel : Ω.Sub Unit := F.bot s ⊔ t.sup (F.top x s ⊓ F.one ·)

def coh (P : ℕ → Prop) : ℝ := (cube J).coh (Cube.sum (F.top F.two)) (Cube.sum F.bot) P

def comap (e : I ↪ J) : Fan Ω I := ⟨F.toFlags.comap e, F.V, F.B, F.tie ∘ e, fun _ => F.on_V _, fun _ => F.on_B _, fun n => F.on_tie (e.injective.ne n)⟩

variable {x t s}

theorem top_mono : Monotone (F.top F.two) := fun _ _ l => inf_le_inf_left _ (F.corner_mono F.two_le l)
theorem bot_mono : Monotone F.bot := fun _ _ l => sup_le_sup_left (sup_mono l) _
theorem rel_mono : Monotone (F.rel F.two t) := fun _ _ l => sup_le_sup (F.bot_mono l) (sup_mono_fun fun _ _ => inf_le_inf_right _ (F.top_mono l))
theorem rel_le : F.rel x t s ≤ F.bot s ⊔ F.top x s := sup_le_sup_left (Finset.sup_le fun _ _ => inf_le_left) _

theorem on_bot (d : Disjoint s t) : On (F.away t) (F.bot s) :=
  F.on_away fun j m => Class.sup _ (F.on_B j) (Class.finsetSup _ fun _ k => F.on_tie (d.forall_ne_finset k m))

theorem on_top (d : Disjoint s t) : On (F.away t) (F.V ⊓ s.inf F.space) :=
  Class.inf _ (F.on_away fun j _ => F.on_V j) (Class.finsetInf _ fun j m => F.on_far (disjoint_left.1 d m) (F.on_space j))

theorem inf_rel {u Q} (d : Disjoint s u) (o : On (F.away u) Q) (h : ∀ j, On (F.sites j) (x j)) (e : F.top x s = Q ⊓ u.inf x) :
    F.top x s ⊓ F.rel x t s = F.top x s ⊓ (F.bot s ⊔ (t \ u).sup (Q ⊓ F.one ·) ⊔ (t ∩ u).sup F.one) := by
  rw [rel, e]
  refine le_antisymm (inf_le_inf_left _ ?_) (le_inf inf_le_left ?_)
  · rw [sup_assoc]; nth_rw 1 [← sdiff_union_inter t u]; rw [sup_union]; gcongr <;> simp
  have k (j) (m : j ∈ t \ u) := Class.inf _ o (F.on_far (mem_sdiff.1 m).2 (F.on_one j))
  refine (inf_sup_le' o (Class.sup _ (F.on_bot d) (Class.finsetSup _ k)) (F.on_inf h) (F.on_sup inter_subset_right)).trans (sup_le ?_ ?_)
  · rw [inf_assoc, Indep.sup_inf (On.indep_compl (F.on_bot d) (F.on_inf h)) (On.indep_compl (Class.finsetSup _ k) (F.on_inf h))]
    refine inf_le_right.trans (sup_le_sup inf_le_left ((isProduct_inf.finsetSup fun j m => On.indep_compl (k j m) (F.on_inf h)).trans_le ?_))
    exact Finset.sup_le fun j m => le_sup_of_le (mem_sdiff.1 m).1 (inf_right_comm ..).le
  have key (r) (l : r ⊆ u) : u.inf x ⊓ r.sup F.one ≤ r.sup (u.inf x ⊓ F.one ·) := finsetInf_inf_sup F.apart h F.on_one l
  rw [inf_assoc]
  refine le_sup_of_le_right ((inf_le_inf_left Q (key _ inter_subset_right)).trans ((isProduct_inf.flip.finsetSup fun j m =>
    On.indep_compl o (Class.inf _ (F.on_inf h) (F.on_near (mem_inter.1 m).2 (F.on_one j)))).trans_le ?_))
  exact Finset.sup_le fun j m => le_sup_of_le (mem_inter.1 m).1 (inf_assoc ..).ge

theorem cut_eq : cut (F.top F.one) F.bot s t = F.rel F.one t s := by simp only [cut, rel, top, F.corner_erase (F.one_le.trans F.two_le), inf_assoc]

theorem quotRank_rel_eq_quotRank_cut : exc (F.top F.two s) (F.rel F.two univ s) = exc (F.top F.one s) (cut (F.top F.one) F.bot s s) := by
  have d := disjoint_compl_right (a := s)
  have o : On (F.away sᶜ) (F.bot s ⊔ s.sup (F.V ⊓ s.inf F.space ⊓ F.one ·)) :=
    Class.sup _ (F.on_bot d) (Class.finsetSup _ fun j m => Class.inf _ (F.on_top d) (F.on_far (by simpa) (F.on_one j)))
  rw [cut_eq, excess_congr_inf (F.inf_rel d (F.on_top d) F.on_two (inf_assoc ..).symm), excess_congr_inf (F.inf_rel d (F.on_top d) F.on_one (inf_assoc ..).symm)]
  simp only [top, Flags.corner, ← inf_assoc, sdiff_compl, inf_eq_inter, univ_inter, inter_self, inter_compl]
  rw [excess_inf_sup_eq_mul₅ (F.on_top d) o (F.on_inf F.on_two) (F.on_sup le_rfl), excess_inf_sup_eq_mul₅ (F.on_top d) o (F.on_inf F.on_one) (F.on_sup (empty_subset _)), F.quotRank_inf_two_sup_one_eq_prod,
    sup_empty, excess_bot₂, F.rk_inf_one]

variable (reg : Regular (F.top F.one) F.bot δ) (pos : 0 ≤ δ)
include reg

theorem defect_le {c} (n : c ∉ s) (k : c ∉ t) :
    exc (F.top F.two s ⊓ F.one c ⊓ F.rel F.two t (insert c s)) (F.rel F.two t s) ≤ 2 ^ Fintype.card J * δ := by
  set u := (insert c s)ᶜ
  have d' : Disjoint (insert c s) u := disjoint_compl_right
  have d := d'.mono_left (subset_insert ..)
  have far {X} := F.on_far (X := X) (show c ∉ u by simp [u])
  have e (x) : F.top x s = F.V ⊓ s.inf F.space ⊓ x c ⊓ u.inf x := by simp only [top, F.corner_of_notMem n, inf_assoc, u]
  have lo {x t} (h) := F.inf_rel (x := x) (t := t) d (Class.inf _ (F.on_top d) (far (h c))) h (e x)
  have hi {x t} (h) := F.inf_rel (x := x) (t := t) d' (F.on_top d') h (inf_assoc ..).symm
  have q := Class.inf _ (F.on_top d) (far (F.on_one c))
  have o {s Q} (d : Disjoint s u) (q : On (F.away u) Q) : On (F.away u) (F.bot s ⊔ (t \ u).sup (Q ⊓ F.one ·)) :=
    Class.sup _ (F.on_bot d) (Class.finsetSup _ fun j m => Class.inf _ q (F.on_far (mem_sdiff.1 m).2 (F.on_one j)))
  have key {X Y} (x y) := quotRank_inf_sup_eq_mul (X := X) (Y := Y) q (o d q) (o d' (F.on_top d')) x y <| sup_le_sup (F.bot_mono (subset_insert ..)) <|
    sup_mono_fun fun _ _ => inf_le_inf_right _ (by rw [inf_insert]; exact fun v h => ⟨h.1.1, F.two_le c (F.one_le c h.2), h.1.2⟩)
  have one : F.top F.two s ⊓ F.one c = F.V ⊓ s.inf F.space ⊓ F.one c ⊓ u.inf F.two := by
    rw [e, inf_right_comm, inf_assoc _ (F.two c), inf_eq_right.2 (F.one_le c)]
  refine (excess_le_of_inf (le_inf (inf_le_left.trans one.le) ?_) ?_).trans ((key (F.on_inf F.on_two) (F.on_sup (inter_subset_right (s₁ := t)))).trans_le ?_)
  · exact fun v h => ((hi F.on_two).le ⟨F.top_mono (subset_insert ..) h.1.1, h.2⟩).2
  · exact (inf_le_inf (inf_le_left.trans inf_le_left) (by gcongr; exact F.one_le c)).trans ((lo F.on_two).ge.trans inf_le_right)
  grw [excess_le_rk₂ (u.inf F.two), F.rk_inf_two, mul_left_comm, ← F.rk_inf_one, ← excess_bot₂, ← key (F.on_inf F.on_one) (Class.bot _)]
  rotate_left; · simp
  · simp
  refine mul_le_mul_of_nonneg_left (.trans ?_ (reg s (t \ u) c (fun j m => (mem_insert.1 (notMem_compl.1 (mem_sdiff.1 m).2)).resolve_left
    (ne_of_mem_of_not_mem (mem_sdiff.1 m).1 k)) n)) (by positivity)
  have lo := lo (t := t \ u) F.on_one; have hi := hi (t := t \ u) F.on_one
  rw [Finset.sdiff_idem, sdiff_inter_self, sup_empty] at lo hi
  rw [cut_eq, cut_eq, ← e]
  exact excess_le_of_inf (fun v h => ⟨h.1, (hi.ge ⟨⟨h.1.1, F.corner_mono (F.one_le.trans F.two_le) (subset_insert ..) h.1.2⟩, h.2⟩).2⟩)
    fun v h => (lo.le ⟨h.1.1, h.2⟩).2

include pos

theorem coh_rel (e : I ↪ J) : (cube I).coh (Cube.sum fun s => F.rel F.two univ (s.map e)) (Cube.sum fun s => F.rel F.two (univ.map e)ᶜ (s.map e)) ≤
    8 ^ Fintype.card J * δ := by
  have := cubical_cube.coh_cut (A := fun c s _ => F.top F.two (s.map e) ⊓ F.one (e c)) (K := fun t s _ => F.rel F.two (t.map e ∪ (univ.map e)ᶜ) (s.map e))
    (fun _ _ _ l => F.rel_mono (map_subset_map.2 l.1)) (fun c t s _ => by
      simp only [rel, top, map_insert, insert_union, sup_insert, map_erase, F.corner_erase F.two_le, inf_assoc, inf_eq_right.2 (F.one_le _)]; ac_rfl)
    (by positivity) (fun c t s _ a b => map_insert e c s ▸ F.defect_le reg (by simpa) (by simpa)) univ
  simp only [union_compl, map_empty, empty_union, card_univ, Fintype.card_finset] at this
  have l := Nat.pow_le_pow_right two_pos (Fintype.card_le_of_embedding e)
  have k := Nat.mul_le_mul_right (2 ^ Fintype.card J) (Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans l) l)
  simp only [← mul_assoc, ← mul_pow] at this k
  exact this.trans (mul_le_mul_of_nonneg_right (mod_cast k) pos)

omit reg pos in
theorem top_map (e : I ↪ J) (s) : F.top F.two (s.map e) = (F.comap e).top (F.comap e).two s ⊓ (univ.map e)ᶜ.inf F.two ∧
    On (F.away (univ.map e)ᶜ) ((F.comap e).top (F.comap e).two s) ∧ Disjoint (s.map e) (univ.map e)ᶜ := by
  refine ⟨?_, Class.inf _ (F.on_away fun j _ => F.on_V j) (Class.inf _ (Class.finsetInf _ fun j _ => F.on_far (by simp) (F.on_space (e j)))
    (Class.finsetInf _ fun j _ => F.on_far (by simp) (F.on_two (e j)))), disjoint_compl_right.mono_left (by simp)⟩
  rw [top, Flags.corner, show (s.map e)ᶜ = sᶜ.map e ∪ (univ.map e)ᶜ by ext; have := e.injective; simp; grind, inf_union, inf_map, inf_map]
  simp only [top, Flags.corner, inf_assoc, comap, Flags.comap]

theorem coh_map (e : I ↪ J) (P) : (cube I).coh (Cube.sum fun s => F.top F.two (s.map e)) (Cube.sum fun s => F.rel F.two univ (s.map e)) P ≤
    8 ^ Fintype.card J * δ + (F.comap e).coh P * ∏ j ∈ (univ.map e)ᶜ, F.w j := by
  have sub {A : Finset J → Ω.Sub Unit} (m : Monotone A) := isSub_cube (A := fun s => A (s.map e)) fun _ _ l => m (map_subset_map.2 l)
  choose eq o d using F.top_map e
  have l (s) : F.rel F.two (univ.map e)ᶜ s ≤ F.rel F.two univ s := sup_le_sup_left (sup_mono (subset_univ _)) _
  have k (s) : F.rel F.two univ s ≤ F.rel F.two (univ.map e)ᶜ s ⊔ F.top F.two s := F.rel_le.trans (sup_le_sup_right le_sup_left _)
  refine ((cube I).coh_quotient (sum_mono fun _ => l _) ((sum_mono fun _ => k _).trans_eq sum_sup) (sub F.top_mono) (sub F.rel_mono) (sub F.rel_mono)).trans
    (add_le_add (F.coh_rel reg pos e) ?_)
  have b (s) : F.bot (s.map e) = (F.comap e).bot s := by simp only [bot, sup_map, comap]
  have := (cube I).coh_mul (P := P) (isSub_cube (F.comap e).top_mono) (isSub_cube (F.comap e).bot_mono) (class_sum _ o)
    (class_sum _ fun s => by rw [← b]; exact F.on_bot (d s)) (F.on_inf F.on_two) (F.on_sup le_rfl)
  simp only [← sum_const, ← sum_inf, ← sum_sup, ← eq, F.quotRank_inf_two_sup_one_eq_prod] at this
  refine ((cube I).coh_congr (sub F.top_mono) ?_).trans this
  rw [← sum_inf, ← sum_inf]; refine congrArg _ (funext fun s => ?_)
  exact (F.inf_rel (d s) (o s) F.on_two (eq s)).trans (by simp [b])

theorem excess_cocycle_lift_le (e : I ↪ J) : exc (F.top F.two ∅ ⊓ univ.inf fun i => F.rel F.two univ {e i})
    (F.B ⊔ univ.sup F.one ⊔ F.top F.two ∅ ⊓ univ.inf fun i => F.bot {e i}) ≤ 8 ^ Fintype.card J * δ := by
  have one (v : Finset I → Ω.M) (j) : (cube I).d.app v {j} = v ∅ := by simp [cube, cube_app, filter_singleton]
  have le {t s} : F.rel F.two t s ≤ F.bot s ⊔ F.top F.two s ⊓ t.sup F.one := sup_le_sup_left (Finset.sup_le fun _ m => inf_le_inf_left _ (le_sup m)) _
  refine ((((cube I).nearly_coh ..).le (F.coh_rel reg pos e)).comp (.ofMat ((cube I).d.comp ((mask (· = ∅)).comp (.pull fun _ => ()))))).excess_le_of_nearly fun v h p => ?_
  simp only [Lin.Map.ofMat_apply, Mat.comp_app, funext (mask_app _ _), Mat.pull_app] at p
  obtain ⟨u, a, b⟩ := p (Cube.mem_sum.2 fun s => Along.apply_mem cube_along' fun t ⟨c, m, _⟩ => by
    split_ifs; exacts [F.rel_mono (by simpa) (mem_finsetInf.1 h.2 c (mem_univ c)), by simp]) (by simp) (by simp)
  obtain ⟨y, i, j⟩ := mem_sup_iff.1 (le (Cube.mem_sum.1 a ∅))
  obtain ⟨eq, o, -⟩ := F.top_map e ∅
  have k (i) := F.on_bot (s := {e i}) (t := (univ.map e)ᶜ) (by simp)
  have key (r : Finset I) : v - y ∈ (r.inf fun i => F.bot {e i}) ⊔ (univ.map e)ᶜ.sup F.one := by
    induction r using cons_induction with
    | empty => simp
    | cons c r _ ih =>
      rw [inf_cons, ← pow_unit (Finset.sup ..), inf_sup_pow (On.indep_compl (k c) (F.on_sup le_rfl))
        (On.indep_compl (Class.finsetInf _ fun i _ => k i) (F.on_sup le_rfl)), pow_unit]
      have := add_mem (mem_of (le (Cube.mem_sum.1 b {c})) (sup_le_sup_left inf_le_right _)) (inl (mem_of j (F.bot_mono (by simp))))
      exact Lin.Sub.mem_inf.2 ⟨mem_of_eq this (by ext; simp only [Pi.sub_apply, Pi.add_apply, one]; simp), ih⟩
  have := inf_sup_le' o (Class.finsetInf _ fun i _ => k i) (F.on_inf F.on_two) (F.on_sup le_rfl) ⟨eq.le (sub_mem h.1 i.1), key univ⟩
  rw [inf_right_comm, ← eq, sup_comm] at this
  simpa using add_mem (mem_of this (sup_le_sup_right (inf_le_right.trans (le_sup_of_le_right (a := F.B) (sup_mono (subset_univ _)))) _)) (inl (inr i.2))

theorem nearly_nil [DecidableEq C] (col : J → C) (K : Finset C) {k} (h : (F.comap (.subtype (col · ∈ K))).coh (· = k + 1) ≤ ε * ∏ j : {j // col j ∈ K}, F.w j) :
    Nearly (8 ^ Fintype.card J * δ + ε * ∏ j, F.w j) fun v => v ∈ Cube.sum (F.top F.two) → (cube J).d.app v ∈ nil col (F.rel F.two univ) K (k + 2) →
      ∃ u ∈ Cube.sum (F.top F.two), v - (cube J).d.app u ∈ nil col (F.rel F.two univ) K (k + 1) := by
  let f := OrderEmbedding.subtype (col · ∈ K)
  refine ((((cube _).nearly_coh ..).le ((F.coh_map reg pos f.toEmbedding (· = k + 1)).trans ?_)).comp
    (.ofMat (((cube _).pr (· = k + 1)).comp (.pull (Finset.map f.toEmbedding))))).mono fun v p a b => ?_
  · rw [← prod_mul_prod_compl (univ.map f.toEmbedding), ← mul_assoc, Finset.prod_map]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (F.prod_pos _).le)
  simp only [Lin.Map.ofMat_apply, Mat.comp_app, Mat.pull_app] at p
  obtain ⟨u, i, j⟩ := p (mask_mem _ (Cube.mem_sum.2 fun _ => Cube.mem_sum.1 a _)) (by simp) <| Cube.mem_sum.2 fun s => by
    have := (cube _).pr_app_d_app (P := (· = k + 2)) fun s => v (s.map f.toEmbedding)
    simp only [Nat.add_right_cancel_iff] at this
    rw [← this, Cx.degreeProjection_app, ← cube_map f]
    split_ifs with c; exacts [mem_nil.1 b _ (by simpa) (image_subset_iff.2 (forall_mem_map.2 fun j _ => j.2)), by simp]
  refine ⟨fun s => u (s.subtype _), Cube.mem_sum.2 fun s => F.top_mono ((subtype_map _).le.trans (filter_subset ..)) (Cube.mem_sum.1 i _), mem_nil.2 fun s c l => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ t, Finset.map f.toEmbedding t = s := ⟨_, subtype_map_of_mem (image_subset_iff.1 l)⟩
  have eq (s) : (Finset.map f.toEmbedding s).subtype (col · ∈ K) = s :=
    map_injective f.toEmbedding (subtype_map_of_mem (forall_mem_map.2 fun j _ => j.2))
  simpa only [Pi.sub_apply, cube_map, eq, Cx.degreeProjection_app, cube_deg, (card_map _).symm.trans c, ite_true] using Cube.mem_sum.1 j s

theorem excess_span_le₂ [Fintype C] [DecidableEq C] (col : J → C) (e : 0 ≤ ε) (top : ∀ s, #s = Fintype.card C → exc (F.top F.one s) (cut (F.top F.one) F.bot s s) ≤ δ)
    (h : ∀ K : Finset C, ∀ k < Fintype.card C, (F.comap (.subtype (col · ∈ K))).coh (· = k + 1) ≤ ε * ∏ j : {j // col j ∈ K}, F.w j) :
    exc (F.V ⊓ univ.inf F.two) (F.B ⊔ univ.sup F.one ⊔ univ.sup fun a => F.V ⊓ univ.inf F.two ⊓ ({j | col j = a} : Finset J).inf (F.B ⊔ F.tie ·)) ≤
      2 ^ Fintype.card C * ε * ∏ j, F.w j + ((2 ^ Fintype.card C + Fintype.card C) * 8 ^ Fintype.card J + 2 ^ Fintype.card J) * δ := by
  have := F.prod_pos univ
  have main := quotRank_sup_closed_le F.top_mono F.rel_mono (fun K k l => F.nearly_nil reg pos col K (h K k l)) rfl (by positivity) pos fun s c => F.quotRank_rel_eq_quotRank_cut.trans_le (top s c)
  rw [show F.V ⊓ univ.inf F.two = F.top F.two ∅ by simp [Fan.top, Flags.corner]]
  set Y := F.B ⊔ univ.sup F.one ⊔ univ.sup fun a => F.top F.two ∅ ⊓ ({j | col j = a} : Finset J).inf (F.B ⊔ F.tie ·)
  have one (a) : exc (closed col (F.top F.two) (F.rel F.two univ) {a}) Y ≤ 8 ^ Fintype.card J * δ := by
    refine le_trans (excess_mono₃ (fun v => ?_) (sup_le_sup_left (le_sup_of_le (mem_univ a) fun v => ?_) _)) (F.excess_cocycle_lift_le reg pos (.subtype (col · = a)))
    exacts [by simp [closed], by simp [bot]]
  have zero : F.rel F.two univ ∅ ≤ Y := le_sup_of_le_left (sup_le_sup (by simp [bot]) (sup_mono_fun fun _ _ => inf_le_right))
  grw [excess_triangle₄ _ (F.rel F.two univ ∅ ⊔ univ.sup fun a => closed col (F.top F.two) (F.rel F.two univ) {a}), main, excess_sup_le₂, excess_eq_zero₂.2 zero,
    excess_finsetSup_le₃, sum_le_card_nsmul _ _ _ fun a _ => one a]
  exact le_of_eq (by simp; ring)

end Fan
end SteinbergForms.Cycle.Split
