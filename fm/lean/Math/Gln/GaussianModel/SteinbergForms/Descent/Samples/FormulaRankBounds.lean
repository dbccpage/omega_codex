import Gln.GaussianModel.SteinbergForms.Descent.Samples.RankEstimate
import Gln.GaussianModel.SteinbergForms.Descent.Samples.DirectSum

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Real Finset
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] {h n s d : ℕ} {γ η μ δ : ℝ} {Z : Set Site}

section
variable {I W : Type} [DecidableEq I] [Fintype W] {f : W → Finset I →o Finset I} {t : W → Ω.Sub Unit} {y : I → Ω.Sub Unit} {l : List I}

theorem size_koszul_gather {G : Cx Ω (Finset I)} (nd : l.Nodup) (e : ∀ w S, ∀ R ⊆ l.toFinset, f w (S \ l.toFinset ∪ R) = f w S \ l.toFinset ∪ R)
    (i : ∀ w S n, Indep (G.sub n (f w S)) (t w)) (o : ∀ w, ∀ k ∈ l, Indep (y k) (t w)) (S) :
    ((gather G f t).koszul y l).size S = ∑ w, (G.koszul y l).size (f w S) * rk (t w) := by
  obtain ⟨B, c, -, sub, H⟩ := exists_koszul nd
  obtain ⟨T, corner, m, iso⟩ := H y
  simp only [size_eq (iso _).some.isQuasi]
  refine (hasSum_size ..).unique ((hasSum_sum fun w _ => (hasSum_size ..).mul_right _).congr_fun fun n => ?_)
  rw [h_gather fun w n => by rw [(iso _).some.sub_eq]; exact Class.map (Apart _) (koszul_mem (o w) (fun _ _ _ => i ..) n)]
  congr! 2 with w
  simp only [Cx.h, Cx.cycles, Cx.bounds, Oper.apply, corner, e _ _ _ (sub _), show T.sub (f w S) = T.sub S by ext; simp [m]]

variable [Preorder W] [DecidableEq W] {U : W →o Set Site} {A : Matrix W W (Op Ω)}

theorem Within.excess_formula_cokernel_le (a : Within U A t) {D : Dg Ω W} (o : D.LiesOn U) :
    exc (Lin.Sub.pi fun w => D.top w ⊓ (t w).pow _) ((operate _ A).image (.pi fun w => D.top w ⊓ (t w).pow _) ⊔ .pi fun w => D.bot w ⊓ (t w).pow _) ≤
      ∑ w, exc (D.top w) (D.bot w) * rk (t w) - D.rank A := by
  have l : (operate _ A).image (.pi fun w => D.top w ⊓ (t w).pow _) ≤ .pi fun w => D.top w ⊓ (t w).pow _ := Lin.Map.image_le_iff.2 fun x m =>
    Lin.Map.mem_preimage.2 <| Lin.Sub.mem_pi.2 fun w => ⟨Lin.Sub.mem_pi.1 (Dg.hom_mem D.top_mono (fun j => (o j).1) a.adm x
      (Lin.Sub.mem_pi.2 fun w => (Lin.Sub.mem_pi.1 m w).1)) w, a.mem x w⟩
  have k : D.rank A ≤ exc ((operate _ A).image (.pi fun w => D.top w ⊓ (t w).pow _)) (.pi fun w => D.bot w ⊓ (t w).pow _) :=
    excess_mono₃ (a.image_le o) fun x m => Lin.Sub.mem_pi.2 fun w => (Lin.Sub.mem_pi.1 m w).1
  simp only [← excess_inf_pow₃ (On.indep_compl (o _).1 (a.off _)) (On.indep_compl (o _).2 (a.off _))]
  grw [k, ← excess_pi₂]; simp only [exc, ← sup_assoc, sup_eq_left.2 l]; simp

omit [Fintype W] [DecidableEq W] in
theorem exists_thin {E : Cx Ω W} (z : ∀ j, ∀ n > 0, E.sub n j = ⊥) {X : W → Ω.Sub E.ι} (m : Monotone X) (l : ∀ j, X j ≤ E.sub 0 j) :
    ∃ a b c, ∀ j, Cx.size ⟨E.ι, E.d, fun n j => if n = 0 then X j ⊔ E.bounds 0 j else E.sub n j, E.dd, a, b, c⟩ j ≤ exc (X j) (E.bounds 0 j) + off E j := by
  refine ⟨fun n => by split; exacts [m.sup (E.bounds_mono 0), E.mono n], fun {n j x} h => ?_,
    by filter_upwards [E.bounded, Filter.eventually_cofinite_ne 0] with n a b j using (ite_eq_right b).trans (a j), fun j => ?_⟩
  · by_cases e : n + 1 = 0
    · rw [ite_eq_right (by omega)] at h; rw [ite_eq_left e, ← e, E.bounds_succ]; exact le_sup_right (a := X j) ⟨x, h, rfl⟩
    rw [ite_eq_right e]; refine E.d_mem ?_; split_ifs at h with e
    exacts [e ▸ sup_le (l j) ((E.bounds_le 0 j).trans inf_le_left) h, h]
  refine hasSum_le (fun n => ?_) (hasSum_size _ j) ((hasSum_ite_eq 0 _).add (hasSum_off E j))
  obtain e | rfl | e := lt_trichotomy n 0
  · simp [Cx.h, Cx.cycles, Cx.bounds, e.ne, show n - 1 ≠ 0 by omega]
  · simpa using! (excess_mono₃ (inf_le_left (b := ker E.d)) le_rfl).trans (excess_sup_self₇ (X j) (E.bounds 0 j)).le
  · exact Cx.h_le_rk.trans (by simp [e.ne', z j n e, E.h_nonneg])
end

variable {C : CoinSiteAssignment Ω (Coin h n s)} {Y : Diagram Ω (Finset (Coin h n s))} {y : Coin h n s → Ω.Sub Unit} {q : Fin h → Fin n}
  {U : Finset (Fin h × Fin s) →o Set Site} {A : Matrix (Finset (Fin h × Fin s)) (Finset (Fin h × Fin s)) (Op Ω)} {t : Finset (Fin h × Fin s) → Ω.Sub Unit}

variable (q) in
def face (S : Finset (Fin h × Fin s)) : Finset (Coin h n s) →o Finset (Coin h n s) := ⟨fun R => S.map (picked q) ∪ R ∩ unselectedIndices q, fun _ _ l => by dsimp only; gcongr⟩

theorem face_apply (S R) : face (s := s) q S R = S.map (picked q) ∪ R ∩ unselectedIndices q := rfl
theorem face_mono : Monotone (face (s := s) q) := fun _ _ l _ => union_subset_union_left (map_subset_map.2 l)

variable (q) in
abbrev term (T : Finset (Fin h)) (X : Cx Ω (Vertex h n s)) : Cx Ω (Finset (Fin h × Fin s)) :=
  X.comap (⟨q, ·.disjSum T⟩) ((Vertex.of q).monotone.comp (disjSum_mono_left T))

variable (C Y q U Z) in
structure Avoid : Prop where
  spect (S) : Z ⊆ U S
  coins (S) : ∀ k ∈ unselectedIndices q, C.sites k ∪ C.spare k ⊆ U S
  «on» (S R) : On (U S) (Y.top (face q S R)) ∧ On (U S) (Y.bot (face q S R))
  isIn : Y.toTwoTermComplex.In (C.within (On Zᶜ))

namespace Avoid
variable (u : Avoid Z C Y q U)
include u

theorem on_sub (m S R) : On (U S) (Y.toTwoTermComplex.sub m (face q S R)) := isIn_toComplex (Y := Y.comap _ (face q S).mono) (u.on S) m R

theorem of_off {ι : Type} [Finite ι] {X : Ω.Sub ι} {S} (o : On (U S)ᶜ X) (R) : (C.drop (unselectedIndices q)ᶜ).within (On Zᶜ) R X :=
  ⟨(CoinSiteAssignment.cls_drop _).2 fun k m => have := u.coins S k (by simpa using m); ⟨C.fits_of_off (by sites), by sites⟩, On.mono o (by gcongr; exact u.spect S)⟩

theorem isIn_gather (a : Within U A t) : (gather Y.toTwoTermComplex (face q) t).In ((C.drop (unselectedIndices q)ᶜ).within (On Zᶜ)) := fun m R => Class.pi _ fun S =>
  Class.inf _ ⟨(CoinSiteAssignment.cls_drop _).2 fun k i => ((CoinSiteAssignment.cls_iff _).1 (u.isIn m _).1 k).imp_right fun H j => H (by simp at i; simp [face_apply, i, j]), (u.isIn m _).2⟩
    (Class.pow _ (u.of_off (a.off S) R))

theorem acts (a : Within U A t) : Acts A Y.toTwoTermComplex (face q) t := acts_of a face_mono u.on_sub

theorem on_y (r : Reg d μ δ C Y y) (S) {k} (m : k ∈ unselectedIndices q) : On (U S) (y k) := On.mono (On.inl (r.on_y k)) (u.coins S k m)

theorem h_cone_le (r : Reg d μ δ C Y y) (a : Within U A t) {R} (l : R ⊆ unselectedIndices q) : (((u.acts a).ends true).cone.koszul y R.toList).h 0 ∅ ≤
    ∑ S, (Y.restrict y r.pos R).rank (S.map (picked q)) * (Y.unit * μ ^ #R) * rk (t S) -
      ((Y.restrict y r.pos R).comap (·.map (picked q)) fun _ _ => map_subset_map.2).dg.rank A := by
  obtain ⟨z, m, _, i, e⟩ := presents_gather (f := face q) (presents_toComplex Y) fun S R n => On.indep_compl (u.on_sub n S R) (a.off S)
  have p := Presents.cone (im := fun R => (operate _ A).image (.pi fun S => Y.top (face q S R) ⊓ (t S).pow _)) ((u.acts a).ends true)
    (fun R n p => by dsimp only; rw [show Lin.Sub.pi _ = ⊥ from z R n p]; ext; simp +contextual [Lin.Map.mem_graph, funext_iff, eq_comm (a := (0 : Ω.M))]) z i e
    fun R => by
      rw [← operate_map, ← (e R).1]; ext x; rw [Lin.Map.mem_image]
      exact ⟨fun ⟨_, k, e⟩ => ⟨_, (mem_graphComplex.1 k).1, by rw [(mem_graphComplex.1 k).2, ← e]; simp [Acts.ends]⟩,
        fun ⟨v, k, e⟩ => ⟨Sum.elim v x, mem_graphComplex.2 ⟨k, e⟩, by simp [Acts.ends]⟩⟩
  have f (S) {P} (p : P ⊆ R) : face q S P = S.map (picked q) ∪ P := by rw [face_apply, inter_eq_left.2 (p.trans l)]
  have o (S k) (m : k ∈ R) : On (U S) (y k ⊓ Y.top (S.map (picked q) ∪ R.erase k)) := Class.inf _ (u.on_y r S (l m)) (f S (erase_subset k R) ▸ (u.on S _).1)
  have b (S) := f S le_rfl ▸ u.on S R
  let D := ((Y.restrict y r.pos R).comap (Finset.map (picked q)) fun _ _ => map_subset_map.2).dg
  have := a.excess_formula_cokernel_le (D := D) fun S => ⟨(b S).1, Class.sup _ (b S).2 (Class.finsetSup _ (o S))⟩
  rw [(p.koszul y R.nodup_toList).h_eq]; simp only [toList_toFinset, empty_union, f _ le_rfl, f _ (erase_subset _ R)]
  refine (le_trans (excess_mono₃ le_rfl (sup_le (le_sup_right.trans le_sup_left) ?_)) this).trans_eq (by
    congr! 3; exact (div_mul_cancel₀ _ (Y.restrict y r.pos R).unit_pos.ne').symm)
  have k (S) := (sup_inf_pow (On.indep_compl (b S).2 (a.off S)) (On.indep_compl (Class.finsetSup _ (o S)) (a.off S))).trans
    (congrArg _ (finsetSup_inf_pow fun k m => On.indep_compl (o S k m) (a.off S)))
  refine (congrArg Lin.Sub.pi (funext k)).trans_le ?_
  rw [pi_sup, pi_finsetSup]; exact sup_le_sup le_sup_left (sup_mono_fun fun k _ x => by simp +contextual [Unique.forall_iff])

variable [Complete Ω] [IsRich Ω] {B : FreeIntComplex} {ω : Oper Ω B (Finset (Coin h n s)) (Vertex h n s)}

theorem on_oper (H : CubeSample γ η Z C ω) (S v) : On (U S) (ω.sub ⟨q, v⟩) :=
  On.mono (H.on_sub _) (Set.union_subset (u.spect S) (Set.iUnion₂_subset fun k m => Set.subset_union_left.trans (u.coins S k m)))

theorem indep (H : CubeSample γ η Z C ω) (a : Within U A t) (v S m) : Indep ((ω.act (Y.toTwoTermComplex.comap (face q S) (face q S).mono)).sub m ⟨q, v⟩) (t S) :=
  On.indep_compl (Class.inf _ (Class.right _ (u.on_oper H S v)) (Class.inter _ fun _ => Class.comap _ (u.on_sub ..))) (a.off S)
end Avoid

variable [Complete Ω] [IsRich Ω] {B : FreeIntComplex} {ω : Oper Ω B (Finset (Coin h n s)) (Vertex h n s)}

theorem CubeSample.face (H : CubeSample γ η Z C ω) (G : Cx Ω _) (S T) :
    (ω.act (G.comap (face q S) (face q S).mono)).cycles 0 ⟨q, disjSum ∅ T⟩ = (term q T (ω.act G)).cycles 0 S ∧
      (ω.act (G.comap (face q S) (face q S).mono)).bounds 0 ⟨q, disjSum ∅ T⟩ = (term q T (ω.act G)).bounds 0 S := by
  obtain ⟨c, l, e⟩ := H.corner
  simp [Cx.cycles, Cx.bounds, Oper.apply, e, H.sub_eq q S, face_apply, low, inter_eq_left.2 (l _ _), -empty_disjSum]

theorem Avoid.le_cone (u : Avoid Z C Y q U) (H : CubeSample γ η Z C ω) (a : Within U A t) (T) : ∑ S, (ω.act Y.toTwoTermComplex).h 0 ⟨q, disjSum S T⟩ * rk (t S) ≤
    (ω.act ((u.acts a).ends true).cone).h 0 ⟨q, disjSum ∅ T⟩ + (term q T (ω.act Y.toTwoTermComplex)).dg.rank A := by
  have := (u.acts a).le_cone (u.indep H a (disjSum ∅ T))
  simp only [Cx.h, H.face] at this; exact this

theorem Avoid.exists_image (u : Avoid Z C Y q U) (H : CubeSample γ η Z C ω) (a : Within U A fun _ => ⊤) (T) : ∃ G : Cx Ω _, G.In ((C.drop (unselectedIndices q)ᶜ).within (On Zᶜ)) ∧
    (∀ R, G.size R ≤ (Y.comap (face q · R) fun _ _ l => face_mono l R).dg.rank A) ∧ (term q T (ω.act Y.toTwoTermComplex)).dg.rank A ≤ (ω.act G).h 0 ⟨q, disjSum ∅ T⟩ := by
  obtain ⟨z, m, _, -, e⟩ := presents_gather (f := face q) (t := fun _ => ⊤) (presents_toComplex Y) (by simp)
  obtain ⟨p₁, p₂, p₃, size⟩ := exists_thin z (X := fun R => (operate _ A).image ((gather Y.toTwoTermComplex (face q) fun _ => ⊤).sub 0 R))
    (fun _ _ l => Lin.Map.image_mono _ (Cx.mono _ _ l)) fun R => Lin.Map.image_le_iff.2 fun _ k => Lin.Map.mem_preimage.2 (u.acts a k)
  refine ⟨⟨_, _, _, Cx.dd _, p₁, p₂, p₃⟩, fun k R => ?_, fun R => (size R).trans ?_, ?_⟩
  · have g := u.isIn_gather a; dsimp only; split; swap; exact g k R
    exact Class.sup _ (Class.relImage _ (Class.HasMap.left (Twigs.hasMap_mat fun _ _ => u.of_off (a.adm _ _).2 R)) (g 0 R)) (g.bounds 0 R)
  · grw [off_gather fun _ => off_toComplex_eq_zero .., (e R).1, (e R).2, operate_map, excess_map_le₃]; simp; rfl
  have := rank_le_image (T := ω) (j := ⟨q, disjSum ∅ T⟩) (u.acts a) (fun _ S => On.indep_compl (u.on_oper H S _) (a.adm _ S).2) p₁ p₂ p₃
  simp only [H.face] at this; exact this

theorem CubeSample.h_drop_le (H : CubeSample γ η Z C ω) (l : η ≤ δ * C.unit univ) {G : Cx Ω _} (g : G.In ((C.drop (unselectedIndices q)ᶜ).within (On Zᶜ))) {x : ℝ}
    (u : ∀ R, G.size R ≤ x * C.unit (R ∩ unselectedIndices q)) (T) : (ω.act G).h 0 ⟨q, disjSum ∅ T⟩ ≤
      deg ((cond (C.drop (unselectedIndices q)ᶜ)).at (vertex (.refl _) γ (unselectedIndices q) T) ∅) (obj _ G) 0 + δ * (Fintype.card (Finset (Coin h n s)) * x) := by
  have := (sum_le_error (s := {0}) ..).trans (H.near (H.disjoint.mono_right all_drop) g ⟨q, disjSum ∅ T⟩ (agree_drop disjoint_compl_right))
  simp only [sum_singleton, low, form, toLeft_disjSum, toRight_disjSum, map_empty, unit_empty, div_one] at this
  refine sub_le_iff_le_add'.1 ((le_of_abs_le this).trans ((mul_le_mul_of_nonneg_right l (CoinSiteAssignment.size_nonneg ..)).trans ?_))
  rw [mul_assoc, CoinSiteAssignment.size, mul_sum, ← card_univ, ← nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun R _ => ?_) (pos_of_mul_pos_left (H.err_pos.trans_le l) (C.unit_pos _).le).le
  have p := nonneg_of_mul_nonneg_left ((G.size_nonneg R).trans (u R)) (C.unit_pos _)
  have := C.unit_pos univ; have := C.unit_pos (R ∩ unselectedIndices q)
  grw [← mul_div_assoc, unit_drop, div_le_iff₀ (C.unit_pos R), u, mul_comm, mul_assoc, show C.unit R = C.unit _ * C.unit _ from (prod_inter_mul_prod_sdiff R (unselectedIndices q) _).symm]
  gcongr; exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun k _ => (C.μ_pos k).le) fun k _ _ => C.μ_le k

variable (Ω n) in
theorem Slow.exists_lower (S : Slow γ h s d) : ∃ M > 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {Y y μ δ η Z B q U A t} {ω : Oper Ω B _ _} (r : Reg d μ δ C Y y),
    CubeSample γ η Z C ω → η ≤ δ * C.unit univ → Avoid Z C Y q U → Within U A t → ∀ T,
      ∑ R, chance d γ (unselectedIndices q) R T * (((Y.restrict y r.pos R).comap (·.map (picked q)) fun _ _ => map_subset_map.2).dg.rank A / μ ^ #R) ≤
        (term q T (ω.act Y.toTwoTermComplex)).dg.rank A + M * (δ * Y.unit * ∑ S, μ ^ #S * rk (t S)) := by
  have := @reach_pos h n s γ; have := @loss_pos h n s
  obtain ⟨M, _, est⟩ := S.exists_estimate Ω n
  refine ⟨M + reach h n s γ * (2 * loss h n s) + Fintype.card (Finset (Coin h n s)) * (2 * (1 + Fintype.card (Coin h n s)) ^ d), by positivity,
    fun {C Y y μ δ η Z B q U A t ω} r H l u a T => ?_⟩
  have pμ := r.pos; have pδ := r.err_pos; have := Y.unit_pos
  have pt : 0 ≤ ∑ S, μ ^ #S * rk (t S) := sum_nonneg fun _ _ => mul_nonneg (by positivity) (rk_nonneg _)
  have e := u.isIn_gather a
  have g := isIn_graphComplex (A := A) e fun R _ _ => u.of_off (a.adm _ _).2 R
  have c := g.cone e ((u.acts a).ends true)
  have size {R} (l : R ⊆ unselectedIndices q) := size_koszul_gather (G := Y.toTwoTermComplex) (f := face q) (y := y) R.nodup_toList
    (fun S P V v => by rw [toList_toFinset] at v ⊢; ext k; have := @l k; have := @v k; simp [face_apply] at *; grind)
    (fun S R n => On.indep_compl (u.on_sub n S R) (a.off S)) fun S k m => On.indep_compl (u.on_y r S (l (by simpa using m))) (a.off S)
  have sec {R} (l : R ⊆ unselectedIndices q) (k) (m : k ∈ R.toList) : rk (y k) = (C.drop (unselectedIndices q)ᶜ).μ k ∧ On ((C.drop (unselectedIndices q)ᶜ).sites k) (y k) := by
    simp [r.rk_y, r.μ_eq, r.on_y, mem_unselectedIndices.1 (l (mem_toList.1 m))]
  have x₁ := S.deg_le (P := unselectedIndices q) (T := T) (cond _) (E := obj (C.drop (unselectedIndices q)ᶜ) ((u.acts a).ends true).cone)
    (x := 2 * (loss h n s * (δ * Y.unit) * ∑ S, μ ^ #S * rk (t S))) (by positivity) fun R l big => by
      have := mass_delta_le_size (S := ∅) R.nodup_toList (by simp) (sec l) (in_cls e)
      rw [toList_toFinset, size l, union_empty, unit_drop, unit_eq r.μ_eq] at this
      grw [Angles.mass_le _ (tri_obj _ (in_cls g) (in_cls e)).next, mass_shift, obj, obj, (u.acts a).isQuasi.cl_eq (in_top (in_cls g)) (in_top (in_cls e)), ← two_mul, this]
      gcongr; rw [div_le_iff₀ (by positivity), mul_sum, sum_mul]; refine sum_le_sum fun S _ => ?_
      have := r.small (S := S.map (picked q)) (.mono_right l (by simp +contextual [disjoint_left])) big
      rw [face_apply, empty_inter, union_empty]; rw [card_map] at this; linarith [mul_le_mul_of_nonneg_right this (rk_nonneg (t S))]
  have x₂ := H.h_drop_le l c (x := 2 * ((1 + Fintype.card (Coin h n s)) ^ d * Y.unit * ∑ S, μ ^ #S * rk (t S))) (fun R => by
    have := size (empty_subset _) R; rw [toList_empty] at this; simp only [koszul_nil] at this
    grw [Cx.Hom.size_cone_le, size_eq (u.acts a).isQuasi, ← two_mul, this, mul_assoc 2]; gcongr; rw [mul_sum, sum_mul]; refine sum_le_sum fun S _ => ?_
    have := rk_nonneg (t S)
    grw [r.size_le, face_apply, card_union_of_disjoint (by simp +contextual [disjoint_left]), card_map, unit_eq r.μ_eq]; exact le_of_eq (by ring)) T
  have x₃ := sum_le_sum fun R (_ : R ∈ univ) => show chance d γ (unselectedIndices q) R T * deg ((cond _).at (delta R) ∅) (obj (C.drop (unselectedIndices q)ᶜ) ((u.acts a).ends true).cone) 0 ≤
      chance d γ (unselectedIndices q) R T * (∑ S, (Y.restrict y r.pos R).rank (S.map (picked q)) * Y.unit * rk (t S) -
        ((Y.restrict y r.pos R).comap (·.map (picked q)) fun _ _ => map_subset_map.2).dg.rank A / μ ^ #R) by
    by_cases z : chance d γ (unselectedIndices q) R T = 0; simp only [z, zero_mul, le_rfl]
    have := deg_delta_le (S := ∅) R.nodup_toList (by simp) (sec (chance_ne z).1) (in_cls c) 0
    grw [toList_toFinset, union_empty, unit_drop, unit_eq r.μ_eq, u.h_cone_le r a (chance_ne z).1, sub_div, sum_div] at this
    exact mul_le_mul_of_nonneg_left (this.trans_eq (by congr! 2; field)) S.chance_mem.1
  have x₄ := sum_le_sum fun S (_ : S ∈ univ) => mul_le_mul_of_nonneg_right
    (abs_le.1 (est r H (l.trans (mul_le_of_le_one_right pδ.le unit_le_one)) u.isIn ⟨q, disjSum S T⟩)).1 (rk_nonneg (t S))
  simp only [low, toLeft_disjSum, toRight_disjSum, sub_mul, sum_sub_distrib, neg_mul, sum_neg_distrib, sum_mul, mul_assoc] at x₄
  rw [sum_comm] at x₄; simp only [← mul_sum] at x₄; simp only [mul_sub, sum_sub_distrib, mul_assoc] at x₃
  linear_combination x₁ + x₂ + x₃ + x₄ + u.le_cone H a T

variable (Ω h n s) in
theorem exists_upper (p : 0 < γ) : ∃ M > 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {Y η Z B q U} {ω : Oper Ω B _ _}, CubeSample γ η Z C ω → η ≤ 1 * C.unit univ →
    Avoid Z C Y q U → ∀ A ∈ adm U, ∀ T, (term q T (ω.act Y.toTwoTermComplex)).dg.rank A ≤
      M * ∑ R with ∀ k, picked q k ∉ R, (Y.comap (·.map (picked q) ∪ R) fun _ _ l => union_subset_union_left (map_subset_map.2 l)).dg.rank A / C.unit R := by
  obtain ⟨M, _, big⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun P => Filter.eventually_all.2 fun T =>
    Filter.eventually_ge_atTop (∑ R, ((vertex (.refl (Coin h n s)) γ P T).on ∅ R).1))).exists
  refine ⟨M + Fintype.card (Finset (Coin h n s)), by positivity, fun {C Y η Z B q U ω} H l u A a T => ?_⟩
  replace a := within_top a
  generalize ex : ∑ R with ∀ k, picked q k ∉ R, _ / C.unit R = x
  have px : 0 ≤ x := ex ▸ sum_nonneg fun R _ => div_nonneg (exc_nonneg ..) (C.unit_pos R).le
  obtain ⟨G, g, size, rank⟩ := u.exists_image H a T
  have k (R) : G.size R ≤ x * C.unit (R ∩ unselectedIndices q) := by
    grw [size, ← div_le_iff₀ (C.unit_pos _), ← ex]
    exact single_le_sum (f := fun R => (Y.comap (·.map (picked q) ∪ R) fun _ _ l => union_subset_union_left (map_subset_map.2 l)).dg.rank A / C.unit R)
      (fun R _ => div_nonneg (exc_nonneg ..) (C.unit_pos R).le) (by simp)
  have st := stable_on (isHeavy_vertex_of_pos (.refl (Coin h n s)) (unselectedIndices q) T p).stable ∅
  grw [rank, H.h_drop_le l g k, deg, h_le_mass, Conditions.at, mass_cond (in_cls g) st, CoinSiteAssignment.mass_le st (in_cls g), one_mul, add_mul, ← big (unselectedIndices q) T, sum_mul]
  gcongr ∑ R, ?_ + _ with R
  simp only [on, vertex_coins, map_refl, empty_sdiff, sdiff_eq_empty_iff_subset, unit_drop]; split_ifs with r; swap; simp
  gcongr; rw [div_le_iff₀ (C.unit_pos R)]; simpa [inter_eq_left.2 r] using k R

end SteinbergForms.Descent.Sample
