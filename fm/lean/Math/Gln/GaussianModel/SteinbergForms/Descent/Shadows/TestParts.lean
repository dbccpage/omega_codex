import Gln.GaussianModel.SteinbergForms.Descent.Shadows.BaseChange

noncomputable section
namespace SteinbergForms.Descent.Shadow.Nice
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Kernel Weight

variable {Ω : Lin} [Tensor Ω] {I I' : Type} [DecidableEq I] [Fintype I]
  [DecidableEq I'] [Fintype I'] {w w' : Weight I} {G G' : Cx Ω (Finset I)} {P : Class Ω} {Z : Set Site} {ε : ℝ} {J S₀ : Finset I} {T : Test Ω I} {C : CoinSiteAssignment Ω I}

theorem part_eq (T : Test Ω I) (S) : T.part S = T.sub ⊓ within (T.corner · = S) :=
  le_antisymm (map_le_iff.2 fun x h => by simpa +contextual using ite_mem T (fun _ R => R = S) h) fun x h =>
    ⟨x, h.1, funext fun a => by have := mem_within.1 h.2 a; simp +contextual [this]⟩

theorem mem_of_part (h : ∀ S, P (T.part S)) : P T.sub := by
  convert P.finsetSup (s := univ) fun S _ => h S
  refine le_antisymm (fun x m => ?_) (by simp [part_eq])
  convert sum_mem (t := univ) fun S s => le_sup (f := T.part) s (Lin.Sub.mem_map.2 ⟨x, m, rfl⟩); ext; simp

theorem on_part {K : Kernel Ω I I} {s : I → Form Ω I} (c : K.coins = ∅) (h : P K.sub) {l : List I} (d : l.Nodup) {S} (a : ∀ k ∈ l, k ∉ S → P (s k).sub) :
    P ((K.test s l).sub ⊓ within ((K.test s l).corner · = S)) := by
  induction l generalizing S with
  | nil => exact P.inf h (P.comap P.bot)
  | cons k l H =>
    rw [List.nodup_cons] at d; rw [List.forall_mem_cons] at a
    have n (i) : k ∉ (K.test s l).corner i := fun m => by simpa [c, d.1] using (K.test s l).corner_subset i m
    rw [test_cons]; generalize K.test s l = K at H n
    by_cases m : k ∈ S
    · have e (i) : K.corner i ≠ S ∧ (insert k (K.corner i) = S ↔ K.corner i = S.erase k) :=
        ⟨fun e => n i (e ▸ m), by rw [eq_comm, ← erase_eq_iff_eq_insert m (n i), eq_comm]⟩
      refine Eq.subst (motive := (P ·)) ?_ (P.prod (P.bot (ι := K.κ × (s k).α)) (H d.2 (S := S.erase k) (by clear * - a d; grind)))
      ext; simp [e, funext_iff]; aesop
    · have e (i) : insert k (K.corner i) ≠ S := by rintro rfl; simp at m
      refine Eq.subst (motive := (P ·)) ?_ (P.prod (P.tens (H d.2 a.2) (a.1 m)) (P.bot (ι := K.κ)))
      ext; simp [e, funext_iff]; aesop

theorem h_act_comap (T : Test Ω I) {φ : Finset I → Finset I} (m : Monotone φ) {S S'} (e : ∀ R ⊆ T.coins, φ (S' \ T.coins ∪ R) = S \ T.coins ∪ R) (n) :
    (T.act (G.comap φ m)).h n S' = (T.act G).h n S := by simp only [Cx.h, Cx.cycles, Cx.bounds, e _ (T.corner_subset _)]

theorem off_of_on {ι : Type} [Finite ι] {X : Ω.Sub ι} (o : On (Z ∪ ⋃ k ∈ J, C.sites k) X) {U} (z : Disjoint Z U) (d : ∀ k ∈ J, Disjoint (C.sites k ∪ C.spare k) U) :
    On Uᶜ X := On.compl o (z.union_left (Set.disjoint_iUnion₂_left.2 fun k m => (d k m).mono_left Set.subset_union_left)).symm

theorem isIn_act (o : On (Z ∪ ⋃ k ∈ J, C.sites k) T.sub) (c : T.coins = J) (d : Disjoint Z C.all) {U} (z : Disjoint Z U) (u : Disjoint U C.all)
    (g : G.In (C.within (On Uᶜ))) : (T.act G).In ((C.drop J).within (On Uᶜ)) :=
  T.oper.isIn_act (fun S => ⟨C.cls_drop.2 fun k n =>
    have := off_of_on o (d.mono_right (C.subset_all k)) fun _ m => C.pairwise (ne_of_mem_of_not_mem m n)
    ⟨C.fits_of_off this, fun _ => On.mono this (by simp)⟩, off_of_on o z fun k _ => u.symm.mono_left (C.subset_all k)⟩)
    fun n a S => ⟨C.cls_drop.2 fun k m => (C.cls_iff.1 (g n _).1 k).imp_right fun h s => h (by simp [s, mt (T.corner_subset a ·) (c ▸ m)]), (g n _).2⟩

theorem face_le (d : Disjoint S₀ J) : ∑ S ∈ J.powerset, G.size (S ∪ S₀) / C.unit (S ∪ S₀) ≤ C.size G := by
  rw [← sum_image (f := fun S => G.size S / C.unit S) (g := (· ∪ S₀)) fun _ a _ b e => by
    rw [← union_sdiff_cancel_right (d.symm.mono_left (mem_powerset.1 a)), ← union_sdiff_cancel_right (d.symm.mono_left (mem_powerset.1 b))]; exact congrArg (· \ S₀) e]
  exact sum_le_univ_sum_of_nonneg fun S => div_nonneg (G.size_nonneg S) (C.unit_pos S).le

theorem drop_eq {C' : CoinSiteAssignment Ω I} (a : C.Agree C' J) : C.drop Jᶜ = C'.drop Jᶜ := by
  simp only [CoinSiteAssignment.drop, CoinSiteAssignment.mk.injEq, a.1, mem_compl, ite_not]; simp +contextual [a.2]

variable [Complete Ω] [IsRich Ω]

abbrev faceOf (G : Cx Ω (Finset I')) (f : I ↪ I') (J : Finset I) (S₀ : Finset I') : Cx Ω (Finset I) :=
  G.comap (fun S => (S ∩ J).map f ∪ S₀) fun _ _ l => union_subset_union_left (map_subset_map.2 (inter_subset_inter_right l))

theorem rank_face {C' : CoinSiteAssignment Ω I'} {u : Weight I'} {G : Cx Ω (Finset I')} {S₀} (f : I ↪ I')
    (a : ∀ k ∈ J, C.sites k = C'.sites (f k) ∧ C.spare k = C'.spare (f k) ∧ C.swap k = C'.swap (f k) ∧ C.μ k = C'.μ (f k)) (s : w.IsStable) (s' : u.IsStable)
    (e : ∀ S ⊆ J, u (S.map f) = w S) (d : Disjoint S₀ (J.map f)) (g : G.In ((C'.drop (J.map f)ᶜ).within P)) :
    (faceOf G f J S₀).In ((C.drop Jᶜ).within P) ∧ ∀ θ, (C'.drop (J.map f)ᶜ).rank (u.mul (single S₀) (J.map f)) θ G =
      (C.drop Jᶜ).rank (w.mul (single ∅) J) θ (faceOf G f J S₀) / C'.unit S₀ := by
  have i : (faceOf G f J S₀).In ((C.drop Jᶜ).within P) := fun n S => ⟨C.cls_drop.2 fun k m => by
    rw [notMem_compl] at m
    simpa [CoinSiteAssignment.fits, a k m, m, Finset.disjoint_right.1 d (mem_map_of_mem f m)] using C'.cls_drop.1 (g n ((S ∩ J).map f ∪ S₀)).1 (f k) (by simpa), (g n _).2⟩
  refine ⟨i, fun θ => (CoinSiteAssignment.rank_transfer (C' := C.drop Jᶜ) (T₀ := ∅) f _ _ (fun k m => by simpa [m] using a k m) (s'.mul _ (.single _)) (s.mul J (.single ∅)) d (by simp)
    (fun S m => ?_) (by simp +contextual [Weight.mul, single]) (by simp +contextual [Weight.mul, single]) (g · · |>.1) (i · · |>.1) θ).trans (one_div_mul_eq_div ..)⟩
  have := map_subset_map (f := f) |>.2 m
  simp [Weight.mul, single, inter_eq_left.2 m, union_inter_distrib_right, inter_eq_left.2 this, disjoint_iff_inter_eq_empty.1 d, e S m, m, union_sdiff_distrib,
    sdiff_eq_empty_iff_subset.2 this, d.sdiff_eq_left]

theorem unit_face {C' : CoinSiteAssignment Ω I'} (f : I ↪ I') {S S₀} (d : Disjoint S₀ (J.map f)) (m : S ⊆ J) : C'.unit (S.map f ∪ S₀) = (C'.comap f).unit S * C'.unit S₀ := by
  rw [CoinSiteAssignment.unit, prod_union (d.symm.mono_left (map_subset_map.2 m)), Finset.prod_map]; rfl

end SteinbergForms.Descent.Shadow.Nice
