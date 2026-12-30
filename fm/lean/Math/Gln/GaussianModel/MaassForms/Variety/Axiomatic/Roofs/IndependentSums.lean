import Gln.GaussianModel.MaassForms.Variety.Roof.Basic
import Gln.GaussianModel.MaassForms.Variety.Cut.Basic
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace Maass.Varieties.Printed.Roofs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Filter Maass.Roofs
noncomputable section

section Term
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {U X Y R M : Sys Ω} {A B C D N P Q : Ω.Sub Unit} {S : Set Site} {ε : ℝ}
  {α : Type} [Fintype α] {Z : α → Ω.Sub Unit}

theorem inf_iSup_indep (i : ∀ a, Indep N (Z a)) : N ⊓ ⨆ a, Z a = ⨆ a, N ⊓ Z a := by
  simp only [← sup_univ_eq_iSup]
  induction (univ : Finset α) using cons_induction with
  | empty => simp
  | cons a s _ h => rw [sup_cons, sup_cons, (i a).inf_sup (Cut.indep_sup fun a _ => i a), h]

theorem excess_iSup_le₂ {e : α → ℝ} (h : ∀ a, exc (Z a) A ≤ e a) : exc (⨆ a, Z a) A ≤ ∑ a, e a := excess_iSup_le_sum h (hasSum_fintype e)

def Lies (k F : SubField Ω) (M : Sys Ω) : Prop := k M.source ∧ F M.kernel

omit [Complete Ω] in
@[simp] theorem lies_sys : Lies k F (sys N A) ↔ k N ∧ F A := by simp [Lies]

omit [Complete Ω] in
theorem Lies.mul (x : Lies k F X) (y : Lies k F Y) : Lies k F (X * Y) := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  rw [lies_sys] at x y
  rw [sys_mul n a n' a', lies_sys]
  exact ⟨k.inf x.1 y.1, Class.sup _ x.2 y.2⟩

def IsSumOn (k F : SubField Ω) (U : Sys Ω) (C A : Ω.Sub Unit) : Prop := ∃ (α : Type) (_ : Fintype α) (Z : α → Ω.Sub Unit),
  ⨆ a, Z a = C ∧ ∑ a, exc (Z a) A = exc C A ∧ ∀ a, ∃ M, Lies k F M ∧ sys (Z a) A = U * M

def IsSum (k F : SubField Ω) (U X : Sys Ω) : Prop := ∃ C A, IsSumOn k F U C A ∧ sys C A = X

theorem isSum_sys : IsSum k F U (sys C A) ↔ IsSumOn k F U C A := by
  refine ⟨fun ⟨C', A', ⟨α, _, Z, z, e, m⟩, h⟩ => ?_, fun h => ⟨_, _, h, rfl⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 h
  exact ⟨α, ‹_›, fun a => perm g (Z a), by rw [← z, Emb.map_iSup], by simpa, by simpa⟩

theorem IsSum.bot : IsSum k F U (sys ⊥ A) := isSum_sys.2 ⟨Empty, inferInstance, ⊥, by simp [exc]⟩

theorem IsSum.one (m : Lies k F X) : IsSum k F 1 X :=
  ⟨_, _, ⟨Unit, inferInstance, fun _ => X.source, by simp, by simp, fun _ => ⟨X, m, by simp⟩⟩, X.sys_source⟩

theorem IsSum.sup (h : IsSum k F U (sys C A)) (h' : IsSum k F U (sys D A)) (e : exc D (A ⊔ C) = exc D A) : IsSum k F U (sys (C ⊔ D) A) := by
  obtain ⟨α, _, Z, z, s, m⟩ := isSum_sys.1 h
  obtain ⟨β, _, Z', z', s', m'⟩ := isSum_sys.1 h'
  exact isSum_sys.2 ⟨α ⊕ β, inferInstance, Sum.elim Z Z', by simp [iSup_sum, z, z'], by simp [s, s', sup_comm C, Hulls.excess_sup_eq_add₅, e], Sum.rec m m'⟩

theorem IsSum.of_mul (h : IsSum k F (M * U) X) (m : Lies k F M) : IsSum k F U X := by
  obtain ⟨C, A, ⟨α, _, Z, z, s, h⟩, e⟩ := h
  exact ⟨C, A, ⟨α, _, Z, z, s, fun a => (h a).elim fun Y y => ⟨_, m.mul y.1, by rw [y.2, mul_comm M, mul_assoc]⟩⟩, e⟩

theorem IsSum.mul_left (h : IsSum k F U X) (M) : IsSum k F (M * U) (M * X) := by
  obtain ⟨_, A, ⟨α, _, Z, rfl, s, h⟩, rfl⟩ := h
  obtain ⟨N, B, S, -, o, n, b, rfl⟩ := M.exists_apart (Option.elim · A Z)
  have z (a) : On S (Z a) := o (some a)
  have a : On S A := o none
  rw [mul_comm _ (sys _ A), sys_mul (on_iSup z) a n b]
  refine isSum_sys.2 ⟨α, ‹_›, fun i => Z i ⊓ N, ?_, ?_, fun i => (h i).imp fun Y y => ⟨y.1, ?_⟩⟩
  · simpa only [inf_comm N] using (inf_iSup_indep fun i => (On.indep_compl (z i) n).symm).symm
  · simp only [excess_inf_sup_of_on_compl₂ (z _) a n b, excess_inf_sup_of_on_compl₂ (on_iSup z) a n b, ← sum_mul, s]
  · rw [← sys_mul (z i) a n b, y.2, mul_comm, mul_assoc]

theorem exists_compl_off (r : k.Rich) (a : old k A) (n : k N) (c : S.Countable) (o : On Sᶜ A) (o' : On Sᶜ N) :
    ∃ C, k C ∧ On Sᶜ C ∧ A ⊓ C = ⊥ ∧ A ⊓ N ⊔ C = N ∧ rk C = exc N A := by
  obtain ⟨C, m, -, z, s, e⟩ := r.exists_compl_in a n
  obtain ⟨g, f, o⟩ := exists_perm_off_family (ι := fun _ => Unit) c (X := ![A, N]) (Fin.forall_fin_two.2 ⟨o, o'⟩) fun _ : Unit => C
  simp at f
  exact ⟨perm g C, k.perm_mem g m, o (), by simpa [f] using congrArg (perm g ·) z, by simpa [f] using congrArg (perm g ·) s, by simpa⟩

theorem exists_map_perm (r : k.Rich) (z : ∀ a, old k (Z a)) (g) (e : 0 < ε) :
    ∃ f : Ω.Map Unit Unit, k.HasMap f ∧ ∀ a, dist (f.image (Z a)) (perm g (Z a)) ≤ ε := by
  obtain ⟨Θ, m, -, p, d⟩ := r.exists_swap_family (ι := fun _ => Unit) z g Set.countable_empty (by simp) e
  have : packBase Θ = ⊤ := top_unique (excess_eq_zero₂.1 (by simp [excess_of_ge₂, p.rk_base]))
  refine ⟨.ofGraph Θ (by simp [p.packs.map_fst, this]) (bot_unique fun y h => mem_bot.2 ((p.packs.zero_iff (mem_comap_inr.1 h)).1 rfl)),
    by simpa [Class.HasMap], fun a => le_of_eq_of_le ?_ (d a).le⟩
  congr 1; ext y
  simp only [Lin.Map.image, Lin.Map.graph_ofGraph, mem_turn, mem_relImage, Unique.forall_iff]; rfl

theorem exists_map_const (r : k.Rich) (p : k P) (q : k Q) (e : rk Q = rk P) (c : S.Countable) (o : On Sᶜ P) (o' : On Sᶜ Q) :
    ∃ f : Ω.Map Unit Unit, k.HasMap f ∧ ∀ N, On S N → f.image (N ⊓ P) = N ⊓ Q := by
  obtain ⟨D, d, i⟩ := r.exists_common_compl (Y := ![P, Q]) (Fin.forall_fin_two.2 ⟨r.swaps_iff_le_exchangeable.1 r.swaps p, r.swaps_iff_le_exchangeable.1 r.swaps q⟩) (by simp [e])
  have both : ∀ a, On Sᶜ (![P, Q] a) := Fin.forall_fin_two.2 ⟨o, o'⟩
  obtain ⟨g, f, off⟩ := exists_perm_off_family (ι := fun _ => Unit) c both fun _ : Unit => D
  replace i (a) : IsCompl (![P, Q] a) (perm g D) := f a ▸ isCompl_hom (i a) _
  refine ⟨projAlong (i 1), hasMap_projAlong _ q (k.perm_mem g d), fun N n => ?_⟩
  have this (a) : N ⊓ ![P, Q] a ⊔ perm g D = N ⊔ perm g D := by
    conv_rhs => rw [← inf_top_eq N, ← (i a).sup_eq_top, (On.indep_compl n (both a)).inf_sup (On.indep_compl n (off ()))]
    simp [sup_assoc]
  rw [image_projAlong, show N ⊓ P ⊔ _ = _ from (this 0).trans (this 1).symm, sup_inf_assoc_of_le _ inf_le_right, (i 1).symm.inf_eq_bot]
  simp

theorem exists_graph (r : k.Rich) (s : k.Swaps F) (u : Lies k F (sys N B)) (m : Lies k F M) (e : sys C A = sys N B * M) (p : k P) (rank : M.rank = rk P)
    (c : S.Countable) (n : On S N) (b : On S B) (o : On Sᶜ P) (e0 : 0 < ε) : ∃ Z, k Z ∧ rk Z ≤ rk (N ⊓ P) ∧ exc (N ⊓ P) (C ⊔ Z) ≤ ε ∧
      exc (N ⊓ B ⊓ P) (C ⊓ A ⊔ Z) ≤ ε ∧ exc C (N ⊓ P ⊔ (C ⊓ A ⊔ Z)) ≤ ε := by
  obtain ⟨N', B', T, -, d, n', b', rfl⟩ := M.exists_off c
  replace n' := On.compl n' d
  replace b' := On.compl b' d
  rw [lies_sys] at u m
  have ko := r.swaps_iff_le_exchangeable.1 r.swaps
  have fo := r.swaps_iff_le_exchangeable.1 s
  obtain ⟨Q, q, oq, -, span, rq⟩ := exists_compl_off r (fo m.2) m.1 c b' n'
  have le : Q ≤ N' := span ▸ le_sup_right
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (e.trans (sys_mul n b n' b')).symm
  obtain ⟨f₁, k₁, h₁⟩ := exists_map_const r p q (by simpa [rq] using rank) c o oq
  obtain ⟨f₂, k₂, h₂⟩ := exists_map_perm (Z := ![N ⊓ Q, N ⊓ B ⊓ Q]) r
    (Fin.forall_fin_two.2 ⟨ko (k.inf u.1 q), (old k).inf ((old k).inf (ko u.1) (fo u.2)) (ko q)⟩) g e0
  obtain ⟨f, kf, d₁, d₂⟩ : ∃ f : Ω.Map Unit Unit, k.HasMap f ∧ dist (f.image (N ⊓ P)) (perm g (N ⊓ Q)) ≤ ε ∧
      dist (f.image (N ⊓ B ⊓ P)) (perm g (N ⊓ B ⊓ Q)) ≤ ε :=
    ⟨_, k₂.comp k₁, by rw [Lin.Map.image_comp, h₁ _ n]; exact h₂ 0, by rw [Lin.Map.image_comp, h₁ _ (Class.inf _ n b)]; exact h₂ 1⟩
  have out {Y Y' Y''} (l : Y ≤ N ⊓ P) (d : dist (f.image Y) Y' ≤ ε) (l' : Y' ≤ Y'') : exc Y (Y'' ⊔ (1 - f).image (N ⊓ P)) ≤ ε :=
    (excess_mono₃ (fun x h => mem_sup.2 ⟨f x, Lin.Map.mem_image.2 ⟨x, h, rfl⟩, _, Lin.Map.mem_image.2 ⟨x, l h, rfl⟩, by simp⟩)
      (sup_le_sup_right l' _)).trans ((excess_sup_right_le ..).trans ((excess_le_dist₂ ..).trans d))
  refine ⟨_, (Class.HasMap.one.sub kf).image (k.inf u.1 p), Lin.Map.rk_image_le .., out le_rfl d₁ ((perm g).mono (inf_le_inf_left _ le)),
    out (by order) d₂ (by rw [← Hom.map_inf]; exact (perm g).mono (by order)), ?_⟩
  have back : f.image (N ⊓ P) ≤ N ⊓ P ⊔ (1 - f).image (N ⊓ P) := Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 <|
    mem_sup.2 ⟨x, h, _, neg_mem (Lin.Map.mem_image.2 ⟨x, h, rfl⟩), by simp⟩
  refine (excess_mono₃ ?_ ?_).trans ((excess_sup_right_le _ _ (perm g (N ⊓ N') ⊓ perm g (B ⊔ B'))).trans ((excess_le_dist₂ ..).trans (dist_comm (f.image _) _ ▸ d₁)))
  · rw [← Hom.map_inf, ← Hom.map_sup]
    refine (perm g).mono ?_
    conv_lhs => rw [← span, (On.indep_compl n (Class.inf _ b' n')).inf_sup (On.indep_compl n oq)]
    order
  · order

theorem exists_relations (r : k.Rich) (c : k C) (z : k D) (d : Disjoint C N) (l : rk D ≤ rk N) (h : exc N (C ⊔ D) ≤ ε) :
    ∃ Z, k Z ∧ IsCompl C Z ∧ exc D Z ≤ ε := by
  have o := r.swaps_iff_le_exchangeable.1 r.swaps c
  obtain ⟨E, m, le, e, -, rank⟩ := r.exists_compl_in o z
  obtain ⟨Z, z, ge, i⟩ := r.exists_common_compl_ge (Y := fun _ : Unit => C) (fun _ => o) (by simp) m fun _ => e
  refine ⟨Z, z, i (), (excess_mono₃ le_rfl ge).trans ?_⟩
  have a := excess_triangle₄ N (C ⊔ D) C
  rw [excess_eq_rank_sub_rank_inf₂ N C, d.symm.eq_bot, rk_bot] at a
  have b := excess_sup_le₂ C D C
  rw [excess_self₃] at b
  rw [excess_of_ge₂ le]
  linarith

def Fills (k : SubField Ω) (X R : Sys Ω) : Prop := ∃ N A Z : Ω.Sub Unit, k Z ∧ IsCompl N Z ∧ sys N A = X ∧ sys ⊤ (N ⊓ A ⊔ Z) = R

theorem IsSum.exists_fills (h : IsSum k F U X) (r : k.Rich) (s : k.Swaps F) (u : U.Over k F) (x : X.Over k F) (e : 0 < ε) :
    ∃ Q R, (sys Q ⊥).Over k F ∧ Fills k (X * sys Q ⊥) R ∧ Sys.Incl k ε U R := by
  classical
  obtain ⟨C, A, ⟨α, _, Y, span, sum, h⟩, rfl⟩ := h
  choose M m h using h
  obtain ⟨N, B, rfl⟩ := U.exists_rep
  obtain ⟨kc, -, pos⟩ := Sys.over_sys.1 x
  obtain ⟨S, c, n, b, oc, oa, oy⟩ := Site.exists_large (p := fun S => On S N ∧ On S B ∧ On S C ∧ On S A ∧ ∀ a, On S (Y a))
    (by simp only [eventually_and, eventually_all, eventually_on, and_self, implies_true])
  obtain ⟨w, hw⟩ : ∃ w, ∑ a, (M a).rank = w := ⟨_, rfl⟩
  replace sum : exc C A = exc N B * w := by simp only [← sum, ← hw, mul_sum]; exact sum_congr rfl fun a _ => by simpa using congrArg Sys.rank (h a)
  have w0 : 0 < w := pos_of_mul_pos_right (sum ▸ pos) (exc_nonneg ..)
  obtain ⟨P, rank, kp, op⟩ := r.packings.exists_partition (p := fun a : Option α => a.elim 1 (M · |>.rank) / (1 + w))
    (fun a => div_nonneg (by cases a <;> simp [Sys.rank_nonneg]) (by positivity)) (by rw [← sum_div]; simp [hw]; positivity) c
  have ind {X : Ω.Sub Unit} (o : On S X) (a) : Indep X (P a) := On.indep_compl o (op a)
  have p0 : 0 < rk (P none) := by rw [rank]; simp; positivity
  have ex := Maass.Roofs.excess_inf_eq_mul_rk₂ (ind oc none) (ind oa none)
  obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt (show 0 < ε * (exc C A * rk (P none)) / 6 by positivity) (Fintype.card α)
  choose Z kz rz h₁ h₂ h₃ using fun a => exists_graph (C := Y a ⊓ P none) (A := A) r s ⟨u.1, u.2⟩ ((m a).mul (Y := sys (P none) ⊥) (by simpa using kp none))
    (by rw [sys_inf_const (ind (oy a) _) (ind oa _), h, mul_assoc]) (kp (some a)) (by simp [rank, div_eq_mul_inv]) c n b (op _) d0
  have total {X : α → Ω.Sub Unit} {K} (h : ∀ a, exc (X a) K ≤ δ) : exc (⨆ a, X a) K ≤ Fintype.card α * δ := by simpa using excess_iSup_le₂ h
  have rest : ⨆ a, P (some a) = (univ.map .some).sup P := by rw [sup_map, sup_univ_eq_iSup]; rfl
  have rq : rk (⨆ a, P (some a)) = ∑ a, rk (P (some a)) := by rw [rest, P.rk_sup]; simp
  have oq : On Sᶜ (⨆ a, P (some a)) := on_iSup fun _ => op _
  have yc (a) : Y a ≤ C := span ▸ le_iSup Y a
  obtain ⟨D, kd, i, near⟩ := exists_relations (C := C ⊓ P none) (N := N ⊓ ⨆ a, P (some a)) (ε := Fintype.card α * δ) r (k.inf kc (kp _)) (k.iSup_mem kz)
    (.mono inf_le_right inf_le_right (by rw [rest, ← sup_singleton (f := P)]; exact P.disjoint_sup (by simp)))
    (by rw [(On.indep_compl n oq).rk_inf, rq, mul_sum, ← excess_bot₂]; exact excess_iSup_le₂ fun a => by simpa [(ind n _).rk_inf] using rz a)
    (by rw [inf_iSup_indep fun _ => ind n _]; exact total fun a => (excess_mono₃ le_rfl (by gcongr; exacts [yc a, le_iSup Z a])).trans (h₁ a))
  have move (X K : Ω.Sub Unit) : exc X (K ⊔ D) ≤ exc X (K ⊔ ⨆ a, Z a) + Fintype.card α * δ :=
    (excess_triangle₄ ..).trans (add_le_add le_rfl ((excess_sup_sup ..).trans (by simpa)))
  have ker : exc (N ⊓ B ⊓ ⨆ a, P (some a)) (C ⊓ P none ⊓ A ⊔ ⨆ a, Z a) ≤ Fintype.card α * δ := by
    rw [inf_iSup_indep fun _ => ind (Class.inf _ n b) _]
    exact total fun a => (excess_mono₃ le_rfl (by gcongr; exacts [yc a, le_iSup Z a])).trans (h₂ a)
  have gen : exc (P none ⊓ ⨆ a, Y a) ((N ⊓ ⨆ a, P (some a)) ⊔ C ⊓ P none ⊓ A ⊔ ⨆ a, Z a) ≤ Fintype.card α * δ := by
    rw [inf_iSup_indep fun a => (ind (oy a) _).symm, sup_assoc]
    exact total fun a => (excess_mono₃ (inf_comm ..).le (by gcongr; exacts [le_iSup (fun a => P (some a)) a, yc a, le_iSup Z a])).trans (h₃ a)
  replace gen : exc ⊤ ((N ⊓ ⨆ a, P (some a)) ⊔ (C ⊓ P none ⊓ A ⊔ D)) ≤ 2 * (Fintype.card α * δ) := by
    rw [span, inf_comm (P none)] at gen
    grw [← i.sup_eq_top, ← sup_assoc, excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, move, gen]
    linarith
  replace ker := (move ..).trans (add_le_add ker le_rfl)
  replace rq : rk (⨆ a, P (some a)) = w * rk (P none) := by rw [rq]; simp [rank, ← sum_mul, hw, div_eq_mul_inv]
  have := mul_nonneg (Fintype.card α).cast_nonneg d0.le
  refine ⟨P none, _, Sys.over_sys.2 ⟨kp _, Class.bot _, by simpa⟩, ⟨_, A, D, kd, i, sys_inf_const (ind oc _) (ind oa _), rfl⟩,
    incl_of_const (k.iSup_mem fun a => kp (some a)) (by rw [rq]; positivity) (On.indep_compl n oq) (On.indep_compl b oq) le_top ?_ ?_⟩ <;>
    rw [Cut.excess_top_inf_sup_of_isCompl i, ex]
  · linarith
  · rw [inf_right_comm N, rq, ← mul_assoc (exc N B), ← sum]; linarith

end Term

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {U X R : ∀ n, Sys (Ω n)}

theorem of_fills (x : 𝓕.Rational X) (h : ∀ᶠ n in 𝓕.𝒰, Fills (𝓕.const n) (X n) (R n)) : 𝓕.Rational R ∧ 𝓕.Incl X R ∧ 𝓕.cls R ≤ 𝓕.cls X := by
  have : ∀ᶠ n in 𝓕.𝒰, (R n).Over (𝓕.const n) (𝓕.field n) ∧ Sys.Incl (𝓕.const n) 0 (X n) (R n) ∧ Sys.Covers (𝓕.const n) 0 (X n) (R n) ∧
      ∀ i Λ, 0 ≤ Λ → ((𝓕.term n).height i).tilt (R n) Λ ≤ ((𝓕.term n).height i).tilt (X n) Λ := by
    filter_upwards [h, x.over] with n ⟨N, A, Z, z, c, e, f⟩ x
    rw [← e, Sys.over_sys] at x
    rw [← e, ← f]
    have le := (𝓕.term n).le
    have a := (𝓕.field n).inf (le x.1) x.2.1
    have b := Class.sup _ a (le z)
    have s : Cut.Spans (𝓕.const n) (sys N A) (sys ⊤ (N ⊓ A ⊔ Z)) := ⟨N, A, Z, _, x.1, z, le_sup_right, (Cut.inf_fill c).symm, rfl, by rw [c.sup_eq_top]⟩
    refine ⟨Sys.over_sys.2 ⟨Class.top _, b, by rw [Cut.excess_top_inf_sup_of_isCompl c]; exact x.2.2⟩,
      Sys.incl_sys le_top (by simp [Cut.inf_fill c]) (by simp [Cut.excess_top_inf_sup_of_isCompl c, excess_eq_rank_sub_rank_inf₂ N, Cut.inf_fill c]),
      fun M m Λ l => by simp [(s.mul_right m.source).hull_eq l], fun i Λ l => ?_⟩
    rw [Height.tilt_sys _ (Class.top _) b, Height.tilt_sys _ (le x.1) x.2.1, Cut.excess_top_inf_sup_of_isCompl c]
    refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (tiltHt_sup_neutral l (((𝓕.term n).height i).neutral z) _)) x.2.2.le
    simp [a, le z, le x.1, x.2.1]
  simp only [eventually_and] at this
  obtain ⟨o, i, c, t⟩ := this
  have r := (Over.rational (𝓕 := 𝓕) o fun i Λ => le_trans (le_of_tendsto_of_tendsto (Over.tendsto_tilt o i Λ.cast_nonneg) (x.over.tendsto_tilt i Λ.cast_nonneg)
    (t.mono fun n t => div_le_div_of_nonneg_right (t i _ (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)) (𝓕.unit_pos n).le)) (x.tilt_le i Λ)).1
  exact ⟨r, incl_of_zero i, (covers_of_zero c).cls_le x r⟩

theorem roof_of_isSum (u : 𝓕.Over U) (x : 𝓕.Rational X) (h : ∀ᶠ n in 𝓕.𝒰, IsSum (𝓕.const n) (𝓕.field n) (U n) (X n)) : 𝓕.Roof 0 U X := by
  obtain ⟨p, h⟩ := exists_diagonal_pos (l := (𝓕.𝒰 : Filter I)) (A := fun n => (Ω n).Sub Unit × Sys (Ω n))
    (p := fun ε n p => ((sys p.1 ⊥).Over (𝓕.const n) (𝓕.field n) ∧ Fills (𝓕.const n) (X n * sys p.1 ⊥) p.2) ∧ Sys.Incl (𝓕.const n) ε (U n) p.2)
    (fun ε e => by
      filter_upwards [h, u, x.over] with n h u x
      obtain ⟨Q, R, q, f, i⟩ := h.exists_fills (𝓕.term n).rich (𝓕.term n).swaps u x e
      exact ⟨(Q, R), ⟨q, f⟩, i⟩) fun _ l h => ⟨h.1, h.2.mono l⟩
  obtain ⟨q, f⟩ := eventually_and.1 ((h 1 one_pos).mono fun _ => And.left)
  obtain ⟨c, z⟩ := rational_const q
  obtain ⟨r, i, l⟩ := of_fills (x.mul c) f
  exact ⟨_, r, fun ε e => (h ε e).mono fun _ => And.right, (incl_mul x.over q).comp i, by simpa [cls_mul x c, z] using l⟩

end
end Maass.Varieties.Printed.Roofs
