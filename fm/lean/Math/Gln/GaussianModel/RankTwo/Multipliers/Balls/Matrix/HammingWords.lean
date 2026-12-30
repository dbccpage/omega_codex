import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.Enflo
import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.Main

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset SubsystemClass

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {S : Surf k} {ξ : S.SystemClass₂} {C D N A : (Fun k).Sub Unit} {g : ℕ → Perm Site} {T : Set Site}

theorem _root_.RankTwoForms.subsystemClassMk_pow_card (p : Copies ∅ T g) (c : On T C) (n : On T N) (a : On T A) (s : Finset ℕ) :
    subsystemClassMk C N A ^ #s = subsystemClassMk (s.inf fun i => perm (g i) C) (s.inf fun i => perm (g i) N) (s.sup fun i => perm (g i) A) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s h ih => rw [card_cons, pow_succ', ih, ← subsystemClassMk_perm (g i), inf_cons, inf_cons, sup_cons]; apply subsystemClassMk_mul (S := g i '' T) <;> sites

theorem Ideal.localShare_hamming_le (h : S.Ideal (subsystemClassMk D N A)) (x : S.FixedSub (subsystemClassMk C N A)) (p : Copies ∅ T g) (ct : T.Countable) (oc : On T C) (od : On T D)
    (on : On T N) (oa : On T A) (nef : Nef ξ) (n r d : ℕ) : letI M := (range n).inf fun i => perm (g i) N
    d ^ 2 * dot ξ (S.localShare (subsystemClassMk (M ⊓ atLeast (range n) (fun i => perm (g i) C) r ⊔ (range n).inf fun i => perm (g i) D) M ((range n).sup fun i => perm (g i) A))
      ((subsystemClassMk C N A).hamming n (r + d))) ≤ 2 * n ^ 2 * dot ξ (S.div (subsystemClassMk D N A)) := by
  obtain ⟨t, dis, card⟩ : ∃ t, Disjoint (range n) t ∧ #t = n := ⟨Ico n (n + n), by grind [Finset.disjoint_left], by simp⟩
  have card' := card_range n
  generalize range n = s at dis card' ⊢
  let P (X : (Fun k).Sub Unit) (s : Finset ℕ) := s.inf fun i => perm (g i) X
  let B (s : Finset ℕ) := s.sup fun i => perm (g i) A
  let H (s : Finset ℕ) := atLeast s fun i => perm (g i) C
  let u := s ∪ t
  let J (s i) := P N u ⊓ H s i ⊔ P D u
  let v (J) := dot ξ (S.div (subsystemClassMk J (P N u) (B u)))
  obtain ⟨kd, le, kn, -⟩ := over_subsystemClassMk.1 h.isOver
  have kP {X} (x : S.V.const X) (s) : S.V.const (P X s) := Class.finsetInf _ fun _ _ => S.V.const.perm_mem _ x
  have kH (s i) : S.V.const (H s i) := Class.atLeast _ fun _ _ => S.V.const.perm_mem _ (over_subsystemClassMk.1 x.isOver).1
  have lP (s) : P D s ≤ P N s := inf_mono_fun fun _ _ => by simpa
  have pow (s) : subsystemClassMk D N A ^ #s = subsystemClassMk (P D s) (P N s) (B s) := subsystemClassMk_pow_card p od on oa s
  obtain ⟨q, im, spec⟩ := (pow u ▸ h.pow _).exists_images nef
  let ok (J) := S.V.const J ∧ J ∈ Set.Icc (P D u) (P N u)
  have okJ (s i) : ok (J s i) := ⟨Class.sup _ (S.V.const.inf (kP kn _) (kH ..)) (kP kd _), le_sup_right, sup_le inf_le_left (lP _)⟩
  have okS {J J'} (a : ok J) (b : ok J') : ok (J ⊔ J') := ⟨Class.sup _ a.1 b.1, le_sup_of_le_left a.2.1, sup_le a.2.2 b.2.2⟩
  have rank {J} (a : ok J) : v J = (1 - rk (im J)) * v (P D u) := (spec J a.1 a.2).1
  have sup {J J'} (a : ok J) (b : ok J') : im (J ⊔ J') = im J ⊔ im J' := (spec J a.1 a.2).2 J' b.1 b.2
  have mono {J J'} (a : ok J) (b : ok J') (l : J ≤ J') : im J ≤ im J' := by rw [← sup_eq_right, ← sup a b, sup_of_le_right l]
  have total : v (P D u) = 2 * n * dot ξ (S.div (subsystemClassMk D N A)) := by
    simp only [v]; rw [← pow, div_pow h, dot_smul_right, card_union_of_disjoint dis, card, card']; push_cast; ring
  let I := P N s ⊓ H s r ⊔ P D s
  have kI : S.V.const I := Class.sup _ (S.V.const.inf (kP kn _) (kH ..)) (kP kd _)
  have lI : I ≤ P N s := sup_le inf_le_left (lP s)
  have split (X) : P X u = P X s ⊓ P X t := inf_union
  have okI : ok (I ⊓ P N t) := ⟨S.V.const.inf kI (kP kn _), split D ▸ inf_le_inf le_sup_right (lP t), split N ▸ inf_le_inf_right _ lI⟩
  have loc : dot ξ (S.localShare (subsystemClassMk I (P N s) (B s)) ((subsystemClassMk C N A).hamming n (r + d))) = v (I ⊓ P N t) - v (J t (r + d) ⊔ I ⊓ P N t) := by
    let U := ⋃ i ∈ s, g i '' T
    have a {X : (Fun k).Sub Unit} (o : On T X) (i) (m : i ∈ s) : On U (perm (g i) X) := On.mono (On.image o _) (subset_set_biUnion_of_mem (f := (g · '' T)) m)
    have b {X : (Fun k).Sub Unit} (o : On T X) (i) (m : i ∈ t) : On Uᶜ (perm (g i) X) :=
      On.compl (On.image o _) (Set.disjoint_iUnion₂_left.2 fun j m' => p.pairwise (dis.forall_ne_finset m' m))
    have oI : On U I := Class.sup _ (Class.inf _ (Class.finsetInf _ (a on)) (Class.atLeast _ (a oc))) (Class.finsetInf _ (a od))
    have hs := pow s ▸ h.pow #s
    have ideal : S.Ideal (subsystemClassMk I (P N s) (B s)) := by
      have o : (subsystemClassMk I (P N s) (B s)).Over S.V.const S.V.field := over_subsystemClassMk.2 ⟨kI, lI, (over_subsystemClassMk.1 hs.isOver).2.2⟩
      exact ⟨⟨o, by simpa using hs.whole⟩, o.share_le_one.antisymm (hs.share ▸ share_mono (subsystemClassMk_le le_sup_right))⟩
    have e := div_mul ideal (h.pow #t).whole.ideal
    rw [div_full, add_zero, pow, whole_subsystemClassMk, full_sys, subsystemClassMk_mul oI (Class.finsetInf _ (a on)) (Class.finsetSup _ (a oa))
      (Class.finsetInf _ (b on)) (Class.finsetInf _ (b on)) (Class.finsetSup _ (b oa))] at e
    rw [localShare, ← e, ← card, SubsystemClass.hamming_card p oc on oa, subsystemClassMk_add oI (Class.finsetInf _ (a on)) (Class.finsetSup _ (a oa))
      (Class.inf _ (Class.finsetInf _ (b on)) (Class.atLeast _ (b oc))) (Class.finsetInf _ (b on)) (Class.finsetSup _ (b oa)), dot_sub_right, ← sup_union, ← inf_union]
    congr 4
    change I ⊓ P N t ⊔ P N s ⊓ (P N t ⊓ H t _) = P N u ⊓ H t _ ⊔ P D u ⊔ I ⊓ P N t
    rw [sup_assoc, sup_of_le_right okI.2.1, split, inf_assoc, sup_comm]
  have pos : 0 ≤ v (P D u) := total ▸ mul_nonneg (by positivity) (by simpa using (div_nonneg h.1).dot nef)
  refine (congrArg _ loc).trans_le ?_
  rw [rank okI, rank (okS (okJ ..) okI), sup (okJ ..) okI, show 2 * n ^ 2 * dot ξ (S.div (subsystemClassMk D N A)) = n * v (P D u) by rw [total]; ring]
  obtain z | pos := pos.eq_or_lt
  · simp [← z]
  have same {J J'} (a : ok J) (b : ok J') (e : v J = v J') : rk (im J) = rk (im J') := by simpa [pos.ne'] using (rank a).symm.trans (e.trans (rank b))
  have step {s t i j} (l : H s i ≤ H t j) : im (J s i) ≤ im (J t j) := mono (okJ ..) (okJ ..) (sup_le_sup_right (inf_le_inf_left _ l) _)
  have key := enflo_inequality₂ (u := u) (x := fun s i => im (J s i)) (fun s _ _ _ l => step (atLeast_antitone _ _ l)) (fun s _ => ?_) (fun s _ => ?_) (fun s _ t _ l i => step ?_)
    (fun e f s _ t _ i j => ?_) subset_union_right subset_union_left (card.trans card'.symm) r d
  · have := excess_mono₃ (le_refl (im (J t (r + d)))) (mono (okJ s r) okI (sup_le (by simp only [split, I]; order) okI.2.1))
    rw [exc] at this
    simp only [card, rk_top, Nat.card_unique, Nat.cast_one, mul_one] at key
    linarith [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left this (sq_nonneg (d : ℝ))).trans key) pos.le]
  · have := rank (okJ s 0)
    rw [show v (J s 0) = 0 by simp [v, J, H, lP, ← full_sys]] at this
    exact eq_of_le_of_rk_le le_top (by simp; nlinarith)
  · have e : J s (#s + 1) = P D u := by simp [J, H, atLeast_eq_bot]
    have := rank (okJ s (#s + 1))
    rw [e] at this ⊢
    exact rk_eq_zero.1 (by nlinarith)
  · refine atLeast_le_iff.2 fun w a b => (inf_mono inter_subset_left).trans (inf_le_atLeast (inter_subset_right (s₁ := w)) ?_)
    linarith [card_sdiff_add_card_inter w t, card_le_card (sdiff_subset_sdiff_left t a)]
  · rw [← sup (okJ ..) (okJ ..), ← sup (okJ ..) (okJ ..)]
    refine same (okS (okJ ..) (okJ ..)) (okS (okJ ..) (okJ ..)) (congrArg (dot ξ <| S.div ·) (Eq.symm ?_))
    obtain ⟨π, -, c⟩ := p.exists_perm (p.comp e.injective) Set.countable_empty ct
    have c {X : (Fun k).Sub Unit} (o : On T X) (i) := c (X := X) i (On.inr o)
    simp only [J, P, B, H]
    conv_rhs => rw [← f]
    exact subsystem_eq_iff.2 ⟨π, by simp [atLeast_map, Function.comp_def, c oc, c od, c on, c oa]⟩

end RankTwoForms.Surf
