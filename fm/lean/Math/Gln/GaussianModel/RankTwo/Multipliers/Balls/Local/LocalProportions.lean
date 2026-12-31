import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.Main
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub SubsystemClass

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {K K' X Y : SubsystemClass (Fun k)} {C N A : (Fun k).Sub Unit}

theorem localShare_mono (h : S.Ideal K) (x : S.FixedSub X) (y : S.FixedSub Y) (l : X ≤ Y) : S.localShare K X ≼ S.localShare K Y :=
  (div_anti (h.1.add x) (h.1.add y) (SubsystemClass.add_le_add le_rfl l)).congr (by simp [localShare])

theorem localShare_swap (K K') : S.localShare K K' = S.localShare K' K + (S.div K - S.div K') := by simp [localShare, K.add_comm K']

theorem localShare_triangle (h : S.Ideal K) (h' : S.Ideal K') (x : S.FixedSub X) : S.localShare K X ≼ S.localShare K K' + S.localShare K' X := by
  suffices ∃ C C' D E N A, (K + K') * full X.whole = subsystemClassMk C N A ∧ (K' + X) * full K.whole = subsystemClassMk C' N A ∧ K' * full K.whole * full X.whole = subsystemClassMk D N A ∧
      (K + X) * full K'.whole = subsystemClassMk E N A ∧ D ≤ C ⊓ C' ∧ E ≤ C ⊔ C' by
    obtain ⟨C, C', D, E, N, A, c, c', d, e, l, l'⟩ := this
    have p := h'.mul h.whole.ideal
    refine (div_submodular_of_le (d ▸ p.mul x.2.ideal) (c ▸ (h.1.add h'.1).mul x.2.ideal.1) (c' ▸ (h'.1.add x).mul h.whole.ideal.1)
      (e ▸ (h.1.add x).mul h'.whole.ideal.1) l l').congr ?_
    simp only [← c, ← c', ← d, ← e, localShare, div_mul_full p x.2, div_mul_full h' h.whole, div_mul_full (h.add x) h'.whole, div_mul_full (h'.add x) h.whole,
      div_mul_full (h.add h'.1) x.2]
    abel
  obtain ⟨C₁, N₁, A₁, T₁, t₁, -, c₁, n₁, a₁, rfl⟩ := K.exists_off Set.countable_empty
  obtain ⟨C₂, N₂, A₂, T₂, t₂, _, c₂, n₂, a₂, rfl⟩ := K'.exists_off t₁
  obtain ⟨C₃, N₃, A₃, T₃, -, _, _, _, _, rfl⟩ := X.exists_off (t₁.union t₂)
  simp only [whole_subsystemClassMk, full_sys]
  refine ⟨C₁ ⊓ N₂ ⊓ N₃ ⊔ N₁ ⊓ C₂ ⊓ N₃, N₁ ⊓ C₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, N₁ ⊓ C₂ ⊓ N₃, C₁ ⊓ N₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, N₁ ⊓ N₂ ⊓ N₃, A₁ ⊔ A₂ ⊔ A₃, ?_, ?_, ?_, ?_,
    le_inf le_sup_right le_sup_left, sup_le_sup le_sup_left le_sup_right⟩
  · rw [subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_mul (S := T₃ᶜ), Indep.sup_inf] <;> sites
  · rw [subsystemClassMk_add c₂ n₂ a₂, subsystemClassMk_mul (S := T₁ᶜ), Indep.sup_inf]; ac_rfl; all_goals sites
  · rw [subsystemClassMk_mul c₂ n₂ a₂, subsystemClassMk_mul (S := T₃ᶜ)]; ac_rfl; all_goals sites
  · rw [subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_mul (S := T₂ᶜ), Indep.sup_inf]; ac_rfl; all_goals sites

theorem cls_quot_le (h : S.Ideal K) (x : S.FixedSub X) (e : X = subsystemClassMk C N A) :
    (1 - X.share) • S.cls (sys N (A ⊔ C)) + X.share • S.div K ≼ S.div X + S.localShare K X := by
  subst e
  obtain ⟨kc, l, kn, fa, p⟩ := over_subsystemClassMk.1 x.1
  obtain ⟨T, t, c, n, a⟩ := exists_sites C N A
  obtain ⟨J, V, B, T', -, d, j, v, b, rfl⟩ := K.exists_off t
  replace j := On.compl j d; replace v := On.compl v d; replace b := On.compl b d
  obtain ⟨kj, l', kv, fb, q⟩ := over_subsystemClassMk.1 h.isOver
  have i := h.add x
  rw [SubsystemClass.add_comm] at i
  rw [localShare, SubsystemClass.add_comm (subsystemClassMk J V B), i.div_eq, h.div_eq, whole_add, cls_mul x.2 h.whole]
  rw [subsystemClassMk_add c n a j v b] at i ⊢
  have mul {N A : (Fun k).Sub Unit} {P} (n : S.V.const N) (a : S.V.field A) (s : S.V.Subsheaf (N ⊓ A)) (p : S.Fixed P) :
      (sys N A * P).rank • S.cls (sys N A * P) = (exc N A * P.rank) • (S.cls (sys N A) + S.cls P) := by
    obtain z | z := (exc_nonneg N A).eq_or_lt
    exacts [by simp [← z], by simp [cls_mul (fixed_sys.2 ⟨n, a, z, s⟩) p]]
  have m₁ := mul kc fa x.subsheaf h.whole
  have m₂ := mul kn (Class.sup _ fa (S.V.le kc)) (by rw [← inf_sup_assoc_of_le _ l]; exact Class.sup _ (x.of_le kn le_rfl).subsheaf (subsheaf_const kc)) h.sub
  have r := cls_pieces ((congrArg S.Fixed (sub_subsystemClassMk ..)).mp i.sub) (S.V.const.inf kc kv) le_sup_left
  have s := poles_inf_le (subsheaf_const (S.V.const.inf kn kj)) (Class.sup _ i.1.subsheaf (subsheaf_const (S.V.const.inf kc kv)))
  have e : N ⊓ J ⊓ (A ⊔ B ⊔ C ⊓ V) = N ⊓ J ⊓ (A ⊔ C ⊔ B) := by
    have := kernel_quot (C' := ⊥) c n a (by sites) v b l bot_le
    simp only [inf_bot_eq, sup_bot_eq] at this
    rw [← inf_of_le_left (inf_le_inf_left N l'), inf_assoc, this, ← inf_assoc]
  rw [inf_sup_assoc_of_le _ le_sup_left, poles_const (S.V.const.inf kn kj), zero_add, ← inf_assoc, inf_of_le_left (a := N ⊓ J) le_sup_right, e,
    poles_kernel (S.V.const.inf kn kj) (Class.sup _ (Class.sup _ fa (S.V.le kc)) fb),
    poles_kernel (over_subsystemClassMk.1 i.isOver).1 (Class.sup _ (Class.sup _ fa fb) (S.V.le (S.V.const.inf kc kv)))] at s
  rw [whole_subsystemClassMk, sys_mul c a v b, Sys.rank_sys] at m₁
  rw [sub_subsystemClassMk, sys_mul n (by sites) j b, Sys.rank_sys] at m₂
  have e₁ : exc J B = exc V B := eq_of_div_eq_one (by simpa using h.2)
  have e₂ := eq_of_div_eq_one ((share_subsys ..).symm.trans i.2)
  refine ((((IsNefLe.refl _).add s).trans r).smul (inv_pos.2 (mul_pos p q)).le).congr ?_
  simp only [m₁, m₂, e₁, e₂, Hulls.exc_sup_eq_sub_of_le l, excess_inf_sup_of_on_compl₂ n a v b, div, Sys.rank_sys, share_subsys, sub_subsystemClassMk, whole_subsystemClassMk]
  match_scalars <;> field_simp <;> ring

variable [IsRich k]

theorem localShare_le_smul (h : S.Ideal K) (x : S.FixedSub X) : S.localShare K X ≼ X.share • S.div K := .ofNef fun ξ n => by
  rw [h.isExact n x, dot_smul_right]
  exact mul_le_mul_of_nonneg_right (Spot.share_le _ x.1) (by simpa using (div_nonneg h.1).dot n)

theorem localShare_le_of_le (h : S.Ideal K) (x : S.FixedSub X) (y : S.FixedSub Y) (l : X ≤ Y) :
    S.localShare K Y ≼ S.localShare K X + (S.div X - S.div Y) + (Y.share - X.share) • S.div K := .ofNef fun ξ n => by
  obtain ⟨C, M, N, A, l, rfl, rfl⟩ := l
  obtain ⟨km, -, -, fa, p⟩ := over_subsystemClassMk.1 y.1
  obtain q | q := (exc_nonneg M A).eq_or_lt
  · have z : exc C A = 0 := le_antisymm (q ▸ excess_mono₃ l le_rfl) (exc_nonneg ..)
    refine ((localShare_le_smul h y).dot n).trans ?_
    simpa [div, z, ← q] using (localShare_nonneg h x).dot n
  have x' : S.FixedSub (subsystemClassMk C M A) := ⟨over_subsystemClassMk.2 ⟨(over_subsystemClassMk.1 x.1).1, l, km, fa, q⟩, whole_subsystemClassMk C M A ▸ fixed_sys.2 ⟨km, fa, q, y.subsheaf⟩⟩
  have a := ((cls_quot_le h x' rfl).right ((nef_cls _).smul (sub_nonneg.2 x'.1.share_le_one))).dot n
  have b := mul_le_mul_of_nonneg_right ((S.exact ξ K).share_between x'.1 y.1).2 (by simpa using (div_nonneg h.1).dot n : 0 ≤ dot ξ (S.div K))
  simp only [dot_add_right, h.isExact n x, h.isExact n y, h.isExact n x'] at a ⊢
  generalize S.div K = e at *
  simp only [div, dot_sub_right, dot_smul_right, share_subsys, sub_subsystemClassMk, whole_subsystemClassMk] at a ⊢
  field_simp at a ⊢
  linarith

theorem localShare_complete_le (h : S.Ideal K) (x : S.FixedSub X) : S.localShare K (S.complete X) ≼ S.localShare K X + (1 - X.share) • S.div K := by
  simpa [x.div_complete, x.ideal.2] using localShare_le_of_le h x x.ideal.1 x.le_complete

end RankTwoForms.Surf
