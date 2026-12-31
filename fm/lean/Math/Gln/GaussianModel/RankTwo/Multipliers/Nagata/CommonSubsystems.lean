import Gln.GaussianModel.RankTwo.Multipliers.Nagata.ConditionCount

namespace RankTwoForms.Nagata
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub SubsystemClass Finset

variable {L : Ground} {α : Type} [Fintype α]

structure Apart (T : α → Set Site) (N A : (Fun L.k).Sub Unit) (G D Z : α → (Fun L.k).Sub Unit) : Prop where
  disjoint : Pairwise fun i j => Disjoint (T i) (T j)
  off (i) : On (T i)ᶜ N ∧ On (T i)ᶜ A
  «on» (i) : On (T i) (G i) ∧ On (T i) (D i)
  other {i j} : j ≠ i → On (T j)ᶜ (Z i)
  isOver : (sys N A).Over L.S.V.const L.S.V.field
  factor (i) : (sys (G i) (D i)).Over L.S.V.const L.S.V.field
  trivial (i) : exc (G i) (D i) = rk (G i)
  part (i) : (subsystemClassMk (Z i) (N ⊓ G i) (A ⊔ D i)).Over L.S.V.const L.S.V.field

noncomputable def common (N A : (Fun L.k).Sub Unit) (G D Z : α → (Fun L.k).Sub Unit) := subsystemClassMk (N ⊓ univ.inf Z) (N ⊓ univ.inf G) (A ⊔ univ.sup D)

namespace Apart
variable {T : α → Set Site} {N A : (Fun L.k).Sub Unit} {G D Z : α → (Fun L.k).Sub Unit} (h : Apart T N A G D Z)
include h

omit [Fintype α] in
theorem mul_prod (s : Finset α) {C M B} (o : ∀ i ∈ s, On (T i)ᶜ C ∧ On (T i)ᶜ M ∧ On (T i)ᶜ B) :
    subsystemClassMk C M B * full (∏ i ∈ s, sys (G i) (D i)) = subsystemClassMk (C ⊓ s.inf G) (M ⊓ s.inf G) (B ⊔ s.sup D) := by
  induction s using Finset.cons_induction generalizing C M B with
  | empty => simpa [Sys.one_def, SubsystemClass.one_def] using mul_one (subsystemClassMk C M B)
  | cons i s n ih =>
    obtain ⟨⟨c, m, b⟩, o⟩ := (forall_mem_cons ..).1 o
    rw [prod_cons, full_mul, ← mul_assoc, mul_comm (subsystemClassMk ..), full_sys, subsystemClassMk_mul (h.on i).1 (h.on i).1 (h.on i).2 c m b, ih, inf_cons, sup_cons]
    · congr 1 <;> ac_rfl
    intro j k
    have d := h.disjoint (ne_of_mem_of_not_mem k n)
    exact ⟨Class.inf _ (On.compl (h.on i).1 d) (o j k).1, Class.inf _ (On.compl (h.on i).1 d) (o j k).2.1, Class.sup _ (On.compl (h.on i).2 d) (o j k).2.2⟩

theorem whole : (common N A G D Z).whole = sys N A * ∏ i, sys (G i) (D i) := by
  simpa only [whole_mul, whole_full, whole_subsystemClassMk, common] using congr(($(h.mul_prod univ fun i _ => ⟨(h.off i).1, h.off i⟩)).whole).symm

theorem isOver_common : (common N A G D Z).Over L.S.V.const L.S.V.field := by
  have o := h.isOver.mul (.prod (s := univ) fun i _ => h.factor i)
  rw [← h.whole, common, whole_subsystemClassMk, Sys.over_sys] at o
  have p (i) := over_subsystemClassMk.1 (h.part i)
  exact over_subsystemClassMk.2 ⟨Class.inf _ (Sys.over_sys.1 h.isOver).1 (Class.finsetInf _ fun i _ => (p i).1), inf_le_inf_left _ (inf_mono_fun fun i _ => (p i).2.1.trans inf_le_right), o⟩

theorem exists_factor (i) : ∃ P : Sys _, P.Over L.S.V.const L.S.V.field ∧ P.size = P.rank ∧
    subsystemClassMk (Z i) (N ⊓ G i) (A ⊔ D i) * full P = subsystemClassMk (N ⊓ univ.inf G ⊓ Z i) (N ⊓ univ.inf G) (A ⊔ univ.sup D) := by
  classical
  refine ⟨_, .prod (s := univ.erase i) fun i _ => h.factor i,
    prod_induction _ (fun P : Sys _ => P.size = P.rank) (by simp +contextual) (by simp) (by simp [h.trivial]), (h.mul_prod _ fun j m => ?_).trans ?_⟩
  · have d := h.disjoint (ne_of_mem_erase m)
    exact ⟨h.other (ne_of_mem_erase m), Class.inf _ (h.off j).1 (On.compl (h.on i).1 d), Class.sup _ (h.off j).2 (On.compl (h.on i).2 d)⟩
  · conv_rhs => rw [← insert_erase (mem_univ i), inf_insert, sup_insert, ← inf_assoc, ← sup_assoc, inf_right_comm _ _ (Z i), inf_of_le_right (over_subsystemClassMk.1 (h.part i)).2.1]

theorem share_le {M : Lin} [Tensor M] [Complete M] [IsRich M] (ψ : Spot L.S.V.const L.S.V.field M) (i) : ψ.share (common N A G D Z) ≤ ψ.share (subsystemClassMk (Z i) (N ⊓ G i) (A ⊔ D i)) := by
  obtain ⟨P, p, -, e⟩ := h.exists_factor i
  rw [← ψ.share_mul_full (h.part i) p]
  exact ψ.share_mono h.isOver_common ((h.part i).mul (over_full.2 p)) (e ▸ subsystemClassMk_le (le_inf (over_subsystemClassMk.1 h.isOver_common).2.1 (inf_le_right.trans (inf_le (mem_univ i)))))

theorem colength_le : colength (common N A G D Z) ≤ ∑ i, colength (subsystemClassMk (Z i) (N ⊓ G i) (A ⊔ D i)) := by
  have one (i) : colength (subsystemClassMk (Z i) (N ⊓ G i) (A ⊔ D i)) = exc (N ⊓ univ.inf G) (Z i) / exc (N ⊓ univ.inf G) (A ⊔ univ.sup D) := by
    obtain ⟨P, p, s, e⟩ := h.exists_factor i
    rw [excess_eq_rank_sub_rank_inf₂ _ (Z i), ← colength_subsystemClassMk, ← e]
    simp only [colength, whole_mul, SubsystemClass.sub_mul, whole_full, sub_full, Sys.size_mul, Sys.rank_mul, s, ← _root_.sub_mul, mul_div_mul_right _ _ p.pos.ne']
  simp only [one, ← sum_div]
  rw [common, colength_subsystemClassMk, ← excess_of_ge₂ (over_subsystemClassMk.1 h.isOver_common).2.1]
  refine div_le_div_of_nonneg_right ((excess_inf_le₂ ..).trans ?_) (exc_nonneg ..)
  rw [excess_eq_zero₂.2 inf_le_left, zero_add]
  generalize N ⊓ univ.inf G = W
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp [exc]
  | cons i s _ h => grw [inf_cons, sum_cons, excess_inf_le₂, h]

end Apart
end RankTwoForms.Nagata
