import Gln.GaussianModel.Foundations.Lines.Calculus.Limits

namespace GaussianFoundations.Lines
open Filter Topology ENNReal NNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {α : Type*} {R S T U : Set Λ} {i j : Λ}
  {X Y Z X' Y' V W C K C' K' : L}
include Λ

namespace Exact
variable (S)

theorem inf_le_sup_iff (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hV : Lies Sᶜ V := by legs)
    (hW : Lies Sᶜ W := by legs) : X ⊓ V ≤ Y ⊔ W ↔ X ≤ Y ∨ V ≤ W := by
  rw [← excess_eq_zero .univ (lies_univ _) (lies_univ _), excess_mul S Sᶜ, mul_eq_zero, excess_eq_zero S, excess_eq_zero Sᶜ]
theorem le_of_le_sup (l : X ≤ Y ⊔ W) (n : W ≠ ⊤) (hX : Lies S X := by legs) (hY : Lies S Y := by legs)
    (hW : Lies Sᶜ W := by legs) : X ≤ Y := by simpa [l, n] using inf_le_sup_iff S hX hY lies_top hW
theorem le_of_inf_le (l : X ⊓ V ≤ Y) (n : V ≠ ⊥) (hX : Lies S X := by legs) (hY : Lies S Y := by legs)
    (hV : Lies Sᶜ V := by legs) : X ≤ Y := by simpa [l, n] using inf_le_sup_iff S hX hY hV lies_bot
theorem inf_eq_bot (hX : Lies S X := by legs) (hV : Lies Sᶜ V := by legs) : X ⊓ V = ⊥ ↔ X = ⊥ ∨ V = ⊥ := by
  simpa using inf_le_sup_iff S hX lies_bot hV lies_bot
theorem sup_eq_top (hX : Lies S X := by legs) (hV : Lies Sᶜ V := by legs) : X ⊔ V = ⊤ ↔ X = ⊤ ∨ V = ⊤ := by
  simpa using inf_le_sup_iff S lies_top hX lies_top hV

theorem sup_inf (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hV : Lies Sᶜ V := by legs) :
    (X ⊔ Y) ⊓ V = X ⊓ V ⊔ Y ⊓ V := by
  have k (F G : L) (f : FinRank S F) (g : FinRank Sᶜ G) : (F ⊔ Y) ⊓ G ≤ F ⊓ G ⊔ Y ⊓ G := by
    have a := excess_split' .univ (Y ⊓ G) (inf_le_inf_right G (le_sup_left : F ≤ F ⊔ Y))
    rw [excess_mul_rank' S Sᶜ, excess_mul_rank' S Sᶜ, excess_sup_self S] at a
    exact (excess_eq_zero .univ).1 ((ENNReal.add_left_inj (mul_ne_top (excess_ne_top S F Y) g.2)).1 (by rw [← a, zero_add]))
  refine le_antisymm (le_of_inf_finRank Sᶜ fun G g => ?_) (by order)
  refine Lines.le_of_inf_le ((directedOn_finRank S X).directed_val.mono_comp _ fun _ _ l => sup_le_sup_right l Y)
    (inf_le_left.trans (inf_le_left.trans (sup_le ?_ ?_))) fun ⟨F, f, l⟩ => ?_
  · exact le_of_finRank S fun F l f => le_iSup_of_le ⟨F, f, l⟩ le_sup_left
  · exact le_iSup_of_le ⟨⊥, finRank_bot, bot_le⟩ le_sup_right
  · exact le_trans (by dsimp; order) ((k F (V ⊓ G) f (by legs)).trans (by gcongr <;> exact inf_le_left))

theorem sup_inf' (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hV : Lies Sᶜ V := by legs) :
    V ⊓ (X ⊔ Y) = V ⊓ X ⊔ V ⊓ Y := by simpa only [inf_comm V] using sup_inf S hX hY hV

theorem inf_mixed (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hV : Lies Sᶜ V := by legs) :
    X ⊓ (Y ⊔ V) = X ⊓ Y ⊔ X ⊓ V := by
  refine le_antisymm (le_of_mem fun x m => ?_) le_inf_sup
  simp only [mem_inf, mem_sup_iff_sub] at m
  obtain ⟨a, y, b, c⟩ := m
  have d := mem_of_le (sup_inf S hX hY hV).le (mem_inf.2 ⟨sub_mem (mem_sup_left a) (mem_sup_right b), c⟩)
  obtain ⟨z, p, q⟩ := mem_sup_iff_sub.1 d
  refine mem_sup.2 ⟨x - z, mem_inf.2 ⟨sub_mem a (mem_inf.1 p).1, ?_⟩, z, p, by simp⟩
  convert add_mem (mem_inf.1 q).1 b using 1; abel

theorem inf_sup (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hV : Lies Sᶜ V := by legs) :
    X ⊓ Y ⊔ V = (X ⊔ V) ⊓ (Y ⊔ V) := by
  rw [← inf_sup_assoc_of_le Y le_sup_right, inf_comm (X ⊔ V), inf_mixed S hY hX hV, sup_assoc, inf_comm Y X,
    sup_eq_right.2 (inf_le_right : Y ⊓ V ≤ V)]
theorem inf_sup' (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hV : Lies Sᶜ V := by legs) :
    V ⊔ X ⊓ Y = (V ⊔ X) ⊓ (V ⊔ Y) := by simpa only [sup_comm V] using inf_sup S hX hY hV
theorem sup_mixed (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hV : Lies Sᶜ V := by legs) :
    X ⊔ Y ⊓ V = (X ⊔ Y) ⊓ (X ⊔ V) := by
  rw [sup_inf_assoc_of_le Y le_sup_left, inf_mixed S hY hX hV, ← sup_assoc, sup_eq_left.2 (inf_le_right : Y ⊓ X ≤ X)]

theorem inf_iSup {X : ι → L} (hX : ∀ n, Lies S (X n) := by legs) (hV : Lies Sᶜ V := by legs) :
    V ⊓ ⨆ n, X n = ⨆ n, V ⊓ X n := by
  refine le_antisymm ?_ (iSup_le fun n => inf_le_inf_left V (le_iSup X n))
  rw [← iSup_plift_down X, inf_iSup_finset]
  refine iSup_le fun s => (Finset.sup_induction (p := fun Z => Lies S Z ∧ V ⊓ Z ≤ ⨆ n, V ⊓ X n) (by simp) (fun _ a _ b => ?_)
    fun n _ => ⟨hX _, le_iSup_of_le _ le_rfl⟩).2
  exact ⟨a.1.sup b.1, (sup_inf' S a.1 b.1).trans_le (sup_le a.2 b.2)⟩
theorem iSup_inf {X : ι → L} (hX : ∀ n, Lies S (X n) := by legs) (hV : Lies Sᶜ V := by legs) :
    (⨆ n, X n) ⊓ V = ⨆ n, X n ⊓ V := by simpa only [inf_comm V] using inf_iSup S hX hV

theorem prod_inf_sup (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hV : Lies Sᶜ V := by legs)
    (hW : Lies Sᶜ W := by legs) : X ⊓ V ⊓ (Y ⊔ W) = X ⊓ Y ⊓ V ⊔ X ⊓ (V ⊓ W) := by
  rw [inf_assoc, sup_comm, inf_mixed Sᶜ hV hW, ← inf_eq_right.2 (sup_le inf_le_left inf_le_left : V ⊓ W ⊔ V ⊓ Y ≤ V)]
  refine le_antisymm (le_trans (b := V ⊓ (X ⊓ (Y ⊔ V ⊓ W))) (by order) ?_) (by order)
  rw [inf_mixed S hX hY, ← inf_sup_assoc_of_le _ (by order), inf_comm V]

theorem grid (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hV : Lies Sᶜ V := by legs) (hW : Lies Sᶜ W := by legs) :
    (X ⊔ V) ⊓ (Y ⊔ W) = X ⊓ Y ⊔ X ⊓ W ⊔ Y ⊓ V ⊔ V ⊓ W := by
  have a : (X ⊔ V) ⊓ (Y ⊔ W) ≤ X ⊓ Y ⊔ X ⊓ W ⊔ Y ⊓ V ⊔ V ⊓ W ⊔ X := calc
    _ ≤ (X ⊔ V) ⊓ (X ⊔ Y ⊔ W) := by order
    _ = X ⊔ (V ⊓ W ⊔ (V ⊓ X ⊔ V ⊓ Y)) := by
      rw [sup_inf_assoc_of_le V (by order), sup_comm _ W, inf_mixed Sᶜ hV hW, sup_inf' S hX hY hV]
    _ ≤ _ := by rw [inf_comm V Y]; order
  refine le_antisymm ((le_inf a inf_le_right).trans ?_) (by order)
  rw [sup_inf_assoc_of_le X (by order), inf_mixed S hX hY hW]; order

theorem indep_inf {X Z : α → L} (h : iSupIndep X) (l : ∀ n, Z n ≤ X n) (hX : ∀ n, Lies S (X n) := by legs)
    (hV : Lies Sᶜ V := by legs) : (⨆ n, Z n) ⊓ V = ⨆ n, Z n ⊓ V := by
  classical
  refine le_antisymm ?_ (iSup_le fun n => inf_le_inf_right V (le_iSup Z n))
  calc _ ≤ (⨆ n, Z n) ⊓ ((⨆ n, X n) ⊓ V) := le_inf inf_le_left (inf_le_inf_right V (iSup_mono l))
    _ ≤ _ := by
      rw [iSup_inf S hX hV, inf_indep h l fun _ => inf_le_left]
      exact iSup_mono fun n => inf_le_inf_left _ inf_le_right

theorem isCompl (h : IsCompl C K) (h' : IsCompl C' K') (hC : Lies S C := by legs) (hK : Lies S K := by legs)
    (hC' : Lies Sᶜ C' := by legs) (hK' : Lies Sᶜ K' := by legs) : IsCompl (C ⊓ C') (K ⊔ K') := by
  refine .of_eq (by simp [prod_inf_sup S hC hK hC' hK', h.inf_eq_bot, h'.inf_eq_bot]) ?_
  rw [← sup_assoc, sup_comm _ K, sup_mixed S hK hC hC', h.symm.sup_eq_top, top_inf_eq, sup_assoc, h'.sup_eq_top, sup_top_eq]

theorem proj_eq (h : Disjoint C K) (hC : Lies S C := by legs) (hK : Lies S K := by legs) (hV : Lies Sᶜ V := by legs) :
    proj C K V = C ⊓ V := by rw [proj, inf_comm, sup_comm, inf_mixed S hC hK hV, h.eq_bot, bot_sup_eq]
theorem proj_le (h : Disjoint C K) (l : Z ≤ V) (hC : Lies S C := by legs) (hK : Lies S K := by legs) (hV : Lies Sᶜ V := by legs) :
    proj C K Z ≤ V := (proj_mono l).trans ((proj_eq S h).trans_le inf_le_right)
theorem proj_mem₂ (h : IsCompl C K) {x : ElementGroup L} (m : x ∈ V) (hC : Lies S C := by legs) (hK : Lies S K := by legs)
    (hV : Lies Sᶜ V := by legs) : pr h x ∈ V := mem_of_le (proj_le S h.disjoint le_rfl) (projection_mem_proj h m)

theorem proj_proj_of_lies (h : IsCompl C K) (h' : IsCompl C' K') (x : ElementGroup L) (hC : Lies S C := by legs) (hK : Lies S K := by legs)
    (hC' : Lies Sᶜ C' := by legs) (hK' : Lies Sᶜ K' := by legs) : pr h (pr h' x) = pr (isCompl S h h' hC hK hC' hK') x :=
  ((proj_eq_iff₂ _).2 ⟨mem_inf.2 ⟨Lines.proj_mem₂ .., proj_mem₂ S h (Lines.proj_mem₂ ..)⟩,
    mem_sup.2 ⟨_, sub_proj_mem₂ h (pr h' x), _, sub_proj_mem₂ h' x, by abel⟩⟩).symm

theorem proj_comm_of_lies (h : IsCompl C K) (h' : IsCompl C' K') (x : ElementGroup L) (hC : Lies S C := by legs) (hK : Lies S K := by legs)
    (hC' : Lies Sᶜ C' := by legs) (hK' : Lies Sᶜ K' := by legs) : pr h (pr h' x) = pr h' (pr h x) := by
  rw [proj_proj_of_lies S h h' x, proj_proj_of_lies Sᶜ h' h x]; simp only [inf_comm, sup_comm]

theorem proj_inf (h : Disjoint C K) (hC : Lies S C := by legs) (hK : Lies S K := by legs) (hX : Lies S X := by legs)
    (hV : Lies Sᶜ V := by legs) : proj C K (X ⊓ V) = proj C K X ⊓ V := by
  have e : (V ⊔ K) ⊓ C = C ⊓ V := proj_eq S h
  rw [proj, sup_comm, sup_mixed S hK hX hV, inf_assoc, sup_comm K V, e, ← inf_assoc, sup_comm, proj]

theorem proj_proj (h : IsCompl C K) (h' : IsCompl C' K') (hC : Lies S C := by legs) (hK : Lies S K := by legs)
    (hC' : Lies Sᶜ C' := by legs) (hK' : Lies Sᶜ K' := by legs) : proj C K (proj C' K' Z) = proj (C ⊓ C') (K ⊔ K') Z := by
  refine SetLike.ext fun x => ?_
  simp [mem_proj h, mem_proj h', mem_proj (isCompl S h h'), proj_proj_of_lies S h h']

theorem proj_comm (h : IsCompl C K) (h' : IsCompl C' K') (hC : Lies S C := by legs) (hK : Lies S K := by legs)
    (hC' : Lies Sᶜ C' := by legs) (hK' : Lies Sᶜ K' := by legs) : proj C K (proj C' K' Z) = proj C' K' (proj C K Z) := by
  rw [proj_proj S h h', proj_proj Sᶜ h' h, inf_comm, sup_comm]

end Exact
end GaussianFoundations.Lines
