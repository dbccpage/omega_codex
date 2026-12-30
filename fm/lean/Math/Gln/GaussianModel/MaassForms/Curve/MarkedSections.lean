import Gln.GaussianModel.MaassForms.Curve.Sections

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]

namespace Curve

variable {C : Curve Ω G P} {T : Frame Ω G P} {E : Divisor G P} {A B S X : Ω.Sub ι} {w w' ε : ℝ} {M N : Marking Ω G P ι}

namespace Var

variable (v : C.Var)

@[simp] theorem h0m_empty (A : Ω.Sub ι) : v.h0m ∅ A = v.h0 A := Roch.h0m_empty v A
@[simp] theorem markedHeight_empty (A : Ω.Sub ι) : v.htm ∅ A = v.ht A := Roch.markedHeight_empty_eq v A
@[simp] theorem stepm_empty (A : Ω.Sub ι) : v.markedStep ∅ A = v.step A := Roch.stepm_empty v A
theorem h0m_perm (g) (M : Marking Ω G P ι) (A) : v.h0m ((fun m => (m.1, perm g m.2)) '' M) (perm g A) = v.h0m M A := Roch.h0m_perm v g M A
theorem h0m_nonneg (M : Marking Ω G P ι) (A w) : 0 ≤ v.h0m M A w := Roch.h0m_nonneg v M A w
theorem h0m_of_nonpos (M : Marking Ω G P ι) (A) (l : w ≤ 0) : v.h0m M A w = 0 := Roch.h0m_of_nonpos v M A l

variable (k : v.IsMarking M)
include k

section

variable (m : T ∈ v.frames) (o : ∀ m ∈ M, On T.sitesᶜ m.2) (a : v.dom T A)
include m o a

theorem rk_Γ_marks : rk (v.Γ T A ⊓ T.marks M) = T.unit * v.h0m M A T.width := Roch.rk_Γ_marks v m a.2 k o
theorem rk_Γ_marks_inf (d : v.Div E) (free : ∀ m ∈ M, Disjoint m.1 E) :
    rk (v.Γ T A ⊓ T.marks M ⊓ (T.K E).pow ι) = T.unit * v.h0m M A (T.width - E.mass) := Roch.rk_Γ_marks_inf v m a.2 k o d free
theorem rk_Γ_marks_inf_pt (ψ : Profile G) : rk (v.Γ T A ⊓ T.marks M ⊓ (T.K (ψ.about v.pt)).pow ι) = T.unit * v.h0m M A (T.width - ψ.mass) := by
  have := (Roch.level_Γ v m a.2 k o).pt ψ
  rw [excess_eq_rank_sub_rank_inf₂, v.rk_Γ_marks k m o a] at this; linarith
theorem tendsto_dist_markedStep : Tendsto (fun α : Profile G =>
    dist (v.Γ T A ⊓ T.marks M ⊔ (T.K (α.about v.pt)).pow ι) (T.mark (α.about v.pt) (v.markedStep M A T.width)) / α.mass) (thin G) (𝓝 0) :=
  (Roch.val_Γ v k a.1 m a.2 o).dist
theorem Γ_markedStep (l : T.width ≤ w) : v.Γ T (v.markedStep M A w) ⊓ T.marks M = v.Γ T A ⊓ T.marks M :=
  le_antisymm (inf_le_inf_right _ (v.Γ_mono T (Roch.stepm_le v a.1 w)))
    (le_inf ((Roch.le_Γ_stepm v k a.1 m a.2 o).trans (v.Γ_mono T (Roch.stepm_mono v k a.1 a.1 le_rfl le_rfl l))) inf_le_right)

end

theorem monotone_h0m (a : v.field A) : Monotone (v.h0m M A) := fun _ _ => Roch.h0m_mono v k le_rfl le_rfl
theorem convexOn_h0m (a : v.field A) : ConvexOn ℝ .univ (v.h0m M A) := Roch.convexOn_h0m v k a
theorem h0m_le_add (a : v.field A) (l : w ≤ w') : v.h0m M A w' ≤ v.h0m M A w + (w' - w) * rk A := Roch.h0m_le_add v k a l
theorem h0m_mono (a : v.field A) (b : v.field B) (s : N ⊆ M) (l : A ≤ B) (w) : v.h0m M A w ≤ v.h0m N B w := Roch.h0m_mono v k s l le_rfl
theorem h0m_sup_inf (a : v.field A) (b : v.field B) (w) : v.h0m M A w + v.h0m M B w ≤ v.h0m M (A ⊔ B) w + v.h0m M (A ⊓ B) w :=
  Roch.h0m_sup_inf v k A B w
theorem markedH0_le_of_excess (a : v.field A) (w) (p : 0 < ε) : ∃ δ > 0, ∀ B, v.field B → exc B A ≤ δ → v.h0m M B w ≤ v.h0m M A w + ε :=
  (Roch.markedH0_le_add_of_excess v k A w p).imp fun _ => .imp_right fun h B _ => h B
theorem bddAbove_range_mul_rk_sub_h0m (a : v.Subbundle₃ A) : BddAbove (.range fun w => w * rk A - v.h0m M A w) := by
  obtain ⟨E, d, l⟩ := Roch.exists_above k
  refine ⟨v.ht A + E.mass * rk A, Set.forall_mem_range.2 fun w => ?_⟩
  obtain ⟨T, m, rfl, f, -, o⟩ := Roch.exists_off k A A w
  have := rk_mono (inf_le_inf_left (v.Γ T A) (Roch.K_le_marks (T := T) l))
  rw [← Roch.Γ_sub v m f d, Roch.rk_Γ v (v.sub_mem m d) f, Roch.rk_Γ_marks v m f k o, Frame.sub_unit, mul_le_mul_iff_right₀ T.unit_pos, Frame.sub_width] at this
  linarith [v.le_ht a (T.width - E.mass)]
theorem mul_rk_sub_h0m_le_markedHeight (a : v.Subbundle₃ A) (w) : w * rk A - v.h0m M A w ≤ v.htm M A := by rw [htm]; exact le_ciSup (v.bddAbove_range_mul_rk_sub_h0m k a) w
theorem tendsto_markedHeight (a : v.Subbundle₃ A) : Tendsto (fun w => w * rk A - v.h0m M A w) atTop (𝓝 (v.htm M A)) := by
  rw [htm]; exact tendsto_atTop_ciSup (Roch.monotone_defect v k a.1) (v.bddAbove_range_mul_rk_sub_h0m k a)
theorem markedHeight_sup_add_inf_le (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) : v.htm M (A ⊔ B) + v.htm M (A ⊓ B) ≤ v.htm M A + v.htm M B :=
  le_of_tendsto_of_tendsto' ((v.tendsto_markedHeight k (by in_class)).add (v.tendsto_markedHeight k (by in_class))) ((v.tendsto_markedHeight k a).add (v.tendsto_markedHeight k b))
    fun w => by linear_combination Roch.h0m_sup_inf v k A B w + w * rk_sup_add_inf A B
theorem isClosed_setOf_markedHeight_le (h : ℝ) : IsClosed {A : Ω.Sub ι | v.Subbundle₃ A ∧ v.htm M A ≤ h} := by
  convert (v.field.closed ι).inter (isClosed_iInter fun w => Roch.isClosed_h0m v k w (f := fun A => w * rk A - h) (by fun_prop)) using 1
  ext A; simp only [Set.mem_inter_iff, Set.mem_iInter, sub_le_comm (b := h)]
  refine ⟨fun a => ⟨a.1.1, fun w => (v.mul_rk_sub_h0m_le_markedHeight k a.1 w).trans a.2⟩, fun a => ⟨v.subbundle_iff₂.2 ⟨a.1, h, fun w => le_trans ?_ (a.2 w)⟩, by rw [htm]; exact ciSup_le a.2⟩⟩
  exact sub_le_sub_left (v.h0m_empty A ▸ v.h0m_mono k a.1 a.1 (Set.empty_subset M) le_rfl w) _

theorem stepm_le (a : v.field A) (w) : v.markedStep M A w ≤ A := Roch.stepm_le v a w
theorem bdl_stepm_of_field (a : v.field A) (w) : v.Subbundle₃ (v.markedStep M A w) := by
  rw [subbundle_iff₂, ← h0m_empty]
  exact ⟨Roch.field_stepm v k a w, _, fun t => (sub_le_sub_left (Roch.h0m_mono v k (Set.empty_subset M) le_rfl le_rfl) _).trans (Roch.defect_stepm_le v k a w t)⟩
theorem on_stepm {R : Set Site} (a : v.field A) (o : On R A) (o' : ∀ m ∈ M, On R m.2) (w) : On R (v.markedStep M A w) :=
  Roch.on_stepm v k a o o' w
theorem stepm_mono (a : v.field A) (b : v.field B) (s : N ⊆ M) (l : A ≤ B) (h : w ≤ w') : v.markedStep M A w ≤ v.markedStep N B w' :=
  Roch.stepm_mono v k a b s l h
theorem stepm_stepm (a : v.field A) (w w') : v.markedStep M (v.markedStep M A w) w' = v.markedStep M A (min w w') := Roch.stepm_stepm v k a w w'
theorem h0m_stepm_of_le (a : v.field A) (l : w ≤ w') : v.h0m M (v.markedStep M A w') w = v.h0m M A w := Roch.h0m_stepm_of_le v k a l
theorem h0m_stepm_of_ge (a : v.field A) (l : w ≤ w') : v.h0m M (v.markedStep M A w) w' = w' * rk (v.markedStep M A w) - v.htm M (v.markedStep M A w) :=
  Roch.h0m_stepm_of_ge v k a l
theorem markedStep_le_of_h0m (a : v.field A) (x : v.field X) (l : X ≤ A) (h : v.h0m M A w ≤ v.h0m M X w) : v.markedStep M A w ≤ X :=
  Roch.stepm_le_of_eq v x l ((v.h0m_mono k x a le_rfl l w).antisymm h)
theorem tendsto_stepm (a : v.Subbundle₃ A) : Tendsto (v.markedStep M A) atTop (𝓝 A) := Roch.tendsto_stepm v k a.1 (v.bddAbove_range_mul_rk_sub_h0m k a)
theorem tendsto_markedStep_left (a : v.field A) (w) : Tendsto (v.markedStep M A) (𝓝[≤] w) (𝓝 (v.markedStep M A w)) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨δ, d, h⟩ := (Roch.supermodular v k A w).stable p
  simp only [← Roch.stepm_eq v k a, Roch.h0m_stepm v k a] at h
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt d (rk A)
  filter_upwards [Icc_mem_nhdsLE (sub_lt_self w q)] with t i
  have s := v.stepm_mono k a a le_rfl le_rfl i.2
  have x := Roch.field_stepm v k a t
  rw [dist_of_le s, ← excess_of_ge₂ s]
  exact (h _ ⟨x, v.stepm_le k a t⟩ (by nlinarith [v.monotone_h0m k x i.2, Roch.h0m_stepm v k a t, v.h0m_le_add k a i.2, i.1, rk_nonneg A])).1
theorem tendsto_h0m_sub (n : v.IsMarking N) (a : v.Subbundle₃ A) (r : ℝ) :
    Tendsto (fun w => v.h0m M A w - v.h0m N A (w - r)) atTop (𝓝 (v.htm N A - v.htm M A + r * rk A)) :=
  ((((v.tendsto_markedHeight n a).comp (tendsto_atTop_add_const_right _ (-r) tendsto_id)).sub (v.tendsto_markedHeight k a)).add_const _).congr fun w => by
    simp only [comp_apply, id, ← sub_eq_add_neg]; ring

variable (n : v.IsMarking N) (d : v.Div E) (free : ∀ m ∈ M, Disjoint m.1 E) (below : ∀ m ∈ N, m.1 ≤ E)
include n d free below

theorem h0m_le_union (a : v.field A) (w) : v.h0m M A (w - E.mass) ≤ v.h0m (M ∪ N) A w := by
  have p := min_le_right w 0
  simpa [h0m_of_nonpos, p.trans E.mass_nonneg] using (Roch.cost_markedH0_sub_mono v k n d free below (le_refl A) (min_le_left w 0)).2
theorem markedStep_le_union (a : v.field A) (w) : v.markedStep M A (w - E.mass) ≤ v.markedStep (M ∪ N) A w := by
  have u := Roch.marking_union k n
  obtain ⟨T, m, rfl, f, -, o⟩ := Roch.exists_off u A A w
  refine Roch.stepm_le_stepm v k a m f (fun m i => o m (.inl i)) u a f o d free ?_
  rw [Roch.marks_union, ← inf_assoc]; exact inf_le_inf_left _ (Roch.K_le_marks below)
theorem cost_markedHeight_union_sub_sub_mem_Icc (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) (l : A ≤ B) :
    v.htm (M ∪ N) B - v.htm M B - (v.htm (M ∪ N) A - v.htm M A) ∈ Set.Icc 0 (E.mass * (rk B - rk A)) := by
  have u := Roch.marking_union k n
  have h (w : ℝ) := Roch.cost_markedH0_sub_mono v k n d free below l (le_refl w)
  have x := le_of_tendsto_of_tendsto' (v.tendsto_h0m_sub k u a 0) (v.tendsto_h0m_sub k u b 0) fun w => by rw [sub_zero]; exact (h w).1
  have y := le_of_tendsto_of_tendsto' (v.tendsto_h0m_sub u k a E.mass) (v.tendsto_h0m_sub u k b E.mass) fun w => (h w).2
  constructor <;> linarith
theorem cost_markedHeight_union_sub_h0m_mem_Icc (a : v.Subbundle₃ A) (w) : v.htm (M ∪ N) A - v.htm M A - (v.h0m M A w - v.h0m (M ∪ N) A w) ∈
    Set.Icc 0 (v.h0m M A (w - E.mass) + v.htm M A - (w - E.mass) * rk A) := by
  have u := Roch.marking_union k n
  have h := (eventually_ge_atTop w).mono fun _ l => Roch.cost_markedH0_sub_mono v k n d free below (le_refl A) l
  have x := ge_of_tendsto (v.tendsto_h0m_sub k u a 0) (b := v.h0m M A w - v.h0m (M ∪ N) A w) (h.mono fun _ h => by rw [sub_zero]; exact h.1)
  have y := ge_of_tendsto (v.tendsto_h0m_sub u k a E.mass) (h.mono fun _ => And.right)
  constructor <;> linarith [v.mul_rk_sub_h0m_le_markedHeight k a w]

end Var

end Curve

end Maass
