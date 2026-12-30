import Gln.GaussianModel.MaassForms.Line.Values.Defs
import Gln.GaussianModel.MaassForms.Line.Interpolation.CellLists
import Gln.GaussianModel.MaassForms.Curve.MarkedSections
import Gln.GaussianModel.MaassForms.Curve.Extension

noncomputable section
namespace Maass.Line
open GaussianFoundations GaussianFoundations.Galois Filter Topology Set
variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
  {C : Curve k G P} {T T' : Frame k G P} {M N : Problem k G P} {A B E E' : Divisor G P} {S Y Y' : k.Sub Unit} {D D' : ℝ} {R R' : Set Site} {J : Type*}

theorem le_sol : S ≤ sol T M ↔ S ≤ T.K 0 ∧ ∀ m ∈ M, S ≤ T.K m.1 ⊔ m.2 := by simp only [sol, le_inf_iff, le_iInf_iff]
theorem sol_le : sol T M ≤ T.K 0 := inf_le_left
theorem sol_le_mark {m} (h : m ∈ M) : sol T M ≤ T.K m.1 ⊔ m.2 := (le_sol.1 le_rfl).2 m h
theorem sol_insert : sol T (insert (E, Y) M) = sol T M ⊓ (T.K E ⊔ Y) := eq_of_forall_le_iff fun _ => by simp only [le_inf_iff, le_sol, forall_mem_insert]; tauto

theorem sol_range [Fintype J] (E : J → Divisor G P) (Y : J → k.Sub Unit) :
    sol T (range fun j => (E j, Y j)) = T.K 0 ⊓ Finset.univ.inf fun j => T.K (E j) ⊔ Y j := eq_of_forall_le_iff fun _ => by simp only [le_sol, forall_mem_range]; simp

theorem sol_map (j : SitedFieldEmbedding k k') : sol (T.map j) (Prod.map id (j ·) '' M) = j (sol T M) := by simp only [sol, iInf_image]; simp

theorem on_sol (o : MarksOn R M) : On (T.sites ∪ R) (sol T M) :=
  (On _).inf (On.inl (T.on_K _)) (on_iInf fun m => on_iInf fun h => (On _).sup (On.inl (T.on_K _)) (On.inr (o m h)))

theorem exists_marksOn (M : Problem k G P) [Finite M] : ∃ R : Set Site, R.Countable ∧ MarksOn R M :=
  (exists_on_family fun m : M => m.1.2).imp fun _ h => ⟨h.1, fun m k => h.2 ⟨m, k⟩⟩

theorem MarksOn.compl (o : MarksOn R M) (d : Disjoint R' R) : MarksOn R'ᶜ M := fun m h => On.compl (o m h) d
@[simp] theorem marksOn_insert : MarksOn R (insert (E, Y) M) ↔ On R Y ∧ MarksOn R M := forall_mem_insert
@[simp] theorem marksOn_union : MarksOn R (M ∪ N) ↔ MarksOn R M ∧ MarksOn R N := by simp only [MarksOn, mem_union, or_imp, forall_and]
@[simp] theorem marksOn_range {E : J → Divisor G P} {Y : J → k.Sub Unit} : MarksOn R (range fun j => (E j, Y j)) ↔ ∀ j, On R (Y j) := forall_mem_range
@[simp] theorem marksOn_map (j : SitedFieldEmbedding k k') : MarksOn R (Prod.map id (j ·) '' M) ↔ MarksOn R M := by simp only [MarksOn, forall_mem_image]; simp

variable (C M) in
theorem exists_frame [Finite M] (D : ℝ) : ∃ T ∈ C.frames, T.width = D ∧ MarksOn T.sitesᶜ M := by
  obtain ⟨R, c, o⟩ := exists_marksOn M
  exact (C.exists_frame D c).imp fun _ h => ⟨h.1, h.2.1, o.compl h.2.2⟩

variable [IsRich k] [Finite M] [Finite N]

theorem rk_sol (m : T ∈ C.frames) (o : MarksOn T.sitesᶜ M) : rk (sol T M) = T.unit * count C M T.width := by
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  obtain ⟨Ω, _, _, _, P', _, _, C', e, v, -, -, g, -, f, r⟩ := C.exists_var x
  let M' : Marking Ω G P' Unit := Prod.map (Divisor.push e.pt e.injective) (e.emb ·) '' M
  have mk : v.IsMarking M' := ⟨toFinite _, forall_mem_image.2 fun m _ y n => by
    obtain ⟨y, rfl⟩ := not_not.1 (mt (Divisor.push_apply_of_notMem e.pt e.injective m.1) n); exact r y,
    forall_mem_image.2 fun m _ => by rw [g]; exact ⟨m.2, trivial, rfl⟩⟩
  have pw (X : Ω.Sub Unit) : X.pow Unit = X := by ext; simp [Unique.forall_iff]
  have key {T} (m : T ∈ C.frames) (o : MarksOn T.sitesᶜ M) : rk (sol T M) / T.unit = v.h0m M' ⊤ T.width := by
    have h := v.rk_Γ_marks (T := e.frame T) (A := ⊤) mk (f ▸ mem_image_of_mem _ m)
      (forall_mem_image.2 fun a h => e.sites_eq m ▸ e.emb.on (o a h)) (Class.top _)
    rw [e.unit_eq m, e.width_eq m, v.Γ_const (f ▸ mem_image_of_mem _ m) (Class.top _) (Class.top _)] at h
    rw [div_eq_iff T.unit_pos.ne', mul_comm, ← h, ← e.emb.rk_eq]
    refine congrArg rk (eq_of_forall_le_iff fun X => ?_)
    simp only [sol, Frame.marks, M', iInf_image, Frame.mark, pw, Prod.map_fst, Prod.map_snd, e.K_push m, e.K_zero m,
      ← sup_inf_assoc_of_le _ (e.emb.mono (T.K_le _))]
    simp +contextual
  have : count C M T.width = rk (sol T M) / T.unit := by
    unfold count; exact IsGreatest.csSup_eq ⟨⟨T, m, rfl, o, rfl⟩, by rintro _ ⟨T', m', w, o', rfl⟩; rw [key m o, key m' o', w]⟩
  rw [this, mul_div_cancel₀ _ T.unit_pos.ne']

theorem excess_solutionSpace (m : T ∈ C.frames) (o : MarksOn T.sitesᶜ M) (y : On T.sitesᶜ Y) : exc (sol T M) (T.K E ⊔ Y) = T.unit * excess C M T.width E Y := by
  rw [excess_eq_rank_sub_rank_inf₂, ← sol_insert, rk_sol m o, rk_sol m (by simp [*]), excess, mul_sub]

theorem excess_eq_zero (m : T ∈ C.frames) (o : MarksOn T.sitesᶜ M) (y : On T.sitesᶜ Y) : excess C M T.width E Y = 0 ↔ sol T M ≤ T.K E ⊔ Y := by
  rw [← excess_eq_zero₂, excess_solutionSpace m o y, mul_eq_zero_iff_left T.unit_pos.ne']

theorem count_map [IsRich k'] (j : SitedFieldEmbedding k k') {C' : Curve k' G P} (h : ∀ T ∈ C.frames, T.map j ∈ C'.frames) :
    count C' (Prod.map id (j ·) '' M) D = count C M D := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C M D
  have := rk_sol (h T m) ((marksOn_map j).2 o)
  rw [sol_map, j.rk_eq, rk_sol m o] at this
  exact (mul_left_cancel₀ T.unit_pos.ne' this).symm

theorem count_nonneg : 0 ≤ count C M D := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C M D
  exact nonneg_of_mul_nonneg_right (rk_sol m o ▸ rk_nonneg _) T.unit_pos

theorem count_le : count C M D ≤ max D 0 := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C M D
  simpa only [rk_sol m o, T.rk_K, Divisor.mass_zero, sub_zero, mul_le_mul_iff_right₀ T.unit_pos] using rk_mono (sol_le (T := T) (M := M))

theorem count_of_nonpos (h : D ≤ 0) : count C M D = 0 := (count_le.trans (max_le h le_rfl)).antisymm count_nonneg

theorem count_le_count (h : ∀ n ∈ N, ∃ m ∈ M, n.1 ≤ m.1 ∧ m.2 ≤ n.2) : count C M D ≤ count C N D := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C (M ∪ N) D
  rw [marksOn_union] at o
  rw [← mul_le_mul_iff_right₀ T.unit_pos, ← rk_sol m o.1, ← rk_sol m o.2]
  exact rk_mono (le_sol.2 ⟨sol_le, fun n k => (h n k).elim fun _ h => (sol_le_mark h.1).trans (sup_le_sup (T.K_anti h.2.1) h.2.2)⟩)

theorem count_anti (h : N ⊆ M) : count C M D ≤ count C N D := count_le_count fun n m => ⟨n, h m, le_rfl, le_rfl⟩

theorem excess_nonneg : 0 ≤ excess C M D E Y := sub_nonneg.2 (count_anti (subset_insert _ _))

theorem excess_le_add : excess C M D E' Y' ≤ excess C M D E Y + (E' - E).mass + E.mass * exc Y Y' := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C (insert (E, Y) (insert (E', Y') M)) D
  simp only [marksOn_insert] at o
  have a := excess_mark_le₂ T E (sol_le (M := M)) o.1 o.2.1
  have b := excess_triangle₄ (sol T M) (T.K E ⊔ Y') (T.K E' ⊔ Y')
  rw [excess_solutionSpace m o.2.2 o.1] at a; rw [excess_solutionSpace m o.2.2 o.2.1] at b
  rw [← mul_le_mul_iff_right₀ T.unit_pos]; linarith [excess_sup_right_le (T.K E) (T.K E') Y', T.excess_kernel_le E E']

theorem excess_of_mem (h : (E, Y) ∈ M) : excess C M D E Y = 0 := by rw [excess, insert_eq_of_mem h, sub_self]

@[simp] theorem excess_top : excess C M D E ⊤ = 0 := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C M D
  simp [excess_eq_zero m o]

theorem excess_le_mass : excess C M D E Y ≤ E.mass := by
  have := excess_le_add (C := C) (M := M) (D := D) (E := 0) (E' := E) (Y := ⊤) (Y' := Y)
  simpa using this

theorem excess_mono (e : E' ≤ E) (y : Y ≤ Y') : excess C M D E' Y' ≤ excess C M D E Y :=
  (excess_le_add (E := E) (Y := Y)).trans (by simp [tsub_eq_zero_of_le e, excess_eq_zero₂.2 y])

theorem excess_inf_le : excess C M D E (Y ⊓ Y') ≤ excess C M D E Y + excess C M D E Y' := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C (insert (E, Y) (insert (E, Y') M)) D
  simp only [marksOn_insert] at o
  rw [← mul_le_mul_iff_right₀ T.unit_pos, mul_add, ← excess_solutionSpace m o.2.2 o.1, ← excess_solutionSpace m o.2.2 o.2.1, ← excess_solutionSpace m o.2.2 ((On _).inf o.1 o.2.1)]
  simp only [sup_comm (T.K E)]
  rw [inf_sup_indep (On.indep_compl (T.on_K E) o.1).symm (On.indep_compl (T.on_K E) o.2.1).symm]; exact excess_inf_le₂ ..

theorem le_count [Fintype J] {E : J → Divisor G P} {Y : J → k.Sub Unit} (m : T ∈ C.frames) (o : ∀ j, On T.sitesᶜ (Y j)) (l : S ≤ T.K 0) :
    rk S - ∑ j, exc S (T.K (E j) ⊔ Y j) ≤ T.unit * count C (range fun j => (E j, Y j)) T.width := by
  rw [← rk_sol m (by simpa), sol_range]
  have := excess_finsetInf_le₇ S .univ fun j => T.K (E j) ⊔ Y j
  rw [excess_eq_rank_sub_rank_inf₂] at this; linarith [rk_mono (inf_le_inf_right (Finset.univ.inf fun j => T.K (E j) ⊔ Y j) l)]

theorem count_le_add [Fintype J] (E E' : J → Divisor G P) (Y Y' : J → k.Sub Unit) : count C (range fun j => (E j, Y j)) D ≤
    count C (range fun j => (E' j, Y' j)) D + ∑ j, ((E' j - E j).mass + (E j).mass * exc (Y j) (Y' j)) := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C ((range fun j => (E j, Y j)) ∪ range fun j => (E' j, Y' j)) D
  rw [marksOn_union] at o
  have o' := marksOn_range.1 o.2
  have a := le_count (E := E') m o' (sol_le (M := range fun j => (E j, Y j)))
  simp only [rk_sol m o.1, excess_solutionSpace m o.1 (o' _), ← Finset.mul_sum, ← mul_sub, mul_le_mul_iff_right₀ T.unit_pos, sub_le_iff_le_add] at a
  refine a.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => (excess_le_add (E := E j) (Y := Y j)).trans ?_))
  rw [excess_of_mem (mem_range_self j), zero_add]

theorem count_of_le [Fintype J] {E : J → Divisor G P} (Y : J → k.Sub Unit) (d : Pairwise fun i j => Disjoint (E i) (E j)) (w : ∑ j, (E j).mass ≤ D) :
    count C (range fun j => (E j, Y j)) D = D - ∑ j, (E j).mass * (1 - rk (Y j)) := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C (range fun j => (E j, Y j)) D
  have a := excess_disjoint_marks_eq_sum T (A := Y) (d.set_pairwise _) w (Class.top _) fun j _ => marksOn_range.1 o j
  simp only [excess_eq_rank_sub_rank_inf₂, inf_top_eq, top_inf_eq, ← sol_range, rk_sol m o, mul_assoc, ← Finset.mul_sum, rk_top, Nat.card_unique, Nat.cast_one,
    rk_space T ((Finset.sum_nonneg fun _ _ => Divisor.mass_nonneg _).trans w)] at a
  exact mul_left_cancel₀ T.unit_pos.ne' (by linarith)

theorem sol_sub (o : MarksOn T.sitesᶜ M) (f : ∀ m ∈ M, Disjoint E m.1) : sol (T.sub E) M = sol T M ⊓ T.K E := by
  refine eq_of_forall_le_iff fun X => ?_
  have e m (h : m ∈ M) : T.K (E + m.1) ⊔ m.2 = (T.K E ⊔ m.2) ⊓ (T.K m.1 ⊔ m.2) := by
    rw [T.K_add (f m h), inf_sup_indep (On.indep_compl (T.on_K _) (o m h)) (On.indep_compl (T.on_K _) (o m h))]
  simp +contextual only [le_inf_iff, le_sol, Frame.sub_K, add_zero, e]
  exact ⟨fun h => ⟨⟨h.1.trans (T.K_le _), fun m k => (h.2 m k).2⟩, h.1⟩, fun h => ⟨h.2, fun m k => ⟨le_sup_of_le_left h.2, h.1.2 m k⟩⟩⟩

variable (M) in
theorem exists_free (A : Divisor G P) {c : ℝ} (h : 0 ≤ c) : ∃ E : Divisor G P, E.mass = c ∧ Disjoint E A ∧ ∀ m ∈ M, Disjoint E m.1 := by
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  obtain ⟨B, b⟩ := (((toFinite M).image Prod.fst).insert A).bddAbove
  obtain ⟨ψ, e, d⟩ := B.exists_disjoint x h
  exact ⟨ψ.about x, by simpa, d.mono_right (b (.inl rfl)), fun m h => d.mono_right (b (.inr ⟨m, h, rfl⟩))⟩

theorem excess_bot (f : ∀ m ∈ M, Disjoint E m.1) : excess C M D E ⊥ = count C M D - count C M (D - E.mass) := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C M D
  refine mul_left_cancel₀ T.unit_pos.ne' ?_
  rw [← excess_solutionSpace m o (Class.bot _), sup_bot_eq, excess_eq_rank_sub_rank_inf₂, ← sol_sub o f, rk_sol m o, rk_sol (C.sub_mem m E) o, mul_sub]; rfl

theorem excess_le_excess (h : N ⊆ M) (l : D ≤ D') : excess C M D E Y ≤ excess C N D' E Y := by
  obtain ⟨T, m, rfl, o⟩ := exists_frame C (insert (E, Y) M) D'
  obtain ⟨y, o⟩ := marksOn_insert.1 o
  obtain ⟨A, e, d, f⟩ := exists_free M E (sub_nonneg.2 l)
  have a := excess_solutionSpace (E := E) (C.sub_mem m A) o y
  simp only [Frame.sub_width, e, sub_sub_cancel, sol_sub o f, Frame.sub_K, T.K_add d, Frame.sub_unit] at a
  rw [← mul_le_mul_iff_right₀ T.unit_pos, ← a, ← excess_solutionSpace m (fun n k => o n (h k)) y,
    inf_sup_indep (On.indep_compl (T.on_K _) y) (On.indep_compl (T.on_K _) y)]
  refine (excess_inf_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 (le_sup_of_le_left inf_le_right), zero_add]
  exact excess_mono₃ (inf_le_left.trans (le_sol.2 ⟨sol_le, fun n k => sol_le_mark (h k)⟩)) le_rfl

theorem count_sub_mem (l : D ≤ D') : count C M D' - count C M D ∈ Icc 0 (D' - D) := by
  obtain ⟨E, e, -, f⟩ := exists_free M 0 (sub_nonneg.2 l)
  have : excess C M D' E ⊥ ∈ Icc 0 E.mass := ⟨excess_nonneg, excess_le_mass⟩
  rwa [excess_bot f, e, sub_sub_cancel] at this

theorem monotone_count : Monotone (count C M) := fun _ _ l => sub_nonneg.1 (count_sub_mem l).1

theorem lipschitz_count : LipschitzWith 1 (count C M) := .of_le_add fun D D' => by
  obtain l | l := le_total D D'
  · exact le_add_of_le_of_nonneg (monotone_count l) dist_nonneg
  · linarith [(count_sub_mem (C := C) (M := M) l).2, le_abs_self (D - D'), Real.dist_eq D D']

theorem count_sub_le {c : ℝ} (h : 0 ≤ c) (l : D ≤ D') : count C M D - count C M (D - c) ≤ count C M D' - count C M (D' - c) := by
  obtain ⟨E, rfl, -, f⟩ := exists_free M 0 h
  rw [← excess_bot f, ← excess_bot f]; exact excess_le_excess subset_rfl l

end Maass.Line
