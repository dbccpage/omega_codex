import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Defs

noncomputable section
namespace SteinbergForms.Filling.Cells
open Filter Set Topology MeasureTheory SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise MatrixGroups
variable {G : Type} [Group G] [TopologicalSpace G] [MeasureSpace G] {ε : ℝ}

namespace Support
variable (V : Support G ε)

theorem step_mem : V.step ∈ 𝓝 1 := V.isOpen_step.mem_nhds V.one_mem_step
theorem step_core : V.step * V.core ⊆ V.supp := (mul_subset_mul (subset_mul_left _ V.one_mem_step) (subset_mul_left _ V.one_mem_step)).trans V.subset
theorem core_subset : V.core ⊆ V.supp := (subset_mul_right _ V.one_mem_step).trans V.step_core
theorem step_subset : V.step ⊆ V.supp := (subset_mul_left _ V.one_mem_core).trans V.step_core
theorem one_mem : 1 ∈ V.supp := V.core_subset V.one_mem_core

theorem smul_core {g h : G} (m : g⁻¹ * h ∈ V.step) : h • V.core ⊆ g • V.supp :=
  smul_set_subset_iff.2 fun _ c => ⟨_, V.step_core (mul_mem_mul m c), by simp [mul_assoc]⟩

end Support

theorem exists_support [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [(volume : Measure G).IsHaarMeasure]
    {N : Set G} (m : N ∈ 𝓝 1) (p : 0 < ε) : ∃ V : Support G ε, V.supp ⊆ N := by
  obtain ⟨C, i, l, c⟩ := local_compact_nhds m
  let V := interior C ∩ (interior C)⁻¹
  have o : IsOpen V := isOpen_interior.inter isOpen_interior.inv
  have one : 1 ∈ V := by simpa [V] using mem_interior_iff_mem_nhds.2 i
  have s : V ⊆ C := inter_subset_left.trans interior_subset
  have f : volume V ≠ ⊤ := measure_ne_top_of_subset s c.measure_lt_top.ne
  have q := mul_pos p (ENNReal.toReal_pos (o.measure_ne_zero volume ⟨1, one⟩) f)
  obtain ⟨A, a, k, v⟩ := o.measurableSet.exists_isCompact_lt_add f (ENNReal.ofReal_pos.2 q).ne'
  have a' := insert_subset one a
  have b : insert 1 A ∪ (insert 1 A)⁻¹ ⊆ V := union_subset a' fun x m => by simpa [V, and_comm] using a' m
  replace k := (k.insert 1).union (k.insert 1).inv
  obtain ⟨U, u, w⟩ := compact_open_separated_mul_right k o b
  obtain ⟨B, u, j, d⟩ := local_compact_nhds u
  obtain ⟨W, x, y⟩ := compact_open_separated_mul_left (k.mul d) o ((mul_subset_mul_left j).trans w)
  obtain ⟨T, t, e, h⟩ := exists_open_nhds_one_mul_subset x
  replace t := t.inter (isOpen_interior (s := B))
  refine ⟨⟨V, _, _, o, f, k, by simp, by rw [union_inv, inv_inv, union_comm], t.inter t.inv, by simpa [e] using mem_interior_iff_mem_nhds.2 u,
    by rw [inter_inv, inv_inv, inter_comm], .trans ?_ y, ?_⟩, s.trans l⟩
  · exact mul_subset_mul (.trans (mul_subset_mul (fun _ m => m.1.1) fun _ m => m.1.1) h) (mul_subset_mul_left fun _ m => interior_subset m.1.2)
  have := ENNReal.toReal_le_add v.le (measure_ne_top_of_subset a f) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal q.le] at this
  refine le_trans ?_ (measureReal_mono ((subset_insert 1 A).trans subset_union_left) (measure_ne_top_of_subset b f))
  simp only [measureReal_def]; linarith

section
variable [SteinbergRankThree.Datum] {p : Shape → Prop}

theorem thin_iff : (∀ᶠ S in thin, p S) ↔ ∀ᶠ a in atTop, ∀ᶠ η in 𝓝[>] 0, ∀ᶠ M : ℕ in atTop, p ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩ := .rfl

theorem tendsto_wide : Tendsto (fun M : ℕ => (ℓ : ℝ) ^ (-M : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨Local.tendsto_rpow_neg.comp tendsto_natCast_atTop_atTop, .of_forall fun _ => Local.p_rpow_pos _⟩

theorem eventually_thin (h : ∀ᶠ a in atTop, ∀ᶠ η in 𝓝[>] 0, ∀ᶠ r in 𝓝[>] 0, p ⟨a, η, r⟩) : ∀ᶠ S in thin, p S :=
  thin_iff.2 (h.mono fun _ h => h.mono fun _ => tendsto_wide.eventually)

instance : thin.NeBot := ⟨fun e => (thin_iff.1 (eventually_false_iff_eq_bot.2 e)).exists.choose_spec.exists.choose_spec.exists.choose_spec⟩

end

theorem eventually_le_div {t : ℝ} (p : 0 < t) (C : ℝ) : ∀ᶠ η in 𝓝[>] 0, 0 < η ∧ C ≤ t / η :=
  eventually_mem_nhdsWithin.and ((tendsto_inv_nhdsGT_zero.const_mul_atTop p).eventually_ge_atTop C)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y : Set (Pt n)}

theorem _root_.SteinbergForms.Leaf.Bounded.tame (h : Leaf.Bounded Y) : Local.Tame Y :=
  let ⟨r, l, c, p, k⟩ := h; ⟨⟨r, l, fun z m => (k z m).1⟩, c, p, fun z m => (k z m).2⟩

theorem bounded_of_tame (h : Local.Tame Y) : Leaf.Bounded Y := let ⟨⟨r, l, a⟩, c, p, b⟩ := h; ⟨r, l, c, p, fun z m => ⟨a z m, b z m⟩⟩

theorem smul_near (γ : SL(n, ℚ_[ℓ])) (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ z z' : Pt n, apart z z' ≤ δ → apart (γ • z) (γ • z') ≤ ε := by
  obtain ⟨δ, q, H⟩ := Local.exists_act_le γ.1 p
  have e (z : Pt n) (j) : col (γ • z) j = Local.act γ.1 (col z j) := by rw [← columnCombination_single, ← columnCombination_single, ← Local.columnCombination_smul]; rfl
  filter_upwards [Ioo_mem_nhdsGT q] with _ o z z' d
  exact apart_le_iff.2 fun j => by rw [e, e, ← map_sub]; exact H _ ((apart_le_iff.1 d j).trans o.2.le)

theorem eventually_fits (P : CellParameters G) (b : Leaf.Bounded Y) {F : Set SL(n, ℚ_[ℓ])} (f : F.Finite) : ∀ᶠ S in thin, Fits P S Y F := by
  have h := b.tame
  obtain ⟨d, T, d₀, d₁⟩ := ((tame_thick h).and (Ioo_mem_nhdsGT P.radius_pos)).exists
  apply eventually_thin
  filter_upwards [shell_small h d₀, eventually_ne_atTop 0] with a s a₀
  obtain ⟨C, M, N, S, C₀⟩ := ((f.eventually_all.2 fun γ _ => shell_smul T γ⁻¹).and <| (shell_near T).and <| (shell_symm T a₀).and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_le_div P.loss_pos C] with η ⟨p, l⟩
  filter_upwards [N a ((P.depth + P.loss) / η), S ((P.depth - P.loss) / η), Ioo_mem_nhdsGT d₀] with r N S o
  have m₀ {z} (m : z ∈ Y) : ∃ w ∈ Y, apart w z ≤ d := ⟨z, m, by simpa using d₀.le⟩
  have D {s t} (h : s ≤ t) : s / η ≤ t / η := by gcongr
  obtain ⟨_, _⟩ := And.intro P.loss_pos P.loss_le
  refine ⟨p, o.1, fun z m t z' i => (s z m t z' i).trans d₁.le, fun γ g z' m z e t u w i => ?_, fun z m z' ⟨i, e⟩ w k => ?_⟩
  · replace N := N z' (m₀ m) _ ⟨l.trans (D (by linarith [u.1])), D (by linarith [u.2])⟩ w i _ w e (by simpa using o.1.le)
    simpa [mem_smul_set_iff_inv_smul_mem] using M γ g a _ ⟨z', m, e.trans o.2.le⟩ (t / η) (div_nonneg u.1 p.le) w
      (antitone_shell _ _ (by simpa [add_div]) N)
  have m₁ : ∃ w ∈ Y, apart w z' ≤ d := ⟨z, m, s z m _ z' i⟩
  have c : C ≤ (P.depth - P.loss) / η := l.trans (D (by linarith))
  exact N z' m₁ _ ⟨c, D (by linarith)⟩ z (S z (m₀ m) z' m₁ e _ ⟨C₀.trans c, le_rfl⟩ (antitone_shell _ _ (by simp only [sub_div]; linarith) i)) z' w
    (by simpa using o.1.le) k

end SteinbergForms.Filling.Cells
