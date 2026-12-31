import Gln.GaussianModel.SteinbergForms.Variety.Cell.CellSeparation

noncomputable section

namespace SteinbergForms.Cell
open Maass Filter Topology Finset MeasureTheory

variable {G : DimGroup} {ψ φ A B C : Cell G} {δ ε : ℝ} {V : Set G}

theorem exists_le_simplex (ψ : Cell G) : ∃ f, ψ ≤ simplex f := by
  obtain ⟨f, h, -⟩ := exists_profile ψ.isCompact_supp isOpen_univ (Set.subset_univ _)
  exact ⟨(ψ.peak 0 + ψ.peak 1) • f, le_def.2 fun u _ m => ⟨pos m, by simp [h u (mem_supp m), add_lt_add (lt_peak m 0) (lt_peak m 1)]⟩⟩

theorem exists_le_cube (ψ : Cell G) : ∃ f, ψ ≤ cube f := ψ.exists_le_simplex.imp fun f l => l.trans (simplex_le_cube f)

@[simp] theorem cube_zero : cube (G := G) 0 = 0 := le_zero.1 fun _ h => (h.1 0).not_gt (h.2 0)

@[simp] theorem simplex_zero : simplex (G := G) 0 = 0 := le_zero.1 ((simplex_le_cube 0).trans cube_zero.le)

theorem cube_sup (f k : Profile G) : cube (f ⊔ k) = cube f ⊔ cube k := by
  ext; simp only [mem_cube, mem_sup, Divisor.sup_apply, Fin.forall_fin_two]; grind

theorem cube_inf (f k : Profile G) : cube (f ⊓ k) = cube f ⊓ cube k := by
  ext; simp only [mem_cube, mem_inf, Divisor.inf_apply, Fin.forall_fin_two]; grind

theorem cube_about (f : Profile G) (g : G) : cube (f.about g) = (cube f).about g := by ext; simp

theorem cube_translate (g : G) (f : Profile G) : cube (g • f) = g • cube f := by ext; simp

theorem cube_star (f : Profile G) : cube f.star = (cube f).star := by ext; simp

theorem box_lower (f : Fin 2 → Profile G) (δ) : (box fun i => (f i).lower δ) = (box f).lower δ := by
  ext; simp only [mem_box, mem_lower, Divisor.lower_apply, Width.Pos, Fin.forall_fin_two]; grind

theorem cube_lower (f : Profile G) (δ) : cube (f.lower δ) = (cube f).lower δ := box_lower ..

theorem simplex_about (f : Profile G) (g : G) : simplex (f.about g) = (simplex f).about g := by ext; simp

@[gcongr] theorem simplex_mono {f k : Profile G} (l : f ≤ k) : simplex f ≤ simplex k := fun _ h => ⟨h.1, h.2.trans_le (l _)⟩

theorem simplex_add_sub_le (f k : Profile G) : simplex (f + k) - simplex f ≤ simplex k := fun _ ⟨q, _, r, n, m⟩ =>
  ⟨q, not_le.1 fun h => n ⟨r, by have := m.2; dsimp only [Pi.add_apply, Divisor.add_apply] at this ⊢; linarith⟩⟩

theorem _root_.SteinbergForms.thin_layer_induction (l : A ≤ C) {p : Cell G → Prop} (a : p A)
    (h : ∀ᶠ α in G.thin, ∀ B B' (u : G), A ≤ B → B ≤ B' → B' ≤ C → B' - B ≤ α.about u → p B → p B') : p C := by
  obtain ⟨f, c⟩ := C.exists_le_simplex
  obtain ⟨n, α, u, k, rfl⟩ := f.exists_cells (tendsto_simplex_thin h)
  suffices ∀ s : Finset (Fin n), p (A ⊔ C ⊓ simplex (∑ i ∈ s, (α i).about (u i))) by simpa [c, l] using this univ
  refine Finset.cons_induction (by simpa) fun i s m => ?_
  rw [sum_cons, add_comm]
  exact (k i).1 _ _ (u i) le_sup_left (by gcongr; exact le_self_add) (sup_le l inf_le_left)
    (by grw [sup_sub_sup_le, inf_sub_inf_le, simplex_add_sub_le, simplex_about])

theorem exists_sup_subset (ψ : Cell G) {W : G → Set G} (w : ∀ g, W g ∈ 𝓝 g) : ∃ (n : ℕ) (φ : Fin n → Cell G) (g : Fin n → G),
    (∀ i, (φ i).supp ⊆ W (g i) ∧ φ i ≤ ψ) ∧ univ.sup φ = ψ := by
  obtain ⟨f, l⟩ := ψ.exists_le_cube
  obtain ⟨n, k, g, h, rfl⟩ := f.exists_sup_subset w
  refine ⟨n, fun i => ψ ⊓ cube (k i), g, fun i => ⟨(supp_subset inf_le_right).trans ((supp_cube_subset _).trans (h i).1), inf_le_left⟩, ?_⟩
  rw [← sup_inf_distrib_left, inf_eq_left]; rwa [apply_sup_eq_sup_comp cube cube_sup cube_zero] at l

theorem exists_sup_translate (ψ : Cell G) (v : V ∈ 𝓝 1) : ∃ (n : ℕ) (φ : Fin n → Cell G) (g : Fin n → G),
    (∀ i, (φ i).supp ⊆ V ∧ (φ i).peak ≤ ψ.peak) ∧ (univ.sup fun i => g i • φ i) = ψ := by
  obtain ⟨n, φ, g, h, e⟩ := ψ.exists_sup_subset (W := fun g => (g⁻¹ * ·) ⁻¹' V) fun g => (continuous_const_mul _).tendsto' g 1 (by simp) v
  exact ⟨n, fun i => (g i)⁻¹ • φ i, g, fun i => ⟨fun u m => by simpa using (h i).1 ((supp_translate_eq ..).le m),
    by simpa using peak_mono (h i).2⟩, by simpa⟩

theorem exists_sup_about (ψ : Cell G) (v : V ∈ 𝓝 1) : ∃ (n : ℕ) (φ : Fin n → Cell G) (g : Fin n → G),
    (∀ i, (φ i).supp ⊆ V ∧ (φ i).peak ≤ ψ.peak) ∧ (univ.sup fun i => (φ i).about (g i)) = ψ := by
  obtain ⟨n, φ, g, h, e⟩ := ψ.exists_sup_subset (W := fun g => (· * g⁻¹) ⁻¹' V) fun g => (continuous_mul_const _).tendsto' g 1 (by simp) v
  exact ⟨n, fun i => (φ i).about (g i)⁻¹, g, fun i => ⟨fun u m => by simpa using (h i).1 ((supp_about_eq ..).le m),
    by simpa using peak_mono (h i).2⟩, by simpa [about_about]⟩

theorem area_cube_sub_le {f k : Profile G} (l : k ≤ f) : (cube f).area - (cube k).area ≤ G.m * (f.peak ^ 2) ^ (G.m - 1) * (f.area - k.area) := by
  have i (f : Profile G) : Integrable fun u => f u ^ (2 * G.m) := (f.continuous.pow _).integrable_of_hasCompactSupport
    (f.hasCompactSupport.comp_left (g := (· ^ (2 * G.m))) (by simp [G.m_pos.ne']))
  rw [area_cube, area_cube, ← integral_sub (i f) (i k), Divisor.area, Divisor.area, ← integral_sub f.integrable_sq k.integrable_sq, ← integral_const_mul]
  refine integral_mono ((i f).sub (i k)) ((f.integrable_sq.sub k.integrable_sq).const_mul _) fun u => ?_
  have a : k u ^ 2 ≤ f u ^ 2 := pow_le_pow_left₀ (k.nonneg u) (l u) 2
  have h := (le_abs_self _).trans (abs_pow_sub_pow_le (f u ^ 2) (k u ^ 2) G.m)
  rw [abs_sq, abs_sq, max_eq_left a, abs_of_nonneg (sub_nonneg.2 a), mul_rotate] at h
  simp only [pow_mul]; refine h.trans ?_
  have := sub_nonneg.2 a
  gcongr; exacts [f.nonneg u, f.le_peak u]

theorem exists_tiles (ψ : Cell G) (v : V ∈ 𝓝 1) (e : 0 < ε) : ∃ (n : ℕ) (φ : Fin n → Cell G) (g : Fin n → G),
    (∀ i, φ i ≠ 0 ∧ (φ i).supp ⊆ V ∧ (φ i).about (g i) ≤ ψ) ∧ (Pairwise fun i j => Disjoint ((φ i).about (g i)) ((φ j).about (g j))) ∧
      ψ.area - ε ≤ ∑ i, (φ i).area ∧ ∑ i, (φ i).area ≤ ψ.area := by
  classical
  obtain ⟨f, l⟩ := ψ.exists_le_cube
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e (G.m * (f.peak ^ 2) ^ (G.m - 1))
  obtain ⟨n, k, g, h, d, a, -⟩ := f.exists_tiles v p
  let φ (i) := ψ.about (g i)⁻¹ ⊓ cube (k i)
  have r (i) : (φ i).about (g i) = ψ ⊓ cube ((k i).about (g i)) := by ext; simp [φ]
  have c : Pairwise fun i j => Disjoint ((φ i).about (g i)) ((φ j).about (g j)) := fun i j n => by
    simp only [r]; exact .mono inf_le_right inf_le_right (disjoint_iff.2 (by simp [← cube_inf, (d n).eq_bot]))
  have s : ∑ i, (φ i).area = (ψ ⊓ cube (univ.sup fun i => (k i).about (g i))).area := by
    rw [apply_sup_eq_sup_comp cube cube_sup cube_zero, sup_inf_distrib_left]; simp [← r, area_finsetSup (c.set_pairwise _)]
  let j := (Fintype.equivFin {i // φ i ≠ 0}).symm
  have t : ∑ i, (φ (j i)).area = ∑ i, (φ i).area := Fintype.sum_of_injective (fun i => (j i).1) (Subtype.val_injective.comp j.injective) _ _
    (fun i n => by rw [show φ i = 0 from by_contra fun z => n ⟨j.symm ⟨i, z⟩, by simp⟩, area_zero]) fun _ => rfl
  refine ⟨_, fun i => φ (j i), fun i => g (j i), fun i => ⟨(j i).2, (supp_subset inf_le_right).trans ((supp_cube_subset _).trans (h _).2.1),
    (r _).trans_le inf_le_left⟩, fun _ _ n => c ((Subtype.val_injective.comp j.injective).ne n), ?_⟩
  rw [t, s]
  have b : (univ.sup fun i => (k i).about (g i)) ≤ f := Finset.sup_le fun i _ => (h i).2.2
  have z := (area_inf_sub_le ψ (cube_mono b)).trans ((area_cube_sub_le b).trans (mul_le_mul_of_nonneg_left (c := δ) (by
    rw [Divisor.finsetSup_eq_sum (d.set_pairwise _), Divisor.area_sum (d.set_pairwise _)]; simp only [Divisor.area_about]; linarith) (by positivity)))
  rw [inf_of_le_left l] at z
  exact ⟨by linarith, area_mono inf_le_left⟩

theorem exists_boxes (ψ : Cell G) (v : V ∈ 𝓝 1) (d : 0 < δ) : ∃ (s : Finset (Cell G)), ψ.lower δ ≤ s.sup id ∧
    ∀ α ∈ s, ∃ u a, (u, a) ∈ ψ ∧ ∀ v b, (v, b) ∈ α → v * u⁻¹ ∈ V ∧ b ≤ a := by
  classical
  obtain ⟨f, o, s, l⟩ := exists_profile_nhds v
  have z (p) (m : p ∈ closure (ψ.lower δ : Set (G × Width))) (i) : 0 ≤ p.2 i :=
    closure_minimal (t := {p : G × Width | 0 ≤ p.2}) (fun _ m => (pos m).le) (isClosed_le continuous_const continuous_snd) m i
  have q (p) (m : p ∈ closure (ψ.lower δ : Set (G × Width))) : Width.Pos fun i => p.2 i + δ / 2 := fun i => add_pos_of_nonneg_of_pos (z p m i) (half_pos d)
  obtain ⟨t, m, h⟩ := (ψ.lower δ).isCompact.elim_nhds_subcover (fun p => {r | ∀ i, r.2 i < (p.2 i + δ / 2) * f (r.1 * p.1⁻¹)})
    fun p _ => eventually_all.2 fun i => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [o.self_of_nhds])
  refine ⟨t.image fun p => ((fun i => p.2 i + δ / 2 : Width) • cube f).about p.1, fun r k => ?_, forall_mem_image.2 fun p i =>
    ⟨p.1, fun i => p.2 i + δ / 2, ?_, fun v b k => ?_⟩⟩
  · obtain ⟨p, i, h⟩ := Set.mem_iUnion₂.1 (h (subset_closure k))
    exact mem_finsetSup.2 ⟨_, mem_image_of_mem _ i, mem_about.2 ((mem_scale_cube (q p (m p i))).2 ⟨pos k, h⟩)⟩
  · have k := map_mem_closure (f := fun p : G × Width => (p.1, fun i => p.2 i + max δ 0)) (t := ψ) (by fun_prop) (m p i) fun _ h => h.2
    exact mem_of_lt k (q p (m p i)) fun _ => by simp [d]
  have r := q p (m p i)
  obtain ⟨a, k⟩ := (mem_scale_cube r).1 (mem_about.1 k)
  exact ⟨s (right_ne_zero_of_mul ((a 0).trans (k 0)).ne'), fun i => (k i).le.trans (mul_le_of_le_one_right (r i).le (l _))⟩

end SteinbergForms.Cell
