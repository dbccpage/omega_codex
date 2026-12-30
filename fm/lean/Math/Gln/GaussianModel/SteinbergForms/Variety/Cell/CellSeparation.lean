import Gln.GaussianModel.SteinbergForms.Variety.Cell.Area

noncomputable section

namespace SteinbergForms
open Maass Filter Topology Set MeasureTheory

variable {G : DimGroup} {I : Type*} {ψ φ A B C A' B' : Cell G} {u g : G} {a b s t w : Width} {c δ ε : ℝ} {V : Set G} {f : Profile G}

namespace Cell

theorem thin_ne_zero : ∀ᶠ α in G.thin, α ≠ 0 := mem_inf_of_right (mem_principal_self _)

theorem thin_support (v : V ∈ 𝓝 1) : ∀ᶠ α in G.thin, α.supp ⊆ V :=
  mem_inf_of_left (mem_inf_of_left (preimage_mem_comap (eventually_smallSets_subset.2 v)))

theorem tendsto_peak_thin : Tendsto peak G.thin (𝓝 0) := tendsto_iff_comap.2 (inf_le_left.trans inf_le_right)

theorem thin_peak_le (p : w.Pos) : ∀ᶠ α in G.thin, α.peak ≤ w := tendsto_peak_thin (pi_Iic_mem_nhds p)

theorem tendsto_thin {l : Filter I} {α : I → Cell G} (s : ∀ V ∈ 𝓝 1, ∀ᶠ i in l, (α i).supp ⊆ V) (p : Tendsto (fun i => (α i).peak) l (𝓝 0))
    (z : ∀ᶠ i in l, α i ≠ 0) : Tendsto α l G.thin :=
  tendsto_inf.2 ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_smallSets_iff.2 s), tendsto_comap_iff.2 p⟩, tendsto_principal.2 z⟩

theorem thin_forall {q : G × Width → Prop} (h : ∀ᶠ p in 𝓝 (1, 0), q p) : ∀ᶠ α in G.thin, ∀ p ∈ α, q p := by
  obtain ⟨⟨V, δ⟩, ⟨v, d⟩, h⟩ := ((𝓝 (1 : G)).basis_sets.prod_nhds (Metric.nhds_basis_closedBall (x := (0 : Width)))).eventually_iff.1 h
  filter_upwards [thin_support v, thin_peak_le fun _ => d] with α s l p m
  exact h ⟨s (mem_supp m), mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg d.le).2 fun i =>
    (Real.norm_of_nonneg (pos m i).le).trans_le ((le_peak m).trans l i))⟩

theorem tendsto_thin_iff {l : Filter I} {α : I → Cell G} : Tendsto α l G.thin ↔
    (∀ᶠ i in l, α i ≠ 0) ∧ ∀ V ∈ 𝓝 1, ∀ δ > 0, ∀ᶠ i in l, (α i).supp ⊆ V ∧ ∀ j, (α i).peak j ≤ δ :=
  ⟨fun h => ⟨h thin_ne_zero, fun _ v _ d => h ((thin_support v).and (thin_peak_le fun _ => d))⟩, fun ⟨z, h⟩ =>
    tendsto_thin (fun V v => (h V v 1 one_pos).mono fun _ => And.left) (tendsto_pi_nhds.2 fun j => tendsto_order.2
      ⟨fun _ n => .of_forall fun _ => n.trans_le (peak_nonneg ..), fun _ d => (h _ univ_mem _ (half_pos d)).mono fun _ k =>
        (k.2 j).trans_lt (half_lt_self d)⟩) z⟩

theorem eventually_thin {p : Cell G → Prop} : (∀ᶠ α in G.thin, p α) ↔
    ∃ V ∈ 𝓝 (1 : G), ∃ δ > 0, ∀ α : Cell G, α ≠ 0 → α.supp ⊆ V → (∀ i, α.peak i ≤ δ) → p α := by
  refine ⟨fun h => ?_, fun ⟨V, v, δ, d, h⟩ => by filter_upwards [thin_ne_zero, thin_support v, thin_peak_le fun _ => d] using h⟩
  obtain ⟨⟨V, δ⟩, ⟨v, d⟩, h⟩ := ((((𝓝 (1 : G)).hasBasis_smallSets.comap supp).inf
    ((Metric.nhds_basis_closedBall (x := 0)).comap peak)).inf_principal {0}ᶜ).eventually_iff.1 h
  exact ⟨V, v, δ, d, fun α z s l => h ⟨⟨s, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg d.le).2 fun i =>
    (Real.norm_of_nonneg (peak_nonneg ..)).trans_le (l i))⟩, z⟩⟩

theorem simplex_le_cube (f : Profile G) : simplex f ≤ cube f :=
  fun _ h => ⟨h.1, Fin.forall_fin_two.2 ⟨by linarith [h.1 1, h.2], by linarith [h.1 0, h.2]⟩⟩

private theorem tendsto_between {α : Profile G → Cell G} (a : ∀ f, simplex f ≤ α f) (b : ∀ f, α f ≤ cube f) : Tendsto α (thin G) G.thin := by
  refine tendsto_thin_iff.2 ⟨Maass.thin_ne_zero.mono fun f n => ?_, fun V v δ d => ?_⟩
  · obtain ⟨u, n⟩ := DFunLike.ne_iff.1 n
    have p := Divisor.apply_pos.2 n
    exact ne_zero.2 ⟨u, fun _ => f u / 3, a f ⟨fun _ => div_pos p three_pos, by dsimp; linarith⟩⟩
  filter_upwards [Maass.thin_support v, Maass.thin_le d] with f s l
  exact ⟨(supp_subset (b f)).trans ((supp_cube_subset f).trans s), fun j => (peak_mono (b f) j).trans ((peak_box_le _ j).trans (Divisor.peak_le.2 l))⟩

theorem tendsto_cube_thin : Tendsto cube (thin G) G.thin := tendsto_between simplex_le_cube fun _ => le_rfl

theorem tendsto_simplex_thin : Tendsto simplex (thin G) G.thin := tendsto_between (fun _ => le_rfl) simplex_le_cube

instance : G.thin.NeBot := tendsto_cube_thin.neBot

instance : G.thin.IsCountablyGenerated := by
  obtain ⟨s, b⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have := b.1.smallSets.isCountablyGenerated
  unfold DimGroup.thin; infer_instance

theorem tendsto_comap_thin {e : G ≃ₜ G} (o : e 1 = 1) (t q) : Tendsto (comap · e t q) G.thin G.thin := by
  refine tendsto_thin (fun V v => (thin_support (V := e '' V) (o ▸ e.isOpenMap.image_mem_nhds v)).mono fun α s => ?_)
    (by simpa [peak_comap, div_eq_mul_inv] using tendsto_peak_thin.mul_const t⁻¹) (thin_ne_zero.mono fun α z => ?_)
  · rw [supp_comap]; exact (preimage_mono s).trans (by simp)
  · rwa [← peak_pos, peak_comap, q.div_iff, peak_pos]

theorem tendsto_star_thin : Tendsto star G.thin G.thin := tendsto_comap_thin inv_one _ _

theorem tendsto_scale_thin (p : t.Pos) : Tendsto (t • ·) G.thin G.thin := by simp only [scale_eq p]; exact tendsto_comap_thin rfl _ _

theorem tendsto_smul_thin (p : 0 < c) : Tendsto (c • ·) G.thin G.thin := tendsto_scale_thin fun _ => p

theorem tendsto_area_thin : Tendsto area G.thin (𝓝 0) := by
  obtain ⟨V, c, v⟩ := exists_compact_mem_nhds (1 : G)
  refine squeeze_zero' (g := fun α => G.vol α.peak * volume.real V) (.of_forall area_nonneg) ((thin_support v).mono fun α s =>
    α.area_le.trans (mul_le_mul_of_nonneg_left (measureReal_mono s c.measure_ne_top) (G.vol_nonneg α.peak_nonneg))) ?_
  simpa using ((G.continuous_vol.tendsto 0).comp (tendsto_peak_thin (G := G))).mul_const (volume.real V)

theorem thin_le_cell (m : (1, a) ∈ ψ) : ∀ᶠ α in G.thin, α ≤ ψ := by
  filter_upwards [thin_support ((ψ.isOpen.preimage (.prodMk_left a)).mem_nhds m), thin_peak_le (pos m)] with α s l p k
  exact mem_of_le (s (mem_supp k)) (pos k) ((le_peak k).trans l)

theorem Margin.mono (m : Margin ψ A B) (l : φ ≤ ψ) (a : A' ≤ A) (b : B ≤ B') : Margin φ A' B' := fun _ _ _ _ p q => b (m _ _ _ _ (l p) (a q))

theorem Margin.about (m : Margin ψ A B) (g : G) : Margin ψ (A.about g) (B.about g) := fun _ _ _ _ p q => by
  simpa [mul_assoc] using m _ _ _ _ p (mem_about.1 q)

theorem Margin.star (m : Margin ψ A B) : Margin A.star ψ.star B.star := fun _ _ _ _ p q => by
  simpa [add_comm] using m _ _ _ _ (mem_star.1 q) (mem_star.1 p)

theorem Margin.scale (m : Margin ψ A B) (t : Width) : Margin (t • ψ) (t • A) (t • B) := fun _ _ _ _ p q => by
  rw [mem_scale] at *; exact ⟨p.1, by simpa [div_eq_mul_inv, add_mul] using m _ _ _ _ p.2 q.2⟩

theorem Margin.smul (m : Margin ψ A B) (c : ℝ) : Margin (c • ψ) (c • A) (c • B) := m.scale _

end Cell
open Cell

theorem inGraphs_iff_margin : InGraphs ψ A B ↔ B.Margin A.star ψ :=
  ⟨fun h _ _ _ _ p q => by simpa [add_comm] using h _ _ _ _ (mem_star.1 q) p, fun h u _ a _ p q => add_comm _ a ▸ h _ u⁻¹ _ _ q (by simpa)⟩

theorem InGraphs.mono (i : InGraphs ψ A B) (l : ψ ≤ φ) (a : A' ≤ A) (b : B' ≤ B) : InGraphs φ A' B' := fun _ _ _ _ p q => l (i _ _ _ _ (a p) (b q))

@[simp] theorem inGraphs_star : InGraphs ψ.star B A ↔ InGraphs ψ A B :=
  ⟨fun h _ _ _ _ p q => by simpa [add_comm] using h _ _ _ _ q p, fun h _ _ _ _ p q => by simpa [add_comm] using h _ _ _ _ q p⟩

theorem InGraphs.about (i : InGraphs ψ A B) (g : G) : InGraphs ψ (A.about g) (B.about g) := fun _ _ _ _ p q => by
  simpa [mul_assoc] using i _ _ _ _ (mem_about.1 p) (mem_about.1 q)

theorem InGraphs.scale (i : InGraphs ψ A B) (t : Width) : InGraphs (t • ψ) (t • A) (t • B) := by
  rw [inGraphs_iff_margin, ← scale_star]; exact (inGraphs_iff_margin.1 i).scale t

theorem InGraphs.smul (i : InGraphs ψ A B) (c : ℝ) : InGraphs (c • ψ) (c • A) (c • B) := i.scale _

theorem inGraphs_scale (p : t.Pos) : InGraphs (t • ψ) (t • A) (t • B) ↔ InGraphs ψ A B :=
  ⟨fun i => by simpa only [inv_scale p] using i.scale t⁻¹, (·.scale t)⟩

theorem inGraphs_translate (g h : G) : InGraphs ((h • ψ).about g⁻¹) (g • A) (h • B) ↔ InGraphs ψ A B :=
  ⟨fun i u v a b p q => by simpa [mul_assoc] using i (g * u) (h * v) a b (by simpa) (by simpa),
    fun i _ _ _ _ p q => by simpa [mul_assoc] using i _ _ _ _ (mem_translate.1 p) (mem_translate.1 q)⟩

theorem InGraphs.lower (i : InGraphs ψ A B) (δ) : InGraphs (ψ.lower δ) A (B.lower δ) := fun _ _ _ _ p q =>
  mem_lower.2 ⟨(pos p).add (pos q).le, by simpa [Pi.add_def, add_assoc] using i _ _ _ _ p q.2⟩

namespace Cell

theorem inside_iff : φ.Inside ψ ↔ ∃ δ > 0, ∀ u a, (u, a) ∈ φ → (u, fun i => a i + δ) ∈ ψ :=
  exists_congr fun _ => and_congr_right fun d => le_def.trans (forall₃_congr fun _ _ m => by simp [pos m, d.le])

theorem inside_lower (ψ : Cell G) (d : 0 < δ) : (ψ.lower δ).Inside ψ := ⟨δ, d, le_rfl⟩

namespace Inside

theorem le (i : φ.Inside ψ) : φ ≤ ψ := let ⟨_, _, l⟩ := i; l.trans (ψ.lower_le_self _)

theorem mono (i : φ.Inside ψ) (a : A ≤ φ) (b : ψ ≤ B) : A.Inside B := let ⟨δ, d, l⟩ := i; ⟨δ, d, a.trans (l.trans (lower_le_lower b le_rfl))⟩

theorem star (i : φ.Inside ψ) : φ.star.Inside ψ.star := let ⟨δ, d, l⟩ := i; ⟨δ, d, ψ.star_lower δ ▸ star_mono l⟩

theorem comap (i : φ.Inside ψ) (e t q) : (φ.comap e t q).Inside (ψ.comap e t q) := by
  obtain ⟨δ, d, h⟩ := inside_iff.1 i
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt d ‖t‖
  exact inside_iff.2 ⟨ε, p, fun u a m => mem_comap.2 (mem_of_le (h _ _ (mem_comap.1 m)) (((pos m).add fun _ => p.le).mul q) fun i => by
    simp only [Pi.mul_apply]; nlinarith [t.le_norm i])⟩

theorem about (i : φ.Inside ψ) (g : G) : (φ.about g).Inside (ψ.about g) := i.comap ..

theorem translate (i : φ.Inside ψ) (g : G) : (g • φ).Inside (g • ψ) := i.comap ..

theorem scale (i : φ.Inside ψ) (p : t.Pos) : (t • φ).Inside (t • ψ) := by simp only [scale_eq p]; exact i.comap ..

theorem exists_between (i : φ.Inside ψ) : ∃ δ > 0, φ.Inside (ψ.lower δ) :=
  let ⟨_, d, l⟩ := i; ⟨_, half_pos d, _, half_pos d, by rwa [lower_lower _ (half_pos d).le (half_pos d).le, add_halves]⟩

theorem eventually (i : φ.Inside ψ) : ∀ᶠ g : G × G in 𝓝 1, (g.1 • φ.about g.2).Inside ψ := by
  obtain ⟨δ, d, h⟩ := inside_iff.1 i
  refine (φ.isCompact.eventually_forall_of_forall_eventually (P := fun (g : G × G) p => (g.1⁻¹⁻¹ * p.1 * g.2, fun i => p.2 i + δ / 2) ∈ ψ)
    fun p m => ?_).mono fun g k => inside_iff.2 ⟨_, half_pos d, fun u a m => by
      simpa [mul_assoc] using k _ (subset_closure (mem_about.1 (mem_translate.1 m)))⟩
  refine (ψ.isOpen.preimage (f := fun z : (G × G) × G × Width => (z.1.1⁻¹⁻¹ * z.2.1 * z.1.2, fun i => z.2.2 i + δ / 2)) (by fun_prop)).mem_nhds ?_
  have k := map_mem_closure (f := fun p : G × Width => (p.1, fun i => p.2 i + δ)) (t := ψ) (by fun_prop) m fun _ => h _ _
  have z : 0 ≤ p.2 := closure_minimal (t := {p : G × Width | 0 ≤ p.2}) (fun _ m => (pos m).le) (isClosed_le continuous_const continuous_snd) m
  simpa using mem_of_lt k (fun i => add_pos_of_nonneg_of_pos (z i) (half_pos d)) fun _ => by simpa

theorem eventually_translate (i : φ.Inside ψ) : ∀ᶠ g : G in 𝓝 1, (g • φ).Inside ψ := by
  simpa using ((Continuous.prodMk_left (1 : G)).tendsto (1 : G)).eventually i.eventually

theorem eventually_about (i : φ.Inside ψ) : ∀ᶠ g : G in 𝓝 1, (φ.about g).Inside ψ := by
  simpa using ((Continuous.prodMk_right (1 : G)).tendsto (1 : G)).eventually i.eventually

theorem margin_right (i : φ.Inside ψ) : ∀ᶠ α in G.thin, Margin φ α ψ := by
  obtain ⟨δ, d, i⟩ := i.exists_between
  filter_upwards [thin_support i.eventually_about, thin_peak_le fun _ => d] with α s l u v c a p q
  exact mem_of_le ((s (mem_supp q)).le (x := (u * v, c)) (by simpa)).2 ((pos p).add (pos q).le) fun i =>
    add_le_add le_rfl (le_sup_of_le_left ((le_peak q).trans l i))

theorem margin_left (i : φ.Inside ψ) : ∀ᶠ α in G.thin, Margin α φ ψ :=
  (tendsto_star_thin.eventually i.star.margin_right).mono fun _ m => by simpa using m.star

theorem inGraphs (i : φ.Inside ψ) : ∀ᶠ α in G.thin, InGraphs ψ α φ := (tendsto_star_thin.eventually i.margin_right).mono fun _ => inGraphs_iff_margin.2

end Inside

theorem thin_inGraphs (ψ : Cell G) (d : 0 < δ) : ∀ᶠ α in G.thin, InGraphs ψ α (ψ.lower δ) := (ψ.inside_lower d).inGraphs

theorem tendsto_areaDist_translate (ψ : Cell G) (g : G) : Tendsto (fun u : G => (u • ψ).areaDist (g • ψ)) (𝓝 g) (𝓝 0) :=
  tendsto_areaDist (by simp) fun _ d => ((Continuous.tendsto' (f := fun u => g * u⁻¹) (by fun_prop) g 1 (by simp)).eventually
    ((g • ψ).inside_lower d).eventually_translate).mono fun u i => by simpa [← mul_smul, mul_assoc] using translate_mono i.le (u * g⁻¹)

theorem tendsto_areaDist_about (ψ : Cell G) (g : G) : Tendsto (fun u : G => (ψ.about u).areaDist (ψ.about g)) (𝓝 g) (𝓝 0) :=
  tendsto_areaDist (by simp) fun _ d => ((Continuous.tendsto' (f := fun u => u⁻¹ * g) (by fun_prop) g 1 (by simp)).eventually
    ((ψ.about g).inside_lower d).eventually_about).mono fun u i => by simpa [about_about, mul_assoc] using about_mono i.le (g⁻¹ * u)

theorem exists_le_on (c : IsCompact V) (t : Width) : ∃ B : Cell G, ∀ u ∈ V, ∀ a : Width, a.Pos → a ≤ t → (u, a) ∈ B := by
  obtain ⟨f, h, -⟩ := exists_profile c isOpen_univ (subset_univ _)
  exact ⟨(fun _ => ‖t‖ + 1 : Width) • cube f, fun u m a p l => (mem_scale_cube fun _ => by positivity).2
    ⟨p, fun i => by rw [h u m]; linarith [l i, t.le_norm i]⟩⟩

theorem exists_margin_cell (ψ A : Cell G) : ∃ B, Margin ψ A B := (exists_le_on (ψ.isCompact_supp.mul A.isCompact_supp) (ψ.peak + A.peak)).imp
  fun _ h _ _ _ _ p q => h _ (mul_mem_mul (mem_supp p) (mem_supp q)) _ ((pos p).add (pos q).le) (add_le_add (le_peak p) (le_peak q))

theorem le_scale_cube (h : ∀ u ∈ ψ.supp, f u = 1) (p : t.Pos) (l : ψ.peak ≤ t) : ψ ≤ t • cube f := le_def.2 fun u _ m =>
  (mem_scale_cube p).2 ⟨pos m, fun i => by simpa [h u (mem_supp m)] using (lt_peak m i).trans_le (l i)⟩

theorem exists_outside (ψ : Cell G) (v : V ∈ 𝓝ˢ ψ.supp) (e : 0 < ε) :
    ∃ φ : Cell G, ψ.Inside φ ∧ φ.supp ⊆ V ∧ (∀ i, φ.peak i ≤ ψ.peak i + ε) ∧ φ.area ≤ ψ.area + ε := by
  obtain ⟨U, o, s, k, -⟩ := exists_open_between_and_isCompact_closure ψ.isCompact_supp isOpen_interior (subset_interior_iff_mem_nhdsSet.2 v)
  obtain ⟨f, h, r, one⟩ := exists_profile ψ.isCompact_supp o s
  let t (δ : ℝ) (j : Fin 2) : Width := fun i => (if i = j then 0 else ψ.peak i) + 2 * δ
  have a : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 ∧ (∀ i, δ * (ψ.peak i + 2) < ε) ∧
      max (1 + δ) 0 ^ (2 * G.m) * ψ.area + (G.vol (t δ 0) * (cube f).area + G.vol (t δ 1) * (cube f).area) < ψ.area + ε :=
    (eventually_lt_nhds one_pos).and ((eventually_all.2 fun i => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [t, DimGroup.vol, G.m_pos.ne'])))
  obtain ⟨δ, d, l, b, a⟩ := a.exists_gt
  have p (j) : (t δ j).Pos := fun i => by have := ψ.peak_nonneg i; positivity
  have c (j) : (t δ j • cube f).supp ⊆ V := by grw [supp_scale_subset, supp_cube_subset, tsupport, r, k, interior_subset]
  refine ⟨(1 + δ) • ψ ⊔ (t δ 0 • cube f ⊔ t δ 1 • cube f), inside_iff.2 ⟨δ * δ, by positivity, fun u x m => ?_⟩, ?_, fun i => ?_, ?_⟩
  · have q : Width.Pos fun i => x i + δ * δ := (pos m).add fun _ => mul_self_nonneg δ
    by_cases! z : ∀ i, δ ≤ x i
    · exact .inl (mem_smul.2 ⟨by positivity, mem_of_le m (fun i => div_pos (q i) (by positivity)) fun i =>
        (div_le_iff₀ (by positivity)).2 (by nlinarith [z i])⟩)
    refine .inr ((Fin.exists_fin_two (p := fun j => _ ∈ t δ j • cube f)).1 (z.imp fun j z => (mem_scale_cube (p j)).2 ⟨q, fun i => ?_⟩))
    simp only [t, h u (mem_supp m)]; split <;> subst_vars <;> nlinarith [lt_peak m ‹_›]
  · simp only [supp_sup_eq, union_subset_iff, c, and_true]; exact (supp_smul_subset ..).trans (subset_of_mem_nhdsSet v)
  · have z := ψ.peak_nonneg i
    have k (j) : (t δ j • cube f).peak i ≤ ψ.peak i + ε := by
      rw [peak_scale (p j)]
      refine (mul_le_of_le_one_right (p j i).le ((peak_box_le _ i).trans (Divisor.peak_le.2 one))).trans ?_
      simp only [t]; split <;> nlinarith [b i]
    simp only [peak_sup, Pi.sup_apply, sup_le_iff, k, and_true, peak_smul, Pi.smul_apply, smul_eq_mul]
    rw [max_eq_left (by positivity)]; linarith [b i]
  · grw [area_sup_le, area_sup_le, area_smul, area_scale (p 0), area_scale (p 1), a]

end Cell
end SteinbergForms
