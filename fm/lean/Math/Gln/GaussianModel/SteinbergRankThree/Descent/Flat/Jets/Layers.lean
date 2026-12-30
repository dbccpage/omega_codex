import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Layers.Graded
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Defs

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T T' : Frame Ω G P} {D E γ : Profile G} {N A B : Ω.Sub Unit} {U : Set G} {M : Sys Ω} {ε Λ : ℝ}

theorem rawHull_add_layer_le (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T'.sites T.sites) (f : S.Fits T E) (f' : S.Fits T' D)
    (g : S.Fits T' γ) (l : D ≤ E) (n : v.const N) (o : On T.sitesᶜ N) (o' : On T'.sitesᶜ N) (a : v.dom T A) (a' : On T'.sitesᶜ A)
    (b : On T.sitesᶜ B) (b' : On T'.sitesᶜ B) (c : v.const M.source) (p : 0 ≤ Λ) :
    (v.pad T' γ * sys (N ⊓ T.space) (v.jets T D A) * M).raw v.const Λ +
      (sys N B * M).raw v.const Λ * (T'.unit * γ.area * (T.unit * (E.area - D.area))) ≤
    (v.pad T' γ * sys (N ⊓ T.space) (v.jets T E A) * M).raw v.const Λ + Λ * M.rank * (2 * exc (T'.D T D) (T'.mark v.pt γ (T.K v.pt D)) +
      T'.unit * γ.area * exc (v.jets T E A ⊓ T.K v.pt D) (T.K v.pt E ⊔ B ⊓ T.K v.pt D)) := by
  have s := v.spans_K m' m d f' (f.mono l)
  have K (ψ) : On T'.sitesᶜ (T.K v.pt ψ) := (v.dom_K m d ψ).2
  have J {ψ} (f : S.Fits T ψ) : On T'.sitesᶜ (v.jets T ψ A) := On.mono (v.on_jets m f a a') (Set.union_subset d.subset_compl_left le_rfl)
  have all : v.const (T'.space ⊓ (N ⊓ T.space)) := Class.inf _ (v.const_space m') (Class.inf _ n (v.const_space m))
  have sub : v.const (T'.D T D ⊓ N) := Class.inf _ s.const n
  have pad {ψ} (f : S.Fits T ψ) : (v.pad T' γ * sys (N ⊓ T.space) (v.jets T ψ A) * M).raw v.const Λ =
      (sys (T'.space ⊓ (N ⊓ T.space)) (T'.mark v.pt γ (v.jets T ψ A)) * M).raw v.const Λ := by
    rw [pad, sys_mul T'.on_space (T'.on_K ..) (Class.inf _ o' (On.compl T.on_space d)) (J f)]
    refine Sys.unnormalizedHull_mul_congr all c p ?_
    rw [Frame.mark_eq, Lin.Sub.pow_unit, Lin.Sub.pow_unit]; ac_rfl
  have := M.rank_nonneg
  have split := Sys.mul_add_quot (N := T'.space ⊓ (N ⊓ T.space)) sub p (by grw [T'.D_le, inf_assoc, inf_comm N]) (T'.mark v.pt γ (v.jets T E A)) M
  have quot := Sys.mul_le_add_inf all c p (T'.mark v.pt γ (v.jets T D A)) (T'.mark v.pt γ (v.jets T E A) ⊔ T'.D T D ⊓ N)
  have e₁ : exc (T'.space ⊓ (N ⊓ T.space) ⊓ (T'.mark v.pt γ (v.jets T E A) ⊔ T'.D T D ⊓ N)) (T'.mark v.pt γ (v.jets T D A)) ≤
      exc (T'.D T D) (T'.mark v.pt γ (T.K v.pt D)) := by
    refine (excess_mono₃ (inf_le_right.trans (sup_le_sup_left inf_le_left _)) le_rfl).trans ?_
    grw [v.jets_of_le m f a l, Lin.Sub.pow_unit, Frame.mark_sup _ _ (J f) (K D), excess_sup_sup, excess_self₃, zero_add]
  have piece := Sys.mul_le_add_inf sub c p (T'.mark v.pt γ (T.K v.pt E) ⊔ B) (T'.mark v.pt γ (v.jets T E A))
  have e₂ : exc (T'.D T D ⊓ N ⊓ T'.mark v.pt γ (v.jets T E A)) (T'.mark v.pt γ (T.K v.pt E) ⊔ B) ≤
      exc (T'.D T D) (T'.mark v.pt γ (T.K v.pt D)) + T'.unit * γ.area * exc (v.jets T E A ⊓ T.K v.pt D) (T.K v.pt E ⊔ B ⊓ T.K v.pt D) := by
    rw [← S.excess_mark₂ g v.pt (Class.inf _ (J f) (K D)) (Class.sup _ (K E) (Class.inf _ b' (K D)))]
    refine (excess_triangle₄ _ (T'.mark v.pt γ (v.jets T E A ⊓ T.K v.pt D)) _).trans (add_le_add ?_ (excess_mono₃ le_rfl ?_))
    · grw [inf_le_left (b := N), inf_comm (v.jets ..), Frame.mark_inf _ _ (K D) (J f), excess_inf_inf, excess_self₃, add_zero]
    · grw [inf_le_left (a := B), Frame.mark_sup _ _ (K E) b']
      exact sup_le le_sup_left (sup_le_sup (T'.K_le_mark ..) inf_le_left)
  have rank : T'.unit * γ.area * (T.unit * (E.area - D.area)) ≤ (sys (T'.D T D) (T'.mark v.pt γ (T.K v.pt E))).rank := by
    have h := (s.le_excess_of_spans₂ g).trans (excess_triangle₄ _ (T'.mark v.pt γ (T.K v.pt E)) _)
    rw [S.excess_mark_kernel g _ (K E)] at h
    rw [Sys.rank_sys, ← S.excess_kernel_kernel f v.pt l, excess_of_ge₂ (T.K_anti _ l)]; linarith
  have mul := (mul_le_mul_of_nonneg_left rank (Sys.unnormalised_nonneg p)).trans <|
    Sys.unnormalizedHull_le_mul (X := sys N B * M) v.rich (Sys.source_mem_mul (by simpa) c) (by simpa using s.const) p
  have off {X : Ω.Sub Unit} (x : On T.sitesᶜ X) (x' : On T'.sitesᶜ X) : On (T'.sites ∪ T.sites)ᶜ X := Set.compl_union .. ▸ On.inter x' x
  have box : On (T'.sites ∪ T.sites) (T'.mark v.pt γ (T.K v.pt E)) :=
    Class.sup _ (Class.pow _ (On.inl (T'.on_K ..))) (Class.inf _ (On.inr (T.on_K ..)) (Class.pow _ (On.inl T'.on_space)))
  rw [mul_comm (sys N B * M), ← mul_assoc _ _ M, sys_mul (T'.on_D ..) box (off o o') (off b b')] at mul
  grw [e₁] at quot
  grw [e₂] at piece
  rw [pad f, pad (f.mono l)]; linarith

theorem exists_rawHull_layers_le (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T'.sites T.sites) (f : S.Fits T E) (f' : S.Fits T' E)
    (near : U ∈ 𝓝ˢ (tsupport E)) (n : v.const N) (o : On T.sitesᶜ N) (o' : On T'.sitesᶜ N) (a : v.dom T A) (a' : On T'.sitesᶜ A) (e : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (u : ι → G), (∀ i, 0 ≤ p i ∧ u i ∈ U) ∧ ∑ i, p i = E.area ∧ ∀ η > 0, ∀ᶠ γ : Profile G in thin G,
      ∀ M : Sys Ω, v.const M.source → ∀ Λ ≥ 0, T'.unit * γ.area * T.unit * ∑ i, p i * (sys N (v.act (u i) A) * M).raw v.const Λ ≤
        (v.pad T' γ * sys (N ⊓ T.space) (v.jets T E A) * M).raw v.const Λ + Λ * M.rank * γ.area * (T'.unit * T.unit * E.area * ε + η) := by
  obtain ⟨V, w, s⟩ := compact_open_separated_mul_left E.hasCompactSupport isOpen_interior (subset_interior_iff_mem_nhdsSet.2 near)
  apply thin_layer_induction (A := 0) (C := E) zero_le
  · refine ⟨Empty, inferInstance, nofun, nofun, nofun, by simp, fun η q => .of_forall fun γ M _ Λ l => ?_⟩
    simpa using add_nonneg (Sys.unnormalised_nonneg l) (mul_nonneg (mul_nonneg (mul_nonneg l M.rank_nonneg) γ.area_nonneg) q.le)
  filter_upwards [v.thin_graded_jets m a e, thin_ne_zero, thin_support (inv_mem_nhds_one G w)] with α h z t D g _ l ⟨ι, _, p, u, ok, sum, ih⟩
  have le : D ≤ D + α.about g := le_self_add
  refine ⟨Option ι, inferInstance, (·.elim ((D + α.about g).area - D.area) p), (·.elim g u), ?_, by simp [sum], fun η q => ?_⟩
  · obtain ⟨y, z⟩ := DFunLike.ne_iff.1 z
    have k : α y ≤ E (y * g) := by simpa using Divisor.le_def.1 (le_add_self.trans l) (y * g)
    exact Option.forall.2 ⟨⟨sub_nonneg.2 (Divisor.area_mono le), interior_subset <|
      s ⟨y⁻¹, t (subset_tsupport _ z), y * g, subset_tsupport _ ((Divisor.apply_pos.2 z).trans_le k).ne', by simp⟩⟩, ok⟩
  replace q : 0 < η / 3 := by positivity
  filter_upwards [ih _ q, (v.isSection_D m' m d (f'.mono (le.trans l)) (f.mono (le.trans l))).thin q, S.thin_fits f'.mem] with γ ih k fit M c Λ pos
  have step := rawHull_add_layer_le m m' d (f.mono l) (f'.mono (le.trans l)) fit le n o o' a a' (v.dom_act a g).2 (on_emb _ a.1 a') c pos
  replace h := h g D _ (f.mono l) le le_rfl
  simp only [Lin.Sub.pow_unit] at h
  have := M.rank_nonneg; have := T'.unit_pos; have := γ.area_nonneg
  grw [k, h] at step
  simp only [Fintype.sum_option, Option.elim]
  linarith [ih M c Λ pos]

theorem thin_layers (m : T ∈ v.frames) (m' : T' ∈ v.frames) (f : S.Fits T E) (f' : S.Fits T' E) (z : E ≠ 0) (near : U ∈ 𝓝ˢ (tsupport E))
    (n : v.const N) (o : On T.sitesᶜ N) (a : v.dom T A) (pos : 0 < exc N A) (e : 0 < ε) :
    ∀ᶠ γ in thin G, ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (u : ι → G), (∀ i, 0 ≤ p i ∧ u i ∈ U) ∧ ∑ i, p i = 1 ∧
      ∀ M : Sys Ω, M.Over v.const ⊤ → ∀ Λ ≥ 0, ∑ i, p i * (sys N (v.act (u i) A) * M).hull v.const Λ ≤
        (v.pad T' γ * sys (N ⊓ T.space) (v.jets T E A) * M).hull v.const Λ + ε * Λ := by
  obtain ⟨R, -, r, on⟩ := On.exists_countable_family (X := ![N, A]) fun _ => on_univ _
  obtain ⟨g, d⟩ := Site.exists_disjoint T'.countable (T.countable.union r)
  have ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 d.symm
  obtain ⟨ι, _, p, u, ok, sum, h⟩ := exists_rawHull_layers_le m (v.move_mem m' g) d₁ f (f'.move g) near n o (On.compl (on 0) d₂) a
    (On.compl (on 1) d₂) (half_pos (mul_pos e pos))
  have area := Divisor.area_pos.2 z
  have := T.unit_pos; have := T'.unit_pos
  have rank (g) : exc N (v.act g A) = exc N A := by rw [← (v.act g).exc_apply_apply (v.const_le n) a.1, v.act_const g n]
  have total : exc (N ⊓ T.space) (v.jets T E A) = T.unit * E.area * exc N A := by
    rw [← v.excess_jets_jets m f (v.dom_const n o) a, v.jets_const m f n o, Frame.mark, exc, exc, sup_comm (Lin.Sub.pow ..), sup_assoc,
      sup_eq_right.2 (v.K_le_jets T E A), Lin.Sub.pow_unit]
  filter_upwards [h (T'.unit * T.unit * E.area * (ε * exc N A / 2)) (by positivity), thin_ne_zero, S.thin_fits f'.mem] with γ h z fit
  refine ⟨ι, ‹_›, (p · / E.area), u, fun i => ⟨div_nonneg (ok i).1 area.le, (ok i).2⟩, by rw [← Finset.sum_div, sum, div_self area.ne'],
    fun M c Λ l => ?_⟩
  have := c.pos; have := Divisor.area_pos.2 z
  replace h := h M c.source Λ l
  simp only [pad_move, Frame.move_unit] at h
  simp only [Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, rank, total, v.rank_pad fit, div_mul_div_comm, ← Finset.sum_div]
  field_simp; linarith

end SteinbergRankThree.Surface.Var
