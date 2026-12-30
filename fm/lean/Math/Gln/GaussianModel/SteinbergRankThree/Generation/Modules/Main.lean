import Gln.GaussianModel.SteinbergRankThree.Surface.Flatness
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.Decay
namespace SteinbergRankThree.CoordinateGeneration
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Divisor Filter Topology Modules

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {𝔽 : SubField Ω} {H : Set G}

theorem Modules.eventually_smul_le {E C : Profile G} (p : ∀ u ∈ tsupport E, 0 < C u) : ∀ᶠ η : ℝ in 𝓝 0, η • E ≤ C := by
  filter_upwards [IsCompact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun η u => η * E u < C u) E.hasCompactSupport fun u m =>
    (continuous_fst.mul E.continuous.snd').continuousAt.eventually_lt C.continuous.snd'.continuousAt (by simpa using p u m)] with η h
  refine le_def.2 fun u => ?_
  by_cases m : u ∈ tsupport E
  · have := (h u m).le
    obtain s | s := le_total η 0 <;> simp [s, this]
  · simp [image_eq_zero_of_notMem_tsupport m]

theorem Modules.Twin.eq {N : Lin} [Sited N] (t : Twin N 𝔽 v.field) (h : HasTests v.frames H v.pt) (c : IsCoordinates v 𝔽 H) {ι : Type} [Finite ι]
    {X : Ω.Sub ι} (x : v.field X) : t.b X = t.a X := by
  refine (eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))) (by rw [t.a.rk_eq, t.b.rk_eq x])).symm
  suffices k : ∀ ε > 0, exc (t.a X) (t.b X) ≤ (1 + Nat.card ι) * ε from
    le_of_forall_gt_imp_ge_of_dense fun ε p => (k (ε / (1 + Nat.card ι)) (by positivity)).trans_eq (by field_simp)
  intro ε pos
  obtain ⟨E, e, decay⟩ := t.exists_decay c h
  obtain ⟨γ, p, near⟩ := (frequently_thin.and_eventually (eventually_curry_iff.1 (t.near c.const_le x 1 ε pos))).exists
  obtain ⟨C, q, far⟩ := t.exists_layer_le c (IsCompact.diff E.hasCompactSupport (isOpen_lt (continuous_const (y := 0)) γ.continuous))
    (Set.sdiff_subset_sdiff e (by simpa))
  obtain ⟨η, decay, l⟩ := ((decay ε pos).and_eventually (eventually_smul_le (E := E) (C := γ ⊔ C) fun u m =>
    lt_sup_iff.2 (or_iff_not_imp_left.2 fun n => q u ⟨m, n⟩))).exists
  obtain ⟨R, r, o⟩ := exists_on X
  have good : ∀ᶠ p in fine v, p.1 ≠ 0 ∧ p.2 ∈ v.frames ∧ S.Fits p.2 p.1 ∧ Disjoint p.2.sites R := eventually_curry_iff.2 <|
    ((Maass.thin_support S.nhd_mem).and (mem_inf_of_right (mem_principal_self _))).mono fun β b =>
      (eventually_wide (S.bound * β.peak) r).mono fun T w => ⟨b.2, w.1, ⟨v.subset w.1, b.1, w.2.1⟩, w.2.2⟩
  obtain ⟨β, k⟩ := (eventually_curry_iff.1 (good.and (decay.and ((far γ).and (eventually_top.1 (eventually_curry_iff.1 near) 0))))).exists
  obtain ⟨T, ⟨n, m, f, d⟩, decay, far, near⟩ := k.exists
  have size A : exc (t.layer (β, T) A) (t.b (T.K v.pt β)) = t.size (β, T) A := by simp [Twin.layer, Twin.size, exc]
  have space := v.const_space m
  have top : t.layer (β, T) 0 = t.b T.space := by
    rw [Twin.layer, T.K_zero, ← t.agree (c.const_le space), sup_eq_left.2 (t.b.mono (v.field_K m β) (v.const_le space) (T.K_le ..))]
  have whole := t.free_b.excess_mul_right_of_indep (Y := t.a X) (Y' := t.b X) (t.mem_b (v.const_le space)) (t.mem_b (v.field_K m β))
    (On.indep (Class.prod _ (t.b.on (v.const_le space) T.on_space) (t.on_K m β)) (Class.prod _ (t.a.on o) (t.b.on x o)) d)
  rw [← top, size, inf_comm, sup_comm] at whole
  simp only [about_one, sup_eq_right.2 (le_def.2 γ.nonneg : 0 ≤ γ), v.act.one_apply x, excessOnPiece] at near
  refine le_of_mul_le_mul_left (a := t.size (β, T) 0) ?_ ?_
  · grw [← whole, excess_triangle₄ _ (t.b X ⊔ (t.layer (β, T) γ).pow ι), near, excess_sup_sup (t.b X), excess_self₃, excess_pow,
      excess_mono₃ (far.trans (t.layer_anti _ l)) (le_refl (t.b _)), size, decay,
      excess_mono₃ (le_refl (t.layer _ 0)) (show t.b (T.K v.pt β) ≤ t.layer (β, T) γ from le_sup_right), size]
    linarith
  · rw [← size, top, t.b.exc_apply_apply (v.const_le space) (v.field_K m β), S.exc_K f]; exact mul_pos T.unit_pos (area_pos.2 n)

theorem generates_of_flat (h : HasTests v.frames H v.pt) (c : IsCoordinates v 𝔽 H) (f : FlatExt (SubField.inclusion c.le_field)) : 𝔽 = v.field :=
  let ⟨_, _, t, k⟩ := exists_twin _ f; c.le_field.antisymm fun _ _ _ x => k x (t.eq h c x)

theorem generates (h : HasTests v.frames H v.pt) (c : IsCoordinates v 𝔽 H) : 𝔽 = v.field :=
  generates_of_flat h c (v.flatExt c.const_le _)

end SteinbergRankThree.CoordinateGeneration
