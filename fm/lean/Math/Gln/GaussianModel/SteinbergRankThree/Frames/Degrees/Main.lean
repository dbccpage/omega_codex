import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.QuotientJets
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {ψ γ : Profile G} {A Y : Ω.Sub Unit} {κ : ℝ}

theorem _root_.SteinbergRankThree.into_inf_source (k : SubField Ω) (N A : Ω.Sub Unit) : Into k 0 (sys N A) (sys N (N ⊓ A)) :=
  have z : (⊤ : Ω.Sub Unit) ≠ ⊥ := Copying.rk_pos.1 (by simp)
  Including.into_iff.2 ⟨⊤, ⊤, k.top, k.top, z, z, by simp [excess_eq_rank_sub_rank_inf₂], by
    simpa [← Sys.one_def] using (Including.Maps.of_le (k := k) (N := N) (A := A) (A' := N ⊓ A) (e := 0) le_rfl (by simp)).goes⟩

theorem acts_pad_mark (e : S.IsCell ψ) (m : T ∈ v.frames) (f : S.Fits T γ) (a : v.field A) (oY : On T.sitesᶜ Y) (oA : On T.sitesᶜ A) :
    v.acts ψ (Y ⊓ T.space) (T.mark v.pt γ A) = v.acts ψ Y A * (T.unit * γ.area) := by
  have c := v.const_space m
  have k := v.field_K m γ
  have s : v.field (A ⊔ T.K v.pt γ) := Class.sup _ a k
  have h := v.acts_mul e a c k oY oA (by simpa using T.on_space) (by simpa using T.on_K v.pt γ)
  rw [pow_unit, pow_unit, S.exc_K f] at h
  rw [← h, Frame.mark, pow_unit, pow_unit, ← sup_inf_assoc_of_le _ (T.K_le ..), sup_comm]
  refine le_antisymm ?_ (v.acts_mono e s (v.field.inf s (v.const_le c)) le_rfl inf_le_left)
  have h := v.acts_sup_add_inf e s (v.const_le c) (Y ⊓ T.space) T.space
  rw [inf_right_idem, v.acts_const_right e c, excess_self₃, add_zero] at h
  exact (le_add_of_nonneg_left (v.acts_nonneg ..)).trans h

variable [v.Pointed]

theorem JetSlopeBounds.jetsAdd (𝓢 : v.JetSlopeBounds) (k : v.HasPadDegrees κ) (p : 0 ≤ κ) (z : ψ ≠ 0) (s : tsupport ψ ⊆ 𝓢.V) (s' : tsupport ψ.star ⊆ 𝓢.V) :
    v.JetsAdd ψ (κ * ψ.peak) := fun {N A A'} d le j x => by
  obtain ⟨cN, a, -⟩ := Sys.over_sys.1 x.over
  have e : S.IsCell ψ := ⟨s.trans 𝓢.V_subset, z⟩
  obtain rfl | a0 := eq_or_ne A ⊥
  · obtain rfl : A' = ⊥ := by simpa using j.rk_eq e a
    exact x.mono (le_add_of_nonneg_right (mul_nonneg p ψ.peak_nonneg))
  refine degLe_of_twisted x.over le e.small z j fun δ δ0 R r oN oA => ?_
  obtain ⟨T, B, t, mB, dT, dB, apart, h⟩ := x.exists_jets k le a0 z s s' r oN oA (half_pos δ0)
  have := T.width_pos
  have := lt_min (half_pos δ0) B.width_pos
  obtain ⟨γ, ⟨C, cC, oC, sub, near, deg⟩, leaf, b, t'⟩ := (h.and ((𝓢.leaf (b := T.width + (T.width + B.width - min (δ / 2) B.width)) t.mem t.mem mB
    apart z s t.wide t.wide (by linarith [min_le_right (δ / 2) B.width]) (by linarith)).and ((𝓢.thin_carries mB).and (𝓢.thin_carries t.mem)))).exists
  have m := 𝓢.subset t.mem
  have n := 𝓢.subset mB
  have f := t.fits
  have dK : v.dom T (B.K v.pt γ) := ⟨v.field_K n γ, On.mono (B.on_K ..) apart.subset_compl_left⟩
  have dC : v.dom T C := ⟨v.const_le cC, oC⟩
  have dA : v.dom T (B.K v.pt γ ⊔ C) := Class.sup _ dK dC
  have oB := On.mono B.on_space apart.subset_compl_left
  have μ : 0 < B.unit * γ.area := mul_pos B.unit_pos (Divisor.area_pos.2 b.ne_zero)
  have ν : 0 < T.unit * ψ.area := mul_pos T.unit_pos (Divisor.area_pos.2 z)
  have rank := v.excess_inf_space_jets₂ m f dK (v.const_space n) oB
  rw [pow_unit, inf_comm, S.exc_K b.fits] at rank
  have eq := v.jets_K m f n apart t'.fits b.fits
  have src := v.const.inf (v.const_space m) (v.const_space n)
  have f₀ := v.field.inf (v.const_le src) (v.field_jets m f dK)
  have cut {X Z : Ω.Sub Unit} (l : X ≤ T.space ⊓ B.space) : X ⊓ (T.space ⊓ B.space ⊓ Z) = X ⊓ Z := by rw [← inf_assoc, inf_eq_left.2 l]
  have same {X Z : Ω.Sub Unit} (l : X ≤ T.space ⊓ B.space) : exc X (T.space ⊓ B.space ⊓ Z) = exc X Z := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, cut l]
  rw [← inf_assoc] at deg
  obtain ⟨c, f₁, pos⟩ := Sys.over_sys.1 deg.over
  have o := Sys.over_sys.2 ⟨c, v.field.inf (v.const_le src) f₁, pos.trans_eq (same inf_le_left).symm⟩
  have covers : Sys.Covers v.const 0 (sys (T.space ⊓ B.space ⊓ N) (v.jets T ψ (B.K v.pt γ ⊔ C)))
      (sys (T.space ⊓ B.space ⊓ N) (T.space ⊓ B.space ⊓ v.jets T ψ (B.K v.pt γ ⊔ C))) := fun M y Λ p => by
    rw [zero_mul, add_zero]; exact (Sys.hull_mul_congr c y.source p (cut inf_le_left)).le
  have fin : v.variety.Finite (sys (T.space ⊓ B.space ⊓ N) (v.jets T ψ (B.K v.pt γ ⊔ C))) := by
    rw [show v.jets T ψ (B.K v.pt γ ⊔ C) = T.K v.pt ψ ⊔ (T.D B γ ⊔ C ⊓ T.space) by
      rw [v.jets_sup m f dK dC, eq, v.jets_const m f cC oC, Frame.mark, pow_unit, pow_unit]; order] at pos ⊢
    exact (Stage.Fits.finite (s := v.tower) ⟨m, f, by simp [Level.Fixes], z⟩).piece c
      (Class.sup v.const.toClass (v.const_D m n apart t'.fits b.fits) (v.const.inf cC (v.const_space m))) (by order)
      (sup_le ((T.D_le ..).trans inf_le_left) inf_le_right) pos
  have off : On Rᶜ (T.space ⊓ B.space) := Class.inf _ (On.mono T.on_space dT.subset_compl_right) (On.mono B.on_space dB.subset_compl_right)
  refine ⟨_, _, _, T.width + B.width - min (δ / 2) B.width, T, m, Sys.over_sys.2 ⟨src, f₀, by rw [same le_rfl, rank]; positivity⟩, off,
    Class.inf _ off (On.mono (v.on_jets m f dK (B.on_K ..)) (dT.union_left dB).subset_compl_right),
    inf_le_inf_left _ (v.jets_mono m f dK dA le_sup_left), inf_le_left, fun ε p => ((leaf ε p).and (thin_over_pad m)).mono fun β h => ?_, fin.of_covers o covers,
    (deg.of_covers o covers).dot_le.trans (by linarith [min_le_left (δ / 2) B.width]), fun Y y oY => ?_⟩
  · rw [← eq] at h
    have o := Sys.over_sys.2 ⟨src, f₀, by rw [same le_rfl, rank]; positivity⟩
    simpa using h.1.trans ((into_inf_source ..).mul_left _) (h.2.mul o)
  have oT {X : Ω.Sub Unit} (o : On R X) := On.mono o dT.subset_compl_left
  have h := v.abs_acts_sub_le e dA.1 (B := B.mark v.pt γ A)
    (by rw [Frame.mark, pow_unit, pow_unit]; exact Class.sup _ dK.1 (v.field.inf a (v.const_le (v.const_space n)))) (Y ⊓ B.space) (Y ⊓ B.space)
  rw [acts_pad_mark e n b.fits a (On.mono oY dB.subset_compl_left) (On.mono oA dB.subset_compl_left), dist_self, zero_add,
    v.acts_eq m f dA (Class.inf _ (oT oY) oB), pow_unit] at h
  rw [same le_rfl, same inf_le_left, rank, ← div_div, div_sub' μ.ne', abs_div, abs_of_pos μ, div_le_iff₀ μ, mul_comm _ (v.acts ..),
    show T.space ⊓ B.space ⊓ Y = Y ⊓ B.space ⊓ T.space by ac_rfl]
  exact h.trans ((sup_comm C _ ▸ near).trans (by gcongr; linarith))

variable (v) [t : v.Twists]

theorem exists_jetsAdd_of (k : v.HasPadDegrees κ) (p : 0 ≤ κ) : ∃ V ∈ 𝓝 (1 : G), ∀ ψ : Profile G, ψ ≠ 0 → tsupport ψ ⊆ V → v.JetsAdd ψ (κ * ψ.peak) :=
  have ⟨𝓢⟩ := t.out
  ⟨_, inter_mem 𝓢.V_mem (inv_mem_nhds_one G 𝓢.V_mem), fun ψ z s => 𝓢.jetsAdd k p z (s.trans Set.inter_subset_left)
    (ψ.tsupport_star_eq ▸ Set.inv_subset.2 (s.trans Set.inter_subset_right))⟩

theorem exists_jetsAdd : ∃ C > 0, ∃ V ∈ 𝓝 (1 : G), ∀ ψ : Profile G, ψ ≠ 0 → tsupport ψ ⊆ V → v.JetsAdd ψ (C * ψ.peak) :=
  have p : 0 < 2 * S.bound := by linarith [S.one_le_bound]
  ⟨_, p, v.exists_jetsAdd_of (fun m f z => v.tower.degree_le (v.width_pad m f z (by simp [Level.Fixes]))) p.le⟩

theorem hasJetDegrees (k : v.HasPadDegrees κ) (p : 0 ≤ κ) : v.HasJetDegrees κ := fun t t0 h h0 => by
  obtain ⟨V, n, j⟩ := v.exists_jetsAdd_of k p
  filter_upwards [plateau_ne_zero, plateau_support n, plateau_peak] with ψ z s e N A B d l i x
  exact (j ψ z s l i x).mono (by rw [e]; gcongr; linarith)

end SteinbergRankThree.Surface.Var
