import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Gln.Motives.AbelianVarieties.Shtukas.Noise.DirectSumVirtualLattices
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.AverageOfMarks
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Setting
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Fibre

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

theorem le_top : 2 * S.a + 100 ≤ (S.top : ℝ) := by exact_mod_cast S.flags.le_top
theorem top_pos : (0 : ℝ) < S.top := lt_of_lt_of_le (by positivity) S.le_top

theorem size_n : I.PowSize ℤ_[2] S.n (100 * S.top) := by
  simpa [Index.PowSize, Index.digits, n] using I.hasSize_digits (a := 100 * S.top) one_lt_two (by positivity)

theorem modulus : I.Modulus S.n := S.size_n.modulus
theorem t_le (τ : ℝ) : S.t τ ≤ S.n := fun _ => min_le_right _ _

theorem size_t' (τ : ℝ) : I.PowSize ℤ_[2] (S.t τ) (min (max τ 0) (100 * S.top)) := by
  refine Index.HasSize.pow_min (t := I.digits 2 τ) ?_ S.size_n
  rcases le_total 0 τ with h | h
  · simpa [Index.PowSize, h] using I.hasSize_digits one_lt_two h
  · simpa [Index.PowSize, h, Index.digits_nonpos one_lt_two h] using Index.HasSize.one

theorem size_t {τ : ℝ} (h : 0 ≤ τ) (le : τ ≤ 100 * S.top) : I.PowSize ℤ_[2] (S.t τ) τ := by
  simpa [h, le] using S.size_t' τ

theorem rank_pos (m : Motive) : (0 : ℝ) < Module.finrank ℤ_[2] m.O := Nat.cast_pos.2 (m.small anIndex).rank_pos
theorem inv_rank_le (m : Motive) : (Module.finrank ℤ_[2] m.O : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one _

theorem large_x : Shtuka.Large (I := I) fun i => (S.x i : ℝ) := fun k =>
  (((Index.hasSize_U (I := I)).pow₀ k).lt S.size_x (Nat.cast_pos.2 (by have := S.twelve_le; omega))).mono fun _ => le_of_lt

theorem good : Shtuka.Good (fun _ : I => m.V) fun _ => S.p :=
  ⟨.of_forall fun _ => S.prime, .of_forall fun _ => S.notMem, .const _⟩

theorem odd_p : Odd S.p := S.prime.odd_of_ne_two fun e => S.notMem (by rw [e]; exact m.V.two)
theorem odd_x (i : I) : Odd (S.x i) := S.odd_p.pow.mul (S.odd i)

theorem isUnit_one (i : I) : IsUnit (S.one i).1 := by
  have : IsUnit (S.x i : ℤ_[2]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (Nat.coprime_two_left.2 (S.odd_x i)))
  simpa [one] using this.map (algebraMap ℤ_[2] m.O)

theorem dir_rid (i : I) (z : S.A) : S.dir S.rid i z = Res.map (S.n i) (.toSpanSingleton ℤ_[2] S.A z) :=
  congrArg (Res.map (S.n i)) (LinearMap.ext fun _ => by simp)

theorem dir_rid_split (i : I) {z : S.A} (h : IsUnit z.1) :
    ∃ r : Res ℤ_[2] S.A (S.n i) →+ Res ℤ_[2] ℤ_[2] (S.n i), ∀ x, r (S.dir S.rid i z x) = x := by
  obtain ⟨r, hr⟩ := GalRep.markHom_split (R := ℤ_[2]) (M := ℤ_[2]) h (S.n i)
  refine ⟨r.comp (Res.map _ ((TensorProduct.rid ℤ_[2] m.O).symm.toLinearMap ∘ₗ .fst _ _ _)), fun x => .trans ?_ (hr x)⟩
  rw [dir_rid, AddMonoidHom.comp_apply, Res.map_map]
  congr 3
  exact LinearMap.ext_ring (by simp)

theorem inl_split (i : I) : ∃ r : Res ℤ_[2] S.A (S.n i) →+ Res ℤ_[2] m.O (S.n i),
    ∀ x, r (Res.map (S.n i) (LinearMap.inl ℤ_[2] m.O (Fin S.k → ℤ_[2])) x) = x :=
  ⟨Res.map _ (.fst _ _ _), fun x => by simp [Res.map_map]⟩

variable {M M' : Type} [AddCommGroup M] [Module ℤ_[2] M] [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M]
  [AddCommGroup M'] [Module ℤ_[2] M'] [Module.Free ℤ_[2] M'] [Module.Finite ℤ_[2] M']
  {Y : I → W.Boxes ℤ_[2] M} {Y' : I → W.Boxes ℤ_[2] M'} {φ : W.Fibre I} {σ τ τ' b u u' : ℝ} {c : I → ℤ} {s δ : I → ℝ}

theorem sample : I.Sample fun i => Res ℤ_[2] M (S.n i) := Shtuka.sample_res S.modulus

theorem map_zsmul_id (n : ℕ) (c : ℤ) : Res.map n (c • LinearMap.id : M →ₗ[ℤ_[2]] M) = c • .id _ := Res.hom_ext fun _ => rfl

abbrev box (Y : I → W.Boxes ℤ_[2] M) (τ : ℝ) (i : I) : W.Flag (Res ℤ_[2] M (S.n i)) := Y i (S.n i) (S.t τ i)

theorem mor_of_bdd {f : I → M →ₗ[ℤ_[2]] M'} (h : φ.Bdd Y Y' f b) (h0 : 0 ≤ τ) (le : τ + b ≤ τ') (hi : τ + b ≤ 100 * S.top) :
    φ.Mor (S.box Y τ) (S.box Y' τ') fun i => Res.map (S.n i) (f i) :=
  h _ _ _ S.modulus (S.t_le τ) (S.t_le τ') <| ((S.size_t' τ).div (S.size_t' τ')).sizeLE.mono <| by
    have := le_min (le.trans (le_max_left τ' 0)) hi
    have := min_le_left (max τ 0) (100 * S.top)
    rw [max_eq_left h0] at this ⊢
    linarith

theorem mor_box (l : φ.IsLattice Y) (h : I.SizeLE (fun i => c i) b) (h0 : 0 ≤ τ) (le : τ + b ≤ τ')
    (hi : τ + b ≤ 100 * S.top) : φ.Mor (S.box Y τ) (S.box Y τ') fun i => c i • .id _ := by
  simpa only [map_zsmul_id] using S.mor_of_bdd (l.smul c b h) h0 le hi

theorem state_box (l : φ.IsLattice Y) (τ : ℝ) : φ.State (S.box Y τ) := (l.box _ _ S.modulus (S.t_le τ)).toState

variable [StateTheory] [HeightAverageLaws]

theorem box_β (φ : W.Fibre I) (τ : ℝ) : φ.Box (S.β τ) fun i => (Res.down ℤ_[2] ℤ_[2] (S.n i) (S.t τ i)).ker :=
  (isLattice_β (φ := φ) ℤ_[2]).box _ _ S.modulus (S.t_le τ)

theorem state_β (φ : W.Fibre I) (τ : ℝ) : φ.State (S.β τ) := (S.box_β φ τ).toState

theorem height_β (τ : ℝ) (i : I) : W.height (S.β τ i) = 0 := W.height_chart _ (Chart.isChart_digits ℤ_[2] _ _)

theorem light_β (τ : ℝ) (H : I → ℝ) : W.Light (S.β τ) H := .of_neutral (.of_forall (S.height_β τ))

theorem mor_β (φ : W.Fibre I) (h : I.SizeLE (fun i => c i) b) (h0 : 0 ≤ τ) (le : τ + b ≤ τ') (hi : τ + b ≤ 100 * S.top) :
    φ.Mor (S.β τ) (S.β τ') fun i => c i • .id _ := S.mor_box (isLattice_β ℤ_[2]) h h0 le hi

theorem mor_β_id (φ : W.Fibre I) (h0 : 0 ≤ τ) (le : τ ≤ τ') (hi : τ ≤ 100 * S.top) :
    φ.Mor (S.β τ) (S.β τ') fun _ => .id _ := by
  simpa using S.mor_β φ (c := fun _ => 1) (b := 0) (τ' := τ') (.const _) h0 (by simpa) (by simpa)

theorem state_spreadFlag_frame [Chebotarev] (hs : ∀ i, 0 < s i) (τ : ℝ) :
    (W.generic I).State (Shtuka.spreadFlag W (fun _ => m.V) (fun _ => m.V.frame) (fun i => S.x i) s (S.β τ)) := by
  apply Shtuka.Frames.state_spreadFlag <;> first
    | exact (m.small I).frames | exact m.small I | exact S.large_x | exact S.modulus | exact S.state_β _ _
    | exact .of_forall hs

theorem state_rescaledSpreadFlag [Chebotarev] (hs : ∀ i, 0 < s i) (φ : W.Fibre I) (τ : ℝ) : φ.State (S.RescaledSpreadFlag s τ) :=
  (W.generic_finer φ).state <| ((S.state_spreadFlag_frame (fun i => div_pos (hs i) (rank_pos m)) τ).move
    fun i => Res.congr (S.n i) (TensorProduct.rid ℤ_[2] m.O)).smul
    (inv_nonneg.2 (rank_pos m).le)

theorem state_residueFlag (φ : W.Fibre I) (τ : ℝ) : φ.State (S.ResidueFlag τ) :=
  ((S.state_β φ τ).smul (inv_nonneg.2 (rank_pos m).le)).along S.sample (.of_forall fun i => S.dir_rid_split i (S.isUnit_one i))

theorem light_residueFlag (τ : ℝ) (H : I → ℝ) : W.Light (S.ResidueFlag τ) H := ((S.light_β τ H).dil _).along _

section
variable [W.HasShtukas]

theorem zFacts (W : HeightedPlaceSystem) [W.HasShtukas] (I : Index) (m : Motive) : Shtuka.ZFacts W fun _ : I => m.V :=
  HeightedPlaceSystem.HasShtukas.zFacts (m.small I)

theorem state_Z (h : ∀ i, 0 < δ i) (φ : W.Fibre I) (τ : ℝ) : φ.State (S.Z δ τ) :=
  (W.generic_finer φ).state <| (S.state_box ((zFacts W I m).low h).toIsLattice τ).smul (inv_nonneg.2 (rank_pos m).le)

theorem low_Z (h : ∀ i, 0 < δ i) (τ : ℝ) : W.Low (S.Z δ τ) δ := (((zFacts W I m).low h).low _ _ S.modulus (S.t_le τ)).dil _

theorem mor_Z (hδ : ∀ i, 0 < δ i) (φ : W.Fibre I) (h : I.SizeLE (fun i => c i) b) (h0 : 0 ≤ τ) (le : τ + b ≤ τ')
    (hi : τ + b ≤ 100 * S.top) : φ.Mor (S.Z δ τ) (S.Z δ τ') fun i => c i • .id _ :=
  (W.generic_finer φ).mor <| (S.mor_box ((zFacts W I m).low hδ).toIsLattice h h0 le hi).smul _

theorem state_Lo (h : ∀ i, 0 < δ i) (φ : W.Fibre I) (τ : ℝ) : φ.State (S.Lo δ τ) :=
  (S.state_Z h φ _).along S.sample (.of_forall S.inl_split)

theorem low_Lo (h : ∀ i, 0 < δ i) (τ : ℝ) : W.Low (S.Lo δ τ) δ := (S.low_Z h _).along _

end

variable [ElementFunctorNoiseTheory]

theorem dim_β (φ : W.Fibre I) (h : 0 ≤ τ) (le : τ ≤ 100 * S.top) : dim (φ.N (S.β τ)) = τ :=
  ((isLattice_β (φ := φ) ℤ_[2]).dim_N S.modulus (S.t_le τ) (S.size_t h le)).trans (by simp)

theorem rk_β (φ : W.Fibre I) (h : 0 ≤ τ) (le : τ ≤ 100 * S.top) : φ.rk (S.β τ) (fun _ => .id _) = τ :=
  (S.state_β φ τ).dim_N.symm.trans (S.dim_β φ h le)

theorem hom_times {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] (f : ∀ i, X i →+ X' i) (c : I → ℤ)
    (y : φ.E X) : φ.hom f (times φ c y) = times φ c (φ.hom f y) := by
  simp only [times, hom_hom]
  exact hom_ext (by simp) _

theorem proj_times (c : I → ℤ) (y : φ.Hat ℤ_[2] M) : φ.proj S.n (c • y) = times φ c (φ.proj S.n y) := by
  simp only [smul_def, proj_act, map_zsmul_id, times]

theorem times_β (φ : W.Fibre I) (h : I.SizeLE (fun i => c i) b) (h0 : 0 ≤ τ) (le : τ + b ≤ τ') (hi : τ + b ≤ 100 * S.top) :
    ∀ y ∈ φ.N (S.β τ), times φ c y ∈ φ.N (S.β τ') :=
  ((S.state_β φ τ).mor_iff (S.state_β φ τ')).1 (S.mor_β φ h h0 le hi)

theorem β_mono (φ : W.Fibre I) (h0 : 0 ≤ τ) (le : τ ≤ τ') (hi : τ ≤ 100 * S.top) : φ.N (S.β τ) ≤ φ.N (S.β τ') :=
  ((S.state_β φ τ).N_le_iff (S.state_β φ τ')).2 (S.mor_β_id φ h0 le hi)

theorem N_box (l : φ.IsLattice Y) (h : 0 ≤ τ) (le : τ ≤ 100 * S.top) : φ.N (S.box Y τ) = (φ.ball Y τ).map (φ.proj S.n) :=
  (l.balls.map_proj S.modulus (S.t_le τ) (S.size_t h le)).symm

theorem cancel_β (φ : W.Fibre I) (h : I.IntSize c b) (h0 : 0 ≤ τ) (h0' : 0 ≤ τ') (hi : τ + b ≤ 100 * S.top)
    (hi' : τ' + b ≤ 100 * S.top) : ∀ y ∈ φ.N (S.β τ'), times φ c y ∈ φ.N (S.β (τ + b)) → y ∈ φ.N (S.β τ) := by
  have l := isLattice_β (φ := φ) ℤ_[2]
  have hb := h.int_nonneg
  have e {τ : ℝ} (h : 0 ≤ τ) (le : τ ≤ 100 * S.top) : φ.N (S.β τ) = _ := S.N_box l h le
  rw [e h0 (by linarith), e h0' (by linarith), e (by linarith) hi]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, k⟩
  rw [← proj_times] at k
  obtain rfl := l.injOn S.size_n le_rfl (l.mem_of_le hz hi) (l.mem_of_le (l.smul_mem h.int_sizeLE hy) hi') k
  exact ⟨y, l.balls.cancel h hy hz, rfl⟩

theorem fraction_of_mor {x : I → ℤ_[2]} (hu : 0 < u) (hu' : 0 < u') (hσ : 0 < σ) (hσ' : σ ≤ 100 * S.top) (hτ : 0 ≤ τ)
    (hτ' : τ < 100 * S.top)
    (h : φ.Mor (fun i => ((u : ℝ) • S.β σ i)) (fun i => ((u' : ℝ) • S.β τ i)) fun i => Res.map (S.n i) (.toSpanSingleton ℤ_[2] _ (x i))) :
    ∃ d z : I → ℤ, (∀ i, 0 < d i) ∧ I.IntSize d 0 ∧ I.SizeLE (fun i => z i) (τ - σ) ∧
      ∀ᶠ i in I.𝒰, (d i : ℤ_[2]) * x i - z i ∈ mults ℤ_[2] ℤ_[2] (S.n i) :=
  ElementFunctorNoiseTheory.residue S.size_n (S.t_le σ) (S.t_le τ) (S.size_t hσ.le hσ') (S.size_t hτ hτ'.le) hσ hτ'
    ((S.box_β φ σ).mor_of_smul (S.box_β φ τ) hu hu' h)

theorem sizeLE_of_mor (hc : I.SizeLE (fun i => c i) (50 * S.top)) (hu : 0 < u) (hu' : 0 < u') (hσ : 0 < σ)
    (hσ' : σ ≤ 100 * S.top) (hτ : 0 ≤ τ) (hτ' : τ ≤ 50 * S.top)
    (h : φ.Mor (fun i => ((u : ℝ) • S.β σ i)) (fun i => ((u' : ℝ) • S.β τ i)) fun i => c i • .id _) :
    I.SizeLE (fun i => c i) (τ - σ) := by
  have := S.top_pos
  obtain ⟨d, z, pos, hd, hz, e⟩ := S.fraction_of_mor (φ := φ) (x := fun i => c i) hu hu' hσ hσ' hτ (by linarith) <| by
    convert h using 2 with i
    rw [← map_zsmul_id]
    exact congrArg _ (LinearMap.ext_ring (by simp))
  refine hz.of_abs_le ?_
  filter_upwards [e, S.size_n.gt_of_sizeLE ((hc.negligible_mul hd.int_sizeLE).sub (hz.mono (by linarith))) (by linarith)]
    with i e lt
  have : d i * c i - z i = 0 := Int.eq_zero_of_abs_lt_dvd
    ((Adic.dvd_intCast (R := ℤ_[2]) (n := S.n i)).1 (by simpa using mem_mults_self.1 e)) (by exact_mod_cast lt)
  rw [← sub_eq_zero.1 this, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs (pos i).ne')

theorem N_Un_eq_map (φ : W.Fibre I) (τ : ℝ) : φ.N (S.ResidueFlag τ) =
    (φ.N fun i => (((Module.finrank ℤ_[2] m.O : ℝ)⁻¹ : ℝ) • S.β τ i)).map (φ.hom fun i => S.dir S.rid i (S.one i)) :=
  ((S.state_β φ τ).smul (inv_nonneg.2 (rank_pos m).le)).N_along S.sample (.of_forall fun i => S.dir_rid_split i (S.isUnit_one i))

theorem N_Lo [W.HasShtukas] (h : ∀ i, 0 < δ i) (φ : W.Fibre I) (τ : ℝ) : φ.N (S.Lo δ τ) =
    (φ.N (S.Z δ (τ + S.a - 3))).map (φ.hom fun i => Res.map (S.n i) (LinearMap.inl ℤ_[2] m.O (Fin S.k → ℤ_[2]))) :=
  (S.state_Z h φ _).N_along S.sample (.of_forall S.inl_split)

theorem mor_Lo [W.HasShtukas] (hδ : ∀ i, 0 < δ i) (φ : W.Fibre I) (h : I.SizeLE (fun i => c i) b) (h0 : 0 ≤ τ)
    (le : τ + b ≤ τ') (hi : τ + b ≤ 99 * S.top) : φ.Mor (S.Lo δ τ) (S.Lo δ τ') fun i => c i • .id _ := by
  have : (12 : ℝ) ≤ S.a := by exact_mod_cast S.twelve_le
  have := S.le_top
  rw [(S.state_Lo hδ φ τ).mor_iff (S.state_Lo hδ φ τ'), S.N_Lo hδ, S.N_Lo hδ]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, ((S.state_Z hδ φ _).mor_iff (S.state_Z hδ φ _)).1
    (S.mor_Z hδ φ h (by linarith) (by linarith) (by linarith)) y hy, hom_times _ c y⟩

def axis (l : Fin S.k) (i : I) : Res ℤ_[2] ℤ_[2] (S.n i) →+ Res ℤ_[2] S.A (S.n i) := S.dir S.rid i (S.unit l)

theorem y₂_axis (l : Fin S.k) (y) : φ.hom S.flags.y₂ (φ.hom (S.axis l) y) = 0 := by
  rw [hom_hom]
  exact hom_eq_zero (.of_forall fun i => Res.hom_ext fun x => by
    simp only [Flags.y₂, axis, dir_rid, AddMonoidHom.comp_apply, Res.map_mk]; simp [unit]) _

theorem yr_axis_eq_ite (l l' : Fin S.k) (y) : φ.hom (S.flags.yr l') (φ.hom (S.axis l) y) = if l' = l then y else 0 := by
  rw [hom_hom]
  split_ifs with h
  · refine .trans (congrFun (congrArg _ (hom_congr (.of_forall fun i => ?_))) y) (hom_id y)
    exact Res.hom_ext fun x => by simp only [Flags.yr, axis, dir_rid, AddMonoidHom.comp_apply, Res.map_mk]; simp [unit, h]
  · exact hom_eq_zero (.of_forall fun i => Res.hom_ext fun x => by
      simp only [Flags.yr, axis, dir_rid, AddMonoidHom.comp_apply, Res.map_mk]; simp [unit, h]) _

theorem eq_sum (y : φ.E fun i => Res ℤ_[2] S.A (S.n i)) :
    φ.hom (fun i => Res.map (S.n i) (LinearMap.inl ℤ_[2] m.O (Fin S.k → ℤ_[2]))) (φ.hom S.flags.y₂ y) +
      ∑ l, φ.hom (S.axis l) (φ.hom (S.flags.yr l) y) = y := by
  simp only [hom_hom, ← hom_sum, ← hom_add]
  refine .trans (congrFun (congrArg _ (hom_congr (.of_forall fun i => ?_))) y) (hom_id y)
  simp only [Flags.y₂, Flags.yr, axis, dir_rid, ← Res.map_comp, ← Res.map_sum, ← Res.map_add, ← Res.map_id]
  refine congrArg _ (LinearMap.ext fun z => Prod.ext ?_ (funext fun l => ?_))
  · simp [unit, Prod.fst_sum]
  · simp [unit, Prod.snd_sum, Pi.single_apply]

theorem real_eq (φ : W.Fibre I) (τ : ℕ) : S.flags.real φ τ ⊓ (φ.hom S.flags.y₂).ker =
    Finset.univ.sup fun l => (φ.N (S.β τ)).map (φ.hom (S.axis l)) := by
  refine le_antisymm ?_ (Finset.sup_le fun l _ => ?_)
  · rintro y ⟨h, z⟩
    rw [← S.eq_sum y, show φ.hom S.flags.y₂ y = 0 from z, map_zero, zero_add]
    exact AddSubgroup.sum_mem _ fun l hl => Finset.le_sup (f := fun l => (φ.N (S.β τ)).map (φ.hom (S.axis l))) hl
      ⟨_, AddSubgroup.mem_iInf.1 h l, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨AddSubgroup.mem_iInf.2 fun l' => ?_, S.y₂_axis l y⟩
    rw [AddSubgroup.mem_comap, yr_axis_eq_ite]
    split_ifs
    exacts [hy, zero_mem _]

theorem def_real (φ : W.Fibre I) (τ : ℕ) : Def (S.flags.real φ τ ⊓ (φ.hom S.flags.y₂).ker) :=
  S.real_eq φ τ ▸ HasDim.Def.finsetSup fun _ _ => (S.state_β φ τ).def_N.map _

theorem dim_real (φ : W.Fibre I) {τ : ℕ} (le : τ ≤ 4 * S.top) :
    dim (S.flags.real φ τ ⊓ (φ.hom S.flags.y₂).ker) = S.k * τ := by
  have d (l) := (S.state_β φ τ).def_N.map (S.axis l)
  suffices ∀ T : Finset (Fin S.k), dim (T.sup fun l => (φ.N (S.β τ)).map (φ.hom (S.axis l))) = T.card * τ by
    rw [real_eq, this]; simp
  intro T
  induction T using Finset.induction with
  | empty => simpa using HasDim.dim_bot
  | insert l T hl ih =>
    have one : dim ((φ.N (S.β τ)).map (φ.hom (S.axis l))) = τ :=
      (((S.state_β φ τ).def_N.dim_map_eq_iff _).2 fun y _ z => by
        simpa [z] using (S.yr_axis_eq_ite l l y).symm).trans (S.dim_β φ (by positivity) (by norm_cast; omega))
    have k : (T.sup fun l => (φ.N (S.β τ)).map (φ.hom (S.axis l))) ≤ (φ.hom (S.flags.yr l)).ker :=
      Finset.sup_le fun l' h => by
        rintro _ ⟨y, -, rfl⟩
        exact (S.yr_axis_eq_ite l' l y).trans (if_neg fun e : l = l' => hl (e ▸ h))
    have z : (φ.N (S.β τ)).map (φ.hom (S.axis l)) ⊓ (T.sup fun l => (φ.N (S.β τ)).map (φ.hom (S.axis l))) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨y, -, rfl⟩, h⟩
      have : y = 0 := ((S.yr_axis_eq_ite l l y).trans (if_pos rfl)).symm.trans (k h)
      simp [this]
    have := HasDim.modular (d l) (HasDim.Def.finsetSup (s := T) fun l _ => d l)
    rw [z, HasDim.dim_bot, one, ih] at this
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hl]
    push_cast
    linarith

theorem basic_times_β {τ b : ℕ} (φ : W.Fibre I) (le : τ + b ≤ 4 * S.top) (h : I.SizeLE (fun i => c i) b) :
    ∀ y ∈ φ.N (S.flags.β τ), times φ c y ∈ φ.N (S.flags.β (τ + b)) :=
  S.times_β φ h (by positivity) (by simp) (by norm_cast; omega)

theorem basic_cancel_β {τ τ' b : ℕ} (φ : W.Fibre I) (le : τ + b ≤ 4 * S.top) (le' : τ' ≤ 4 * S.top) (h : I.IntSize c b) :
    ∀ y ∈ φ.N (S.flags.β τ'), times φ c y ∈ φ.N (S.flags.β (τ + b)) → y ∈ φ.N (S.flags.β τ) := by
  simpa only [← Nat.cast_add] using
    S.cancel_β φ h τ.cast_nonneg τ'.cast_nonneg (by norm_cast; omega) (by norm_cast; omega)

end ShtukaTheory.Positive.Setting
