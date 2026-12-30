import Gln.GaussianModel.SteinbergRankThree.Separation.Tubes.RealGroupScalars
import Gln.GaussianModel.SteinbergRankThree.Separation.Tubes.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.RegularValues
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.PairAction
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Twist
import Gln.GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace SteinbergRankThree.Separation.Tubes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable [Datum] {Z : Flow} (W : Weil Z)

def centre : Subgroup W.pairs := central.range.comap ((MonoidHom.snd _ _).comp W.pairs.subtype)

def translation : Gt →* W.pairs := ((MonoidHom.inr _ _).comp Gt.subtype).codRestrict _ fun g => Weil.one_mem_pairs.2 g.2

def scalar : Eˣ →* Gt := toGt.comp (Units.map (algebraMap E D).toMonoidHom)

theorem val_scalar (a) : (scalar a).1 = central (Units.map (algebraMap E Scal).toMonoidHom a) := Units.ext (by simp [scalar])

theorem commute_central (z) (h : Addrˣ) : Commute (central z) h := Units.ext (Algebra.commutes _ _)

theorem exists_centre {s : ℝ} (p : 0 < s) : ∃ φ : centre W, Z.exp φ.1.1.1 = s := by
  obtain ⟨c, e⟩ := Forms.exists_central p
  obtain ⟨z, m, f⟩ := Weil.exists_pair (W := W) (central c)
  exact ⟨⟨⟨_, m⟩, c, rfl⟩, (eq_inv_of_mul_eq_one_left f).trans (inv_eq_of_mul_eq_one_right e)⟩

variable {W}

theorem commute_translation (φ : centre W) (g) : Commute φ.1 (translation W g) := by
  obtain ⟨z, e : _ = φ.1.1.2⟩ := φ.2
  exact Subtype.ext (Prod.ext (Commute.one_right _) (show Commute φ.1.1.2 g.1 from e ▸ commute_central z _))

theorem exists_compact_centre {τ : centre W} (p : 0 < Z.pos τ.1.1.1) : ∃ C : Set (centre W), IsCompact C ∧ ∀ φ : centre W, 0 ≤ Z.pos φ.1.1.1 →
    ∃ κ ∈ C, ∃ a, translation W (scalar a) * φ = (κ * τ ^ ⌊Z.pos φ.1.1.1 / Z.pos τ.1.1.1⌋₊ : centre W) := by
  obtain ⟨C, c, h⟩ := exists_compact_scal
  have k := (Weil.isClosed_pairs (W := W)).isClosedEmbedding_subtypeVal.isCompact_preimage
    ((Z.isCompact_setOf_pos_mem_Icc 0 (Z.pos τ.1.1.1)).prod (c.image continuous_central))
  refine ⟨_, IsInducing.subtypeVal.isCompact_preimage' k fun φ ⟨_, z, _, e⟩ => ⟨⟨φ, z, e⟩, rfl⟩, fun φ l => ?_⟩
  have lo := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg l p.le))
  have hi := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (Z.pos φ.1.1.1 / Z.pos τ.1.1.1))
  generalize ⌊Z.pos φ.1.1.1 / Z.pos τ.1.1.1⌋₊ = n at *
  obtain ⟨χ, rfl⟩ := mul_right_surjective (τ ^ n) φ
  obtain ⟨z, e : _ = χ.1.1.2⟩ := χ.2
  obtain ⟨a, m⟩ := h z
  have e : central (Units.map (algebraMap E Scal).toMonoidHom a * z) = (scalar a).1 * χ.1.1.2 := by rw [map_mul, e, val_scalar]
  have f : Z.pos (χ * τ ^ n).1.1.1 = Z.pos (1 * χ.1.1.1) + n * Z.pos τ.1.1.1 := by simp [Z.pos_mul]
  exact ⟨⟨translation W (scalar a) * χ, _, e⟩, ⟨show 0 ≤ Z.pos (1 * χ.1.1.1) ∧ Z.pos (1 * χ.1.1.1) ≤ _ from ⟨by linarith, by linarith⟩, _, m, e⟩,
    a, (mul_assoc ..).symm⟩

theorem scalar_smul (a) (y : CMPoint) : scalar a • y = y := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  have c : scalar a * g = g * scalar a := Subtype.ext (show Commute (scalar a).1 g.1 from val_scalar a ▸ commute_central ..)
  rw [smul_smul, c, mul_smul, Special.smul_point_eq_iff (g := scalar a) |>.2 ⟨Units.map (algebraMap E D).toMonoidHom a, x.pt.field.algebraMap_mem a.1, rfl⟩]

theorem scaling_app (φ : centre W) (ψ : Profile 𝔾) : (scaling φ.1.1).app ψ = Z.exp φ.1.1.1 • ψ := by
  obtain ⟨z, e : _ = φ.1.1.2⟩ := φ.2
  ext u
  have : (scaling φ.1.1).aut.symm u = u := Subtype.ext (show φ.1.1.2⁻¹⁻¹ * u.1 * φ.1.1.2⁻¹⁻¹⁻¹ = _ by
    rw [inv_inv, ← e, (commute_central z u.1).mul_inv_cancel])
  rw [Scaling.app_apply, this]; simp [(Z.exp_pos _).le]

variable {K : Lin} [Tensor K] [Complete K] {σ : Action Z K} (𝓜 : Model W σ) {T : Frame 𝓜.Fn 𝔾 𝓜.P}

theorem act_translation (g : 𝔾) (X : 𝓜.Fn.Sub Unit) : 𝓜.act (translation W g) X = 𝓜.v.act g X := 𝓜.act_translate rfl X

theorem act_scalar (m : T ∈ 𝓜.v.frames) (ψ a) : 𝓜.act (translation W (scalar a)) (T.K 𝓜.v.pt ψ) = T.K 𝓜.v.pt ψ := by
  have t := 𝓜.v.tendsto_dist (𝓜.v.values_act (𝓜.v.values_K m ψ) (scalar a)) (𝓜.v.values_K m ψ)
  rw [act_translation, ← dist_eq_zero]
  refine tendsto_nhds_unique_of_frequently_eq t tendsto_const_nhds ((𝓜.dense (Classical.arbitrary Special).point).mono ?_)
  rintro _ ⟨g, rfl⟩
  rw [← map_smul, ← map_smul, scalar_smul, dist_self]

theorem act_centre (m : T ∈ 𝓜.v.frames) (φ : centre W) (g : 𝔾) (ψ) :
    𝓜.act φ (T.K (g • 𝓜.v.pt) ψ) = ((𝓜.sym φ).frame T).K (g • 𝓜.v.pt) (Z.exp φ.1.1.1 • ψ) := by
  rw [T.K_smul, 𝓜.act_K _ (𝓜.frames_eq ▸ m), scaling_app, Frame.K_smul]
  congr 1; ext; simp [Divisor.about_group_apply (G := 𝔾)]

theorem unit_frame (m : T ∈ 𝓜.v.frames) (φ : W.pairs) : ((𝓜.sym φ).frame T).unit * Z.exp φ.1.1 ^ 2 = T.unit := by
  have := congrArg rk ((𝓜.sym φ).map_space m)
  rw [𝓜.sym_emb φ (𝓜.v.const_space m), (𝓜.act φ).rk_eq, Frame.rk_space, Frame.rk_space, (𝓜.sym φ).width_eq m, mul_pow, ← mul_assoc] at this
  exact (mul_right_cancel₀ (pow_pos T.width_pos 2).ne' this).symm

theorem const_act (φ) {X : 𝓜.Fn.Sub Unit} : 𝓜.v.const X → 𝓜.v.const (𝓜.act φ X) := by
  rw [𝓜.const_eq, SitedFieldEmbedding.range_apply]
  rintro ⟨Y, rfl⟩
  simp [𝓜.act_const]

theorem mapsTo_slim_centre (φ : centre W) (V C) : Set.MapsTo (fun X => 𝓜.act φ X) (𝓜.v.slim V C) (𝓜.v.slim V C) := by
  rintro _ ⟨T, m, g, ψ, s, w, rfl⟩
  refine ⟨_, (𝓜.sym φ).mem m, g, _, (Divisor.tsupport_smul_subset ..).trans s, ?_, (act_centre 𝓜 m ..).symm⟩
  rw [(𝓜.sym φ).width_eq m, Divisor.peak_smul, max_eq_left (Z.exp_pos _).le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left w (Z.exp_pos _).le

theorem mapsTo_slim_translation (u V C) : Set.MapsTo (fun X => 𝓜.act (translation W u) X) (𝓜.v.slim V C) (𝓜.v.slim V C) := by
  rintro _ ⟨T, m, g, ψ, s, w, rfl⟩
  exact ⟨T, m, _, ψ, s, w, ((act_translation 𝓜 u _).trans (Surface.Var.act_K_smul _ g m ψ)).symm⟩

end SteinbergRankThree.Separation.Tubes
