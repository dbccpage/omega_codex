import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Subgroup
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal PowerSeries

variable {F F' E D D' : Type} [VField F] [VField F'] [VField E]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {φ : 𝒪 F →ᵣ 𝒪 F'} {π : ScaledHom D' D} {e' : Const F' →ᵣ 𝒪 E}

theorem Scaling.IsQuot.nearQuot (h : S'.IsQuot S φ π) : S'.NearQuot S φ π :=
  ⟨h.toAbove, fun _ _ m _ f => let ⟨b, e⟩ := h.fixed f; e ▸ m b⟩

namespace Change

variable (S' π) in
def fixedField : ConstSubfield F' := ⨅ (σ) (_ : π σ = 1), .equalizer (S' σ) (.id F') fun _ => S'.const σ

theorem mem_fixedField {a : F'} : a ∈ fixedField S' π ↔ ∀ σ, π σ = 1 → S' σ a = a := by simp only [fixedField, ConstSubfield.mem_iInf]; rfl

theorem apply_eq {a : F'} (m : a ∈ fixedField S' π) {σ τ : D'} (h : π σ = π τ) : S' σ a = S' τ a := by
  conv_rhs => rw [← mem_fixedField.1 m (σ * τ⁻¹) (by simp [h]), ← S'.mul_apply, inv_mul_cancel_right]

theorem apply_mem {a : F'} (m : a ∈ fixedField S' π) (τ : D') : S' τ a ∈ fixedField S' π :=
  mem_fixedField.2 fun σ h => by rw [← S'.mul_apply]; exact apply_eq m (by simp [h])

theorem exists_basis [VComplete F] {T : SeriesSpace F} {K} (k : T.IsKernel K) : ∃ (m : ℕ) (p : Fin m → Const F) (b : Fin m → (Const F)⟦X⟧),
    Lies (range (T.frames 0)) (p, b) ∧ IsBasisMod PowerSeries.C K (fun i => 𝒪.ofConst F (p i)) fun i => (𝒪.ofConst F).series (b i) := by
  obtain ⟨g, m, p, b, l, i, -, d⟩ := k.exists_division
  have B := (d F _ (.id F) (by simp [Point.depth])).toIsBasisMod
  rw [Point.id_hom, NHom.series_id, i] at B
  exact ⟨m, p, b, (lies_prod.1 l).2, B⟩

variable [VComplete F'] (Δ' : Disc S')
include Δ'

theorem rem_fixed {P : Profile D} {κ : Type} [Fintype κ] {p : κ → Const F'} {b : κ → (Const F')⟦X⟧}
    (B : IsBasisMod PowerSeries.C (Δ'.K (P.comap π)) (fun i => 𝒪.ofConst F' (p i)) fun i => (𝒪.ofConst F').series (b i))
    {σ} (o : π σ = 1) {f} (h : (S'.int σ).series f = f) (j) : S'.int σ (B.rem f j) = B.rem f j := by
  have := B.rem_map B (S'.int σ).toRingHom (S'.int σ).series.toRingHom (by simp) (fun f h => by
    simpa [← Profile.comap_shift, o] using Δ'.shift_le σ _ (RIdeal.mem_push _ h)) (by simp) (fun _ => by ext; simp) f j
  rwa [NHom.coe_toRingHom, h, eq_comm] at this

variable (π) in
theorem exists_fixed_generator (P : Profile D) :
    ∃ f, img f = Δ'.K (P.comap π) ∧ ∀ m σ, π σ = 1 → S'.int σ (PowerSeries.coeff m f) = PowerSeries.coeff m f := by
  have k := Δ'.isKernel (P.comap π)
  obtain ⟨m, p, b, -, B⟩ := exists_basis k
  exact (k.exists_generator (L := fixedField S' π) ((k.definedOver_iff_basis B).2 fun u =>
    ⟨_, fun j => mem_fixedField.2 fun σ o => congrArg 𝒪.val (rem_fixed Δ' B o (by ext; simp) j), B.sub_rem _⟩)).imp
    fun f h => ⟨h.1, fun m σ o => 𝒪.ext (mem_fixedField.1 (h.2 m) σ o)⟩

theorem exists_move {x y : Point e'} (d' : x.depth ≠ 0) (d : y.depth ≠ 0) (k : ∀ a, (∀ σ, π σ = 1 → S'.int σ a = a) → x a = y a) :
    ∃ σ, π σ = 1 ∧ x = S'.move σ y := by
  wlog c : VComplete E generalizing E
  · obtain ⟨σ, o, h⟩ := this (x := x.map (Completed.of E).int) (y := y.map (Completed.of E).int) (by simpa [Point.depth, NHom.depth_comp] using d')
      (by simpa [Point.depth, NHom.depth_comp] using d) (fun a h => by simp [k a h]) inferInstance
    exact ⟨σ, o, Point.ext fun a => (Completed.of E).isometry_int.injective congr($h a)⟩
  suffices (1 : D) ∈ π '' {σ | x = S'.move σ y} from this.imp fun _ => And.symm
  rw [← (π.isProperMap.isClosedMap _ (isClosed_poles Δ'.residue x y)).closure_eq, mem_closure_iff_nhds]
  intro U u
  obtain ⟨V, v, s⟩ := exists_nhds_one_split u
  obtain ⟨P, p, l⟩ := ((Profile.frequently_thin_pos 1).and_eventually (Profile.thin_subset (inter_mem v (inv_mem_nhds_one D v)))).exists
  obtain ⟨f, i, h⟩ := exists_fixed_generator π Δ' P
  have e : Δ'.ker (P.comap π) x = Δ'.ker (P.comap π) y := by
    simp only [PreDisc.ker, ← i, RIdeal.push_img]; congr 1; ext1 m; simpa using k _ (h m)
  have n : 0 < (P.comap π).mass := Profile.mass_pos.2 (Profile.ne_zero_iff.2 ⟨1, by simpa⟩)
  have t : Δ'.G ((P.comap π).adj.conv (P.comap π)) x y = ∞ := by
    rw [← Δ'.len_crossing d' d, e, sup_idem]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => le_trans ?_ (SLen.anti_right (le_sup_left (b := deep (r / (P.comap π).mass))))
    have := Δ'.len_ker (s := r / (P.comap π).mass) d (P.comap π).zero_le
    rw [Δ'.ker_zero] at this
    simp [this, ← ENNReal.ofReal_mul' n.le, div_mul_cancel₀ _ n.ne']
  by_contra o
  refine (Δ'.G_lt_top fun σ m p => o ⟨_, ?_, σ, p, rfl⟩).ne t
  rw [Profile.tsupport_conv, Profile.tsupport_adj] at m
  obtain ⟨σ, a, τ, b, rfl⟩ := m
  simpa using s _ (l (Profile.tsupport_comap π a)).2 _ (l (Profile.tsupport_comap π b)).1

theorem faithful {τ : D'} (h : ∀ a ∈ fixedField S' π, S' τ a = a) : π τ = 1 := by
  obtain ⟨σ, o, e⟩ := exists_move (π := π) Δ' (x := S'.move τ (.id F')) (y := .id F') (by simp [Point.depth]) (by simp [Point.depth])
    fun a f => 𝒪.ext (h a (mem_fixedField.2 fun σ o => congrArg 𝒪.val (f σ o)))
  rwa [S'.move_injective (by simp [Point.depth]) e]

theorem small : (fixedField S' π).Small := by
  obtain ⟨τ, t⟩ := Scaled.exists_pos (D := D')
  obtain ⟨a, m, n⟩ : ∃ a ∈ fixedField S' π, rks 0 a < ‖a‖ ∨ v a < 0 := by
    by_contra! h
    suffices π τ = 1 from t.ne' (by rw [← π.pos_map, this, pos_one])
    refine faithful Δ' fun a m => ?_
    obtain ⟨c, k, r⟩ := Δ'.residue (.mk a (h a m).2)
    obtain rfl : a = c := sub_eq_zero.1 (norm_le_zero_iff.1 ((h _ (sub_mem m (ConstSubfield.const_mem _ k))).1.trans r.le))
    exact S'.const _ k
  obtain ⟨a, rfl⟩ := ConstSubfield.exists_incl _ m
  obtain ⟨b, s, s', p, w⟩ := ValuedSub.exists_within (fixedField S' π).incl (fun c h => v_const_nonneg (by simpa)) (a := a) n
  refine ⟨fun ε e => ?_⟩
  obtain ⟨σ, l⟩ := exists_lt_pos (D := D') (s' / ε)
  refine ⟨_, apply_mem (ConstSubfield.incl_mem _ b) σ⁻¹, _, _, mul_pos (expPosition_pos _) p, ?_, S'.within_apply w⟩
  rw [discExp_inv, inv_mul_lt_iff₀ (expPosition_pos σ), ← div_lt_iff₀ e]
  exact l.trans (by unfold expo; linarith [Real.add_one_le_exp (pos σ)])

end Change

open Change

namespace Disc

variable [VComplete F] [VComplete F']

theorem exists_quot (Δ' : Disc S') (h : Surjective π) : ∃ (F : Type) (_ : VField F) (_ : VComplete F) (S : Scaling F D) (ψ : F →ᵥ F'),
    S'.IsQuot S ψ.int π ∧ ∀ a, ψ a ∈ consts F' ↔ a ∈ consts F := by
  let K := fixedField S' π
  have : K.Small := small Δ'
  have i : Injective K.incl := K.incl.isometry.injective
  obtain ⟨A, e⟩ : ∃ A : D → K.Field →ₒ K.Field, ∀ σ a, K.incl (A (π σ) a) = S' σ (K.incl a) :=
    ⟨fun σ => (K.lift ((S' (surjInv h σ)).comp K.incl).toNHom fun a => apply_mem (K.incl_mem a) _).toOpHom,
      fun σ a => apply_eq (K.incl_mem a) (surjInv_eq h _)⟩
  refine ⟨K.Field, inferInstance, ⟨fun a t => ?_⟩, ⟨A, fun a => i (by simpa using e 1 a), h.forall₂.2 fun σ τ a => i (by simp only [← map_mul, e, S'.mul_apply]),
    h.forall.2 fun σ c k => i (by rw [e, S'.const _ (by simpa)]), h.forall.2 fun σ a => by rw [← K.v_incl, e, S'.v_apply]; simp,
    fun a => h.forall.2 fun σ => K.vIncl.tendstoM_map.1 fun s => ?_, h.forall.2 fun σ k => faithful Δ' fun a m => ?_⟩, K.vIncl,
    ⟨⟨by simp, by simp, by simp, h, fun σ a => 𝒪.ext (e σ a).symm⟩, fun {a} f => ?_⟩, fun _ => K.incl_mem_consts⟩
  · obtain ⟨b, l⟩ := VComplete.out (fun n => K.vIncl (a n)) (by simpa using t.map K.vIncl)
    obtain ⟨b, rfl⟩ := K.exists_incl (a := b) <| mem_fixedField.2 fun σ o => TendstoM.unique (fun s => (l (s / expo σ)).congr fun n => by
      simp only [← S'.rks_apply, map_sub, K.vIncl_apply, mem_fixedField.1 (K.incl_mem _) σ o]) l
    exact ⟨b, K.vIncl.tendstoM_map.1 l⟩
  · rw [← (π.isOpenQuotientMap h).map_nhds_eq]
    simpa [comp_def, e] using S'.continuous (K.incl a) σ s
  · obtain ⟨a, rfl⟩ := K.exists_incl m
    rw [← e, k]
  · obtain ⟨b, e⟩ := K.exists_incl (mem_fixedField.2 fun σ o => congrArg 𝒪.val (f σ o))
    exact ⟨.mk b (by rw [← K.v_incl, e]; simp), 𝒪.ext e⟩

set_option linter.unusedSectionVars false in
theorem exists_move (Δ' : Disc S') (h : S'.NearQuot S φ π) {x y : Point e'} (d : y.depth ≠ 0) (k : ∀ a, x (φ a) = y (φ a)) :
    ∃ σ, π σ = 1 ∧ x = S'.move σ y := by
  have e : x.depth = y.depth := (ENNReal.mul_left_inj h.depth_ne_zero h.depth_ne_top).1 <| by
    rw [← NHom.depth_comp _ _ (.inl h.depth_ne_top), ← NHom.depth_comp _ _ (.inl h.depth_ne_top)]; congr 1; exact NHom.ext k
  by_cases t : y.depth = ∞
  · exact ⟨1, by simp, by rw [Δ'.residue.depth_eq_top_iff.1 t, Δ'.residue.depth_eq_top_iff.1 (e.trans t), S'.move_one]⟩
  obtain ⟨X, a, b⟩ := x.hom.exists_opHom (e.trans_ne t)
  obtain ⟨Y, a', b'⟩ := y.hom.exists_opHom t
  have p := ENNReal.toReal_pos d t
  replace b := b _ p (by rwa [ENNReal.ofReal_toReal t])
  replace b' := b' _ p (by rw [ENNReal.ofReal_toReal t])
  refine Change.exists_move Δ' (e.trans_ne d) d fun u f => 𝒪.ext ?_
  rw [← a, ← a']
  have c (c) (m : c ∈ consts F') : X c = Y c := (a (𝒪.ofConst F' (.mk c m))).trans (.trans (by simp) (a' (𝒪.ofConst F' (.mk c m))).symm)
  refine h.dense (.equalizer X Y c)
    (by simp [a, a', k]) (fun w w' m l => TendstoM.unique (f := fun n => Y (w n)) (l := atTop) (fun s => ?_) fun s => ?_) f
  · simpa only [← ConstSubfield.mem_equalizer.1 (m _), OpHom.coe_toRingHom, ← map_sub, (b _).2] using l _
  · simpa only [OpHom.coe_toRingHom, ← map_sub, (b' _).2] using l _

end Disc
end QuaternionForms
