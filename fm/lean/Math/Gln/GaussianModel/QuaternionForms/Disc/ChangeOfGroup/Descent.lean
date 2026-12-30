import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.FixedField
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SubstitutionCalculus02
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.LatticeMeasure
import Gln.GaussianModel.QuaternionForms.Length.Matrix.Theorems

noncomputable section
namespace QuaternionForms.Change
open GaussianFoundations.Laurent Set Function Filter Matrix
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {F F' D D' A B Z k k' κ : Type} [VField F] [VField F'] [OpField k] [OpField k'] [Fintype κ]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {φ : 𝒪 F →ᵣ 𝒪 F'} {π : ScaledHom D' D}

theorem exists_factor [NRing A] [NRing B] [NRing Z] {φ : A →ᵣ B} (i : Injective φ) (ψ : Z →ᵣ B) (h : ∀ c, ∃ a, φ a = ψ c) :
    ∃ χ : Z →ᵣ A, ∀ c, φ (χ c) = ψ c := by
  choose f e using h
  refine ⟨⟨⟨⟨⟨f, i ?_⟩, fun _ _ => i ?_⟩, i ?_, fun _ _ => i ?_⟩, fun _ _ => i ?_⟩, e⟩ <;> simp [e]

theorem ofConst_injective : Injective (𝒪.ofConst F) := fun _ _ h => Const.ext (congrArg 𝒪.val h)

section
variable [NRing A] (h : S'.Above S φ π) {c : Const F' →ᵣ A} {ι : Type}

def forth : Const F →ᵣ Const F' := (exists_factor ofConst_injective (φ.comp (𝒪.ofConst F)) fun a => ⟨.mk _ (h.const a), rfl⟩).choose

theorem map_const (a) : φ (𝒪.ofConst F a) = 𝒪.ofConst F' (forth h a) :=
  ((exists_factor ofConst_injective (φ.comp (𝒪.ofConst F)) fun a => ⟨.mk _ (h.const a), rfl⟩).choose_spec a).symm

@[simps] def down (x : Point c) : Point (c.comp (forth h)) := ⟨x.hom.comp φ, by simp [map_const h]⟩

def up : ConfigurationRing F ι →ᵣ ConfigurationRing F' ι := ConfigurationRing.lift fun i => down h (ConfigurationRing.var F' i)

@[simp] theorem up_var (i : ι) (a) : up h (ConfigurationRing.var F i a) = ConfigurationRing.var F' i (φ a) := by simp [up]
@[simp] theorem up_base (a) : up h (ConfigurationRing.base F ι a) = ConfigurationRing.base F' ι (forth h a) := by simp [up]

end

theorem exists_back (h : S'.IsQuot S φ π) (r : ConstResidue F) : ∃ j : Const F' →ᵣ Const F, ∀ a, φ (𝒪.ofConst F (j a)) = 𝒪.ofConst F' a := by
  refine exists_factor (φ := φ.comp (𝒪.ofConst F)) ((φ.depth_ne_top_iff.1 h.depth_ne_top).comp ofConst_injective) _ fun c => ?_
  obtain ⟨a, e⟩ := h.fixed (a := 𝒪.ofConst F' c) (by simp)
  refine ⟨r.red a, e ▸ (sub_eq_zero.1 (𝒪.ext (norm_eq_zero.1 ?_))).symm⟩
  have := (φ.rks_zero_depth h.depth_ne_zero (a - 𝒪.ofConst F (r.red a))).trans (r.red_eq_iff.1 rfl)
  rwa [map_sub, 𝒪.coe_sub, rks_const (sub_mem (by simp [e]) (h.const _)) le_rfl] at this

theorem rk_series (j : k →ᵣ k') {f : k⟦X⟧} {m} (d : f ∣ X ^ m) : SRk ⊤ (img (j.series f)) = SRk ⊤ (img f) := by
  obtain ⟨e, -, -, h⟩ := exists_division d apart_unit
  rw [Green.rk_basis h.toIsBasisMod]
  exact (Green.rk_basis (h.map_of_dvd j.toRingHom d).toIsBasisMod).trans (by simp [j.rank_map])

theorem act_dvd (T : SeriesSpace F) {a : 𝒪 F} {r s} (h : a ⫫ T.frame) (w : Within r s (a : F)) : ∀ᶠ n in atTop, T.act a ∣ X ^ n := by
  obtain ⟨M, p, k⟩ := T.exists_cofinal
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_div_const p).eventually_ge_atTop (s + 1)] with n l
  exact (k a n h).2 ⟨w.unit, a.v_nonneg, le_trans (EReal.coe_le_coe (by linarith)) w.inv⟩

theorem dvd_act (T : SeriesSpace F) {a : 𝒪 F} {s : ℝ} (h : a ⫫ T.frame) (p : 0 < s) (w : s ≤ v (a : F)) : ∀ᶠ n in atTop, X ∣ T.act a ^ n := by
  obtain ⟨M, -, k⟩ := T.exists_cofinal
  have u (n : ℕ) : (n * s : ℝ) ≤ v ((a : F) ^ n) := by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact le_v_mul i w
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop M] with n l
  rw [← T.act.coe_toRingHom, ← map_pow, ← pow_one X]
  exact (k (a ^ n) 1 (by apart)).1 ((EReal.coe_le_coe (by simpa)).trans (u n))

section
variable [Ring B] [Ring Z] {c : B →+* Z} {I : RIdeal Z} {e : κ → B} {b : κ → Z} {a : Z}

theorem along_eq [DecidableEq κ] (h : IsBasisMod c I e b) (G : Gauge Bᵐᵒᵖ) (s : a ∈ RIdeal.stab I) :
    G.along c ⊤ (I ⊔ img a) = G ⊤ (Mx.img (diagonal (1 - e)) ⊔ Mx.img (h.matrix a)) := by
  let f : (κ → B) →ₛₗ[c.op] Z :=
    ⟨⟨fun r => ∑ j, b j * c (r j), by simp [mul_add, Finset.sum_add_distrib]⟩, fun _ _ => by simp [Finset.sum_mul, mul_assoc]⟩
  have k r : h.rem (f r) = e * r := funext (h.rem_eq (by simp [f]))
  have d r : diagonal (1 - e) *ᵥ r = r - e * r := by ext; simp [mulVec_diagonal, sub_mul]
  rw [Gauge.along, G.comap_apply f (X := ⊤) (by simp) fun y _ => ⟨h.rem y, trivial, Submodule.mem_sup_left (h.sub_rem y)⟩]
  congr 1
  refine le_antisymm (fun r m => ?_) (sup_le ?_ ?_)
  · obtain ⟨x, m⟩ := mem_img_sup.1 (sup_comm I _ ▸ Submodule.mem_comap.1 m)
    exact Submodule.mem_sup.2 ⟨_, Mx.mem_img.2 ⟨r, rfl⟩, _, Mx.mem_img.2 ⟨h.rem x, rfl⟩, by rw [← h.rem_stab s, ← h.rem_congr m, k, d, sub_add_cancel]⟩
  · rintro _ ⟨r, rfl⟩
    exact Submodule.mem_sup_left (S := I) (h.rem_eq_zero.1 (by rw [k, Mx.lin_apply, d]; ext; simp [mul_sub, ← mul_assoc, h.idem]))
  · rintro _ ⟨r, rfl⟩
    rw [Submodule.mem_comap, sup_comm, Mx.lin_apply, ← h.rem_mul_sum]
    exact mem_img_sup.2 ⟨f r, neg_sub (α := Z) .. ▸ neg_mem (h.sub_rem _)⟩

end

variable {ι : Type} {I : RIdeal (MvPowerSeries ι (𝒪 F))} {I' : RIdeal (MvPowerSeries ι (𝒪 F'))} {e : κ → 𝒪 F} {e' : κ → 𝒪 F'}
  {b : κ → MvPowerSeries ι (𝒪 F)} {b' : κ → MvPowerSeries ι (𝒪 F')} (ψ : F →ᵥ F')
  (h : IsBasisMod MvPowerSeries.C I e b) (h' : IsBasisMod MvPowerSeries.C I' e' b') (l : ∀ f ∈ I, ψ.int.series f ∈ I')
  (p : ∀ i, ψ.int (e i) = e' i) (q : ∀ i, ψ.int.series (b i) = b' i) {a : MvPowerSeries ι (𝒪 F)}
include h h' l p q

theorem mem_of_series (m : ψ.int.series a ∈ I') : a ∈ I :=
  h.rem_eq_zero.1 <| funext fun i => ψ.isometry_int.injective <|
    (h.rem_map h' ψ.int.toRingHom ψ.int.series.toRingHom (by simp) l p q a i).symm.trans (by simp [h'.rem_eq_zero.2 m])

theorem len_series (s : a ∈ RIdeal.stab I) (s' : ψ.int.series a ∈ RIdeal.stab I') : SLen ⊤ (I' ⊔ img (ψ.int.series a)) = SLen ⊤ (I ⊔ img a) := by
  classical
  rw [along_eq h _ s, along_eq h' _ s', ← Mx.Len_push_int ψ]
  simp only [Mx.push_top, Mx.push_sup, Mx.push_img]
  congr 3 <;> ext1 i j
  · simp [diagonal_apply, apply_ite ψ.int, p]
  · simpa [IsBasisMod.matrix_apply, q] using h.rem_map h' ψ.int.toRingHom ψ.int.series.toRingHom (by simp) l p q (a * b j) i

end QuaternionForms.Change
