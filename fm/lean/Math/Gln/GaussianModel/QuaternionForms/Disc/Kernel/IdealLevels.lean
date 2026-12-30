import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Theorems

noncomputable section
namespace QuaternionForms.DiscKernel
open GaussianFoundations.Laurent Set Function Filter Topology MulOpposite
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {E κ : Type} [VField E] [Fintype κ] {I I' J : RIdeal (𝒪 E)⟦X⟧} {e : κ → 𝒪 E} {b : κ → (𝒪 E)⟦X⟧} {s : ℝ}

def sec (b : κ → (𝒪 E)⟦X⟧) : (κ → 𝒪 E) →ₛₗ[(MvPowerSeries.C : 𝒪 E →+* (𝒪 E)⟦X⟧).op] (𝒪 E)⟦X⟧ where
  toFun r := ∑ i, b i * C (r i)
  map_add' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c r := show _ = _ * C c.unop by simp [Finset.sum_mul, mul_assoc]

theorem sec_apply (r) : sec b r = ∑ i, b i * C (r i) := rfl
theorem sec_smul (c : 𝒪 E) (r) : sec b (op c • r) = sec b r * C c := (sec b).map_smulₛₗ ..

section
variable (B : IsBasisMod C J e b)
include B

theorem along_eq (G : Gauge (𝒪 E)ᵐᵒᵖ) (h : J ≤ I) (k : J ≤ I') : G.along MvPowerSeries.C I I' = G (I.comap (sec b)) (I'.comap (sec b)) :=
  G.comap_apply (sec b) (fun _ m => Submodule.mem_sup_left m) fun f m =>
    ⟨B.rem f, by simpa [sec_apply] using I.sub_mem m (h (B.sub_rem f)), k (B.sub_rem f)⟩

theorem comap_eq_ker [DecidableEq κ] : J.comap (sec b) = Mx.ker (.diagonal e) := by
  ext r
  have := B.rem_eq (f := sec b r) (r := r) (by simp [sec_apply])
  simp [← B.rem_eq_zero, funext_iff, Matrix.mulVec_diagonal, this]

theorem saturated : Saturated (J.comap (sec b)) := by classical exact comap_eq_ker B ▸ Gauge.Closed.comap saturated_bot _

theorem rk_eq_sum : SRk ⊤ J = .ofReal (∑ i, ‖(e i : E)‖) := by
  classical
  rw [along_eq B _ le_top le_rfl, comap_eq_ker B, Submodule.comap_top, Mx.ker, ← Gauge.map_bot, Submodule.map_top, ← Mx.img]; simp

theorem rem_mem {f} (m : f ∈ I) : B.rem f ∈ (I ⊔ J).comap (sec b) := by
  simpa [sec_apply] using sub_mem (Submodule.mem_sup_left m) (Submodule.mem_sup_right (B.sub_rem f))

theorem rank_rem_le {f} (m : f ∈ I) (i) : .ofReal ‖(B.rem f i : E)‖ ≤ SRk I J := by
  classical
  rw [← Gauge.sup_self, along_eq B _ le_sup_right le_rfl, comap_eq_ker B, ← rkOf_int, ← Rk_img]
  refine (Rk.map_le (.proj i ∘ₗ Mx.lin (.diagonal e)) ..).trans' (Rk.mono ?_ ?_)
  · exact img_le.2 ⟨_, rem_mem B m, by simp [Matrix.mulVec_diagonal, B.idem_rem]⟩
  · exact Submodule.map_le_iff_le_comap.2 fun r h => congrFun (Mx.mem_ker.1 h) i

theorem comap_deep (s : ℝ) : (J ⊔ deep s).comap (sec b) = mulϖ s ⊤ ⊔ J.comap (sec b) := by
  have := (saturated B).isLat
  refine le_antisymm ?_ (sup_le (mulϖ_le_iff.2 fun r _ c l => Submodule.mem_sup_right ?_) (Submodule.comap_mono le_sup_left))
  swap; · rw [sec_smul]; exact fun m => by rw [PowerSeries.C, MvPowerSeries.coeff_mul_C]; exact l.trans (v_le_mul_left (𝒪.v_nonneg _) _)
  rw [← iInf_level_lt]
  refine le_iInf₂ fun t l r m => ?_
  obtain p | p := le_total t 0; · simp [mulϖ_of_nonpos p]
  obtain ⟨w, h⟩ := Levels.exists_near E p l
  obtain ⟨j, k, f, d, q⟩ := Submodule.mem_sup.1 m
  choose g _ hg using fun n => Levels.exists_quotient h (d n) le_rfl
  obtain ⟨g, rfl⟩ : ∃ g, g * C w = f := ⟨g, MvPowerSeries.ext fun n => (MvPowerSeries.coeff_mul_C ..).trans (hg n)⟩
  refine Submodule.mem_sup.2 ⟨op w • B.rem g, smul_mem_mulϖ h.le trivial, _, ?_, add_sub_cancel _ r⟩
  rw [Submodule.mem_comap, map_sub, sec_smul, ← q, add_sub_assoc, ← sub_mul]
  exact add_mem k (RIdeal.mul_mem (B.sub_rem g) _)

end

def Lat (J : RIdeal (𝒪 E)⟦X⟧) : Prop := ∃ (m : ℕ) (e : Fin m → 𝒪 E) (b : Fin m → (𝒪 E)⟦X⟧), IsBasisMod C J e b

namespace Lat

variable (h : Lat J)
include h

theorem rk_ne_top (I) : SRk I J ≠ ∞ := let ⟨_, _, _, B⟩ := h; SRk.ne_top_of_le (X' := ⊤) (by simp [rk_eq_sum B]) le_top le_rfl

omit h in
theorem closed_of {G : Gauge (𝒪 E)ᵐᵒᵖ} (B : IsBasisMod C J e b) (l : J ≤ I) (c : G.Closed (I.comap (sec b))) : (G.along MvPowerSeries.C).Closed I := by
  intro Y z f m
  rw [← Gauge.sup_self, along_eq B _ (le_sup_of_le_right l) l] at z
  have := c z (x := B.rem f) (by simpa [sec_apply] using sub_mem (Submodule.mem_sup_left m) (Submodule.mem_sup_right (l (B.sub_rem f))))
  simpa [sec_apply] using I.add_mem (l (B.sub_rem f)) this

theorem closed : SRk.Closed J := let ⟨_, _, _, B⟩ := h; closed_of B le_rfl (saturated B)

theorem closed_deep (s : ℝ) : SLen.Closed (J ⊔ deep s) :=
  let ⟨_, _, _, B⟩ := h; have := (saturated B).isLat; closed_of B le_sup_left (comap_deep B s ▸ closed_level s)

theorem len_top (s : ℝ) : SLen ⊤ (J ⊔ deep s) = .ofReal s * SRk ⊤ J := by
  obtain ⟨_, _, _, B⟩ := h
  have := (saturated B).isLat
  rw [along_eq B _ le_top le_sup_left, along_eq B _ le_top le_rfl, comap_deep B, Submodule.comap_top, Len_top_level]

theorem le_of_deep (k : ∀ s, I ≤ J ⊔ deep s) : I ≤ J := by
  obtain ⟨_, _, b, B⟩ := id h
  have := (saturated B).isLat
  apply h.closed
  rw [← Gauge.sup_self, along_eq B _ le_sup_right le_rfl]
  refine Gauge.eq_zero _ (le_trans (le_iInf fun s => ?_) iInf_level.le)
  exact comap_deep B s ▸ Submodule.comap_mono (sup_le (k s) le_sup_left)

end Lat

def scale {Λ : Type} [Ring Λ] (G : Gauge Λ) (p : 0 < s) : Gauge Λ where
  of X Y := .ofReal s * G X Y
  map_left _ _ _ := by rw [G.map_left]
  sup_left _ _ _ := by rw [G.sup_left, mul_add]
  eq_zero h := by rw [G.eq_zero h, mul_zero]
  le_of_fg h := by
    simp only [ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top] at h ⊢
    exact G.le_of_fg h

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (S : Scaling E D) (σ : D)

@[simp] theorem int_inv (a : 𝒪 E) : S.int σ⁻¹ (S.int σ a) = a := by ext; simp
@[simp] theorem int_inv' (a : 𝒪 E) : S.int σ (S.int σ⁻¹ a) = a := by ext; simp
@[simp] theorem comp_inv : (S.int σ⁻¹).comp (S.int σ) = .id _ := by ext; simp
@[simp] theorem comp_inv' : (S.int σ).comp (S.int σ⁻¹) = .id _ := by ext; simp

theorem push_int (I : RIdeal (𝒪 E)⟦X⟧) : I.push (S.int σ).series = I.pull (S.int σ⁻¹).series :=
  le_antisymm ((RIdeal.push_le _).2 (by simp)) fun f m => by simpa using RIdeal.mem_push (S.int σ).series ((RIdeal.mem_pull _).1 m)

theorem push_deep (s : ℝ) : RIdeal.push (S.int σ).series (deep s : RIdeal (𝒪 E)⟦X⟧) = deep (expo σ * s) := by
  have (σ : D) (s : ℝ) (f : (𝒪 E)⟦X⟧) (h : f ∈ deep s) : (S.int σ).series f ∈ deep (expo σ * s) := fun m => by
    simpa [S.v_apply] using mul_le_mul_of_nonneg_left (h m) (a := (expo σ : EReal)) (by simp)
  refine le_antisymm ((RIdeal.push_le _).2 (this σ s)) fun f m => ?_
  simpa [push_int] using this σ⁻¹ _ f m

theorem len_push (h : ∀ a, len (S σ a) = .ofReal (expo σ) * len a) (I : RIdeal (𝒪 E)⟦X⟧) :
    SLen ⊤ (I.push (S.int σ).series) = .ofReal (expo σ) * SLen ⊤ I := by
  have k (I : RIdeal (𝒪 E)) : Len.along (S.int σ⁻¹).toRingHom ⊤ I = .ofReal (expo σ) * Len ⊤ I := by
    refine (Gauge.along_eq_pull _ le_top fun a _ => ⟨S.int σ a, by simp⟩).trans ((Len_top _).trans ?_)
    simp only [Len_top, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (expPosition_pos σ)).ne' ENNReal.ofReal_ne_top]
    rw [← (RightInverse.surjective (int_inv' S σ)).iInf_comp]; simp [h]
  have k : Len.along (S.int σ⁻¹).toRingHom = scale Len (expPosition_pos σ) := Gauge.ext_cyclic fun I => by
    simp only [← Gauge.comap_eq _ (f := (opLinearEquiv (𝒪 E)ᵐᵒᵖ (M := 𝒪 E)).toLinearMap) op_surjective]
    exact k _
  have c : (S.int σ⁻¹).series.toRingHom.comp (MvPowerSeries.C (σ := Unit)) = MvPowerSeries.C.comp (S.int σ⁻¹).toRingHom := RingHom.ext (by simp)
  refine push_int S σ I ▸ (SLen.along_eq_pull (φ := (S.int σ⁻¹).series.toRingHom) le_top fun a _ => ⟨(S.int σ).series a, by simp⟩).symm.trans ?_
  change Len.along ((S.int σ⁻¹).series.toRingHom.comp (MvPowerSeries.C (σ := Unit))) ⊤ I = (scale Len (expPosition_pos σ)).along MvPowerSeries.C ⊤ I
  rw [c, ← k]; rfl

end QuaternionForms.DiscKernel
