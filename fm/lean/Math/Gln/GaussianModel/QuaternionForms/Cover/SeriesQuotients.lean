import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Theorems
import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.Length.Matrix.Theorems

noncomputable section
namespace QuaternionForms.Covering
open GaussianFoundations.Laurent Set Function Filter Topology Matrix
open PowerSeries (X C coeff)
open scoped PowerSeries

section
variable {B Z κ : Type} [Ring B] [Ring Z] [Fintype κ] [DecidableEq κ] {φ : B →+* Z} {I : RIdeal Z} {e : κ → B} {ι : κ → Z} {a : Z}

theorem along_eq (h : IsBasisMod φ I e ι) (G : Gauge Bᵐᵒᵖ) (s : a ∈ RIdeal.stab I) :
    G.along φ ⊤ (I ⊔ img a) = G ⊤ (Mx.img (diagonal (1 - e)) ⊔ Mx.img (h.matrix a)) := by
  let f : (κ → B) →ₛₗ[φ.op] Z := ⟨⟨fun r => ∑ j, ι j * φ (r j), by simp [mul_add, Finset.sum_add_distrib]⟩, fun _ _ => by simp [Finset.sum_mul, mul_assoc]⟩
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
    rw [Submodule.mem_comap, sup_comm]
    refine mem_img_sup.2 ⟨f r, h.rem_eq_zero.1 ?_⟩
    rw [map_sub, k, sub_eq_zero]
    ext i
    simp [f, mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, h.rem_mul, h.matrix_apply, h.idem_rem]

theorem inv_mem_stab [IsStablyFiniteRing B] (h : IsBasisMod φ I e ι) {u : Zˣ} (s : ↑u ∈ RIdeal.stab I) : ↑u⁻¹ ∈ RIdeal.stab I := fun f m => by
  have l a : diagonal e * h.matrix a = h.matrix a := by rw [← h.matrix_one, ← h.matrix_mul (one_mem _), one_mul]
  have r : h.matrix u * diagonal e = h.matrix u := by rw [← h.matrix_one, ← h.matrix_mul s, mul_one]
  have i := h.matrix_one ▸ l 1
  have : (h.matrix u + (1 - diagonal e)) * (h.matrix ↑u⁻¹ + (1 - diagonal e)) = 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, ← h.matrix_mul s, l, r, i]; simp [h.matrix_one]
  have z : (h.matrix u + (1 - diagonal e)) *ᵥ h.rem (↑u⁻¹ * f) = 0 := by
    rw [add_mulVec, sub_mulVec, ← h.matrix_one, ← h.rem_stab s, ← h.rem_stab (one_mem _)]; simpa using h.rem_eq_zero.2 m
  rw [← h.rem_eq_zero, ← one_mulVec (h.rem _), ← mul_eq_one_comm.1 this, ← mulVec_mulVec, z, mulVec_zero]

end

instance stablyFinite {E : Type} [VField E] : IsStablyFiniteRing (𝒪 E) := ⟨fun _ => ⟨Mx.mul_eq_one_comm⟩⟩

section
variable {A B : Type} [Ring A] [Ring B]

def limSeries (π : (ℕ → A) →+* B) : (ℕ → A⟦X⟧) →+* B⟦X⟧ where
  toFun f := .mk fun i => π fun n => coeff i (f n)
  map_zero' := by ext; simp only [PowerSeries.coeff_mk]; exact map_zero π
  map_one' := by ext i; by_cases h : i = 0 <;> simp only [PowerSeries.coeff_mk, Pi.one_apply, PowerSeries.coeff_one, h]; exacts [map_one π, map_zero π]
  map_add' _ _ := by ext; simp only [PowerSeries.coeff_mk, Pi.add_apply, map_add]; exact map_add π _ _
  map_mul' _ _ := by ext; simp only [PowerSeries.coeff_mk, Pi.mul_apply, PowerSeries.coeff_mul, ← map_mul π, ← map_sum π]; congr 1; ext; simp

@[simp] theorem coeff_limSeries (π : (ℕ → A) →+* B) (f i) : coeff i (limSeries π f) = π fun n => coeff i (f n) := by simp [limSeries]

variable {k K : Type} [OpField k] [OpField K] {U : Ultrafilter ℕ}

theorem rk_level (f : k⟦X⟧) (N : ℕ) : SRk ⊤ (img (X ^ N) ⊔ img f) = .ofReal (N - Mx.rk (.of fun i j : Fin N => if j.1 ≤ i then coeff (i - j) f else 0)) := by
  have c (r : Fin N → k) (i : Fin N) : coeff i (∑ j : Fin N, X ^ j.1 * C (r j)) = r i := by
    simp [PowerSeries.X_pow_mul, PowerSeries.coeff_X_pow, Fin.val_inj]
  have m (f : k⟦X⟧) : f - ∑ j : Fin N, X ^ j.1 * C (coeff j f) ∈ img (X ^ N) :=
    mem_img.2 (PowerSeries.X_pow_dvd_iff.2 fun i l => by rw [map_sub, c _ ⟨i, l⟩, sub_self])
  have h : IsBasisMod C (img (X ^ N : k⟦X⟧)) (1 : Fin N → k) (X ^ ·.1) :=
    ⟨by simp, by simp, fun f => ⟨_, m f⟩, fun r z i => by simpa only [c, Pi.one_apply, one_mul] using PowerSeries.X_pow_dvd_iff.1 (mem_img.1 z) i i.2⟩
  refine (along_eq h Rk (PowerSeries.commute_X_pow f N).mem_stab).trans ?_
  rw [sup_eq_right.2 (by rintro _ ⟨r, rfl⟩; simp), Mx.Rk_top_img, Fintype.card_fin]
  congr; ext i j; refine (h.rem_eq (m _) i).trans ?_; simp [PowerSeries.coeff_mul_X_pow']

theorem tendsto_rk_level (ψ : UltraPower k U →ₒ K) (f : ℕ → k⟦X⟧) (N : ℕ) :
    Tendsto (fun n => SRk ⊤ (img (X ^ N) ⊔ img (f n))) U (𝓝 (SRk ⊤ (img (X ^ N) ⊔ img (limSeries (ψ.toRingHom.comp (UltraPower.mk U)) f)))) := by
  have (a : ℕ → Matrix (Fin N) (Fin N) k) : Tendsto (fun n => Mx.rk (a n)) U (𝓝 (Mx.rk (.of fun i j => ψ (UltraPower.mk U (a · i j))))) := by
    obtain ⟨e, i, r⟩ := exists_idempotent k (r := 1 / (N + 1)) (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
    obtain ⟨g, p⟩ := exists_apart_copy e a
    obtain ⟨P, -⟩ := Mx.exists_packing (ι := Fin N) (e := g • e) (by rw [← smul_mul', i]) (by simp [r, ← div_eq_mul_inv, div_le_one (Nat.cast_add_one_pos (α := ℝ) N)])
    let d := ψ.comp (UltraPower.diag U)
    have q := Mx.rk_pack (P.map d) (P.map d) (a := .of fun i j => ψ (UltraPower.mk U (a · i j))) <| d.apart <| .symm <| p.symm.of fun g z => by
      ext i j; simpa [← map_smul ψ] using congrArg (fun a : ℕ → Matrix _ _ k => ψ (UltraPower.mk U (a · i j))) z
    have w : Mx.pack (P.map d) (P.map d) (.of fun i j => ψ (UltraPower.mk U (a · i j))) = ψ (UltraPower.mk U fun n => Mx.pack P P (a n)) := by
      simp only [Mx.pack, Mx.Packing.map, d, OpHom.comp_apply, of_apply, ← UltraPower.mk_const, ← _root_.map_mul, ← map_sum]; congr 2; ext; simp
    have n : ‖e‖ ≠ 0 := by rw [r]; positivity
    rw [w] at q
    have t := (UltraPower.tendsto_rank U fun n => Mx.pack P P (a n)).const_mul ‖e‖⁻¹
    have s n := Mx.rk_pack P P (p.symm.apply n).symm
    simp only [rkOf_field, OpHom.rank_map, rank_smul] at q s
    simpa only [q, s, inv_mul_cancel_left₀ n] using t
  simp only [rk_level]
  refine ENNReal.tendsto_ofReal (.const_sub _ ?_)
  convert this _ using 5 with i
  ext j
  by_cases h : j ≤ i <;> simp [h]

end

variable {F N E : Type} [VField F] [VField N] [VField E] [VComplete F] [VComplete N] [VComplete E] {T : SeriesSpace F} {K : RIdeal (𝒪 F)⟦X⟧}

theorem exists_basis (h : T.IsKernel K) : ∃ (m : ℕ) (p : Fin m → Const F) (b : Fin m → (Const F)⟦X⟧), ∀ {E : Type} [VField E] [VComplete E] (j : F →ᵥ E),
    IsBasisMod C (RIdeal.push j.int.series K) (fun i => j.int (𝒪.ofConst F (p i))) fun i => j.int.series ((𝒪.ofConst F).series (b i)) := by
  obtain ⟨f, m, p, b, -, rfl, -, d⟩ := h.exists_division
  exact ⟨m, p, b, fun j => by simpa using (d _ _ ((Point.id F).map j.int) (by simp [Point.depth])).toIsBasisMod⟩

theorem mem_of_push (h : T.IsKernel K) (j : F →ᵥ N) (k : N →ᵥ E) {f} (m : k.int.series f ∈ RIdeal.push (k.comp j).int.series K) : f ∈ RIdeal.push j.int.series K := by
  obtain ⟨_, p, b, B⟩ := exists_basis h
  refine (B j).rem_eq_zero.1 (funext fun i => k.isometry_int.injective ?_)
  have := (B j).rem_map (B (k.comp j)) k.int.toRingHom k.int.series.toRingHom (by simp)
    (fun f m => RIdeal.push_push j.int.series k.int.series (k.comp j).int.series (fun _ => rfl) ▸ RIdeal.mem_push _ m) (fun _ => rfl) (fun _ => rfl) f i
  exact this.symm.trans ((congrFun ((B (k.comp j)).rem_eq_zero.2 m) i).trans (map_zero _).symm)

theorem len_push (h : T.IsKernel K) (j : F →ᵥ N) {a} (s : a ∈ RIdeal.stab K) :
    SLen ⊤ (RIdeal.push j.int.series K ⊔ img (j.int.series a)) = SLen ⊤ (K ⊔ img a) := by
  obtain ⟨_, p, b, B⟩ := exists_basis h
  obtain ⟨f, -, -, -, -, rfl, -⟩ := h.exists_division
  have A : IsBasisMod C (img f) (fun i => 𝒪.ofConst F (p i)) fun i => (𝒪.ofConst F).series (b i) := by have := B (.id F); rwa [RIdeal.push_img] at this
  have m : (B j).matrix (j.int.series a) = (A.matrix a).map j.int := Matrix.ext fun i k => by
    simpa [IsBasisMod.matrix_apply] using
      A.rem_map (B j) j.int.toRingHom j.int.series.toRingHom (by simp) (fun _ => RIdeal.mem_push _) (fun _ => rfl) (fun _ => rfl) (a * (𝒪.ofConst F).series (b k)) i
  refine (along_eq (B j) Len ?_).trans (.trans ?_ (along_eq A Len s).symm)
  · rw [RIdeal.push_img, RIdeal.mem_stab_img, ← _root_.map_mul]; exact map_dvd _ (RIdeal.mem_stab_img.1 s)
  rw [← Mx.Len_push_int (φ := j), m, Mx.push_top, Mx.push_sup, Mx.push_img, Mx.push_img, diagonal_map (map_zero _)]; simp [Pi.sub_def]

end QuaternionForms.Covering
