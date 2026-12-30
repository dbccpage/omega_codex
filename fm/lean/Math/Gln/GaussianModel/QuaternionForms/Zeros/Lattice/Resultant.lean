import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.Parameters

noncomputable section
namespace QuaternionForms.Resultant
open Set hiding diagonal
open GaussianFoundations.Laurent Function Filter Topology MvPowerSeries
open scoped ENNReal NNReal

variable {E B B' Λ ι κ : Type} [VField E] [NRing B] [NRing B'] [Ring Λ] [Fintype ι] [Fintype κ] {γ : Type*} [MulAction 𝔖 γ] {z : γ}

section
variable {F : RingFiltration Λ} {a : Λ} {n M : ℕ}

theorem mul_mem_left (h : a ∈ F n) (b) : b * a ∈ F n := by simpa using F.mul (F.zero b) h
theorem mul_mem_right (h : a ∈ F n) (b) : a * b ∈ F n := F.mul h (F.zero b)

theorem mem_series_of_dvd {f : MvPowerSeries ι Λ} (d : C a ∣ f) (h : a ∈ F n) : f ∈ F.series ι n := by
  obtain ⟨c, rfl⟩ := d
  simp [RingFiltration.mem_series, mul_mem_right h]

variable (E) in
def levels (M : ℕ) : RingFiltration (𝒪 E) where
  toFun n := ⟨⟨⟨{a | (n / (M + 1) : ℝ) ≤ v (a : E)}, le_v_add⟩, by simp⟩, by simp⟩
  zero := by simp
  anti _ _ l _ h := le_v_of_le h (by gcongr)
  mul h k := le_v_mul_of_le h k (by simp [add_div])

theorem mem_levels {a : 𝒪 E} : a ∈ levels E M n ↔ (n / (M + 1) : ℝ) ≤ v (a : E) := .rfl

theorem mem_levels_mul {a : 𝒪 E} : a ∈ levels E M (n * (M + 1)) ↔ (n : ℝ) ≤ v (a : E) := by
  rw [mem_levels, Nat.cast_mul, Nat.cast_succ, mul_div_cancel_right₀ _ (by positivity)]

theorem eventually_le {t : EReal} (h : 0 < t) : ∀ᶠ M : ℕ in atTop, ((1 : ℕ) / (M + 1) : ℝ) ≤ t := by
  simpa only [Nat.cast_one] using (EReal.tendsto_coe.2 tendsto_one_div_add_atTop_nhds_zero_nat).eventually (eventually_le_nhds h)

theorem exists_level {ϖ : ι → 𝒪 E} (h : ∀ i, 0 < v (ϖ i : E)) : ∃ M, ∀ i, ϖ i ∈ levels E M 1 := (eventually_all.2 fun i => eventually_le (h i)).exists

theorem complete_levels [VComplete E] (M) : (levels E M).Complete where
  eq_zero h := 𝒪.ext <| eq_zero_of_forall_le_v fun s => le_v_of_le (mem_levels_mul.1 (h _)) (Nat.le_ceil s)
  exists_limit a h := by
    have k {m n} (l : n ≤ m) : a m - a n ∈ levels E M n := by
      rw [← Finset.sum_Ico_sub _ l]; exact sum_mem fun i m => (levels E M).anti (Finset.mem_Ico.1 m).1 (h i)
    obtain ⟨b, t⟩ := VComplete.out (fun n => (a n : E)) <| tendstoM_of_v fun s =>
      (eventually_ge_atTop (⌈s⌉₊ * (M + 1), ⌈s⌉₊ * (M + 1))).mono fun p l => by
        simpa using le_v_of_le (mem_levels_mul.1 (sub_mem (k l.1) (k l.2))) (Nat.le_ceil s)
    exact ⟨.mk b (t.le_v (by simp)), fun n => (t.sub tendstoM_const).le_v ((eventually_ge_atTop n).mono fun _ => k)⟩

end

theorem commute_of_pairwise {a : ι → B} (p : Pairwise fun i j => a i ⫫ a j) (i j) : Commute (a i) (a j) :=
  (eq_or_ne i j).elim (· ▸ .refl _) fun o => (p o).comm

structure Eqns (n : ι → ℝ≥0) (f : ι → PowerSeries B) (ϖ : ι → B) (a : ι → MvPowerSeries ι B) : Prop where
  var (i) : IsVar (n i) (f i)
  apart : Pairwise fun i j => f i ⫫ f j
  comm (i j) : Commute (a i) (a j)
  dvd (i) : C (ϖ i) ∣ a i - Series.inVar i (f i)

variable {n : ι → ℝ≥0} {f : ι → PowerSeries B} {ϖ : ι → B} {a : ι → MvPowerSeries ι B} {b : MvPowerSeries ι B}

theorem Eqns.map (h : Eqns n f ϖ a) (φ : B →ᵣ B') : Eqns n (fun i => φ.series (f i)) (fun i => φ (ϖ i)) fun i => φ.series (a i) :=
  ⟨fun i => (h.var i).map φ, h.apart.mono fun _ _ _ => by apart, fun i j => (h.comm i j).map _, fun i => by simpa using map_dvd φ.series (h.dvd i)⟩

theorem Eqns.isBasisMod (h : Eqns n f ϖ a) {e : κ → B} {β} (W : IsWeierstrass (fun i => Series.inVar i (f i)) e β) {F : RingFiltration Λ}
    (c : F.Complete) (ψ : B →+* Λ) (s : ∀ i, ψ (ϖ i) ∈ F 1) : IsBasisMod C (⨆ i, img ((a i).map ψ)) (fun j => ψ (e j)) fun j => (β j).map ψ :=
  ((W.map ψ).perturb c (fun i j => (h.comm i j).map _) fun i => mem_series_of_dvd (by simpa using map_dvd (MvPowerSeries.map ψ) (h.dvd i)) (s i)).1

def IsRes (ϖ : ι → B) (s : Set (MvPowerSeries ι B)) (N : ℕ) (u : ℕ → B) (z : Frame) : Prop :=
  ∀ ⦃Λ : Type⦄ [Ring Λ] ⦃F : RingFiltration Λ⦄, F.Complete → ∀ ψ : B →+* Λ, (∀ i, ψ (ϖ i) ∈ F 1) → ∃ w, (∀ n, w - ψ (u n) ∈ F n) ∧
    ∀ (G : Gauge Λᵐᵒᵖ) (t : Set B), (∀ c ∈ t, c ⫫ z) → colen (G.along C) (map ψ '' s ∪ C '' (ψ '' t)) = N * colen G (insert w (ψ '' t))

theorem IsRes.smul {s N u} {z : Frame} (h : IsRes ϖ s N u z) (g : 𝔖) : IsRes (g • ϖ) ((g • ·) '' s) N (g • u) (g • z) := fun Λ _ F c ψ m => by
  obtain ⟨w, l, e⟩ := h c (ψ.comp (MulSemiringAction.toRingHom 𝔖 B g)) m
  refine ⟨w, l, fun G t p => ?_⟩
  simpa [image_image, Series.copy_def] using! e G ((g⁻¹ • ·) '' t) (forall_mem_image.2 fun c m => inv_apart_iff.2 (p c m))

def adic (ϖ : ι → B) : RingFiltration B where
  toFun n := ⟨⟨⟨{b | ∀ (Λ : Type) [Ring Λ] (F : RingFiltration Λ) (ψ : B →+* Λ), (∀ i, ψ (ϖ i) ∈ F 1) → ψ b ∈ F n},
    by simp +contextual [add_mem]⟩, by simp⟩, by simp⟩
  zero _ _ _ F _ _ := F.zero _
  anti _ _ l _ h Λ _ F ψ m := F.anti l (h Λ F ψ m)
  mul h k Λ _ F ψ m := map_mul ψ .. ▸ F.mul (h Λ F ψ m) (k Λ F ψ m)

open Matrix in
theorem Eqns.exists_res [K : HasConst B] (h : Eqns n f ϖ a) (c : ∀ i, Commute b (a i)) : ∃ N u z, IsRes ϖ (insert b (range a)) N u z := by
  classical
  obtain ⟨κ, _, ⟨o⟩, e, β, W, -⟩ := exists_basis h.var h.apart fun _ => apart_unit
  choose q r _ _ A using fun n j => W.approx_span (F := adic ϖ) (fun i => mem_series_of_dvd (h.dvd i) fun _ _ _ _ m => m i)
    (RingFiltration.zero _ (b * β j)) n
  obtain ⟨k, _, j, -⟩ := K.out
  obtain ⟨S, u, i, D⟩ := Mx.exists_scalar j fun n => (of fun k j => e k * r n j k) + (1 - diagonal e)
  obtain ⟨z, l⟩ := exists_frame (a, β, S)
  refine ⟨Fintype.card κ, u, z, fun Λ _ F k ψ m => ?_⟩
  have H := h.isBasisMod W k ψ m
  set M := H.matrix (b.map ψ) + (1 - diagonal fun j => ψ (e j)) with eM
  set T := (ψ.comp j.toRingHom).mapMatrix S
  have near (n x y) : (T * M * T - .diagonal fun _ => ψ (u n) : Matrix κ κ Λ) x y ∈ F n := by
    have d : T * ((of fun k j => ψ (e k * r n j k)) + (1 - diagonal fun j => ψ (e j))) * T = diagonal fun _ => ψ (u n) := by
      have := congrArg ψ.mapMatrix (D n)
      simp only [map_mul ψ.mapMatrix, map_add, map_sub, map_one] at this
      simp only [RingHom.mapMatrix_apply, diagonal_map (map_zero ψ)] at this; exact this
    rw [← d, ← sub_mul, ← mul_sub, eM, add_sub_add_right_eq_sub]
    refine sum_mem fun y _ => mul_mem_right (sum_mem fun x _ => mul_mem_left ?_ _) _
    obtain ⟨p, s⟩ := mem_iSup_img.1 (H.sub_rem (b.map ψ * (β y).map ψ))
    have := (W.map ψ).approx_free (fun i j => (h.comm i j).map (MvPowerSeries.map ψ))
      (fun i => mem_series_of_dvd (by simpa using map_dvd (MvPowerSeries.map ψ) (h.dvd i)) (m i))
      (q := fun i => p i - (q n y i).map ψ) (r := fun x => H.rem (b.map ψ * (β y).map ψ) x - ψ (r n y x)) (N := n) (by
        convert_to MvPowerSeries.map ψ (b * β y - (∑ i, a i * q n y i + ∑ j, β j * C (r n y j))) ∈ _
        · simp only [mul_sub, map_sub, Finset.sum_sub_distrib, ← s, map_add, map_mul, map_sum, map_C]; abel
        · exact RingFiltration.mem_series.2 fun d => RingFiltration.mem_series.1 (A n y) d Λ F ψ m) x
    simpa [mul_sub, H.idem_rem, H.matrix_apply] using this
  have lim (n) : (T * M * T) o o - ψ (u n) ∈ F n := by simpa using near n o o
  have diag : T * M * T = diagonal fun _ => (T * M * T) o o := Matrix.ext fun x y => sub_eq_zero.1 <| k.eq_zero fun n => by
    obtain rfl | o := eq_or_ne x y
    · simpa using sub_mem (near n x x) (lim n)
    · simpa [o] using near n x y
  refine ⟨_, lim, fun G t p => ?_⟩
  replace p := fun c m => l.of_frame (p c m); simp only [apart_prod] at p
  rw [image_insert_eq, ← range_comp', colen_eq_matrix G H fun i => (c i).map _, ← top_conj G (S := T) (by rw [← map_mul, i, map_one]), diag, top_diagonal]
  · simp
  · exact forall_mem_image.2 fun c m x y => (j.apart ((p c m).2.2.symm.entry x y)).comm.map ψ
  · simp only [forall_mem_image, ← map_C]
    exact fun c m => ⟨fun i => (Series.C_apart ((p c m).1.symm.apply i).symm).comm.map _, fun i => (Series.C_apart ((p c m).2.1.symm.apply i).symm).comm.map _⟩

theorem Eqns.exists_res_apart [HasConst B] (h : Eqns n f ϖ a) (c : ∀ i, Commute b (a i)) (p : (ϖ, a, b) ⫫ z) :
    ∃ N u w, IsRes ϖ (insert b (range a)) N u w ∧ u ⫫ z ∧ w ⫫ z := by
  obtain ⟨N, u, w, r⟩ := h.exists_res c
  obtain ⟨g, e, q⟩ := p.exists_copy (u, w)
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  have := r.smul g
  rw [image_insert_eq, ← range_comp', ← Pi.smul_def, e.1, e.2.1, e.2.2] at this
  exact ⟨_, _, _, this, prod_apart.1 q⟩

end QuaternionForms.Resultant
