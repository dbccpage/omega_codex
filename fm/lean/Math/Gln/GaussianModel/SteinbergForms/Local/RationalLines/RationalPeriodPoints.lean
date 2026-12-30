import Gln.GaussianModel.SteinbergForms.Local.RationalLines.TubesNearGraph
import Gln.GaussianModel.SteinbergForms.Local.FarPointDirections

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Matrix Function
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {n : ℕ} (o : Fin n) (B b : GL (Fin n) ℚ_[ℓ]) {r : ℝ} {u : ℚ_[ℓ]}

def linePt (y : Roots Cl) : Shtuka Cl n := B.1 • (Shtuka.diag o y).translate b.1

theorem translate_linePt (y) (h : GL (Fin n) ℚ_[ℓ]) : (linePt o B b y).translate h.1 = linePt o B (b * h) y := by
  rw [linePt, Shtuka.translate_smul, ← Shtuka.translate_mul]; rfl

open Classical in
def stretch (u : ℚ_[ℓ]) : GL (Fin n) ℚ_[ℓ] :=
  if h : u = 0 then 1 else .mkOfDetNeZero (Matrix.diagonal (update 1 o u)) (by simpa [Finset.prod_update_of_mem])

theorem val_stretch (z : u ≠ 0) : (stretch o u).1 = Matrix.diagonal (update 1 o u) := by simp [stretch, z]
theorem det_stretch (z : u ≠ 0) : (stretch o u).1.det = u := by simp [val_stretch o z, Finset.prod_update_of_mem]

theorem keeps_stretch (u) : Keeps o (stretch o u).1 := fun i e => by unfold stretch; split <;> simp [e]

theorem exists_linePt {α : Fin n → ℚ_[ℓ]} {β : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : (β.updateCol o α).det ≠ 0) : ∃ (B b : GL (Fin n) ℚ_[ℓ]) (c : ℚ_[ℓ]), (∀ i, B.1 i o = α i) ∧
    ∀ (y) (z : Shtuka Cl n), (∀ i j, z.entry i j = (if j = o then α i • y else 0) + β i j • unity) → z = linePt o B b (y + c • unity) := by
  obtain ⟨γ, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h.isUnit) (β · o)
  refine ⟨.mkOfDetNeZero _ h, .mkOfDetNeZero (updateCol 1 o (update γ o 1)) (by simp [← cramer_apply]), γ o, by simp, fun y z E => ?_⟩
  ext i j : 3
  simp only [E, linePt, Shtuka.entry_smul, Shtuka.site_apply, Shtuka.entry_translate, Shtuka.diag, smul_ite _ _ _ (0 : Roots Cl), smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, GeneralLinearGroup.val_mkOfDetNeZero]
  obtain rfl | k := eq_or_ne j o
  · rw [ite_eq_left rfl, ← congrFun e i, mulVec, dotProduct, Finset.sum_smul, ← Fintype.sum_ite_eq' j fun _ => α i • y, ← Finset.sum_add_distrib]
    exact Fintype.sum_congr _ _ fun a => by by_cases k : a = j <;> simp [k, mul_smul]
  · rw [Fintype.sum_eq_single j fun a e => by simp [k, e]]; simp [k]

variable [NeZero n]

theorem exists_eq_linePt {z : Shtuka Cl n} (off : log z.base ≠ 0) {α π : Fin n → ℚ_[ℓ]} {h : Cl} (e : ∀ i j, z.log i j = (α i * π j) • h) : ∃ B b y, z = linePt o B b y := by
  obtain ⟨k, c, E⟩ : ∃ (k : GL (Fin n) ℚ_[ℓ]) (c : ℚ_[ℓ]), ∀ j, π j = c * k.1 o j := by
    obtain rfl | p := eq_or_ne π 0
    · exact ⟨1, 0, by simp⟩
    obtain ⟨k, -, c, -, E⟩ := exists_integral o 1 p
    exact ⟨.mkOfDetNeZero k.1ᵀ (by simpa using k.det_ne_zero), c, by simpa using E⟩
  obtain ⟨y, l⟩ := log_surjective (c • h)
  choose β T using fun i j => (log_eq_zero (x := (z.translate k⁻¹.1).entry i j - if j = o then α i • y else 0)).1 <| by
    have : log ((z.translate k⁻¹.1).entry i j) = (α i * c * (k.1 * k⁻¹.1) o j) • h := by
      simp only [Shtuka.entry_translate, map_sum, Matrix.mul_apply, Finset.mul_sum, Finset.sum_smul]
      exact Fintype.sum_congr _ _ fun a => by rw [log.map_smul, ← Shtuka.log, e, E]; module
    rw [map_sub, this, k.mul_inv]; obtain rfl | a := eq_or_ne j o
    exacts [by simp [l, mul_smul], by simp [a, one_apply_ne']]
  obtain ⟨B, b, d, -, H⟩ := exists_linePt o (α := α) (β := .of β) fun Z => by
    let f := algebraMap ℚ_[ℓ] Curve
    have M : (z.translate k⁻¹.1).mat = (fn (unity : Roots ℂ_[ℓ]) • f.mapMatrix (.of β)).updateCol o (fn y • f ∘ α + fn (unity : Roots ℂ_[ℓ]) • (f.mapMatrix (.of β) · o)) := by
      ext i j; rw [Shtuka.mat, of_apply, eq_add_of_sub_eq' (T i j), ← up_unity (K := Cl), fn_up, map_add, fn.map_smul]
      by_cases a : j = o <;> simp [a, f, Algebra.smul_def (R := ℚ_[ℓ]), mul_comm]
    have := (z.translate k⁻¹.1).det_mat
    rw [M, det_updateCol_smul_left, det_updateCol_add, det_updateCol_smul, det_updateCol_smul, updateCol_eq_self, ← f.map_det, f.mapMatrix_apply, ← map_updateCol,
      ← f.mapMatrix_apply, ← f.map_det, Z, Fintype.card_fin, mul_right_inj' (pow_ne_zero _ ((map_ne_zero_iff _ fn_injective).2 unity_ne_zero)), map_zero, mul_zero, zero_add,
      mul_comm, ← Algebra.smul_def, ← fn.map_smul] at this
    simpa [Shtuka.base_translate, off, k.det_ne_zero] using congr(log $(fn_injective this.symm))
  exact ⟨B, b * k, _, by rw [← translate_linePt, ← H y (z.translate k⁻¹.1) fun i j => eq_add_of_sub_eq' (T i j), ← Shtuka.translate_mul, k.inv_mul, Shtuka.translate_one]⟩

theorem tube_integral {z : Shtuka Cl n} (h : z.base ≠ 0) {k} (m : k ∈ integral n) : tube (z.translate k.1) = tube z := by
  have H {z : Shtuka Cl n} (h : z.base ≠ 0) {k} (m : k ∈ integral n) := tube_translate h (norm_det_integral m) fun v =>
    (mulVec_le (mem_integral.1 m).1 v).antisymm (by simpa using mulVec_le (mem_integral.1 m).2 (k.1 *ᵥ v))
  refine funext₂ fun r s => subset_antisymm ?_ (H h m r s)
  simpa [← Shtuka.translate_mul] using H (z := z.translate k.1) (by simpa [Shtuka.base_translate, k.det_ne_zero]) (inv_mem m) r s

theorem Tame.alike {Y : Set (Shtuka Cl n)} (h : Tame Y) (p : 0 < r) : ∀ᶠ C in atTop, ∀ z ∈ Y, ∀ K, Alike C K (act B.1 '' tube z r ·) (tube (B.1 • z) (r * ‖B.1.det‖)) := by
  have d := B.det_ne_zero
  filter_upwards [h.tube_smul d p, (h.smul d).tube_smul B⁻¹.det_ne_zero (mul_pos p (norm_pos_iff.2 d))] with C a b z m K
  refine ⟨fun s i => image_subset_iff.2 (a z m s i.1), fun s i x I => ⟨_, ?_, act_act_inv B x⟩⟩
  simpa [smul_smul, d] using b _ ⟨z, m, rfl⟩ s i.1 x I

omit [NeZero n] in
theorem antitone_far (p : 0 < r) : Antitone (farTube B.1 o r) := (steady_far (Y := (univ : Set Unit)) B o p (le_max_left ..) (le_max_right ..)).anti () trivial

structure Levels (U : Roots Cl → ℝ → Set (Pt (Fin n))) (E : ℚ_[ℓ] → GL (Fin n) ℚ_[ℓ]) (r : ℝ) (W : ℕ → Roots Cl → ℝ → Set (Pt (Fin n))) : Prop where
  pos : 0 < r
  anti (k y) : Antitone (W k y)
  cut : ∀ R < 1, ∃ C ≥ 1, ∀ k (Y : Set (Roots Cl)) (u : Unit → Roots Cl → Cl), Saturated Y u → (∀ y ∈ Y, ‖y‖ ≤ R) →
    (fun y => up y ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) ∈ limits (ring u) Y → IsCut Y u (W k) C ∧ Steady Y (C + C) (W k)
  leaf {Y : Set (Roots Cl)} : Off Y up → ∀ᶠ C in atTop, ∀ K, ∀ᶠ k in atTop, ∀ y ∈ Y, Alike C K (W k y) (U y)
  graph : ∀ᶠ i : ℕ in atTop, ∀ u : ℚ_[ℓ], ‖u‖ ≤ 1 → 1 ≤ r / ‖u‖ → ∀ᶠ C in atTop, ∀ k, (ℓ : ℝ)⁻¹ ^ k ≤ (ℓ : ℝ)⁻¹ ^ i * ‖u‖ → ∀ (y : Roots Cl) K,
    ‖y ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - (u • unity : Roots Cl) ((ℓ : ℚ_[ℓ])⁻¹ ^ k)‖ ≤ (ℓ : ℝ) ^ (-((K + C) / (r / ‖u‖))) → Alike C K (W k y) (farTube (E u).1 o (r / ‖u‖))
  near (u : ℚ_[ℓ]) : ‖u‖ ≤ 1 → 1 ≤ r / ‖u‖ → ∀ᶠ C in atTop, ∀ K, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ k in atTop, ∀ y, ‖y - u • unity‖ ≤ δ → Shift C K (farTube (E u).1 o (r / ‖u‖)) (W k y)

theorem exists_levels (p : 0 < r) : ∃ k ∈ integral n, Keeps o (b * k).1 ∧
    ∃ W, Levels o (fun y => tube (linePt o B b y) r) (B * stretch o · * b * k) (r / ‖(B * b).1.det‖) W := by
  obtain ⟨k, m, c, z, e⟩ := exists_integral o b (α := Pi.single o 1) (by simp)
  have kp : Keeps o (b * k).1 := fun i h => by simpa [h, z] using e i
  refine ⟨k, m, kp, ?_⟩
  clear e z c
  obtain ⟨c, I, z⟩ : ∃ c : ℚ_[ℓ], (∀ i j, ‖c * (b * k).1 i j‖ ≤ 1) ∧ c ≠ 0 := Eventually.exists (f := 𝓝[≠] 0) <| .and (nhdsWithin_le_nhds <| eventually_all.2 fun i =>
    eventually_all.2 fun j => ((continuous_mul_const _).norm.tendsto' 0 0 (by simp)).eventually_le_const one_pos) self_mem_nhdsWithin
  let h := c • (b * k).1
  replace I (v) (l : ‖v‖ ≤ 1) := (mulVec_le (b := h) I v).trans l
  have dh : h.det ≠ 0 := by simp [h, z, b.det_ne_zero, k.det_ne_zero]
  let L : GL (Fin n) ℚ_[ℓ] := .mkOfDetNeZero (c⁻¹ • B.1) (by simp [z, B.det_ne_zero])
  have dL := norm_pos_iff.2 L.det_ne_zero
  have LE (d) : L.1 * (d * h) = B.1 * d * b.1 * k.1 := by simp [L, h, z, Matrix.mul_assoc]
  obtain ⟨M⟩ := nonempty_mesh o dh
  have zq := M.q_ne o
  let ρ := r / ‖L.1.det‖ * ‖M.q o / h.det‖
  have P : 0 < ρ := mul_pos (div_pos p dL) (norm_pos_iff.2 (div_ne_zero zq dh))
  have an (j y) : Antitone (act L.1 '' M.line j ρ y ·) := fun _ _ l => image_mono (M.antitone_line P y l)
  have far (u : ℚ_[ℓ]) (big : 1 ≤ r / ‖(B * b).1.det‖ / ‖u‖) (l : ‖M.q o * u‖ ≤ 1) : ∃ i : ℕ, ‖M.q o * u‖ = (ℓ : ℝ)⁻¹ ^ i ∧ ∀ᶠ C in atTop, ∀ j ≥ i, ∀ (y : Roots Cl) K,
      ‖y ((ℓ : ℚ_[ℓ])⁻¹ ^ j) - (u • unity : Roots Cl) ((ℓ : ℚ_[ℓ])⁻¹ ^ j)‖ ≤ (ℓ : ℝ) ^ (-((K + C) / (r / ‖(B * b).1.det‖ / ‖u‖))) →
        Alike C K (act L.1 '' M.line j ρ y ·) (farTube (B * stretch o u * b * k).1 o (r / ‖(B * b).1.det‖ / ‖u‖)) := by
    have zu : u ≠ 0 := by rintro rfl; norm_num at big
    obtain ⟨i, e⟩ := Int.eq_ofNat_of_zero_le ((Padic.norm_le_one_iff_val_nonneg _).1 l)
    have N : ‖M.q o * u‖ = (ℓ : ℝ)⁻¹ ^ i := by rw [Padic.norm_eq_zpow_neg_valuation (mul_ne_zero zq zu), e]; simp
    have R : r / ‖(B * b).1.det‖ / ‖u‖ = ρ * ℓ ^ i := by
      rw [show ‖(B * b).1.det‖ = ‖L.1.det‖ * ‖h.det‖ by simpa [norm_det_integral m] using congr(‖det $(LE 1)‖).symm, ← inv_inv (_ ^ i), ← inv_pow, ← N]
      simp only [ρ, norm_div, norm_mul]; field_simp
    rw [R] at big ⊢
    refine ⟨i, N, (M.alike_far I (b := .mkOfDetNeZero ((stretch o u).1 * h) (by simp [dh, GeneralLinearGroup.det_ne_zero])) (by simp [val_stretch o zu])
      ((keeps_stretch o u).mul (h := h) fun i e => mul_eq_zero_of_right c (kp i e)) N P big).mono fun C H j l y K a => ?_⟩
    simpa only [farTube, axial, image_image, ← act_mul, GeneralLinearGroup.val_mkOfDetNeZero, LE, Units.val_mul, Alike, Shift] using (H j l y K a).image (act L.1)
  have q1 {u : ℚ_[ℓ]} (l : ‖u‖ ≤ 1) : ‖M.q o * u‖ ≤ 1 := by grw [norm_mul, M.q_le I, l, one_mul]
  refine ⟨fun j y s => act L.1 '' M.line j ρ y s, div_pos p (norm_pos_iff.2 (B * b).det_ne_zero), an, fun R l => ?_, fun {Y} t => ?_, ?_, fun u u1 big => ?_⟩
  · obtain ⟨C, H, C1⟩ := ((M.isCut_line (α := Unit) I P l).and (eventually_ge_atTop 1)).exists
    exact ⟨C, C1, fun j Y u s a e => ⟨(H j Y u s a e).image s L,
      Steady.image ⟨fun y _ => M.antitone_line P y, (H j Y u s a e).bdd, fun _ => M.periodic_line.mono fun _ h y _ s _ => h y s⟩ L⟩⟩
  · obtain ⟨C, a, e, C0⟩ := ((M.alike_tube t dh (div_pos p dL)).and (((t.tame o dh).alike L (div_pos p dL)).and (eventually_ge_atTop 0))).exists
    filter_upwards [eventually_ge_atTop (C + C)] with D l K
    filter_upwards [a (K + C)] with j a y i
    refine Alike.mono (((a y i).image _).trans ?_ C0 C0) (an j y) (antitone_tube _ p) l
    have E : L.1 • (Shtuka.diag o y).translate h = (linePt o B b y).translate k.1 := by
      rw [translate_linePt]; ext i j : 3
      simp only [linePt, Shtuka.entry_smul, Shtuka.site_apply, Shtuka.entry_translate, Finset.smul_sum, smul_smul, L, h, GeneralLinearGroup.val_mkOfDetNeZero,
        Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm c⁻¹, inv_mul_cancel₀ z, one_mul]
    have := e _ ⟨y, i, rfl⟩ (K + C)
    rwa [E, div_mul_cancel₀ _ dL.ne', tube_integral (by simpa [linePt, Shtuka.base_smul, Shtuka.base_translate, B.det_ne_zero, b.det_ne_zero] using t.ne i) m] at this
  · filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le inv_p_lt).eventually_le_const (norm_pos_iff.2 zq)] with j l u u1 big
    obtain ⟨i, N, H⟩ := far u big (q1 u1)
    exact H.mono fun C H t a => H t ((pow_le_pow_iff_right_of_lt_one₀ inv_p_pos inv_p_lt).1 (by grw [a, l, ← N, norm_mul]))
  obtain ⟨i, N, H⟩ := far u big (q1 u1)
  obtain ⟨C, H, S, C0⟩ := (H.and ((M.shift_near I N P).and (eventually_ge_atTop 0))).exists
  filter_upwards [eventually_ge_atTop (C + C)] with D l K
  filter_upwards [S K] with δ S
  filter_upwards [S, eventually_ge_atTop i] with j S a y d
  exact ((H j a (u • unity) _ (by simpa using (p_rpow_pos _).le)).2.trans (fun s m => image_mono (S y d s m)) C0).mono (antitone_far o _ (one_pos.trans_le big)) l

end SteinbergForms.Local
