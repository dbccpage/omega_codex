import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Kernels
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Mixture
import Gln.GaussianModel.AllRanks.Variety.Systems

noncomputable section
namespace FormsAsCovers.Blur.Sound
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology
open Grand.Variety (ev od)

variable {R 𝔾 : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Geometry R} {σ τ s e : R} {t w δ : ℝ}

theorem copy_mem (g : 𝔖) (m : s ∈ sec R t) : g • s ∈ sec R t := by
  obtain ⟨θ, c, u, -, e⟩ := CField.swaps_const g ∅ (fun _ => s) (by simp) (by simp)
  obtain ⟨θ', i⟩ := (Const.isUnit_coe (c := .mk θ c) |>.1 u).exists_right_inv
  have := mul_const_mem (const_mul_mem c m) θ'.mem
  rwa [e 0, mul_assoc, show θ * θ' = 1 from congrArg Const.val i, mul_one] at this

variable (δ t w σ τ) in
def IsHall : Prop := τ ∈ sec R (t + w) ∧ ∃ u ∈ sec R t, ‖u‖ ≤ δ ∧ ∃ b ∈ sec R w, ∃ b' ∈ sec R w, od τ = ev σ * b + ev u * b'

theorem exists_longest (Y : Geometry R) (x : σ ∈ sec R t) (c : e ∈ consts R) (i : e * e = e) (w : ℝ) : ∃ u ∈ sec R t, u * e = u ∧
    ∀ τ ∈ sec R w, ∀ b ∈ sec R w, u * τ = σ * b → ∀ m ∈ sec R t, ∃ b ∈ sec R w, ∃ b' ∈ sec R w, m * e * τ = σ * b + u * b' := by
  let ℓ (u : {u ∈ sec R t | u * e = u}) (n : ℕ) := Y.len (Y.row σ u (w + (n : ℝ)⁻¹))
  obtain ⟨⟨u, y, k⟩, -, best⟩ := exists_pareto ℓ (fun n => Y.len (Y.Γ (t + (w + (n : ℝ)⁻¹))))
    (fun u => ⟨fun _ => Y.len_nonneg _, fun _ => Y.len_mono (Y.row_le x u.2.1 _) le_rfl⟩) (fun u => by
      obtain ⟨L, a, b, c, d, l⟩ := ((Y.lim_sec fun n => (u n).2.1).and <| (Y.lim_mul (u ·) fun _ => e).and <| (Y.lim_const e).and <| (Y.lim_const σ).and <|
        eventually_countable_forall.2 fun n : ℕ => Y.lim_len (x := fun j => cond j (fun _ => σ) (u ·)) (w := t) (w + (n : ℝ)⁻¹) (by simp [x, (u _).2.1])).exists
      exact ⟨⟨_, a, by simpa [c, Pi.mul_def, (u _).2.2] using b.symm⟩, by simpa [ℓ, iSup_bool_eq, Space.row, d] using l⟩) ⟨0, zero_mem _, zero_mul _⟩
  refine ⟨u, y, k, fun τ sτ b sb eq m z => ?_⟩
  replace z := mul_const_mem z c
  obtain ⟨E, pair, pass⟩ := exists_pair [σ, u, σ, u, m * e].finite_toSet.countable
  have mem := add_mem y (const_mul_mem (pair.const 0 1) z)
  have le (T) := (Y.times_mono (X := Y.rowKer σ u T) inf_le_left).trans (Y.im_le z T)
  have block (T) : Y.len (Y.row σ u T) + (Y.G (Y.times (m * e) (Y.rowKer σ u T)) (Y.row σ u T)).toReal + Y.len (Y.row σ u T) ≤ 2 * Y.len (Y.row σ (u + E 0 1 * (m * e)) T) := by
    have := Y.block pair.toIsUnits pair.const pass T
    rw [← add_mul, ← add_mul, ← Fin.sum_univ_two fun i => E i i, pair.sum, one_mul, one_mul] at this
    rw [← Y.len_sup (Y.row_le x y T) (le T), Space.len, Space.len, ← ENNReal.toReal_add (Y.ne_top (sup_le (Y.row_le x y T) (le T))) (Y.ne_top (Y.row_le x y T))]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Y.ne_top (Y.row_le x mem T))) this).trans_eq (by simp [Space.len])
  have opt := best ⟨_, mem, by simp only [add_mul, k, mul_assoc, i]⟩ fun n => by
    linarith [(block (w + (n : ℝ)⁻¹)).trans' (add_le_add_left (le_add_of_nonneg_right ENNReal.toReal_nonneg) _)]
  obtain ⟨b, sb, eq⟩ := Y.solve (g := fun j => cond j σ u) (a := m * e * τ) (t := w) <| .of_forall fun n => by
    rw [← Y.row_eq]
    refine nonpos_iff_eq_zero.1 ((Y.G.mono_left ?_).trans ((ENNReal.toReal_le_toReal (Y.ne_top (le (w + (n : ℝ)⁻¹))) ENNReal.zero_ne_top).1 ?_))
    · rintro _ ⟨ξ, h, rfl⟩
      exact ⟨τ • ξ, ⟨Y.smul_mem sτ h, b • ξ, Y.smul_mem sb h, by simp [smul_smul, eq]⟩, (mul_smul ..).symm⟩
    · have := opt n; dsimp only [ℓ] at this; rw [ENNReal.toReal_zero]; linarith [block (w + (n : ℝ)⁻¹)]
  exact ⟨_, sb true, _, sb false, by simpa using eq.symm⟩

theorem exists_hall (strong : Y.Strong 𝔾) (ample : Y.Ample) {θ : R} (deg : θ ∈ sec R t) (unit : IsUnit θ) (pos : 0 < t) (p : 0 < δ) (l : δ ≤ 1) :
    ∃ w : ℕ, ∀ σ ∈ sec R t, 1 - δ / 4 ≤ ‖σ‖ → ∃ τ, δ / 2 ≤ ‖τ‖ ∧ IsHall σ τ t w δ := by
  obtain ⟨v, v₀, d, vol⟩ := ample.volume
  obtain ⟨w, near, w₀⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat t).add_const 1).pow d).eventually_le_const (u := 1 + δ / 4) (by simpa) |>.and (eventually_gt_atTop 0)).exists
  have len : 0 < Y.len (Y.Γ w) := by rw [vol _ (by positivity)]; positivity
  have grow : Y.len (Y.Γ (t + w)) ≤ (1 + δ / 4) * Y.len (Y.Γ w) := by
    grw [← near, vol _ (by positivity), vol _ (by positivity), mul_left_comm, ← mul_pow, add_mul, div_mul_cancel₀ _ (by positivity), one_mul]
  obtain ⟨e, i, rank⟩ := exists_idempotent (Const R) p.le l
  refine ⟨w, fun σ x big => ?_⟩
  obtain ⟨u, y, k, all⟩ := exists_longest Y x e.mem (congrArg Const.val i) w
  obtain ⟨τ, sτ, b, sb, eq, large⟩ := exists_preimage (ι := Unit) strong e.mem u (fun _ => σ) (fun _ => w) w
  rw [← mul_assoc, k, Fintype.sum_unique] at eq
  refine ⟨θ * (e * τ), ?_, mul_mem_sec deg (const_mul_mem e.mem sτ), u, y, rank ▸ k ▸ rank_mul_le_right u e, ?_⟩
  · rw [k, iSup_const, Y.len_const e.mem, Const.rank_coe, rank] at large
    have := (Y.len_sup (Y.im_le x w) (Y.im_le y w)).symm.trans_le (Y.len_mono (Y.row_le x y w) le_rfl)
    rw [rank_unit_mul unit]; nlinarith [Y.le_len_im x w]
  obtain ⟨g, move⟩ := exists_move_eq TestsBoundedBy.even (σ, u)
  obtain ⟨h, odd⟩ := exists_move_eq TestsBoundedBy.odd (θ * (e * τ))
  obtain ⟨γ, c, inv, -, swap⟩ := CField.swaps_const (g⁻¹ * h) ∅ (fun _ => θ * (e * τ)) (by simp) (by simp)
  obtain ⟨γ', one⟩ := (Const.isUnit_coe (c := .mk γ c) |>.1 inv).exists_right_inv
  obtain ⟨b, sb, b', sb', eq⟩ := all τ sτ _ (sb _) eq _ (const_mul_mem c deg)
  rw [mul_assoc, mul_assoc, swap 0] at eq
  rw [move_pair, Prod.smul_mk, Prod.mk.injEq] at move
  refine ⟨_, copy_mem g (mul_const_mem sb γ'.mem), _, copy_mem g (mul_const_mem sb' γ'.mem), ?_⟩
  simp only [ev, od, moveHom_apply, odd, move, ← smul_mul', ← smul_add, ← mul_assoc σ, ← mul_assoc u, ← add_mul, ← eq]
  rw [mul_assoc, show γ * γ' = 1 from congrArg Const.val one, mul_one, smul_smul, mul_inv_cancel_left]

end FormsAsCovers.Blur.Sound
