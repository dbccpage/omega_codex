import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {M N Y Z : K.Mod ι} {E : K.Sub κ} {s t : ℝ}

def rkLead (M : K.Mod ι) (t : ℝ) (Y : K.Mod ι) : ℝ := freeRk M - gens (twist t M) Y

@[simp] theorem Basis.rk_lead (b : Basis M E) (t : ℝ) (Y : K.Mod ι) : rk (lead t (b.down Y)) = rkLead M t Y := by
  simp [rkLead, gens_relImage b.image, b.source, b.rk_eq, Basis.down]

@[simp] theorem Basis.rk_fib (b : Basis M E) (Y : K.Mod ι) : rk (fib (b.down Y)) = rkLead M 0 Y := by rw [← b.rk_lead, lead_zero]
theorem Basis.lead_le (b : Basis M E) (t : ℝ) (Y : K.Mod ι) : lead t (b.down Y) ≤ red E := (lead_mono le_rfl (b.down_le Y)).trans_eq (lead_sub ..)

@[simp] theorem rkLead_ball (s t : ℝ) (Y : K.Mod ι) : rkLead (ball s) t Y = rk (lead (t + s) Y) := by simp [rkLead]
@[simp] theorem rkLead_twist_left (s t : ℝ) (M Y : K.Mod ι) : rkLead (twist s M) t Y = rkLead M (t + s) Y := by simp [rkLead]
@[simp] theorem rkLead_move (g t) (M Y : K.Mod ι) : rkLead (move g M) t (move g Y) = rkLead M t Y := by rw [rkLead, ← move_twist, gens_move]; simp [rkLead]

@[simp] theorem rkLead_twist (s t : ℝ) (M Y : K.Mod ι) : rkLead M t (twist s Y) = rkLead M (t - s) Y := by
  rw [rkLead, rkLead, ← gens_twist s _ Y, twist_twist, add_sub_cancel]

theorem rkLead_lat (A : K.Sub ι) (t : ℝ) (Y : K.Mod ι) : rkLead (lat A) t Y = rk (lead t (Y ⊓ sub A)) := by
  rw [← neg_neg t, ← zero_sub (-t), ← rkLead_twist]; simp [rkLead, gens_lat, lead]

theorem rkLead_le_freeRk (M : K.Mod ι) (t Y) : rkLead M t Y ≤ freeRk M := by simp [rkLead]

@[simp] theorem rkLead_nonneg (M : K.Mod ι) (t Y) : 0 ≤ rkLead M t Y := by obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; exact b.rk_lead t Y ▸ rk_nonneg _

@[gcongr] theorem rkLead_mono (M : K.Mod ι) (h : s ≤ t) (l : Y ≤ Z) : rkLead M s Y ≤ rkLead M t Z := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; simp only [← b.rk_lead]; gcongr

theorem monotone_rkLead (M Y : K.Mod ι) : Monotone (rkLead M · Y) := fun _ _ h => rkLead_mono M h le_rfl

theorem rkLead_sub (M : K.Mod ι) (t : ℝ) (A : K.Sub ι) : rkLead M t (sub A) = exc (A ⊓ span M) (core M) := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; rw [← b.rk_lead, b.down_sub, lead_sub, red.rk_eq, b.rk_relPreimage]

theorem rkLead_le_rk (M : K.Mod ι) (t Y) : rkLead M t Y ≤ rk (span Y) := by
  grw [rkLead_mono M le_rfl (le_sub_span Y), rkLead_sub, excess_le_rk₂, inf_le_left]

theorem rkLead_eq_zero (l : Y ≤ twist s M) (h : t < s) : rkLead M t Y = 0 := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; rw [← b.rk_lead, lead_eq_bot (b.down_le_ball l) h, rk_bot]

theorem rkLead_eq_freeRk (l : twist t M ≤ Y) : rkLead M t Y = freeRk M := by simp [rkLead, gens_of_le l]

theorem le_of_rkLead (h : freeRk M ≤ rkLead M t Y) : twist t M ≤ Y ⊔ sub (core M) := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M
  have := lat_le_of_fib (Y := twist (-t) (b.down Y)) (by simp) (eq_of_le_of_rk_le (b.lead_le t Y) (by simpa [b.rk_eq])).ge
  rw [← b.down_self, le_twist_iff, ← b.down_twist, b.down_le_down_iff] at this
  simpa [le_sub_span] using this

@[simp] theorem rkLead_inf_twist (M Y : K.Mod ι) (h : s ≤ t) : rkLead M t (Y ⊓ twist s M) = rkLead M t Y := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; rw [← b.rk_lead, b.down_inf_twist]; simp [h]

@[simp] theorem rkLead_sup_twist (M Y : K.Mod ι) (h : t < s) : rkLead M t (Y ⊔ twist s M) = rkLead M t Y := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M
  refine le_antisymm ?_ (rkLead_mono M le_rfl le_sup_left)
  simp only [← b.rk_lead, b.down_sup_twist, twist_lat]
  exact rk_mono (lead_le_of_le_sup_ball (sup_le_sup_left inf_le_right _) h)

@[simp] theorem rkLead_prod (M Y : K.Mod ι) (N Z : K.Mod κ) (t : ℝ) : rkLead (M.prod N) t (Y.prod Z) = rkLead M t Y + rkLead N t Z := by
  simp [rkLead, gens_prod]; ring

theorem tendsto_rkLead (M Y : K.Mod ι) (s : ℝ) : Tendsto (rkLead M · Y) (𝓝[>] s) (𝓝 (rkLead M s Y)) := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; simpa using tendsto_rk_lead (b.down Y) s

theorem tendsto_rkLead_atTop (M Y : K.Mod ι) : Tendsto (rkLead M · Y) atTop (𝓝 (exc (span Y ⊓ span M) (core M))) := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; simpa [b.rk_relPreimage] using tendsto_lead_atTop (b.down Y)

theorem len_inf_twist_eq_integral (M Y : K.Mod ι) (h : s ≤ t) : len (Y ⊓ twist s M) (twist t M) = ∫ u in s..t, rkLead M u Y := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; rw [← b.len_down_ball _ t]; simp [len_inf_ball_eq_integral _ h]

theorem len_twist_eq_integral (l : Y ≤ twist s M) (h : s ≤ t) : len Y (twist t M) = ∫ u in s..t, rkLead M u Y := by
  rw [← len_inf_twist_eq_integral M Y h, inf_eq_left.2 l]

theorem mul_rkLead_le (M Y : K.Mod ι) (h : s ≤ t) : (t - s) * rkLead M s Y ≤ len (Y ⊓ twist s M) (twist t M) := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; rw [← b.len_down_ball _ t]; simpa using mul_rk_lead_le (b.down Y) h

theorem le_mul_rkLead (M Y : K.Mod ι) (h : s ≤ t) : len (Y ⊓ twist s M) (twist t M) ≤ (t - s) * rkLead M t Y := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M; rw [← b.len_down_ball _ t]; simpa using le_mul_rk_lead (b.down Y) h

theorem len_inf_twist_add_swap (M N : K.Mod ι) (h : s ≤ t) :
    len (N ⊓ twist s M) (twist t M) + len (M ⊓ twist (-t) N) (twist (-s) N) = (t - s) * freeRk (M ⊓ N) := by
  have a := len_twist_eq_freeRk (twist s M ⊓ N) (sub_nonneg.2 h)
  rw [Hom.map_inf, twist_twist, sub_add_cancel, len_inf_eq .., inf_right_comm, inf_eq_right.2 (twist_le_twist h (le_refl M))] at a
  rw [← len_twist t (M ⊓ _) _, inf_comm N]; simpa [freeRk, sub_eq_add_neg] using a

theorem rkLead_add_swap_le (M N : K.Mod ι) (h : s + t < 0) : rkLead M s N + rkLead N t M ≤ freeRk (M ⊓ N) := by
  have l : s ≤ -t := by linarith
  have a := mul_rkLead_le N M (neg_le_neg l); have e := len_inf_twist_add_swap M N l
  rw [neg_neg] at a e; nlinarith [mul_rkLead_le M N l]

theorem le_rkLead_add_swap (M N : K.Mod ι) (h : 0 ≤ s + t) : freeRk (M ⊓ N) ≤ rkLead M s N + rkLead N t M := by
  refine ge_of_tendsto ((tendsto_rkLead M N s).add_const _) (eventually_nhdsWithin_of_forall fun u (k : s < u) => ?_)
  have l : -t ≤ u := by linarith
  have a := le_mul_rkLead N M (neg_le_neg l); have e := len_inf_twist_add_swap M N l
  rw [neg_neg] at a e; nlinarith [le_mul_rkLead M N l]

theorem tendsto_rkLead_atBot (M Y : K.Mod ι) : Tendsto (rkLead M · Y) atBot (𝓝 (exc (core Y ⊓ span M) (core M))) := by
  have a := (tendsto_rkLead_atTop Y M).const_sub (freeRk (M ⊓ Y))
  rw [show freeRk (M ⊓ Y) - _ = exc (core Y ⊓ span M) (core M) by
    simp [excess_eq_rank_sub_rank_inf₂, freeRk, inf_assoc, inf_comm (core Y), inf_le_of_left_le]] at a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (a.comp tendsto_neg_atBot_atTop) (a.comp (tendsto_atTop_add_const_right _ (-1) tendsto_neg_atBot_atTop))
    (fun _ => sub_le_iff_le_add.2 (le_rkLead_add_swap M Y (by simp))) fun _ => le_sub_iff_add_le.2 (rkLead_add_swap_le M Y (by simp))

theorem tendsto_rkLead_left (M N : K.Mod ι) (s : ℝ) : Tendsto (rkLead M · N) (𝓝[<] s) (𝓝 (freeRk (M ⊓ N) - rkLead N (-s) M)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (((tendsto_rkLead N M (-s)).comp tendsto_neg_nhdsLT).const_sub _) tendsto_const_nhds
    (.of_forall fun _ => sub_le_iff_le_add.2 (le_rkLead_add_swap M N (by simp)))
    (eventually_nhdsWithin_of_forall fun _ h => le_sub_iff_add_le.2 (rkLead_add_swap_le M N (by simpa using h)))

theorem tendsto_lead_atBot (Y : K.Mod ι) : Tendsto (fun t => rk (lead t Y)) atBot (𝓝 (rk (core Y))) := by simpa using tendsto_rkLead_atBot (ball 0) Y

theorem rkLead_anti (l : M ≤ N) (t : ℝ) (Y : K.Mod ι) (w : N ≲ M := by within) : rkLead N t Y ≤ rkLead M t Y := by
  have a := le_of_tendsto_of_tendsto' (tendsto_rkLead_left Y M (-t)) (tendsto_rkLead_left Y N (-t)) fun _ => rkLead_mono Y le_rfl l
  rwa [Comm.freeRk_eq (M := Y ⊓ M) (N := Y ⊓ N) (by within), neg_neg, sub_le_sub_iff_left] at a

theorem rkLead_le_of_twist_le (M : K.Mod ι) (l : twist s Y ≤ Z) (t : ℝ) : rkLead M t Y ≤ rkLead M (t + s) Z := by
  simpa using rkLead_mono M (le_refl (t + s)) l

theorem rkLead_le_add_excess (M : K.Mod ι) {A : K.Sub ι} (l : Y ⊓ sub A ≤ Z) (t : ℝ) : rkLead M t Y ≤ rkLead M t Z + exc (span Y) A := by
  refine ge_of_tendsto ((tendsto_rkLead M Z t).add_const _) (eventually_nhdsWithin_of_forall fun u (h : t < u) => ?_)
  have p := sub_pos.2 h
  rw [← mul_le_mul_iff_right₀ p, mul_add]
  refine (mul_rkLead_le M Y h.le).trans ((len_le_add_of_inf A p.le (by simp)).trans (add_le_add ?_ (by gcongr; simp)))
  exact (len_mono_left (by grw [inf_right_comm, l]) _).trans (le_mul_rkLead M Z h.le)

theorem rkLead_le_add_rk (M : K.Mod ι) {A : K.Sub ι} (l : Y ≤ Z ⊔ sub A) (t : ℝ) : rkLead M t Y ≤ rkLead M t Z + rk A := by
  set P := twist t M ⊓ (Z ⊔ sub A)
  have e : (P ⊔ Z) ⊓ sub A ⊔ Z = P ⊔ Z := by rw [inf_sup_assoc_of_le _ le_sup_right]; simp [P, sup_comm]
  have a := gens_sup_le (twist t M) P Z
  have b := gens_le_rk ((P ⊔ Z) ⊓ sub A) Z
  rw [← gens_sup, e, gens_sup] at b
  rw [sup_inf_self] at a
  grw [b, gens_anti _ (show twist t M ⊓ Y ≤ P ⊔ Z from le_sup_of_le_left (inf_le_inf_left _ l)), gens_inf, Hom.map_inf, inf_le_right, span_sub] at a
  unfold rkLead; linarith

end RankTwoForms.ValuedField
