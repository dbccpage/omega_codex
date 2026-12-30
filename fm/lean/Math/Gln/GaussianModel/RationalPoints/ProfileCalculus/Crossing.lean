import Gln.GaussianModel.Foundations.Zeros.Crossings.Main

namespace GaussianFoundations.Cross.Crossing
open Filter Topology Rules Square Sheaf
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} [C.Wide] [C.Subadditive] [C.Flat] {A B U B' P' P : Z → ℝ} {s t w : ℝ}
  (h : Crossing C A B U) (k : Crossing C 0 B' P) (p' : C.Fin P') (f₁ : Fits C.box P' B B') (f₂ : Fits C.box U P' (Z.adj P))
include h k p' f₁ f₂

theorem le_ideal {F H : Factor C} (d : Disjoint H.sites F.sites) (m : mass (A + B + U) < w) (l : w ≤ F.width) (m' : mass (0 + B' + P) < H.width) :
    sheaf (F.K (A + U) ⊓ F.T w) ≤ sheaf (F.K (A + B) ⊓ F.T w) ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P)) := by
  have top := (k.plain H m').1
  have h' : Crossing C 0 B U := { h with twist := .zero }
  have ms {A} (a : C.Fin A) : mass (A + B + U) = mass A + mass B + mass U := by
    rw [mass_add (a.profile.add h.2.profile) h.3.profile, mass_add a.profile h.2.profile]
  have := mass_nonneg h.2.profile; have := mass_nonneg h.3.profile
  obtain ⟨v, rfl⟩ : ∃ v, w = mass A + v := ⟨w - mass A, by ring⟩
  have mv : mass (0 + B + U) < v := by linarith [ms h.1, ms h'.1, mass_zero (Z := Z)]
  obtain ⟨G, d₁, d₂, l'⟩ := ((wide_disjoint F.countable).and ((wide_disjoint H.countable).and (wide_gt (C := C) v))).exists
  have key := nonpos_of_mul_nonpos_right ((add_le_iff_nonpos_right _).1 (k.key .zero h' p' f₁ f₂ d₂.symm m' (mv.trans l'))) H.width_pos
  have tw := Cross.twist (w := v) d₁ d d₂ k.2 k.3 top h.1 .zero h.2 h.3 (by linarith [ms h.1]) l (by simpa using l'.le)
  have o := h'.onto G mv l'.le; have s := h'.saturation_crossing G mv l'.le
  simp only [cr, zero_add, Factor.K_zero, Factor.T_width, inf_top_eq, top_inf_eq, sheaf_top, mass_zero] at key tw o s
  have b := (F.bundle_kernel_inf_truncation h.fin₁ l).1
  have e₁ := len_sheaf H.sites (G.neutral_T v).1 top
  have e₂ := len_sheaf H.sites (G.bundle_kernel_of_finite h.2) top
  have e₃ := len_sheaf H.sites b top
  generalize sheaf (H.K B') ⊔ sheaf (H.K P) = I at *
  replace key := le_of_len_le (by simp [top]) key
  have le : sheaf (G.K B ⊓ G.T v) ⊔ sheaf (G.K U ⊓ G.T v) ⊔ I ≤ sheaf (G.K B) ⊔ I := by
    grw [sheaf_mono (G.bundle_kernel_of_finite h.2) (inf_le_left (b := G.T v)), sheaf_mono (G.bundle_kernel_of_finite h.3) (inf_le_left (b := G.T v)), sup_comm, key, sup_comm]
  have all : sheaf (G.T v) ⊔ (sheaf (G.K B) ⊔ I) = ⊤ := top_unique (o.trans (sup_le_sup_left (le_sup_right.trans (key.trans (sup_comm ..).le)) _))
  have low := len_mono (le_refl (sheaf (G.T v))) le (by simp [top])
  rw [← len_sup_self, all] at low
  have a₁ := len_sup_eq (sheaf (G.T v)) (sheaf (G.K B ⊓ G.T v) ⊔ sheaf (G.K U ⊓ G.T v)) I
  rw [sup_eq_left.2 (le_sheaf (G.neutral_T v).1 s.le)] at a₁
  have a₂ := len_sup_eq ⊤ (sheaf (G.K B)) I
  rw [top_sup_eq, top_len] at a₂
  rw [sup_comm, len_sup_eq] at tw
  have r₁ := (G.rk_T l'.le).trans (max_eq_left (by linarith [ms h.1]))
  have r₂ := (G.rk_K h.2.profile).trans (max_eq_left (by linarith [ms h.1]))
  have r₃ := F.rk_K_T h.fin₁.profile l
  rw [mass_add h.1.profile h.2.profile, max_eq_left (by linarith [ms h.1])] at r₃
  refine le_of_len_le (by simp [top]) (nonpos_of_mul_nonpos_right ?_ F.width_pos)
  have := G.width_pos
  linear_combination tw - F.width * e₃ + G.width * (e₁ - a₁ + low + a₂ + e₂) + height I * (r₁ + r₂ - r₃)

theorem slopesGe (F : Factor C) (m : mass (A + B + U) < w) (l : w ≤ F.width) (pos : 0 < mass B') (long : t * mass B' ≤ C.cross 0 B' P)
    (ge : SlopesGe 0 (F.K (A + B + U) ⊓ F.T w) (F.K (A + U) ⊓ F.T w) s) : SlopesGe 0 (F.K (A + B) ⊓ F.T w) (F.K A ⊓ F.T w) (s + t) := by
  refine slopesGe_zero.2 fun Y y lo hi => ?_
  obtain ⟨H, d, oY, m'⟩ := ((wide_disjoint F.countable).and ((wide_off Y).and (wide_gt (C := C) (mass (0 + B' + P))))).exists
  obtain ⟨top, e₁, e₂⟩ := k.plain H m'
  have a := (F.bundle_kernel_inf_truncation h.1 l).1; have u := (F.bundle_kernel_inf_truncation h.fin₂ l).1
  have le := (h.le_ideal k p' f₁ f₂ d.symm m l m').trans (sup_le_sup_right (sheaf_mono y lo) _)
  have sum := h.sup_K F m l
  have ua := le_sup_right.trans sum.le
  replace sum := (sup_le hi ua).antisymm (sum.ge.trans (sup_le_sup_right lo _))
  replace ge := slopesGe_zero.1 ge _ (Bdl.inf y u) ((h.inf_K F w).ge.trans (inf_le_inf_right _ lo)) inf_le_right
  have oA : On H.sitesᶜ (F.K A ⊓ F.T w) := by member
  have oU : On H.sitesᶜ (F.K (A + U) ⊓ F.T w) := by member
  generalize F.K A ⊓ F.T w = X, F.K (A + U) ⊓ F.T w = V at *
  have sat : sat (sheaf X) ≤ sat (sheaf Y ⊔ sheaf V) := by simp [a, y, u, sum]
  have e := len_sup_eq (sheaf X) (sheaf Y) (sheaf (H.K B') ⊔ sheaf (H.K P))
  rw [sup_eq_left.2 (sheaf_mono a hi), len_sheaf H.sites y top, len_sheaf H.sites a top] at e
  have low : Sheaf.len (sheaf X) (sheaf Y ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) ≤ Sheaf.len (sheaf X) (sheaf Y ⊔ sheaf V ⊔ sheaf (H.K B')) :=
    len_mono le_rfl (sup_le (sup_le le_sup_left le) (le_sup_of_le_right le_sup_left)) (sat.trans (Lax.mono _ le_sup_left))
  rw [len_sup_sheaf H.sitesᶜ (H.bundle_kernel_of_finite k.2) sat (o := by rw [compl_compl]; member), len_of_ge (sup_le (sheaf_mono a hi) (sheaf_mono a ua)),
    height_sheaf_sup y u, height_sheaf a] at low
  have r := sum ▸ rk_sup_add_inf Y V
  have := H.width_pos; have := sub_nonneg.2 (rk_mono hi)
  refine le_of_mul_le_mul_left ?_ pos
  linear_combination mass B' * (ge + s * r) + (rk X - rk Y) * (long - e₁) + H.width * (low + e) + (ht Y + ht V - ht (Y ⊓ V) - ht X) * e₂

end GaussianFoundations.Cross.Crossing
