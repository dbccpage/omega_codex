import Gln.GaussianModel.Foundations.Zeros.Crossings.TwistInvariance
import Gln.GaussianModel.Foundations.Zeros.CrossingMeasure

noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square Sheaf Metric
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {A A' B₁ B₂ B' P' P : Z → ℝ} [C.Wide] [C.Subadditive] [C.Flat]

theorem Crossing.plain (h : Crossing C 0 B' P) (H : Factor C) (m : mass (0 + B' + P) < H.width) :
    sat (sheaf (H.K B') ⊔ sheaf (H.K P)) = ⊤ ∧ H.width * height (sheaf (H.K B') ⊔ sheaf (H.K P)) = C.cross 0 B' P ∧
      H.width * (1 - rk (H.K B')) = mass B' := by
  refine ⟨by simpa [cr, H.T_width] using h.saturation_crossing H m le_rfl, by simpa [cr, H.T_width] using h.length_crossing H m le_rfl, ?_⟩
  have := h.masses; simp only [zero_add] at this m
  rw [mul_sub, H.rk_K h.2.profile, max_eq_left (by linarith)]; ring

theorem Crossing.key (h : Crossing C A B₁ B₂) (a' : C.Fin A') (k : Crossing C 0 B' P) (p' : C.Fin P') (f₁ : Fits C.box P' B' B₁)
    (f₂ : Fits C.box P P' (Z.adj B₂)) {F H : Factor C} (d : Disjoint H.sites F.sites) (m : mass (A + B₁ + B₂) < F.width)
    (m' : mass (0 + B' + P) < H.width) : (1 - rk (H.K B')) * C.cross A' B₁ B₂ + F.width *
      Sheaf.len (sheaf (F.K A ⊓ F.T F.width) ⊓ (cr F A B₁ B₂ F.width ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P)))) (cr F A B₁ B₂ F.width ⊔ sheaf (H.K B')) ≤
        (1 - rk (H.K B')) * C.cross A B₁ B₂ := by
  have top := (k.plain H m').1
  have h' : Crossing C A' B₁ B₂ := { h with twist := a' }
  have ms {A} (a : C.Fin A) : mass (A + B₁ + B₂) = mass A + mass B₁ + mass B₂ := by
    rw [mass_add (a.profile.add h.2.profile) h.3.profile, mass_add a.profile h.2.profile]
  have := mass_nonneg h.2.profile; have := mass_nonneg h.3.profile
  have eq {A} (h : Crossing C A B₁ B₂) {F : Factor C} (d : Disjoint H.sites F.sites) {w} (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) :
      F.width * Sheaf.len (sheaf (F.K A ⊓ F.T w)) (cr F A B₁ B₂ w ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) +
        F.width * Sheaf.len (cr F A B₁ B₂ w) (sheaf (H.K B') ⊔ sheaf (H.K P)) = (w - mass A) * height (sheaf (H.K B') ⊔ sheaf (H.K P)) := by
    rw [← mul_add, ← len_sup_eq, sup_eq_left.2 (le_sheaf (F.bundle_kernel_inf_truncation h.1 l).1 (h.saturation_crossing F m l).le), len_sheaf H.sites (F.bundle_kernel_inf_truncation h.1 l).1 top,
      ← mul_assoc, F.rk_K_T h.1.profile l, max_eq_left (by linarith [ms h.1])]
  have e := len_inf_eq (sheaf (F.K A ⊓ F.T F.width)) (cr F A B₁ B₂ F.width ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) (cr F A B₁ B₂ F.width ⊔ sheaf (H.K B'))
  rw [inf_of_le_right (sup_le_sup_left (le_sup_left (a := sheaf (H.K B')) (b := sheaf (H.K P))) (cr F A B₁ B₂ F.width)), len_sup_sheaf F.sites (H.bundle_kernel_of_finite k.2) ((sat_sheaf_le _).trans (h.saturation_crossing F m le_rfl).ge)] at e
  rw [← h.length_crossing F m le_rfl]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have lt : mass (A' + B₁ + B₂) < mass A' + (F.width - mass A) := by linarith [ms a', ms h.1]
  obtain ⟨F', le, d₁, d₂, l⟩ := ((h'.le_len k.2 p' k.3 f₁ f₂ H lt hε).and ((wide_disjoint F.countable).and
    ((wide_disjoint H.countable).and (wide_gt (mass A' + (F.width - mass A)))))).exists
  have t := Cross.twist (w := F.width - mass A) d₁ d d₂ k.2 k.3 top h.1 a' h.2 h.3 (by linarith [ms h.1]) (by simp) l.le
  rw [add_sub_cancel] at t
  linarith [eq h d m le_rfl, eq h' d₂ lt l.le, congrArg (F.width * ·) e]

instance : C.Spreads where
  out F {A B₁ B₂ B' P' P Y} a b₁ b₂ b' p' p z z' f₁ f₂ m y lo hi := by
    have h : Crossing C A B₁ B₂ := ⟨a, b₁, b₂, z⟩; have k : Crossing C 0 B' P := ⟨.zero, b', p, z'⟩
    obtain ⟨H, d, oY, m'⟩ := ((wide_disjoint F.countable).and ((wide_off Y).and (wide_gt (C := C) (mass (0 + B' + P))))).exists
    obtain ⟨top, e₁, e₂⟩ := k.plain H m'
    have key := nonpos_of_mul_nonpos_right ((add_le_iff_nonpos_right _).1 (h.key a k p' f₁ f₂ d.symm m m')) F.width_pos
    have s := h.saturation_crossing F m le_rfl; have i := h.inf_K F F.width
    simp only [cr, F.T_width, inf_top_eq] at key s i
    have sY := (sat_sheaf_le Y).trans (hi.trans s.ge)
    have key := le_of_len_le ((Lax.mono _ inf_le_left).trans ((sat_sheaf_le _).trans (s.ge.trans (Lax.mono _ le_sup_left)))) key
    have e := len_sup_eq (sheaf Y) (sheaf (F.K (A + B₁))) (sheaf (H.K B') ⊔ sheaf (H.K P))
    rw [sup_eq_left.2 (sheaf_mono y lo), len_sheaf H.sites y top, len_sheaf H.sites (F.bundle_kernel_of_finite h.fin₁) top] at e
    have le : Sheaf.len (sheaf Y) (sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)) ⊔ sheaf (H.K B')) ≤
        Sheaf.len (sheaf Y) (sheaf (F.K (A + B₁)) ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) := by
      rw [← len_self_inf _ (_ ⊔ (_ ⊔ _))]
      exact len_mono le_rfl ((inf_le_inf (sheaf_mono (F.bundle_kernel_of_finite a) hi) (sup_le_sup_right le_sup_left _)).trans key) (by rw [Hom.map_inf, Hom.map_sup, top]; simp)
    rw [len_sup_sheaf H.sitesᶜ (H.bundle_kernel_of_finite b') sY (o := by rw [compl_compl]; member), Sheaf.len, ← sup_assoc, sup_eq_left.2 (sheaf_mono y lo),
      height_sheaf_sup (F.bundle_kernel_of_finite h.fin₁) (F.bundle_kernel_of_finite h.fin₂), height_sheaf_sup y (F.bundle_kernel_of_finite h.fin₂), i] at le
    rw [← e₁, ← e₂]; linarith [mul_le_mul_of_nonneg_left le H.width_pos.le, congrArg (H.width * ·) e]

variable (C) in
theorem exists_box_eq_zero (a : ℝ) : ∃ c > 0, C.box c a a = 0 := by
  obtain ⟨b, p, z⟩ := C.box_eq_zero one_half_lt_one
  obtain ⟨c, q, l, l'⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (2 * a)).and (eventually_ge_atTop (a / b)))).exists
  exact ⟨c, q, C.box_le (mul_one c).le (show a ≤ c * (1 / 2) by linarith) ((div_le_iff₀ p).1 l') (by rw [C.isEven.smul q zero_le_one one_half_pos.le p.le, z, mul_zero])⟩

variable [C.Cancels] [C.Composes]

theorem exists_tame_fits (p : IsOpenProfile B₁) (q : IsOpenProfile B₂) {K : Set Z} (c : IsClosed K) (h : ∀ x ∈ tsupport B₁, ∀ y ∈ tsupport B₂, x * y⁻¹ ∉ K) :
    ∃ P, C.Fin P ∧ tsupport P ⊆ Kᶜ ∧ Fits C.box P B₁ B₂ := by
  obtain ⟨P, t, s, one⟩ := C.energy.exists_one_le (IsCompact.mul p.4 (IsCompact.inv q.4)) c.isOpen_compl
    (by rintro _ ⟨x, hx, y, hy, rfl⟩; simpa using h x hx _ hy)
  obtain ⟨a, ha⟩ := p.3; obtain ⟨b, hb⟩ := q.3
  obtain ⟨e, he⟩ := ((IsCompact.mul p.4 (IsCompact.inv q.4)).image ((Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne').mul_const b)).bddAbove
  obtain ⟨r, pos, z⟩ := exists_box_eq_zero C (max a e)
  refine ⟨r • P, (t.smul pos.le).1, ((t.within s).smul pos.le).4, fun σ ϑ => ?_⟩
  by_cases x : B₁ (σ * ϑ) = 0; simp [x]
  by_cases y : B₂ ϑ = 0; simp [y]
  have m : σ ∈ tsupport B₁ * (tsupport B₂)⁻¹ := ⟨_, subset_tsupport B₁ x, ϑ⁻¹, by simpa using subset_tsupport B₂ y, by simp⟩
  exact C.box_le (le_mul_of_one_le_right pos.le (one σ m)) (le_max_of_le_left (ha ⟨_, rfl⟩))
    (le_max_of_le_right ((mul_le_mul_of_nonneg_left (hb ⟨_, rfl⟩) (inv_pos.2 (Z.exp_pos σ)).le).trans (he ⟨σ, m, rfl⟩))) z

theorem inf_eq_zero (p : 0 ≤ B₁) (q : 0 ≤ B₂) (d : Disjoint (tsupport B₁) (tsupport B₂)) : B₁ ⊓ B₂ = 0 := funext fun z => by
  rcases Zeros.eq_zero_or_of_disjoint d z with h | h <;> simp [h]; exacts [q z, p z]

theorem cross_le (a : C.Fin A) (a' : C.Fin A') (b₁ : C.Fin B₁) (b₂ : C.Fin B₂) (d : Disjoint (tsupport B₁) (tsupport B₂)) :
    C.cross A' B₁ B₂ ≤ C.cross A B₁ B₂ := by
  have k₁ : IsCompact (tsupport B₁) := b₁.1.4; have k₂ : IsCompact (tsupport (Z.adj B₂)) := b₂.adj.1.4
  obtain ⟨r, pos, hr⟩ := nhds_basis_closedBall.mem_iff.1 ((k₂.mul k₁).inv.isClosed.compl_mem_nhds (x := 1) fun ⟨x, hx, y, hy, e⟩ => by
    have : x ∈ tsupport (B₂ ∘ Homeomorph.inv Z) := tsupport_mul_subset_right hx
    rw [tsupport_comp_eq_preimage] at this
    exact d.notMem_of_mem_left hy (inv_eq_of_mul_eq_one_right (e.trans inv_one) ▸ this))
  have k := isCompact_closedBall (1 : Z) r
  obtain ⟨B', b', c, one, s⟩ := C.energy.bump (inter_mem (closedBall_mem_nhds 1 pos) (((k.mul k₂).mul k₁).isClosed.compl_mem_nhds (by
    rw [mul_assoc]; rintro ⟨x, hx, y, hy, e⟩; exact hr hx (by rwa [Set.mem_inv, inv_eq_of_mul_eq_one_right e]))))
  have b' : C.Fin B' := b'
  obtain ⟨P', p', s', f₁⟩ := exists_tame_fits (C := C) b'.1 b₁.1 (k.mul k₂).isClosed fun x hx y hy m => (s hx).2 ⟨_, m, y, hy, by simp⟩
  obtain ⟨P, p, s'', f₂⟩ := exists_tame_fits (C := C) p'.1 b₂.adj.1 k.isClosed fun x hx y hy m => s' hx ⟨_, m, y, hy, by simp⟩
  have h : Crossing C A B₁ B₂ := ⟨a, b₁, b₂, inf_eq_zero b₁.1.1 b₂.1.1 d⟩
  have k : Crossing C 0 B' P := ⟨.zero, b', p, inf_eq_zero b'.1.1 p.1.1 (Set.disjoint_left.2 fun x m m' => s'' m' (s m).1)⟩
  obtain ⟨H, m'⟩ := (wide_gt (C := C) (mass (0 + B' + P))).exists
  obtain ⟨F, d, m⟩ := ((wide_disjoint H.countable).and (wide_gt (C := C) (mass (A + B₁ + B₂)))).exists
  refine le_of_mul_le_mul_left (le_of_add_le_of_nonneg_left (h.key a' k p' f₁ f₂ d m m') (mul_nonneg F.width_pos.le (len_nonneg ?_)))
    (pos_of_mul_pos_right ((mass_pos b'.profile c one).trans_eq (k.plain H m').2.2.symm) H.width_pos.le)
  exact (Lax.mono _ inf_le_left).trans ((sat_sheaf_le _).trans ((h.saturation_crossing F m le_rfl).ge.trans (Lax.mono _ le_sup_left)))

variable (C) in
theorem exists_crosses : ∃ κ, C.energy.Crosses κ := C.energy.exists_crosses fun _ _ _ a b c d =>
  (cross_le (C := C) .zero a.1 b.1 c.1 d).antisymm (cross_le (C := C) a.1 .zero b.1 c.1 d)

end GaussianFoundations.Cross
