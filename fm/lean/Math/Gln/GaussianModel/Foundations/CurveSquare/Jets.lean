import Gln.GaussianModel.Foundations.CurveSquare.Volume

noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {A X Y Q : L.Sub Unit} {α φ ψ : Z → ℝ} {c h t w w' δ ε : ℝ}

theorem inf_sup_indep (i : Indep X Q) (j : Indep Y Q) : X ⊓ Y ⊔ Q = (X ⊔ Q) ⊓ (Y ⊔ Q) := by simpa using inf_sup_pow i j

namespace Square
variable (C)

structure Diagonal (δ : ℝ) (α : Z → ℝ) : Prop where
  thin : Thin δ 1 α
  fin : C.Fin α
  continuous : Continuous α
  adj : Z.adj α = α
  pos : 0 < α 1
  E_le : C.E α ≤ δ * mass α

def thin : Filter (Z → ℝ) := ⨅ δ > 0, 𝓟 {α | C.Diagonal δ α}

variable {C}

theorem Diagonal.mass_pos (d : C.Diagonal δ α) : 0 < mass α := Rules.mass_pos d.1.1 d.continuous d.pos
theorem Diagonal.comass (d : C.Diagonal δ α) : comass α = mass α := by rw [← mass_adj, d.adj]
theorem Diagonal.mono (d : C.Diagonal δ α) (l : δ ≤ ε) : C.Diagonal ε α :=
  { d with thin := d.thin.mono l, E_le := d.E_le.trans (mul_le_mul_of_nonneg_right l d.mass_pos.le) }

variable (C)

theorem hasBasis_thin : C.thin.HasBasis (0 < ·) fun δ => {α | C.Diagonal δ α} :=
  hasBasis_biInf_principal' (fun a p b q => ⟨min a b, lt_min p q, fun _ d => Diagonal.mono d (min_le_left ..),
    fun _ d => Diagonal.mono d (min_le_right ..)⟩) ⟨1, one_pos⟩

theorem eventually_diagonal (p : 0 < δ) : ∀ᶠ α in C.thin, C.Diagonal δ α := C.hasBasis_thin.mem_of_mem p

theorem eventually_mass_le (p : 0 < ε) : ∀ᶠ α in C.thin, mass α ≤ ε :=
  (Thin.mass_le Z p).elim fun _ h => (C.eventually_diagonal h.1).mono fun α d => h.2 1 α d.1

theorem on_tr {S} (a : C.Alg A) (o : On S A) (u : Z) : On S (C.tr u A) :=
  Exists.imp (fun _ k => ⟨k.1, k.2.1, fun g hg => by rw [← C.tr_perm u g a, k.2.2 g hg]⟩) o

variable [C.Wide]

theorem exists_diagonal (p : 0 < δ) : ∃ ψ, ∀ᶠ h : ℝ in 𝓝[>] 0, C.Diagonal δ (h • ψ) := by
  obtain ⟨ψ, b, pr, co, s, one, near⟩ := C.exists_bump p
  have o := IsOpenProfile.of_continuous pr co
  obtain ⟨m, hm⟩ := o.bdd
  have k (c : ℝ) {e : ℝ} (p : 0 < e) : ∀ᶠ h in 𝓝[>] 0, h * c ≤ e :=
    nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const p)
  use ψ
  filter_upwards [self_mem_nhdsWithin, k m p, k (C.genus + mass ψ ^ 2) (mul_pos p (mass_pos pr co one))] with h (q : 0 < h) l l'
  have f := fin_bump b o s q 1
  rw [shift_one, exp_one] at f
  exact ⟨⟨pr.smul q.le, fun σ => (mul_le_mul_of_nonneg_left (hm ⟨σ, rfl⟩) q.le).trans l, fun n => near _ (right_ne_zero_of_mul n)⟩, f.1,
    co.const_smul h, by rw [adj_smul, s], mul_pos q one, by rw [mass_smul]; nlinarith [f.2]⟩

theorem frequently_thin (p : 0 < c) : ∃ᶠ α in C.thin, ∃ n : ℕ, n * mass α = c := by
  refine C.hasBasis_thin.frequently_iff.2 fun δ q => ?_
  obtain ⟨ψ, k⟩ := C.exists_diagonal q
  have m : 0 < mass ψ := (k.and self_mem_nhdsWithin).exists.elim fun _ h => pos_of_mul_pos_right (mass_smul (φ := ψ) ▸ h.1.mass_pos) (le_of_lt h.2)
  have t : Tendsto (fun n : ℕ => c / mass ψ / n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_const_div_atTop_nhds_zero_nat _, (eventually_gt_atTop 0).mono fun n _ => Set.mem_Ioi.2 (by positivity)⟩
  obtain ⟨n, d, _⟩ := ((t.eventually k).and (eventually_gt_atTop 0)).exists
  exact ⟨_, d, n, by rw [mass_smul]; field_simp⟩

instance : C.thin.NeBot := (frequently_true_iff_neBot _).1 ((C.frequently_thin one_pos).mono fun _ _ => trivial)

theorem exists_within_comass (p : 0 < w) (l : w' < w) :
    ∃ χ ψ, C.Fin ψ ∧ Within χ ψ ∧ w' < comass χ ∧ comass ψ < w := by
  obtain ⟨b, -, pr, co, s, one, -⟩ := C.exists_bump one_pos
  obtain ⟨c, l, l'⟩ := exists_between (max_lt p l)
  rw [max_lt_iff] at l
  have m := mass_pos pr co one
  have o := (IsOpenProfile.of_continuous pr co).smul (div_pos l.1 m).le
  have e : comass ((c / mass b) • b) = c := by rw [comass_smul, ← mass_adj, s]; field_simp
  obtain ⟨χ, i, -, k⟩ := o.exists_within (sub_pos.2 l.2)
  obtain ⟨ψ, el, i₁, i₂⟩ := C.exists_elementary i o
  exact ⟨χ, ψ, el.fin, i₁, by linarith, by linarith [comass_mono i₂.1 o.profile (i₂.le o)]⟩

end Square

variable [C.Wide]

namespace Factor
variable (F : Factor C)

omit [C.Wide] in
theorem rk_jets (p : IsProfile α) (m : mass α ≤ w) (l : w ≤ F.width) : rk (F.T w) - rk (F.K α ⊓ F.T w) = mass α / F.width := by
  rw [eq_div_iff F.width_pos.ne', mul_comm, mul_sub, F.rk_T l, F.rk_K_T p l]; simp [m, (mass_nonneg p).trans m]

omit [C.Wide] in
theorem subq_K_inf_T (b : Bdl (F.K α)) (w : ℝ) : IsSubbundlePair (F.K α ⊓ F.T w) (F.T w) := ⟨by member, by member, inf_le_right⟩

theorem slopesGe_jets (p : 0 < w) (l : w ≤ F.width) (l' : w' < w) :
    ∃ δ > 0, ∀ u α, Thin δ u α → Bdl (F.K α) → SlopesGe 0 (F.K α ⊓ F.T w) (F.T w) (Z.exp u * w') := by
  obtain ⟨χ, ψ, fin, i, lχ, lψ⟩ := C.exists_within_comass p l'
  obtain ⟨δ', q', small⟩ := Thin.mass_le Z (sub_pos.2 lψ)
  obtain ⟨δ, q, lead⟩ := leading C i.adj fin.1.adj
  refine ⟨min δ δ', by positivity, fun u α thin b => ?_⟩
  replace small := small u α (thin.mono (min_le_right ..))
  have s := F.subq_K_inf_T b w
  have s' := subquotient_step_right s (Z.exp u * w'); have le := le_step s (Z.exp u * w'); have low := slopesLe_step s (Z.exp u * w')
  have o := on_step (S := F.sites) s (by member) (by member) (Z.exp u * w')
  rw [← step_eq_right s]
  generalize step (F.K α ⊓ F.T w) (F.T w) (Z.exp u * w') = X at *
  refine F.eq_of_le s'.3 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨G, wide, d⟩ := C.exists_factor F.countable (max (mass ψ) ((mass α * mass ψ + C.E ψ) / ε))
  rw [max_le_iff, div_le_iff₀ hε] at wide
  obtain ⟨D, e⟩ : ∃ D, D = F.Γ (G.K ψ) ⊓ F.T w := ⟨_, rfl⟩
  have n : Neutral D := by rw [e]; member
  have k : D ≤ X ⊔ G.K (Z.shift u χ) := by
    have := lead d (thin.mono (min_le_left ..)) .zero .zero
    simp only [K_zero, inf_top_eq, zero_add, adj_adj, ← symm d.symm fin.1] at this
    grw [← le, inf_sup_indep F.indep F.indep, e]; order
  replace k := SmoothingHypothesisPrice.h0_le C.prices s' F.indep F.indep le_sup_left (sup_le s'.3 (e.trans_le inf_le_right)) (sup_le le_sup_left k)
    (-(Z.exp u * w')) (comass (Z.shift u χ))
  rw [low.h0_eq s' (by simp), G.h0_K_comass (i.isOpen.shift u), comass_shift] at k
  replace k := (le_h0' (Bdl.sup s'.1 n.1) le_sup_left le_rfl _).trans k
  replace k : D ≤ X := sup_eq_left.1 (eq_of_le_of_rk_le le_sup_left (by
    nlinarith [ht_sup_neutral s'.1 n, mul_lt_mul_of_pos_left lχ (Z.exp_pos u)])).symm
  replace k := mul_le_mul_of_nonneg_left (excess_mono₃ k (le_refl (F.K α ⊓ F.T w))) F.width_pos.le
  rw [excess_of_ge₂ le, excess_eq_rank_sub_rank_inf₂, e, ← inf_inf_distrib_right, mul_sub, F.rk_Γ_T (G.K ψ) l, F.rk_Γ_K (G.K ψ) thin.1 l] at k
  have h₁ := fin.le_V wide.1 lψ.le
  have h₂ := C.V_le fin.1 G.width (w - mass α)
  rw [max_eq_left (by linarith [wide.1]), max_eq_left (by linarith)] at h₂
  rw [← G.h0_K fin.1] at h₁ h₂
  have r := (eq_div_iff F.width_pos.ne').1 (F.rk_jets thin.1 (by linarith [comass_nonneg fin.profile]) l)
  have : mass α - ε ≤ h0 ⊥ (G.K ψ) w - h0 ⊥ (G.K ψ) (w - mass α) := le_of_mul_le_mul_left (by linarith [wide.2]) G.width_pos
  linarith

theorem jets_shift (p : 0 < w) (l : w ≤ F.width) (hε : 0 < ε) (u : Z) : ∃ δ > 0, ∀ α, Thin δ u α → C.Fin α → comass α ≤ Z.exp u * mass α →
    C.E α ≤ δ * mass α → mass α ≤ w ∧ SlopesGe 0 (F.K α ⊓ F.T w) (F.T w) (Z.exp u * w - ε) ∧
      h0 (F.K α ⊓ F.T w) (F.T w) (-(Z.exp u * w)) ≤ ε * (mass α / F.width) := by
  have e := Z.exp_pos u
  obtain ⟨δ, q, k⟩ := F.slopesGe_jets p l (sub_lt_self w (div_pos (half_pos hε) e))
  obtain ⟨δ', q', small⟩ := Thin.mass_le Z p
  refine ⟨min (min δ δ') (ε / 2), by positivity, fun α thin fin co en => ?_⟩
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite fin) w
  replace small := small u α (thin.mono (by simp))
  replace k := k u α (thin.mono (by simp)) (F.bundle_kernel_of_finite fin)
  rw [mul_sub, mul_div_cancel₀ _ e.ne'] at k
  refine ⟨small, k.mono (by linarith), (h0_mono s (by linarith : _ ≤ -(Z.exp u * w - ε / 2))).trans ?_⟩
  have b := (F.bundle_kernel_inf_truncation fin l).2
  have m := mass_nonneg thin.1
  grw [min_le_right] at en
  rw [max_eq_left (by linarith)] at b
  rw [k.h0_eq s (by simp), F.rk_jets thin.1 small l, ht_T, ← mul_le_mul_iff_right₀ F.width_pos, mul_add, mul_left_comm, mul_left_comm _ ε,
    mul_div_cancel₀ _ F.width_pos.ne']
  nlinarith [comass_nonneg thin.1]

theorem jets (p : 0 < w) (l : w ≤ F.width) (hε : 0 < ε) : ∀ᶠ α in C.thin, mass α ≤ w ∧ SlopesGe 0 (F.K α ⊓ F.T w) (F.T w) (w - ε) ∧
    h0 (F.K α ⊓ F.T w) (F.T w) (-w) ≤ ε * (mass α / F.width) :=
  (F.jets_shift p l hε 1).elim fun _ k => (C.eventually_diagonal k.1).mono fun α d => by
    simpa using k.2 α d.thin d.fin (by simp [d.comass]) d.E_le

omit [C.Wide] in
theorem excess_jets_le₃ (N) (o : On F.sitesᶜ A := by member) : exc (F.K α ⊓ F.T w ⊔ N ⊓ F.T w) (F.K α ⊓ F.T w ⊔ A) ≤ exc N (F.K α ⊔ A) := by
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 le_sup_left, zero_add, inf_sup_indep F.indep F.indep]
  exact (excess_inf_inf ..).trans (by simp [excess_eq_zero₂.2 le_sup_left])

end Factor

namespace Square

theorem h0_tr (a : C.Alg A) (u : Z) (w : ℝ) : h0 ⊥ (C.tr u A) (Z.exp u * w) = Z.exp u * h0 ⊥ A w := by
  suffices k : ∀ {A : L.Sub Unit}, C.Alg A → ∀ u w, Z.exp u * h0 ⊥ A w ≤ h0 ⊥ (C.tr u A) (Z.exp u * w) from
    le_antisymm (by simpa [C.tr_tr _ _ a, C.tr_one a, (Z.exp_pos u).ne', inv_mul_le_iff₀ (Z.exp_pos u)] using k (C.alg_tr u a) u⁻¹ (Z.exp u * w)) (k a u w)
  clear! A u w
  intro A a u w
  obtain p | p := le_or_gt w 0
  · simp [h0_of_nonpos A p]
  have e := Z.exp_pos u
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, final⟩ := exists_pos_mul_lt hη (3 + Z.exp u)
  obtain ⟨S, c, o⟩ := exists_on A
  obtain ⟨F, l, d⟩ := C.exists_factor c w
  replace o := On.compl o d.symm
  have o' := C.on_tr a o u
  have k := F.width_pos
  obtain ⟨b, hb, near⟩ := SmoothingHypothesisPrice.near C.prices (C.tr u A) (Z.exp u * w) hε
  obtain ⟨δ₁, p₁, values⟩ := F.values a o (ε / F.width / b) (by positivity)
  obtain ⟨δ₂, p₂, jets⟩ := F.jets_shift p l hε u
  obtain ⟨δ₃, p₃, small⟩ := Thin.mass_le Z hε
  obtain ⟨α, thin, fin, co, m, en⟩ : ∃ α, Thin (min δ₁ (min δ₂ δ₃)) u α ∧ C.Fin α ∧ comass α = Z.exp u * mass α ∧ 0 < mass α ∧ C.E α ≤ δ₂ * mass α := by
    have p : 0 < min δ₁ (min δ₂ δ₃) := by positivity
    obtain ⟨ψ, b, pr, co, s, one, near⟩ := C.exists_bump p
    have o := IsOpenProfile.of_continuous pr co
    obtain ⟨M, hM⟩ := o.bdd
    have m := mass_pos pr co one
    have k (c : ℝ) {e : ℝ} (p : 0 < e) : ∀ᶠ h in 𝓝 0, h * c ≤ e := ((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const p
    obtain ⟨h, q, l, l'⟩ := ((k M p).and (k (Z.exp u * (C.genus + mass ψ ^ 2)) (mul_pos p₂ m))).exists_gt
    have f := fin_bump b o s q u
    refine ⟨h • Z.shift u ψ, ?_, f.1, by rw [comass_smul, comass_shift, ← mass_adj, s]; simp; ring, by simp; positivity, by simp; nlinarith [f.2]⟩
    simpa [shift_smul] using Thin.shift ⟨pr.smul q.le, fun σ => (mul_le_mul_of_nonneg_left (hM ⟨σ, rfl⟩) q.le).trans l, fun n => near _ (right_ne_zero_of_mul n)⟩ u
  obtain ⟨mw, -, jets⟩ := jets α (thin.mono (by simp)) fin co.le en
  replace small := small u α (thin.mono (by simp))
  replace values := values _ ((mul_inv_cancel u ▸ thin.shift u⁻¹).mono (min_le_left ..))
  rw [← (C.tr u).exc_apply_apply (by member) (by member), (C.tr u).map_sup (by member) a, C.tr_const u (F.const_Γ A), F.tr_K (thin.1.shift _), shift_shift,
    inv_mul_cancel, shift_one, mass_shift] at values
  replace values : b * exc (F.K α ⊓ F.T w ⊔ F.Γ A ⊓ F.T w) (F.K α ⊓ F.T w ⊔ C.tr u A) ≤ ε * (mass α / F.width) := by
    grw [F.excess_jets_le₃ (F.Γ A), values]; apply le_of_eq; field_simp
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite fin) w
  have n : Neutral (F.Γ A ⊓ F.T w) := by member
  replace near := (le_h0' (Bdl.sup s.1 n.1) le_sup_left le_rfl _).trans (near s F.indep F.indep le_sup_left (by simp) (-(Z.exp u * w)))
  have low := F.comass_mul_le fin.1 (Bdl.inf s.1 n.1) (by order)
  have r := F.rk_Γ_K A thin.1 l
  rw [inf_inf_distrib_right, inf_comm, mul_comm, ← eq_div_iff k.ne'] at r
  rw [r, co] at low; rw [F.rk_jets thin.1 mw l] at near
  have : Z.exp u * h0 ⊥ A (w - mass α) ≤ h0 ⊥ (C.tr u A) (Z.exp u * w) + 3 * ε :=
    le_of_mul_le_mul_left (by have := ht_sup_add_inf s.1 n.1; linear_combination low + near + values + jets + this + n.2) (div_pos m k)
  have h : h0 ⊥ A w ≤ h0 ⊥ A (w - mass α) + ε := by nlinarith [h0_le_add' A (sub_le_self w m.le), rk_le_one A]
  nlinarith

theorem ht_tr (a : C.Alg A) (b : Bdl A) (u : Z) : Bdl (C.tr u A) ∧ ht (C.tr u A) = Z.exp u * ht A := by
  have e := Z.exp_pos u
  have t : Tendsto (fun w => w * rk (C.tr u A) - h0 ⊥ (C.tr u A) w) atTop (𝓝 (Z.exp u * ht A)) :=
    (((tendsto_sub_h0 b).comp (tendsto_id.atTop_div_const e)).const_mul _).congr fun w => by
      simp only [Function.comp, id, mul_sub, ← h0_tr a, ← mul_assoc, mul_div_cancel₀ _ e.ne', (C.tr u).rk_eq a]
  have k := (subbundle_of_h0_bound (A := C.tr u A) ((t.eventually_le_const (lt_add_one _)).mono fun _ => sub_le_comm.1)).1
  exact ⟨k, tendsto_nhds_unique (tendsto_sub_h0 k) t⟩

theorem V_shift (o : IsOpenProfile ψ) (u : Z) (w w' : ℝ) : C.V (Z.shift u ψ) w (Z.exp u * w') = Z.exp u * C.V ψ w w' := by
  obtain ⟨F, l⟩ := C.exists_wide w
  rw [← F.h0_K_T o l, ← F.h0_K_T (o.shift u) l, mul_left_comm, ← C.h0_tr (by member), (C.tr u).map_inf (by member) (by member), F.tr_K o.profile,
    C.tr_const u (F.const_T w)]

theorem V_smul (o : IsOpenProfile ψ) (p : 0 < t) (w w' : ℝ) : C.V (t • ψ) (t * w) (t * w') = t ^ 2 * C.V ψ w w' := by
  obtain ⟨s, rfl⟩ : ∃ s, Z.exp (Z.real s) = t := ⟨Real.log t, by simp [Real.exp_log p]⟩
  have : Z.adj (Z.shift (Z.real s) (Z.adj (Z.shift (Z.real s) ψ))) = Z.exp (Z.real s) • ψ := by
    rw [adj_shift, adj_adj]; ext σ; simp [pullback, shift, Z.real_comm s σ]
  rw [← this, V_adj ((o.shift _).adj.shift _), V_shift (o.shift _).adj, V_adj (o.shift _), V_shift o]; ring

theorem defect_shift (o : IsOpenProfile ψ) (u : Z) (a a' : ℝ) : C.defect (Z.shift u ψ) a (Z.exp u * a') = Z.exp u * C.defect ψ a a' := by
  simp only [defect, mass_shift, comass_shift, ← mul_add, V_shift o]; ring

theorem defect_smul (o : IsOpenProfile ψ) (p : 0 < t) (a a' : ℝ) : C.defect (t • ψ) (t * a) (t * a') = t ^ 2 * C.defect ψ a a' := by
  simp only [defect, mass_smul, comass_smul, ← mul_add, V_smul o p]; ring

private theorem Fin.scale (f : C.Fin ψ) (o : IsOpenProfile φ) (p : 0 < h) (q : 0 < t) (r : 0 < c) (e : ∀ a a', C.defect φ (h * a) (t * a') = c * C.defect ψ a a') :
    C.Fin φ ∧ C.E φ = c * C.E ψ := by
  have k := fin_of_defect (C := C) (c := c * C.E ψ) o fun a ha a' ha' => by
    rw [← mul_div_cancel₀ a p.ne', ← mul_div_cancel₀ a' q.ne', e]; gcongr; apply f.defect_le <;> positivity
  refine ⟨k.1, k.2.antisymm ((le_div_iff₀' r).1 (E_le fun a ha a' ha' => ?_))⟩
  rw [le_div_iff₀' r, ← e]; apply k.1.defect_le <;> positivity

theorem Fin.shift (f : C.Fin ψ) (u : Z) : C.Fin (Z.shift u ψ) ∧ C.E (Z.shift u ψ) = Z.exp u * C.E ψ :=
  f.scale (f.1.shift u) one_pos (Z.exp_pos u) (Z.exp_pos u) (by simpa using defect_shift f.1 u)

@[simp] theorem E_zero : C.E 0 = 0 := by
  have := (Fin.zero.scale (C := C) .zero two_pos two_pos (pow_pos two_pos 2) (by simpa using C.defect_smul .zero two_pos)).2
  linarith

theorem Fin.smul (f : C.Fin ψ) (p : 0 ≤ t) : C.Fin (t • ψ) ∧ C.E (t • ψ) = t ^ 2 * C.E ψ :=
  p.eq_or_lt.elim (fun e => by simp [← e, Fin.zero]) fun q => f.scale (f.1.smul p) q q (by positivity) (defect_smul f.1 q)

end Square
end GaussianFoundations.Rules
