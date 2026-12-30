import Gln.GaussianModel.Foundations.Zeros.Crossings.Main
import Gln.GaussianModel.Foundations.Fibres.Point

noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {A A' B P α φ : Z → ℝ} {ε : ℝ} {F H : Factor C}

theorem staircase {T : Type*} [Lattice T] [BoundedOrder T] [IsModularLattice T] {X Y : ℕ → T} {D : T} {m : ℕ} (x : Antitone X) (y : Monotone Y)
    (first : X 0 = ⊤) (last : Y m = ⊤) (h : ∀ k < m, D ≤ X (k + 1) ⊔ Y k) : D ≤ (Finset.range (m + 1)).sup fun k => X k ⊓ Y k := by
  suffices D ≤ X m ⊔ (Finset.range m).sup fun k => X k ⊓ Y k by simpa [Finset.range_add_one, last]
  clear last
  induction m with
  | zero => simp [first]
  | succ m ih =>
    refine (le_inf (ih fun k l => h k (by omega)) (h m (by omega))).trans ?_
    rw [sup_comm, sup_inf_assoc_of_le _ (Finset.sup_le fun k l => inf_le_right.trans (le_sup_of_le_right (y (Finset.mem_range_le l)))),
      inf_comm (X m), sup_inf_assoc_of_le _ (x m.le_succ), Finset.range_add_one, Finset.sup_insert]
    order

variable (C) in
def Weight (N c : ℝ) : Prop := ∀ a b, 0 ≤ a → 0 ≤ b → a + N * b ≤ c → C.box 1 a b = 0

variable [C.Wide] [C.Subadditive] [C.Flat]

theorem tower (d : Disjoint H.sites F.sites) (a : C.Fin A) (a' : C.Fin A') (b : IsProfile B) (p : C.Fin P) (f : C.Fin α) (le : A' ≤ A + B)
    (fits : Fits C.box P α (Z.adj B)) (m : mass A' < F.width / 2) :
    F.width * exc (H.K P ⊓ F.K A) (F.Γ (H.K α) ⊔ F.K A') ≤ h1 ⊥ (H.K α) (F.width / 2) := by
  have s := (Sec.const (F.const_Γ (H.K α))).sup (Sec.of C (F.bundle_kernel_of_finite a'))
  have bd := Class.inf _ (H.bundle_kernel_of_finite p) (F.bundle_kernel_of_finite a)
  have t := (((Sec.of C bd).sup s).rk.sub s.rk).const_mul F.width
  simp only [Hom.map_sup, Sheaf.sat_sheaf bd, Sheaf.sat_sheaf (F.bundle_kernel_of_finite a'), Sheaf.sat_sheaf (F.neutral_Γ _).1] at t
  refine (le_of_tendsto_of_tendsto t ((((tendsto_gap a' m).comp tendsto_width).div_atTop tendsto_width).const_add _) ?_).trans (add_zero _).le
  filter_upwards [wide_disjoint F.countable, wide_disjoint H.countable, wide_gt (comass A')] with G d₁ d₂ l
  refine le_of_mul_le_mul_left ?_ G.width_pos
  simpa [G.T_width, gap_adj a', mul_add, mul_div_cancel₀ _ G.width_pos.ne', exc] using turn d₁ d₂ d a a' b p f le fits l le_rfl

theorem tower_corank (d : Disjoint H.sites F.sites) (a : IsProfile A) (f : C.Fin α) (m : mass A ≤ F.width) :
    mass A * (1 - rk (H.K α)) ≤ F.width * (1 - rk (F.Γ (H.K α) ⊔ F.K A)) := by
  have e := F.rk_Γ_K (H.K α) a le_rfl; rw [F.T_width, inf_top_eq] at e
  linarith [congrArg (F.width * ·) (rk_sup_add_inf (F.Γ (H.K α)) (F.K A)), F.rk_Γ (H.K α), (F.rk_K a).trans (max_eq_left (sub_nonneg.2 m)),
    rk_bot (α := L.Sub Unit) ▸ h0_le_add (isSubbundlePair_bot₂ (H.bundle_kernel_of_finite f)) (sub_le_self F.width (mass_nonneg a))]

theorem within_smul {ψ : Z → ℝ} (h : Within φ ψ) {t : ℝ} (p : 0 ≤ t) : Within (t • φ) (t • ψ) := by
  obtain rfl | q := p.eq_or_lt
  · simpa using Within.zero
  · exact ⟨h.1.smul p, h.2.const_smul t, fun σ m => mul_lt_mul_of_pos_left (h.3 σ (tsupport_smul_subset_right (fun _ => t) φ m)) q⟩

theorem piece {Φ : Lin} [Tensor Φ] (x : PPoint C.Const C.Alg Φ) {θ : Z} (period : ∀ X : L.Sub Unit, C.Alg X → x (C.tr θ⁻¹ X) = x X)
    {c q c' : ℝ} (pos : 0 < c) (lt : c < q) (wt : Weight C (Z.exp θ) c') (b : C.Fin B) (f : C.Fin φ) {ψ} (wi : Within φ ψ) (o : IsOpenProfile ψ)
    (one : ψ ≤ 1) (small : ∀ s s', ψ s ≠ 0 → ψ s' ≠ 0 → 1 ≤ B (s * θ⁻¹ * s'⁻¹) ∧ Z.exp s' * q ≤ Z.exp s * c') :
    ∀ᶠ α in C.thin, ∀ (H : Factor C), ∀ ε > 0, ∀ᶠ F in wide C, c / Z.exp θ * mass φ * (1 - rk (H.K α)) ≤
      F.width * (1 - rk (x (F.Γ (H.K α) ⊔ F.Γ (H.K B)) ⊔ x (F.K ((c / Z.exp θ) • φ)))) + ε := by
  obtain ⟨φ', el, w, w'⟩ := C.exists_elementary wi o
  obtain ⟨m, pm, hm⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat c).eventually (ge_mem_nhds (sub_pos.2 lt)))).exists
  have N := Z.exp_pos θ
  obtain ⟨u, pu, eu⟩ : ∃ u > 0, c = Z.exp θ * (m * u) := ⟨c / Z.exp θ / m, by positivity, by field_simp⟩
  have nn (k : ℕ) : 0 ≤ k * u := by positivity
  have fa (k : ℕ) := (f.smul (nn k)).1; have fb (k : ℕ) := (el.fin.smul (nn k)).1
  have fits (k : ℕ) : ∀ᶠ α in C.thin, Fits C.box ((k * u) • φ') α (Z.adj ((k * u) • φ)) := by
    obtain ⟨δ, p, h⟩ := C.exists_fits (within_smul w (nn k)) (fb k).1
    exact (C.eventually_diagonal p).mono fun α a => by simpa using h 1 1 α a.thin
  filter_upwards [(Finset.range (m + 1)).eventually_all.2 fun k _ => fits (m - k), C.eventually_diagonal one_pos] with α fits a H ε hε
  filter_upwards [wide_disjoint H.countable, wide_gt (2 * mass ((m * u) • φ)), (((tendsto_h1 (isSubbundlePair_bot₂ (H.bundle_kernel_of_finite a.fin))).comp
    (tendsto_width.atTop_div_const two_pos)).const_mul (m + 1 : ℝ)).eventually (ge_mem_nhds (by simpa using hε))] with F d l e
  rw [show c / Z.exp θ = m * u by rw [eu]; field_simp]
  have anti (F : Factor C) {φ} (p : IsProfile φ) : Antitone fun k : ℕ => x (F.K ((k * u) • φ)) := fun j k l =>
    x.mono (F.alg_K _) (F.alg_K _) (F.K_anti (p.smul (nn j)) (p.smul (nn k)) fun σ => mul_le_mul_of_nonneg_right (by gcongr) (p.nonneg σ))
  have st := staircase (D := x (F.Γ (H.K B))) (m := m) (Y := fun k => x (H.K (((m - k : ℕ) * u) • φ'))) (anti F w.1)
    (fun j k l => anti H w'.1 (by omega)) (by simp) (by simp) fun k l => by
    have t := Factor.triangle d b.1 ((fb (m - k)).profile.shift θ⁻¹) (fa (k + 1)).profile (fun σ ϑ => ?_) .zero .zero
    · simp only [Factor.K_zero, inf_top_eq, zero_add] at t
      refine (x.mono (by member) (by member) t).trans ?_
      rw [← period (H.K _) (H.alg_K _), H.tr_K (fb _).profile, sup_comm]
      refine (eq_of_le_of_rk_le (x.sup_le (F.alg_K _) (H.alg_K _)) ?_).ge
      rw [x.rk_eq (by member), Indep.rk_sup F.indep, (x.indep (F.alg_K _) (H.alg_K _) F.indep).rk_sup, x.rk_eq (F.alg_K _), x.rk_eq (H.alg_K _)]
    simp only [Flow.shift, inv_inv, Pi.smul_apply, smul_eq_mul]
    by_cases z₁ : φ' (σ * ϑ * θ) = 0; simp [z₁]
    by_cases z₂ : φ ϑ = 0; simp [z₂]
    have n₁ := ((w'.1.nonneg _).trans_lt (w'.3 _ (subset_tsupport φ' z₁))).ne'
    have n₂ := ((wi.1.nonneg _).trans_lt (wi.3 _ (subset_tsupport φ z₂))).ne'
    obtain ⟨hB, hq⟩ := small _ _ n₁ n₂
    have hq' := le_of_mul_le_mul_left (small _ _ n₂ n₂).2 (Z.exp_pos _)
    have ps := Z.exp_pos σ
    refine C.box_le (by simpa using hB) (mul_le_of_le_one_right (nn _) ((w'.le o _).trans (one _)))
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (nn _) ((wi.le o _).trans (one _))) (by positivity)) ?_
    rw [C.isEven.symm]; refine wt _ _ (by positivity) (nn _) (le_of_mul_le_mul_left ?_ (pos.trans lt))
    have hq : q * (Z.exp σ)⁻¹ ≤ Z.exp θ * c' := by
      rw [mul_inv_le_iff₀ ps]; simp only [Flow.exp_mul] at hq; exact le_of_mul_le_mul_left (by linarith) (Z.exp_pos ϑ)
    have pc := (pos.trans lt).trans_le hq'
    rw [show c / m = Z.exp θ * u by rw [eu]; field_simp, eu] at hm
    calc _ ≤ Z.exp θ * c' * ((k + 1 : ℕ) * u) + c' * (Z.exp θ * ((m - k : ℕ) * u)) := by rw [mul_add, ← mul_assoc]; gcongr ?_ * _ + ?_ * _
      _ ≤ _ := by push_cast [l.le]; linarith [mul_le_mul_of_nonneg_left hm pc.le]
  have aN : C.Alg (F.Γ (H.K α) ⊔ F.K ((m * u) • φ)) := by member
  have near (s : Finset ℕ) (h : s ⊆ .range (m + 1)) : F.width * exc (s.sup fun k => x (F.K ((k * u) • φ)) ⊓ x (H.K (((m - k : ℕ) * u) • φ')))
      (x (F.Γ (H.K α) ⊔ F.K ((m * u) • φ))) ≤ s.card * h1 ⊥ (H.K α) (F.width / 2) := by
    have := F.width_pos
    induction s using Finset.induction with
    | empty => simp [excess_eq_zero₂.2 bot_le]
    | insert k s n ih =>
      obtain ⟨h, h'⟩ := Finset.insert_subset_iff.1 h
      grw [Finset.sup_insert, excess_sup_le₂, mul_add, ih h', inf_comm, ← x.map_inf_of_indep (H.alg_K _) (F.alg_K _) H.indep, x.exc_point_le₂ (by member) aN,
        tower d (fa k) (fa m) (fa (m - k)).profile (fb _) a.fin (by rw [← add_smul, Nat.cast_sub (Finset.mem_range_succ_iff.1 h)]; ring_nf; rfl)
          (fits k h) (by linarith), Finset.card_insert_of_notMem n]
      push_cast; linarith
  have := F.width_pos
  have near := near _ subset_rfl; grw [← st, Finset.card_range, Nat.cast_succ] at near
  have r := rk_mono (sup_le_sup_left (x.sup_le (C.const_alg (F.const_Γ (H.K α))) (F.alg_K ((m * u) • φ))) (x (F.Γ (H.K B))))
  rw [exc, x.rk_eq aN] at near
  rw [x.map_sup (F.const_Γ _) (F.const_Γ _), sup_comm (x (F.Γ _)), sup_assoc, ← mass_smul]
  linarith [tower_corank d (fa m).profile a.fin (by linarith), mul_le_mul_of_nonneg_left r F.width_pos.le, show (m + 1 : ℝ) * h1 ⊥ (H.K α) (F.width / 2) ≤ ε from e]

end GaussianFoundations.Cross
