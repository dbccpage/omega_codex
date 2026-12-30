import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Curves
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Thicknesses

noncomputable section
namespace RankTwoForms.Hybrid.BallThicknessData
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Finset Surf Origins
variable {A₀ A : Multi} {n C P M : ℕ} [NeZero n] {u : ℕ → ℕ} {B : Ball} {β : Type} {m : Fin n → ℝ} {ρ v θ η Λ D : ℝ} (p : BallThicknessData β m ρ v θ η P M)
  {x : ∀ j : Fin n, (A.S j).SystemClass₂} (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop) (v2 : 1 / 2 ≤ v) (r0 : 7 / 8 ≤ ρ) (r1 : ρ < 1)
  (thin : 128 * n * D * θ < ρ ^ n)

def g (b : Fin p.q) : ℝ := p.r b ^ (2 * (p.l b).1 + 1) / v ^ ((p.l b).1 + 1)

variable (u B m D) in
structure Fits (O : Origins A) : Prop where
  small : O.Small B
  mass (j) : O.mass u (Iic j) B = m j
  degree (j) : (O.of j).degree B ≤ D

theorem Fits.nonneg {O : Origins A} (h : Fits u B m D O) : 0 ≤ D := ((O.of 0).degree_nonneg B).trans (h.degree 0)

include pos top

theorem Fits.map {O : Origins A₀} (h : Fits u B m D O) (f : A₀.Hom A) : Fits u B m D (O.map f) :=
  ⟨h.small.map f, fun j => (h.small.mass_map nonempty_Iic pos top f).trans (h.mass j), fun j => ((O.of j).degree_map B _).trans_le (h.degree j)⟩

include v2 r0 r1 thin

section
variable {O : Origins A} (h : Fits u B m D O) (norm : ∀ j, ‖x j‖ ≤ 2)
include h norm

theorem isCurve (gap : v * (8 - 7 * ρ) ≤ 1) (nef : ∀ j, Nef (x j)) {j} (lt : ∀ i < j, dot (x i) (x i) = 2 * v) (eq : 1 / 2 ≤ dot (x j) (x j))
    (gt : ∀ i > j, x i = (1, 0)) : O.IsPower u B p.l x (fun j => ρ ^ j.1 / v) p.g := by
  have v0 : 0 < v := by linarith
  have := h.nonneg
  refine h.small.isPower pos top (R := fun i => (if i < j then v else if i = j then dot (x j) (x j) / 2 else 1) / v) (π := fun _ => 1 - ρ)
    (Y := fun i => if i ≤ j then 1 else 1 / 8) p.mono ⟨nef, fun _ => by positivity, fun i => ?_⟩ norm h.degree v2 ⟨by linarith, r1⟩ (fun b => (p.thin b).1)
    (fun b => lt_of_le_of_lt (by have ⟨_, _⟩ := p.thin b; gcongr; norm_num) thin) (by simpa only [h.mass] using p.mass) (fun _ _ => rfl)
    (fun _ => by split_ifs <;> norm_num) fun i => ?_
  · rw [mul_div_cancel₀ _ v0.ne']; split_ifs with a b
    · exact lt i a
    · rw [Fin.ext b]; ring
    · rw [gt i (by omega)]; norm_num
  rw [← mul_div_assoc, le_div_iff₀ v0]; split_ifs <;> first | omega | nlinarith

theorem isCurve_bit (gap : v * (8 - 7 * ρ) ≤ 1) (k : Sized x fun _ => v) (a) {s : ℝ} (e : |s| = 1) :
    O.IsPower u B p.l (fun j => if j.1 = 0 then x j else (1, 0)) (fun j => ρ ^ j.1 / v) (p.g + s • fun b => p.σ a b / v) := by
  have v0 : 0 < v := by linarith
  have := h.nonneg
  have abs (b) := abs_le.1 (show |s * p.σ a b| ≤ p.r b by simpa [e] using p.σ_le a b)
  obtain ⟨π, e, le⟩ : ∃ π, ∑ b with p.l b = 0, (p.r b + s * p.σ a b) ^ 2 * m (p.l b) = π * v ∧ π ≤ 4 * (1 - ρ) := by
    refine ⟨_, (div_mul_cancel₀ _ v0.ne').symm, (div_le_iff₀ v0).2 ?_⟩
    have : ∑ b with p.l b = 0, p.r b ^ 2 * m (p.l b) = (1 - ρ) * v := by simpa using p.mass 0
    rw [mul_assoc, ← this, mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_assoc, ← h.mass]; exact mul_le_mul_of_nonneg_right (by nlinarith [abs b]) (h.small.mass_mem nonempty_Iic pos top).1
  convert h.small.isPower pos top (x := fun j => if j.1 = 0 then x j else (1, 0)) (t := fun b => p.r b + s * p.σ a b) (R := fun i => (if i = 0 then v else 1) / v)
    (π := fun i => if i = 0 then π else 1 - ρ) (Y := fun i => if i = 0 then 1 else 1 / 8) p.mono ⟨fun j => ?_, fun _ => by positivity, fun j => ?_⟩ (fun j => ?_)
    h.degree v2 ⟨by linarith, r1⟩ (fun b => by linarith [abs b]) (fun b => lt_of_le_of_lt ?_ thin) (fun j => ?_) (by simp +contextual)
    (fun _ => by split_ifs <;> norm_num) (fun i => ?_) using 1
  · ext b; obtain z | z := eq_or_ne (p.l b) 0
    · simp [g, z]; ring
    · simp [g, p.σ_eq a b z]
  · split_ifs; exacts [k.nef j, (A.S j).nef_rulings zero_le_one]
  · rw [mul_div_cancel₀ _ v0.ne']; split_ifs; exacts [k.sq j, by norm_num]
  · split_ifs; exacts [norm j, by simp [Prod.norm_def]]
  · calc _ ≤ 64 * n * D * (2 * θ) := by gcongr; linarith [abs b, (p.thin b).2]
      _ = _ := by ring
  · obtain rfl | z := eq_or_ne j 0
    · simpa [h.mass] using e
    rw [ite_eq_right (by simpa), ← p.mass]; exact sum_congr rfl fun b c => by simp [h.mass, p.σ_eq a b (by grind)]
  rw [← mul_div_assoc, le_div_iff₀ v0, ite_eq_right i.succ_ne_zero]; split_ifs <;> nlinarith

variable (O u B x) in
abbrev null (y : β → Bool) : NS ((A.upow (nestedTupleUltrafilter n p.q)).scaled u n) :=
  (M : ℝ) • ∑ j, (A.upow (nestedTupleUltrafilter n p.q)).pullback u j ((A.diag _).cl j (x j)) - ∑ a, (p.k a + p.t y a : ℝ) • O.ballAt u B (fun b => Iic (p.l b)) a

theorem nef_null (k : Sized x fun _ => v) (M0 : 0 < M) (y) : (p.null u B x O y).Nef ∧
    (p.null u B x O y).vol = (M ^ 2 * v) ^ n * room p.l (fun b => m (p.l b)) (fun b => p.k b + p.t y b) (fun _ => M ^ 2 * v) n := by
  have v0 : 0 < v := by linarith
  have := h.nonneg
  have s : Sized (fun j => (M : ℝ) • x j) fun _ => M ^ 2 * v :=
    ⟨fun j => (k.nef j).smul M.cast_nonneg, fun _ => by positivity, fun j => by rw [dot_smul_left, dot_smul_right, k.sq]; ring⟩
  have e : p.null u B x O y = ∑ j ∈ Iic ⊤, (A.upow (nestedTupleUltrafilter n p.q)).pullback u j ((A.diag _).cl j ((M : ℝ) • x j)) -
      ∑ a, (p.k a + p.t y a : ℝ) • O.ballAt u B (fun b => Iic (p.l b)) a := by simp only [null, Iic_top, map_smul, smul_sum]
  rw [e]; constructor
  · refine (h.small.steady_tower pos top s p.mono (fun _ => by positivity) (fun _ => le_top) fun b => ?_).nef
    simp only [h.mass, dot_smul_left, ← mul_assoc _ (M : ℝ)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sum_dot_le k.nef norm h.degree (c := 2 / M) (by positivity) (fun i => ?_) _) (by positivity)) ?_
    · grw [(p.room_mem y i i.2.le).2]; field_simp; linarith
    calc _ ≤ 2 * θ * M * (n * (2 / M * (4 * D))) := by gcongr; exact p.le y b
      _ < ρ ^ n / 2 := by field_simp; linarith [pow_pos (by linarith : 0 < ρ) n]
      _ ≤ _ := (p.room_mem y _ (p.l b).2).1
  have N : (⊤ : Fin n).1 + 1 = n := by have := NeZero.pos n; simp; omega
  have := (h.small.placed_self pos top p.mono).deg_top s (fun b => p.k b + p.t y b) (j := ⊤) fun _ => le_top
  rw [N, show 2 * (⊤ : Fin n).1 + 2 = Fintype.card (Fin n × Fin 2) by simp at N ⊢; omega, show (Iic (⊤ : Fin n))ᶜ = ∅ by simp, prod_empty, mul_one] at this
  rw [NS.vol, this]; simp only [h.mass, prod_const, card_range]; field_simp

end

include p in
theorem tower [Finite β] {O : Origins A₀} {base : A₀.Hom A} (h : Fits u B m D O) (norm : ∀ j, ‖x j‖ ≤ 2) (gap : v * (8 - 7 * ρ) ≤ 1) (k : Sized x fun _ => v)
    (M0 : 0 < M) (sec : HasSections O base u B x v C P M) (small : C * (2 * θ) ≤ 1) (big : 80 ≤ P * (v * ρ) ^ n) (fine : 1 / P ≤ η) (le : P ^ (C * n ^ 2) ≤ Λ) :
    Nonempty (Tower base x β η Λ) := by
  have v0 : 0 < v := by linarith
  have ρ0 : 0 < ρ := by linarith
  have G := p.G_pos
  have P0 : (0 : ℝ) < P := pos_of_mul_pos_left (by linarith) (by positivity : 0 ≤ (v * ρ) ^ n)
  have h' := h.map pos top base
  have ν := p.nef_null pos top v2 r0 r1 thin h' norm k M0
  obtain ⟨S⟩ := sec (fun b => Iic (p.l b)) p.k p.t p.countLe₂ (fun b => ⟨by simp, p.k_pos b⟩) (fun y b z => by rw [not_imp_comm.1 (p.t_eq y b) z]; ext; simp) p.sum_t
    (fun y b => by rify; grw [p.le y b, ← mul_assoc, small, one_mul]) (fun y => (ν y).1) (fun y => by
      rw [(ν y).2, mul_pow, mul_assoc, div_eq_mul_inv]; gcongr
      grw [← (p.room_mem y n le_rfl).1]; rw [mul_pow] at big; field_simp; linarith) fun y => by
      rw [(ν y).2, room, filter_true_of_mem fun b _ => (p.l b).2, mul_one_sub, mul_sum]; gcongr _ - ∑ _, ?_ with b
      rw [h.mass, card_compl, Fin.card_Iic, Fintype.card_fin, prod_const, card_range, pow_sub₀ _ (by positivity) (p.l b).2, ← pow_mul]
      apply le_of_eq; simp only [Nat.succ_eq_add_one, mul_add_one]; field_simp
  let w (j : Fin n) := ρ ^ j.1 / v
  let T : Links A₀ n := ⟨_, nestedTupleUltrafilter n p.q, u, pos, top, O.ballCurve u B p.l (p.G⁻¹ • p.g), p.G⁻¹ • w, fun _ => by dsimp [w]; positivity⟩
  have eq {A'} (f : A₀.Hom A') (a) : T.curve f a = p.G⁻¹ • (O.map f).curve u B p.l a w p.g := by
    rw [← curve_smul]; exact congrArg (· + _) (h.small.curve_ballCurve pos top f _)
  let Γ := gamma (A.diag (nestedTupleUltrafilter n p.q)) p.l ((O.map base).ballAt u B fun b => Iic (p.l b)) x
  have pl := h'.small.placed_self pos top p.mono
  have app (w g X) : (O.map base).curve u B p.l x w g ⟨_, Multi.id _, X⟩ = Γ w g (NS.cls _ X) := by
    rw [curve_apply pos top k.nef]; simp only [Hom.numericalMap_id]; rfl
  have ball (w g b) : Γ w g ((O.map base).ballAt u B (fun b => Iic (p.l b)) b) = (2 * p.l b + 2) * g b * m (p.l b) := h'.mass _ ▸ pl.gamma_ball k.nef w g b
  have pull (w g) (j : Fin n) {a} (c : Nef a) : Γ w g ((A.upow _).pullback u j ((A.diag _).cl j a)) = w j * dot (x j) a := pl.gamma_pullback k.nef w g c
  obtain ⟨c, label⟩ : ∃ c, ∀ w g y, Γ w g (NS.cls _ fun i => (base.upow _).sys (S.labels.sys y i)) = w 0 * c - ∑ b, p.t y b * ((2 * p.l b + 2) * g b * m (p.l b)) :=
    ⟨dot (x 0) ((A.S (0 : Fin n)).cls (((O.map base).of (0 : Fin n)).prod B.members)) * (∑ b, p.t default b : ℕ), fun w g y => by
      rw [S.cls_labels, whole, sum_singleton, Hom.numericalMap_pullback pos top _ _ (nef_cls _), p.sum_t _ y, map_sum]
      simp only [map_smul, map_sub, ball, pull w g 0 (nef_cls _), smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul]; push_cast; ring⟩
  have level (y) : Γ w p.g (NS.cls _ fun i => (base.upow _).sys (S.labels.sys y i)) = w 0 * c - p.height := (label ..).trans (congrArg _ (p.level y))
  refine ⟨⟨T, fun j _ f a _ b lt e gt => ?_, S.labels, S.idle, p.G⁻¹ * (w 0 * c - p.height), fun y => ?_,
    fun a => p.G⁻¹ • (O.map base).ballCurve u B p.l fun b => p.σ a b / v, fun a s e => ?_, fun a y => ?_, S.sections, S.apart, fun y y' => ?_, ?_⟩⟩
  · rw [eq]; exact (p.isCurve pos top v2 r0 r1 thin (h.map pos top f) (fun i => (b i).2) gap (fun i => (b i).1) (fun i c => (lt i c).trans (k.sq i)) e gt).mem
      pos top (fun i => (b i).1) (by positivity)
  · rw [eq]; exact congrArg (p.G⁻¹ * ·) ((app ..).trans (level y))
  · rw [eq, smul_comm s, ← smul_add, ← ballCurve_smul, ← curve_add]
    exact (p.isCurve_bit pos top v2 r0 r1 thin h' norm gap k a e).mem pos top (fun j => by split_ifs; exacts [k.nef j, (A.S j).nef_rulings zero_le_one]) (by positivity)
  · have := (app 0 (fun b => p.σ a b / v) _).trans (label _ _ y)
    simp only [Origins.curve, Pi.zero_apply, zero_smul, sum_const_zero, add_zero, p.gain] at this
    refine (congrArg (p.G⁻¹ * ·) this).trans ?_; split_ifs <;> field_simp <;> ring
  · rw [eq]; refine (congrArg (p.G⁻¹ * ·) (app ..)).trans_le ?_
    have mono : Monotone (Γ w p.g) := (p.isCurve pos top v2 r0 r1 thin h' norm gap k.nef (j := ⊤) (fun i _ => k.sq i) (by rw [k.sq]; linarith)
      fun _ c => (not_top_lt c).elim).monotone
    have a : Γ w p.g (NS.H _) ≤ n * 8 := by
      rw [← sum_pullback_one pos, map_sum]
      refine (sum_le_card_nsmul _ _ 8 fun j _ => ?_).trans (by simp)
      have a (i) : (x j).1 i ≤ 2 := (le_abs_self _).trans ((norm_le_pi_norm _ i).trans ((norm_fst_le _).trans (norm j)))
      rw [← show (A.diag (nestedTupleUltrafilter n p.q)).cl j (1, 0) = (1, 0) from Prod.ext rfl (map_zero ((A.diag _).change j).prim), pull _ _ _ ((A.S j).nef_rulings zero_le_one)]
      exact (mul_le_mul (b := 2) (d := 4) ((div_le_iff₀ v0).2 ((pow_le_one₀ ρ0.le r1.le).trans (by linarith))) (by simp; linarith [a 0, a 1])
        ((k.nef j).dot_nonneg ((A.S j).nef_rulings zero_le_one)) zero_le_two).trans (by norm_num)
    have b : Γ w p.g (p.null u B x (O.map base) y) + M * n * ρ ^ n ≤ p.G * η := by
      refine le_of_eq_of_le ?_ (p.thicknessInequality y)
      simp only [map_sub, map_smul, map_sum, ball, pull _ _ _ (k.nef _), k.sq, smul_eq_mul]
      congr 4 with j; simp only [w]; field_simp
    have : 10 * M / P * (n * 8) ≤ M * n * ρ ^ n := by
      have : 80 ≤ P * ρ ^ n := big.trans (by gcongr; exact mul_le_of_le_one_left ρ0.le (by nlinarith))
      have := NeZero.pos n; field_simp; linarith
    grw [mono (S.sectionsSourceBound y y'), map_add, map_add, level, map_smul, smul_eq_mul, a, this, b]; apply le_of_eq; field_simp
  filter_upwards [S.smooth] with i ⟨X, μ, a, b⟩
  exact ⟨X, μ, ⟨a.1, a.2.trans le⟩, b.isOver, b.full, b.le.trans (by have := a.1; gcongr)⟩

end RankTwoForms.Hybrid.BallThicknessData
