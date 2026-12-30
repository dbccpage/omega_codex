import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Points

noncomputable section

open Function Finset Real FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.DeRham.Tate

variable {V Ω A B ι : Type} [AddCommGroup V] [Finite V] [Fintype ι] {k q q' : ℕ}

theorem bijective_nsmul (killed : ∀ v : V, k • v = 0) (h : q.Coprime k) : Bijective fun v : V => q • v :=
  Finite.injective_iff_bijective.1 fun v v' e => sub_eq_zero.1 <| AddMonoid.addOrderOf_eq_one_iff.1 <|
    Nat.eq_one_of_dvd_coprimes h (addOrderOf_dvd_of_nsmul_eq_zero (by rw [smul_sub]; exact sub_eq_zero.2 e))
      (addOrderOf_dvd_of_nsmul_eq_zero (killed _))

theorem scale_mul (killed : ∀ v : V, k • v = 0) (h : q.Coprime k) (h' : q'.Coprime k) :
    scale V (q * q') = scale V q * scale V q' := by
  ext v
  simp only [Equiv.Perm.mul_apply, scale_apply (bijective_nsmul killed h),
    scale_apply (bijective_nsmul killed h'), scale_apply (bijective_nsmul killed (h.mul_left h')), mul_smul]

theorem scale_congr (killed : ∀ v : V, k • v = 0) (h : (q : ZMod k) = q') : scale V q = scale V q' := by
  have (v : V) : q • v = q' • v := by
    rw [nsmul_eq_mod_nsmul q (killed v), nsmul_eq_mod_nsmul q' (killed v), (ZMod.natCast_eq_natCast_iff' ..).1 h]
  classical
  exact congrArg (fun f : V → V => (if h : Bijective f then .ofBijective f h else 1 : Equiv.Perm V)) (funext this)

theorem killed_pi (M : ℕ) (e : ι → ZMod M) : M • e = 0 := by ext; simp

theorem killed_prod {M : ℕ} (killed : ∀ v : V, k • v = 0) (v : V × (ι → ZMod M)) : (k * M) • v = 0 :=
  Prod.ext (by simp [mul_smul, killed]) (by rw [Prod.smul_snd, mul_smul, killed_pi, smul_zero]; rfl)

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]
  [Finite B] [Nonempty B]

theorem relabel_relabel (e : Ω ≃ A) (e' : A ≃ B) (x : Point G Ω) :
    relabel e' (relabel e x) = relabel (e.trans e') x := G.points.relabel_relabel e e' x

@[simp] theorem dist_relabel (e : A ≃ B) (x y : Point G A) : dist (relabel e x) (relabel e y) = dist x y :=
  G.points.dist_relabel e x y

@[simp] theorem norm_relabel (e : A ≃ B) (x : Point G A) : ‖relabel e x‖ = ‖x‖ := G.points.norm_relabel e x

theorem relabel_smul (e : A ≃ B) (c : ℝ≥0) (x : Point G A) : relabel e (c • x) = c • relabel e x :=
  G.points.relabel_smul e c x

@[simp] theorem times_one (y : Point G V) : times 1 y = y := by
  have : scale V 1 = 1 := Equiv.ext fun v => by
    rw [scale_apply (bijective_nsmul (k := 0) (by simp) (by simp))]; simp
  exact Point.ext (by rw [times, this, filt_relabel_perm, map_one, one_smul])

theorem times_times (killed : ∀ v : V, k • v = 0) (h : q.Coprime k) (h' : q'.Coprime k) (y : Point G V) :
    times q (times q' y) = times (q * q') y := by
  simp only [times, relabel_relabel, scale_mul killed h h']; rfl

theorem dist_relabel_info {α β : Type} (e : Equiv.Perm Ω) (Z : Ω → α) (Z' : Ω → β) :
    dist (relabel e (.info G Z)) (.info G Z') = dist (Point.info G Z) (.info G (Z' ∘ e)) := by
  rw [← dist_relabel e (.info G Z), relabel_info e (Z' ∘ e), comp_assoc, e.self_comp_symm, comp_id]

theorem lift_info {α : Type} (f : Ω → V) (Z : Ω → α) :
    lift f (.info G Z) = .info G fun p : V × Ω => (p.1 + f p.2, Z p.2) := by
  rw [lift, ← info_id, sum_info, relabel_info]; rfl

theorem isMark_info (e : Ω ≃ A × B) : G.points.IsMark (Point.info G fun ω => (e ω).1) :=
  ⟨A, B, ‹_›, ‹_›, ‹_›, ‹_›, e.symm, .inl <| by
    change _ = relabel _ (sum (block G A 1) 0)
    rw [← info_id, sum_info_zero, relabel_info]; rfl⟩

theorem norm_sq_le_log (Z : Ω → A) : ‖Point.info G Z‖ ^ 2 ≤ log (Nat.card A) := by
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite A
  rw [norm_info_sq, Nat.card_eq_fintype_card]
  exact entropy_le_log_card univ_nonempty fun _ _ => mem_univ _

theorem dist_info_sq_le {α β : Type} {Z : Ω → α} {Z' : Ω → β} (c c' : Ω → ι → ℕ)
    (lt : ∀ ω i, c ω i < q ∧ c' ω i < q) (h : ∀ a b, c a = c b → c' a = c' b → (Z a = Z b ↔ Z' a = Z' b)) :
    dist (Point.info G Z) (.info G Z') ^ 2 ≤ 8 * Fintype.card ι * log q := by
  classical
  have := Fintype.ofFinite Ω
  have d := dist_info_le (G := G) (fun ω => (c ω, c' ω)) fun a b e => h a b congr($e.1) congr($e.2)
  have e := entropy_le_log_card (X := fun ω => (c ω, c' ω)) univ_nonempty
    (t := (Fintype.piFinset fun _ : ι => range q) ×ˢ Fintype.piFinset fun _ : ι => range q) (by simp [lt])
  simp only [card_product, Fintype.card_piFinset, card_range, prod_const, card_univ, ← pow_add, Nat.cast_pow,
    log_pow, Nat.cast_add] at e
  grw [d, e]
  rw [mul_pow, sq_sqrt (by positivity)]
  linarith

variable (K T : ℕ) [NeZero K] [NeZero T]

def digits : ZMod (K * T) ≃ Fin K × Fin T :=
  Equiv.trans ⟨fun e => ⟨e.val, e.val_lt⟩, fun e => e.1, fun _ => by simp,
    fun e => Fin.ext (ZMod.val_natCast_of_lt e.2)⟩ finProdFinEquiv.symm

variable (ι) in
def allDigits : (ι → ZMod (K * T)) ≃ (ι → Fin K) × (ι → Fin T) :=
  (Equiv.piCongrRight fun _ => digits K T).trans (Equiv.arrowProdEquivProdArrow ..)

variable {K T} in
theorem allDigits_eq_iff {e e' : ι → ZMod (K * T)} :
    (allDigits ι K T e).1 = (allDigits ι K T e').1 ↔ ∀ i, (e i).val / T = (e' i).val / T :=
  funext_iff.trans (forall_congr' fun _ => Fin.ext_iff)

variable (G ι) in
def top : Point G (ι → ZMod (K * T)) := .info G fun e => (allDigits ι K T e).1

theorem isMark_top : G.points.IsMark (top ι G K T) := isMark_info _

theorem norm_top_sq_le : ‖top ι G K T‖ ^ 2 ≤ Fintype.card ι * log K := by
  simpa [top, Nat.card_fun] using norm_sq_le_log (G := G) fun e => (allDigits ι K T e).1

theorem isMark_lift_top (f : (ι → ZMod (K * T)) → V) : G.points.IsMark (lift f (top ι G K T)) := by
  rw [top, lift_info]
  exact isMark_info ((slide f).trans (((Equiv.refl V).prodCongr (allDigits ι K T)).trans (Equiv.prodAssoc ..).symm))

theorem norm_lift_top_sq_le (f : (ι → ZMod (K * T)) → V) :
    ‖lift f (top ι G K T)‖ ^ 2 ≤ log (Nat.card V) + Fintype.card ι * log K := by
  rw [top, lift_info]
  refine (norm_sq_le_log _).trans_eq ?_
  rw [Nat.card_prod, Nat.cast_mul, log_mul (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne')]
  simp [Nat.card_fun]

theorem val_nsmul {M : ℕ} (q : ℕ) (e : ZMod M) : (q • e).val = q * e.val % M := by
  simp [ZMod.val_mul]

theorem mod_div_add (n : ℕ) : n % (K * T) / T + K * (n / (K * T)) = n / T := by
  rw [Nat.mod_mul_left_div_self, mul_comm K T, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]

theorem dist_times_top_sq_le (pos : 0 < q) (h : q.Coprime (K * T)) :
    dist (times q (top ι G K T)) (top ι G K T) ^ 2 ≤ 8 * Fintype.card ι * log q := by
  have key (n : ℕ) : q * n % (K * T) / T + K * (q * n / (K * T)) = q * (n / T) + q * (n % T) / T := by
    rw [mod_div_add, ← Nat.mul_add_div (NeZero.pos T), mul_left_comm, ← mul_add, Nat.div_add_mod]
  rw [top, dist_relabel_info]
  refine dist_info_sq_le (fun e i => q * (e i).val / (K * T)) (fun e i => q * ((e i).val % T) / T)
    (fun e i => ⟨?_, ?_⟩) fun a b c c' => ?_
  · exact (Nat.div_lt_iff_lt_mul (NeZero.pos _)).2 (Nat.mul_lt_mul_of_pos_left (e i).val_lt pos)
  · exact (Nat.div_lt_iff_lt_mul (NeZero.pos _)).2 (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (NeZero.pos _)) pos)
  simp only [comp_apply, allDigits_eq_iff, scale_apply (bijective_nsmul (killed_pi _) h), Pi.smul_apply, val_nsmul]
  refine forall_congr' fun i => ?_
  have ka := key (a i).val
  have kb := key (b i).val
  rw [congrFun c i, congrFun c' i] at ka
  rw [← Nat.mul_left_cancel_iff pos]
  omega

theorem dist_slide_top_sq_le :
    dist (relabel (slide id) (sum (top ι G K T) (top ι G K T))) (sum (top ι G K T) (top ι G K T)) ^ 2 ≤
      8 * Fintype.card ι * log (2 : ℕ) := by
  rw [top, sum_info, dist_relabel_info]
  refine dist_info_sq_le (fun e i => ((e.1 i).val + (e.2 i).val) / (K * T))
    (fun e i => if T ≤ (e.1 i).val % T + (e.2 i).val % T then 1 else 0) (fun e i => ⟨?_, ?_⟩) fun a b c c' => ?_
  · exact (Nat.div_lt_iff_lt_mul (NeZero.pos _)).2 (by linarith [(e.1 i).val_lt, (e.2 i).val_lt])
  · split_ifs <;> simp
  simp only [comp_apply, Prod.ext_iff, Prod.map_fst, Prod.map_snd, allDigits_eq_iff, slide_apply, id, Pi.add_apply,
    ZMod.val_add, ← forall_and]
  refine forall_congr' fun i => ?_
  have ka := (mod_div_add K T ((a.1 i).val + (a.2 i).val)).trans (Nat.add_div (NeZero.pos T))
  have kb := (mod_div_add K T ((b.1 i).val + (b.2 i).val)).trans (Nat.add_div (NeZero.pos T))
  rw [congrFun c i, congrFun c' i] at ka
  omega

def spill (q : ℕ) (e : ZMod (K * T)) : ℤ := (q * e.val / (K * T) : ℕ) - (q * (e.val / T) / K : ℕ)

theorem expect_spill_le (q : ℕ) : 𝔼 e, |(spill K T q e : ℝ)| ≤ q / K := by
  let f (a : ℕ) : ℝ := (q * a / K : ℕ)
  have le (e : ZMod (K * T)) : |(spill K T q e : ℝ)| ≤ f ((digits K T e).1 + 1) - f (digits K T e).1 := by
    have h₁ : q * (e.val / T) / K ≤ q * e.val / (K * T) := by
      rw [← Nat.mul_div_mul_right _ K (NeZero.pos T), mul_assoc]
      gcongr; exact Nat.div_mul_le_self ..
    have h₂ : q * e.val / (K * T) ≤ q * (e.val / T + 1) / K := by
      rw [← Nat.mul_div_mul_right _ K (NeZero.pos T), mul_assoc]
      gcongr; linarith [Nat.lt_div_mul_add (a := e.val) (NeZero.pos T)]
    rw [spill, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h₁))]
    exact sub_le_sub_right (Nat.cast_le.2 h₂) _
  refine (expect_le_expect fun e _ => le e).trans_eq ?_
  rw [Fintype.expect_equiv (digits K T) _ (fun a => f (a.1 + 1) - f a.1) fun _ => rfl, ← univ_product_univ,
    expect_product]
  simp only [Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_eq_sum_range (fun a => f (a + 1) - f a), sum_range_sub]
  simp [f, NeZero.ne K]

theorem dist_times_lift_sq_le (ξ : ι → V) (killed : ∀ v : V, k • v = 0) (h : q.Coprime (k * (K * T))) {ε : ℝ}
    (pos : 0 < ε) (small : q / K ≤ ε ^ 2) :
    dist (times q (lift (seed ξ) (top ι G K T))) (lift (seed ξ) (times q (top ι G K T))) ^ 2 ≤
      12 * Fintype.card ι * ε := by
  classical
  have := Fintype.ofFinite V
  let c (p : V × (ι → ZMod (K * T))) (i : ι) := spill K T q (p.2 i)
  have entropy : univ.entropy c ≤ Fintype.card ι * (3 * ε) := by
    have u := (Placement.std (V × (ι → ZMod (K * T))) 0).uniform
    refine (u.entropy_comp c).ge.trans ((u.entropy_le_of_expect_abs_le (b := ε ^ 2) (inv_pos.2 pos) fun i => ?_).trans ?_)
    · rw [← univ_product_univ, expect_product]
      simp only [c, Fintype.expect_const]
      rw [Fintype.expect_equiv (Equiv.funSplitAt i _) (fun e => |(spill K T q (e i) : ℝ)|)
        (fun a => |(spill K T q a.1 : ℝ)|) fun _ => rfl,
        ← univ_product_univ, expect_product]
      simpa only [Fintype.expect_const] using (expect_spill_le K T q).trans small
    · gcongr
      grw [log_le_sub_one_of_pos (by positivity)]
      field_simp
      linarith
  have key (e : ι → ZMod (K * T)) :
      seed ξ (q • e) = q • seed ξ e - ∑ i, (K * T * (q * (e i).val / (K * T))) • ξ i := by
    simp only [eq_sub_iff_add_eq, seed, Pi.smul_apply, val_nsmul, ← sum_add_distrib, ← add_smul, Nat.mod_add_div,
      smul_sum, smul_smul]
  have back (e : ι → ZMod (K * T)) : (scale _ q).symm (q • e) = e := by
    rw [Equiv.symm_apply_eq, scale_apply (bijective_nsmul (killed_pi _) h.coprime_mul_left_right)]
  rw [top, lift_info, times, times, relabel_info (scale (ι → ZMod (K * T)) q), lift_info, dist_relabel_info]
  refine (pow_le_pow_left₀ dist_nonneg (dist_info_le c fun a b e => ?_) 2).trans ?_
  · simp only [comp_apply, scale_apply (bijective_nsmul (killed_prod killed) h), Prod.smul_fst, Prod.smul_snd, back,
      Prod.mk.injEq, allDigits_eq_iff, key]
    refine and_congr_left fun same => ?_
    have (i : ι) : q * (a.2 i).val / (K * T) = q * (b.2 i).val / (K * T) := by
      simpa only [c, spill, same, sub_left_inj, Nat.cast_inj] using congrFun e i
    simp only [this, ← add_sub_assoc, sub_left_inj, ← smul_add]
    exact (bijective_nsmul killed h.coprime_mul_right_right).1.eq_iff.symm
  · grw [entropy]
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith

end FontaineMazurTheory.DeRham.Tate
