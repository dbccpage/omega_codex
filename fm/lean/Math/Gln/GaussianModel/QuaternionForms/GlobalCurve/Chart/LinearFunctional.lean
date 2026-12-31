import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Kernels

noncomputable section
namespace QuaternionForms.Global.Charts
open GaussianFoundations.Laurent Set Function Filter Topology MulOpposite
open scoped ENNReal
variable {k M N : Type} [OpField k] [AddCommGroup M] [Module kᵐᵒᵖ M] [AddCommGroup N] [Module kᵐᵒᵖ N] {X Y : Submodule kᵐᵒᵖ M} {x : M}

theorem mem_cl : x ∈ Rk.closure Y ↔ Rk (kᵐᵒᵖ ∙ x) Y = 0 := by simp [← Rk.le_closure_iff]

theorem mem_cl_iff : x ∈ Rk.closure Y ↔ ∀ ε > 0, ∃ p : k, ‖1 - p‖ < ε ∧ op p • x ∈ Y := by
  refine mem_cl.trans ⟨fun h ε p => ?_, fun h => le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)⟩
  · obtain ⟨a, m, l⟩ := Polys.exists_of_rk (h.trans_lt (ENNReal.ofReal_pos.2 p))
    obtain ⟨b, e⟩ := OpField.regular a
    exact ⟨a * b, by rwa [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e], by simpa [mul_smul] using Y.smul_mem (op b) m⟩
  · obtain ⟨a, l, m⟩ := h ε p
    exact (Bezout.Rk_span_le m).trans (by simpa using (norm_sub_norm_le 1 a).trans l.le)

theorem map_mem_cl (m : x ∈ Rk.closure X) (f : M →ₗ[kᵐᵒᵖ] N) {Y : Submodule kᵐᵒᵖ N} (h : ∀ x ∈ X, f x ∈ Rk.closure Y) : f x ∈ Rk.closure Y :=
  ((Rk.closed_closure Y).comap f).closure_eq.le (Rk.closure_mono h m)

theorem cl_le (h : X ≤ Rk.closure Y) : Rk.closure X ≤ Rk.closure Y := fun _ m => map_mem_cl m .id h

theorem exists_idem_mem {I : RIdeal k} {a b} (m : a ∈ I) (n : b ∈ I) : ∃ d ∈ I, d * d = d ∧ d * a = a ∧ d * b = b := by
  obtain ⟨d, o, ⟨u, rfl⟩, w, rfl⟩ := Bezout.exists_dvd m n
  obtain ⟨y, e⟩ := OpField.regular d
  exact ⟨d * y, RIdeal.mul_mem o y, by simp [← mul_assoc, e]⟩

theorem exists_left_factor (I : RIdeal k) (g : k → k) (h : ∀ a ∈ I, ∀ c, g (a * c) = g a * c) : ∃ r, ∀ a ∈ I, r * a = g a := by
  obtain ⟨s, lub⟩ := Real.exists_isLUB (s := norm '' (I : Set k)) ⟨_, 0, I.zero_mem, rfl⟩ ⟨1, forall_mem_image.2 fun _ _ => rank_le_one _⟩
  have key {r a b} (m : a ∈ I) (e : r * a = g a) (n : b ∈ I) : ‖g b - r * b‖ ≤ s - ‖a‖ := by
    obtain ⟨d, o, i, p, q⟩ := exists_idem_mem m n
    have f := rank_frobenius (g d - r) d a
    have l := rank_mul_le_left (g d - r * d) b
    simp only [sub_mul, ← h d o, mul_assoc, i, p, q, e, sub_self, norm_zero] at f l
    linarith [lub.1 ⟨d, o, rfl⟩]
  have (n : ℕ) : ∃ d ∈ I, d * d = d ∧ s - ‖d‖ ≤ (1 / 2) ^ n := by
    obtain ⟨_, ⟨a, m, rfl⟩, l, -⟩ := lub.exists_between_sub_self (ε := (1 / 2) ^ n) (by positivity)
    obtain ⟨d, o, i, p, -⟩ := exists_idem_mem m m
    exact ⟨d, o, i, by linarith [p ▸ rank_mul_le_left d a]⟩
  choose d m i l using this
  let r : ℕ → k := Nat.rec (g (d 0)) fun n r => r + (g (d (n + 1)) - r * d (n + 1))
  have near n {b} (o : b ∈ I) : ‖g b - r n * b‖ ≤ (1 / 2) ^ n :=
    (key (m n) (by cases n <;> simp [r, add_mul, sub_mul, mul_assoc, ← h _ (m _), i]) o).trans (l n)
  obtain ⟨z, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := r) (1 / 2) 1 (by norm_num) fun n =>
    (dist_self_add_right ..).trans_le ((near n (m _)).trans (one_mul _).ge)
  exact ⟨z, fun b o => tendsto_nhds_unique (t.mul_const b) (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp)
    (fun n => (norm_sub_rev ..).trans_le (near n o)) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))))⟩

theorem baer : Module.Baer kᵐᵒᵖ k := fun I g => by
  classical
  obtain ⟨r, e⟩ := exists_left_factor (Submodule.comap (opLinearEquiv kᵐᵒᵖ (M := k)).toLinearMap I) (fun a => if h : op a ∈ I then g ⟨_, h⟩ else 0)
    fun a (m : op a ∈ I) c => by
      rw [dite_eq_left m, dite_eq_left (show op (a * c) ∈ I from I.mul_mem_left (op c) m)]; exact g.map_smul (op c) ⟨_, m⟩
  exact ⟨.toSpanSingleton _ _ r, fun a m => (e a.unop m).trans (dite_eq_left m)⟩

theorem exists_through (f : M →ₗ[kᵐᵒᵖ] N) (μ : M →ₗ[kᵐᵒᵖ] k) (h : ∀ x ∈ X, f x = 0 → μ x = 0) : ∃ π : N →ₗ[kᵐᵒᵖ] k, ∀ x ∈ X, π (f x) = μ x := by
  let F := f.domRestrict X
  obtain ⟨π, e⟩ := baer.extension_property (F.ker.liftQ F le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    (F.ker.liftQ (μ.domRestrict X) fun x => h x x.2)
  exact ⟨π, fun x m => LinearMap.congr_fun e (Submodule.Quotient.mk ⟨x, m⟩)⟩

theorem exists_free (h : Rk X Y ≠ 0) :
    ∃ ε > 0, ∀ p : k, ‖p‖ ≤ ε → ∃ x ∈ X, ∀ c : k, (op c • x ∈ Y → p * c = 0) ∧ (p * c = 0 → op c • x = 0) := by
  obtain ⟨x, m, n⟩ := SetLike.not_le_iff_exists.1 (mt Rk.le_closure_iff.1 h)
  let f : k →ₗ[kᵐᵒᵖ] M := ⟨⟨fun a => op a • x, by simp [add_smul]⟩, by simp [mul_smul]⟩
  obtain ⟨e, i, o⟩ := saturated_iff_img.1 ((Rk.closed_closure Y).comap f)
  refine ⟨‖1 - e‖, norm_sub_pos_iff.2 fun z => n (by simpa [f, ← z] using o.ge (self_mem_img e)), fun p l => ?_⟩
  obtain ⟨y, r⟩ := OpField.regular p
  obtain ⟨a, b, s⟩ := exists_factor ((rank_mul_le_left p y).trans l)
  refine ⟨op ((1 - e) * b * p) • x, X.smul_mem _ m, fun c => ?_⟩
  rw [smul_smul, ← op_mul]
  refine ⟨fun z => ?_, fun z => by rw [mul_assoc, z]; simp⟩
  have : (1 - e) * b * p * c = 0 := ((mem_img_idem i).1 (o.le (Rk.le_closure Y z))).symm.trans (by simp [← mul_assoc, mul_sub, i])
  rw [← r, ← s]; simp only [mul_assoc] at this ⊢; simp [this]

theorem exists_dense (h : 1 ≤ Rk X Y) : ∃ π : M →ₗ[kᵐᵒᵖ] k, Y ≤ π.ker ∧ Rk ⊤ (X.map π) = 0 := by
  obtain ⟨G, -, max⟩ := zorn_le_nonempty₀ {G : Submodule kᵐᵒᵖ (M × k) | ∀ p ∈ G, p.1 ∈ X ∧ (p.1 ∈ Y ↔ p.2 = 0)}
    (fun s l c G m => ⟨sSup s, fun p n => let ⟨_, o, n⟩ := (Submodule.mem_sSup_of_directed ⟨G, m⟩ c.directedOn).1 n; l o p n, fun _ => le_sSup⟩)
    ⊥ (by simp +contextual)
  obtain ⟨π, e⟩ := exists_through (X := G) (Y.mkQ ∘ₗ .fst _ M k) (.snd _ M k) fun p m => by simp [(max.1 p m).2]
  refine ⟨π ∘ₗ Y.mkQ, fun x m => by simp [(Submodule.Quotient.mk_eq_zero Y).2 m], le_zero_iff.1 ?_⟩
  refine (Rk.anti_right (Y' := G.map (.snd _ M k)) ?_).trans (le_of_eq ?_)
  · exact Submodule.map_le_iff_le_comap.2 fun p m => ⟨_, (max.1 p m).1, e p m⟩
  by_contra n
  obtain ⟨ε, p, a⟩ := exists_free n
  obtain ⟨δ, q, b⟩ := exists_free (X := X) (Y := G.map (.fst _ M k) ⊔ Y) fun z => n <| by
    have l := h.trans (Rk.triangle X (G.map (.fst _ M k) ⊔ Y) Y)
    have s := Rk.add_of_le (le_top (a := G.map (.snd _ M k))) bot_le
    grw [z, zero_add, Rk.sup_self, Rk.map_left, ← show G ⊓ (LinearMap.snd _ M k).ker ≤ Y.comap (.fst _ M k) from fun p m => (max.1 p m.1).2.2 m.2,
      Rk.self_inf, ← Rk.map_bot, ← Rk_top (A := k), ← s] at l
    exact le_zero_iff.1 (ENNReal.le_of_add_le_add_right (Rk.ne_top _ _) (l.trans (zero_add _).ge))
  obtain ⟨t, -, r⟩ := exists_idempotent k (r := min (min ε δ) 1) (by positivity) (by simp)
  obtain ⟨y, -, a⟩ := a t (by simp [r])
  obtain ⟨x, m, b⟩ := b t (by simp [r])
  have := max.2 (y := G ⊔ kᵐᵒᵖ ∙ (x, y)) ((Submodule.forall_mem_sup ..).2 fun u o _ s => by
    obtain ⟨⟨c⟩, rfl⟩ := Submodule.mem_span_singleton.1 s
    refine ⟨add_mem (max.1 u o).1 (X.smul_mem _ m), ?_⟩
    change u.1 + op c • x ∈ Y ↔ u.2 + op c • y = 0
    by_cases z : t * c = 0
    · simpa only [(a c).2 z, (b c).2 z, add_zero] using (max.1 u o).2
    refine iff_of_false (fun w => z ((b c).1 ?_)) fun w => z ((a c).1 ⟨-u, neg_mem o, neg_eq_of_add_eq_zero_right w⟩)
    exact Submodule.mem_sup.2 ⟨_, ⟨-u, neg_mem o, rfl⟩, _, w, by simp⟩) le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  exact norm_pos_iff.1 (r ▸ by positivity : 0 < ‖t‖) (by simpa using (a 1).1 ⟨_, this, by simp⟩)

end QuaternionForms.Global.Charts
