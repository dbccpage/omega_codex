import Gln.GaussianModel.QuaternionForms.Position.Nahm.Homogeneous

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff

variable {D C : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [Calculus C] {f Y φ : El C} {α γ : ℝ → ℝ} {K : Set ℝ}
  {κ ε : ℝ} {W : Submodule ℝ (El C)}

structure Stable (W : Submodule ℝ (El C)) : Prop where
  finite : FiniteDimensional ℝ W
  mem (s) : ∀ f ∈ W, J s f ∈ W

def Stable.op (h : Stable W) (s : Fin 3) : End ℝ W := (J s).restrict (h.mem s)

@[simp] theorem Stable.coe_op (h : Stable W) (s) (f : W) : (h.op s f : El C) = J s f.1 := rfl
theorem Stable.coe_casimir (h : Stable W) (f : W) : (casimir h.op f : El C) = casimir J f.1 := (map_casimir W.subtype (by simp) f).symm

theorem Stable.skew (h : Stable W) : Skew h.op := by
  classical
  have := h.finite
  obtain ⟨T, m⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True)
    (fun T : Finset C => ⨅ a ∈ T, LinearMap.ker ((El.eval a).toLinearMap ∘ₗ W.subtype)) ⟨∅, trivial⟩
  refine ⟨((LinearMap.mul ℝ (El C)).compl₁₂ W.subtype W.subtype).compr₂ (∑ a ∈ T, meanLinearMap C (level a)), by simp [mul_comm], fun f l => ?_, fun s f g => ?_⟩
  · have n (τ) : 0 ≤ meanLinearMap C τ (f * f) := integral_nonneg fun _ => by simp [mul_self_nonneg]
    have l : ∑ a ∈ T, meanLinearMap C (level a) (f * f) ≤ 0 := by simpa using l
    have z (a) (t : a ∈ T) : f.1 a = 0 :=
      eq_zero_of_mean (El.continuous _) (by simpa [meanLinearMap_apply] using (Finset.single_le_sum (fun a _ => n (level a)) t).trans l)
    ext a
    have := m.2 (j := insert a T) trivial (biInf_mono fun _ => Finset.mem_insert_of_mem) (x := f) (by simpa using z)
    simp at this; simpa using this.1
  · simp only [LinearMap.compr₂_apply, eq_neg_iff_add_eq_zero, ← map_add]; simp [-map_add, ← J_mul]

theorem Stable.le (h : Stable W) {N : Submodule ℝ (El C)} (k : ∀ f ∈ W, ∀ κ ≥ (2⁻¹ : ℝ), casimir J f = κ ^ 2 • f → f ∈ N) : W ≤ N := by
  have := h.finite
  obtain ⟨n, e, κ, j⟩ := h.skew.exists_spins
  rw [← Submodule.comap_subtype_eq_top, eq_top_iff, ← e.span_eq, Submodule.span_le, range_subset_iff]
  exact fun i => k _ (e i).2 _ (j i).1 (by simp [← h.coe_casimir, j])

variable (C) in
def harm : Subalgebra ℝ (El C) where
  carrier := {Y | ∃ W, Stable W ∧ W ≤ LinearMap.ker R ∧ Y ∈ W}
  add_mem' := fun ⟨V, ⟨_, v⟩, p, m⟩ ⟨W, ⟨_, w⟩, q, n⟩ => ⟨V ⊔ W, ⟨inferInstance, fun s => show V ⊔ W ≤ (V ⊔ W).comap (J s) from
    sup_le (fun f m => Submodule.mem_sup_left (v s f m)) fun f m => Submodule.mem_sup_right (w s f m)⟩, sup_le p q, Submodule.add_mem_sup m n⟩
  mul_mem' := fun ⟨V, ⟨a, v⟩, p, m⟩ ⟨W, ⟨b, w⟩, q, n⟩ => by
    refine ⟨V * W, ⟨Finite.iff_fg.2 ((Finite.iff_fg.1 a).mul (Finite.iff_fg.1 b)), fun s => show V * W ≤ (V * W).comap (J s) from ?_⟩, ?_,
      Submodule.mul_mem_mul m n⟩ <;> refine Submodule.mul_le.2 fun f m g n => ?_
    · simpa [J_mul] using add_mem (Submodule.mul_mem_mul (v s f m) n) (Submodule.mul_mem_mul m (w s g n))
    · simp [R_mul, show R f = 0 from p m, show R g = 0 from q n]
  algebraMap_mem' c := by
    have j (s) : J s (1 : El C) = 0 := by simpa using J_mul (C := C) s 1 1
    refine ⟨ℝ ∙ 1, ⟨inferInstance, by simp [Submodule.mem_span_singleton, j]⟩, by simpa using R_mul (C := C) 1 1, ?_⟩
    simp [Submodule.mem_span_singleton, Algebra.algebraMap_eq_smul_one]

theorem R_harm (h : Y ∈ harm C) : R Y = 0 := let ⟨_, _, p, m⟩ := h; p m
theorem J_harm (h : Y ∈ harm C) (s) : J s Y ∈ harm C := let ⟨W, w, p, m⟩ := h; ⟨W, w, p, w.mem s Y m⟩

theorem meanLinearMap_eq (h : R Y = 0) (x y) : meanLinearMap C x Y = meanLinearMap C y Y :=
  is_const_of_deriv_eq_zero (fun τ => (hasDerivAt_meanLinearMap Y τ).differentiableAt) (fun τ => by simp [(hasDerivAt_meanLinearMap Y τ).deriv, h]) x y

def Commutes (S : End ℝ (El C)) : Prop := ∀ s f, J s (S f) = S (J s f)

theorem Commutes.spin {S : End ℝ (El C)} (h : Commutes S) (c : casimir J φ = κ ^ 2 • φ) : casimir J (S φ) = κ ^ 2 • S φ := by
  simp [map_casimir S h, c]

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] [Solves D C] {P : Profile D} {S : End ℝ (El C)}

theorem Commutes.pot (h : Commutes S) (e : ε * ε = 1) (k : IsCompact K) (s : ∀ φ, Supp K (S φ)) (a : ContDiff ℝ ∞ α) (t : tsupport α ⊆ far ε P K) :
    ∃ T : End ℝ (El C), Commutes T ∧ (∀ φ, ⇑(T φ) = fun b => α (level b) * U P (S φ) b) ∧ ∀ {φ κ}, 0 < κ → casimir J φ = κ ^ 2 • φ →
      ∀ b, R (T φ) b = (deriv α (level b) + ε * κ * α (level b)) * U P (S φ) b := by
  choose T v r j using fun φ => Solves.exists_potential₂ a k (s φ) fun _ x _ y => far_off (t y) x
  have lin (b : C) : ∃ Λ : El C →ₗ[ℝ] ℝ, ∀ φ, T φ b = Λ φ := by
    by_cases z : α (level b) = 0
    · exact ⟨0, by simp [v, z]⟩
    obtain ⟨Λ, e⟩ := exists_linear k fun _ => far_off (t (subset_closure z))
    exact ⟨α (level b) • Λ ∘ₗ S, fun φ => by simp [v, e _ (s φ)]⟩
  choose Λ l using lin
  refine ⟨⟨⟨T, fun _ _ => by ext; simp [l]⟩, fun _ _ => by ext; simp [l]⟩, fun s φ => by ext; simp [j, v, h s φ], fun φ => funext (v φ), fun p c b => ?_⟩
  by_cases z : α (level b) = 0
  · simp [r, z]
  · simp [r, homogeneous e k (s _) p (h.spin c) (t (subset_closure z))]; ring

theorem Commutes.move (h : Commutes S) (e : ε * ε = 1) (k : IsCompact K) (s : ∀ φ, Supp K (S φ)) (p : 0 < κ) (c : casimir J φ = κ ^ 2 • φ) {a : C}
    (m : level a ∈ K) (ca : Cutoff α) (cg : Cutoff γ) (ta : tsupport α ⊆ far ε P K) (tg : tsupport γ ⊆ far ε P K)
    (w : ∫ τ, α τ * Real.exp (2 * ε * κ * τ) = ∫ τ, γ τ * Real.exp (2 * ε * κ * τ)) :
    U P.adj (fun b => α (level b) * U P (S φ) b) a = U P.adj (fun b => γ (level b) * U P (S φ) b) a := by
  have x : ContDiff ℝ ∞ fun τ => Real.exp (2 * ε * κ * τ) := by fun_prop
  obtain ⟨ψ, cp, tp, d, -⟩ := (Cutoff.mul ⟨ca.smooth.sub cg.smooth, ca.compact.sub cg.compact⟩ x).primitive
    (by simp [sub_mul, integral_sub (ca.mul x).integrable (cg.mul x).integrable, w]) (ordConnected_far (ε := ε) (P := P) (K := K))
    (tsupport_mul_subset_left.trans ((tsupport_sub α γ).trans (union_subset ta tg)))
  have cq := cp.mul (α := fun τ => Real.exp (-(2 * ε * κ * τ))) (by fun_prop)
  obtain ⟨T, t, v, r⟩ := h.pot e k s cq.smooth (tsupport_mul_subset_left.trans tp)
  obtain ⟨A, -, va, -⟩ := h.pot e k s ca.smooth ta
  obtain ⟨G, -, vg, -⟩ := h.pot e k s cg.smooth tg
  have eq : A φ = G φ + (R (T φ) + (ε * κ) • T φ) := by
    ext b
    have := ((smooth_hasDerivAt cp.smooth (level b)).fun_mul ((hasDerivAt_id' _).const_mul (2 * ε * κ)).fun_neg.exp).deriv
    simp only [El.add_apply, El.smul_apply, r p c, v, va, vg, this, d]
    simp only [Real.exp_neg]; field_simp; ring
  have k' := cp.compact.isCompact.union (ca.compact.isCompact.union cg.compact)
  have f := far_adj (union_subset tp (union_subset ta tg)) m
  have st : Supp (tsupport ψ ∪ (tsupport α ∪ tsupport γ)) (T φ) :=
    v φ ▸ (supp_level_mul (fun τ => ψ τ * Real.exp (-(2 * ε * κ * τ))) _).mono (tsupport_mul_subset_left.trans subset_union_left)
  obtain ⟨Λ, l⟩ := exists_linear k' fun _ => far_off f
  have := homogeneous (by simpa using e) k' st p (t.spin c) f
  rw [l _ st, l _ (st.R k')] at this
  rw [← va, ← vg, l _ (va φ ▸ (supp_level_mul α _).mono (by grind)), l _ (vg φ ▸ (supp_level_mul γ _).mono (by grind)), eq]
  simp [this]

theorem Commutes.extend (h : Commutes S) (e : ε * ε = 1) (k : IsCompact K) (s : ∀ φ, Supp K (S φ)) (p : 0 < κ) (w : Stable W)
    (c : ∀ φ ∈ W, casimir J φ = κ ^ 2 • φ) (m : φ ∈ W) (cg : Cutoff γ) (tg : tsupport γ ⊆ far ε P K) :
    ∃ Y ∈ harm C, ∀ a, level a ∈ K → Y a = Real.exp (ε * κ * level a) * U P.adj (fun b => γ (level b) * U P (S φ) b) a := by
  have good (τ) : ∃ α, Cutoff α ∧ tsupport α ⊆ far ε P (Metric.closedBall τ 1 ∪ K) ∧
      ∫ τ, α τ * Real.exp (2 * ε * κ * τ) = ∫ τ, γ τ * Real.exp (2 * ε * κ * τ) := by
    have k := (isCompact_closedBall τ 1).union k
    obtain ⟨x, m⟩ := (eventually_far e k P 0).exists
    obtain ⟨χ, c, t, -, -, o⟩ := exists_cutoff ((isOpen_far k).mem_nhds m)
    generalize ∫ τ, γ τ * Real.exp (2 * ε * κ * τ) = I
    refine ⟨_, c.mul (α := fun τ => I * Real.exp (-(2 * ε * κ * τ))) (by fun_prop), tsupport_mul_subset_left.trans t, ?_⟩
    simp [mul_assoc, ← Real.exp_add, integral_mul_const, o]
  choose α ca ta wa using good
  have sub {τ x} (m : x ∈ Metric.closedBall τ 1) : tsupport (α τ) ⊆ far ε P (insert x K) := (ta τ).trans (far_anti (by grind))
  have self (τ : ℝ) := Metric.mem_closedBall_self (x := τ) zero_le_one
  have loc (τ) : ∃ T : End ℝ (El C), Commutes T ∧ ∀ᶠ x in 𝓝 τ, ∀ a, level a = x → ∀ φ ∈ W, R (T φ) a = 0 ∧
      T φ a = Real.exp (ε * κ * x) * U P.adj (fun b => α x (level b) * U P (S φ) b) a := by
    obtain ⟨A, ha, va, -⟩ := h.pot e k s (ca τ).smooth ((ta τ).trans (far_anti subset_union_right))
    obtain ⟨χ, cx, tx, ex⟩ := exists_cutoff_eq (α := fun x => Real.exp (ε * κ * x)) (by fun_prop) (Metric.closedBall_mem_nhds τ one_pos)
    obtain ⟨T, t, v, r⟩ := ha.pot (by simpa using e) (ca τ).compact (fun φ => va φ ▸ supp_level_mul _ _) cx.smooth
      (tx.trans (subset_union_left.trans (far_adj (ta τ))))
    refine ⟨T, t, ?_⟩
    filter_upwards [ex, ex.deriv, Metric.closedBall_mem_nhds τ one_pos]
    rintro _ x d n a rfl φ m
    refine ⟨by rw [r p (c φ m), d, x, ((hasDerivAt_id' _).const_mul _).exp.deriv]; ring, ?_⟩
    simp only [v, x, va]
    rw [h.move e (k.insert _) (fun φ => (s φ).mono (subset_insert ..)) p (c φ m) (mem_insert ..) (ca _) (ca _) (sub n) (sub (self _)) (by rw [wa, wa])]
  choose T t v using loc
  have ex (φ : W) : ∃ Y : El C, ∀ τ, ∀ᶠ x in 𝓝 τ, ∀ a, level a = x → Y a = T τ φ a := by
    have j (τ) : ∀ᶠ x in 𝓝 τ, ∀ a, level a = x → T τ φ a = T (level a) φ a :=
      (v τ).mono fun x j a l => by rw [(j a l φ φ.2).2, l, ((v x).self_of_nhds a l φ φ.2).2]
    obtain ⟨Y, e⟩ := Calculus.glue (fun a => T (level a) φ a) fun τ => ⟨_, j τ⟩
    exact ⟨Y, fun τ => (j τ).mono fun x j a l => (congrFun e a).trans (j a l).symm⟩
  choose Y y using ex
  have val (φ a) := (y φ _).self_of_nhds a rfl
  let L : W →ₗ[ℝ] El C := ⟨⟨Y, fun _ _ => by ext; simp [val]⟩, fun _ _ => by ext; simp [val]⟩
  have := w.finite
  refine ⟨L ⟨φ, m⟩, ⟨L.range, ⟨inferInstance, ?_⟩, ?_, by simp⟩, fun a n => ?_⟩
  · rintro s _ ⟨φ, rfl⟩
    exact ⟨w.op s φ, El.ext fun a => .trans (by simp [L, val, t _ s φ]) (local_of_mul (J_mul s) (y φ _)).symm⟩
  · rintro _ ⟨φ, rfl⟩
    exact El.ext fun a => (local_of_mul R_mul (y φ _)).trans (by simpa using ((v _).self_of_nhds a rfl φ φ.2).1)
  · refine (val _ a).trans (((v _).self_of_nhds a rfl φ m).2.trans ?_)
    rw [h.move e k s p (c φ m) n (ca _) cg ((ta _).trans (far_anti subset_union_right)) tg (wa _)]

end QuaternionForms.Position
