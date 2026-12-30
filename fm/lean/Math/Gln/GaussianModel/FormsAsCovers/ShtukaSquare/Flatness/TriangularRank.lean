import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Defs
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal

variable {R : Type} [Sections R] {s s' c f u f' u' m : R} {a t w : ℝ}

theorem const_mem (h : c ∈ consts R) : c ∈ sec R 0 := Sections.const_mem h
theorem mul_mem_sec (h : s ∈ sec R a) (k : s' ∈ sec R t) : s * s' ∈ sec R (a + t) := Sections.mul_mem h k
theorem const_mul_mem (h : c ∈ consts R) (k : s ∈ sec R t) : c * s ∈ sec R t := zero_add t ▸ mul_mem_sec (const_mem h) k
theorem mul_const_mem (k : s ∈ sec R t) (h : c ∈ consts R) : s * c ∈ sec R t := add_zero t ▸ mul_mem_sec k (const_mem h)

variable (R) in
theorem exists_const_units (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Set Site} (c : S.Countable) :
    ∃ E : ι → ι → R, Hall.IsUnits E ∧ ∀ i j, E i j ∈ consts R ∧ Lies Sᶜ (E i j) := by
  obtain ⟨E, T, h, -, d, l⟩ := Hall.exists_units (R := QuaternionForms.Const R) (ι := ι) c
  exact ⟨_, h.map (Const.incl R).toRingHom, fun i j => ⟨(E i j).mem, Const.lies_coe.2 ((l i j).mono d.subset_compl_left)⟩⟩

theorem exists_pareto {P ι : Type} [Countable ι] (ℓ : P → ι → ℝ) (B : ι → ℝ) (bound : ∀ p, ℓ p ∈ Set.Icc 0 B)
    (lim : ∀ x : ℕ → P, ∃ p, ∀ i, Tendsto (fun n => ℓ (x n) i) (hyperfilter ℕ) (𝓝 (ℓ p i))) (p₀ : P) :
    ∃ p, ℓ p₀ ≤ ℓ p ∧ ∀ q, ℓ p ≤ ℓ q → ℓ q ≤ ℓ p := by
  have closed : IsClosed (Set.range ℓ) := IsSeqClosed.isClosed fun y z m t => by
    choose x e using m
    obtain ⟨p, h⟩ := lim x
    exact ⟨p, tendsto_nhds_unique (by simpa only [e] using tendsto_pi_nhds.2 h) (t.mono_left Nat.hyperfilter_le_atTop)⟩
  have compact : IsCompact (Set.range ℓ) := isCompact_Icc.of_isClosed_subset closed (Set.range_subset_iff.2 bound)
  obtain ⟨_, l, ⟨p, rfl⟩, h⟩ := zorn_le_nonempty₀ (Set.range ℓ) (fun c sub chain y m => by
    have : Nonempty c := ⟨y, m⟩
    obtain ⟨z, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun x : c => Set.range ℓ ∩ Set.Ici x.1)
      (fun x y => (chain.total x.2 y.2).elim (fun h => ⟨y, fun _ k => ⟨k.1, h.trans k.2⟩, le_rfl⟩) fun h => ⟨x, le_rfl, fun _ k => ⟨k.1, h.trans k.2⟩⟩)
      (fun x => ⟨x, sub x.2, le_refl x.1⟩) (fun _ => compact.inter_right isClosed_Ici) fun _ => closed.inter isClosed_Ici
    rw [Set.mem_iInter] at h
    exact ⟨z, (h ⟨y, m⟩).1, fun x k => (h ⟨x, k⟩).2⟩) _ ⟨p₀, rfl⟩
  exact ⟨p, l, fun q => h ⟨q, rfl⟩⟩

namespace Space
variable (Y : Space R) {X X' : Submodule Y.Λ Y.Amb} {ξ : Y.Amb}

abbrev act (s : R) : Y.Amb →ₗ[Y.Λ] Y.Amb := DistribSMul.toLinearMap Y.Λ Y.Amb s

theorem mem_times : ξ ∈ Y.times s X ↔ ∃ η ∈ X, s • η = ξ := .rfl
theorem times_le : Y.times s X ≤ X' ↔ ∀ ξ ∈ X, s • ξ ∈ X' := map_le_iff_le_comap
@[gcongr] theorem times_mono (h : X ≤ X') : Y.times s X ≤ Y.times s X' := map_mono h
theorem times_mul (s s' : R) (X) : Y.times (s * s') X = Y.times s (Y.times s' X) := by ext; simp [mem_times, mul_smul]
theorem times_sup (s : R) (X X') : Y.times s (X ⊔ X') = Y.times s X ⊔ Y.times s X' := Submodule.map_sup ..
theorem times_iSup {ι : Sort*} (s : R) (X : ι → _) : Y.times s (⨆ i, X i) = ⨆ i, Y.times s (X i) := Submodule.map_iSup ..
@[simp] theorem times_zero (X) : Y.times 0 X = ⊥ := bot_unique (Y.times_le.2 (by simp))
@[simp] theorem times_one (X) : Y.times 1 X = X := by ext; simp [mem_times]
theorem im_le (h : s ∈ sec R a) (t) : Y.im s t ≤ Y.Γ (a + t) := Y.times_le.2 fun _ => Y.smul_mem h
theorem const_smul_mem (h : c ∈ consts R) (m : ξ ∈ Y.Γ t) : c • ξ ∈ Y.Γ t := zero_add t ▸ Y.smul_mem (const_mem h) m

theorem im_mul_le (s) (h : s' ∈ sec R a) (t) : Y.im (s * s') t ≤ Y.im s (a + t) := (Y.times_mul ..).trans_le (Y.times_mono (Y.im_le h t))
theorem im_mul_const_le (s) (h : c ∈ consts R) (t) : Y.im (s * c) t ≤ Y.im s t := by simpa using Y.im_mul_le s (const_mem h) t

theorem im_mul_unit (s : R) (c : (consts R)ˣ) (t) : Y.im (s * c.1) t = Y.im s t :=
  (Y.im_mul_const_le s c.1.2 t).antisymm (by simpa [mul_assoc, ← Subring.coe_mul] using Y.im_mul_const_le (s * c.1) c⁻¹.1.2 t)

theorem len_nonneg (X) : 0 ≤ Y.len X := ENNReal.toReal_nonneg
theorem ne_top (h : X ≤ Y.Γ t) : Y.G X X' ≠ ∞ := ne_top_of_le_ne_top (Y.finite t) (Y.G.mono h bot_le)
theorem len_mono (h : X ≤ X') (k : X' ≤ Y.Γ t) : Y.len X ≤ Y.len X' := ENNReal.toReal_mono (Y.ne_top k) (Y.G.mono_left h)

theorem len_sup (h : X ≤ Y.Γ t) (k : X' ≤ Y.Γ t) : Y.len (X ⊔ X') = Y.len X + (Y.G X' X).toReal := by
  rw [len, Y.G.sup_left, sup_bot_eq, ENNReal.toReal_add (Y.ne_top h) (Y.ne_top k), len]

theorem len_times (u : IsUnit s) (X) : Y.len (Y.times s X) = Y.len X := by
  simpa [len, times] using congrArg ENNReal.toReal (Y.G.map_eq (f := Y.act s) (u.smul_bijective (β := Y.Amb)).1 X ⊥)

def row (f u : R) (t : ℝ) : Submodule Y.Λ Y.Amb := Y.im f t ⊔ Y.im u t

def rowKer (f u : R) (t : ℝ) : Submodule Y.Λ Y.Amb := Y.Γ t ⊓ (Y.im f t).comap (Y.act u)

theorem row_eq (f u : R) (t) : Y.row f u t = ⨆ j : Bool, Y.im (cond j f u) t := iSup_bool_eq (f := fun j => Y.im (cond j f u) t) |>.symm
theorem row_le (h : f ∈ sec R w) (k : u ∈ sec R w) (t) : Y.row f u t ≤ Y.Γ (w + t) := sup_le (Y.im_le h t) (Y.im_le k t)
theorem left_mem_row (m : ξ ∈ Y.Γ t) : f • ξ ∈ Y.row f u t := mem_sup_left ⟨ξ, m, rfl⟩
theorem right_mem_row (m : ξ ∈ Y.Γ t) : u • ξ ∈ Y.row f u t := mem_sup_right ⟨ξ, m, rfl⟩

variable {E : Fin 2 → Fin 2 → R}

theorem le_two_mul (h : Hall.IsUnits E) (i) (l : ∀ k, ∀ ξ ∈ X, E i k • ξ ∈ X') : Y.G X ⊥ ≤ 2 * Y.G X' ⊥ := by
  have : X ≤ ⨆ k, Y.times (E k i) X' := fun ξ m => by
    rw [← one_smul R ξ, ← h.sum, Finset.sum_smul]
    exact sum_mem fun k _ => mem_iSup_of_mem k (Y.mem_times.2 ⟨_, l k ξ m, by simp [← mul_smul, h.mul]⟩)
  refine (Y.G.mono_left this).trans ((Y.G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (Y.G X' ⊥) fun k _ => ?_).trans (by simp)))
  simpa [times] using Y.G.map_le (Y.act (E k i)) X' ⊥

theorem block (h : Hall.IsUnits E) (const : ∀ i j, E i j ∈ consts R) (comm : ∀ x ∈ [f, u, f', u', m], ∀ i j, x * E i j = E i j * x) (t) :
    Y.G (Y.row f u t ⊔ Y.times m (Y.rowKer f' u' t)) ⊥ + Y.G (Y.row f' u' t) ⊥ ≤
      2 * Y.G (Y.row (E 0 0 * f + E 1 1 * f') (E 0 0 * u + E 1 1 * u' + E 0 1 * m) t) ⊥ := by
  simp only [List.forall_mem_cons] at comm
  obtain ⟨c₁, c₂, c₃, c₄, c₅, -⟩ := comm
  generalize e : Y.row (E 0 0 * f + E 1 1 * f') _ t = W
  have F (i k) {ξ} (x : ξ ∈ Y.Γ t) : ((E 0 0 * f + E 1 1 * f') * E i k) • ξ ∈ W := by
    rw [mul_smul, ← e]; exact Y.left_mem_row (Y.const_smul_mem (const i k) x)
  have U (i k) {ξ} (x : ξ ∈ Y.Γ t) : ((E 0 0 * u + E 1 1 * u' + E 0 1 * m) * E i k) • ξ ∈ W := by
    rw [mul_smul, ← e]; exact Y.right_mem_row (Y.const_smul_mem (const i k) x)
  simp only [add_mul, mul_assoc, c₁, c₂, c₃, c₄, c₅, h.mul'] at F U
  rw [← Y.G.map_add_ker (Y.act (E 1 1)) W, mul_add, add_comm]
  refine add_le_add (Y.le_two_mul h 1 fun k => Y.times_le.1 ?_) (Y.le_two_mul h 0 fun k ξ x => ⟨Y.times_le.1 ?_ ξ x, by simp [← mul_smul, h.mul]⟩)
  · simp only [row, times_sup, sup_le_iff, ← times_mul, times_le]
    exact ⟨fun ξ x => ⟨_, F 1 k x, by simp [← mul_smul, h.mul']⟩, fun ξ x => ⟨_, U 1 k x, by simp [← mul_smul, mul_add, h.mul']⟩⟩
  · simp only [row, times_sup, sup_le_iff, ← times_mul, times_le]
    refine ⟨⟨fun ξ x => by simpa using F 0 k x, fun ξ x => by simpa using U 0 k x⟩, ?_⟩
    rintro ξ ⟨x, η, y, e : f' • η = u' • ξ⟩
    simpa [add_smul, mul_smul, e] using sub_mem (U 1 k x) (F 1 k y)

end Space
end FormsAsCovers.Blur
