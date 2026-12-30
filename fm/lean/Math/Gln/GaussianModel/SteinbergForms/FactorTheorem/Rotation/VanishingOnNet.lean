import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.OneMatrixFunctions

namespace SteinbergForms.Rotation
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology IsUltrametricDist MvPolynomial
open Function (update forall_update_iff)
open Length (MatrixEntryIndex₃ up rowAt)
open SteinbergRankThree (ℓ)
open scoped NNReal MatrixGroups Length Pointwise

noncomputable section
variable [SteinbergRankThree.Datum] {σ : Scale} {m R J : ℕ} {z : Fin 2 → Hs m} {M : Fin 2 → MatrixEntryIndex₃ m}

abbrev Entry (m : ℕ) := Fin 2 × Fin (m + 1) × Fin (m + 1)

def ent (M : Fin 2 → MatrixEntryIndex₃ m) (v : Entry m) : Cl := (M v.1 - 1) v.2.1 v.2.2
def entryPoly (j : Fin 2) (a b : Fin (m + 1)) : MvPolynomial (Entry m) Cl := X (j, a, b) + C ((1 : MatrixEntryIndex₃ m) a b)
def rowPoly (z : Fin 2 → Hs m) (j : Fin 2) (a : Fin (m + 1) → ℚ_[ℓ]) : MvPolynomial (Entry m) Cl :=
  ∑ k, algebraMap _ Cl (a k) • ∑ l, (z j).vec l • entryPoly j k l
def denoms (z : Fin 2 → Hs m) : Submonoid (MvPolynomial (Entry m) Cl) := .closure {q | ∃ j, ∃ a ≠ 0, rowPoly z j a = q}

@[simp] theorem eval_entryPoly (j a b) : eval (ent M) (entryPoly j a b) = M j a b := by simp [entryPoly, ent]
@[simp] theorem eval_rowPoly (j a) : eval (ent M) (rowPoly z j a) = rowAt (z j) (M j) a := by
  simp only [rowPoly, map_sum, smul_eval, eval_entryPoly]; simp [Length.rowAt_apply, Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]

theorem eval_denom_ne {q} (h : q ∈ denoms z) (d : ∀ j, M j ∈ dom (z j)) : eval (ent M) q ≠ 0 :=
  Submonoid.closure_induction (by rintro _ ⟨j, a, n, rfl⟩; simpa using d j a n) (by simp) (by simp +contextual) h

theorem nnnorm_denom {q N} (h : q ∈ denoms z) (e : ∀ j a, ‖rowAt (z j) (M j) a‖₊ = ‖rowAt (z j) (N j) a‖₊) : ‖eval (ent M) q‖₊ = ‖eval (ent N) q‖₊ :=
  Submonoid.closure_induction (by rintro _ ⟨j, a, n, rfl⟩; simp [e]) (by simp) (fun _ _ _ _ a b => by simp [a, b]) h

structure Tame₂ (z : Fin 2 → Hs m) (D : Fin 2 → ℕ) (F : (Fin 2 → MatrixEntryIndex₃ m) → Cl) : Prop where
  rat : ∃ p, ∃ q ∈ denoms z, ∀ M, (∀ j, M j ∈ dom (z j)) → F M = eval (ent M) p / eval (ent M) q
  smul (j) : ∃ k ≤ D j, ∀ c ≠ (0 : Cl), ∀ M : Fin 2 → MatrixEntryIndex₃ m, (∀ j, M j ∈ dom (z j)) → F (update M j (c • M j)) = c⁻¹ ^ k * F M
  poly (j y B) {M : Fin 2 → MatrixEntryIndex₃ m} : (∀ j, M j ∈ dom (z j)) → (fun c : Cl => F (update M j (chart (z j) (y, c • B)))) ∈ polys (D j)

theorem update_mem_dom (d : ∀ j, M j ∈ dom (z j)) {j X} (x : X ∈ dom (z j)) : ∀ k, update M j X k ∈ dom (z k) :=
  (forall_update_iff _ fun k X => X ∈ dom (z k)).2 ⟨x, fun k _ => d k⟩

theorem eval_update_mem {P : Type} [Leaf P] {φ : P → MatrixEntryIndex₃ m} (h : ∀ a b, (φ · a b) ∈ Reg P) (j p) : (fun x => eval (ent (update M j (φ x))) p) ∈ Reg P := by
  refine eval_mem (fun v => ?_) p
  by_cases e : v.1 = j
  · simp only [ent, e, Function.update_self, Matrix.sub_apply]; exact (Reg P).sub_mem (h _ _) (const_mem _)
  · simp only [ent, Function.update_of_ne e]; exact const_mem _

theorem chart_mem_reg (z : Hs m) (a b) : (chart z · a b) ∈ Reg (Charts m) := by
  induction b using Fin.lastCases with
  | cast b => simp only [chart_castSucc]; exact (co (P := Charts m) (Sum.inr ⟨a, b, ()⟩)).2
  | last =>
    refine (Coef.eventually_has z).mono fun 𝕜 has => ?_
    simp only [chart, Matrix.of_apply, Fin.snoc_last]
    exact ((Hs.isFn_vec a).comp isFn_fst).sub (.sum fun b _ => .mul (isFn_coord (P := Charts m) (Sum.inr ⟨a, b, ()⟩)) (isFn_const (has b)))

theorem inv_denom_mem {q} (k : q ∈ denoms z) (j) : (fun x => (eval (ent (update M j (chart (z j) x))) q)⁻¹) ∈ Reg (Charts m) := by
  induction k using Submonoid.closure_induction with
  | one => simp only [map_one]; exact const_mem _
  | mul _ _ _ _ a b => simp only [map_mul, mul_inv]; exact (Reg _).mul_mem a b
  | mem _ h =>
    obtain ⟨l, a, -, rfl⟩ := h
    by_cases e : l = j
    · simp only [eval_rowPoly, e, Function.update_self, rowAt_chart]; exact (Hs.isFn_form_inv (𝕜 := ⊥) (P := Charts m) isFn_fst a).isReg
    · simp only [eval_rowPoly, Function.update_of_ne e]; exact const_mem _

theorem Tame₂.slice {D F} (h : Tame₂ z D F) (v : ∀ j, z j ∈ region (Hs m) R) (d : ∀ j, M j ∈ dom (z j)) (j) :
    Tame (z j) R (D j) fun X => F (update M j X) := by
  obtain ⟨p, q, k, e⟩ := h.rat
  refine ⟨⟨_, (Reg _).mul_mem (eval_update_mem (M := M) (φ := id) (fun a b => (co (P := MatrixEntryIndex₃ m) (a, b)).2) j p) (const_mem (eval (ent (update M j 1)) q)⁻¹),
    fun X x => ?_⟩, ?_, (h.smul j).imp fun _ h => ⟨h.1, fun c n X x => by simpa using h.2 c n _ (update_mem_dom d x)⟩, fun y B => h.poly j y B d⟩
  · rw [e _ (update_mem_dom d (near_subset_dom (v j) x)), nnnorm_div, nnnorm_denom (N := update M j 1) k fun l a => ?_]
    · simp [div_eq_mul_inv]
    by_cases e : l = j <;> simp [e, nnnorm_rowAt (v j) x]
  simp only [e _ (update_mem_dom d (chart_mem _)), div_eq_mul_inv]
  exact (Reg _).mul_mem (eval_update_mem (chart_mem_reg _) j p) (inv_denom_mem k j)

def moved (h : Fin 2 → SL(m + 1, ℚ_[ℓ])) (M : Fin 2 → MatrixEntryIndex₃ m) (j : Fin 2) : MatrixEntryIndex₃ m := up (h j).toGL * M j

theorem moved_mul (g h) : moved (g * h) M = moved g (moved h M) := by ext1; simp [moved, mul_assoc]

def Bd₂ (F : σ → (Fin 2 → MatrixEntryIndex₃ m) → Cl) (A : Fin 2 → Set (MatrixEntryIndex₃ m)) (c : ℝ) : Prop :=
  ∀ K, IsCompact K → ∀ᶠ i in σ.𝒰, ∀ h ∈ K, ∀ M, (∀ j, M j ∈ A j) → ‖F i (moved h M)‖₊ ≤ size c i

def Flat (R : ℕ) (n : Fin 2 → ℕ) (δ : ℝ≥0) (F : (Fin 2 → MatrixEntryIndex₃ m) → Cl) : Prop := ∃ p : MvPolynomial (Entry m) Cl,
  (∀ d ∈ p.support, ∃ j, n j ≤ ∑ v with v.1 = j, d v) ∧ ∀ M, (∀ j, M j ∈ near (2 * R + 1)) → ∃ u : Cl, ‖u‖₊ = 1 ∧ ‖F M - u * eval (ent M) p‖₊ ≤ δ

theorem Flat.le {n δ F} (h : Flat R n δ F) (le : 2 * R + 1 ≤ J)
    (b : ∀ j M, (∀ k, M k ∈ near (if k = j then J else J + 1)) → ‖F M‖₊ ≤ δ * ℓ ^ n j) (k : ∀ j, M j ∈ near (J + 1)) : ‖F M‖₊ ≤ δ := by
  obtain ⟨p, deg, h⟩ := h
  obtain ⟨u, e, l⟩ := h M fun j => near_anti (by omega) (k j)
  rw [← sub_add_cancel (F M) (u * eval (ent M) p)]
  refine (nnnorm_add_le_max ..).trans (max_le l ?_)
  rw [nnnorm_mul, e, one_mul, eval_eq']
  refine nnnorm_sum_le_of_forall_le fun d s => ?_
  obtain ⟨j, big⟩ := deg d s
  have pos := ell_pos
  have := coeff_le (p := p) (B := δ * ℓ ^ n j) (fun v => ℓ ^ if v.1 = j then J else J + 1) (fun x l => ?_) d
  · have q (v : Entry m) : ‖(ℓ : Cl) ^ if v.1 = j then J else J + 1‖₊ ^ d v = ((ℓ : ℝ≥0)⁻¹ ^ (J + 1)) ^ d v * ℓ ^ if v.1 = j then d v else 0 := by
      split <;> simp [pow_succ, mul_pow, pos.ne']
    simp only [q, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum _ _ (ℓ : ℝ≥0), ← Finset.sum_filter] at this
    grw [← pow_le_pow_right₀ one_lt_ell.le big, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity)] at this
    simp only [nnnorm_mul, nnnorm_prod, nnnorm_pow]
    exact this.trans' (by gcongr; exact k ..)
  let N (j) : MatrixEntryIndex₃ m := 1 + .of fun a b => x (j, a, b)
  have a (k) : N k ∈ near (if k = j then J else J + 1) := fun a b => by simpa [N, -pow_ite] using l (k, a, b)
  obtain ⟨u, e, l⟩ := h N fun k => near_anti (by split <;> omega) (a k)
  simpa [e, show ent N = x by ext; simp [ent, N]] using nnnorm_sub_le_of_le (b j N a) (le_mul_of_le_of_one_le l (one_le_pow₀ one_lt_ell.le))

def slices (F : σ → (Fin 2 → MatrixEntryIndex₃ m) → Cl) (J : ℕ) (j : Fin 2) : Filter (σ × (MatrixEntryIndex₃ m → Cl)) where
  sets := {A | ∀ K, IsCompact K → ∀ᶠ i in σ.𝒰, ∀ h ∈ K, ∀ M : Fin 2 → MatrixEntryIndex₃ m, (∀ k, M k ∈ near J) → (i, fun X => F i (moved h (update M j X))) ∈ A}
  univ_sets := by simp
  sets_of_superset h s K c := (h K c).mono fun _ h _ a M b => s (h _ a M b)
  inter_sets h k K c := ((h K c).and (k K c)).mono fun _ h _ a M b => ⟨h.1 _ a M b, h.2 _ a M b⟩

theorem isOpen_level : IsOpen (level (m := m) J) := by
  simp only [level, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  refine (congrArg IsOpen ?_).mpr <| (isOpen_closedBall (0 : ℚ_[ℓ]) (pow_pos (inv_pos.2 ell_pos_real) J).ne').preimage (f := fun s : SL(m + 1, ℚ_[ℓ]) => (s.1 - 1) a b)
    ((continuous_subtype_val.sub continuous_const).matrix_elem a b)
  ext; simp [← NNReal.coe_le_coe]

variable (m) in
theorem exists_net (p : 1 ≤ R) : ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ {σ : Scale} {z : Fin 2 → Hs m} {w η : Fin 2 → ℝ} {F : σ → (Fin 2 → MatrixEntryIndex₃ m) → Cl} {b} (J : ℕ),
    (∀ j, z j ∈ region (Hs m) R) → (∀ j, 0 < w j) → (∀ j, θ ^ J * (C * w j) < η j) →
    (∀ᶠ i in σ.𝒰, ∀ h, Tame₂ z (fun j => expo (w j) i) fun M => F i (moved h M)) → Bd₂ F (fun j => wide (z j) R) b →
    (∀ h : Fin 2 → SL(m + 1, ℚ_[ℓ]), ∃ γ : Fin 2 → SL(m + 1, ℚ_[ℓ]), (∀ j, (γ⁻¹ * h) j ∈ level (2 * R + 1 + J + 1)) ∧ ∀ t, ∀ᶠ i in σ.𝒰, Flat R (fun j => expo (η j) i) (size t i) fun M => F i (moved γ M)) →
      ∀ t, Bd₂ F (fun _ => near (2 * R + 1 + J + 1)) t := by
  obtain ⟨C, c, θ, o, side⟩ := exists_side m p
  refine ⟨C, c, θ, o, fun {σ z w η F b} J v pw thick tame bd dense => ?_⟩
  have sub : near (m := m) (2 * R + 1 + J + 1) ⊆ near (2 * R + 1) := near_anti (by omega)
  obtain ⟨δ, d, low⟩ := (eventually_all.2 fun j => eventually_lt_nhds (sub_pos.2 (thick j))).exists_gt
  suffices step : ∀ a, Bd₂ F (fun _ => near (2 * R + 1 + J + 1)) (a + δ) → Bd₂ F (fun _ => near (2 * R + 1 + J + 1)) a by
    intro t
    obtain ⟨n, l⟩ := exists_lt_nsmul d (b - t)
    induction n generalizing t with
    | succ n ih => exact step _ (ih _ (by rw [succ_nsmul] at l; linarith))
    | zero => exact fun K c => (bd K c).mono fun i k h a M e => (k h a M fun j => near_subset_wide (v j) (sub (e j))).trans (by simpa using l.le)
  intro a old K cK
  have fam (j) : IsFamily (z j) R (w j) (slices F (2 * R + 1 + J + 1) j) := by
    refine ⟨v j, pw j, fun _ h _ _ => mem_of_superset h fun _ h _ _ _ _ => h,
      fun _ _ => tame.mono fun i t h _ M k => (t h).slice v (fun j => near_subset_dom (v j) (sub (k j))) j, fun c' h K c => ?_⟩
    refine (h _ (c.mul (c'.image (continuous_mulSingle (A := fun _ => SL(m + 1, ℚ_[ℓ])) j)))).mono fun i h g a M k s b => ?_
    have e (X) : moved (Pi.mulSingle j s) (update M j X) = update M j (up s.toGL * X) := by ext1 l; by_cases e : l = j <;> simp [moved, e]
    simpa [moved_mul, e] using h _ (Set.mul_mem_mul a ⟨s, b, rfl⟩) M k
  have new (j) := side (a := a + δ) (b := b) (fam j) (fun K c => (bd K c).mono fun i k h a M e X x => k h a _
    ((forall_update_iff _ fun k X => X ∈ wide (z k) R).2 ⟨x, fun k _ => near_subset_wide (v k) (sub (e k))⟩)) (fun K c => (old K c).mono fun i k h a M e X x =>
      k h a _ ((forall_update_iff _ fun _ X => X ∈ near _).2 ⟨x ▸ one_mem_near, fun k _ => e k⟩)) J
  choose γ close flat using dense
  obtain ⟨S, cover⟩ := cK.elim_finite_subcover (fun h => (fun g => (γ h)⁻¹ * g) ⁻¹' .pi .univ fun _ => level (2 * R + 1 + J + 1))
    (fun _ => (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_level).preimage (by fun_prop)) fun h _ => Set.mem_iUnion.2 ⟨h, fun j _ => close h j⟩
  filter_upwards [(eventually_all_finset S).2 fun h _ => flat h a, eventually_all.2 fun j => new j _ (S.finite_toSet.image γ).isCompact,
    eventually_all.2 fun j => size_le_pow_exponent (add_lt_of_lt_sub_right (low j))] with i flat new big h k M e
  obtain ⟨g, s, k⟩ := Set.mem_iUnion₂.1 (cover k)
  rw [← mul_inv_cancel_left (γ g) h, moved_mul]
  refine (flat g s).le (J := 2 * R + 1 + J) (by omega) (fun j N n => ?_) fun j => mul_mem_near (up_mem_near (k j trivial)) (e j)
  grw [← big, ← size_add, ← add_assoc]
  simpa using new j _ ⟨g, s, rfl⟩ (update N j 1) ((forall_update_iff _ fun _ X => X ∈ near _).2 ⟨one_mem_near, fun k e => by simpa [e] using n k⟩) (N j)
    (by simpa using n j)

end
end SteinbergForms.Rotation
