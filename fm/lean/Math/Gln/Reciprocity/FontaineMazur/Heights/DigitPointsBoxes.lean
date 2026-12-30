import Gln.Reciprocity.FontaineMazur.Heights.PenalisedHeightCost
import Gln.Reciprocity.FontaineMazur.Heights.DigitPointLaws

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily

variable {Λ : ℝ} {α β : κ → DigitProfile} {n : κ → ℕ}

omit [Fintype κ] in
@[simp] theorem Box.cast_val (x : Box n) (k : κ) : (Box.val x k : ZMod (2 ^ n k)) = x k := by simp [Box.val]

omit [Fintype κ] in
theorem Box.val_nonneg (x : Box n) (k : κ) : 0 ≤ Box.val x k := Int.natCast_nonneg _

omit [Fintype κ] in
theorem Box.val_lt (x : Box n) (k : κ) : Box.val x k < 2 ^ n k := by
  rw [Box.val]; exact_mod_cast ZMod.val_lt (x k)

omit [Fintype κ] in
theorem Box.abs_val_le (x : Box n) (k : κ) : |Box.val x k| ≤ 2 ^ n k :=
  (abs_of_nonneg (x.val_nonneg k)).trans_le (x.val_lt k).le

theorem full_box (fits : ∀ k, Fits (n k) (α k)) : Full X α (Box.val (n := n)) :=
  full_of_isBalanced fits (by simp only [Box.cast_val]; exact isBalanced_id)

theorem norm_one_box_sq : ‖(1 : CenteredFamily X (Box n))‖ ^ 2 = (∑ k, (n k : ℝ)) * Real.log 2 := by
  classical
  rw [norm_one_sq, Fintype.card_pi]
  simp [prod_pow_eq_pow_sum]

theorem boxPoint_stacks {g : κ → ℝ → ℕ} (stack : ∀ k, IsIndicatorSum 2 (n k) (g k)) :
    boxPoint X (fun k => digits (g k)) n = 1 := by
  have full := full_box (X := X) fun k => fits_digits (stack k)
  refine (full_and_eq_of_le_inner full.isCompactlySupported ?_ ?_).2
  · simp only [norm_one_box_sq, profileInner, logInner_digits_self, logMass_stack (stack _), sum_mul]
  · simp only [full.inner_one, profileInner, profileMass, logInner_digits_self, le_rfl]

theorem boxPoint_comap (e : ι ↪ κ) (zero : ∀ k ∉ Set.range e, α k = 0) :
    (boxPoint X (α ∘ e) (n ∘ e)).comap (fun (x : Box n) i => x (e i))
      (isBalanced_restrict (α := fun k => ZMod (2 ^ n k)) e.injective) = boxPoint X α n :=
  (zeta_comap _ _ _).trans (zeta_embedding (φ := Box.val) e zero)

theorem boxPoint_single_stack [DecidableEq κ] {k : κ} {g : ℝ → ℕ} (stack : IsIndicatorSum 2 (n k) g) :
    boxPoint X (Pi.single k (digits g)) n = infoComp X fun x : Box n => x k := by
  let e : Unit ↪ κ := ⟨fun _ => k, Function.injective_of_subsingleton _⟩
  have : Pi.single k (digits g) ∘ e = fun _ => digits g := funext fun _ => Pi.single_eq_same (M := fun _ => DigitProfile) k _
  rw [← boxPoint_comap e fun j h => Pi.single_eq_of_ne (fun eq => h ⟨(), eq.symm⟩) _, this,
    boxPoint_stacks (n := n ∘ e) fun _ => stack]
  exact (infoComp_comap _).trans
    (HeightUpperBound.infoComp_congr fun _ _ => ⟨(congrFun · ()), fun h => funext fun _ => h⟩)

theorem cost_penalisedHeight_box_embedding (h : 0 ≤ Λ) (e : ι ↪ κ) (zero : ∀ k ∉ Set.range e, α k = 0) :
    cost Λ (boxPoint X (α ∘ e) (n ∘ e)) = cost Λ (boxPoint X α n) :=
  (cost_penalisedHeight_comap h _).symm.trans (congrArg _ (boxPoint_comap e zero))

theorem cost_penalisedHeight_box_equiv (h : 0 ≤ Λ) (e : ι ≃ κ) :
    cost Λ (boxPoint X (α ∘ e) (n ∘ e)) = cost Λ (boxPoint X α n) :=
  cost_penalisedHeight_box_embedding h e.toEmbedding fun k h => (h (e.surjective k)).elim

theorem cost_penalisedHeight_box_zero (h : 0 ≤ Λ) : cost Λ (boxPoint X 0 n) = 0 := by
  simpa [boxPoint] using cost_penalisedHeight_smul (x := (0 : CenteredFamily X (Box n))) h 0

theorem cost_penalisedHeight_box_sum (h : 0 ≤ Λ) {α : ι ⊕ κ → DigitProfile} {n : ι ⊕ κ → ℕ} (fits : ∀ k, Fits (n k) (α k)) :
    cost Λ (boxPoint X α n) =
      cost Λ ((boxPoint X (α ∘ .inl) (n ∘ .inl)).prod (boxPoint X (α ∘ .inr) (n ∘ .inr))) := by
  let e : Box n ≃ Box (n ∘ .inl) × Box (n ∘ .inr) := Equiv.sumPiEquivProdPi _
  unfold boxPoint
  rw [← (Full.prod (α := α) (full_box (n := n ∘ .inl) fun _ => fits _) (full_box (n := n ∘ .inr) fun _ => fits _)).2,
    ← cost_penalisedHeight_comap h (.of_bijective e.bijective), zeta_comap]
  congr 2
  funext x k
  cases k <;> rfl

theorem cost_penalisedHeight_le_prod (h : 0 ≤ Λ) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) :
    cost Λ x ≤ cost Λ (x.prod y) := (congrArg _ mapFst_prod.symm).trans_le (cost_penalisedHeight_map_le h _)

theorem cost_penalisedHeight_box_comp_le (h : 0 ≤ Λ) (fits : ∀ k, Fits (n k) (α k)) (e : ι ↪ κ) :
    cost Λ (boxPoint X (α ∘ e) (n ∘ e)) ≤ cost Λ (boxPoint X α n) := by
  classical
  let f : ι ⊕ {k // k ∉ Set.range e} ≃ κ :=
    ((Equiv.ofInjective e e.injective).sumCongr (.refl _)).trans (Equiv.sumCompl (· ∈ Set.range e))
  rw [← cost_penalisedHeight_box_equiv h f, cost_penalisedHeight_box_sum (α := α ∘ f) (n := n ∘ f) h fun _ => fits _]
  exact cost_penalisedHeight_le_prod h _ _

theorem cost_penalisedHeight_box_le_of_injective (h : 0 ≤ Λ) (fits : ∀ k, Fits (n k) (α k)) {β : ι → DigitProfile} {m : ι → ℕ}
    (e : ι → κ) (inj : e.Injective) (hβ : ∀ i, β i = α (e i)) (hm : ∀ i, m i = n (e i)) :
    cost Λ (boxPoint X β m) ≤ cost Λ (boxPoint X α n) := by
  obtain rfl := funext hβ
  obtain rfl := funext hm
  exact cost_penalisedHeight_box_comp_le h fits ⟨e, inj⟩

theorem cost_penalisedHeight_pi_box (h : 0 ≤ Λ) {α : ι → κ → DigitProfile} (fits : ∀ i k, Fits (n k) (α i k)) :
    cost Λ (.pi fun i => boxPoint X (α i) n) =
      cost Λ (boxPoint X (fun p : ι × κ => α p.1 p.2) (n ·.2)) := by
  let e : (Box fun p : ι × κ => n p.2) ≃ (ι → Box n) :=
    ⟨fun x i k => x (i, k), fun x p => x p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  unfold boxPoint
  rw [← (Full.pi fun i => full_box (fits i)).2, ← cost_penalisedHeight_comap h (.of_bijective e.bijective), zeta_comap]
  rfl

theorem cost_penalisedHeight_box_repeat (h : 0 ≤ Λ) (fits : ∀ k, Fits (n k) (α k)) :
    cost Λ (boxPoint X (fun p : ι × κ => α p.2) (n ·.2)) = Fintype.card ι * cost Λ (boxPoint X α n) :=
  (cost_penalisedHeight_pi_box h fun _ => fits).symm.trans (cost_penalisedHeight_pi_const h)

theorem cost_penalisedHeight_pi_box_le (h : 0 ≤ Λ) {α : ι → κ → DigitProfile} (fits : ∀ i k, Fits (n k) (α i k)) :
    cost Λ (.pi fun i => boxPoint X (α i) n) ≤ ∑ k, cost Λ (boxPoint X (α · k) fun _ => n k) := by
  have key (M : ℕ) (f : Fin M → κ) : cost Λ (boxPoint X (fun p : Fin M × ι => α p.2 (f p.1)) (n <| f ·.1)) ≤
      ∑ j, cost Λ (boxPoint X (α · (f j)) fun _ => n (f j)) := by
    induction M with
    | zero => rw [Subsingleton.elim (fun p : Fin 0 × ι => α p.2 (f p.1)) 0, cost_penalisedHeight_box_zero h]; simp
    | succ M ih =>
      let e : ι ⊕ Fin M × ι ≃ Fin (M + 1) × ι :=
        ⟨Sum.elim (0, ·) (Prod.map Fin.succ id), fun p => p.1.cases (.inl p.2) (.inr ⟨·, p.2⟩),
          by rintro (i | ⟨j, i⟩) <;> simp, by rintro ⟨j, i⟩; cases j using Fin.cases <;> simp⟩
      rw [← cost_penalisedHeight_box_equiv h e, Fin.sum_univ_succ]
      refine (cost_penalisedHeight_box_sum h ?_).trans_le ((cost_penalisedHeight_prod_le_add h _).trans (add_le_add le_rfl (ih (f ∘ Fin.succ))))
      exact fun _ => fits _ _
  let f := (Fintype.equivFin κ).symm
  rw [cost_penalisedHeight_pi_box h fits, ← cost_penalisedHeight_box_equiv h ((f.prodCongr (.refl ι)).trans (.prodComm ..)), ← f.sum_comp]
  exact key _ f

theorem cost_penalisedHeight_le_of_dist_weighted (h : 0 ≤ Λ) {t : ℝ} (ht : 0 < t) (x y : CenteredFamily X Γ) :
    cost Λ x ≤ cost ((1 + t) * Λ) y + (1 + t⁻¹) * Λ * dist x y ^ 2 := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨M, z, D, hM, H⟩ := exists_proLApproximants (Λ := (1 + t) * Λ) (by positivity) (fun _ : Unit => y) pos
  obtain ⟨height, le⟩ := H ()
  have h₁ := cost_card_mul_penalisedHeight_le_of_heightLE (x := x) h (height (uniformVariable _))
  have h₂ := dist_pi_sq (fun _ : Fin M => x) fun _ => y
  have split (a b : ℝ) : (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + t⁻¹) * b ^ 2 := by
    have : (1 + t) * a ^ 2 + (1 + t⁻¹) * b ^ 2 - (a + b) ^ 2 = (t * a - b) ^ 2 / t := by field_simp; ring
    exact sub_nonneg.1 (this ▸ by positivity)
  have h₃ := (pow_le_pow_left₀ dist_nonneg
    (dist_triangle_right (z ()) (.pi fun _ => x) (.pi fun _ => y)) 2).trans (split _ _)
  simp only [h₂, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁ h₃
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hM)
  linarith [mul_le_mul_of_nonneg_left h₃ h]

theorem heightLE_smul_comap_one {f : Γ → Δ} (hf : IsBalanced f) (c : ℝ≥0) (D) (hD : Uniform D) :
    HeightLE ((c • .comap 1 f hf : CenteredFamily X Γ) D) 0 := by
  rw [nnreal_smul_apply, comap_apply _ _ _ hD, CenteredFamily.one_apply (hD.comp hf)]
  simpa using (heightLE_info_zero (X := X) (f ∘ D)).smul c

theorem cost_penalisedHeight_prod_le_add_one (h : 0 ≤ Λ) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) (s t : ℝ≥0) :
    cost Λ (x.prod y) ≤ cost Λ ((x ∔ s • 1).prod (y ∔ t • 1)) := by
  refine le_trans (le_of_eq ?_) (cost_penalisedHeight_coneAdd_le_of_heightLE_zero h (y := .prod (t • 1) (s • 1)) fun D hD => ?_)
  · rw [prod_add_prod, coneAdd_smul_coneAdd_smul, coneAdd_smul_coneAdd_smul, add_comm t, ← prod_add_prod,
      prod_smul_one, cost_penalisedHeight_coneAdd_one h]
  · simpa only [CenteredFamily.prod, comap_smul, CenteredFamily.add_apply, add_zero] using
      NearHeightLE.coneAdd (heightLE_smul_comap_one (X := X) isBalanced_fst t D hD)
        (heightLE_smul_comap_one isBalanced_snd s D hD)

theorem Full.cost_penalisedHeight_le_add_independent {φ : Δ → κ → ℤ} (full : Full X α φ) (h : 0 ≤ Λ) (ψ : Γ → κ → ℤ) (t : ℝ≥0) :
    cost Λ (zeta X α φ) ≤
      cost Λ (zeta X α (fun p : Δ × Γ => φ p.1 + ψ p.2) ∔ t • .comap 1 Prod.snd isBalanced_snd) := by
  obtain ⟨c, le⟩ := exists_le_smul_one α
  refine le_trans ?_ (cost_penalisedHeight_coneAdd_le_of_heightLE_zero h (heightLE_smul_comap_one isBalanced_snd c))
  rw [coneAdd_smul_coneAdd_smul, full.zeta_add_fresh]
  · exact cost_penalisedHeight_le_prod h _ _
  · exact fun k j μ => (le k j μ).trans (mul_le_mul' (le_add_self (a := c) (b := t)) le_rfl)

theorem exists_near_box {φ : Δ → κ → ℤ} {b : ℕ} (bound : ∀ d k, |φ d k| ≤ b * 2 ^ n k) :
    ∃ (f : Δ × Box n → Box n) (hf : IsBalanced f), ∀ (α : κ → DigitProfile) (c : ℝ≥0), α ≤ c • 1 →
      dist (zeta X α fun p : Δ × Box n => φ p.1 + Box.val p.2) ((boxPoint X α n).comap f hf) ^ 2 ≤
        16 * c ^ 2 * (Fintype.card κ * (2 + b)) := by
  have balanced : IsBalanced fun p : Δ × Box n => (fun k => φ p.1 k : Box n) + p.2 := isBalanced_snd.comp
    (.of_bijective (Equiv.prodCongrRight fun d => Equiv.addLeft (fun k => φ d k : Box n)).bijective)
  refine ⟨_, balanced, fun α c le => ?_⟩
  rw [boxPoint, zeta_comap]
  refine dist_zeta_sq_le le (2 ^ n ·) b fun ⟨d, x⟩ k => ⟨(φ d k + Box.val x k) / 2 ^ n k, ?_, ?_⟩
  · have := abs_le.1 (bound d k)
    have : |(φ d k + Box.val x k) / 2 ^ n k| ≤ b := abs_le.2
      ⟨Int.le_ediv_of_mul_le (by positivity) (by linarith [x.val_nonneg k]),
        Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by linarith [x.val_lt k]))⟩
    exact_mod_cast this
  · have := ZMod.val_intCast (n := 2 ^ n k) (φ d k + Box.val x k)
    rw [Int.cast_add, Box.cast_val] at this
    refine (Int.emod_add_ediv_mul _ (2 ^ n k)).symm.trans (congrArg (· + _) (this.trans ?_).symm)
    simp

theorem Full.cost_penalisedHeight_le_box {φ : Δ → κ → ℤ} (full : Full X α φ) (h : 0 ≤ Λ) {c : ℝ≥0} (le : α ≤ c • 1) {b : ℕ}
    (bound : ∀ d k, |φ d k| ≤ b * 2 ^ n k) {t : ℝ} (ht : 0 < t) :
    cost Λ (zeta X α φ) ≤ cost ((1 + t) * Λ) (boxPoint X α n) +
      (1 + t⁻¹) * Λ * (16 * c ^ 2 * (Fintype.card κ * (2 + b))) := by
  obtain ⟨f, hf, near⟩ := exists_near_box (X := X) bound
  refine (full.cost_penalisedHeight_le_add_independent h (Box.val (n := n)) 0).trans ?_
  rw [EuclideanCone.zero_smul, coneAdd_zero]
  refine (cost_penalisedHeight_le_of_dist_weighted h ht _ ((boxPoint X α n).comap f hf)).trans ?_
  exact add_le_add (cost_penalisedHeight_comap (by positivity) hf).le (mul_le_mul_of_nonneg_left (near α c le) (by positivity))

theorem cost_penalisedHeight_pi_zeta_le (h : 0 ≤ Λ) {α : ι → κ → DigitProfile} {φ : Δ → κ → ℤ} (full : ∀ i, Full X (α i) φ)
    (le : ∀ i, α i ≤ 1) (bound : ∀ d k, |φ d k| ≤ 2 ^ n k) :
    cost Λ (.pi fun i => zeta X (α i) φ) ≤ cost (2 * Λ) (.pi fun i => boxPoint X (α i) n) +
      100 * Λ * Fintype.card ι * Fintype.card κ := by
  obtain ⟨f, hf, near⟩ := exists_near_box (X := X) (φ := φ) (n := n) (b := 1) (by simpa using bound)
  let y (i) := zeta X (α i) fun p : Δ × Box n => φ p.1 + Box.val p.2
  have fresh : cost Λ (.pi fun i => zeta X (α i) φ) ≤ cost Λ (.pi y) := by
    have := (Full.pi full).1.cost_penalisedHeight_le_add_independent h (fun (x : ι → Box n) p => Box.val (x p.1) p.2) 0
    rw [EuclideanCone.zero_smul, coneAdd_zero, (Full.pi full).2, ← cost_penalisedHeight_comap h
      (.of_bijective (Equiv.arrowProdEquivProdArrow ι (fun _ => Δ) fun _ => Box n).bijective), zeta_comap] at this
    exact this.trans_eq (congrArg _ (Full.pi fun i => (full i).add_fresh (Box.val (n := n))).2)
  refine fresh.trans ((cost_penalisedHeight_le_of_dist h _ (.pi fun i => (boxPoint X (α i) n).comap f hf)).trans ?_)
  rw [cost_penalisedHeight_pi_comap (by positivity), dist_pi_sq]
  have := sum_le_sum (s := univ) fun i _ => near (α i) 1 (by simpa using le i)
  simp only [sum_const, card_univ, nsmul_eq_mul, NNReal.coe_one, Nat.cast_one] at this
  linarith [mul_le_mul_of_nonneg_left this h, show 0 ≤ Λ * Fintype.card ι * Fintype.card κ by positivity]

end FontaineMazurTheory.Heights
