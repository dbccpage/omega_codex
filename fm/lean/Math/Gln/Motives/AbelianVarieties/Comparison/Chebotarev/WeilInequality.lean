import Gln.Motives.AbelianVarieties.Comparison.Chebotarev.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Chebotarev.WeilInequality

noncomputable section
namespace AbelianMotives.ModelBaseHypothesis
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules MeasureTheory Set FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
open Integers (placesOver)
variable {Z : Flow} {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G] (c : Z →ₜ* G)

omit [Fintype G] in
theorem isOpen_colours (B : Set G) : IsOpen (c ⁻¹' B) := (isOpen_discrete B).preimage (map_continuous c)

theorem mass_colours (on : ∀ γ t, ∃ z, Z.pos z = t ∧ c z = γ) (B : Finset G) {ι : ℝ} (n : 0 ≤ ι) :
    mass (cell (c ⁻¹' B) ι) = B.card / Fintype.card G * ι := by
  classical
  choose g pos col using fun γ => on γ 0
  let K := c.toMonoidHom.ker
  have mem (z : Z) : z ∈ (K : Set Z) ↔ c z = 1 := Iff.rfl
  have o : IsOpen (K : Set Z) := isOpen_colours c {1}
  have index : K.index = Fintype.card G := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 fun γ => ⟨g γ, col γ⟩, Subgroup.card_top, Nat.card_eq_fintype_card]
  have e (z : Z) : cell (c ⁻¹' B) ι z = ∑ γ ∈ B, Z.shift (g γ) (cell K ι) z := by
    simp only [Flow.shift, cell_apply, mem, map_mul, map_inv, col, mul_inv_eq_one, Flow.pos_mul, Flow.pos_inv, pos, neg_zero, add_zero,
      mem_preimage, Finset.mem_coe]
    by_cases h : 0 < Z.pos z ∧ Z.pos z < ι <;> simp [h]
  calc _ = ∑ γ ∈ B, mass (Z.shift (g γ) (cell K ι)) := by
        simp only [mass, e]
        exact integral_finsetSum _ fun γ _ => ((isOpen_cell o ι).shift _).profile.integrable
    _ = _ := by simp only [mass_shift, mass_cell o n, index, Finset.sum_const, nsmul_eq_mul]; ring

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : Motives.Curve D Z)

def share (p : Nat.Primes) (τ : G) : ℝ := (placesOver D p).real {v | c (C.frob (p, v)) = τ}

omit [Fintype G] in
theorem sum_share (p : Nat.Primes) (A : Finset G) : ∑ τ ∈ A, share c C p τ = (placesOver D p).real {v | C.frob (p, v) ∈ c ⁻¹' A} :=
  sum_measureReal_preimage_singleton (f := fun v => c (C.frob (p, v))) A fun τ _ =>
    (C.measurable_frob.comp measurable_prodMk_left) (isOpen_colours c {τ}).measurableSet

theorem sum_share_univ (p : Nat.Primes) : ∑ τ, share c C p τ = 1 := by simp [sum_share]

omit [Fintype G] in
theorem share_conj (surj : Function.Surjective c) {p} (good : p ∈ C.good) {τ τ' : G} (h : IsConj τ τ') : share c C p τ = share c C p τ' := by
  obtain ⟨k, rfl⟩ := isConj_iff.1 h
  obtain ⟨g, rfl⟩ := surj k
  have m : Measurable fun v => C.frob (p, v) := C.measurable_frob.comp measurable_prodMk_left
  have u := (isOpen_colours c {c g * τ * (c g)⁻¹}).measurableSet
  have := congrArg (· (c ⁻¹' {c g * τ * (c g)⁻¹})) (C.conj_frob p good g)
  simp only [Measure.map_apply m u, Measure.map_apply ((m.const_mul g).mul_const g⁻¹) u] at this
  refine congrArg ENNReal.toReal (.trans (congrArg _ ?_) this)
  ext v; simp

theorem numbers {a η δ M X t T x y E E' : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (η0 : 0 < η) (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 4) (one : 1 ≤ M) (X0 : 0 < X)
    (ht : t = δ ^ 3 * η) (tδ : t ≤ δ) (small : t * (η * δ) ≤ 1 / 4 * (1 * 1)) (big : 1 ≤ η ^ 2 * δ ^ 5 * X) (cψ : x ≤ 1)
    (cφ : y ≤ Real.exp δ * (η * δ)) (eψ : E ≤ 3 * M / (1 / 4 + δ)) (eα : E' ≤ t ^ 2 * (X * (3 * M / δ)))
    (W : (1 - t) * X * (t * (η * δ)) * T ≤ a * (1 / 4 + δ) * (t * (X * y)) + t * (η * δ) * x + E + E') : T ≤ a / 4 + 30 * (M * δ) := by
  have t0 : 0 < t := by rw [ht]; positivity
  have e1 : 3 * M / (1 / 4 + δ) ≤ 12 * M := by
    rw [div_le_iff₀ (by linarith)]; linarith [mul_nonneg (zero_le_one.trans one) δ0.le]
  have sq : δ ^ 2 ≤ δ / 4 := by nlinarith only [δ0, δ1]
  have ex : Real.exp δ ≤ 1 + 2 * δ := by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_pos δ0]; linarith))).2]
  obtain ⟨P, hP⟩ : ∃ P, P = X * (t * (η * δ)) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have b1 : 1 ≤ δ * P := big.trans_eq (by rw [hP, ht]; ring)
  have b2 : t ^ 2 * (X * (3 * M / δ)) = 3 * (M * δ) * P := by rw [hP, ht]; field_simp
  have b3 : a * (1 / 4 + δ) * (t * (X * y)) ≤ (a / 4 + 2 * δ) * P :=
    calc _ ≤ a * (1 / 4 + δ) * (t * (X * ((1 + 2 * δ) * (η * δ)))) := by gcongr; exact cφ.trans (by gcongr)
      _ = a * ((1 / 4 + δ) * (1 + 2 * δ)) * P := by rw [hP]; ring
      _ ≤ a * (1 / 4 + 2 * δ) * P := by gcongr a * ?_ * P; linarith only [sq]
      _ ≤ _ := by gcongr; linarith only [mul_le_of_le_one_left δ0.le a1]
  have b4 : t * (η * δ) * x ≤ M := (mul_le_of_le_one_right (by positivity) cψ).trans (by linarith only [small, one])
  have b5 : M ≤ M * δ * P := by rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) b1
  have fin : (1 - t) * T ≤ a / 4 + 2 * δ + 16 * (M * δ) := by
    refine le_of_mul_le_mul_right ?_ P0
    have : (1 - t) * T * P = (1 - t) * X * (t * (η * δ)) * T := by rw [hP]; ring
    linarith only [this, W, b2, b3, b4, b5, e1, eψ, eα]
  have d : δ ≤ M * δ := le_mul_of_one_le_left δ0.le one
  refine le_of_mul_le_mul_left (fin.trans ?_) (by linarith only [tδ, δ1] : 0 < 1 - t)
  linarith only [mul_le_of_le_one_right t0.le a1, mul_le_mul_of_nonneg_right (tδ.trans δ1) (δ0.le.trans d), d, tδ, δ0]

theorem upper (on : ∀ γ t, ∃ z, Z.pos z = t ∧ c z = γ) {M : ℝ} (one : 1 ≤ M)
    (en : ∀ B : Finset G, B.Nonempty → ∀ ι ∈ Ioc (0 : ℝ) (1 / 2), C.energy (cell (c ⁻¹' B) ι) ≤ .ofReal (3 * M / ι)) :
    Upper (share c C) C.good M := by
  intro A H inv u δ δ0 δ1 hu s hs
  have frac (A : Finset G) : 0 ≤ (A.card / Fintype.card G : ℝ) ∧ (A.card / Fintype.card G : ℝ) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (mod_cast A.card_le_univ) (by positivity)⟩
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp only [Finset.sum_empty, mul_zero, Finset.sum_const_zero]; positivity
  have hH : H.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rintro rfl; norm_num at hu)
  obtain ⟨a0, a1⟩ := frac A
  obtain ⟨-, η1⟩ := frac H
  have η0 : (0 : ℝ) < H.card / Fintype.card G := have := hH.card_pos; by positivity
  let I (B : Finset G) := B.map (Equiv.inv G).toEmbedding
  have mem (B : Finset G) (z : Z) : z ∈ c ⁻¹' (I B) ↔ (c z)⁻¹ ∈ B := by simp [I]
  have i : 1 / 4 + δ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have i' : δ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨δ0, by linarith⟩
  have mψ := mass_colours c on (I A) i.1.le
  have mφ := mass_colours c on (I H) δ0.le
  have eψ := en (I A) hA.map _ i
  have eφ := en (I H) hH.map _ i'
  have cψ := comass_cell_le_one (isOpen_colours c (I A)) i
  have cφ := comass_cell_le (ι := δ) (isOpen_colours c (I H))
  have oψ := isOpen_cell (isOpen_colours c (I A)) (1 / 4 + δ)
  have oφ := isOpen_cell (isOpen_colours c (I H)) δ
  rw [Finset.card_map] at mψ mφ
  simp only [sum_share]
  generalize (A.card / Fintype.card G : ℝ) = a at *
  generalize (H.card / Fintype.card G : ℝ) = η at *
  have u1 : 1 ≤ u := by
    by_contra! h
    have : η ^ 2 * δ ^ 5 * Real.exp u ≤ 1 ^ 2 * (1 / 4) ^ 5 * 3 := by
      gcongr; exact (Real.exp_le_exp.2 h.le).trans Real.exp_one_lt_three.le
    linarith
  obtain ⟨y, py, cy⟩ := on 1 (u + 1 / 4)
  obtain ⟨t, ht⟩ : ∃ t, t = δ ^ 3 * η := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tδ : t ≤ δ := by
    calc t = δ * (δ ^ 2 * η) := by rw [ht]; ring
      _ ≤ δ * (1 ^ 2 * 1) := by gcongr; linarith
      _ = δ := by ring
  have X0 := Z.exp_pos y
  have big : 1 ≤ η ^ 2 * δ ^ 5 * Z.exp y := hu.trans (by rw [Flow.exp, py]; gcongr; linarith)
  have supp (z : Z) (h : 0 < (t • Z.shift y (cell (c ⁻¹' I H) δ)) z) : (t • Z.shift y (cell (c ⁻¹' I H) δ)) z = t ∧
      u + 1 / 4 < Z.pos z ∧ Z.pos z < u + 1 / 4 + δ ∧ (c z)⁻¹ ∈ H := by
    rw [show (t • Z.shift y (cell (c ⁻¹' I H) δ)) z = t * cell (c ⁻¹' I H) δ (z * y⁻¹) from rfl, cell_apply] at h ⊢
    by_cases k : (0 < Z.pos (z * y⁻¹) ∧ Z.pos (z * y⁻¹) < δ) ∧ z * y⁻¹ ∈ c ⁻¹' I H
    · rw [ite_eq_left k]
      rw [mem, Z.pos_mul, Z.pos_inv, py, map_mul, map_inv, cy, inv_one, mul_one] at k
      exact ⟨mul_one t, by linarith [k.1.1], by linarith [k.1.2], k.2⟩
    · rw [ite_eq_right k, mul_zero] at h
      exact (lt_irrefl _ h).elim
  have oα := (oφ.shift y).smul t0.le
  have fψ : C.energy (cell (c ⁻¹' I A) (1 / 4 + δ)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top eψ
  have eα : C.energy (t • Z.shift y (cell (c ⁻¹' I H) δ)) ≤ .ofReal (t ^ 2 * (Z.exp y * (3 * M / δ))) := by
    rw [C.energy_const_smul (oφ.shift y) t0, C.energy_shift oφ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul X0.le]
    gcongr
  have small : t * (η * δ) ≤ 1 / 4 * (1 * 1) := by gcongr <;> linarith
  have W := weil C (S := s) (U := c ⁻¹' A) oψ oα ⟨u + 1 / 4, fun z h => ⟨(supp z h).2.1.le, by linarith [(supp z h).2.2.1]⟩⟩
    (funext fun z => by
      rcases (oα.nonneg z).eq_or_lt with h | h
      · exact (congrArg _ h.symm).trans (inf_eq_right.2 (oψ.nonneg z))
      · have : cell (c ⁻¹' I A) (1 / 4 + δ) z = 0 := by
          rw [cell_apply, ite_eq_right fun k => by linarith [k.1.2, (supp z h).2.1]]
        rw [Pi.inf_apply, this]; exact inf_eq_left.2 h.le)
    (by rw [mass_smul, mass_shift, mψ, mφ]; linarith only [small, mul_le_of_le_one_left i.1.le a1, δ1]) fψ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top eα) (fun p m => (hs p m).1)
    (isOpen_colours c A).measurableSet (h := (1 - t) * Z.exp y) (mul_pos (by linarith) X0) fun p m θ hθ pθ z h => by
      obtain ⟨e, l, r, k⟩ := supp z h
      obtain ⟨-, lo, hi⟩ := hs p m
      rw [e, cell_apply, ite_eq_left ⟨by rw [Z.pos_mul, Z.pos_inv, pθ]; constructor <;> linarith,
        (mem ..).2 (by simpa using inv _ hθ _ k)⟩, ← le_sub_iff_add_le', div_le_iff₀ (Z.exp_pos z)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (py.trans_le l.le)) (by linarith)
  rw [mφ] at cφ
  rw [mass_smul, mass_shift, comass_smul, comass_shift, mψ, mφ] at W
  exact numbers a0 a1 η0 δ0 δ1 one X0 ht tδ small big cψ cφ (ENNReal.toReal_le_of_le_ofReal (by positivity) eψ)
    (ENNReal.toReal_le_of_le_ofReal (by positivity) eα) W

end AbelianMotives.ModelBaseHypothesis
