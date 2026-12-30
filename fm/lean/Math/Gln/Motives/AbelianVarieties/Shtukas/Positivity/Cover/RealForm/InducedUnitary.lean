import Gln.Motives.AbelianVarieties.Covers.Group

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Positive.Realise
open AbelianMotives Function Matrix
open ShtukaTheory.Positive.Cover (URep Embeds HasCoords)

variable {G : QGroup}

@[reducible] def part (O : OpenSubgroup G) : QGroup where
  carrier := O.toSubgroup
  compact := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  left := ⟨fun a => .of_dist_eq fun x y => dist_mul_left a.1 x.1 y.1⟩
  right := ⟨fun a => .of_dist_eq fun x y => dist_mul_right x.1 y.1 a.unop.1⟩

theorem continuous_of_part {O : OpenSubgroup G} {χ : G → ℂ} (h : Continuous fun g : part O => χ g.1) (zero : ∀ g ∉ O, χ g = 0) :
    Continuous χ := by
  rw [← continuousOn_univ, ← Set.union_compl_self (O : Set G)]
  exact (continuousOn_iff_continuous_domRestrict.2 h).union_of_isOpen (continuousOn_const.congr zero) O.isOpen
    O.isClosed.isOpen_compl

theorem biLipschitz {α E F : Type} [PseudoMetricSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E]
    [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {f : α → E} {C} (a : LipschitzWith C f) (b : AntilipschitzWith C f) :
    ∃ C, LipschitzWith C (e ∘ f) ∧ AntilipschitzWith C (e ∘ f) :=
  ⟨_, (e.toContinuousLinearMap.lipschitzWith.comp a).weaken (le_max_left _ (C * ‖(e.symm : F →L[ℝ] E)‖₊)),
    fun x y => (e.antilipschitz.comp b x y).trans (by gcongr; exact le_max_right ..)⟩

theorem _root_.ShtukaTheory.Positive.Cover.Embeds.coords {r : URep G} (h : Embeds r) : HasCoords G := by
  obtain ⟨C, a, b⟩ := h
  let e := (Module.finBasis ℝ (r.ι → r.ι → ℂ)).equivFunL
  exact ⟨_, _, biLipschitz e a b⟩

open scoped Matrix.Norms.L2Operator in
theorem exists_image (r : URep G) : ∃ (K : QGroup) (f : G →* K) (σ : K →* Matrix r.ι r.ι ℂ) (c : _) (i : _),
    Continuous f ∧ Surjective f ∧ Embeds ⟨r.ι, σ, c, i⟩ ∧ ∀ g, σ (f g) = r.σ g := by
  let u : G →* unitary (Matrix r.ι r.ι ℂ) := r.σ.codRestrict _ fun g => by
    simp [Unitary.mem_iff, star_eq_conjTranspose, ← r.inv, ← map_mul]
  have c : Continuous u := r.continuous.subtype_mk _
  let K : QGroup :=
    { carrier := u.range
      compact := isCompact_iff_compactSpace.1 (isCompact_range c)
      left := ⟨fun a => .of_dist_eq fun x y => by
        simpa [Subtype.dist_eq, dist_eq_norm, mul_sub] using CStarRing.norm_coe_unitary_mul a.1 (x.1.1 - y.1.1)⟩
      right := ⟨fun a => .of_dist_eq fun x y => by
        change dist (x.1.1 * a.unop.1.1) (y.1.1 * a.unop.1.1) = dist x.1.1 y.1.1
        rw [dist_eq_norm, dist_eq_norm, ← sub_mul, CStarRing.norm_mul_coe_unitary]⟩ }
  let σ : K →* Matrix r.ι r.ι ℂ := (unitary _).subtype.comp u.range.subtype
  have i : Isometry σ := fun _ _ => rfl
  let e := (ofLinearEquiv (m := r.ι) (n := r.ι) (α := ℂ) ℝ).symm.toContinuousLinearEquiv
  exact ⟨K, u.rangeRestrict, σ, i.continuous, fun _ => rfl, c.subtype_mk _, u.rangeRestrict_surjective,
    biLipschitz e i.lipschitzWith i.antilipschitzWith, fun _ => rfl⟩

variable {O : OpenSubgroup G} (π : URep (part O)) {Q : Type} [Fintype Q] [DecidableEq Q] {t : Q → G} {g h : G}

open Classical in
def extend (g : G) : Matrix π.ι π.ι ℂ := if h : g ∈ O then π.σ ⟨g, h⟩ else 0

theorem extend_mem (h : g ∈ O) : extend π g = π.σ ⟨g, h⟩ := by simp [extend, h]
theorem extend_notMem (h : g ∉ O) : extend π g = 0 := by simp [extend, h]
theorem extend_one : extend π 1 = 1 := (extend_mem π (one_mem _)).trans (map_one π.σ)

theorem extend_mul (a : g ∈ O) : extend π (g * h) = extend π g * extend π h := by
  by_cases b : h ∈ O
  · rw [extend_mem π a, extend_mem π b, extend_mem π (mul_mem a b), ← map_mul]; rfl
  · rw [extend_notMem π b, extend_notMem π ((mul_mem_cancel_left a).not.2 b), mul_zero]

theorem extend_inv : extend π g⁻¹ = (extend π g)ᴴ := by
  by_cases b : g ∈ O
  · rw [extend_mem π b, extend_mem π (inv_mem b), ← π.inv]; rfl
  · simp [extend, b]

theorem continuous_extend : Continuous (extend π) := continuous_matrix fun a b =>
  continuous_of_part (O := O) (χ := fun g => extend π g a b) ((π.continuous.matrix_elem a b).congr fun g => by rw [extend_mem π g.2])
    fun g n => by simp [extend_notMem π n]

variable (ht : ∀ g, ∃! a, (t a)⁻¹ * g ∈ O)
include ht

omit [Fintype Q] [DecidableEq Q] in
theorem exists_right (g : G) : ∃! a, g * t a ∈ O := by
  simpa only [← _root_.mul_inv_rev, inv_mem_iff] using ht g⁻¹

def blocks : G →* Matrix Q Q (Matrix π.ι π.ι ℂ) where
  toFun g := of fun a b => extend π ((t a)⁻¹ * g * t b)
  map_one' := Matrix.ext fun a b => by
    by_cases e : a = b
    · subst e
      simp [extend_one]
    · simpa [e] using extend_notMem π fun m => e ((ht (t b)).unique m (by simp [one_mem]))
  map_mul' g h := Matrix.ext fun a c => by
    obtain ⟨b, m, u⟩ := exists_right ht ((t a)⁻¹ * g)
    rw [mul_apply, Fintype.sum_eq_single b fun d n => by simp [extend_notMem π (mt (u d) n)]]
    simp only [of_apply, ← extend_mul π m]
    group

@[reducible] def induced : URep G where
  ι := Q × π.ι
  σ := (compRingEquiv Q π.ι ℂ).toMonoidHom.comp (blocks π ht)
  continuous := continuous_matrix fun a b => (continuous_of_part (O := O) (χ := fun g => extend π g a.2 b.2)
    ((π.continuous.matrix_elem a.2 b.2).congr fun g => by rw [extend_mem π g.2])
    fun g n => by simp [extend_notMem π n]).comp (f := fun g => (t a.1)⁻¹ * g * t b.1) (by fun_prop)
  inv g := Matrix.ext fun a b => by
    have := congrFun₂ (extend_inv π (g := (t b.1)⁻¹ * g * t a.1)) a.2 b.2
    simp only [_root_.mul_inv_rev, inv_inv, ← mul_assoc] at this
    exact this

theorem exists_induced [Nonempty π.ι] (one : ∃ a, t a = 1) : ∃ (K : QGroup) (f : G →* K) (r : URep K), Continuous f ∧ Surjective f ∧ Embeds r ∧
    (∀ g, (r.σ (f g)).trace = ∑ a, (extend π ((t a)⁻¹ * g * t a)).trace) ∧
    ∃ (H : OpenSubgroup K) (b : K → Matrix π.ι π.ι ℂ), (∀ g, f g ∈ H ↔ g ∈ O) ∧ (∀ g h, b (f g) = π.σ ⟨g, h⟩) ∧
      (∀ k, (b k)ᴴ * b k = 1) ∧ ∃ C : ℝ, ∀ k k' i j, ‖b k i j - b k' i j‖ ≤ C * dist k k' := by
  obtain ⟨a, one⟩ := one
  obtain ⟨K, f, σ, c, i, cf, onto, emb, e⟩ := exists_image (induced π ht)
  have entry (g a b i j) : σ (f g) (a, i) (b, j) = extend π ((t a)⁻¹ * g * t b) i j := by rw [e]; rfl
  have ker : f.ker ≤ O.toSubgroup := fun g (z : f g = 1) => by_contra fun n => by
    obtain ⟨i⟩ : Nonempty π.ι := ‹_›
    simpa [z, one, extend_notMem π n] using entry g a a i i
  have mem (g) : f g ∈ O.toSubgroup.map f ↔ g ∈ O := SetLike.ext_iff.1 (Subgroup.comap_map_eq_self ker) g
  have o : IsOpen (O.toSubgroup.map f : Set K) := (cf.isClosedMap.isQuotientMap cf onto).isOpen_preimage.1 (by
    convert O.isOpen; exact Set.ext mem)
  let b (k : K) : Matrix π.ι π.ι ℂ := of fun i j => ∑ c, σ k (a, i) (c, j)
  have row (g c) (m : g * t c ∈ O) : b (f g) = extend π (g * t c) := Matrix.ext fun i j => by
    simp only [b, of_apply, entry, one, inv_one, one_mul]
    exact Fintype.sum_eq_single c fun d n => by simp [extend_notMem π fun k => n ((exists_right ht g).unique k m)]
  refine ⟨K, f, _, cf, onto, emb, fun g => ?_, ⟨_, o⟩, b, mem, fun g h => ?_, onto.forall.2 fun g => ?_, ?_⟩
  · simp only [trace, diag]
    exact (Fintype.sum_prod_type _).trans (by simp only [entry])
  · rw [row g a (by simpa [one] using h), one, mul_one, extend_mem]
  · obtain ⟨c, m, -⟩ := exists_right ht g
    rw [row g c m, ← extend_inv, ← extend_mul π (inv_mem m), inv_mul_cancel, extend_one]
  · obtain ⟨C, l, -⟩ := emb
    refine ⟨∑ _ : Q, (C : ℝ), fun k k' i j => ?_⟩
    simp only [b, of_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun c _ => ?_
    rw [← dist_eq_norm]
    exact (dist_pi_le_iff (by positivity)).1 ((dist_pi_le_iff (by positivity)).1 (l.dist_le_mul k k') (a, i)) (c, j)

end ShtukaTheory.Positive.Realise
