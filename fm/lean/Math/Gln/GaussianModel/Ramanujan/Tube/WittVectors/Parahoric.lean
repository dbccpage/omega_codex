import Gln.GaussianModel.Ramanujan.Tube.WittVectors.DigitFiltration

noncomputable section
namespace RamanujanBound.Witt
open Matrix
variable {F : Local} {R S I : Type} [CommRing R] [CommRing S] {ι κ : F.𝔽 →+* R} {ι' κ' : F.𝔽 →+* S} {e : ℕ}
  [Fintype I] [DecidableEq I] {T : Finset I}

theorem Step.δ_sum (s : Step ι κ e) {α : Type} {t : Finset α} {x : α → Witt ι} (h : ∀ a ∈ t, res (x a) = 0) :
    s.δ (∑ a ∈ t, x a) = ∑ a ∈ t, s.δ (x a) := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.sum_cons, s.δ_add h.1 (by rw [map_sum, Finset.sum_eq_zero h.2]), ih h.2]

theorem isUnit_matrix_iff {h : Matrix I I (Witt ι)} : IsUnit h ↔ IsUnit (h.map res) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, isUnit_iff, RingHom.map_det]; rfl

variable (ι T) in
def wt : Matrix I I (Witt ι) := diagonal fun i => if i ∈ T then ϖ ι else 1

@[simp] theorem map_wt (g : Witt ι →ₐ[F.O] Witt ι') : (wt ι T).map g = wt ι' T := by simp [wt, apply_ite g]

theorem wt_mul_compl : wt ι T * wt ι Tᶜ = ϖ ι • 1 := by
  rw [wt, wt, diagonal_mul_diagonal, smul_one_eq_diagonal]; congr 1; ext1 i; by_cases h : i ∈ T <;> simp [h]

theorem wt_compl_mul : wt ι Tᶜ * wt ι T = ϖ ι • 1 := by simpa using wt_mul_compl (ι := ι) (T := Tᶜ)

variable (ι T) in
def ParahoricSubring : Subring (Matrix I I (Witt ι)) where
  carrier := {h | ∀ i ∈ T, ∀ j ∉ T, res (h i j) = 0}
  zero_mem' := by simp
  one_mem' i a j b := by simp [ne_of_mem_of_not_mem a b]
  add_mem' h h' i a j b := by simp [h i a j b, h' i a j b]
  neg_mem' h i a j b := by simp [h i a j b]
  mul_mem' h h' i a j b := by
    rw [mul_apply, map_sum]
    exact Finset.sum_eq_zero fun l _ => by by_cases c : l ∈ T <;> simp [c, h i a l, (h' l · j b)]

theorem mem_parahoricSubring {h : Matrix I I (Witt ι)} : h ∈ ParahoricSubring ι T ↔ ∀ i ∈ T, ∀ j ∉ T, res (h i j) = 0 := .rfl

theorem mem_parahoric_iff_blockTriangular {h : Matrix I I (Witt ι)} : h ∈ ParahoricSubring ι T ↔ (h.map res).BlockTriangular fun i => decide (i ∈ T) := by
  simp only [mem_parahoricSubring, BlockTriangular, Bool.lt_iff, map_apply]; grind

theorem ParahoricSubring.isUnit_iff {h : ParahoricSubring ι T} : IsUnit h ↔ IsUnit h.1 := by
  refine ⟨fun u => u.map (ParahoricSubring ι T).subtype, fun u => ?_⟩
  obtain ⟨g, a, b⟩ := isUnit_iff_exists.1 u
  have := (isUnit_matrix_iff.1 u).invertible
  have m := blockTriangular_inv_of_blockTriangular (mem_parahoric_iff_blockTriangular.1 h.2)
  rw [inv_eq_right_inv (B := g.map res) (by rw [← Matrix.map_mul, a]; simp)] at m
  exact isUnit_iff_exists.2 ⟨⟨g, mem_parahoric_iff_blockTriangular.2 m⟩, Subtype.ext a, Subtype.ext b⟩

def ParahoricSubring.map (g : R →+* S) (h : ∀ c, g (ι c) = ι' c) : ParahoricSubring ι T →+* ParahoricSubring ι' T :=
  (Witt.map g h).toRingHom.mapMatrix.restrict _ _ fun _ m i a j b => by simp [m i a j b]

@[simp] theorem ParahoricSubring.coe_map (g : R →+* S) (h : ∀ c, g (ι c) = ι' c) (x : ParahoricSubring ι T) : (ParahoricSubring.map g h x).1 = x.1.map (Witt.map g h) := rfl

namespace Step
variable (s : Step ι κ e)

variable (T) in
def conj (h : Matrix I I (Witt ι)) : Matrix I I (Witt κ) :=
  .of fun i j => if i ∈ T then if j ∈ T then s.φ (h i j) else s.δ (h i j) else if j ∈ T then ϖ κ * s.φ (h i j) else s.φ (h i j)

theorem conj_apply (h : Matrix I I (Witt ι)) (i j : I) :
    s.conj T h i j = if i ∈ T then if j ∈ T then s.φ (h i j) else s.δ (h i j) else if j ∈ T then ϖ κ * s.φ (h i j) else s.φ (h i j) := rfl

def Φ : ParahoricSubring ι T →+* Matrix I I (Witt κ) where
  toFun h := s.conj T h
  map_zero' := by ext1 i j; simp [conj_apply]
  map_one' := by ext1 i j; obtain rfl | h := eq_or_ne i j <;> simp +contextual [conj_apply, *]
  map_add' g h := by
    ext1 i j
    by_cases a : i ∈ T <;> by_cases b : j ∈ T <;> simp [conj_apply, a, b, mul_add]
    exact s.δ_add (g.2 i a j b) (h.2 i a j b)
  map_mul' g h := by
    ext1 i j
    by_cases a : i ∈ T <;> by_cases b : j ∈ T <;>
      simp only [conj_apply, a, b, Subring.coe_mul, mul_apply, map_sum, Finset.mul_sum, reduceIte, map_mul]
    case neg =>
      rw [s.δ_sum fun l _ => by by_cases c : l ∈ T <;> simp [c, g.2 i a l, (h.2 l · j b)]]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with c
      · exact s.δ_mul _ (h.2 l c j b)
      · rw [mul_comm, s.δ_mul _ (g.2 i a l c), mul_comm]
    all_goals
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with c <;> first | ring1 | (rw [← s.ϖ_mul_δ (g.2 i a l c)]; ring1) | (rw [← s.ϖ_mul_δ (h.2 l c j b)]; ring1)

theorem Φ_apply (h : ParahoricSubring ι T) : s.Φ h = s.conj T h := rfl

theorem wt_mul_Φ (h : ParahoricSubring ι T) : wt κ T * s.Φ h = h.1.map s.φ * wt κ T := by
  ext1 i j
  by_cases a : i ∈ T <;> by_cases b : j ∈ T <;> simp [wt, Φ_apply, conj_apply, a, b, mul_comm _ (ϖ κ)]
  exact s.ϖ_mul_δ (h.2 i a j b)

theorem Φ_mul_wt (h : ParahoricSubring ι T) : s.Φ h * wt κ Tᶜ = wt κ Tᶜ * h.1.map s.φ := by
  ext1 i j
  by_cases a : i ∈ T <;> by_cases b : j ∈ T <;> simp [wt, Φ_apply, conj_apply, a, b, mul_comm _ (ϖ κ)]
  exact s.ϖ_mul_δ (h.2 i a j b)

theorem map_conj (s' : Step ι' κ' e) (g : R →+* S) (a : ∀ c, g (ι c) = ι' c) (b : ∀ c, g (κ c) = κ' c) (h : Matrix I I (Witt ι)) :
    (s.conj T h).map (map g b) = s'.conj T (h.map (map g a)) := by
  have u (x) : map g b (s.φ x) = s'.φ (map g a x) := by ext; simp
  have v (x) : map g b (s.δ x) = s'.δ (map g a x) := by ext; simp
  ext1 i j; simp [conj_apply, apply_ite (map g b), u, v]

end Step
end RamanujanBound.Witt
