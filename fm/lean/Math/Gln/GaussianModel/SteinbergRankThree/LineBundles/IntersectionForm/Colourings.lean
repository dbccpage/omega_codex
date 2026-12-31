import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.CornerSum

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Half.Vertex Lam Set MeasureTheory Function
open scoped MatrixGroups

variable [Datum] {P Λ H V : Type} [Leaf P] [Group Λ] [MulAction Λ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Λ H] [IsLamination P Λ H]
  {x x' : Map P Λ H Hs Γ G} {s : SL(3, ℚ_[ℓ])} {z : Hs}

omit [Datum] in
theorem perm_three {α β : Type*} (F : α → α → α → β) (a : ∀ u v w, F u v w = F v u w) (b : ∀ u v w, F u v w = F u w v) (J : Fin 3 → α)
    (π : Equiv.Perm (Fin 3)) : F (J (π 0)) (J (π 1)) (J (π 2)) = F (J 0) (J 1) (J 2) := by
  have : (π 0, π 1, π 2) ∈ [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] := by revert π; decide
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  obtain h | h | h | h | h | h := this <;> simp only [h] <;> grind

def typeOf (v : Vertex) : Fin 3 := v.type

theorem type_sl_corner (s : SL(3, ℚ_[ℓ])) (k : Fin 3) : typeOf (corner s.toGL k) = k :=
  (type_corner _ k).trans (by simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, s.2, Padic.valuation_one]; fin_cases k <;> rfl)

theorem affine_of_type (h : s⁻¹ • z ∈ chamber) {m : Vertex → ℝ} (k : Fin 3) (t : ∀ v, m v ≠ 0 → typeOf v = k) :
    affine m z = m (corner s.toGL k) * hat (corner s.toGL k) z := by
  rw [affine_eq (s := s.toGL) (by rwa [← map_inv]), Fintype.sum_eq_single k]
  exact fun j n => by_contra fun e => n ((type_sl_corner s j).symm.trans (t _ (left_ne_zero_of_mul e)))

def colourHat [DecidableEq V] (c : Vertex → V) (j : V) : Hs → ℝ := affine fun v => if c v = j then 1 else 0

theorem colourHat_nonneg [DecidableEq V] (c : Vertex → V) (j z) : 0 ≤ colourHat c j z :=
  (affine_const 0 z).ge.trans (affine_mono (fun _ => by positivity) z)

theorem colourHat_eq [DecidableEq V] (h : s⁻¹ • z ∈ chamber) {c : Vertex → V} {j} (k : Fin 3) (t : ∀ v, c v = j → typeOf v = k) :
    colourHat c j z = if c (corner s.toGL k) = j then typeHat k z else 0 := by
  change _ = ite _ (colourHat typeOf k z) _
  rw [colourHat, colourHat, affine_of_type h k (by simpa using t), affine_of_type h k (by simp)]; simp [type_sl_corner]

theorem IsTopForm.sum_colours {p A B} (h : IsTopForm p A B) (tame : (x.line (polarisation.line G)).Tame p) {F : AllPlacesGroup₂ → ℝ} (co : Continuous F)
    (pe : Γ.Periodic F) (iw : ∀ g s t, corner s.toGL = corner t.toGL → F (g, s) = F (g, t)) [Fintype V] [DecidableEq V] (ty : V → Fin 3)
    (q : V → H → P → ℝ) (K : (Fin 3 → V) → ℝ) (v : ∀ j, IsVertical Λ (q j) ∧ 0 ≤ q j) (inj : ∀ J, K J ≠ 0 → Injective (ty ∘ J)) {ε} (ε₀ : 0 ≤ ε)
    (near : ∀ p ∈ A, ∃ c : Vertex → V, (∀ v, typeOf v = ty (c v)) ∧ (∀ j, q j p.1 p.2 = colourHat c j (x.leaf p.2)) ∧
      ∀ (s) (π : Equiv.Perm (Fin 3)), |K (c ∘ corner s.toGL ∘ π) - F (x.base p.1, s)| ≤ ε) :
    let m := B 1 (x.line (polarisation.line G)) (x.line (polarisation.line G))
    |cornerDegree * ∑ J, K J * B (q (J 0)) (vert Λ (q (J 1))) (vert Λ (q (J 2))) - 6 * (m * ∫ y, F y ∂Γ.prob)| ≤ 6 * (cornerBound * m * ε) := by
  intro m
  choose r o using exists_smul_mem_chamber
  have hats {s : SL(3, ℚ_[ℓ])} {z} (h : s⁻¹ • z ∈ chamber) {c : Vertex → V} (t : ∀ v, typeOf v = ty (c v)) {J : Fin 3 → V} (e : ty ∘ J = id) (k) :=
    colourHat_eq h (c := c) (j := J k) k fun v l => (t v).trans (l ▸ congrFun e k)
  have k := h.sum_near tame (φ := fun g z => centreHat z * F (g, (r z)⁻¹)) co pe ?_ {J : Fin 3 → V | ty ∘ J = id}
    (fun J => (∑ π : Equiv.Perm (Fin 3), K (J ∘ π)) / 6) (fun J k => q (J k)) (fun _ _ => v _) ?_ ε₀ ?_
  · have sym := perm_three (fun a b c => B (q a) (vert Λ (q b)) (vert Λ (q c))) (fun a b c => h.swap (v a).1 (v b).1 (tame_vert ..))
      fun a b c => h.comm (v a).1 (tame_vert ..) (tame_vert ..)
    generalize e : (fun J : Fin 3 → V => B (q (J 0)) (vert Λ (q (J 1))) (vert Λ (q (J 2)))) = b
    simp only [funext_iff] at e; simp only [e] at k ⊢
    replace sym (J) (π : Equiv.Perm (Fin 3)) : b (J ∘ π) = b J := by rw [← e, ← e]; exact sym J π
    suffices ∑ J, K J * b J = 6 * ∑ J with ty ∘ J = id, (∑ π : Equiv.Perm (Fin 3), K (J ∘ π)) / 6 * b J by
      rw [this, mul_left_comm, ← mul_sub, abs_mul, Nat.abs_ofNat]; gcongr
    have one : ∀ t : Fin 3 → Fin 3, Injective t → Finset.card {π : Equiv.Perm (Fin 3) | t = π} = 1 := by decide
    calc _ = ∑ J, ∑ π : Equiv.Perm (Fin 3), if ty ∘ J = π then K J * b J else 0 := Finset.sum_congr rfl fun J _ => by
            by_cases n : K J = 0
            · simp [n]
            rw [← Finset.sum_filter, Finset.sum_const, one _ (inj J n), one_smul]
      _ = ∑ J, ∑ π : Equiv.Perm (Fin 3), if ty ∘ J = id then K (J ∘ π) * b J else 0 := by
        rw [Finset.sum_comm, eq_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => Fintype.sum_bijective _ π.bijective.comp_right _ _ fun J => ?_
        rw [sym]; exact if_congr (π.surjective.injective_comp_right.eq_iff (b := id)).symm rfl rfl
      _ = _ := by rw [Finset.sum_filter, Finset.mul_sum]; congr! with J; split <;> simp [← Finset.sum_mul]; ring
  · refine fun g s z l => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => iw _ _ _ (funext fun k => by_contra fun e => n ?_))
    have t (v) (e : id v = corner s.toGL k) := (congrArg typeOf e).trans (type_sl_corner s k)
    have := (colourHat_eq l k t).symm.trans (colourHat_eq (s := (r z)⁻¹) (by simpa using o z) k t)
    rw [id, id, ite_eq_left rfl, ite_eq_right e] at this
    exact (centreHat_nonneg z).antisymm' (this ▸ by fin_cases k; exacts [inf_le_of_left_le inf_le_left, inf_le_of_left_le inf_le_right, inf_le_right])
  · intro J e p i l k
    obtain ⟨c, t, f, -⟩ := near p i
    have l := (l k).ne'
    rw [f, hats (s := (r (x.leaf p.2))⁻¹) (by simpa using o _) t (Finset.mem_filter.1 e).2] at l ⊢
    exact ite_eq_left (ite_ne_right_iff.1 l).1
  · intro p i
    obtain ⟨c, t, f, l⟩ := near p i
    have y := @hats (r (x.leaf p.2))⁻¹ (x.leaf p.2) (by simpa using o _) c t
    generalize (r (x.leaf p.2))⁻¹ = s at *
    have e : ty ∘ c ∘ corner s.toGL = id := funext fun k => (t _).symm.trans (type_sl_corner s k)
    simp only [Pi.inf_apply, f]
    rw [Finset.sum_eq_single_of_mem (c ∘ corner s.toGL) (by simpa using e)]
    · simp only [y e]; simp only [comp_apply, ite_true]
      rw [mul_comm]; erw [← mul_sub]; rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg (centreHat_nonneg _)).trans_le (centreHat_le_one _))).trans ?_
      have := (Finset.abs_sum_le_sum_abs _ .univ).trans (Finset.sum_le_sum fun π _ => l s π)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, show Fintype.card (Equiv.Perm (Fin 3)) = 6 from rfl, nsmul_eq_mul,
        Nat.cast_ofNat, abs_le, comp_assoc] at this ⊢
      constructor <;> linarith [this.1, this.2]
    · intro J j n
      obtain ⟨k, n⟩ := ne_iff.1 n.symm
      have := (y (Finset.mem_filter.1 j).2 k).trans (ite_eq_right n)
      refine mul_eq_zero_of_right _ (le_antisymm (this ▸ ?_) (by simp [colourHat_nonneg]))
      fin_cases k <;> simp

structure IsSteinberg (f : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℝ) : Prop where
  continuous : Continuous fun x : Gt × _ => f x.1 x.2
  left (δ h s) : f (unitAddr δ * h) (unitMat δ * s) = f h s
  harmonic (h) : IsHarmonic (f h)

theorem colourHat_smul [DecidableEq V] (c : Vertex → V) (j) (γ : GL (Fin 3) ℚ_[ℓ]) (z) :
    colourHat c j (γ • z) = colourHat (fun v => c (γ • v)) j z := affine_smul ..

theorem colourHat_inf {V' : Type} [DecidableEq V] [DecidableEq V'] {c : Vertex → V} {c' : Vertex → V'} {j j'} (k : Fin 3)
    (t : ∀ v, c v = j → typeOf v = k) (t' : ∀ v, c' v = j' → typeOf v = k) (z) :
    colourHat c j z ⊓ colourHat c' j' z = colourHat (fun v => (c v, c' v)) (j, j') z := by
  obtain ⟨s, h⟩ := exists_smul_mem_chamber z
  rw [← inv_inv s] at h
  rw [colourHat_eq h k t, colourHat_eq h k t', colourHat_eq h k fun v e => t v (congrArg Prod.fst e)]
  have := (typeHat_mem k z).1
  grind

def cochainMul (f f' : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℝ) (u : Gt) (y : AllPlacesGroup₂) : ℝ := f y.1 y.2.toGL * f' (y.1 * u.1⁻¹) y.2.toGL

namespace IsSteinberg
variable {f f' : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℝ} (a : IsSteinberg f) (b : IsSteinberg f')
include a b

theorem continuous_mul : Continuous (uncurry (cochainMul f f')) :=
  have := Matrix.SpecialLinearGroup.continuous_toGL (n := Fin 3) (R := ℚ_[ℓ])
  have := G.isOpenEmbedding_toGt.continuous
  (a.continuous.comp (f := fun x : Gt × AllPlacesGroup₂ => (G.toGt x.2.1, x.2.2.toGL)) (by fun_prop)).mul
    (b.continuous.comp (f := fun x : Gt × AllPlacesGroup₂ => (G.toGt x.2.1 * x.1⁻¹, x.2.2.toGL)) (by fun_prop))

theorem periodic (u) : Γ.Periodic (cochainMul f f' u) := fun γ y => by
  have e : (Γ.toSL γ).toGL = unitMat γ := Units.ext rfl
  simp [cochainMul, e, mul_assoc, a.left, b.left]

theorem corner_congr (u g) (s t : SL(3, ℚ_[ℓ])) (e : corner s.toGL = corner t.toGL) : cochainMul f f' u (g, s) = cochainMul f f' u (g, t) := by
  simp only [cochainMul, ← cochain_corner (a.harmonic _), ← cochain_corner (b.harmonic _), e]

theorem cochain_mul (g g' : G) (δ : Dˣ) (s : SL(3, ℚ_[ℓ])) (π : Equiv.Perm (Fin 3)) :
    let v := corner s.toGL ∘ π
    cochain (f g) (v 0) (v 1) (v 2) * cochain (f' g') (unitMat δ • v 0) (unitMat δ • v 1) (unitMat δ • v 2) =
      cochainMul f f' (Lam.shift g g' δ) (g, s) := by
  refine (perm_three (fun u v w => cochain (f g) u v w * cochain (f' g') (unitMat δ • u) (unitMat δ • v) (unitMat δ • w)) (fun u v w => ?_)
    (fun u v w => ?_) _ π).trans ?_
  · rw [cochain_swap (a.harmonic _) u, cochain_swap (b.harmonic _) (_ • u), neg_mul_neg]
  · rw [cochain_swap (a.harmonic _) w, cochain_swap (b.harmonic _) (_ • w), neg_mul_neg, cochain_rotate (a.harmonic _) w,
      cochain_rotate (b.harmonic _) (_ • w)]
  · simp only [smul_corner, cochain_corner (a.harmonic _), cochain_corner (b.harmonic _), cochainMul]
    rw [← b.left δ _ s.toGL]; simp [Lam.shift, mul_assoc]

end IsSteinberg
end SteinbergRankThree.Bundles
