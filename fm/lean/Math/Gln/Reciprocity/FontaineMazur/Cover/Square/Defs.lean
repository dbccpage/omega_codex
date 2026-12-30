import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces

noncomputable section

open Real MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] {F F' D D' : Pt K → ℝ}

def Fits (F D D' : Pt K → ℝ) : Prop :=
  ∀ x y, 0 < D x → 0 < D' y → x.freq * D x + y.freq * D' y ≤ y.freq * F (x⁻¹ * y)

theorem fits_reflect : Fits (reflect F) D' D ↔ Fits F D D' := by
  have e (x y : Pt K) : x.freq * reflect F (y⁻¹ * x) = y.freq * F (x⁻¹ * y) := by
    simp only [reflect, Pt.frequency_mul, Pt.frequency_inv, mul_inv_rev, inv_inv]
    field_simp
  exact ⟨fun h x y a b => by linarith [h y x b a, e x y], fun h y x b a => by linarith [h x y a b, e x y]⟩

theorem Fits.left (h : Fits F D D') (g : Pt K) : Fits F (left g D) (left g D') := fun x y a b => by
  have := h _ _ a b
  simp only [Pt.frequency_mul, mul_assoc, ← mul_add, mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  exact le_of_mul_le_mul_left this (Pt.frequency_pos₂ _)

theorem Fits.right (h : Fits F D D') (k : Pt K) : Fits (Cover.left k F) (right k D) D' := fun x y a b => by
  simpa [Cover.right, Cover.left, mul_assoc] using h (x * k) y (pos_of_mul_pos_right a k.frequency_pos₂.le) b

theorem Fits.mono {A A' : Pt K → ℝ} (h : Fits F D D') (hF : F ≤ F') (le : A ≤ D) (le' : A' ≤ D') : Fits F' A A' :=
  fun x y a b => by
    grw [le x, le' y, ← hF (x⁻¹ * y)]
    exact h x y (a.trans_le (le x)) (b.trans_le (le' y))

variable [SheetGroup K] {Λ : DepthSpace} {E E' T : Bundle Λ}

def square (S S' : (Pt K → ℝ) → T.Sub) (F : Pt K → ℝ) : T.Sub :=
  ⨅ (D) (D') (_ : IsBump D) (_ : IsBump D') (_ : Fits F D D'), S D ⊔ S' D'

abbrev _root_.FontaineMazurTheory.Tensor.square (t : Tensor E E' T) (S : (Pt K → ℝ) → E.Sub) (S' : (Pt K → ℝ) → E'.Sub)
    (F : Pt K → ℝ) : T.Sub := Cover.square (fun D => t.left (S D)) (fun D => t.right (S' D)) F

variable {S S' : (Pt K → ℝ) → T.Sub} {U : T.Sub}

theorem le_square_iff : U ≤ square S S' F ↔ ∀ D D', IsBump D → IsBump D' → Fits F D D' → U ≤ S D ⊔ S' D' := by
  simp only [square, le_iInf_iff]

theorem square_le (hD : IsBump D) (hD' : IsBump D') (h : Fits F D D') : square S S' F ≤ S D ⊔ S' D' :=
  le_square_iff.1 le_rfl D D' hD hD' h

theorem square_anti (h : F ≤ F') : square S S' F' ≤ square S S' F :=
  le_square_iff.2 fun _ _ a b c => square_le a b (c.mono h le_rfl le_rfl)

variable (S S' F)

theorem square_reflect : square S' S (reflect F) = square S S' F :=
  le_antisymm (le_square_iff.2 fun _ _ a b c => (square_le b a (fits_reflect.2 c)).trans (sup_comm ..).le)
    (le_square_iff.2 fun _ _ a b c => (square_le b a (fits_reflect.1 c)).trans (sup_comm ..).le)

theorem _root_.FontaineMazurTheory.Tensor.square_swap (t : Tensor E E' T) (S S') : t.swap.square S' S (reflect F) = t.square S S' F :=
  square_reflect ..

theorem _root_.FontaineMazurTheory.Embedding.sub_square (e : Embedding T E) :
    e.sub (square S S' F) = square (fun D => e.sub (S D)) (fun D => e.sub (S' D)) F := by
  simp only [square, e.sub_iInf, map_sup]

theorem _root_.FontaineMazurTheory.Tensor.right_square (t : Tensor E T E') :
    t.right (square S S' F) = square (fun D => t.right (S D)) (fun D => t.right (S' D)) F := by
  simp only [square, t.right_iInf, map_sup]

theorem square_right (k : Pt K) : square (fun D => S (right k D)) S' F = square S S' (left k F) := by
  have bump {D : Pt K → ℝ} (h : IsBump D) (k : Pt K) : IsBump (right k D) :=
    ⟨fun _ => mul_nonneg k.frequency_pos₂.le (h.nonneg _), continuous_const.mul (h.continuous.comp (by fun_prop)),
      (h.hasCompactSupport.comp_homeomorph (.mulRight k)).mul_left⟩
  refine le_antisymm (le_square_iff.2 fun D D' a b c => ?_)
    (le_square_iff.2 fun _ _ a b c => square_le (bump a k) b (c.right k))
  have e : right k (right k⁻¹ D) = D := by ext; simp [right, k.frequency_pos₂.ne']
  have e' : left k⁻¹ (left k F) = F := by ext; simp [left]
  exact (square_le (bump a k⁻¹) b (e' ▸ c.right k⁻¹)).trans (by rw [e])

theorem square_zero (h : S 0 = ⊤) (h' : S' 0 = ⊤) : square S S' 0 = ⊤ := by
  refine top_unique (le_square_iff.2 fun D D' a b c => ?_)
  obtain rfl | lt := a.nonneg.eq_or_lt
  · simp [h]
  obtain rfl | lt' := b.nonneg.eq_or_lt
  · simp [h']
  obtain ⟨x, hx : 0 < D x⟩ := (Pi.lt_def.1 lt).2
  obtain ⟨y, hy : 0 < D' y⟩ := (Pi.lt_def.1 lt').2
  exact ((c x y hx hy).not_gt (by simp only [Pi.zero_apply, mul_zero]; positivity)).elim

end FontaineMazurTheory.Cover
