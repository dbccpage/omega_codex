import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.Basic

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.PreGround

variable {Λ : DepthSpace} (C : PreGround Λ) (S T : C.Sub) (P Q R : C.Loc) (δ : Λ) (m : Move) (Y Z : C.Lat)

local notation "ev" => C.move (Move.rename IndexRelabelling.even)
local notation "od" => C.move (Move.rename IndexRelabelling.odd)

theorem exchange_mul : C.act (.rename Move.exchange) (C.mul P Q) = C.mul Q P :=
  C.mul_comm (by simp) (by simp) P Q

theorem mul_sup : C.mul P (Q ⊔ R) = C.mul P Q ⊔ C.mul P R := by
  simp only [← C.exchange_mul _ P, C.sup_mul, map_sup]

theorem mul_inf : C.mul P (Q ⊓ R) = C.mul P Q ⊓ C.mul P R := by
  simp only [← C.exchange_mul _ P, C.inf_mul, map_inf]

theorem mul_vadd : C.mul P (δ +ᵥ Q) = δ +ᵥ C.mul P Q := by
  simp only [← C.exchange_mul _ P, C.vadd_mul, C.act_vadd]

theorem mul_le_mul {P P' Q Q' : C.Loc} (h : P ≤ P') (k : Q ≤ Q') : C.mul P Q ≤ C.mul P' Q' :=
  (Monotone.of_map_inf (f := (C.mul · Q)) (C.inf_mul · · Q) h).trans (Monotone.of_map_inf (C.mul_inf P') k)

theorem restrict_even_mul : C.restrict (ev S) (C.mul P Q) = C.mul (C.restrict S P) Q := by
  have span : C.span (C.mul (C.restrict S P) Q) = C.span (C.restrict (ev S) (C.mul P Q)) := by
    simp [C.span_mul, inf_assoc]
  have le : C.mul (C.restrict S P) Q ≤ C.restrict (ev S) (C.mul P Q) :=
    C.le_restrict_iff.2 ⟨C.mul_le_mul (C.le_restrict_iff.1 le_rfl).1 le_rfl, by simp [span]⟩
  refine (le.eq_of_not_lt fun lt => (C.deg_lt lt span).ne ?_).symm
  have := C.deg_quotient (inf_le_right (a := S) (b := C.span P)) (bot_le (a := C.span Q))
  rw [map_bot, inf_bot_eq, sup_bot_eq, map_inf, inf_assoc, ← C.span_mul, C.restrict_inf_span, C.restrict_inf_span,
    C.deg_eq_zero (P := C.restrict ⊥ Q) (by simp), C.val_bot, C.deg_mul] at this
  rw [C.deg_mul, C.span_restrict]
  linarith

theorem restrict_odd_mul : C.restrict (od T) (C.mul P Q) = C.mul P (C.restrict T Q) := by
  rw [← C.exchange_mul (C.restrict T Q), ← restrict_even_mul, C.act_restrict, exchange_mul,
    C.move_laws.rename_rename, Move.even_trans_exchange]

theorem restrict_inf_mul : C.restrict (ev S ⊓ od T) (C.mul P Q) = C.mul (C.restrict S P) (C.restrict T Q) := by
  rw [← C.restrict_restrict, restrict_odd_mul, restrict_even_mul]

@[simps] def actBounded : C.Lat := ⟨C.act m Y, Y.2.imp fun δ h => by
  simpa only [C.act_vadd, C.act_o] using OrderHomClass.mono (C.act m) h⟩

@[simps] def mulBounded : C.Lat := ⟨C.mul Y Z, by
  obtain ⟨δ, h⟩ := Y.2
  obtain ⟨η, k⟩ := Z.2
  have := C.mul_le_mul h k
  rw [C.vadd_mul, mul_vadd, C.mul_o, C.act_o, ← add_vadd] at this
  exact ⟨_, this⟩⟩

theorem deg_mul_bounded : C.deg (C.mul Y Z) = C.deg Y + C.deg Z := by simp [C.deg_mul, C.span_coe]

theorem deg_restrict_inf : C.deg (C.restrict (ev S ⊓ od T) (C.mul Y Z)) =
    val T * C.deg (C.restrict S Y) + val S * C.deg (C.restrict T Z) := by
  simp [restrict_inf_mul, C.deg_mul, C.span_coe]

theorem deg_restrict_sup :
    C.deg (C.restrict (ev S ⊔ od T) (C.mul Y Z)) + C.deg (C.restrict (ev S ⊓ od T) (C.mul Y Z)) =
      C.deg (C.restrict (ev S) (C.mul Y Z)) + C.deg (C.restrict (od T) (C.mul Y Z)) := by
  have := C.deg_quotient (S := S) (T := T) (P := Y) (Q := Z) (by simp [C.span_coe]) (by simp [C.span_coe])
  simp only [restrict_inf_mul, restrict_even_mul, restrict_odd_mul, C.deg_mul, C.span_restrict, C.span_coe, map_top,
    inf_top_eq, top_inf_eq, C.val_top] at this ⊢
  linarith

theorem deg_restrict_le {S' S T' T X : C.Sub} {a b h k : ℝ} (leS : S' ≤ S) (leT : T' ≤ T)
    (hS : ∀ X, S' ≤ X → X ≤ S → C.deg (C.restrict X Y) - C.deg (C.restrict S' Y) - a * (val X - val S') ≤ h)
    (hT : ∀ X, T' ≤ X → X ≤ T → C.deg (C.restrict X Z) - C.deg (C.restrict T' Z) - b * (val X - val T') ≤ k)
    (lo : ev S' ⊓ od T ⊔ ev S ⊓ od T' ≤ X) (hi : X ≤ ev S ⊓ od T) :
    C.deg (C.restrict X (C.mul Y Z)) - C.deg (C.restrict (ev S' ⊓ od T ⊔ ev S ⊓ od T') (C.mul Y Z)) -
      (a + b) * (val X - val (ev S' ⊓ od T ⊔ ev S ⊓ od T')) ≤ (val T - val T') * h + (val S - val S') * k := by
  have twice {U V : C.Sub} (le : U ≤ V) (P) : C.restrict U (C.restrict V P) = C.restrict U P := by
    rw [C.restrict_restrict, inf_eq_left.2 le]
  have := @excessLE _ C S' (C.restrict S Y) T' (C.restrict T Z) a b h k
  simp only [PreBundle.ExcessLE, C.span_mul, C.span_restrict, C.span_coe, inf_top_eq, twice leS, twice leT] at this
  have := this leS leT (fun X lo hi => by rw [twice hi]; exact hS X lo hi)
    (fun X lo hi => by rw [twice hi]; exact hT X lo hi) X lo hi
  rwa [← restrict_inf_mul, twice hi, twice (lo.trans hi)] at this

end FontaineMazurTheory.PreGround
