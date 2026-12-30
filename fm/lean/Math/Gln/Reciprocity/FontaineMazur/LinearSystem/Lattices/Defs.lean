import Gln.Reciprocity.FontaineMazur.LinearSystem.LocalPermutations

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

structure PreBundle (Λ : DepthSpace) where
  Sub : Type 1
  [subLattice : Lattice Sub]
  [subBounded : BoundedOrder Sub]
  [subMetric : MetricLattice Sub]
  [subSmall : Small.{0} Sub]
  val_bot : val (⊥ : Sub) = 0
  val_top : val (⊤ : Sub) = 1
  Loc : Type 1
  [locLattice : Lattice Loc]
  [locSmall : Small.{0} Loc]
  [twist : AddAction Λ Loc]
  span : LatticeHom Loc Sub
  deg : Loc → ℝ
  deg_modular : ∀ P Q, deg (P ⊔ Q) + deg (P ⊓ Q) = deg P + deg Q
  deg_lt : ∀ {P Q}, P < Q → span P = span Q → deg P < deg Q
  deg_eq_zero : ∀ {P}, span P = ⊥ → deg P = 0
  restrict : Sub → Loc → Loc
  le_restrict_iff : ∀ {T P Q}, Q ≤ restrict T P ↔ Q ≤ P ∧ span Q ≤ T
  span_restrict : ∀ T P, span (restrict T P) = T ⊓ span P
  vadd_mono : ∀ δ : Λ, Monotone fun P : Loc => δ +ᵥ P
  inf_vadd : ∀ (δ δ' : Λ) (P : Loc), (δ ⊓ δ') +ᵥ P = (δ +ᵥ P) ⊓ (δ' +ᵥ P)
  span_vadd : ∀ (δ : Λ) P, span (δ +ᵥ P) = span P
  deg_vadd : ∀ (δ : Λ) P, deg (δ +ᵥ P) = deg P + size δ * val (span P)
  o : Loc
  span_o : span o = ⊤
  deg_o : deg o = 0
  exists_le : ∀ P, ∃ δ : Λ, P ≤ δ +ᵥ o
  deg_nonpos : ∀ T, deg (restrict T o) ≤ 0
  isComplete : ∀ c, IsComplete {T | c ≤ deg (restrict T o)}

namespace PreBundle

attribute [instance] subLattice subBounded subMetric subSmall locLattice locSmall twist
attribute [simp] val_bot val_top span_restrict span_vadd deg_vadd span_o deg_o

variable {Λ : DepthSpace} (C : PreBundle Λ)

def Lat : Sublattice C.Loc where
  carrier := {P | ∃ δ : Λ, δ +ᵥ C.o ≤ P}
  supClosed' _ h _ _ := h.imp fun _ => le_sup_of_le_left
  infClosed' := fun _ ⟨δ, h⟩ _ ⟨δ', h'⟩ => ⟨δ ⊓ δ', (C.inf_vadd ..).trans_le (inf_le_inf h h')⟩

instance : AddAction Λ C.Lat where
  vadd δ Y := ⟨δ +ᵥ Y.1, let ⟨η, h⟩ := Y.2; ⟨δ + η, (add_vadd ..).trans_le (C.vadd_mono δ h)⟩⟩
  zero_vadd _ := Subtype.ext (zero_vadd ..)
  add_vadd _ _ _ := Subtype.ext (add_vadd ..)

@[simp] theorem coe_vadd (δ : Λ) (Y : C.Lat) : (δ +ᵥ Y).1 = δ +ᵥ Y.1 := rfl

@[simps] def unit : C.Lat := ⟨C.o, 0, (zero_vadd ..).le⟩

@[simps] def cut (T : C.Sub) (Y Z : C.Lat) : C.Lat := ⟨C.restrict T Y ⊔ Z, Z.2.imp fun _ => le_sup_of_le_right⟩

structure Completion (E : Bundle Λ) where
  sub : BoundedLatticeHom C.Sub E.Sub
  val_sub : ∀ T, val (sub T) = val T
  finDeg_iff : ∀ {S : E.Sub}, S.FinDeg ↔ ∃ T, sub T = S
  deg_sub : ∀ T, (sub T).deg = C.deg (C.restrict T C.o)
  lat : LatticeHom C.Lat E.Lat
  denseRange_lat : DenseRange lat
  val_lat : ∀ Y, val (lat Y) = C.deg Y
  lat_unit : lat C.unit = E.o
  lat_vadd : ∀ (δ : Λ) Y, lat (δ +ᵥ Y) = δ +ᵥ lat Y
  lat_cut : ∀ T Y Z, lat (C.cut T Y Z) = (sub T).cut (lat Y) (lat Z)
  lat_deg : ∀ Y T, (lat Y).deg (sub T) = C.deg (C.restrict T Y)

def ExcessLE (S : C.Sub) (P : C.Loc) (a h : ℝ) : Prop :=
  ∀ X, S ≤ X → X ≤ C.span P → C.deg (C.restrict X P) - C.deg (C.restrict S P) - a * (val X - val S) ≤ h

end PreBundle

open IndexRelabelling in
structure PreGround (Λ : DepthSpace) extends PreBundle Λ where
  move : Move → BoundedLatticeHom Sub Sub
  move_laws : Move.Laws (move · ·)
  val_move : ∀ m T, val (move m T) = val T
  val_inf : ∀ S T, val (move (.rename even) S ⊓ move (.rename odd) T) = val S * val T
  act : Move → LatticeHom Loc Loc
  act_laws : Move.Laws (act · ·)
  span_act : ∀ m P, span (act m P) = move m (span P)
  deg_act : ∀ m P, deg (act m P) = deg P
  act_restrict : ∀ m T P, act m (restrict T P) = restrict (move m T) (act m P)
  act_vadd : ∀ m (δ : Λ) P, act m (δ +ᵥ P) = δ +ᵥ act m P
  act_o : ∀ m, act m o = o
  mul : Loc → Loc → Loc
  span_mul : ∀ P Q, span (mul P Q) = move (.rename even) (span P) ⊓ move (.rename odd) (span Q)
  deg_mul : ∀ P Q, deg (mul P Q) = val (span Q) * deg P + val (span P) * deg Q
  sup_mul : ∀ P P' Q, mul (P ⊔ P') Q = mul P Q ⊔ mul P' Q
  inf_mul : ∀ P P' Q, mul (P ⊓ P') Q = mul P Q ⊓ mul P' Q
  vadd_mul : ∀ (δ : Λ) P Q, mul (δ +ᵥ P) Q = δ +ᵥ mul P Q
  mul_o : ∀ P, mul P o = act (.rename even) P
  perm_mul : ∀ g P Q, act (.perm (pushPerm even g)) (mul P Q) = mul (act (.perm g) P) Q
  mul_natural : ∀ {f g h : ℕ ↪ ℕ}, even.trans h = f.trans even → odd.trans h = g.trans odd →
    ∀ P Q, act (.rename h) (mul P Q) = mul (act (.rename f) P) (act (.rename g) Q)
  mul_comm : ∀ {h : ℕ ↪ ℕ}, even.trans h = odd → odd.trans h = even → ∀ P Q, act (.rename h) (mul P Q) = mul Q P
  mul_assoc : ∀ {h : ℕ ↪ ℕ}, (even.trans even).trans h = even →
    (odd.trans even).trans h = even.trans odd → odd.trans h = odd.trans odd →
    ∀ P Q R, act (.rename h) (mul (mul P Q) R) = mul P (mul Q R)
  deg_quotient : ∀ {S P T Q}, S ≤ span P → T ≤ span Q →
    deg (mul P Q) - deg (restrict (move (.rename even) S ⊓ move (.rename odd) (span Q) ⊔
        move (.rename even) (span P) ⊓ move (.rename odd) T) (mul P Q)) =
      (val (span Q) - val T) * (deg P - deg (restrict S P)) + (val (span P) - val S) * (deg Q - deg (restrict T Q))
  excessLE : ∀ {S P T Q a b h k}, S ≤ span P → T ≤ span Q →
    toPreBundle.ExcessLE S P a h → toPreBundle.ExcessLE T Q b k →
    toPreBundle.ExcessLE (move (.rename even) S ⊓ move (.rename odd) (span Q) ⊔
        move (.rename even) (span P) ⊓ move (.rename odd) T) (mul P Q) (a + b)
      ((val (span Q) - val T) * h + (val (span P) - val S) * k)
  exists_constants : ∀ n : ℕ, 0 < n → ∃ c : BoundedLatticeHom (Submodule ℚ (Fin n → ℚ)) Sub,
    ∀ V, val (c V) = (Module.finrank ℚ V : ℝ) / n ∧ 0 ≤ deg (restrict (c V) o)

end FontaineMazurTheory
