import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.Product

noncomputable section

open MetricLattice ValuedModule Matrix

namespace FontaineMazurTheory.System

open Presentation

variable {Λ : DepthSpace} {M : System Λ}

variable (M) in
def Loc : Type 1 := Antisymmetrization M.Presentation (· ≤ ·)

namespace Loc

def mk (P : M.Presentation) : M.Loc := toAntisymmetrization _ P

theorem mk_surjective : Function.Surjective (mk (M := M)) := Quotient.mk_surjective

def lift (F : M.Presentation → M.Presentation) (h : Monotone F) : M.Loc → M.Loc :=
  Quotient.map F fun _ _ e => ⟨h e.1, h e.2⟩

def lift₂ (F : M.Presentation → M.Presentation → M.Presentation)
    (h : ∀ {P P' Q Q'}, P ≤ P' → Q ≤ Q' → F P Q ≤ F P' Q') : M.Loc → M.Loc → M.Loc :=
  Quotient.map₂ F fun _ _ e _ _ e' => ⟨h e.1 e'.1, h e.2 e'.2⟩

instance : Lattice M.Loc where
  __ : PartialOrder M.Loc := instPartialOrderAntisymmetrization
  sup := lift₂ .sum fun h h' => sum_le (h.trans Maps.inl.le) (h'.trans Maps.inr.le)
  inf := lift₂ .meet fun h h' => le_meet (Maps.fst.le.trans h) (Maps.snd.le.trans h')
  le_sup_left := mk_surjective.forall₂.2 fun _ _ => Maps.inl.le
  le_sup_right := mk_surjective.forall₂.2 fun _ _ => Maps.inr.le
  sup_le := mk_surjective.forall₃.2 fun _ _ _ => sum_le
  inf_le_left := mk_surjective.forall₂.2 fun _ _ => Maps.fst.le
  inf_le_right := mk_surjective.forall₂.2 fun _ _ => Maps.snd.le
  le_inf := mk_surjective.forall₃.2 fun _ _ _ => le_meet

theorem mk_le_mk {P Q : M.Presentation} (h : P.Maps Q) : mk P ≤ mk Q := h.le

theorem mk_eq_of_equiv {P Q : M.Presentation} (e : Q.ι ≃ P.ι) (twist : ∀ j, P.twist (e j) = Q.twist j)
    (row : ∀ j, P.row () (e j) = Q.row () j) (mem : ∀ x, x ∈ P.source ↔ x ∘ e ∈ Q.source) : mk P = mk Q :=
  (mk_le_mk (.of_equiv e twist row fun x => (mem x).1)).antisymm <| mk_le_mk <|
    .of_equiv e.symm (by simp [← twist]) (by simp [← row]) (by simp [mem, Function.comp_def])

theorem small (h : M.IsSmall) : Small.{0} M.Loc := by
  have (n : ℕ) := h (Fin n)
  refine small_of_surjective (f := fun w : Σ n, (Fin n → Λ) × {S : M.Sub (Fin n) // M.FinDeg S} ×
    Matrix Unit (Fin n) ℚ => mk ⟨w.2.1, w.2.2.1.1, w.2.2.2, w.2.2.1.2⟩) (mk_surjective.forall.2 fun P => ?_)
  let e := Fintype.equivFin P.ι
  exact ⟨⟨_, P.twist ∘ e.symm, ⟨_, P.finDeg.reindex e⟩, P.row.submatrix id e.symm⟩,
    mk_eq_of_equiv e (by simp) (by simp) (by simp)⟩

def span : LatticeHom M.Loc M.finiteSub where
  toFun := Quotient.lift Presentation.span fun _ _ h => (span_mono h.1).antisymm (span_mono h.2)
  map_sup' := mk_surjective.forall₂.2 span_sum
  map_inf' := mk_surjective.forall₂.2 span_meet

def deg : M.Loc → ℝ := Quotient.lift Presentation.deg fun _ _ h =>
  have eq := (span_mono h.1).antisymm (span_mono h.2)
  (deg_mono h.1 eq).antisymm (deg_mono h.2 eq.symm)

theorem deg_modular : ∀ Y Z : M.Loc, deg (Y ⊔ Z) + deg (Y ⊓ Z) = deg Y + deg Z :=
  mk_surjective.forall₂.2 Presentation.deg_modular

theorem eq_of_deg_le : ∀ {Y Z : M.Loc}, Y ≤ Z → span Y = span Z → deg Z ≤ deg Y → Y = Z :=
  @(mk_surjective.forall₂.2 fun _ _ le s d => le_antisymm le (ge_of_deg_eq le s ((deg_mono le s).antisymm d)))

theorem deg_le {Y Z : M.Loc} (le : Y ≤ Z) (eq : span Y = span Z) : deg Y ≤ deg Z :=
  (le_total _ _).elim id fun h => (congrArg deg (eq_of_deg_le le eq h)).le

def restrict (T : M.finiteSub) : M.Loc → M.Loc := lift (·.restrict T) fun _ _ h =>
  le_restrict_iff.2 ⟨(maps_restrict T).le.trans h, by simp⟩

theorem le_restrict_iff {T} : ∀ {Y Z : M.Loc}, Z ≤ restrict T Y ↔ Z ≤ Y ∧ span Z ≤ T :=
  @(mk_surjective.forall₂.2 fun _ _ => Presentation.le_restrict_iff)

theorem restrict_le (T) (Y : M.Loc) : restrict T Y ≤ Y := (le_restrict_iff.1 le_rfl).1

theorem restrict_of_le {T} {Y : M.Loc} (h : span Y ≤ T) : restrict T Y = Y :=
  (restrict_le ..).antisymm (le_restrict_iff.2 ⟨le_rfl, h⟩)

instance : AddAction Λ M.Loc where
  vadd δ := lift (·.shift δ) <| monotone_of_maps (Maps.shift le_rfl) fun s d => ⟨s, by rw [deg_shift, deg_shift, s, d]⟩
  zero_vadd := mk_surjective.forall.2 fun P => congrArg mk (show P.shift 0 = P by simp [shift])
  add_vadd δ η := mk_surjective.forall.2 fun P =>
    congrArg mk (show P.shift (δ + η) = (P.shift η).shift δ by simp only [shift, add_assoc, add_comm δ])

theorem vadd_mono (δ : Λ) : ∀ Y Z : M.Loc, Y ≤ Z → δ +ᵥ Y ≤ δ +ᵥ Z := mk_surjective.forall₂.2 <|
  monotone_of_maps (F := (·.shift δ)) (Maps.shift le_rfl) fun s d => ⟨s, by rw [deg_shift, deg_shift, s, d]⟩

theorem vadd_le_vadd {δ δ' : Λ} (h : δ ≤ δ') : ∀ Y : M.Loc, δ +ᵥ Y ≤ δ' +ᵥ Y :=
  mk_surjective.forall.2 fun _ => (Maps.rfl.shift h).le

@[simp] theorem span_vadd (δ : Λ) : ∀ Y : M.Loc, span (δ +ᵥ Y) = span Y := mk_surjective.forall.2 fun _ => rfl

theorem deg_vadd (δ : Λ) : ∀ Y : M.Loc, deg (δ +ᵥ Y) = deg Y + size δ * val (span Y) :=
  mk_surjective.forall.2 (deg_shift · δ)

variable (M) in
def o : M.Loc := mk (unit M)

@[simp] theorem span_o : span (o M) = ⊤ := Subtype.ext (Sub.map_one _)

theorem deg_restrict_o (T : M.finiteSub) : deg (restrict T (o M)) = M.deg 0 T.1 :=
  ((unit M).deg_restrict T).trans (by simp [ker, Sub.infKer])

theorem deg_o (h : M.IsNeutral) : deg (o M) = 0 := by
  rw [← restrict_of_le (Y := o M) le_top, deg_restrict_o]; exact h

theorem deg_eq_zero {Y : M.Loc} (h : span Y = ⊥) : deg Y = 0 := by
  rw [← restrict_of_le h.le]
  obtain ⟨P, rfl⟩ := mk_surjective Y
  exact (P.deg_restrict ⊥).trans (sub_self _)

theorem exists_le : ∀ Y : M.Loc, ∃ δ : Λ, Y ≤ δ +ᵥ o M := mk_surjective.forall.2 fun P =>
  (Finite.exists_le P.twist).imp fun δ h =>
    mk_le_mk (Q := (unit M).shift δ) ⟨P.row, fun _ i _ => by simpa using h i, by simp⟩

def act (m : Move) : LatticeHom M.Loc M.Loc where
  toFun := lift (·.act m) <| monotone_of_maps (Maps.act m) fun s d => by
    simp only [span_act, Presentation.deg_act, s, d, and_self]
  map_sup' := mk_surjective.forall₂.2 fun P Q => congrArg mk <| show (P.sum Q).act m = (P.act m).sum (Q.act m) by
    simp only [Presentation.act, sum, (M.act m).isLax.map_directSum]
  map_inf' := mk_surjective.forall₂.2 fun P Q => congrArg mk <| show (P.meet Q).act m = (P.act m).meet (Q.act m) by
    simp only [Presentation.act, meet, ker, Hom.app_infKer, (M.act m).isLax.map_directSum]

theorem act_mk (m) (P : M.Presentation) : act m (mk P) = mk (P.act m) := rfl

theorem deg_act (m) : ∀ Y : M.Loc, deg (act m Y) = deg Y := mk_surjective.forall.2 (·.deg_act m)

theorem act_vadd (m) (δ : Λ) : ∀ Y : M.Loc, act m (δ +ᵥ Y) = δ +ᵥ act m Y := mk_surjective.forall.2 fun _ => rfl

theorem act_restrict (m T) : ∀ Y : M.Loc, act m (restrict T Y) = restrict (M.moveSub m T) (act m Y) :=
  mk_surjective.forall.2 fun P => congrArg mk <| show (P.restrict T).act m = (P.act m).restrict _ by
    simp only [Presentation.act, Presentation.restrict, Hom.app_infComap, coe_moveSub]

theorem act_o (m) : act m (o M) = o M := congrArg mk <| show (unit M).act m = unit M by simp [Presentation.act, unit]

variable (mult : M.IsMultiplicative)

def mul : M.Loc → M.Loc → M.Loc := lift₂ .mul fun ⟨_, i, m⟩ ⟨_, j, n⟩ =>
  ⟨_, ⟨i.maps.mul j.maps, by simp only [span_mul _ _ mult, i.span, j.span],
    by simp only [deg_mul _ _ mult, i.span, j.span, i.deg, j.deg]⟩, m.mul n⟩

theorem mul_mk (P Q : M.Presentation) : mul mult (mk P) (mk Q) = mk (P.mul Q) := rfl

theorem span_mul : ∀ Y Z, span (mul mult Y Z) = prod M (span Y) (span Z) :=
  mk_surjective.forall₂.2 (Presentation.span_mul · · mult)

theorem deg_mul : ∀ Y Z, deg (mul mult Y Z) = val (span Z) * deg Y + val (span Y) * deg Z :=
  mk_surjective.forall₂.2 (Presentation.deg_mul · · mult)

theorem sup_mul : ∀ Y Y' Z, mul mult (Y ⊔ Y') Z = mul mult Y Z ⊔ mul mult Y' Z :=
  mk_surjective.forall₃.2 fun P P' Q => mk_eq_of_equiv (P := (P.sum P').mul Q) (Q := (P.mul Q).sum (P'.mul Q))
    (Equiv.sumProdDistrib ..).symm (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl) fun x => by
      simp [(M.act _).isLax.map_directSum, Function.comp_def, forall_and]; tauto

theorem inf_mul (Y Y' Z) : mul mult (Y ⊓ Y') Z = mul mult Y Z ⊓ mul mult Y' Z := by
  refine eq_of_deg_le ((Monotone.of_map_sup (f := (mul mult · Z)) (sup_mul mult · · Z)).map_inf_le ..) ?_ ?_
  · simp only [map_inf, span_mul, prod]; exact inf_inf_distrib_right ..
  · have := deg_modular (mul mult Y Z) (mul mult Y' Z)
    simp only [← sup_mul, deg_mul, map_sup, map_inf] at this ⊢
    linear_combination this - val (span Z) * deg_modular Y Y' - deg Z * val_sup_add_val_inf (span Y) (span Y')

theorem vadd_mul (δ : Λ) : ∀ Y Z, mul mult (δ +ᵥ Y) Z = δ +ᵥ mul mult Y Z :=
  mk_surjective.forall₂.2 fun P Q => mk_eq_of_equiv (P := (P.shift δ).mul Q) (Q := (P.mul Q).shift δ) (.refl _)
    (fun _ => add_right_comm ..) (fun _ => rfl) fun _ => .rfl

theorem mul_o : ∀ Y, mul mult Y (o M) = act (.rename IndexRelabelling.even) Y :=
  mk_surjective.forall.2 fun P => mk_eq_of_equiv (P := P.mul (unit M)) (Q := P.act _) (Equiv.prodPUnit _).symm
    (by simp [prodTwist]) (by simp) (by simp [Function.comp_def, Unique.forall_iff])

theorem o_mul : ∀ Y, mul mult (o M) Y = act (.rename IndexRelabelling.odd) Y :=
  mk_surjective.forall.2 fun P => mk_eq_of_equiv (P := (unit M).mul P) (Q := P.act _) (Equiv.punitProd _).symm
    (by simp [prodTwist]) (by simp) (by simp [Function.comp_def, Unique.forall_iff])

local notation "even" => IndexRelabelling.even
local notation "odd" => IndexRelabelling.odd

theorem perm_mul (g) : ∀ Y Z, act (.perm (pushPerm even g)) (mul mult Y Z) = mul mult (act (.perm g) Y) Z :=
  mk_surjective.forall₂.2 fun P Q => by
    simp only [mul_mk, act_mk]
    rw [act_cross, act_laws.perm_odd, ← act_laws.rename_perm]

theorem mul_natural {f g h : ℕ ↪ ℕ} (l : IndexRelabelling.even.trans h = f.trans even) (r : IndexRelabelling.odd.trans h = g.trans odd) :
    ∀ Y Z, act (.rename h) (mul mult Y Z) = mul mult (act (.rename f) Y) (act (.rename g) Z) :=
  mk_surjective.forall₂.2 fun P Q => by
    simp only [mul_mk, act_mk]
    rw [act_cross, act_laws.rename_rename, act_laws.rename_rename, l, r, ← act_laws.rename_rename,
      ← act_laws.rename_rename]

theorem mul_comm {h : ℕ ↪ ℕ} (l : IndexRelabelling.even.trans h = odd) (r : IndexRelabelling.odd.trans h = even) :
    ∀ Y Z, act (.rename h) (mul mult Y Z) = mul mult Z Y := mk_surjective.forall₂.2 fun P Q => by
  simp only [mul_mk, act_mk]
  rw [act_cross, act_laws.rename_rename, act_laws.rename_rename, l, r]
  exact (mk_le_mk (cross_comm ..)).antisymm (mk_le_mk (cross_comm ..))

theorem mul_assoc {h : ℕ ↪ ℕ} (l : (IndexRelabelling.even.trans even).trans h = even)
    (m : (IndexRelabelling.odd.trans even).trans h = IndexRelabelling.even.trans odd) (r : IndexRelabelling.odd.trans h = IndexRelabelling.odd.trans odd) :
    ∀ X Y Z, act (.rename h) (mul mult (mul mult X Y) Z) = mul mult X (mul mult Y Z) :=
  mk_surjective.forall₃.2 fun P Q R =>
    mk_eq_of_equiv (P := ((P.mul Q).mul R).act _) (Q := P.mul (Q.mul R)) (Equiv.prodAssoc ..).symm
      (fun _ => add_assoc ..) (fun _ => _root_.mul_assoc ..) fun x => by
        simp only [Hom.app_inf, app_onFst, app_onSnd, (M.laws _).rename_rename, l, m, r]
        simp
        exact ⟨fun ⟨a, b⟩ => ⟨fun q r => (a r).1 q, fun i => ⟨fun k => (a k).2 i, b i⟩⟩,
          fun ⟨a, b⟩ => ⟨fun k => ⟨fun q => a q k, fun i => (b i).1 k⟩, fun i => (b i).2⟩⟩

end Loc

end FontaineMazurTheory.System
