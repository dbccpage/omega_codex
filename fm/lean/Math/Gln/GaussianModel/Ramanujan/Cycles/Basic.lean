import Gln.GaussianModel.Ramanujan.Cycles.Defs

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory
variable {k : Type} [CommRing k] {X : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ}
  {ρ : Representation ℂ Γ M} {B : Type*} [AddCommGroup B] {c c' c'' : X.Point → M} {U V W : X.Mod} {x y : X.Point}

namespace Covering

private theorem Relation.eq_zero {r} (h : C.Relation ρ r) : Submodule.mkQ (.span ℂ {r | C.Relation ρ r}) r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

theorem symbol_eq_zero_of_not_over (h : ¬ (x ∈ C.Z ∧ V.Over x)) (m : M) : C.symbol ρ x V m = 0 := (Relation.junk m h).eq_zero
theorem symbol_null (h : X.Null V) (m : M) : C.symbol ρ x V m = 0 := (Relation.null m h).eq_zero
theorem gen_of_notMem (h : x ∉ C.Z) (m : M) : C.gen ρ x m = 0 := symbol_eq_zero_of_not_over (h ·.1) m

theorem symbol_ext (h : V.Over x) (e : Mod.IsExt U V W) (m : M) : C.symbol ρ x V m = C.symbol ρ x U m + C.symbol ρ x W m :=
  let ⟨f, g, i, e, s⟩ := e
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Relation.exact f g m h i e s))

theorem symbol_spec (h : x ∈ C.Z) (l : x ≤ y) (o : V.Over y) (m : M) : C.symbol ρ x V (ρ (C.move x y) m) = C.symbol ρ y V m :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Relation.spec m h l o))

theorem mem_Z_of_le (h : x ∈ C.Z) (l : x ≤ y) : y ∈ C.Z := mem_zeros_of_le h l

theorem isUpperSet_dom : IsUpperSet (C.dom ρ c) := fun x y l h => ⟨mem_Z_of_le h.1 l, fun z l' => (ρ.apply_bijective (C.move x y)).1 <| by
  rw [← h.2 y l, h.2 z (l.trans l'), ← C.move_mul h.1 l l', map_mul]; rfl⟩

theorem spread_self (h : x ∈ C.Z) (m : M) : C.spread ρ x m x = m := by simp [spread, C.move_self h]

theorem mem_dom_spread (h : x ∈ C.Z) (m : M) : x ∈ C.dom ρ (C.spread ρ x m) := ⟨h, fun y _ => by rw [spread_self h]; simp [spread]⟩

theorem spread_eq (h : x ∈ C.dom ρ c) (l : x ≤ y) : C.spread ρ x (c x) y = c y := by rw [h.2 y l]; simp [spread]

theorem _root_.RamanujanBound.Variety.Mod.Over.on_dom (o : V.Over x) (h : x ∈ C.dom ρ c) : V.IsCoherentSupportedIn (C.dom ρ c) := o.on.mono fun _ l => isUpperSet_dom l h

theorem _root_.RamanujanBound.Variety.Mod.IsCoherentSupportedIn.dom_linear (a b : ℂ) (h : V.IsCoherentSupportedIn (C.dom ρ c)) (h' : V.IsCoherentSupportedIn (C.dom ρ c'))
    (e : ∀ x ∈ X.supp V, c'' x = a • c x + b • c' x) : V.IsCoherentSupportedIn (C.dom ρ c'') :=
  ⟨h.1, fun x m => ⟨(h.2 m).1, fun y l => by rw [e x m, e y (mem_supp_of_le m l), (h.2 m).2 y l, (h'.2 m).2 y l]; simp⟩⟩

theorem _root_.RamanujanBound.Variety.Mod.IsCoherentSupportedIn.dom_congr (h : V.IsCoherentSupportedIn (C.dom ρ c)) (e : Set.EqOn c' c (X.supp V)) : V.IsCoherentSupportedIn (C.dom ρ c') :=
  h.dom_linear 1 0 h fun _ m => by simp [e m]

variable [IsNoetherianRing X.A]

theorem isFamily_symbol : IsFamily (C.dom ρ c) fun x V => C.symbol ρ x V (c x) :=
  ⟨fun _ _ n => symbol_null n _, fun f g _ o i e s => symbol_ext o ⟨f, g, i, e, s⟩ _, fun h l o => by rw [h.2 _ l, symbol_spec h.1 l o]⟩

private theorem of_spec : IsAdditive (C.dom ρ c) (C.of ρ c) ∧ ∀ x ∈ C.dom ρ c, ∀ V : X.Mod, V.Over x → C.of ρ c V = C.symbol ρ x V (c x) := by
  unfold of; exact Classical.epsilon_spec isFamily_symbol.exists_additive

variable (C ρ c) in
theorem isAdditive_of : IsAdditive (C.dom ρ c) (C.of ρ c) := of_spec.1

theorem of_eq_symbol (h : x ∈ C.dom ρ c) (hV : V.Over x) : C.of ρ c V = C.symbol ρ x V (c x) := of_spec.2 x h V hV
theorem of_sheaf (h : x ∈ C.dom ρ c) : C.of ρ c x.sheaf = C.gen ρ x (c x) := of_eq_symbol h x.over
theorem of_null (h : X.Null V) : C.of ρ c V = 0 := (C.isAdditive_of ρ c).null h

theorem of_spread (h : x ∈ C.Z) (hV : V.Over x) (m : M) : C.of ρ (C.spread ρ x m) V = C.symbol ρ x V m := by
  rw [of_eq_symbol (mem_dom_spread h m) hV, spread_self h]

theorem gen_eq_of (h : x ∈ C.Z) (m : M) : C.gen ρ x m = C.of ρ (C.spread ρ x m) x.sheaf := (of_spread h x.over m).symm

theorem isRule_of : C.IsRule ρ (C.of ρ) := by
  refine ⟨fun c => C.isAdditive_of ρ c, fun {V c c' c''} a b h h' e => ?_⟩
  have h'' := h.dom_linear a b h' e
  refine ((C.isAdditive_of ρ c'').mono h''.2).eq ((((C.isAdditive_of ρ c).mono h.2).smul a).add (((C.isAdditive_of ρ c').mono h'.2).smul b))
    h.self fun x m g => ?_
  simp only [of_eq_symbol (h.2 m) (x.over.twist g), of_eq_symbol (h'.2 m) (x.over.twist g), of_eq_symbol (h''.2 m) (x.over.twist g), e x m,
    map_add, map_smul]

variable [Module ℂ B] {l : (X.Point → M) → X.Mod → B}

theorem IsRule.congr (r : C.IsRule ρ l) (h : V.IsCoherentSupportedIn (C.dom ρ c)) (e : Set.EqOn c' c (X.supp V)) : l c' V = l c V := by
  simpa using r.linear (c'' := c') 1 0 h h fun _ m => by simp [e m]

theorem of_congr (h : V.IsCoherentSupportedIn (C.dom ρ c)) (e : Set.EqOn c' c (X.supp V)) : C.of ρ c' V = C.of ρ c V := isRule_of.congr h e

theorem of_add (h : V.IsCoherentSupportedIn (C.dom ρ c)) (h' : V.IsCoherentSupportedIn (C.dom ρ c')) : C.of ρ (c + c') V = C.of ρ c V + C.of ρ c' V := by
  simpa using isRule_of.linear (c'' := c + c') 1 1 h h' (by simp)

theorem of_smul (h : V.IsCoherentSupportedIn (C.dom ρ c)) (a : ℂ) : C.of ρ (a • c) V = a • C.of ρ c V := by
  simpa using isRule_of.linear (c'' := a • c) a 0 h h (by simp)

end Covering

namespace Test
open Covering

@[elab_as_elim] theorem symbol_induction {P : C.Test ρ → Prop} (zero : P 0) (add : ∀ s t, P s → P t → P (s + t))
    (symbol : ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → ∀ m, P (C.symbol ρ x V m)) (t : C.Test ρ) : P t := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ t
  refine Finsupp.induction_linear f zero (fun _ _ => add _ _) fun ⟨x, V⟩ m => ?_
  by_cases h : x ∈ C.Z ∧ V.Over x
  · exact symbol x h.1 V h.2 m
  · rwa [← symbol_eq_zero_of_not_over h m] at zero

variable [IsNoetherianRing X.A]

@[elab_as_elim] theorem induction {P : C.Test ρ → Prop} (zero : P 0) (add : ∀ s t, P s → P t → P (s + t))
    (of : ∀ c x (V : X.Mod), x ∈ C.dom ρ c → V.Over x → V.IsCoherentSupportedIn (C.dom ρ c) → P (C.of ρ c V)) (t : C.Test ρ) : P t :=
  symbol_induction zero add (fun x h V o m => of_spread (ρ := ρ) h o m ▸ of _ x V (mem_dom_spread h m) o (o.on_dom (mem_dom_spread h m))) t

theorem exists_addHom {l : X.Point → X.Mod → M → B} (h : ∀ c, IsFamily (C.dom ρ c) fun x V => l x V (c x))
    (add : ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → ∀ m n, l x V (m + n) = l x V m + l x V n) :
    ∃ φ : C.Test ρ →+ B, ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → ∀ m, φ (C.symbol ρ x V m) = l x V m := by
  classical
  let F : ((X.Point × X.Mod) →₀ M) →+ B := Finsupp.liftAddHom fun p => .mk' (fun m => if p.1 ∈ C.Z ∧ p.2.Over p.1 then l p.1 p.2 m else 0)
    fun m n => by split; exacts [add _ (And.left ‹_›) _ (And.right ‹_›) m n, (add_zero 0).symm]
  have hF x V m : F (.single (x, V) m) = if x ∈ C.Z ∧ V.Over x then l x V m else 0 := Finsupp.liftAddHom_apply_single ..
  have key : ∀ r ∈ Submodule.span ℂ {r | C.Relation ρ r}, ∀ a : ℂ, F (a • r) = 0 := fun r hr => by
    refine Submodule.span_induction (fun r hr a => ?_) (by simp) (fun _ _ _ _ p q a => by simp [p a, q a]) (fun b _ _ p a => by rw [smul_smul, p]) hr
    cases hr with simp only [smul_sub, smul_add, Finsupp.smul_single, map_sub, map_add, hF]
    | junk m n => exact ite_eq_right n
    | @null x V m n => exact ite_eq_right_iff.2 fun ⟨z, o⟩ => by simpa only [spread_self z] using (h _).null (mem_dom_spread z (a • m)) o n
    | @exact x U V W f g m o i e s =>
      by_cases z : x ∈ C.Z
      · rw [ite_eq_left ⟨z, o⟩, ite_eq_left ⟨z, o.of_injective f i⟩, ite_eq_left ⟨z, o.of_surjective g s⟩, sub_eq_zero]
        simpa only [spread_self z] using (h _).exact f g (mem_dom_spread z (a • m)) o i e s
      · simp only [z, false_and, ite_false, add_zero, sub_self]
    | @spec x y V m z le o =>
      rw [ite_eq_left ⟨z, o.mono le⟩, ite_eq_left ⟨mem_Z_of_le z le, o⟩, sub_eq_zero]
      have := (h _).spec (mem_dom_spread z (a • ρ (C.move x y) m)) le o
      rw [spread_self z] at this; simpa [spread] using this
  exact ⟨QuotientAddGroup.lift (Submodule.span ℂ {r | C.Relation ρ r}).toAddSubgroup F fun r hr => by simpa using key r hr 1,
    fun x z V o m => (hF x V m).trans (ite_eq_left ⟨z, o⟩)⟩

variable [Module ℂ B]

theorem hom_ext {φ ψ : C.Test ρ →ₗ[ℂ] B} (h : ∀ c (V : X.Mod), Module.Finite X.A V → V.IsCoherentSupportedIn (C.dom ρ c) → φ (C.of ρ c V) = ψ (C.of ρ c V)) : φ = ψ :=
  LinearMap.ext (induction (by simp) (fun _ _ a b => by simp [a, b]) fun c _ V _ o => h c V o.1)

theorem lift_symbol' {l : X.Point → X.Mod → M → B} (h : ∀ c, IsFamily (C.dom ρ c) fun x V => l x V (c x))
    (lin : ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → IsLinearMap ℂ (l x V)) (hx : x ∈ C.Z) (hV : V.Over x) (m : M) :
    lift l (C.symbol ρ x V m) = l x V m := by
  obtain ⟨φ, e⟩ := exists_addHom h fun x z V o => (lin x z V o).1
  have : ∃ φ : C.Test ρ →ₗ[ℂ] B, ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → ∀ m, φ (C.symbol ρ x V m) = l x V m := by
    refine ⟨⟨φ, fun a => symbol_induction (P := fun t => φ (a • t) = a • φ t) (by simp) (fun _ _ p q => by simp [p, q]) fun x z V o m => ?_⟩, e⟩
    rw [← map_smul, e x z V o, e x z V o, (lin x z V o).2]
  unfold lift; exact Classical.epsilon_spec this x hx V hV m

theorem lift_symbol {l : X.Point → X.Mod → M →ₗ[ℂ] B} (h : ∀ c, IsFamily (C.dom ρ c) fun x V => l x V (c x)) (hx : x ∈ C.Z) (hV : V.Over x)
    (m : M) : lift (fun x V => l x V) (C.symbol ρ x V m) = l x V m := lift_symbol' h (fun x _ V _ => (l x V).isLinear) hx hV m

theorem _root_.RamanujanBound.Variety.Covering.IsRule.extend_of {l : (X.Point → M) → X.Mod → B} (h : C.IsRule ρ l) (hV : V.IsCoherentSupportedIn (C.dom ρ c)) :
    Test.extend l (C.of ρ c V) = l c V := by
  have key {c x} {V : X.Mod} (m : x ∈ C.dom ρ c) (o : V.Over x) : l (C.spread ρ x (c x)) V = l c V :=
    h.congr (o.on_dom m) fun _ s => spread_eq m (o.on.2 s)
  refine ((C.isAdditive_of ρ c).map (extend l)).eq (h.additive c) hV fun x s g => ?_
  rw [of_eq_symbol (hV.2 s) (x.over.twist g), extend, lift_symbol' _ _ (hV.2 s).1 (x.over.twist g), key (hV.2 s) (x.over.twist g)]
  · refine fun c => ⟨fun m o n => (key m o).trans ((h.additive c).null n), fun f g m o i e s => ?_, fun m le o => ?_⟩
    · rw [key m o, key m (o.of_injective f i), key m (o.of_surjective g s), (h.additive c).exact f g (o.on_dom m) i e s]
    · rw [key m (o.mono le), key (isUpperSet_dom le m) o]
  · intro x z V o
    have (a b : ℂ) m n := h.linear (c'' := C.spread ρ x (a • m + b • n)) a b (o.on_dom (mem_dom_spread z m)) (o.on_dom (mem_dom_spread z n))
      (by simp [spread])
    exact ⟨by simpa using this 1 1, fun a m => by simpa using this a 0 m m⟩

end Test
end RamanujanBound.Variety
