import Gln.GaussianModel.TensorProducts.LocalCalculus.GoodDivisors

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit NNReal

section
variable {P : Type} {X Y : Loc P}

def Loc.inl : Loc P →+* (P → ℝ≥0 → Loc P) := ((poly (P := P)).toRingHom.compLeft ℝ≥0).compLeft P

def Loc.inr : Loc P →+* (P → ℝ≥0 → Loc P) := (Pi.constRingHom P _).comp (Pi.constRingHom ℝ≥0 _)

theorem Loc.tensor_eq (X Y : Loc P) : X.tensor Y = inl X * inr Y := rfl
theorem Loc.inl_poly (η : Poly P) : inl (poly η) = inr (poly η) := rfl

variable (P) in
structure Change where
  place : P → P
  scalar : ℂ → ℂ
  ring : Poly P →+* Poly P
  height : P → ℝ≥0 → ℝ≥0
  top : (P → ℝ) → P → ℝ
  low : P → ℝ
  real (r : ℝ) : scalar r = r
  norm (c : ℂ) : ‖scalar c‖ = ‖c‖
  const (c : ℂ) : ring (algebraMap ℂ _ c) = algebraMap ℂ _ (scalar c)
  of (w : P → ℂ) : ring (Poly.of w) = Poly.of fun p => scalar (w (place p))
  lt (U : P → ℝ) (p : P) (s : ℝ≥0) : height p s < U (place p) ↔ if s < low p then s < U (place p) else s < top U p
  lt_top (U : P → ℝ) (p : P) (s : ℝ≥0) : s < low p → s < top U p

namespace Change
variable (Φ : Change P)

def loc : Loc P →+* Loc P where
  toFun X p s := Φ.ring (X (Φ.place p) (Φ.height p s))
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def loc₂ : (P → ℝ≥0 → Loc P) →+ (P → ℝ≥0 → Loc P) := .mk' (fun F p s => Φ.loc (F (Φ.place p) (Φ.height p s))) fun _ _ => by ext : 2; simp

theorem loc_apply (p s) : Φ.loc X p s = Φ.ring (X (Φ.place p) (Φ.height p s)) := rfl
theorem loc_poly (η) : Φ.loc (poly η) = poly (Φ.ring η) := rfl
theorem loc_label_eq_label_scalar (w) : Φ.loc (lab w) = lab fun p => Φ.scalar (w (Φ.place p)) := by ext; exact Φ.const _
theorem loc_const (c : ℂ) : Φ.loc (algebraMap ℂ _ c) = algebraMap ℂ _ (Φ.scalar c) := Φ.loc_label_eq_label_scalar _
theorem loc_divisor (u) : Φ.loc (dv u) = dv fun p => u (Φ.place p) := by ext; simp [loc_apply, Φ.of, Φ.real]
theorem loc_cut (U) : Φ.loc (cut U) = cut (Φ.top U) + cut Φ.low * ((cut fun p => U (Φ.place p)) - 1) := by
  ext p s; by_cases h : s < Φ.low p <;> simp [loc_apply, cut, Φ.lt, h, Φ.lt_top]
theorem loc_cut' (U) (h : Φ.low = fun _ => 0 := by rfl) : Φ.loc (cut U) = cut (Φ.top U) := by simp [loc_cut, h]
theorem loc₂_tensor : Φ.loc₂ (X.tensor Y) = (Φ.loc X).tensor (Φ.loc Y) := by ext : 2; exact map_mul Φ.loc _ _

theorem step (h : Step X) : Step (Φ.loc X) := by
  induction h with
  | lab w => exact Φ.loc_label_eq_label_scalar w ▸ .lab _
  | cut U => exact Φ.loc_cut U ▸ .add (.cut _) (.mul (.cut _) (.sub (.cut _) .one))
  | poly η => exact .poly (Φ.ring η)
  | add _ _ a b => rw [map_add]; exact a.add b
  | mul _ _ a b => rw [map_mul]; exact a.mul b

theorem dead {G G' : Set P} (m : G'.MapsTo Φ.place G) (h : Loc.pull (Subtype.val : G → P) X = 0) : Loc.pull (Subtype.val : G' → P) (Φ.loc X) = 0 := by
  let r (G : Set P) := Poly.lift (Poly.of ∘ₗ LinearMap.funLeft ℂ ℂ (Subtype.val : G → P))
  let e := Poly.lift (Poly.of ∘ₗ Function.ExtendByZero.linearMap ℂ (Subtype.val : G → P))
  have key (η) : r G' (Φ.ring η) = r G' (Φ.ring (e (r G η))) := by
    induction η using Poly.induction with
    | const c => simp only [AlgHom.commutes]
    | of u =>
      simp only [r, e, Poly.lift_of, LinearMap.comp_apply, Φ.of]
      congr 1; ext p
      exact congrArg Φ.scalar (Subtype.val_injective.extend_apply (fun q : G => u q) 0 ⟨_, m p.2⟩).symm
    | mul _ _ a b => simp only [map_mul, a, b]
    | add _ _ a b => simp only [map_add, a, b]
  ext p s
  have z : r G (X (Φ.place p) (Φ.height p s)) = 0 := congrFun₂ h ⟨_, m p.2⟩ _
  exact (key _).trans (by simp [z])

def pull (f : P → P) : Change P :=
  ⟨f, id, (Poly.lift (Poly.of ∘ₗ LinearMap.funLeft ℂ ℂ f)).toRingHom, fun _ s => s, fun U p => U (f p), 0, fun _ => rfl, fun _ => rfl, AlgHom.commutes _,
    Poly.lift_of _, by simp, by simp⟩

protected def conj : Change P := ⟨id, starRingEnd ℂ, Poly.conj, fun _ s => s, id, 0, by simp, by simp, by simp, Poly.conj_of, by simp, by simp⟩

def move (m : P → ℝ≥0 → ℝ≥0) (V : (P → ℝ) → P → ℝ) (h : ∀ (U : P → ℝ) p s, m p s < U p ↔ s < V U p) : Change P :=
  ⟨id, id, .id _, m, V, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, by simpa, by simp⟩

def lift (U : P → ℝ) : Change P := { move (P := P) (fun _ s => s) id fun _ _ _ => .rfl with
  height p s := if s < U p then s else (s - max (U p) 0 : ℝ).toNNReal
  top V p := max (U p) 0 + max (V p) 0
  low := U
  lt V p s := by have := s.coe_nonneg; simp only [move, id]; split_ifs; rfl; rw [Real.coe_toNNReal']; grind
  lt_top := by grind }

protected def id : Change P := move (fun _ s => s) id fun _ _ _ => .rfl

def scale (c : ℝ) : Change P := move (fun _ s => s / ⟨big c, (big_pos c).le⟩) (fun U p => big c * U p) fun _ _ _ => div_lt_iff₀' (big_pos c)

end Change
end

namespace Theory
variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ : Type} {R t : ι → ℝ} {𝒯 𝒮 : Theory R P} {Φ : ι → Change P}

variable (𝒯 𝒮 Φ) in
structure Keeps : Prop where
  mem (i) : (𝒮.good i).MapsTo (Φ i).place (𝒯.good i)
  unit (i) {u : P → ℝ} : u ∈ units P → (fun p => u ((Φ i).place p)) ∈ units P
  size {u : ι → P → ℝ} : BoundedSize R u → BoundedSize R fun i p => u i ((Φ i).place p)
  idle {u} : 𝒯.IsNegligibleAtGoodPlaces u → 𝒮.IsNegligibleAtGoodPlaces fun i p => u i ((Φ i).place p)
  good {u} : 𝒯.Good u → 𝒮.Good fun i p => u i ((Φ i).place p)
  flat {A y} : 𝒯.Flat A y → 𝒮.Flat (fun i p => A i ((Φ i).place p)) fun i p => y i ((Φ i).place p)
  slim {U} : 𝒯.Slim U → 𝒮.Slim fun i => (Φ i).top (U i)
  near {U V} : 𝒯.Near U V → 𝒮.Near (fun i => (Φ i).top (U i)) fun i => (Φ i).top (V i)
  below (U V : ι → P → ℝ) : 𝒮.Below (fun i p => (Φ i).top (U i) p - (Φ i).top (V i) p) fun i p => U i ((Φ i).place p) - V i ((Φ i).place p)
  pull {U} : 𝒯.Slim U → 𝒮.Slim fun i p => U i ((Φ i).place p)
  low : 𝒮.Slim fun i => (Φ i).low

variable (𝒯 𝒮 Φ) in
structure Carries : Prop where
  out {κ : Type} (e : κ → ι) : (𝒯.comp e).Keeps (𝒮.comp e) fun k => Φ (e k)

theorem Carries.keeps (h : 𝒯.Carries 𝒮 Φ) : 𝒯.Keeps 𝒮 Φ := h.out id
protected theorem Carries.comp (h : 𝒯.Carries 𝒮 Φ) (e : κ → ι) : (𝒯.comp e).Carries (𝒮.comp e) fun k => Φ (e k) := ⟨fun f => h.out (e ∘ f)⟩

theorem TheoryLe.carries (l : 𝒯.TheoryLe 𝒮) : 𝒯.Carries 𝒮 fun _ => .id := .mk fun e => have l := l.comp e
  ⟨l.good, fun _ _ => id, id, (·.le l), (·.le l), (·.le l), (·.le l), (IsNegligibleAtGoodPlaces.le · l), fun _ _ => .refl, (·.le l), .zero⟩

theorem carries_full : 𝒯.Carries 𝒯.full fun _ => .id := .mk fun e => ⟨fun _ _ => id, fun _ _ => id, id, id, (·.full),
  fun ⟨Y, f, h⟩ => ⟨Y, ⟨f.actual.full (𝒮 := 𝒯.comp e), f.convex, f.small⟩, h⟩, (·.full), id, fun _ _ => .refl, (·.full), .zero⟩

theorem carries_conj : 𝒯.Carries 𝒯 fun _ => .conj := .mk fun _ => ⟨fun _ _ => id, fun _ _ => id, id, id, id, id, id, id, fun _ _ => .refl, id, .zero⟩

theorem carries_scale (b : Bounded R t) : 𝒯.Carries 𝒯 fun i => .scale (t i) := .mk fun e => have b := b.big.comp e
  ⟨fun _ _ => id, fun _ _ => id, id, id, id, id, (·.const_mul b fun _ => (big_pos _).le), (·.const_mul b),
    fun _ _ => (Below.refl.const_mul b).congr fun _ _ _ => mul_sub .., id, .zero⟩

theorem Slim.carries {U} (h : 𝒯.Slim U) : 𝒯.Carries 𝒯 fun i => .lift (U i) := .mk fun e => have h := h.comp e
  ⟨fun _ _ => id, fun _ _ => id, id, id, id, id, fun k => (h.max .zero).add (k.max .zero), fun k => Near.refl.add (k.max .refl),
    fun _ _ => Below.refl.abs.of_le fun _ _ _ => by simp only [Change.lift, Change.move, id]; grind, id, h⟩

theorem carries_flow (b : Bounded R fun i => Real.exp |t i|) : 𝒯.Carries (𝒯.flow t) fun i => .pull (GaussianTensorProducts.flow (t i)) := .mk fun e => by
  have b := b.comp e
  refine ⟨fun _ _ => id, fun _ _ => (isMap_flow P _).unit, fun ⟨M, m, l⟩ => ?_, IsNegligibleAtGoodPlaces.flow b, Good.flow b, Flat.flow b, Slim.flow b, IsNegligibleAtGoodPlaces.flow b, fun _ _ => .refl,
    Slim.flow b, .zero⟩
  obtain ⟨C, h⟩ := majorant_flow P
  refine ⟨_, m.mul ((Bounded.const |C|).mul (b.rpow (abs_nonneg C))), fun i p => (l i _).trans ?_⟩
  have := (l i).nonneg
  have := majorant_pos p
  refine (mul_le_mul_of_nonneg_left (h _ p) ‹_›).trans ?_
  rw [← Real.exp_mul, mul_comm _ |C|, ← mul_assoc]
  gcongr <;> exact le_abs_self C

end Theory
end GaussianTensorProducts
