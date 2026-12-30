import Gln.GaussianModel.Varieties.Contraction.ModuleTensorAction
import Gln.GaussianModel.Varieties.BlockProducts
import Gln.GaussianModel.Varieties.Jets.Defs
import Gln.GaussianModel.Varieties.MarkedSpace.DivisionBySection

noncomputable section
namespace GaussianVarieties
open Filter Topology TensorProduct GaussianCohomology GaussianFoundations.Laurent RamanujanBound Contract
open Jets (rlen)

variable {A Λ F R α J : Type} [CommRing A] [_root_.Ring Λ] [Fintype α] {S : Blocks} {X : Variety A}

def Blocks.Mark.turn (σ : S.ι → Qbar →+* Qbar) (m : S.Mark) : S.Mark := fun k => (m k).map fun p => (MvPolynomial.map (σ k) '' p.1, p.2)

namespace Embedded
variable (e : Embedded X S) {I : Type}

def bounds (u : I → S.ι → ℕ) : Bounds A fun _ : I => X.A where
  Adm H := ∃ (g : I → S.ι → ℤ) (C : ℕ), (∀ i k, g i k ≤ C * u i k) ∧ ∀ i, H i ≤ X.deg (e.degree (g i))
  one := ⟨0, 0, by simp, fun _ => Submodule.one_le.2 (by simpa using X.one_mem)⟩
  mul := fun ⟨g, C, a, b⟩ ⟨g', C', c, d⟩ => ⟨g + g', C + C', fun i k => by simpa [add_mul] using add_le_add (a i k) (c i k),
    fun i => Submodule.mul_le.2 fun _ h _ k => X.mul_mem (b i h) (d i k) (by simp)⟩
  mono := fun ⟨g, C, a, b⟩ h => ⟨g, C, a, fun i => (h i).trans (b i)⟩

def monomial (u : S.ι → ℕ) (j : ∀ k, (S.factor k).Var) : X.A := e.reduce (∏ k, .X ⟨k, j k⟩ ^ u k)

def bar [Algebra A Qbar] : S.Poly Qbar →ₐ[Qbar] Qbar ⊗[A] X.A := MvPolynomial.aeval fun v => 1 ⊗ₜ e.reduce (.X v)

end Embedded

namespace Germs
variable [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] (γ : Germs F R) (s : S.ι → ℕ) (W : Problem S F α)

def dimAt (b : S.ι → ℕ) : ℝ := γ.limit (fun W u => rdim R (W.sol (s * u) fun k => b k * (s * u) k)) W / S.vol (s ·)

def defectAt (b : ℕ) : ℝ := γ.limit (fun W u => W.homology (s * u) fun k => b * (s * u) k) W / S.vol (s ·)

end Germs

namespace Contract
variable [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A}

def defect [BigLength Λ] {σ M : Type} [LinearOrder σ] [AddCommGroup M] [Module Λ M] (x : σ → Module.End Λ M) (N : ℤ → Submodule Λ M) (g : ℤ) : ℝ :=
  rlen Λ (Submodule.pi .univ fun T : Finset σ => N (g + T.card)) - 2 * rlen Λ ((Submodule.pi .univ fun T : Finset σ => N (g + T.card)).map (Jets.kos x))

def Bounds.right {I : Type} {B T : I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] (𝓑 : Bounds A B) (𝒯 : Bounds A T) :
    𝒯.Hom (𝓑.tens 𝒯) := ⟨fun _ => Algebra.TensorProduct.includeRight, fun a =>
  ⟨1, _, 𝓑.one, a, fun _ => Submodule.map_le_iff_le_comap.2 fun _ => Submodule.apply_mem_map₂ (TensorProduct.mk ..) (Submodule.one_le.1 le_rfl)⟩⟩

namespace Local

variable (G) in
def coefs : Subalgebra Qbar G.O := .centralizer Qbar (.range G.spare) ⊓ ⨅ 𝔣 ∈ G.frames, 𝔣.shift.equalizer (.id _ _)

variable (G) in
abbrev Coef := (↥G.coefs)ᵐᵒᵖ

namespace Value
variable (Q : G.Value Λ)

def form (f : α → G.Coef) : (α → Q) →ₗ[Λ] Q := ∑ a, Q.op (f a).unop ∘ₗ .proj a

def sol (mark : J → Submodule Λ Q) (W : Set (J × (α → G.Coef))) (N : Submodule Λ Q) : Submodule Λ (α → Q) :=
  .pi .univ (fun _ => N) ⊓ ⨅ c ∈ W, (mark c.1).comap (Q.form c.2)

def matrix {ι κ : Type} [Fintype κ] (m : Matrix ι κ G.O) : (κ → Q) →ₗ[Λ] ι → Q := .pi fun i => ∑ k, Q.op (m i k) ∘ₗ .proj k

end Value
end Local

variable (G S) in
structure Layout where
  u : G.I → S.ι → ℕ
  pos (i k) : 0 < u i k
  conj : S.ι → Qbar →+* Qbar
  frame : G.Frame
  [has : G.Has frame]
  card (i) : Fintype.card (frame.w i) = S.vol (u i ·)

attribute [instance] Layout.has

namespace Layout
variable (L : Layout S G) (X) [e : Embedded X S] (Q : G.Value Λ) (N : Submodule Λ Q)

abbrev sec : G.Mod Λ (e.bounds L.u) := (Q.toMod.tens (fun _ => X.A) L.frame (e.bounds L.u)).comap (Bounds.right ..)

def top (c : ℚ) : Submodule Λ (L.sec X Q) := Q.sub _ _ _ N ⊓ Q.part _ _ fun i => X.deg (e.degree fun k => ⌈c * L.u i k⌉)

def mark (m : S.Mark) : Submodule Λ (L.sec X Q) := Q.mark _ _ N fun i => ((m.turn L.conj).ideal (L.u i)).map e.bar

def axis (j : ∀ k, (S.factor k).Var) : Module.End Λ (L.sec X Q) := (L.sec X Q).smul fun i => e.monomial (L.u i) j

def sol (W : Problem S G.Coef α) (c : ℚ) : Submodule Λ (α → L.sec X Q) := (L.sec X Q).sol (L.mark X Q ⊥) W (L.top X Q N c)

variable {T : Blocks} (L' : Layout T G) (Y : Variety A) [Embedded Y T]

abbrev sec₂ := L'.sec Y (L.sec X Q).toValue

def sol₂ (W : Problem (S.prod T) G.Coef α) (a b : ℚ) : Submodule Λ (α → L.sec₂ X Q L' Y) :=
  (L.sec₂ X Q L' Y).sol (fun m => L'.mark Y (L.sec X Q).toValue (L.mark X Q ⊥ (m <| .inl ·)) (m <| .inr ·)) W (L'.top Y (L.sec X Q).toValue (L.top X Q N a) b)

def axis₂ (j : ∀ k, ((S.prod T).factor k).Var) : Module.End Λ (L.sec₂ X Q L' Y) :=
  (L.sec X Q).map _ _ _ (L.sec X Q).toValue (L.axis X Q (j <| .inl ·)) * L'.axis Y (L.sec X Q).toValue (j <| .inr ·)

end Layout

variable (A) in
structure Place extends Local A where
  N : I → ℕ
  pos (i) : 0 < N i
  dvd : ∀ m > 0, ∀ᶠ i in filter, m ∣ N i
  q : ℕ+
  conj : Qbar ≃+* Qbar
  π : O
  π_comm (x) : Commute π x
  spare_π : spare π = π
  shift_π : ∀ 𝔣 ∈ frames, 𝔣.shift π = π
  thin : ℕ → Ideal O
  [twoSided (n) : (thin n).IsTwoSided]
  π_mem (n) : π ∈ thin n
  pow_le (n) : ∃ j, thin n ^ j ≤ .span {π}
  exists_rank {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ O) : ∃ r, ∀ ε > 0, ∀ᶠ n in atTop, ∀ (Λ : Type) [Ring Λ] [BigLength Λ] (Q : toLocal.Value Λ),
    moduleLength Λ Q ≠ ⊤ → (∀ x ∈ thin n, Q.op x = 0) → |rlen Λ (Q.matrix m).range - r * rlen Λ Q| ≤ ε * rlen Λ Q
  odd : O →ₐ[Qbar] O
  odd_auxiliary_eq (x) : odd (spare x) = spare x
  odd_shift : ∀ 𝔣 ∈ frames, ∀ x, odd (𝔣.shift x) = 𝔣.shift (odd x)
  mat_const (a : A) : act (Frame.ker (O := O) .one fun _ _ _ => a) = algebraMap Qbar O (algebraMap A Qbar a)

namespace Place
variable (v : Place A)

def scale (side : S.ι → Bool) (k : S.ι) : ℕ := if side k then v.q else 1

structure IsUnitLayout (side : S.ι → Bool) (L : Layout S v.toLocal) : Prop where
  moving (k) : side k → S.moving k
  u (i k) : L.u i k = v.scale side k * S.units (v.N i) k
  conj (k) : L.conj k = if side k then v.conj.toRingHom else .id _

def Near (ε r : ℝ) (f : ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : v.Value Λ), Submodule Λ Q → ℝ) : Prop :=
  ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : v.Value Λ) (N : Submodule Λ Q), (∀ q ∈ N, Q.op v.π q = 0) → Q.Whole N → moduleLength Λ N ≠ ⊤ → |f Q N - r * rlen Λ N| ≤ ε * rlen Λ N

def AtMost (r : ℝ) (f : ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : v.Value Λ), Submodule Λ Q → ℝ) : Prop :=
  ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : v.Value Λ) (N : Submodule Λ Q), (∀ q ∈ N, Q.op v.π q = 0) → Q.Whole N → moduleLength Λ N ≠ ⊤ → f Q N ≤ r * rlen Λ N

end Place

variable [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] (γ : Germs F R) (X) [e : Embedded X S] (side : S.ι → Bool) (C : Factor)

structure Shallow : Type 1 where
  filter : Ultrafilter ℕ
  v : ℕ → Place A
  L (t) : Layout S (v t).toLocal
  isUnitLayout_at_each_place (t) : (v t).IsUnitLayout side (L t)
  lifts : Subalgebra Qbar (F × ∀ t, (v t).Coef)
  exists_lift (x) : ∃ y, (x, y) ∈ lifts
  evens (x) : ∃ y, (Marked.evens x, y) ∈ lifts ∧ ∀ t o, Commute (y t).unop.1 ((v t).odd o)
  odds (x) : ∃ y y', (x, y) ∈ lifts ∧ (Marked.odds x, y') ∈ lifts ∧ ∀ t, (y' t).unop = (v t).odd (y t).unop
  dim {α : Type} [Fintype α] {W : Problem S lifts α} {b : ℕ} : W.Finite → 0 < b → ∀ ε > 0, ∀ᶠ t in filter,
    (v t).Near ε (γ.dim (W.map (·.1.1)) b) fun {Λ} _ _ Q N => rlen Λ ((L t).sol X Q N (W.map (·.1.2 t)) b)
  defect {α : Type} [Fintype α] {W : Problem S lifts α} {b : ℕ} : W.Finite → 0 < b → S.Divides b → ∀ ε > 0, ∀ᶠ t in filter,
    (v t).AtMost (γ.defect (W.map (·.1.1)) b + ε) fun Q N =>
      defect (fun j => ((L t).axis X Q (S.axis j)).compLeft α) (fun g => (L t).sol X Q N (W.map (·.1.2 t)) g) b
  generic {T : Blocks} (Y : Variety A) [e' : Embedded Y T] [Jets.Base Y] {s} {K : ∀ t, Layout T (v t).toLocal} {α : Type} [Fintype α] {W : Problem T lifts α} {b : T.ι → ℕ} :
    (∀ k, T.moving k ∧ T.factor k ∈ Set.range S.factor) → (∀ t, (v t).IsUnitLayout s (K t)) → W.Finite → (∀ k, 0 < b k) → ∀ ε > 0, ∀ᶠ t in filter,
    (v t).Near ε (γ.dim (W.map (·.1.1)) (b ·)) fun {Λ} _ _ Q N => rlen Λ (((K t).sec Y Q).sol ((K t).mark Y Q ⊥) (W.map (·.1.2 t))
      (Q.sub _ _ _ N ⊓ Q.part _ _ fun i => Y.deg (e'.degree fun k => b k * (K t).u i k)))
  generic₂ {T T' : Blocks} (Y Y' : Variety A) [Embedded Y T] [Embedded Y' T'] [Jets.Base Y] [Jets.Base Y'] {s s'}
    {K : ∀ t, Layout T (v t).toLocal} {K' : ∀ t, Layout T' (v t).toLocal} :
    {T, T'} ⊆ ({S, C.blocks false} : Set Blocks) → (∀ t, (v t).IsUnitLayout s (K t)) → (∀ t, (v t).IsUnitLayout s' (K' t)) →
    ∀ {α : Type} [Fintype α] {W : Problem (T.prod T') lifts α} {a b : ℕ}, W.Finite → 0 < a → 0 < b → (T.prod T').Divides (min a b) → ∀ ε > 0, ∀ᶠ t in filter,
      ((v t).Near ε (γ.dim (W.map (·.1.1)) (Sum.elim a b)) fun {Λ} _ _ Q N => rlen Λ ((K t).sol₂ Y Q N (K' t) Y' (W.map (·.1.2 t)) a b)) ∧
      (v t).AtMost (γ.defect (W.map (·.1.1)) (Sum.elim a b) + ε) fun Q N => Contract.defect (fun j => ((K t).axis₂ Y Q (K' t) Y' ((T.prod T').axis j)).compLeft α)
        (fun g => (K t).sol₂ Y Q N (K' t) Y' (W.map (·.1.2 t)) (a + g) (b + g)) 0

structure Good extends Shallow X γ side C where
  Λ : ℕ → ℕ → Type
  [ring (t n) : Ring (Λ t n)]
  [big (t n) : BigLength (Λ t n)]
  deep (t n) : (v t).Value (Λ t n)
  moduleLength_deep (t n) : moduleLength (Λ t n) (deep t n) = 1
  torsion (t n) : ∃ k, (deep t n).op ((v t).π ^ k) = 0
  row (t n : ℕ) {α : Type} [Fintype α] : (α → F) → α → (v t).Coef
  tame : Set F
  row_single (t n) {α : Type} [Fintype α] [DecidableEq α] (a : α) : row t n (Pi.single a 1) = Pi.single a 1
  zero_tame : 0 ∈ tame
  one_tame : 1 ∈ tame
  dim_deep (t) {T : Blocks} (Y : Variety A) [e' : Embedded Y T] [Jets.Base Y] {side' L'} {α : Type} [Fintype α] {W : Problem T F α} {b : T.ι → ℕ} :
    (∀ k, T.moving k ∧ T.factor k ∈ Set.range S.factor) → (v t).IsUnitLayout side' L' → W.Finite → (∀ c ∈ W, ∀ a, c.2 a ∈ tame) → (∀ k, 0 < b k) →
    Tendsto (fun n => rlen (Λ t n) ((L'.sec Y (deep t n)).sol (L'.mark Y _ ⊥) (Prod.map id (row t n) '' W)
      ((deep t n).part _ _ fun i => Y.deg (e'.degree fun k => b k * L'.u i k)))) atTop
      (𝓝 (γ.dimAt ((v t).scale side') (Prod.map (.turn L'.conj) id '' W) b))
  defect_deep (t) {α : Type} [Fintype α] {W : Problem S F α} {b : ℕ} : W.Finite → (∀ c ∈ W, ∀ a, c.2 a ∈ tame) → 0 < b → S.Divides b →
    ∀ ε > 0, ∀ᶠ n in atTop,
    Contract.defect (fun j => ((L t).axis X (deep t n) (S.axis j)).compLeft α) (fun g => (L t).sol X _ ⊤ (Prod.map id (row t n) '' W) g) b ≤
      γ.defectAt ((v t).scale side) (Prod.map (.turn (L t).conj) id '' W) b + ε
  ordinary (t) {T : Blocks} {side' : T.ι → Bool} {s : Set T.Mark} {b : T.ι → ℕ} : (∀ k, T.moving k ∧ T.factor k ∈ Set.range S.factor) → s.Finite → (∀ k, 0 < b k) →
    letI u i k := (v t).scale side' k * (v t).N i
    Tendsto (fun i => rdim R (Problem.sol ((·, fun _ : Unit => (1 : R)) '' s) (u i) fun k => b k * u i k) / T.vol (u i ·)) (v t).filter
      (𝓝 (γ.dimAt ((v t).scale side') ((·, fun _ : Unit => 1) '' s) b))
  move : ℕ → F →ₒ[Qbar] F
  symmetry (t) : γ.IsSymmetry (v t).conj (v t).q (move t)
  move_tame (t) : Set.MapsTo (move t) tame tame
  exists_near {α : Type} [Fintype α] (f : α → F) (z : Bool) : (∀ a, f a ∈ tame) →
    ∃ g : α → lifts, (∀ a, (g a).1.1 = f a) ∧ ∀ ε > 0, ∀ᶠ t in filter, ∀ᶠ n in atTop,
    ∃ k : ℕ, 1 - ε ≤ rlen (Λ t n) ((deep t n).op ((v t).π ^ k)).range ∧
      rlen (Λ t n) ((deep t n).op ((v t).π ^ k) ∘ₗ (deep t n).form (fun a => (g a).1.2 t) - (deep t n).form (row t n (if z then move t ∘ f else f))).range ≤ ε

attribute [instance] Good.ring Good.big

end Contract
end GaussianVarieties
