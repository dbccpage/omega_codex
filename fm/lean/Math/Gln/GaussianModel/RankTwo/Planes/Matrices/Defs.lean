import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Maps

noncomputable section
open GaussianFoundations Maass Filter Topology Matrix
open GaussianFoundations.Motives (Qbar)

namespace RankTwoForms.Planes
variable {τ : Scale} {ι ι' : τ → Type} {κ κ' : Type}

def Adm (x : τ → Qbar) : Prop := ∃ (K : Type) (_ : Field K) (_ : NumberField K) (e : K →+* Qbar) (D : Spot K →₀ ℝ),
  ∀ᶠ i in τ.𝒰, ∃ y, e y = x i ∧ ∀ v, Spot.abs v y ≤ Real.exp (D v * τ.N i)

def Entries (P : (τ → Qbar) → Prop) (a : ∀ i, Matrix (ι' i) (ι i) Qbar) : Prop := ∀ ⦃x⦄, (∀ᶠ i in τ.𝒰, ∃ u v, a i u v = x i) → P x

class SumClosed (P : (τ → Qbar) → Prop) : Prop where
  congr {x y} : P x → (∀ᶠ i in τ.𝒰, x i = y i) → P y
  neg {x} : P x → P fun i => -x i
  long_sum {ι : τ → Type} {s : ∀ i, Finset (ι i)} {f : ∀ i, ι i → Qbar} : (τ.Poly fun i => (s i).card) →
    (∀ x, (∀ᶠ i in τ.𝒰, ∃ u ∈ s i, f i u = x i) → P x) → P fun i => ∑ u ∈ s i, f i u

class RingClosed (P : (τ → Qbar) → Prop) : Prop extends SumClosed P where
  one : P fun _ => 1
  mul {x y} : P x → P y → P fun i => x i * y i

variable (τ) in
structure Width where
  val : τ → ℕ
  pos (i) : 0 < val i
  poly : τ.Poly val
  tendsto : Tendsto val τ.𝒰 atTop

namespace Width
instance : CoeFun (Width τ) fun _ => τ → ℕ := ⟨val⟩

variable (τ) in
@[simps] def N : Width τ := ⟨τ.N, τ.N_pos, .N, τ.tendsto_N⟩

@[simps] def mul (Q Q' : Width τ) : Width τ := ⟨fun i => Q i * Q' i, fun i => Nat.mul_pos (Q.pos i) (Q'.pos i), Q.poly.mul Q'.poly,
  tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (Q.pos i)) Q'.tendsto⟩

@[simps] def times (Q : Width τ) (n : ℕ+) : Width τ := ⟨fun i => n * Q i, fun i => Nat.mul_pos n.2 (Q.pos i), (Scale.Poly.const n).mul Q.poly,
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ n.2) Q.tendsto⟩

abbrev Ratio (Q : Width τ) (n : τ → ℕ) (t : ℝ) : Prop := Tendsto (fun i => (n i / Q i : ℝ)) τ.𝒰 (𝓝 t)

end Width

structure Space (Q : Width τ) (ι : τ → Type) (κ : Type) where
  emb (i) : ι i → κ × Fin (Q i)
  inj : ∀ᶠ i in τ.𝒰, Function.Injective (emb i)

variable {Q : Width τ}

namespace Space
variable (A : Space Q ι κ) (B : Space Q ι' κ')

variable (Q κ) in
@[simps] def whole : Space Q (fun i => κ × Fin (Q i)) κ := ⟨fun _ => id, .of_forall fun _ _ _ => id⟩

variable (Q) in
@[simps] def block : Space Q (fun i => Fin (Q i)) Unit := ⟨fun _ u => ((), u), .of_forall fun _ => Prod.mk_right_injective _⟩

@[simps] def comap (e : ∀ i, ι' i → ι i) (h : ∀ᶠ i in τ.𝒰, Function.Injective (e i)) : Space Q ι' κ :=
  ⟨fun i u => A.emb i (e i u), (A.inj.and h).mono fun _ h => h.1.comp h.2⟩

@[simps] def sum : Space Q (fun i => ι i ⊕ ι' i) (κ ⊕ κ') where
  emb i := Sum.elim (fun u => (A.emb i u).map .inl id) fun u => (B.emb i u).map .inr id
  inj := (A.inj.and B.inj).mono fun _ h => ((Sum.inl_injective.prodMap fun _ _ => id).comp h.1).sumElim
    ((Sum.inr_injective.prodMap fun _ _ => id).comp h.2) (by simp [Prod.ext_iff])

@[simps] def pi {α : Type} {ι : α → τ → Type} (A : ∀ a, Space Q (ι a) κ) [Finite α] : Space Q (fun i => Σ a, ι a i) (α × κ) where
  emb i u := ((A u.1).emb i u.2).map (u.1, ·) id
  inj := (eventually_all.2 fun a => (A a).inj).mono fun i h => by
    rintro ⟨a, u⟩ ⟨b, v⟩ e
    obtain rfl : a = b := congrArg (·.1.1) e
    exact congrArg _ (h a ((Prod.mk_right_injective a).prodMap (fun _ _ => id) e))

@[simps] def copies (α : Type) : Space Q (fun i => α × ι i) (α × κ) where
  emb i u := (A.emb i u.2).map (u.1, ·) id
  inj := A.inj.mono fun _ h _ _ e => Prod.ext (congrArg (·.1.1) e) (h (Prod.ext (congrArg (·.1.2) e) (congrArg (·.2) e)))

open Classical in
def mat (i) : Matrix (κ × Fin (Q i)) (ι i) Qbar := .of fun p u => if p = A.emb i u then 1 else 0

end Space

structure Acts (Q : Width τ) (R : (τ → Qbar) → Prop) (L : Lin) where
  act : (∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar) → L.Map Unit Unit
  act_one : act (fun _ => 1) = 1
  act_congr {a b} : Entries R a → (∀ᶠ i in τ.𝒰, a i = b i) → act a = act b
  act_add {a b} : Entries R a → Entries R b → (act fun i => a i + b i) = act a + act b
  act_mul {a b} : Entries R a → Entries R b → (act fun i => a i * b i) = act a * act b

namespace Acts
variable {R : (τ → Qbar) → Prop} {L L' : Lin} (𝒜 : Acts Q R L) [Finite κ] [Finite κ'] [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]

def blocks (a : ∀ i, Matrix (κ' × Fin (Q i)) (κ × Fin (Q i)) Qbar) : L.Map κ κ' :=
  .comp (.ofMat (.pull (·, ()))) (.comp (.matrix fun k' k => 𝒜.act fun i => (a i).submatrix (k', ·) (k, ·)) (.ofMat (.pull Prod.fst)))

def op (A : Space Q ι κ) (B : Space Q ι' κ') (a : ∀ i, Matrix (ι' i) (ι i) Qbar) : L.Map κ κ' := 𝒜.blocks fun i => B.mat i * a i * (A.mat i)ᵀ

def sub (A : Space Q ι κ) : L.Sub κ := (𝒜.blocks fun i => A.mat i * (A.mat i)ᵀ).range

def Stable : Class L where
  Mem X := ∀ a, Entries R a → ∀ x ∈ X, (fun m => 𝒜.act a (fun _ => x m) ()) ∈ X
  top _ _ _ _ := trivial
  inf h h' a e x m := ⟨h a e x m.1, h' a e x m.2⟩
  map {_ _ _ _ f _} h a e := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨_, h a e x m, funext (f.app_natural (.mk' (fun x => 𝒜.act a (fun _ => x) ()) fun _ _ => congrFun (map_add (𝒜.act a) ..) _) x)⟩
  comap {_ _ _ _ f _} h a e x m := by
    convert Lin.Sub.mem_comap.2 _ using 0
    convert h a e _ m using 1
    exact funext (f.app_natural (.mk' (fun x => 𝒜.act a (fun _ => x) ()) fun _ _ => congrFun (map_add (𝒜.act a) ..) _) x)

@[simps] def map (φ : Hom L L') : Acts Q R L' where
  act a := φ.onMap (𝒜.act a)
  act_one := by rw [act_one, Hom.onMap_one]
  act_congr h e := by rw [𝒜.act_congr h e]
  act_add h h' := by rw [𝒜.act_add h h', Hom.onMap_add]
  act_mul h h' := by rw [𝒜.act_mul h h', Hom.onMap_mul]

class Faithful [Ranked L] : Prop where
  ratio_rank {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {κ κ' : Type} [Finite κ] [Finite κ'] (A : Space Q ι κ) (B : Space Q ι' κ') {a} :
    Entries R a → Q.Ratio (fun i => (a i).rank) (rk (𝒜.op A B a).range)

end Acts

structure Frame {L : Lin} [World L] (W : AllFields τ L) (Q : Width τ) extends Acts Q Adm L where
  chart : Chart fun i => Fin (Q i)
  act_eq {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {a} : Adic.Admissible a → (act fun i => (a i).map e) = (W.wide e).act (chart.kernel a)

def Frame.sites {L : Lin} [World L] {W : AllFields τ L} (F : Frame W Q) : Set Site := F.chart.sites

def redMap {L : Lin} [World L] [Reductions L] [Finite κ] [Finite κ'] (V : L.Div) (f : L.Map κ κ') : (Red V).Map κ κ' :=
  Classical.epsilon fun g => g.graph = red V f.graph

end RankTwoForms.Planes

namespace Maass.AllFields
open RankTwoForms.Planes
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

def infty : L.Div := W.rat.div none

def size (x : Qbar) : L.Div := Classical.epsilon fun D => ∃ (K : Type) (_ : Field K) (_ : NumberField K) (e : K →+* Qbar) (y : K) (E : Spot K →₀ ℝ),
  e y = x ∧ (∀ v, E v = Real.log (Spot.abs v y)) ∧ (W.wide e).divisor E = D

open Classical in
def abs (z : (Degrees.divisors L).P) (x : Qbar) : ℝ := if x = 0 then 0 else Real.exp ((W.size x).1 z)

structure SizeOn (Z : Set (Degrees.divisors L).P) (D : L.Div) (x : τ → Qbar) : Prop where
  adm : Adm x
  le : ∀ z ∈ Z, ∀ c > D.1 z, ∀ᶠ i in τ.𝒰, W.abs z (x i) ≤ Real.exp (c * τ.N i)
  finite : (∀ᶠ i in τ.𝒰, x i ≠ 0) → ∃ E, ∀ z ∈ Z, (W.rat.divisor E).1 z ≤ D.1 z

abbrev Size (D : L.Div) := W.SizeOn Set.univ D

abbrev SizeAt (V D : L.Div) := W.SizeOn (Function.support V.1) D

abbrev Integral (V : L.Div) := W.SizeAt V 0

abbrev Vanishes (V : L.Div) := W.SizeAt V (-V)

end Maass.AllFields
