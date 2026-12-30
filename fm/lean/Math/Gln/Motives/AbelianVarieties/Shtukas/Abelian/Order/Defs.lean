import Gln.Motives.Shtukas.AbelianVarieties.Statement.Moduli
import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Index

noncomputable section
namespace ShtukaTheory.Abelian
open Matrix Polynomial Filter

structure Weil (h : ℕ) (c₀ : ℝ) where
  p : ℕ
  P : ℤ[X]
  j : ℝ[X]
  prime : p.Prime
  ordinary : Ordinary p P
  degree : P.natDegree = 2 * h
  apart (z z' : ℂ) : aeval z P = 0 → aeval z' P = 0 → z ≠ z' → c₀ * √p ≤ ‖z - z'‖
  sq : P.map (Int.castRingHom ℝ) ∣ j ^ 2 + 1

namespace Order
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {h : ℕ} {c₀ : ℝ} {I : Index}

def adj (ψ : Matrix ι ι ℤ) (ψ' : Matrix κ κ ℤ) (f : Matrix κ ι ℤ) : Matrix ι κ ℤ := ψ⁻¹ * fᵀ * ψ'

def nsq (ψ : Matrix ι ι ℤ) (ψ' : Matrix κ κ ℤ) (f : Matrix κ ι ℤ) : ℤ := (adj ψ ψ' f * f).trace

def HasModerateEntries (f : I → Matrix κ ι ℤ) : Prop := ∀ a b, I.Moderate fun i => f i a b

section
variable {S : Type} [Ring S]

def divDiff (w : Weil h c₀) (a b : S) : S :=
  ∑ k ∈ Finset.range h, w.P.coeff (h + k + 1) • ∑ l ∈ Finset.range (k + 1), a ^ l * b ^ (k - l)

def casimir (w : Weil h c₀) (F V F' V' : S) : S := F' * divDiff w F F' - V * divDiff w V V'

structure Calculus (B : (I → S) → ℝ → Prop) : Prop where
  mono {f a b} : B f a → a ≤ b → B f b
  add {f g a} : B f a → B g a → B (f + g) a
  mul {f g a b} : B f a → B g b → B (f * g) (a + b)
  int {m : I → ℤ} {a} : I.SizeLE (fun i => m i) a → B (fun i => m i) a

end

variable (ℓ : ℕ) [Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O]

def Linear (Ψ : Matrix ι ι ℤ) (F : O) (x : Matrix ι ι O) : Prop :=
  intMat O Ψ * x = x * scalar ι F ∧ scalar ι F * x = x * intMat O Ψ

def av (w : Weil h c₀) (Ψ Ψ' : Matrix ι ι ℤ) (F V : O) : Module.End ℤ_[ℓ] (Matrix ι ι O) :=
  casimir w (.mulLeft _ (intMat O Ψ)) (.mulLeft _ (intMat O Ψ')) (.mulRight _ (scalar ι F)) (.mulRight _ (scalar ι V)) *
  casimir w (.mulRight _ (intMat O Ψ)) (.mulRight _ (intMat O Ψ')) (.mulLeft _ (scalar ι F)) (.mulLeft _ (scalar ι V))

def Null {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] (x : I → M) : Prop :=
  ∀ n, I.Modulus n → ∀ᶠ i in I.𝒰, x i ∈ mults ℤ_[ℓ] M (n i)

def Den (m : I → ℤ) : Prop := I.Negligible (fun i => m i) ∧ ∀ᶠ i in I.𝒰, 0 < m i

def Equals (t : I → ℤ_[ℓ]) (u m : I → ℤ) : Prop :=
  Den m ∧ I.Moderate (fun i => u i) ∧ Null ℓ fun i => m i * t i - u i

variable (O) in
structure Traced where
  tr : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]
  dag : O →ₗ[ℤ_[ℓ]] O
  free : Module.Free ℤ_[ℓ] O
  finite : Module.Finite ℤ_[ℓ] O
  nontrivial : Nontrivial O
  rep : ∃ (d : ℕ) (f : O →ₐ[ℤ_[ℓ]] Matrix (Fin d) (Fin d) ℚ_[ℓ]), Function.Injective f ∧ ∀ x, tr x = (f x).trace
  nondeg (x) : (∀ y, tr (x * y) = 0) → x = 0
  daggerMulRev (x y) : dag (x * y) = dag y * dag x
  daggerInvolutive (x) : dag (dag x) = x
  trace_involution₂ (x) : tr (dag x) = tr x

structure IsRoot (w : Weil h c₀) (F V : O) : Prop where
  root : aeval F w.P = 0
  mul : F * V = w.p
  mul' : V * F = w.p
  unit : IsUnit (w.p : O)

variable (h c₀) in
structure Frames where
  D (w : Weil h c₀) : DeligneModule (8 * h) w.p w.P w.j
  V (w : Weil h c₀) : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ
  u (w : Weil h c₀) : Fin 4 → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ
  pos : 0 < h
  pos' : 0 < c₀
  mul_V (w) : (D w).F * V w = w.p
  moderate {I : Index} {w : I → Weil h c₀} : I.Moderate (fun i => (w i).p) →
    HasModerateEntries (fun i => (D (w i)).F) ∧ HasModerateEntries (fun i => V (w i)) ∧ HasModerateEntries (fun i => (D (w i)).ψ) ∧
      HasModerateEntries (fun i => (D (w i)).ψ⁻¹) ∧ ∀ k, HasModerateEntries fun i => u (w i) k
  eigen (w : Weil h c₀) (z : ℂ) : aeval z w.P = 0 → ∃ t ≠ 0, intMat ℂ (D w).F *ᵥ t = z • t
  averageSection {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] {w} {F F' : O} (N : ℕ)
    {x : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O} : IsRoot w F F' →
    (∃ y, intMat O (D w).F * x - x * scalar _ F = N • y) → (∃ y, scalar _ F * x - x * intMat O (D w).F = N • y) →
    ∃ y, av ℓ w (D w).F (V w) F F' (intMat O (u w 0) * x * intMat O (u w 1)) - x = N • y
  averageEntry {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] {w} {F F' : O} (d : O) : IsRoot w F F' →
    (intMat O (u w 2) * av ℓ w (D w).F (V w) F F' (intMat O (u w 3) * scalar _ d)).trace = d

variable {ℓ}

namespace Traced
variable (T : Traced ℓ O)

def form (x y : Matrix ι ι O) : ℤ_[ℓ] := T.tr (x * y).trace

def dagger (ψ : Matrix ι ι ℤ) (x : Matrix ι ι O) : Matrix ι ι O := intMat O ψ⁻¹ * xᵀ.map T.dag * intMat O ψ

def app (x : Matrix ι ι O) (a : O) : Matrix ι ι ℤ_[ℓ] := x.map fun y => T.tr (a * y)

def Acts (n : ℕ) (B : ℝ) (c : Matrix ι ι O) (ε : κ → Matrix ι ι ℤ_[ℓ]) : Prop :=
  (∃ m : ℤ, 0 < m ∧ m ≤ B ∧ T.app c 1 - m • 1 ∈ mults ℤ_[ℓ] _ n ∧
    ∀ a b, T.app c a * T.app c b - m • T.app c (a * b) ∈ mults ℤ_[ℓ] _ n) ∧
  (∃ (m : ℤ) (z : O), 0 < m ∧ m ≤ B ∧ ∀ a, (T.app c (z * a)).trace - m • T.tr a ∈ mults ℤ_[ℓ] _ n) ∧
  ∃ (m : ℤ) (r : ℕ) (a b : Fin r → O), 0 < m ∧ m ≤ B ∧ ∑ k, a k * b k = m ∧ ∀ u, ∃ t : κ → ℤ_[ℓ],
    ∑ k, T.app c (a k) * u * T.app c (b k) - ∑ k, t k • ε k ∈ mults ℤ_[ℓ] _ n

end Traced

structure IntoLinear (T : Traced ℓ O) (Ψ : Matrix ι ι ℤ) (F : O) (f : Module.End ℤ_[ℓ] (Matrix ι ι O)) : Prop where
  linear (x) : Linear Ψ F (f x)
  symm (x y) : T.form (f x) y = T.form x (f y)

variable (T : Traced ℓ O) (H : Frames h c₀) (w : I → Weil h c₀) (F : I → O)

def Frames.av (w : Weil h c₀) (F : O) : Module.End ℤ_[ℓ] (Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O) :=
  Order.av ℓ w (H.D w).F (H.V w) F (T.dag F)

def Operators : Prop := (∀ i, IsRoot (w i) (F i) (T.dag (F i))) →
  (∀ i, IntoLinear T (H.D (w i)).F (F i) (H.av T (w i) (F i))) ∧ ∀ a, I.HasSize (fun i => (w i).p) a →
  ∃ (e : I → Module.End ℤ_[ℓ] (Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O)) (N : I → ℤ) (s : ℝ), I.HasSize (fun i => N i) s ∧
    (∀ i, IntoLinear T (H.D (w i)).F (F i) (e i) ∧ ∀ x, Linear (H.D (w i)).F (F i) x → e i x = N i • x) ∧
    ∀ B, Calculus B → (∀ y ∈ [fun i => intMat O (H.D (w i)).F, fun i => intMat O (H.V (w i)),
        fun i => scalar (HomologyBasisIndex (8 * h)) (F i), fun i => scalar (HomologyBasisIndex (8 * h)) (T.dag (F i))],
      B (fun i => LinearMap.mulLeft ℤ_[ℓ] (y i)) (a / 2) ∧ B (fun i => LinearMap.mulRight ℤ_[ℓ] (y i)) (a / 2)) →
      B (fun i => H.av T (w i) (F i)) (4 * h * a) ∧ B e s

structure Vectors (Λ : Set (I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O)) : Prop where
  moderate : I.Moderate fun i => (w i).p
  root (i) : IsRoot (w i) (F i) (T.dag (F i))
  linear {x} : x ∈ Λ → ∀ᶠ i in I.𝒰, Linear (H.D (w i)).F (F i) (x i)
  zero : 0 ∈ Λ
  add {x y} : x ∈ Λ → y ∈ Λ → x + y ∈ Λ
  smul {x} {m : I → ℤ} : I.Moderate (fun i => m i) → x ∈ Λ → (fun i => m i • x i) ∈ Λ
  dagger {x} : x ∈ Λ → (fun i => T.dagger (H.D (w i)).ψ (x i)) ∈ Λ
  two {x y} (a b c d) : x ∈ Λ → y ∈ Λ → ∃ u m, Equals ℓ (fun i => T.tr (x i a b * y i c d)) u m
  three {x y z} (a b c d e f) : x ∈ Λ → y ∈ Λ → z ∈ Λ →
    ∃ u m, Equals ℓ (fun i => T.tr (x i a b * y i c d * z i e f)) u m
  casimir : ∃ (n : ℕ) (x y : Fin n → I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O) (m : I → ℤ), Den m ∧
    (∀ k, x k ∈ Λ ∧ y k ∈ Λ) ∧ ∀ z : I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O,
      Null ℓ fun i => m i • H.av T (w i) (F i) (z i) - ∑ k, T.form (x k i) (z i) • y k i
  positive {x u m} : x ∈ Λ → Equals ℓ (fun i => T.form (T.dagger (H.D (w i)).ψ (x i)) (x i)) u m →
    Null ℓ x ∨ ∀ᶠ i in I.𝒰, 0 < u i

structure Coaction (Λ : Set (I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O)) (g : ℕ) where
  F : I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ
  ψ : I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ
  c : I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) O
  ε : I → HomologyBasisIndex g × HomologyBasisIndex g → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ
  deligne : ∀ᶠ i in I.𝒰, ∃ D : DeligneModule g (w i).p (w i).P (w i).j, D.F = F i ∧ D.ψ = ψ i
  mod_F : HasModerateEntries F
  mod_ψ : HasModerateEntries ψ
  commute : ∀ᶠ i in I.𝒰, ∀ k, Commute (F i) (ε i k)
  short (k) : I.Negligible fun i => nsq (ψ i) (ψ i) (ε i k)
  acts : ∃ B, I.Negligible B ∧ ∀ n, I.Modulus n → ∀ᶠ i in I.𝒰, T.Acts (n i) (B i) (c i) fun k => intMat ℤ_[ℓ] (ε i k)
  entries {f : I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex (8 * h)) ℤ} {f' : I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex g) ℤ} {a b : ℝ} : HasModerateEntries f → HasModerateEntries f' →
    (∀ᶠ i in I.𝒰, F i * f i = f i * (H.D (w i)).F) → (∀ᶠ i in I.𝒰, (H.D (w i)).F * f' i = f' i * F i) →
    I.SizeLE (fun i => nsq (H.D (w i)).ψ (ψ i) (f i)) a → I.SizeLE (fun i => nsq (ψ i) (H.D (w i)).ψ (f' i)) b →
    ∃ x ∈ Λ, ∃ m u m', Den m ∧ Null ℓ (fun i => x i - m i • (intMat O (f' i) * c i * intMat O (f i))) ∧
      Equals ℓ (fun i => T.form (T.dagger (H.D (w i)).ψ (x i)) (x i)) u m' ∧ I.SizeLE (fun i => u i) (a + b)

def eight (n : ℕ) : (Fin n × Fin 4) ⊕ (Fin n × Fin 4) ≃ HomologyBasisIndex (4 * n) :=
  .sumCongr ((Equiv.prodComm _ _).trans finProdFinEquiv) ((Equiv.prodComm _ _).trans finProdFinEquiv)

def blk {n : ℕ} {S : Type} [Zero S] (A B : Matrix (Fin n) (Fin n) S) : Matrix (HomologyBasisIndex (4 * n)) (HomologyBasisIndex (4 * n)) S :=
  reindex (eight n) (eight n) (fromBlocks (blockDiagonal fun _ => A) 0 0 (blockDiagonal fun _ => B))

structure Bimodule (w : Weil h c₀) (G L L' R R' : Matrix ι ι ℤ) : Prop where
  symm : Gᵀ = G
  commute : L * R = R * L
  root_L : aeval L w.P = 0
  root_R : aeval R w.P = 0
  mul_L : L * L' = w.p
  mul_R : R * R' = w.p
  adj_L : Lᵀ * G = G * L'
  adj_R : Rᵀ * G = G * R'

def Polarises : Prop := ∀ (n : ℕ) (G L L' R R' : I → Matrix (Fin n) (Fin n) ℤ), I.Moderate (fun i => (w i).p) →
  HasModerateEntries G → HasModerateEntries L → HasModerateEntries L' → HasModerateEntries R → HasModerateEntries R' → (∀ᶠ i in I.𝒰, Bimodule (w i) (G i) (L i) (L' i) (R i) (R' i)) →
  (∀ x : Fin n → I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ, (∀ k, HasModerateEntries (x k)) →
    (∀ k, ∀ᶠ i in I.𝒰, (H.D (w i)).F * x k i = ∑ l, R i k l • x l i) →
    (∀ k, ∀ᶠ i in I.𝒰, x k i * (H.D (w i)).F = ∑ l, L i k l • x l i) → (∀ k, ∀ᶠ i in I.𝒰, x k i = 0) ∨
    ∀ᶠ i in I.𝒰, 0 < ∑ k, ∑ l, G i k l * (adj (H.D (w i)).ψ (H.D (w i)).ψ (x k i) * x l i).trace) →
  ∃ ψ : I → Matrix (HomologyBasisIndex (4 * n)) (HomologyBasisIndex (4 * n)) ℤ, HasModerateEntries ψ ∧ ∀ᶠ i in I.𝒰,
    (∃ D : DeligneModule (4 * n) (w i).p (w i).P (w i).j, D.F = blk (L' i)ᵀ (L i) ∧ D.ψ = ψ i) ∧
    ∀ A B, Aᵀ * G i = G i * B → A * R i = R i * A → B * R i = R i * B → (blk Bᵀ A)ᵀ * ψ i = ψ i * blk Aᵀ B

structure Projector (F ψ : Matrix ι ι ℤ) (m : ℤ) (e : Module.End ℤ (Matrix ι ι ℤ)) : Prop where
  pos : 0 < m
  idem (u) : e (e u) = m • e u
  symm (u v) : (e u * v).trace = (u * e v).trace
  adj (u) : e (adj ψ ψ u) = adj ψ ψ (e u)
  commute (u) : F * e u = e u * F

def ShortSpan : Prop := ∀ g : ℕ, ∃ C : ℕ, ∀ {h c₀} (w : Weil h c₀) (D : DeligneModule g w.p w.P w.j) (m e),
  Projector D.F D.ψ m e → ∃ (ε : HomologyBasisIndex g × HomologyBasisIndex g → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (d : ℤ), 0 < d ∧ d ≤ C * m ^ C ∧
    (∀ k, Commute D.F (ε k) ∧ |nsq D.ψ D.ψ (ε k)| ≤ C * m ^ C) ∧ ∀ u, d • e u ∈ Submodule.span ℤ (Set.range ε)

def TraceBound : Prop := ∀ {h c₀} (w : Weil h c₀) {g g'} (A : DeligneModule g w.p w.P w.j)
  (D : DeligneModule g' w.p w.P w.j) (m e z) (f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (f' : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g') ℤ),
  Projector D.F D.ψ m e → D.F * z = z * D.F → D.F * f = f * A.F → A.F * f' = f' * D.F →
  |(adj A.ψ D.ψ f * (z * e (adj D.ψ A.ψ f' * f')) * f).trace| ≤
    m * |nsq D.ψ D.ψ z| * |nsq A.ψ D.ψ f| * |nsq D.ψ A.ψ f'|

end Order
end ShtukaTheory.Abelian
