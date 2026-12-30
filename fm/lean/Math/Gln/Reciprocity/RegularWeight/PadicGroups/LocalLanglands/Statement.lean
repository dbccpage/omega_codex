import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical TensorProduct
noncomputable section
namespace LocalCorrespondence
structure LF where
  F : Type
  [fld : Field F]
  [nf : NumberField F]
  v : RamanujanSelberg.Pl F
instance instFieldF (x : LF) : Field x.F := x.fld
instance (x : LF) : NumberField x.F := x.nf
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
namespace LF
variable (x : LF)
abbrev K := x.v.adicCompletion x.F
abbrev Kb := AlgebraicClosure x.K
abbrev G (n : ℕ) := GL (Fin n) x.K
def q : ℕ := Ideal.absNorm x.v.asIdeal
instance : MeasurableSpace x.K := borel _
instance instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO (n : ℕ) : MeasurableSpace (RamanujanSelberg.KO x.v n) := borel _
def W : Subgroup ((x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) := Subgroup.closure
  {w | w.2 = .ofAdd 1 ∧ ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → w.1 ζ = ζ ^ x.q}
variable {x}
def deg (w : x.W) : ℤ := w.1.2.toAdd
def nrm (s : ℂ) (w : x.W) : ℂ := (x.q : ℂ) ^ (deg w * s)
end LF
open LF
structure Ext (x y : LF) where
  f : x.K →+* y.K
  cont : Continuous f
  b : x.Kb ≃+* y.Kb
  comm : ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (f a)
variable {x y : LF} {l m n : ℕ}
def Ext.deg (e : Ext x y) : ℕ := letI := e.f.toAlgebra; Module.finrank x.K y.K
def Ext.nm (e : Ext x y) (a : y.K) : x.K := letI := e.f.toAlgebra; Algebra.norm x.K a
def Ext.tr (e : Ext x y) (a : y.K) : x.K := letI := e.f.toAlgebra; Algebra.trace x.K y.K a
def Ext.Im (e : Ext x y) (w' : y.W) (w : x.W) : Prop := ∀ z, e.b (w.1.1 z) = w'.1.1 (e.b z)

structure WD (x : LF) (n : ℕ) where
  ρ : x.W →* Mat n
  N : Mat n
  smooth : IsOpen {w | ρ w = 1}
  nil : IsNilpotent N
  rel : ∀ w, ρ w * N = nrm 1 w • (N * ρ w)
  ss : ∀ w, Module.End.IsSemisimple (ρ w).mulVecLin
namespace WD
def tr (V : WD x n) (w : x.W) : ℂ := (V.ρ w).trace
def Irr (V : WD x n) : Prop := 0 < n ∧ ∀ S : Submodule ℂ (Fin n → ℂ), (∀ w, ∀ a ∈ S, V.ρ w *ᵥ a ∈ S) → S = ⊥ ∨ S = ⊤
def IsSum {ι : Type} [Fintype ι] {d : ι → ℕ} (V : ∀ i, WD x (d i)) (s : ι → ℂ) (U : WD x n) : Prop := n = ∑ i, d i ∧
  ∃ j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ, ⨆ i, LinearMap.range (j i).mulVecLin = ⊤ ∧
    ∀ i, U.N * j i = j i * (V i).N ∧ ∀ w, U.ρ w * j i = nrm (s i) w • (j i * (V i).ρ w)
def Iso (V U : WD x n) : Prop := ∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * V.N ∧ ∀ w, U.ρ w * X.val = X.val * V.ρ w
def IsTensorProductWD (V : WD x n) (V' : WD x m) (U : WD x l) : Prop := l = n * m ∧
  ∃ t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ, Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤ ∧
    ∀ a b, U.N *ᵥ t a b = t (V.N *ᵥ a) b + t a (V'.N *ᵥ b) ∧ ∀ w, U.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (V'.ρ w *ᵥ b)
def IsSym (k : ℕ) (V : WD x n) (U : WD x l) : Prop := n = 2 ∧ l = k + 1 ∧
  ∃ t : MultilinearMap ℂ (fun _ : Fin k => Fin n → ℂ) (Fin l → ℂ), Submodule.span ℂ (Set.range t) = ⊤ ∧
    ∀ a, (∀ σ : Equiv.Perm (Fin k), t (a ∘ σ) = t a) ∧ U.N *ᵥ t a = ∑ i, t (Function.update a i (V.N *ᵥ a i)) ∧
      ∀ w, U.ρ w *ᵥ t a = t fun i => V.ρ w *ᵥ a i
def IsDual (V U : WD x n) : Prop :=
  ∃ B : GL (Fin n) ℂ, V.Nᵀ * B.val = -(B.val * U.N) ∧ ∀ w, (V.ρ w)ᵀ * B.val * U.ρ w = B.val
def IsSpecialTwist (k : ℕ) (V : WD x m) (U : WD x n) : Prop := n = (k + 1) * m ∧ ∃ j : Matrix (Fin n) (Fin m) ℂ,
  ⨆ i : ℕ, LinearMap.range (U.N ^ i * j).mulVecLin = ⊤ ∧ ∀ w, U.ρ w * j = nrm (-k / 2) w • (j * V.ρ w)
def IsEssentiallyDiscreteParameter (U : WD x n) (t : ℝ) : Prop :=
  (∃ m k, ∃ V : WD x m, V.Irr ∧ V.IsSpecialTwist k U) ∧ ∀ w, ‖(U.ρ w).det‖ = ‖nrm (n * t) w‖
def IsTemperedParameter (U : WD x n) : Prop := ∃ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, WD x (d i)), (∀ i, (V i).IsEssentiallyDiscreteParameter 0) ∧ IsSum V 0 U
def IsRes (e : Ext x y) (V : WD x n) (U : WD y n) : Prop :=
  ∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * V.N ∧ ∀ w' w, e.Im w' w → U.ρ w' * X.val = X.val * V.ρ w
def IsInd {ι : Type} [Fintype ι] {y : ι → LF} (e : ∀ i, Ext x (y i)) (V : ∀ i, WD (y i) m) (U : WD x n) : Prop :=
  n = ∑ i, (e i).deg * m ∧ ∃ j : ι → Matrix (Fin n) (Fin m) ℂ,
    ⨆ i, ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin = ⊤ ∧
    ∀ i, U.N * j i = j i * (V i).N ∧ ∀ w' w, (e i).Im w' w → U.ρ w * j i = j i * (V i).ρ w'
def inv (V : WD x n) : Submodule ℂ (Fin n → ℂ) := ⨅ w, ⨅ _ : deg w = 0, LinearMap.ker (V.ρ w - 1).mulVecLin
def inertiaInvariantsKerMonodromy (V : WD x n) : Submodule ℂ (Fin n → ℂ) := V.inv ⊓ LinearMap.ker V.N.mulVecLin
def Unr (V : WD x n) : Prop := V.N = 0 ∧ V.inv = ⊤
end WD
def detOn (A : Mat n) (S : Submodule ℂ (Fin n → ℂ)) : ℂ :=
  if h : ∀ a ∈ S, A.mulVecLin a ∈ S then LinearMap.det (A.mulVecLin.restrict h) else 0
def WD.WeilDeligneLFactorInv (V : WD x n) (Φ : x.W) (s : ℂ) : ℂ := detOn (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
def WD.eps (ε : EpsilonFactorFunction) (V : WD x n) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) : ℂ := ε x ψ (V.tr * nrm s) *
  (detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv / detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy)

abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
def IsArt (a : ArtinMapFamily) : Prop := ∀ x, Function.Surjective (a x) ∧ (∀ w, ‖(a x w : x.K)‖ = (x.q : ℝ) ^ deg w) ∧
  ∀ (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] [IsAbelianGalois x.K L] (w : x.W),
    (∀ z ∈ L, w.1.1 z = z) ↔ ∃ b : L, (a x w : x.K) = Algebra.norm x.K b

structure Irr (x : LF) (n : ℕ) where
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [mod : Module ℂ V]
  π : Representation ℂ (x.G n) V
  smooth : ∀ a, IsOpen {g | π g a = a}
  irr : π.IsIrreducible
instance (σ : Irr x n) : AddCommGroup σ.V := σ.addCommGroup₂
instance (σ : Irr x n) : Module ℂ σ.V := σ.mod
namespace Irr
def IsDetCharacterTwist (σ : Irr x n) (χ : x.Kˣ →* ℂˣ) (τ : Irr x n) : Prop :=
  ∃ e : σ.V ≃ₗ[ℂ] τ.V, ∀ g a, τ.π g (e a) = (χ (GeneralLinearGroup.det g) : ℂ) • e (σ.π g a)
abbrev Iso (σ τ : Irr x n) : Prop := σ.IsDetCharacterTwist 1 τ
def IsDual (σ τ : Irr x n) : Prop :=
  ∃ B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ, B ≠ 0 ∧ ∀ g a b, B (σ.π g a) (τ.π g b) = B a b
def IsCentralCharacter (σ : Irr x n) (ω : x.Kˣ →* ℂˣ) : Prop := ∀ z a, σ.π (RamanujanSelberg.blockScalarDiagonal n z) a = (ω z : ℂ) • a
def SC (σ : Irr x n) : Prop := ∀ i, 0 < i → i < n →
  Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a} = ⊤
def Wh (σ : Irr x n) (ψ : AddChar x.K Circle) : Set (x.G n → ℂ) := {W | ∃ (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V),
  (∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
    Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b) ∧ W = fun g => Λ (σ.π g a)}
def Generic (σ : Irr x n) : Prop := ∀ ψ : AddChar x.K Circle, Continuous ψ → ψ ≠ 1 → ∃ W ∈ σ.Wh ψ, W ≠ 0
end Irr
section induction
variable {r : ℕ} {d : Fin r → ℕ}
def Ind (e : (Σ i, Fin (d i)) ≃ Fin n) (σ : ∀ i, Irr x (d i)) (z : Fin r → ℂ) : Set (x.G n → ⨂[ℂ] i, (σ i).V) :=
  {f | IsOpen {k | ∀ g, f (g * k) = f g} ∧ ∀ (p : x.G n) (l : ∀ i, x.G (d i)) g,
    p.val.BlockTriangular (fun a => (e.symm a).1) → (∀ i a b, p.val (e ⟨i, a⟩) (e ⟨i, b⟩) = (l i).val a b) →
    f (p * g) = (∏ i, (‖(l i).val.det‖ : ℂ) ^ (z i + (∑ j with i < j, (d j : ℂ) - ∑ j with j < i, (d j : ℂ)) / 2)) •
      PiTensorProduct.map (fun i => (σ i).π (l i)) (f g)}
def IsQuotientOfInduced (σ : ∀ i, Irr x (d i)) (z : Fin r → ℂ) (τ : Irr x n) : Prop :=
  ∃ (e : (Σ i, Fin (d i)) ≃ Fin n) (T : (x.G n → ⨂[ℂ] i, (σ i).V) →ₗ[ℂ] τ.V), Monotone (fun a => (e.symm a).1) ∧
    T '' Ind e σ z = Set.univ ∧ ∀ f ∈ Ind e σ z, ∀ h, T (fun g => f (g * h)) = τ.π h (T f)
end induction

def ev (W : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  if h : M.det ≠ 0 then W (GeneralLinearGroup.mkOfDetNeZero M h) else 0
def tilde (W : x.G n → ℂ) (g : x.G n) : ℂ := ev W ((g⁻¹).valᵀ.submatrix Fin.rev id)
structure Ms (x : LF) where
  ψ : AddChar x.K Circle
  cont : Continuous ψ
  ne : ψ ≠ 1
  dx : Measure x.K
  [haar : dx.IsAddHaarMeasure]
  self : dx {a | ‖a‖ ≤ 1} * dx {b | ∀ a, ‖a‖ ≤ 1 → ψ (a * b) = 1} = 1
  ϖ : x.Kˣ
  unif : RamanujanSelberg.Unif x.v ϖ
  dk : ∀ m, Measure (RamanujanSelberg.KO x.v m)
  haarK : ∀ m, (dk m).IsHaarMeasure
variable (D : Ms x)
def iwasawaIntegral₂ (f : x.G m → ℂ) : ℂ := ∑' a : Fin m → ℤ, (∏ i, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
  ∫ k, ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m
def blk (n : ℕ) {j : ℕ} (h : x.G m) (u : Fin j × Fin m → x.K) : Matrix (Fin n) (Fin n) x.K := of fun a b =>
  if hb : b.val < m then (if ha : a.val < m then h.val ⟨a, ha⟩ ⟨b, hb⟩ else
    if hj : a.val - m < j then u (⟨a - m, hj⟩, ⟨b, hb⟩) else 0) else if a = b then 1 else 0
def RankinSelbergIntegralLowerRank (j : ℕ) (W : x.G n → ℂ) (W' : x.G m → ℂ) (s : ℂ) : ℂ := iwasawaIntegral₂ D fun h =>
  (∫ u : Fin j × Fin m → x.K, ev W (blk n h u) ∂Measure.pi fun _ => D.dx) * W' h *
    (‖h.val.det‖ : ℂ) ^ (s - ((n : ℂ) - m) / 2)
def RankinSelbergIntegralEqualRank (W W' : x.G (n + 1) → ℂ) (φ : (Fin (n + 1) → x.K) → ℂ) (s : ℂ) : ℂ :=
  iwasawaIntegral₂ D fun g => W g * W' g * φ (g.val (Fin.last n)) * (‖g.val.det‖ : ℂ) ^ s
def hat (φ : (Fin n → x.K) → ℂ) (b : Fin n → x.K) : ℂ := ∫ a, φ a * (D.ψ (a ⬝ᵥ b) : ℂ) ∂Measure.pi fun _ => D.dx
def partialLongWeylTranslate (m : ℕ) (W : x.G n → ℂ) (g : x.G n) : ℂ := ev W (g.val * of fun a b =>
  if a.val < m then (if a = b then 1 else 0) else if a.val + b.val + 1 = n + m then 1 else 0)
def Quot (x : LF) (P Ψ e : ℂ → ℂ) : Prop :=
  (∃ (p : Polynomial ℂ) (N : ℕ), ∀ s, e s * ((x.q : ℂ) ^ s) ^ N = p.eval ((x.q : ℂ) ^ s)) ∧
  ∃ c : ℝ, ∀ s : ℂ, c < s.re → e s = Ψ s * P s
def HasLocalFactors (x : LF) (𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))) (P Pd ε : ℂ → ℂ) : Prop :=
  (∃ Ψ ∈ Submodule.span ℂ (Prod.fst '' 𝓘), Quot x P Ψ 1) ∧ (∃ Ψ ∈ Submodule.span ℂ (Prod.snd '' 𝓘), Quot x Pd Ψ 1) ∧
  ∀ Ψ ∈ 𝓘, ∃ e e', Quot x P Ψ.1 e ∧ Quot x Pd Ψ.2 e' ∧ ∀ s, e' (1 - s) = ε s * e s
def HasLocalLAndEpsilonFactors (σ : Irr x n) (τ : Irr x m) (P Pd ε : ℂ → ℂ) : Prop := ∀ ω, τ.IsCentralCharacter ω →
  (m < n → HasLocalFactors x {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ τ.Wh D.ψ⁻¹,
    Ψ = (RankinSelbergIntegralLowerRank D 0 W W', RankinSelbergIntegralLowerRank D (n - m - 1) (partialLongWeylTranslate m (tilde W)) (tilde W'))} P Pd fun s => ω (-1) ^ (n - 1) * ε s) ∧
  ∀ k (h : n = k + 1) (h' : m = k + 1), HasLocalFactors x {Ψ | ∃ W ∈ (h ▸ σ : Irr x (k + 1)).Wh D.ψ,
    ∃ W' ∈ (h' ▸ τ : Irr x (k + 1)).Wh D.ψ⁻¹, ∃ φ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
    Ψ = (RankinSelbergIntegralEqualRank D W W' φ, RankinSelbergIntegralEqualRank D (tilde W) (tilde W') (hat D φ))} P Pd fun s => ω (-1) ^ (n - 1) * ε s

structure IsEps (a : ArtinMapFamily) (ε : EpsilonFactorFunction) : Prop where
  ne : ∀ x (D : Ms x) n (V : WD x n), ε x D.ψ V.tr ≠ 0
  add : ∀ x (D : Ms x) n m l (V : WD x n) (V' : WD x m) (U : WD x l), U.tr = V.tr + V'.tr →
    ε x D.ψ U.tr = ε x D.ψ V.tr * ε x D.ψ V'.tr
  ind : ∀ x y (e : Ext x y) (D : Ms x) (D' : Ms y) m n (V V' : WD y m) (U U' : WD x n), (∀ b, D'.ψ b = D.ψ (e.tr b)) →
    WD.IsInd (fun _ : Unit => e) (fun _ => V) U → WD.IsInd (fun _ : Unit => e) (fun _ => V') U' →
    ε x D.ψ U.tr * ε y D'.ψ V'.tr = ε x D.ψ U'.tr * ε y D'.ψ V.tr
  one : ∀ x (D : Ms x) (σ τ : Irr x 1) χ (V V' : WD x 1) Φ, σ.IsCentralCharacter χ → τ.IsCentralCharacter 1 → (∀ w, (V.ρ w).det = χ (a x w)) →
    V.IsDual V' → deg Φ = -1 → HasLocalLAndEpsilonFactors D σ τ (V.WeilDeligneLFactorInv Φ) (V'.WeilDeligneLFactorInv Φ) fun s => ε x D.ψ (V.tr * nrm s)
abbrev Rec := ∀ x n, Irr x n → WD x n
structure IsLocalLanglandsCorrespondence (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop where
  inj : ∀ x n (σ τ : Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ)
  surj : ∀ x n (V : WD x n), ∃ σ, (r x n σ).Iso V
  cc : ∀ x n (σ : Irr x n) ω, σ.IsCentralCharacter ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w)
  tw : ∀ x n (σ τ : Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsDetCharacterTwist χ τ → ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
    ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w)
  dual : ∀ x n (σ τ : Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ)
  pair : ∀ x (D : Ms x) n m (σ : Irr x n) (τ : Irr x m) (U U' : WD x (n * m)) Φ, 0 < m → σ.Generic → τ.Generic →
    (r x n σ).IsTensorProductWD (r x m τ) U → U.IsDual U' → deg Φ = -1 → HasLocalLAndEpsilonFactors D σ τ (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ)
  sc : ∀ x n (σ : Irr x n), 0 < n → (σ.SC ↔ (r x n σ).Irr)
  seg : ∀ x m n k (σ : Irr x m) (τ : Irr x n), 0 < m → σ.SC → IsQuotientOfInduced (fun _ : Fin (k + 1) => σ) (fun i => i - k / 2) τ →
    (r x m σ).IsSpecialTwist k (r x n τ)
  lang : ∀ x n k (d : Fin k → ℕ) (σ : ∀ i, Irr x (d i)) (t : Fin k → ℝ) (τ : Irr x n), Antitone t →
    (∀ i, (r x _ (σ i)).IsEssentiallyDiscreteParameter (t i)) → IsQuotientOfInduced σ 0 τ → WD.IsSum (fun i => r x _ (σ i)) 0 (r x n τ)
def All : Prop := (∀ (p : ℕ) [Fact p.Prime], ∃ (x : LF) (c : x.K ≃+* ℚ_[p]), Continuous c) ∧
  ∀ (x : LF) (L : IntermediateField x.K x.Kb), FiniteDimensional x.K L →
    ∃ (y : LF) (e : Ext x y), ∀ z, z ∈ L ↔ ∃ a : y.K, e.b z = algebraMap _ _ a
abbrev lf {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) : LF := ⟨F, v⟩
def Ext.Over {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K}
    (e : Ext (lf v) (lf w)) : Prop := ∀ a : F, e.f (algebraMap F _ a) = algebraMap K (lf w).K (algebraMap F K a)
def LocalDataNonempty : Prop := (∀ x : LF, Nonempty (Ms x) ∧ (∀ ψ : AddChar x.K Circle, Continuous ψ → ψ ≠ 1 → ∃ D : Ms x, D.ψ = ψ) ∧
    ∃ Φ : x.W, deg Φ = -1) ∧ (∀ x y (e : Ext x y) w', ∃! w, e.Im w' w) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K),
    ∃ e : Ext (lf (w.under (𝓞 F))) (lf w), e.Over
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
def HenniartUniqueness (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := ∀ (x : LF) (r' : ∀ n, Irr x n → WD x n),
  (∀ n (σ : Irr x n), 0 < n → σ.SC → (r' n σ).Irr) →
  (∀ (σ : Irr x 1) ω, σ.IsCentralCharacter ω → ∀ w, ((r' 1 σ).ρ w).det = ω (a x w)) →
  (∀ (D : Ms x) n m (σ : Irr x n) (τ : Irr x m) (U U' : WD x (n * m)) Φ, 0 < m → m < n → σ.SC → τ.SC →
    (r' n σ).IsTensorProductWD (r' m τ) U → U.IsDual U' → deg Φ = -1 → HasLocalLAndEpsilonFactors D σ τ (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ)) →
  ∀ n (σ : Irr x n), 0 < n → σ.SC → (r' n σ).Iso (r x n σ)
def Natural (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := ∀ x y (e : Ext x y),
  (∀ w' w, e.Im w' w → (a x w : x.K) = e.nm (a y w')) ∧ (e.deg = 1 →
    (∀ (D : Ms x) (D' : Ms y) n (V : WD x n) (U : WD y n), (∀ b, D.ψ b = D'.ψ (e.f b)) → WD.IsRes e V U →
      ε x D.ψ V.tr = ε y D'.ψ U.tr) ∧
    ∀ n (σ : Irr x n) (τ : Irr y n) (j : σ.V ≃ₗ[ℂ] τ.V),
      (∀ g b, j (σ.π g b) = τ.π (GeneralLinearGroup.map e.f g) (j b)) → WD.IsRes e (r x n σ) (r y n τ))
def LLC : Prop := All ∧ LocalDataNonempty ∧ (∃ a ε r, IsLocalLanglandsData a ε r) ∧ (∀ a a', IsArt a → IsArt a' → a = a') ∧
  (∀ a ε ε', IsArt a → IsEps a ε → IsEps a ε' → ∀ x (D : Ms x) n (V : WD x n), ε x D.ψ V.tr = ε' x D.ψ V.tr) ∧
  (∀ a ε r a' ε' r', IsLocalLanglandsData a ε r → IsLocalLanglandsData a' ε' r' → ∀ x n σ, (r x n σ).Iso (r' x n σ)) ∧
  ∀ a ε r, IsLocalLanglandsData a ε r → HenniartUniqueness a ε r ∧ Natural a ε r
end LocalCorrespondence
end
