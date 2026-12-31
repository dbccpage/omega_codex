import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.OrdinaryPolynomials
import Gln.GaussianModel.RankTwo.Points.Grid.Action.KroneckerProduct
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial ValuedField Orbits
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} {α : Type} (κ : Type) [Finite κ]

def each : L.Map Unit Unit →+* L.Map κ κ where
  toFun f := ((Lin.Map.ofMat (.pull (·, ()))).comp ((f.right κ).comp (.ofMat (.pull Prod.fst)))).copy (fun x k => f (fun _ => x k) ()) (by simp)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simps] def product {κ : Type} {ι ι' : τ → Type} (A : Space Q ι κ) (B : Space Q' ι' Unit) : Space (Q.mul Q') (fun i => ι i × ι' i) κ where
  emb i p := ((A.emb i p.1).1, (Q.split Q' i).symm ((A.emb i p.1).2, (B.emb i p.2).2))
  inj := (A.inj.and B.inj).mono fun _ h _ _ e => by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
    exact Prod.ext (h.1 (Prod.ext e.1 e.2.1)) (h.2 (Prod.ext rfl e.2.2))

variable (Q Q') in
abbrev plane := product (.monomials Q κ) (.block Q')

section
variable (𝒜 : Acts Q R L) (ℬ : Acts Q' R L) (𝒥 : Acts (Q.mul Q') R L)

def kernelAt (a : τ → Qbar) (ε : ℝ) : L.Sub κ := (𝒜.rem κ fun i => (X - C (a i)) ^ Q.len ε i).ker

def dilate (a : τ → Qbar) : L.Map κ κ := 𝒜.oper κ κ fun i p => p.comp (C (a i) * X)

variable (Q) in
def flag (t : ℝ) : L.Sub Unit := (ℬ.act fun i => .diagonal fun v => if Q i - v % Q i ≤ Q.len t i then 1 else 0).range

def diag (w : τ → ℕ → ℕ → Qbar) : L.Map κ κ := 𝒥.op (plane Q Q' κ) (plane Q Q' κ) fun i => .diagonal fun p => w i p.1 p.2

def shear : L.Map κ κ := 𝒥.op (plane Q Q' κ) (plane Q Q' κ) fun _ => .of fun p' p => if p'.1 = p.1 ∧ p'.2.1 = p.1 + p.2 then 1 else 0

def inverseShear : L.Map κ κ := 𝒥.op (plane Q Q' κ) (plane Q Q' κ) fun _ => .of fun p p' => if p'.1 = p.1 ∧ p'.2.1 = p.1 + p.2 then 1 else 0

def carry (j : ℕ) : L.Map κ κ := diag κ 𝒥 fun i u v => if (u + v % Q i) / Q i = j then 1 else 0

def dilation (ϖ : L.Map Unit Unit) : L.Map κ κ := shear κ 𝒥 * ∑ j ∈ Finset.range (Nat.card κ + 1), carry κ 𝒥 j * each κ ϖ ^ j

def codilation (ϖ : L.Map Unit Unit) : L.Map κ κ :=
  (∑ j ∈ Finset.range (Nat.card κ + 1), carry κ 𝒥 j * each κ ϖ ^ (Nat.card κ - j)) * inverseShear κ 𝒥

structure IsJoint : Prop where
  ratio : Q'.Ratio Q 0
  kronecker {a b} : Entries R a → Entries R b → (𝒥.act fun i => (a i ⊗ₖ b i).submatrix (Q.split Q' i) (Q.split Q' i)) = 𝒜.act a * ℬ.act b

end

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K']

variable (Q') in
structure Joint (𝒜 : Ordinary Q R K) where
  long : Ordinary Q' R K
  both : Ordinary (Q.mul Q') R K
  joint : IsJoint 𝒜.toActs long.toActs both.toActs
  disjoint : Disjoint 𝒜.sites long.sites
  sites_both : both.sites = 𝒜.sites ∪ long.sites

abbrev off (S : Set Site) (F : SubField K) : Class K := F.toClass ⊓ On Sᶜ

variable (K') in
structure Shared (S : Set Site) (F : SubField K) extends PartialRankEmbedding (off S F) K' where
  map_perm {ι : Type} [Finite ι] {g : Equiv.Perm Site} {X : K.Sub ι} : (∀ s ∈ S, g s = s) → off S F X → toFun (perm g X) = perm g (toFun X)
  test_eq {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ} (f : Mat ι κ) {X : K.Sub ι} : off S F X → 0 < θ → test θ f (toFun X) = test θ f X

instance {S} {F : SubField K} : CoeFun (Shared K' S F) fun _ => ∀ {ι : Type} [Finite ι], K.Sub ι → K'.Sub ι := ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

def adjoin (𝒜 : Acts Q R K) (E : SubField K) (t : τ → Qbar) : SubField K :=
  sInf {F | E ≤ F ∧ ∀ (κ : Type) [Finite κ] (k : ℤ) ε, F (kernelAt κ 𝒜 (fun i => k * t i) ε)}

def Joint.Generic {𝒜 : Ordinary Q R K} (J : Joint Q' 𝒜) (E : SubField K) (q a : τ → Qbar) : Prop :=
  ∃ φ : Shared K J.long.sites (adjoin 𝒜.toActs E (q * a)), (∀ {ι : Type} [Finite ι] {X : K.Sub ι}, off J.long.sites E X → φ X = X) ∧
    ∀ (κ : Type) [Finite κ] (k : ℤ) ε, φ (kernelAt κ 𝒜.toActs (fun i => k * (q * a) i) ε) =
      (shear κ J.both.toActs).preimage (kernelAt κ 𝒜.toActs (fun i => k * q i) ε)

def IsStaircase {ι : Type} [Finite ι] (C : ℝ → K.Sub ι) (M : K.Mod ι) : Prop := ∀ t, sub (C t) ⊓ ball t ≤ M ∧ M ≤ sub (C t) ⊔ ball t

structure Generators (C : ℝ → K.Sub Unit) (T S : Set Site) (β ϖ : K.Map Unit Unit) : Prop where
  le : T ⊆ S
  on_β : (On S).HasMap β
  on_ϖ : (On (S \ T)).HasMap ϖ
  act_β : IsStaircase C (β.act (ball 0))
  act_ϖ : ϖ.act (ball 0) = ball 1

structure IsCyclic {τ' : Scale} {P P' : Width τ'} {R' : (τ' → Qbar) → Prop} {𝒜 : Acts Q R K} {E : SubField K} {S : Set Site} {t : τ → Qbar}
    (e : PartialFieldEmb E K') (𝒥 : Acts (P.mul P') R' K') (β ϖ : K'.Map Unit Unit) (φ : Shared K' S (adjoin 𝒜 E t)) : Prop where
  of_mem {ι : Type} [Finite ι] {X : K.Sub ι} : off S E X → φ X = e X
  kernel (κ : Type) [Finite κ] (k : ℤ) (ε) :
    φ (kernelAt κ 𝒜 (fun i => k * t i) ε) = (dilation κ 𝒥 ϖ * each κ β).preimage (e (kernelAt κ 𝒜 (fun _ => k) ε))

end RankTwoForms.Integers.Gauss
