import Gln.GaussianModel.Foundations.Limit.Defs
import Gln.GaussianModel.Foundations.Defs.FactorExchange
import Gln.GaussianModel.Foundations.Slopes.Height
import Gln.GaussianModel.Foundations.Classes.PartialEmbeddings

noncomputable section
namespace GaussianFoundations
variable {L L' : Lin}

def Ext.KeepsSlopes [Sited L] [Degrees L] [Sited L'] [Degrees L'] (φ : Ext L L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w m⦄ ⦃Y' Y : L.Sub ι⦄, Bdl Y' → Bdl Y → Y' ≤ Y → (∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X + w * rk X ≤ m) →
    ∀ X, Bdl X → φ Y' ≤ X → X ≤ φ Y → deg (fun i => φ.div (D i)) X + w * rk X ≤ m

variable [World L] [World L']

class Integers.Large (L : Lin) [World L] : Prop where
  swaps : (Neutral : Class L).HasSwaps
  copy {L' : Lin} [World L'] (φ : Ext L L') : φ.KeepsSlopes → (Neutral : Class L').HasSwaps →
    ∀ {σ : ℕ → Type} [∀ n, Finite (σ n)] (X : ∀ n, L.Sub (σ n)) (V : ℕ → L.Div) (Y : ∀ n, L'.Sub (σ n)),
      ∃ (P : Lin) (_ : World P) (i : Ext P L') (j : Ext P L), (Neutral : Class P).HasSwaps ∧ i.KeepsSlopes ∧ j.KeepsSlopes ∧
        ∀ n, (∃ Z, i Z = Y n) ∧ (∃ Z, i Z = φ (X n) ∧ j Z = X n) ∧ ∃ U, i.div U = φ.div (V n) ∧ j.div U = V n

structure Copy (L' L : Lin) [World L'] [World L] where
  dom : Class L'
  closed : dom.Closed
  dom_perm {ι : Type} [Finite ι] (g) {Y : L'.Sub ι} : dom Y → dom (perm g Y)
  emb : PartialRankEmbedding dom L
  map_perm {ι : Type} [Finite ι] (g) {Y : L'.Sub ι} : dom Y → emb (perm g Y) = perm g (emb Y)
  ht_le {ι : Type} [Finite ι] {Y : L'.Sub ι} : dom Y → Bdl Y → Bdl (emb Y) ∧ ht (emb Y) ≤ ht Y

class HasCopies (L : Lin) [World L] : Prop where
  swaps : (Neutral : Class L).HasSwaps
  copy {L' : Lin} [World L'] (φ : Ext L L') : φ.Keeps → (Neutral : Class L').HasSwaps →
    ∀ {σ : ℕ → Type} [∀ n, Finite (σ n)] (X : ∀ n, L.Sub (σ n)) (V : ℕ → L.Div) (Y : ∀ n, L'.Sub (σ n)), ∃ c : Copy L' L,
      (∀ n, c.dom (Y n) ∧ c.dom (φ (X n)) ∧ c.emb (φ (X n)) = X n) ∧
      ∀ {ι : Type} [Finite ι] (e : ι → ℕ) {Z : L'.Sub ι}, c.dom Z → vol (fun i => V (e i)) (c.emb Z) = vol (fun i => φ.div (V (e i))) Z

structure WeakExt (L L' : Lin) [World L] [World L'] extends Emb L L' where
  ht_le {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (toFun X) ∧ ht (toFun X) ≤ ht X
  div : L.Div →ₗ[ℝ] L'.Div
  div_sup (D E) : div (D ⊔ E) = div D ⊔ div E
  divisorDegree_div (D) : ddeg (div D) = ddeg D
  vol_eq {ι : Type} [Finite ι] (D : ι → L.Div) (X : L.Sub ι) : vol (fun i => div (D i)) (toFun X) = vol D X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

instance : CoeFun (WeakExt L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

def Ext.weak (φ : Ext L L') : WeakExt L L' := { φ with ht_le := fun h => ⟨φ.bdl_iff.2 h, (φ.ht_eq h).le⟩ }

@[simp] theorem Ext.weak_apply (φ : Ext L L') {ι : Type} [Finite ι] (X : L.Sub ι) : φ.weak X = φ X := rfl
@[simp] theorem Ext.weak_div (φ : Ext L L') : φ.weak.div = φ.div := rfl

end GaussianFoundations
