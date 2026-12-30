import Gln.ZilberPink.UniversalFamily.Statement
import Gln.ZilberPink.Siegel.CommutativeAlgebraStatements

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Sub (r : ℕ) := Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)
def tau (T : Pt (g + r)) : Pt g := T.submatrix (Fin.castAdd r) (Fin.castAdd r)
def pur {R : Type} (A : Mat (g + r) R) : Mat g R :=
  A.submatrix (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r))
def frm (T : Pt (g + r)) : Mat (g + r) ℂ := fromCols (omR T) (Matrix.of fun a =>
  Fin.addCases (fun i => star (omR T a (Fin.castAdd r i))) fun j => low ℂ g j a)
def gr (T : Pt (g + r)) : Mat (g + r) ℂ := frm T * fromBlocks (I • 1) 0 0 (-I • 1) * (frm T)⁻¹
def toC {G : ℕ} (A : Mat G ℚ) : Mat G ℂ := A.map (Rat.cast : ℚ → ℂ)
def cs {G : ℕ} (𝔩 : Lie G) : Submodule ℂ (Mat G ℂ) := Submodule.span ℂ (toC '' (𝔩 : Set (Mat G ℚ)))
def IsPar (A : Mat (g + r) ℚ) : Prop := IsSymplecticLie A ∧ ∃ c : ℚ, ∀ j, A *ᵥ low ℚ g j = c • low ℚ g j
def Nor (𝔩 : Lie (g + r)) (T : Pt (g + r)) : Prop :=
  T ∈ mixed g r ∧ (∀ A ∈ 𝔩, IsPar A) ∧ ∀ A ∈ 𝔩, gr T * toC A - toC A * gr T ∈ cs 𝔩
def Adm (𝔥 : Lie (g + r)) (T : Pt (g + r)) : Prop := T ∈ mixed g r ∧ (∀ A ∈ 𝔥, IsPar A) ∧ gr T ∈ cs 𝔥
def ws (𝔩 : Lie (g + r)) (T₀ : Pt (g + r)) : Set (Pt (g + r)) := {T ∈ mixed g r | gr T - gr T₀ ∈ cs 𝔩}
def md {G : ℕ} (𝔩 : Lie G) (T : Pt G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => omL T * toC A * omR T) '' (𝔩 : Set (Mat G ℚ))))
def mt (T : Pt (g + r)) : Lie (g + r) := sInf {𝔥 | gr T ∈ cs 𝔥}
def un (g : ℕ) (𝔲 : Sub r) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _
  {A | ∃ S ∈ 𝔲, A = fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0}
def mtu (𝔲 : Sub r) (T : Pt (g + r)) : Lie (g + r) := mt T ⊔ un g 𝔲
def core (𝔥 : Lie (g + r)) : Set (Mat (g + r) ℚ) :=
  {A ∈ 𝔥 | pur A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = pur (A * B - B * A)}}
def Sz (𝔥 : Lie (g + r)) (N : ℕ) : Prop := ∃ γ : Sp (g + r), InP γ ∧ 𝔥.toSubmodule ≤ Submodule.span ℚ
  {A ∈ 𝔥 | ∃ B : Mat (g + r) ℤ, (∀ i j, |B i j| ≤ N) ∧ toQ B = toQ γ.1 * A * toQ γ⁻¹.1}

def sys (T : Pt (g + r)) (y : SymplecticIndex (g + r) → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin (g + r) → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin (g + r) → ℂ := fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + a j
    let b : Fin (g + r) → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
abbrev Kx (g r M : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2} × LevelCharacteristic g M
def co (M : ℕ) (T : Pt (g + r)) (k : Kx g r M) : ℂ := sys T (Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j =>
    k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0))
def stb (g r M : ℕ) : Subgroup (Sp (g + r)) :=
  Subgroup.closure {γ | InP γ ∧ ∀ T ∈ mixed g r, Par (co M T) (co M (act γ.1 T))}
def mon {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : ℂ := (α i).prod fun k e => x k ^ e
def vec (o : Option {p : Fin r × Fin r // p.1 ≤ p.2}) (j : Fin r) : ℚ :=
  o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def Like {M : ℕ} (𝔲 : Sub r) (β β' : Kx g r M →₀ ℕ) : Prop := β.degree = β'.degree ∧ ∀ S ∈ 𝔲,
  (β.sum fun k e => (e : ℚ) * (vec k.1 ⬝ᵥ S *ᵥ vec k.1)) = β'.sum fun k e => (e : ℚ) * (vec k.1 ⬝ᵥ S *ᵥ vec k.1)
structure Mod (g r M : ℕ) (𝔲 : Sub r) where
  n : ℕ
  α : Fin n → Kx g r M →₀ ℕ
  𝒯 : Finset (Finset (Fin n))
  symm : ∀ S ∈ 𝔲, S.IsSymm
  model : F.Model (mixed g r) (fun T => mon α (co M T)) 𝒯
  sep : ∀ T ∈ mixed g r, ∀ T' ∈ mixed g r,
    Par (mon α (co M T)) (mon α (co M T')) ↔ T' ∈ orb (stb g r M) (ws (un g 𝔲) T)
  perm : ∀ π : LevelCharacteristic g M ≃ LevelCharacteristic g M, ∀ i, ∃ i', α i' = (α i).mapDomain (Prod.map id π)
  hom : ∀ i i', Like 𝔲 (α i) (α i')
  gen : ∀ T ∈ mixed g r, ∀ s : Finset (Kx g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, Like 𝔲 β β') →
    ∃ (γ : Kx g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
      ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l)
namespace Mod
variable {M : ℕ} {𝔲 : Sub r} (D : Mod g r M 𝔲)
def θ (T : Pt (g + r)) : Fin D.n → ℂ := mon D.α (co M T)
abbrev fm := F.fm D.θ
def Spc (_ : Mod g r M 𝔲) (S : Set (Pt (g + r))) : Prop :=
  ∃ 𝔥 T, Adm 𝔥 T ∧ un g 𝔲 ≤ 𝔥 ∧ S = orb (stb g r M) (ws 𝔥 T)
def sp (_ : Mod g r M 𝔲) (T : Pt (g + r)) : Set (Pt (g + r)) := orb (stb g r M) (ws (mtu 𝔲 T) T)
def Cx (_ : Mod g r M 𝔲) (S : Set (Pt (g + r))) (N : ℕ) : Prop :=
  ∃ 𝔥 T, Adm 𝔥 T ∧ Sz 𝔥 N ∧ S = orb (stb g r M) (ws 𝔥 T)
def loc (K : Subfield ℂ) (T : Pt (g + r)) := F.loc (mixed g r) D.θ K T
def td (T : Pt (g + r)) : ℕ := F.dim (mixed g r) D.fm (D.loc F.Qb T)
def dfc (W : Set (Pt (g + r))) : ℤ := F.defect (mixed g r) D.fm D.Spc W
def Jump (V : Set (Pt (g + r))) (T : Pt (g + r)) : Prop := F.Jump (mixed g r) D.θ D.sp V T
def Lim (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)) (q : Pt (g + r)) : Prop :=
  q ∈ mixed g r ∧ ∀ f ∈ F.formsOver D.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
end Mod
structure MMark (σ : ℂ ≃+* ℂ) (T T' : Pt (g + r)) (u : ℕ → Mat (g + r) ℤ) : Prop where
  src : T ∈ mixed g r
  tgt : T' ∈ mixed g r
  pure : Mark σ (tau T) (tau T') fun N => pur (u N)
  coh : ∀ N N', 0 < N' → N ∣ N' → Cong N (u N) (u N')
  row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    Cong N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : SymplecticIndex (g + r) → ℤ,
    σ (sys T fun i => (y i : ℚ) / N) = κ * sys T' fun i => ((u N' *ᵥ y) i : ℚ) / N
structure Slice (𝔮 𝔟 𝔮' : Lie (g + r)) (𝔲 : Sub r) : Prop where
  le : 𝔟 ≤ 𝔮 ∧ 𝔮 ≤ 𝔟.normalizer ∧ 𝔮' ≤ 𝔮 ∧ un g 𝔲 ≤ 𝔮' ⊓ 𝔟
  ex : ∀ T, Adm 𝔮 T → ∃ T' ∈ ws 𝔟 T, Adm 𝔮' T' ∧ md (𝔮' ⊓ 𝔟) T' = Module.finrank ℚ 𝔲
def shuffle (g₁ r₁ g r : ℕ) : Fin (g₁ + r₁) ⊕ Fin (g + r) ≃ Fin ((g₁ + g) + (r₁ + r)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)
def bsum {g₁ r₁ : ℕ} (s : Pt (g₁ + r₁)) (T : Pt (g + r)) : Pt ((g₁ + g) + (r₁ + r)) :=
  reindex (shuffle g₁ r₁ g r) (shuffle g₁ r₁ g r) (fromBlocks s 0 0 T)
def MArc (T : ℂ → Pt (g + r)) : Prop := Hol (ent T) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ mixed g r
def Kuga (g r M : ℕ) (𝔲 : Sub r) (V : Set (Pt (g + r))) : Prop := ∃ j₀ : Fin r,
  𝔲 = Submodule.span ℚ {single j₀ j₀ 1} ∧
    V ⊆ orb (stb g r M) {T ∈ mixed g r | ∀ j ≠ j₀, ∀ a ≠ Fin.natAdd g j, T a (Fin.natAdd g j) = 0}
abbrev Cls := ∀ g r _M : ℕ, Sub r → Set (Pt (g + r)) → Prop
def All : Cls := fun _ _ _ _ _ => True
def Ev (P : ∀ (g r M : ℕ) (𝔲 : Sub r), Mod g r M 𝔲 → Prop) : Prop :=
  ∀ g, Lev fun M => ∀ r 𝔲 D, P g r M 𝔲 D

def UniversalFamilyDef4 : Prop := ∀ g, Lev fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (Mod g r M 𝔲)
def UniversalFamilyDef3 : Prop := ∀ g r σ (T : Pt (g + r)) τ' u₀, T ∈ mixed g r → Mark σ (tau T) τ' u₀ → ∀ L, 0 < L →
  ∃ T' u, MMark σ T T' u ∧ tau T' = τ' ∧ (∀ N, pur (u N) = u₀ N) ∧
    ∀ j, u L *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1
def UniversalFamilyDef2 : Prop := ∀ g r σ (T T' : Pt (g + r)) u (𝔲 : Sub r), MMark σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
  md (mtu 𝔲 T') T' = md (mtu 𝔲 T) T ∧ Carry u (core (mtu 𝔲 T)) (core (mtu 𝔲 T'))
def UniversalFamilyDef1 : Prop := Ev fun g r M 𝔲 D => F.Spec (mixed g r) D.θ D.Spc D.sp D.Cx (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, Adm 𝔥 T → un g 𝔲 ≤ 𝔥 →
    F.dim (mixed g r) D.fm (orb (stb g r M) (ws 𝔥 T)) + Module.finrank ℚ 𝔲 = md 𝔥 T
def ASm : Prop := ∀ g, Lev fun M => ∀ r (T : ℂ → Pt (g + r)) (c₀ : Kx g r M), MArc T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, Nor 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ ws 𝔩 (T 0)) ∧
    ∀ a b, RkLe a (ent T) → RkLe b (fun t => F.rat (co M) c₀ (T t)) → md 𝔩 (T 0) + 1 ≤ a + b
def UniversalFamilyDef5 : Prop := Ev fun g r _ 𝔲 D => ∀ V (T : ℂ → Pt (g + r)), F.Closed (mixed g r) D.fm V → MArc T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → RkLe 1 (ent T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ ws (un g 𝔲) (T 0)) → D.Jump V (T 0)
def FPm : Prop := ∀ g, Lev fun M => ∀ r (W : Set (Pt (g + r))), F.Subvariety (mixed g r) (F.fm (co M)) W →
  ∃ (B : Set (Pt (g + r))) (h : Pt (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.fm (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ orb (stb g r M) B) ∧
    (∀ T ∈ B, Nor 𝔩 T ∧ B ⊆ ws 𝔩 T ∧ ∀ 𝔩', B ⊆ ws 𝔩' T → 𝔩 ≤ 𝔩') ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → Sp (g + r)),
      (∀ i, γ i ∈ stb g r M ∧ ∀ T ∈ B, act (γ i).1 T ∈ B) ∧ ∀ Y, IsPar Y →
        A * Y - Y * A = ∑ i, c i • (toQ (γ i).1 * Y * toQ (γ i)⁻¹.1 - Y)
def NBC : Prop := Ev fun g r _ _ D => ∀ (g₁ r₁ : ℕ) V (ε : ℝ), F.Closed (mixed g r) D.fm V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ mixed g₁ r₁, ∀ (k N : ℕ) (S : Finset (Pt (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (mixed g r) D.fm (D.sp p) = k ∧ ∃ 𝔥, Adm 𝔥 (bsum s p) ∧ Sz 𝔥 N ∧
      ∀ T ∈ mixed g r, Adm 𝔥 (bsum s T) → T ∈ D.sp p) →
    (∀ p ∈ S, ∀ q ∈ S, Par (D.θ p) (D.θ q) → p = q) → C * (N : ℝ) ^ ε < S.card → ∃ p ∈ S, D.Jump V p

def SL : Prop := ∀ g r (𝔮 𝔟 : Lie (g + r)) (𝔲 : Sub r) T, Adm 𝔮 T → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → un g 𝔲 ≤ 𝔟 →
  ∃ 𝔮' 𝔲₁, 𝔲 ≤ 𝔲₁ ∧ Slice 𝔮 𝔟 𝔮' 𝔲₁ ∧ ((∀ A ∈ 𝔮, ∀ B ∈ 𝔮, IsNilpotent A → IsNilpotent B → pur A = 0 →
    pur B = 0 → A * B - B * A ∈ un g 𝔲) → 𝔲₁ = 𝔲)
def WZ : Prop := Ev fun g r M 𝔲 D => ∀ (𝔮 : Lie (g + r)) (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)) (z : ℕ),
  un g 𝔲 ≤ 𝔮 → 0 < z → (∀ m, Adm 𝔮 (p m) ∧ D.td (p m) = z) → ∃ 𝔟 q, un g 𝔲 ≤ 𝔟 ∧ 𝔟 ≤ 𝔮 ∧
    Adm (𝔮 ⊓ 𝔟.normalizer) q ∧ D.Lim F.Qb 𝒰 p q ∧ Module.finrank ℚ 𝔲 < md 𝔟 q ∧
    ∀ 𝔮' 𝔲₁ (D₁ : Mod g r M 𝔲₁), Slice (𝔮 ⊓ 𝔟.normalizer) 𝔟 𝔮' 𝔲₁ → ∃ (a a' : ℕ → Pt (g + r)), ∃ q' ∈ ws 𝔟 q,
      Adm 𝔮' q' ∧ D₁.Lim F.Qb 𝒰 a' q' ∧ ∀ᶠ m in (𝒰 : Filter ℕ), D.loc F.Qb (a m) = D.loc F.Qb (p m) ∧
        a' m ∈ ws 𝔟 (a m) ∧ Nor 𝔟 (a m) ∧ Adm 𝔮' (a' m) ∧ D₁.td (a' m) = 0 ∧
        md 𝔟 q + D₁.td q' + z ≤ md (𝔟 ⊓ mtu 𝔲 (a m)) (a m) + D.td q
def CORE (cls : Cls) : Prop := Ev fun g r M 𝔲 D => ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)) q,
  (∀ m, p m ∈ mixed g r) → D.Lim F.Qb 𝒰 p q → cls g r M 𝔲 (D.loc F.Qb q) →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.dfc (D.loc F.Qb q) ≤ D.dfc (D.loc F.Qb (p m))
def ZPth (cls : Cls) : Prop := Ev fun g r M 𝔲 D => ∀ V, F.Subvariety (mixed g r) D.fm V → cls g r M 𝔲 V →
  {W | F.Optimal (mixed g r) D.fm D.Spc V W}.Finite

def ArithmeticDef1 (cls : Cls) : Prop := Ev fun g r M 𝔲 D => ∀ (E : Subfield ℂ) V, FiniteDimensional ℚ E →
  ex (1 / (2 * M ^ 2)) ∈ E → F.Closed (mixed g r) (F.formsOver D.θ E) V → cls g r M 𝔲 V → ∃ c k : ℕ,
    ∀ d, ∀ p ∈ V, F.DegLe E d (D.θ p) → ¬ D.Jump V p → D.Cx (D.sp p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : Pt (g + r)) (𝔫 : Lie (g + r)), (∀ y ∈ E, σ y = y) ∧ F.Conj (mixed g r) D.θ σ p p' ∧
        Nor 𝔫 p' ∧ un g 𝔲 ≤ 𝔫 ∧ ws 𝔫 p' ⊆ ws (mtu 𝔲 p') p' ∧ Module.finrank ℚ 𝔲 < md 𝔫 p' ∧ Sz 𝔫 c
def FRAME : Prop := (ArithmeticDef1 Kuga → ZilberPinkUniv) ∧ (ArithmeticDef1 All → ZilberPinkMixed ∧ ZilberPinkUniv)

theorem closed_eq {A : Type} : @HypothesesPart1.Closed A = @F.Closed A := rfl
theorem optFinite_eq {A : Type} : @HypothesesPart1.OptFinite A = @F.OptFinite A := rfl
theorem atypFinite_eq {A : Type} : @HypothesesPart1.AtypFinite A = @F.AtypFinite A := rfl
end HypothesesPart1
