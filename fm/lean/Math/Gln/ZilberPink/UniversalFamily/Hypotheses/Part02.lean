import Gln.ZilberPink.UniversalFamily.Words
import Gln.ZilberPink.Siegel.SizeStatements

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Vr (g r : ℕ) (R : Type) := Matrix (SymplecticIndex g) (Fin r) R
abbrev Sq (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def e3 (g r : ℕ) : SymplecticIndex g ⊕ (Fin r ⊕ Fin r) ≃ SymplecticIndex (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def blk (a : Mat g R) (v : Vr g r R) (v' : Matrix (Fin r) (SymplecticIndex g) R) (S c d : Sq r R) : Mat (g + r) R :=
  reindex (e3 g r) (e3 g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def el (c : R) (a : Mat g R) (v : Vr g r R) (S : Sq r R) : Mat (g + r) R :=
  blk a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def bk (p q : Vr g r R) : Sq r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def grp (γ : Mat g R) (b : Vr g r R) (c : Sq r R) : Mat (g + r) R :=
  blk γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
def sK (K : Type) [Field K] {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))
end
def rc {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def qr {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def pt (τ : Pt g) (v : Vr g r ℝ) (s : Pt r) : Pt (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (omL τ * rc v) (omL τ * rc v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((rc v.toRows₂)ᵀ * (omL τ * rc v) + (omL τ * rc v)ᵀ * rc v.toRows₂)))
def zz (T : Pt (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def vv (T : Pt (g + r)) : Vr g r ℝ :=
  fromRows ((zz T).map re - (tau T).map re * (((tau T).map im)⁻¹ * (zz T).map im))
    (-(((tau T).map im)⁻¹ * (zz T).map im))
def ss (T : Pt (g + r)) : Pt r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((rc (vv T).toRows₂)ᵀ * zz T + (zz T)ᵀ * rc (vv T).toRows₂)
def PQ (α : Mat (g + r) ℚ) : Prop := α ∈ symplecticGroup (Fin (g + r)) ℚ ∧ ∀ j, α *ᵥ low ℚ g j = low ℚ g j
def p0 (𝔩 : Lie (g + r)) : Lie g := LieSubalgebra.lieSpan ℚ _ {a | el 0 a (0 : Vr g r ℚ) 0 ∈ 𝔩}
def p1 (𝔩 : Lie (g + r)) : Submodule ℚ (Vr g r ℚ) := Submodule.span ℚ {v | el 0 0 v 0 ∈ 𝔩}
def p2 (𝔩 : Lie (g + r)) : Sub r := Submodule.span ℚ {S | el 0 0 (0 : Vr g r ℚ) S ∈ 𝔩}
def ww (g r : ℕ) : Mat (g + r) ℚ := el 1 0 (0 : Vr g r ℚ) 0
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (Vr g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = el c a v S}
def Tri (𝔥 : Lie g) (B : Submodule ℚ (Vr g r ℚ)) (L : Sub r) : Prop := InSymplecticLieAlgebra₂ 𝔥 ∧ (∀ S ∈ L, S.IsSymm) ∧
  (∀ a ∈ 𝔥, ∀ v ∈ B, a * v ∈ B) ∧ ∀ v ∈ B, ∀ v' ∈ B, bk v v' ∈ L
def evs {G : ℕ} (𝔩 : Lie G) (T : Pt G) : Submodule ℂ (Pt G) :=
  Submodule.span ℂ ((fun A => omL T * toC A * omR T) '' (𝔩 : Set (Mat G ℚ)))
def MRed (c : ℝ) (T : Pt (g + r)) : Prop :=
  T ∈ mixed g r ∧ Reduced c (tau T) ∧ (∀ i j, |vv T i j| ≤ 1) ∧ ∀ i j, |(ss T i j).re| ≤ 1
def Spn {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
structure MChart (𝔩 : Lie (g + r)) (T : Pt (g + r)) (D : Set (Fin (md 𝔩 T) → ℂ))
    (Φ : (Fin (md 𝔩 T) → ℂ) → Pt (g + r)) (Ξ : Fin (md 𝔩 T) → Pt (g + r)) : Prop where
  op : IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = ws 𝔩 T
  an : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D
  ind : LinearIndependent ℂ Ξ
  rat : ∀ w ∈ D, ∃ k : Pt (g + r), k.det ≠ 0 ∧ omR (Φ w) * k = frm T * fromRows 1 (∑ i, w i • Ξ i)
  tan : ∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
    ∀ Δ : Pt (g + r), Δ ∈ evs 𝔩 (Φ w) ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) w y)
  sub : ∀ 𝔨, Nor 𝔨 T → ∃ U : Submodule ℂ (Fin (md 𝔩 T) → ℂ), Module.finrank ℂ U = md (𝔩 ⊓ 𝔨) T ∧
    (∀ w ∈ D, Φ w ∈ ws 𝔨 T ↔ w ∈ U) ∧ ∀ y, Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ evs 𝔨 T ↔ y ∈ U
def msum {g₁ r₁ : ℕ} {R : Type} [Zero R] (A : Mat (g₁ + r₁) R) (B : Mat (g + r) R) : Mat ((g₁ + g) + (r₁ + r)) R :=
  let e := (Equiv.sumSumSumComm _ _ _ _).trans ((shuffle g₁ r₁ g r).sumCongr (shuffle g₁ r₁ g r))
  reindex e e (fromBlocks A 0 0 B)
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : Pt (g + r)) : Pt (g + r') :=
  pt (tau T) (vv T * qr D) ((rc (qr D))ᵀ * ss T * rc (qr D))
def pl {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, el c a v S ∈ 𝔩 ∧ A = el c a (v * D) (Dᵀ * S * D)}

def ML1 : Prop := ∀ g r, (∀ (R : Type) [Field R] (c c' t : R) (a a' : Mat g R) (v v' : Vr g r R) (S S' : Sq r R),
    el c a v S + t • el c' a' v' S' = el (c + t * c') (a + t • a') (v + t • v') (S + t • S') ∧
    (el c a v S = el c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S') ∧ pur (el c a v S) = a ∧
    (bk v v').IsSymm ∧ (IsSymplecticLie a → IsSymplecticLie a' → el c a v S * el c' a' v' S' - el c' a' v' S' * el c a v S =
      el 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bk v v' + (2 * c') • S - (2 * c) • S'))) ∧
  (∀ (R : Type) [Field R] (A : Mat (g + r) R) (c : R), (IsSymplecticLie A ∧ ∀ j, A *ᵥ low R g j = -c • low R g j) ↔
    ∃ a v S, IsSymplecticLie a ∧ S.IsSymm ∧ A = el c a v S) ∧
  (∀ 𝔲 : Sub r, ∀ A, A ∈ un g 𝔲 ↔ ∃ S ∈ 𝔲, A = el 0 0 0 S) ∧
  ∀ ε 𝔥 (B : Submodule ℚ (Vr g r ℚ)) L, Tri 𝔥 B L → (∀ A, A ∈ mk ε 𝔥 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = el c a v S) ∧
    p0 (mk ε 𝔥 B L) = 𝔥 ∧ p1 (mk ε 𝔥 B L) = B ∧ p2 (mk ε 𝔥 B L) = L
def ML2 : Prop := ∀ g r, (∀ (R : Type) [Field R] [CharZero R],
    (∀ α : Mat (g + r) R, (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = grp γ b c) ∧ grp 1 (0 : Vr g r R) 0 = 1 ∧
    ∀ γ ∈ symplecticGroup (Fin g) R, ∀ (b : Vr g r R) c, pur (grp γ b c) = γ ∧
      (∀ γ' b' c', grp γ b c * grp γ' b' c' = grp (γ * γ') (b + γ * b') (c + c' + (2 : R)⁻¹ • bk b (γ * b'))) ∧
      ∀ t a v S, IsSymplecticLie a → grp γ b c * el t a v S = el t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
        (S + bk b (γ * v) - (2 : R)⁻¹ • bk b (γ * a * γ⁻¹ * b) + (2 * t) • c) * grp γ b c) ∧
  (∃ P : Subgroup (Sp (g + r)), ∀ γ, γ ∈ P ↔ InP γ) ∧
  (∀ γ : Sp (g + r), InP γ → PQ (toQ γ.1) ∧ ∃ (γ₀ : Sp g) (b : Vr g r ℤ) (c : Sq r ℤ), γ₀.1 = pur γ.1 ∧
    toQ γ.1 = grp (toQ γ₀.1) (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)) ∧
  ∀ (γ₀ : Sp g) (b : Vr g r ℤ) (x : Sq r ℝ), x.IsSymm → ∃ γ : Sp (g + r), InP γ ∧ ∃ c : Sq r ℚ,
    toQ γ.1 = grp (toQ γ₀.1) (b.map Int.cast) c ∧ ∀ i j, |x i j + c i j| ≤ 1 / 2
def ML3 : Prop := ∀ g r, (∀ T ∈ mixed g r, pt (tau T) (vv T) (ss T) = T ∧ (ss T).IsSymm ∧
    (T ∈ siegel (g + r) ↔ ((ss T).map im).PosDef) ∧ ∀ S, T + corner g S = pt (tau T) (vv T) (ss T + S)) ∧
  (∀ τ ∈ siegel g, ∀ (v : Vr g r ℝ) s, s.IsSymm → pt τ v s ∈ mixed g r ∧ tau (pt τ v s) = τ ∧ vv (pt τ v s) = v ∧
    ss (pt τ v s) = s ∧ ∀ γ ∈ symplecticGroup (Fin g) ℚ, ∀ b c, c.IsSymm → rationalSiegelAction (grp γ b c) (pt τ v s) =
      pt (rationalSiegelAction γ τ) (toR γ * v + qr b) (s + rc (qr c + (2 : ℝ)⁻¹ • bk (qr b) (toR γ * v)))) ∧
  (∀ γ : Sp (g + r), InP γ → ∀ T, (den γ.1 T).det = (den (pur γ.1) (tau T)).det) ∧
  ContinuousOn vv (mixed g r) ∧ ContinuousOn ss (mixed g r) ∧
  (Continuous fun p : Pt g × Vr g r ℝ × Pt r => pt p.1 p.2.1 p.2.2) ∧
  ∀ c, (∀ τ ∈ siegel g, ∃ γ : Sp g, Reduced c (act γ.1 τ)) → ∀ T ∈ mixed g r, ∃ γ, InP γ ∧ MRed c (act γ.1 T)
def ML4 : Prop := ∀ g r, ∀ T ∈ mixed g r, (frm T).det ≠ 0 ∧ (∀ A, IsGrading T A ↔ A = gr T) ∧
  gr T = el I (rc (cx (tau T))) (I • rc (vv T) - rc (cx (tau T) * vv T))
    ((2 * I) • ss T - (2 : ℂ)⁻¹ • rc (bk (vv T) (cx (tau T) * vv T))) ∧
  ∀ α, PQ α → rationalSiegelAction α T ∈ mixed g r ∧ gr (rationalSiegelAction α T) = toC α * gr T * (toC α)⁻¹ ∧
    ∀ β, PQ β → rationalSiegelAction (β * α) T = rationalSiegelAction β (rationalSiegelAction α T)
def ML5 : Prop := ∀ g r, (∀ 𝒮 : Set (Lie (g + r)), cs (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, cs 𝔥) ∧
  (∃ 𝔭 : Lie (g + r), (∀ A, A ∈ 𝔭 ↔ IsPar A) ∧ ∀ T ∈ mixed g r, Adm 𝔭 T ∧ ws 𝔭 T = mixed g r ∧
    md 𝔭 T = (g + r) * (g + r + 1) / 2) ∧
  ∀ T ∈ mixed g r, Adm (mt T) T ∧ (∀ 𝔥, gr T ∈ cs 𝔥 → mt T ≤ 𝔥) ∧ (∀ 𝔥, Adm 𝔥 T → Nor 𝔥 T ∧ ws 𝔥 T = mDomain 𝔥) ∧
    (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsPar A) → (Nor 𝔩 T ↔ mt T ≤ 𝔩.normalizer)) ∧
    (∀ 𝔥, T ∈ mDomain 𝔥 → ∃ 𝔥', Adm 𝔥' T ∧ mDomain 𝔥' = mDomain 𝔥) ∧
    ∀ 𝔲 : Sub r, (∀ S ∈ 𝔲, S.IsSymm) → Adm (mtu 𝔲 T) T ∧ Nor (un g 𝔲) T ∧ md (un g 𝔲) T = Module.finrank ℚ 𝔲 ∧
      ws (un g 𝔲) T = {T' | ∃ S ∈ sK ℂ 𝔲, T' = T + corner g S}
def ML6 : Prop := ∀ g r (α : Mat (g + r) ℚ), PQ α → PQ α⁻¹ ∧ (∀ 𝔲 : Sub r, IsConjugateLieAlgebra α (un g 𝔲) (un g 𝔲)) ∧
  (∀ 𝔲, ∀ T ∈ mixed g r, IsConjugateLieAlgebra α (mtu 𝔲 T) (mtu 𝔲 (rationalSiegelAction α T))) ∧ ∀ 𝔩 𝔩', IsConjugateLieAlgebra α 𝔩 𝔩' →
    (∀ γ : Sp (g + r), α = toQ γ.1 → ∀ N, Sz 𝔩 N → Sz 𝔩' N) ∧ (∀ A, A ∈ core 𝔩 → (∀ B ∈ 𝔩, IsPar B) → α * A * α⁻¹ ∈ core 𝔩') ∧
    ∀ T ∈ mixed g r, (Nor 𝔩 T → Nor 𝔩' (rationalSiegelAction α T)) ∧ (Adm 𝔩 T → Adm 𝔩' (rationalSiegelAction α T)) ∧
      rationalSiegelAction α '' ws 𝔩 T = ws 𝔩' (rationalSiegelAction α T) ∧ md 𝔩' (rationalSiegelAction α T) = md 𝔩 T
def ML7 : Prop := ∀ g r, ∀ T ∈ mixed g r, (∃ v₀ s₀, s₀.IsSymm ∧ ww g r ∈ mt (rationalSiegelAction (grp 1 v₀ s₀) T)) ∧
  (∀ 𝔥 B L, Tri 𝔥 B L → (Adm (mk true 𝔥 B L) T ↔ SiegelZilberPink.Adm 𝔥 (tau T) ∧ vv T ∈ sK ℝ B ∧ ss T ∈ sK ℂ L) ∧
    (Nor (mk false 𝔥 B L) T ↔ SiegelZilberPink.Nor 𝔥 (tau T) ∧ (∀ b ∈ B, cx (tau T) * qr b ∈ sK ℝ B ∧ bk (vv T) (qr b) ∈ sK ℝ L) ∧
      ∀ a ∈ 𝔥, toR a * vv T ∈ sK ℝ B)) ∧
  (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsPar A) → ww g r ∈ 𝔩.normalizer → Tri (p0 𝔩) (p1 𝔩) (p2 𝔩) ∧
    mk false (p0 𝔩) (p1 𝔩) (p2 𝔩) ≤ 𝔩 ∧ (ww g r ∈ 𝔩 → 𝔩 = mk true (p0 𝔩) (p1 𝔩) (p2 𝔩)) ∧
    (Nor 𝔩 T → Nor (mk false (p0 𝔩) (p1 𝔩) (p2 𝔩)) T ∧
      ws 𝔩 T = {T' ∈ mixed g r | tau T' ∈ SiegelZilberPink.ws (p0 𝔩) (tau T) ∧ vv T' - vv T ∈ sK ℝ (p1 𝔩) ∧
        ss T' - ss T ∈ sK ℂ (p2 𝔩)} ∧
      2 * md 𝔩 T = 2 * SiegelZilberPink.md (p0 𝔩) (tau T) + Module.finrank ℚ (p1 𝔩) + 2 * Module.finrank ℚ (p2 𝔩))) ∧
  (ww g r ∈ mt T → p0 (mt T) = SiegelZilberPink.mt (tau T))
def ML8 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, Nor 𝔩 T → ∃ D Φ Ξ, MChart 𝔩 T D Φ Ξ
def ML9 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, Nor 𝔩 T → T ∈ ws 𝔩 T ∧
  (∀ T' ∈ ws 𝔩 T, Nor 𝔩 T' ∧ ws 𝔩 T' = ws 𝔩 T ∧ md 𝔩 T' = md 𝔩 T) ∧
  (∀ T' ∈ mixed g r, T' ∈ closure (ws 𝔩 T) → T' ∈ ws 𝔩 T) ∧
  (∀ 𝔨, Nor 𝔨 T → Nor (𝔩 ⊓ 𝔨) T ∧ ws (𝔩 ⊓ 𝔨) T = ws 𝔩 T ∩ ws 𝔨 T ∧ evs (𝔩 ⊓ 𝔨) T = evs 𝔩 T ⊓ evs 𝔨 T ∧
    (ws 𝔩 T ⊆ ws 𝔨 T ↔ md 𝔩 T ≤ md (𝔩 ⊓ 𝔨) T) ∧ (𝔨 ≤ 𝔩.normalizer → Nor (𝔩 ⊔ 𝔨) T ∧
      md (𝔩 ⊔ 𝔨) T + md (𝔩 ⊓ 𝔨) T = md 𝔩 T + md 𝔨 T)) ∧
  (∀ S : Sq r ℚ, corner g (rc (qr S)) ∈ evs 𝔩 T → el 0 0 0 S ∈ 𝔩)
def HypothesesDef7 : Prop := ∀ g r (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (β : (κ → ℂ) → Pt (g + r))
  (𝒳 : Set (Set (Pt (g + r)))), IsOpen D → IsConnected D → (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D) →
    𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, Nor 𝔩 T ∧ X = ws 𝔩 T) → β '' D ⊆ mixed g r →
    (∃ w ∈ D, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ X ∈ 𝒳, β '' D ⊆ X
def HypothesesDef8 : Prop := ∀ g₁ r₁ g r, (∀ (s : Pt (g₁ + r₁)) (T : Pt (g + r)),
    (bsum s T ∈ mixed _ _ ↔ s ∈ mixed g₁ r₁ ∧ T ∈ mixed g r) ∧ (∀ c, MRed c s → MRed c T → MRed c (bsum s T)) ∧
    (bsum s T ∈ mixed _ _ → gr (bsum s T) = msum (gr s) (gr T))) ∧
  (∀ (γ₁ : Sp (g₁ + r₁)) (γ : Sp (g + r)), InP γ₁ → InP γ → ∃ δ, InP δ ∧ δ.1 = msum γ₁.1 γ.1 ∧
    ∀ s ∈ mixed g₁ r₁, ∀ T ∈ mixed g r, act δ.1 (bsum s T) = bsum (act γ₁.1 s) (act γ.1 T)) ∧
  (∀ 𝔥 (s : Pt (g₁ + r₁)) (T : Pt (g + r)), Adm 𝔥 (bsum s T) → ∃ 𝔨, Nor 𝔨 T ∧
    ws 𝔨 T = {T' | Adm 𝔥 (bsum s T')} ∧ ∀ Δ, Δ ∈ evs 𝔨 T ↔ bsum 0 Δ ∈ evs 𝔥 (bsum s T)) ∧
  ∀ 𝔮 𝔟 𝔮' : Lie (g + r), (∀ A ∈ 𝔮, IsPar A) → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → 𝔮' ≤ 𝔮 → ∃ 𝔥 : Lie ((g + g) + (r + r)),
    ∀ X, Adm 𝔥 X ↔ ∃ T T', X = bsum T T' ∧ Adm 𝔮 T ∧ Adm 𝔮' T' ∧ T' ∈ ws 𝔟 T
def HypothesesDef10 : Prop := ∀ g r r' (D : Matrix (Fin r) (Fin r') ℚ), (∀ T ∈ mixed g r, pull D T ∈ mixed g r' ∧
    mt (pull D T) = pl D (mt T) ∧ zz (pull D T) = zz T * rc (qr D) ∧
    (pull D T).submatrix (Fin.natAdd g) (Fin.natAdd g) =
      (rc (qr D))ᵀ * T.submatrix (Fin.natAdd g) (Fin.natAdd g) * rc (qr D) ∧
    ∀ 𝔩, Nor 𝔩 T → Nor (pl D 𝔩) (pull D T) ∧ pull D '' ws 𝔩 T = ws (pl D 𝔩) (pull D T) ∧
      ∀ 𝔢 : Sub r, un g 𝔢 ≤ 𝔩 → (∀ S ∈ 𝔢, Dᵀ * S * D = 0) →
        md (pl D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ md 𝔩 T) ∧
  ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsPar A) → ∀ A, A ∈ pl D 𝔩 ↔ ∃ c a v S, el c a v S ∈ 𝔩 ∧ A = el c a (v * D) (Dᵀ * S * D)

def CRA : Prop := ∀ (κ : Type) [Fintype κ], ∃ e : ℕ, ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def MS : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔩 : Lie (g + r)) T N, MRed c T → Nor 𝔩 T → Sz 𝔩 N →
  ∃ (q : ℕ) (v₀ : Vr g r ℤ) (s₀ : Sq r ℤ) (𝔩' : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    IsConjugateLieAlgebra (grp 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) 𝔩' 𝔩 ∧ ww g r ∈ 𝔩'.normalizer ∧
    (Adm 𝔩 T → ww g r ∈ 𝔩') ∧ Spn (p0 𝔩').toSubmodule ((N + 2) ^ e) ∧ Spn (p1 𝔩') ((N + 2) ^ e) ∧
    Spn (p2 𝔩') ((N + 2) ^ e)
def MF : Prop := ∀ g r, (∀ 𝔩 : Lie (g + r), ∃ N, Sz 𝔩 N) ∧
  (∀ (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧ ∀ 𝔩 T, MRed c T → Sz 𝔩 N →
    (Adm 𝔩 T → 𝔩 ∈ 𝒩) ∧ (Nor 𝔩 T → ∃ 𝔩' ∈ 𝒩, 𝔩' ≤ 𝔩 ∧ Nor 𝔩' T ∧ ws 𝔩' T = ws 𝔩 T ∧ ∀ 𝔲, un g 𝔲 ≤ 𝔩 → un g 𝔲 ≤ 𝔩')) ∧
  ∀ (Γ : Subgroup (Sp (g + r))) 𝔥 T, (∀ γ ∈ Γ, InP γ) → Adm 𝔥 T →
    ∀ T' ∈ mixed g r, T' ∈ closure (orb Γ (ws 𝔥 T)) → T' ∈ orb Γ (ws 𝔥 T)
def T0 : Prop := ∀ g (𝔫 : Lie g), ∃ t ∈ 𝔫, ∀ τ, SiegelZilberPink.Nor 𝔫 τ → ∃ τ' ∈ SiegelZilberPink.ws 𝔫 τ, cx τ' * toR t = toR t * cx τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → cx τ' * toR A = toR A * cx τ'
def MIN : Prop := ∀ g r (𝔮 𝔟 𝔮' : Lie (g + r)) (𝔲 𝔲₁ : Sub r) a a', Slice 𝔮 𝔟 𝔮' 𝔲₁ → un g 𝔲 ≤ 𝔟 → Adm 𝔮 a →
  a' ∈ ws 𝔟 a → Adm 𝔮' a' →
    md (mtu 𝔲₁ a') a' + md (𝔟 ⊓ mtu 𝔲 a) a = md (mtu 𝔲 a) a + Module.finrank ℚ 𝔲₁ ∧
    md 𝔮' a' + md 𝔟 a = md 𝔮 a + Module.finrank ℚ 𝔲₁ ∧ ws 𝔟 a ∩ ws 𝔮' a' = ws (un g 𝔲₁) a'
end HypothesesPart1
