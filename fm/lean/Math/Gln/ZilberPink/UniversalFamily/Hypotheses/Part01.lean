import Gln.ZilberPink.UniversalFamily.Hypotheses.Part02
import Gln.ZilberPink.Siegel.ModularFormStatements

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev Ox (r : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2}
def thR (τ : Pt g) (y : SymplecticIndex g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def lt (τ : Pt g) (x y : SymplecticIndex g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * thR τ (x + y)
def fib (M : ℕ) (τ : Pt g) (y : SymplecticIndex g → ℝ) (c : LevelCharacteristic g M) : ℂ := lt τ (fun i => ((c i : ℕ) : ℝ) / M) y
def fld {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
def AlgO {κ κ' : Type} (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ) : Prop := ∀ c₀ c, IsAlgebraic (fld K x) (y c / y c₀)
def rk {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ :=
  sSup {n | ∃ (c₀ : κ) (j : Fin n → κ), AlgebraicIndependent K fun i => x (j i) / x c₀}
def Off {M : ℕ} (𝒯 : Finset (Finset (LevelCharacteristic g M))) (x : Kx g r M → ℂ) : Prop :=
  (∃ T ∈ 𝒯, ∏ c ∈ T, x (none, c) ≠ 0) ∧ ∀ o, ∃ c, x (o, c) ≠ 0
def LowAt (g M : ℕ) (c : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : Pt g, Reduced c τ → ∀ y,
  Real.exp (-(C * (1 + trIm τ))) ≤ ‖fib M τ y‖ ∧ ‖fib M τ y‖ ≤ C
structure Good (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (LevelCharacteristic g M))) : Prop where
  lvl : Lvl g M 𝒯
  red : 0 < c ∧ ∀ τ ∈ siegel g, ∃ γ : Sp g, Reduced c (act γ.1 τ)
  base : Base g M c 𝒯
  low : LowAt g M c
  gal : GaloisMarkingExistsAtLevel g M
structure MBase (g r M : ℕ) (𝒯 : Finset (Finset (LevelCharacteristic g M))) : Prop where
  off : ∀ T ∈ mixed g r, Off 𝒯 (co M T)
  mono : ∃ e : ℕ, 0 < e ∧ ∀ γ : Sp (g + r), InP γ → ∃ (π : Ox r → LevelCharacteristic g M ≃ LevelCharacteristic g M) (ζ : Kx g r M → ℂ),
    (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧ ∀ T ∈ mixed g r, ∃ s : ℂ,
      s ^ (2 * e) = (den γ.1 T).det ^ e ∧ ∀ k, co M (act γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k
  mem : ∀ γ, γ ∈ stb g r M ↔ InP γ ∧ ∀ T ∈ mixed g r, Par (co M T) (co M (act γ.1 T))
  fin : ∃ G : Finset (Sp (g + r)), ∀ γ, InP γ → (∀ δ ∈ stb g r M, γ * δ * γ⁻¹ ∈ stb g r M) ∧
    ∃ γ' ∈ G, InP γ' ∧ γ'⁻¹ * γ ∈ stb g r M
  cong : ∀ γ ∈ stb g r M, (Cong (2 * M) (pur γ.1) 1 ∨ r = 0 ∧ Cong (2 * M) (pur γ.1) (-1)) ∧
    ∀ i j, (M : ℤ) ∣ γ.1 (e3 g r (.inl i)) (.inr (Fin.natAdd g j))
  sep : ∀ T ∈ mixed g r, ∀ T' ∈ mixed g r, Par (co M T) (co M T') → ∃ γ ∈ stb g r M, T' = act γ.1 T
  imm : ∀ T ∈ mixed g r, ∀ (Δ : Pt (g + r)) (s : ℂ), Δ.IsSymm →
    (∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) → Δ = 0
  grow : ∃ C : ℝ, ∀ T ∈ mixed g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ∀ i j, |(ss T i j).im| ≤ C * Real.log X
  proper : ∀ K : Set (Kx g r M → ℂ), IsCompact K → (∀ x ∈ K, Off 𝒯 x) → ∃ K' ⊆ mixed g r, IsCompact K' ∧
    ∀ T ∈ mixed g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ orb (stb g r M) K'
structure Sec (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → Kx g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → Kx g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, Like (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def Sec.O {M : ℕ} {𝔲 : Sub r} (Z : Sec g r M 𝔲) : Set (Pt (g + r)) :=
  {T ∈ mixed g r | ∀ i, mon Z.β (co M T) i ≠ 0 ∧ mon Z.β' (co M T) i ≠ 0}
def Sec.Z {M : ℕ} {𝔲 : Sub r} (Z : Sec g r M 𝔲) : Set (Pt (g + r)) :=
  {T ∈ mixed g r | mon Z.β (co M T) = mon Z.β' (co M T)}

def FIB : Prop := ∀ g M, 0 < M → 2 ∣ M → ∀ τ ∈ siegel g, (∀ y, fib M τ y ≠ 0) ∧
  (∀ y y', Par (fib M τ y) (fib M τ y') → ∃ l : SymplecticIndex g → ℤ, y' = y + fun i => (M : ℝ) * l i) ∧
  (∀ (y η : SymplecticIndex g → ℝ) (s : ℂ), (∀ c, HasDerivAt (fun t : ℝ => fib M τ (y + t • η) c) (s * fib M τ y c) 0) → η = 0) ∧
  ∀ x : LevelCharacteristic g M → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (LevelCharacteristic g M) ℂ), P.IsHomogeneous k →
    (∀ y, eval (fib M τ y) P = 0) → eval x P = 0) → ∃ y, Par (fib M τ y) x
def B1 : Prop := ∀ g r, (∀ T ∈ mixed g r, (∀ (x : SymplecticIndex g → ℚ) (b m : Fin r → ℚ),
    sys T (Sum.elim x (Sum.elim b (-m)) ∘ (e3 g r).symm) = lt (tau T) (fun i => x i) (vv T *ᵥ fun j => m j) *
      ex ((fun j => (m j : ℂ)) ⬝ᵥ (ss T *ᵥ (fun j => (m j : ℂ)) + fun j => (b j : ℂ)) / 2)) ∧
    (∀ y b c, c.IsSymm → sys (rationalSiegelAction (grp 1 b c) T) (grp 1 b c *ᵥ y) = sys T y) ∧
    (∀ y, AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => sys (Matrix.of T') y) T) ∧
    ∀ M k, co M T k = fib M (tau T) (vv T *ᵥ fun j => vec k.1 j) k.2 *
      ex ((fun j => (vec k.1 j : ℂ)) ⬝ᵥ ss T *ᵥ (fun j => (vec k.1 j : ℂ)) / 2) ∧ co M T (none, k.2) = thetaNull₂ M (tau T) k.2) ∧
  ∀ g₁ r₁ M, ∃ (π₁ : Kx (g₁ + g) (r₁ + r) M → Kx g₁ r₁ M) (π₂ : Kx (g₁ + g) (r₁ + r) M → Kx g r M),
    (∀ s ∈ mixed g₁ r₁, ∀ T ∈ mixed g r, ∀ k, co M (bsum s T) k = co M s (π₁ k) * co M T (π₂ k)) ∧
    ∀ k₁ k₂, k₁.1 = none ∨ k₂.1 = none → ∃ k, π₁ k = k₁ ∧ π₂ k = k₂
def LOW : Prop := ∀ g (c : ℝ), 0 < c → Lev fun M => LowAt g M c
def GOOD : Prop := ∀ g, Lev fun M => ∃ c 𝒯, Good g M c 𝒯
def LAW : Prop := ∀ g (γ : Sp g), ∃ e : SymplecticIndex g → ℤ, (Cong 2 γ.1 1 → e = 0) ∧ ∀ τ ∈ siegel g, ∃ s : ℂ, s ≠ 0 ∧
  ∀ y, thR (act γ.1 τ) (toR (toQ γ.1) *ᵥ y) = s * lt τ (fun i => (e i : ℝ) / 2) y
def MB : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → MBase g r M 𝒯

def GaloisHypothesesDef3 : Prop := ∀ g r σ (T T' T'' : Pt (g + r)) u u'' α, PQ α → MMark σ T T' u → MMark σ (rationalSiegelAction α T) T'' u'' →
  ∃ β, PQ β ∧ Link u u'' α β ∧ T'' = rationalSiegelAction β T'
def GaloisHypothesesDef4 : Prop := ∀ g r, (∀ σ (T T' : Pt (g + r)) u, MMark σ T T' u →
    (∃ u', MMark σ.symm T' T u' ∧ ∀ N, 0 < N → Cong N (u' N * u N) 1) ∧
    (∀ σ' T'' u', MMark σ' T' T'' u' → MMark (σ.trans σ') T T'' fun N => u' N * u N) ∧
    (∀ g₁ r₁ (s s' : Pt (g₁ + r₁)) u₁, MMark σ s s' u₁ → MMark σ (bsum s T) (bsum s' T') fun N => msum (u₁ N) (u N)) ∧
    ∀ r' (D : Matrix (Fin r) (Fin r') ℤ), ∃ u', MMark σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, pur (u' N) = pur (u N) ∧ (u' N).submatrix (e3 g r' ∘ .inl) (e3 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (e3 g r ∘ .inl) (e3 g r ∘ .inr ∘ .inr) * D) ∧
  ∀ γ : Sp (g + r), InP γ → Cong 4 (pur γ.1) 1 → ∀ T ∈ mixed g r, MMark (RingEquiv.refl ℂ) T (act γ.1 T) fun _ => γ.1
def GC : Prop := ∀ g r M, 0 < M → GaloisMarkingExistsAtLevel g M → ∀ σ : ℂ ≃+* ℂ, σ (zt M) = zt M → ∀ T ∈ mixed g r,
  ∃ T' u, MMark σ T T' u ∧ F.Conj (mixed g r) (co M) σ T T'

def GENP : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (𝓕 : Set ((κ → ℂ) → ℂ)), IsOpen D → IsConnected D →
  𝓕.Countable → (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f D) → ∃ w ∈ D, ∀ f ∈ 𝓕, f w = 0 → ∀ w' ∈ D, f w' = 0
def BaireHypothesesDef1 : Prop := ∀ (K : Subfield ℂ) (e f : ℕ) (𝒴 : Set (Set (Fin e → ℂ))), Countable K → 𝒴.Countable →
  (∀ Y ∈ 𝒴, ∃ f' ≤ f, ∃ (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ), AnalyticOnNhd ℂ φ D ∧ Y = φ '' D) →
  (∀ t, AlgebraicIndependent K t → t ∈ ⋃₀ 𝒴) → e ≤ f
def RK : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ), x ≠ 0 → y ≠ 0 →
  (∀ c₀, x c₀ ≠ 0 → ∀ n, n ≤ rk K x ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => x (j i) / x c₀) ∧
  rk K x + rk (fld K x) y = rk K y + rk (fld K y) x ∧ (AlgO K x y ↔ rk (fld K x) y = 0) ∧
  ∀ K', K ≤ K' → rk K' x ≤ rk K x ∧ ((∀ t ∈ K', IsAlgebraic K t) → rk K' x = rk K x)
def TD : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ T ∈ mixed g r,
  rk (fld F.Qb (thetaNull₂ M (tau T))) (co M T) + sd (tau T) ≤ md (mt T) T
def SPT : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, Adm 𝔥 T →
  T ∈ closure {T' ∈ ws 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.Qb}
def CL : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, Adm 𝔥 T →
  (∀ T' ∈ ws 𝔥 T, rk F.Qb (co M T') ≤ md 𝔥 T) ∧ (∃ T' ∈ ws 𝔥 T, rk F.Qb (co M T') = md 𝔥 T ∧
    ws 𝔥 T ⊆ F.loc (mixed g r) (co M) F.Qb T') ∧ F.DefOver (co M) F.Qb (ws 𝔥 T) ∧
  ∀ x, Off 𝒯 x → (∀ k (P : MvPolynomial (Kx g r M) ℂ), P.IsHomogeneous k →
    (∀ T' ∈ ws 𝔥 T, eval (co M T') P = 0) → eval x P = 0) → ∃ T' ∈ ws 𝔥 T, Par (co M T') x
def MOD : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → (∃ 𝒯', F.Model (mixed g r) (co M) 𝒯') ∧ F.DefOver (co M) F.Qb (mixed g r)
def SEC : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (𝔲 : Sub r) (D : Mod g r M 𝔲),
  (∃ 𝒮 : Set (Sec g r M 𝔲), 𝒮.Finite ∧ ∀ T ∈ mixed g r, ∃ Z ∈ 𝒮, T ∈ Z.O) ∧ ∀ Z : Sec g r M 𝔲, ∀ T ∈ Z.O,
    ws (un g 𝔲) T ⊆ Z.O ∧ (ws (un g 𝔲) T ∩ Z.Z).Countable ∧ (T ∈ Z.Z → AlgO ⊥ (D.θ T) (co M T)) ∧
    ∃ S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ, AnalyticAt ℂ S T ∧
      ∀ᶠ T' : Pt (g + r) in 𝓝[mixed g r] T, Matrix.of (S T') ∈ sK ℂ 𝔲 ∧ T' + corner g (Matrix.of (S T')) ∈ Z.Z
def QD : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (𝔲 : Sub r) (D : Mod g r M 𝔲), F.DefOver D.θ F.Qb (mixed g r) ∧
  (∀ (K : Subfield ℂ), F.formsOver D.θ K ⊆ F.formsOver (co M) K ∧ (∀ W, F.Closed (mixed g r) (F.formsOver D.θ K) W ↔
    F.Closed (mixed g r) (F.formsOver (co M) K) W ∧ ∀ T ∈ W, ws (un g 𝔲) T ⊆ W) ∧
    ∀ T ∈ mixed g r, rk K (D.θ T) ≤ rk K (co M T) ∧ rk K (co M T) ≤ rk K (D.θ T) + Module.finrank ℚ 𝔲 ∧
      (IsAlgClosed K → F.dim (mixed g r) D.fm (D.loc K T) = rk K (D.θ T)) ∧
      (ws (un g 𝔲) T ⊆ F.loc (mixed g r) (co M) K T → rk K (co M T) = rk K (D.θ T) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, InP γ → F.ZeroSetCorrespondence (mixed g r) D.fm fun T T' => T ∈ mixed g r ∧ T' = act γ.1 T
def PAIR : Prop := ∀ g, Lev fun M => ∀ r (𝔮 𝔟 𝔮' : Lie (g + r)) 𝔲₁ (a a' : Pt (g + r)), Slice 𝔮 𝔟 𝔮' 𝔲₁ → Adm 𝔮 a →
  a' ∈ ws 𝔟 a → Adm 𝔮' a' →
    (∀ 𝔲 (D : Mod g r M 𝔲) (D₁ : Mod g r M 𝔲₁), un g 𝔲 ≤ 𝔟 → AlgO F.Qb (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (Kx g r M × Kx g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.Qb) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ mixed g r, ∀ p' ∈ mixed g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ stb g r M, ∃ γ' ∈ stb g r M, Adm 𝔮 (act γ.1 p) ∧ Adm 𝔮' (act γ'.1 p') ∧ act γ'.1 p' ∈ ws 𝔟 (act γ.1 p)
end HypothesesPart1
