import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Defs
import Gln.ZilberPink.UniversalFamily.Hypotheses.Part03
import Gln.ZilberPink.UniversalFamily.ArithmeticHypotheses.Part01

set_option autoImplicit false
noncomputable section
namespace UniversalFamilyEffective
open SiegelZilberPink HypothesesPart1 Matrix Complex MvPolynomial
open SiegelEffective (Big E powerTower)
open HypothesesPart1.AR (Fld ht lrd Wt Mov rt Pts Nm NoArc Tor NBm IDm Sy tz)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def Lv (k g M : ℕ) : Prop := 0 < M ∧ (E k (g + 65536)).factorial ∣ M
structure GoodM (g M b : ℕ) : Prop where
  pure : SiegelEffective.LevelHypotheses g M b ∧ SiegelEffective.HeightBoundAt g M b
  good : HypothesesPart1.Good g M (1 / N.red g) (QuarterTransversals g M)
  low : ∀ τ : Pt g, Reduced (1 / N.red g) τ → ∀ y, Real.exp (-(b * (1 + trIm τ))) ≤ ‖fib M τ y‖ ∧ ‖fib M τ y‖ ≤ b
  rel : ∀ (f : Option (AxSchanuelOnArc.UpperTriangleIndex g) → LevelCharacteristic g M) (c : Fin (g + 2) → LevelCharacteristic g M), ∃ P : MvPolynomial (Option (AxSchanuelOnArc.UpperTriangleIndex g) ⊕ Fin (g + 2)) ℤ,
    P ≠ 0 ∧ ScaleAuxiliaryFunction.PS P b (2 ^ b) ∧ ∀ τ ∈ siegel g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
      aeval (Sum.elim (fun i => s * thetaNull₂ M τ (f i)) fun j => s' * tz M τ (c j) z) P = 0
def UniversalFamilyEffectiveDef5 : Prop := ∀ g M, Lv 6 g M → GoodM g M (E 95 M)
def Ft (g r M R : ℕ) : Prop := E 95 M ≤ R ∧ g + r ≤ R
def Fit {M : ℕ} {𝔲 : Sub r} (D : Mod g r M 𝔲) (R : ℕ) : Prop :=
  Ft g r M R ∧ D.n ≤ R ∧ (∀ i, (D.α i).degree ≤ R) ∧ Spn 𝔲 R
def EvN (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), Mod g r M 𝔲 → ℕ → Prop) : Prop :=
  ∀ g M, Lv k g M → ∀ r 𝔲 D R, Fit D R → P g r M 𝔲 D R

def Ar {ι : Type} [Fintype ι] (x : ι → ℂ) (d : ℕ) (t : ℝ) : Prop := ∃ (k : Fld) (_ : NumberField k) (y : ι → k),
  Module.finrank ℚ k ≤ d ∧ (∀ i, (y i : ℂ) = x i) ∧ ht y ≤ t
def Pres {μ κ : Type} (R : ℕ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) : Prop :=
  ∀ F ∈ 𝒢, ScaleAuxiliaryFunction.PS F R (2 ^ R) ∧ ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k
def Fib {A μ κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) (a : μ → ℂ) : Set A :=
  {p ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim a (θ p)) F = 0}
def DegF {A κ : Type} (θ : A → κ → ℂ) (w ω : ℕ) (W : Set A) : Prop := ∀ c : Fin (w + 2) → κ,
  ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ SiegelEffective.Form Set.univ ω P ∧ ∀ p ∈ W, eval (θ p ∘ c) P = 0

def Thru {σ : Type} (R : ℕ) (S : σ → ℂ) (q : Ideal (MvPolynomial σ ℂ)) : Prop := q.IsPrime ∧ (∀ P ∈ q, eval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, ScaleAuxiliaryFunction.PS f R (2 ^ R) → aeval S f = 0 → map (Int.castRingHom ℂ) f ∈ q
def GD : Prop := ∀ (α β : Type) [Fintype α] [Fintype β] (R : ℕ), Big R → Fintype.card α ≤ R → Fintype.card β ≤ R →
  ∀ (a : α → ℂ) (b : β → ℂ) q', Thru (E 2 R) a q' → ∃ q, Thru R (Sum.elim a b) q ∧ ∀ P, rename Sum.inl P ∈ q ↔ P ∈ q'
def ISO : Prop := ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (R : ℕ), Big R → Fintype.card α ≤ R →
  Fintype.card β ≤ R → Fintype.card γ ≤ R → ∀ (a : α → ℂ) (b : β → ℂ) (e : γ → β) d (H : ℝ), Ar a d H →
  (∀ q, Thru R (Sum.elim a b) q → (∀ i, X (.inl i) - C (a i) ∈ q) → ∀ j, X (.inr (e j)) - C (b (e j)) ∈ q) →
    Ar (Sum.elim a (b ∘ e)) (E 4 R * d) (E 4 R * (H + 1))
def EQM : Prop := ∀ g M, Lv 6 g M → ∀ r R, Ft g r M R → ∀ c₀ : Kx g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (Kx g r M)) ℤ),
  (∀ f ∈ 𝓔, ScaleAuxiliaryFunction.PS f (E 9 R) (2 ^ E 9 R) ∧ ∀ T ∈ mixed g r, HypothesesPart1.co M T c₀ ≠ 0 →
    aeval (fun o : Option (Kx g r M) => o.elim (AR.zt M) (F.rat (HypothesesPart1.co M) c₀ T)) f = 0) ∧
  ∀ x : Kx g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (Kx g r M) => o.elim (AR.zt M) x) f = 0) → Off (QuarterTransversals g M) x →
    ∃ T ∈ mixed g r, HypothesesPart1.co M T c₀ ≠ 0 ∧ F.rat (HypothesesPart1.co M) c₀ T = x

def JM (T : Pt (g + r)) : Prop := T ∈ mixed g r ∧ N.IsJacobiReduced (tau T) ∧ (∀ i j, |vv T i j| ≤ 1) ∧ ∀ i j, |(ss T i j).re| ≤ 1
def Near (b : ℕ) (T : Pt (g + r)) : Prop := T ∈ mixed g r ∧ ∃ T₀, JM T₀ ∧ ∀ i j, ‖T i j - T₀ i j‖ ≤ 1 / b
def UniversalFamilyEffectiveDef2 : Prop := ∀ g M, Lv 6 g M → ∀ r R, Ft g r M R → ∀ (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
  (S : Finset (Pt (g + r))) (v : Pt (g + r) → ι → ℤ) (f : β → MvPolynomial (Kx g r M) ℂ)
  (Q : L → MvPolynomial (ι ⊕ E2 (g + r)) ℂ), 0 < e → 1 ≤ Y → (∀ k, SiegelEffective.Form Set.univ δ (f k)) →
  (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, Near R p ∧ (∀ k, eval (HypothesesPart1.co M p) (f k) = 0) ∧
    (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (en p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
  powerTower (Fintype.card ι + 40) (δ + e + Fintype.card ι + E 9 R) * Y ^ (1 / (e : ℝ)) < S.card →
  ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → Pt (g + r)) (d : ℂ → ι → ℂ), MArc T ∧ Hol d ∧ T 0 = p ∧
    (d 0 = fun i => (v p' i : ℂ)) ∧ RkLe 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (HypothesesPart1.co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (en (T t))) (Q l) = 0

def UniversalFamilyEffectiveDef6 : Prop := EvN 7 fun g r _ _ D R => ∀ (g₁ r₁ e : ℕ) V, g₁ ≤ g → r₁ ≤ r → 0 < e → e ≤ R →
  SiegelEffective.IsCutOutByForms (mixed g r) D.θ Set.univ R V → ∀ s ∈ mixed g₁ r₁, ∀ (k N : ℕ) (S : Finset (Pt (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (mixed g r) D.fm (D.sp p) = k ∧ ∃ 𝔥, HypothesesPart1.Adm 𝔥 (bsum s p) ∧ Sz 𝔥 N ∧
      ∀ T ∈ mixed g r, HypothesesPart1.Adm 𝔥 (bsum s T) → T ∈ D.sp p) →
    (∀ p ∈ S, ∀ q ∈ S, Par (D.θ p) (D.θ q) → p = q) → E 30 R * (N : ℝ) ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, D.Jump V p
def HBn : Prop := EvN 7 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), Pres R 𝒢 →
  ∀ (k k₁ : Fld) [NumberField k] [NumberField k₁] (a : Fin μ → k), ∀ T ∈ Fib (mixed g r) D.θ 𝒢 fun i => (a i : ℂ),
    ∀ y (t : ℝ), AR.zt M ∈ k → (∀ i, rt (D.θ T) i ∈ k) → Pts M T k₁ y → Nm M 𝔲 T →
      NoArc 𝔲 (Fib (mixed g r) D.θ 𝒢 fun i => (a i : ℂ)) T → Wt k (Tor M 𝔲 T) t →
      ht y ≤ E 30 R * (lrd k + t + Module.finrank ℚ k + ht a)
def RADn : Prop := ∀ g M, Lv 8 g M → ∀ r R, Ft g r M R → ∃ c ≤ E 130 R, ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, R ≤ R' → A ≤ R' →
  ∀ (𝔲 : Sub r) (T T' : Pt (g + r)) (k : Fld) [NumberField k] y y', Sy 𝔲 → Pts M T k y → Pts M T' k y' →
    (Wt k (Mov (rt (HypothesesPart1.co M T)) (rt (HypothesesPart1.co M T'))) (ht y / A + A ^ c) ∨ NBm 𝔲 (A ^ c) T T') ∧
    (Wt k (fun O => Mov (rt (HypothesesPart1.co M T)) (rt (HypothesesPart1.co M T')) O ∧
      (T' ∉ orb (stb g r M) (HypothesesPart1.ws (un g 𝔲) T) ∨ Tor M 𝔲 T' O)) (ht y / A + A ^ c) ∨ IDm 𝔲 (E 170 R') T')
def LCn : Prop := ∀ g M, Lv 7 g M → ∀ r R, Ft g r M R → ∀ (T : Pt (g + r)) (k : Fld) [NumberField k] y, Pts M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), HypothesesPart1.Adm 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ HypothesesPart1.mt T) ∧ Sz 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
def CXH : Prop := EvN 7 fun g r _ _ D R => ∀ p ∈ mixed g r, ∀ d (t : ℝ), Ar (rt (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ E 45 R ∧ D.Cx (D.sp p) N
def ARIn : Prop := EvN 8 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), Pres R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ Fib (mixed g r) D.θ 𝒢 a, Ar a d H → Ar (Sum.elim a (rt (D.θ p))) d t →
    ¬ D.Jump (Fib (mixed g r) D.θ 𝒢 a) p → Ar (Sum.elim a (rt (D.θ p))) d ((d + H + 2) ^ E 350 R) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : Pt (g + r)) (𝔫 : Lie (g + r)), (∀ i, σ (a i) = a i) ∧ σ (zt M) = zt M ∧
        F.Conj (mixed g r) D.θ σ p p' ∧ HypothesesPart1.Nor 𝔫 p' ∧ un g 𝔲 ≤ 𝔫 ∧ HypothesesPart1.ws 𝔫 p' ⊆ HypothesesPart1.ws (mtu 𝔲 p') p' ∧
        Module.finrank ℚ 𝔲 < HypothesesPart1.md 𝔫 p' ∧ Sz 𝔫 (E 350 R)
def UniversalFamilyEffectiveDef1 : Prop := UniversalFamilyEffectiveDef6 → HBn → RADn → ARIn
def SLn : Prop := ∀ g M, Lv 6 g M → ∀ r R, Ft g r M R → ∀ (𝔲 : Sub r) (𝔫 : Lie (g + r)) T, HypothesesPart1.Nor 𝔫 T → un g 𝔲 ≤ 𝔫 → Sz 𝔫 R →
  ∃ (𝔮 𝔟 𝔮' : Lie (g + r)) (𝔲₁ : Sub r) (D₁ : Mod g r M 𝔲₁) (γ : Sp (g + r)), HypothesesPart1.Adm 𝔮 T ∧ un g 𝔲 ≤ 𝔟 ∧
    HypothesesPart1.ws 𝔟 T = HypothesesPart1.ws 𝔫 T ∧ Slice 𝔮 𝔟 𝔮' 𝔲₁ ∧ Fit D₁ (E 20 R) ∧ InP γ ∧
    ∀ 𝔩 ∈ ({𝔮, 𝔟, 𝔮'} : Set (Lie (g + r))), ∃ 𝔩', IsConjugateLieAlgebra (toQ γ.1) 𝔩 𝔩' ∧ Spn 𝔩'.toSubmodule (E 20 R)

def UniversalFamilyEffectiveDef3 : Prop := EvN 7 fun g r _ _ D R => ∀ N, {S | D.Spc S ∧ D.Cx S N}.ncard ≤ (N + 2) ^ E 30 R ∧
  ∀ S, D.Spc S → D.Cx S N → DegF D.θ (F.dim (mixed g r) D.fm S) ((N + 2) ^ E 30 R) S
def HTS : Prop := ∀ g M, Lv 8 g M → ∀ r R, Ft g r M R → ∀ (𝔥 : Lie (g + r)) T, HypothesesPart1.Adm 𝔥 T → Sz 𝔥 R →
  ∃ μ ≤ E 180 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ Kx g r M) ℤ)), Pres (E 180 R) 𝒢 ∧
    Ar ρ (E 180 R) (E 180 R) ∧ orb (stb g r M) (HypothesesPart1.ws 𝔥 T) = Fib (mixed g r) (HypothesesPart1.co M) 𝒢 ρ
def UniversalFamilyEffectiveDef7 : Prop := ∀ g M, Lv 9 g M → ∀ r R, Ft g r M R → ∀ (𝔮 𝔟 𝔮' : Lie (g + r)) 𝔲₁ (γ : Sp (g + r)) a,
  Slice 𝔮 𝔟 𝔮' 𝔲₁ → HypothesesPart1.Adm 𝔮 a → InP γ →
  (∀ 𝔩 ∈ ({𝔮, 𝔟, 𝔮'} : Set (Lie (g + r))), ∃ 𝔩', IsConjugateLieAlgebra (toQ γ.1) 𝔩 𝔩' ∧ Spn 𝔩'.toSubmodule R) →
  ∃ μ ≤ E 190 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ Kx g r M × Kx g r M) ℤ)), Pres (E 190 R) 𝒢 ∧
    Ar ρ (E 190 R) (E 190 R) ∧ ∀ p ∈ mixed g r, ∀ p' ∈ mixed g r,
      (∀ F ∈ 𝒢, aeval (Sum.elim ρ fun k : Kx g r M × Kx g r M => HypothesesPart1.co M p k.1 * HypothesesPart1.co M p' k.2) F = 0) ↔ ∃ δ ∈ stb g r M, ∃ δ' ∈ stb g r M,
        HypothesesPart1.Adm 𝔮 (act δ.1 p) ∧ HypothesesPart1.Adm 𝔮' (act δ'.1 p') ∧ act δ'.1 p' ∈ HypothesesPart1.ws 𝔟 (act δ.1 p)

section
variable {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (Spc : Set A → Prop) (sp : A → Set A) (Cx : Set A → ℕ → Prop)
def PtF (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), Pres R 𝒢 → ∀ a d (H : ℝ), Ar a d H →
  ∀ p ∈ Fib X θ 𝒢 a, (∀ i, IsAlgebraic ℚ (rt (θ p) i)) → ¬ F.Jump X θ sp (Fib X θ 𝒢 a) p →
    ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ c ∧ Cx (sp p) N
def UniversalFamilyEffectiveDef4 (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), Pres R 𝒢 → ∀ a d (H : ℝ), Ar a d H →
  ∃ ω : ℕ, (ω : ℝ) ≤ (d + H + 2) ^ c ∧ {W | F.Optimal X (F.fm θ) Spc (Fib X θ 𝒢 a) W}.Finite ∧
    {W | F.Optimal X (F.fm θ) Spc (Fib X θ 𝒢 a) W}.ncard ≤ ω ∧ ∀ W, F.Optimal X (F.fm θ) Spc (Fib X θ 𝒢 a) W →
      DegF θ (F.dim X (F.fm θ) W) ω W ∧ ∃ S, IsLeast {S | Spc S ∧ W ⊆ S} S ∧ Cx S ω
end
def PTC : Prop := EvN 9 fun g r _ _ D R => PtF (mixed g r) D.θ D.sp D.Cx R (E (600 * ((g + r) ^ 2 + 2)) R)
def UniversalFamilyEffectiveDef8 : Prop := GD → ISO → EQM → UniversalFamilyEffectiveDef6 → CXH → ARIn → SLn → UniversalFamilyEffectiveDef7 → PTC
def ALL : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 Spc sp Cx ζ (R c : ℕ), F.Model X θ 𝒯 →
  F.Spec X θ Spc sp Cx ζ → Big R → Fintype.card κ ≤ R → R ≤ c → Cx X c → (∀ S, Spc S → ∃ N, Cx S N) →
  (∀ S N N', N ≤ N' → Cx S N → Cx S N') → (∀ N, {S | Spc S ∧ Cx S N}.ncard ≤ (N + 2) ^ c ∧
    ∀ S, Spc S → Cx S N → DegF θ (F.dim X (F.fm θ) S) ((N + 2) ^ c) S) →
  PtF X θ sp Cx (E 1 R) c → UniversalFamilyEffectiveDef4 X θ Spc Cx R (E 3 c)
def ZPn : Prop := EvN 9 fun g r _ _ D R => UniversalFamilyEffectiveDef4 (mixed g r) D.θ D.Spc D.Cx R (E (600 * ((g + r) ^ 2 + 3)) R)

end UniversalFamilyEffective
