import Gln.ZilberPink.UniversalFamily.Hypotheses.Part01
import Gln.ZilberPink.Siegel.PointCounting.Statement

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev E2 (G : ℕ) := Fin G × Fin G
def en {G : ℕ} (T : Pt G) (p : E2 G) : ℂ := T p.1 p.2
def Over {σ : Type} (K : Subfield ℂ) (P : MvPolynomial σ ℂ) : Prop := ∀ m, P.coeff m ∈ K
def ark {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ := sSup {n | ∃ j : Fin n → κ, AlgebraicIndependent K (x ∘ j)}
def ALim {κ : Type} (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ) (ξ : κ → ℂ) : Prop :=
  ∀ P, Over K P → (eval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0)
def dir {κ : Type} {G : ℕ} (η : Pt G → κ → ℂ) (T Δ : Pt G) (k : κ) : ℂ := deriv (fun t : ℂ => η (T + t • Δ) k) 0
structure Jet (g r M : ℕ) where
  n : ℕ
  c₀ : Kx g r M
  Ω : Set (Pt (g + r))
  φ : Pt (g + r) → Fin n → ℂ
  k₀ : Subfield ℂ
  cnt : Countable k₀ ∧ F.Qb ≤ k₀
  op : ∀ T ∈ Ω, T ∈ mixed g r ∧ co M T c₀ ≠ 0 ∧ (∀ᶠ T' in 𝓝[mixed g r] T, T' ∈ Ω) ∧
    ∃ ψ : (Fin (g + r) → Fin (g + r) → ℂ) → Fin n → ℂ, AnalyticAt ℂ ψ T ∧ ∀ᶠ T' : Pt (g + r) in 𝓝[mixed g r] T, φ T' = ψ T'
def Jet.η {M : ℕ} (𝒥 : Jet g r M) (T : Pt (g + r)) : E2 (g + r) ⊕ Kx g r M ⊕ Fin 𝒥.n → ℂ :=
  Sum.elim (en T) (Sum.elim (F.rat (co M) 𝒥.c₀ T) (𝒥.φ T))
def Jet.AS {M : ℕ} (𝒥 : Jet g r M) : Prop :=
  ∀ (z : ℕ) (ξ : E2 (g + r) ⊕ Kx g r M ⊕ Fin 𝒥.n → ℂ) (D : Fin z → Derivation ℚ ℂ ℂ) (C : Subfield ℂ),
    (∀ t, t ∈ C ↔ ∀ j, D j t = 0) → 𝒥.k₀ ≤ C → 0 < z →
    (∀ P, Over 𝒥.k₀ P → (∀ T ∈ 𝒥.Ω, ∀ Δ : Pt (g + r), Δ.IsSymm → eval (Sum.elim (𝒥.η T) (dir 𝒥.η T Δ)) P = 0) →
      ∀ j, eval (Sum.elim ξ fun k => D j (ξ k)) P = 0) →
    LinearIndependent ℂ (fun j k => D j (ξ (.inr (.inl k)))) →
    ∃ T ∈ 𝒥.Ω, F.rat (co M) 𝒥.c₀ T = (fun k => ξ (.inr (.inl k))) ∧ ∃ 𝔫, Nor 𝔫 T ∧
      (∀ j, ∃ Δ ∈ evs 𝔫 T, dir (F.rat (co M) 𝒥.c₀) T Δ = fun k => D j (ξ (.inr (.inl k)))) ∧
      md 𝔫 T + z ≤ ark C (fun p => ξ (.inl p)) + rk C (co M T) ∧
      (∃ T₀ ∈ ws 𝔫 T, ∀ c k, co M T₀ k / co M T₀ c ∈ C) ∧
      ∀ 𝔮 T₁, Adm 𝔮 T₁ → F.loc (mixed g r) (co M) C T ⊆ orb (stb g r M) (ws 𝔮 T₁) →
        ∃ γ ∈ stb g r M, ∃ 𝔫', IsConjugateLieAlgebra (toQ γ.1) 𝔫 𝔫' ∧ 𝔫' ≤ 𝔮 ∧ Adm 𝔮 (act γ.1 T)
def ASD : Prop := ∀ g, Lev fun M => ∀ r, ∃ 𝒮 : Set (Jet g r M), 𝒮.Finite ∧ (∀ 𝒥 ∈ 𝒮, 𝒥.AS) ∧
  ∀ T ∈ mixed g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω

def LIM : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ), Countable K →
  (∃ ξ, ALim K 𝒰 x ξ) ∧ ∀ ξ, ALim K 𝒰 x ξ → (∀ᶠ m in (𝒰 : Filter ℕ), ∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧
    ∀ (κ' : Type) [Fintype κ'] (υ : κ' → ℂ), (∀ k, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range ξ)) (υ k)) →
      ∃ y : ℕ → κ' → ℂ, ALim K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)
def JET : Prop := (∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (ξ ξ' : κ → ℂ),
    (∀ P, Over K P → eval ξ P = 0 → ∑ k, eval ξ (pderiv k P) * ξ' k = 0) →
      ∃ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) ∧ ∀ k, D (ξ k) = ξ' k) ∧
  ∀ (z : ℕ) (D : Fin z → Derivation ℚ ℂ ℂ), ∃ C : Subfield ℂ, (∀ t, t ∈ C ↔ ∀ j, D j t = 0) ∧ IsAlgClosed C ∧
    (∀ (κ : Type) [Fintype κ] (P : MvPolynomial κ ℂ) (x : κ → ℂ), Over C P → ∀ j,
      D j (eval x P) = ∑ k, eval x (pderiv k P) * D j (x k)) ∧
    ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), LinearIndependent ℂ (fun j k => D j (x k)) → z ≤ ark C x
def HypothesesDef9 : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)),
  Countable K → F.Qb ≤ K → (∀ m, p m ∈ mixed g r) →
  (∀ p' : ℕ → Pt (g + r), (∀ m, p' m ∈ mixed g r) → ∃ q ∈ mixed g r, ∃ q' ∈ mixed g r, ∃ c₀ c₀', co M q c₀ ≠ 0 ∧
    co M q' c₀' ≠ 0 ∧ ALim K 𝒰 (fun m => Sum.elim (F.rat (co M) c₀ (p m)) (F.rat (co M) c₀' (p' m)))
      (Sum.elim (F.rat (co M) c₀ q) (F.rat (co M) c₀' q'))) ∧
  ∀ 𝔲 (D : Mod g r M 𝔲), (∀ q ∈ mixed g r, ∀ c₀, co M q c₀ ≠ 0 →
      ALim K 𝒰 (fun m => F.rat (co M) c₀ (p m)) (F.rat (co M) c₀ q) → D.Lim K 𝒰 p q) ∧
    ∀ q, D.Lim K 𝒰 p q → (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ D.loc K q) ∧ ∀ q', D.Lim K 𝒰 p q' → D.loc K q' = D.loc K q
def HypothesesDef11 : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ 𝔲 (D : Mod g r M 𝔲) 𝔮,
  un g 𝔲 ≤ 𝔮 → ∀ p, Adm 𝔮 p →
  ∃ (β : (Fin (D.td p) → ℂ) → Pt (g + r)) (ρ : ℝ), 0 < ρ ∧ (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ)) ∧
    ∀ w ∈ Metric.ball (0 : Fin (D.td p) → ℂ) ρ, Adm 𝔮 (β w) ∧ β w ∈ D.loc F.Qb p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ evs (un g 𝔲) (β w) → y = 0

def HypothesesDef2 : Prop := ∀ (g r M δ : ℕ) (c ε : ℝ) (ι L κ β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype β],
  0 < M → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (X : ℝ) (S : Finset (Pt (g + r))) (v : Pt (g + r) → ι → ℤ)
    (f : β → MvPolynomial (Kx g r M) ℂ) (R : L → MvPolynomial (ι ⊕ E2 (g + r)) ℂ), 1 ≤ X →
    (∀ k, (f k).totalDegree ≤ δ) → (∀ l, (R l).totalDegree ≤ δ) →
    (∀ p ∈ S, MRed c p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun e => (v p e : ℂ)) (en p)) (R l) = 0) ∧ ∀ e, |(v p e : ℝ)| ≤ X) →
    (∀ p' ∈ S, ∃ A : κ → E2 (g + r) → ℤ, (∀ k j, |(A k j : ℝ)| ≤ X) ∧
      (∀ Δ T : Pt (g + r), Δ.IsSymm → T.IsSymm → (∀ k, ∑ j, (A k j : ℂ) * en Δ j = 0) →
        (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (en T)) (R l) = 0) →
          ∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (en (T + Δ))) (R l) = 0) ∧
      ∀ p ∈ S, (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (en p)) (R l) = 0) → ∀ k, ‖∑ j, (A k j : ℂ) * en p j‖ ≤ X) →
    C * X ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → Pt (g + r)) (d : ℂ → ι → ℂ), MArc T ∧ Hol d ∧ T 0 = p ∧
      (d 0 = fun e => (v p' e : ℂ)) ∧ RkLe 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (en (T t))) (R l) = 0
def rk0 {G : ℕ} (U : Set (Mat G ℂ)) (T : Pt G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => omL T * A * omR T) '' U))
def rk1 {G : ℕ} (U : Set (Mat G ℂ)) (T : Pt G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => (omL T * A, A * omR T)) '' U))
def RKD : Prop := ∀ g r, (∀ (𝔥 : Lie (g + r)) T₀, Adm 𝔥 T₀ →
    (∀ T ∈ mixed g r, Adm 𝔥 T ↔ rk0 (cs 𝔥) T ≤ rk0 (cs 𝔥) T₀ ∧ rk1 (cs 𝔥) T ≤ rk1 (cs 𝔥) T₀) ∧
    (∀ T Δ : Pt (g + r), fromBlocks 0 Δ 0 0 ∈ cs 𝔥 →
      rk0 (cs 𝔥) (T + Δ) = rk0 (cs 𝔥) T ∧ rk1 (cs 𝔥) (T + Δ) = rk1 (cs 𝔥) T) ∧
    omL T₀ * gr T₀ * omR T₀ = 0 ∧ ∀ Δ : Pt (g + r),
      (omL Δ - omL 0) * gr T₀ * omR T₀ + omL T₀ * gr T₀ * (omR Δ - omR 0) = (-2 * I) • Δ) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (𝔥 : Lie (g + r)) T, MRed c T → Adm 𝔥 T →
    ∃ Y ∈ cs 𝔥, ∀ i j, ‖(fromBlocks 0 T 0 0 : Mat (g + r) ℂ) i j - Y i j‖ ≤ C
def HypothesesDef6 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ), ∃ (n : ℕ) (P : Fin n → MvPolynomial (ι × κ) ℂ),
  ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x))
def EQW : Prop := ∀ g r (𝔩 : Lie (g + r)) T₀, Nor 𝔩 T₀ → ∃ 𝒬 : Set (MvPolynomial (E2 (g + r)) ℂ),
  (∀ P ∈ 𝒬, ∀ T ∈ ws 𝔩 T₀, eval (en T) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (en (T₀ + t • Δ)) P) 0 = 0) → Δ ∈ evs 𝔩 T₀
def MS2 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔥 : Lie (g + r)) T N, MRed c T → Adm 𝔥 T → Sz 𝔥 N →
  ∃ (h l : SymplecticIndex (g + r) × SymplecticIndex (g + r) → Mat (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    cs 𝔥 = Submodule.span ℂ (Set.range fun k => toC (toQ (h k))) ∧
    ∀ Y, Y ∈ cs 𝔥 ↔ ∀ k, (toC (toQ (l k)) * Y).trace = 0
def HypothesesDef5 : Prop := Ev fun g r M 𝔲 D => ∀ V (Z : Sec g r M 𝔲) (T : ℂ → Pt (g + r)), F.Closed (mixed g r) D.fm V →
  MArc T → T 0 ∈ Z.O → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, Nor 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ ws 𝔩 (T 0)) →
    RkLe (1 + md (𝔩 ⊓ mtu 𝔲 (T 0)) (T 0)) (ent T)) → D.Jump V (T 0)
def JT : Prop := Ev fun g r _ _ D => ∀ V, F.Closed (mixed g r) D.fm V → ∀ p ∈ mixed g r,
  (∀ p' ∈ mixed g r, Par (D.θ p) (D.θ p') → D.sp p' = D.sp p ∧ (D.Jump V p' → D.Jump V p)) ∧
  ∀ γ, InP γ → F.Closed (mixed g r) D.fm (act γ.1 '' V) ∧ D.sp (act γ.1 p) = act γ.1 '' D.sp p ∧
    (D.Jump (act γ.1 '' V) (act γ.1 p) → D.Jump V p)
def ORB : Prop := Ev fun g r _ _ D => F.Orbit (mixed g r) D.θ D.sp D.Cx

def P5' : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 Spc sp Cx ζ,
  F.Model X θ 𝒯 → F.Spec X θ Spc sp Cx ζ → F.Orbit X θ sp Cx → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ∀ V, F.Closed X (F.formsOver θ E) V → ∀ c k : ℕ,
    {S | ∃ p ∈ V, (∀ c₀ i, IsAlgebraic E (F.rat θ c₀ p i)) ∧ ¬ F.Jump X θ sp V p ∧ S = sp p ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.Conj X θ σ p p' → ∀ d, F.DegLe E d (θ p') →
        Cx (sp p') (c * d ^ k)}.Finite
def d0 (r n : ℕ) : Matrix (Fin r) (Fin (r + n)) ℚ := Matrix.of fun i j => if Fin.castAdd n i = j then 1 else 0
def emb {n : ℕ} (T : Pt (g + r)) (w : Fin n → ℂ) : Pt (g + (r + n)) :=
  pull (d0 r n) T + corner g (diagonal (Fin.addCases (fun _ => 0) w))
def Stable (cls : Cls) : Prop := ∀ g r M 𝔲 V, cls g r M 𝔲 V → (∀ S ∈ 𝔲, S.IsSymm) → (∀ V' ⊆ V, cls g r M 𝔲 V') ∧
  (∃ 𝔮 T, Adm 𝔮 T ∧ un g 𝔲 ≤ 𝔮 ∧ V ∩ mixed g r ⊆ orb (stb g r M) (ws 𝔮 T) ∧ cls g r M 𝔲 (orb (stb g r M) (ws 𝔮 T))) ∧
  (∀ 𝔮 𝔮₁ 𝔟 T, Adm 𝔮₁ T → 𝔮₁ ≤ 𝔮 → Adm 𝔮 T → V = orb (stb g r M) (ws 𝔮 T) → 𝔟 ≤ 𝔮₁ → 𝔮₁ ≤ 𝔟.normalizer →
    un g 𝔲 ≤ 𝔟 → ∃ 𝔮' 𝔲₁, Slice 𝔮₁ 𝔟 𝔮' 𝔲₁ ∧ cls g r M 𝔲₁ V) ∧
  ∀ n (𝔲' : Sub (r + n)), (∀ S', S' ∈ 𝔲' ↔ ∃ S ∈ 𝔲, S' = (d0 r n)ᵀ * S * d0 r n) →
    ∃ 𝔮 T₀, Adm 𝔮 T₀ ∧ un g 𝔲' ≤ 𝔮 ∧ cls g (r + n) M 𝔲' (orb (stb g (r + n) M) (ws 𝔮 T₀)) ∧
      ∀ T ∈ V ∩ mixed g r, ∃ γ ∈ stb g r M, ∀ w : Fin n → ℂ, Adm 𝔮 (emb (act γ.1 T) w)
def STB : Prop := Stable All
def IND : Prop := ∀ cls, Stable cls → ArithmeticDef1 cls → CORE cls
def EMB : Prop := Ev fun g r M 𝔲 D => ∀ (n : ℕ) (𝔲' : Sub (r + n)) (D' : Mod g (r + n) M 𝔲') (κ : Fin n → ℂ),
  (∀ S', S' ∈ 𝔲' ↔ ∃ S ∈ 𝔲, S' = (d0 r n)ᵀ * S * d0 r n) →
  AlgebraicIndependent ℚ κ → ∀ (K : Subfield ℂ) (w : ℕ → Fin n → ℂ), IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → (∀ k j, ex (w k j / 2) = κ j + k) →
  (∀ k, ∃ (π : Kx g (r + n) M → Kx g r M) (t : Kx g (r + n) M → ℂ), (∀ i, t i ∈ K) ∧
    ∀ T ∈ mixed g r, emb T (w k) ∈ mixed g (r + n) ∧ ∀ i, co M (emb T (w k)) i = co M T (π i) * t i) ∧
  ∀ T ∈ mixed g r, (∀ k, D'.td (emb T (w k)) = rk K (D.θ T) + n ∧
      md (mtu 𝔲' (emb T (w k))) (emb T (w k)) ≤ md (mtu 𝔲 T) T + n) ∧
    ∃ k, md (mtu 𝔲 T) T + n ≤ md (mtu 𝔲' (emb T (w k))) (emb T (w k))
def OVC : Prop := ∀ cls, Stable cls → CORE cls → ZPth cls

def ZERO : Prop := ∀ g r M c 𝒯, Good g M c 𝒯 → ∀ (f : Pt (g + r) → ℂ) (e N : ℕ) (C : ℝ),
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ mixed g r} →
  (∀ T ∈ mixed g r, ∀ T' ∈ mixed g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ e * f T) →
  (∀ T ∈ mixed g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ‖f T‖ ≤ C * X ^ N * ‖co M T‖ ^ e) →
  F.Closed (mixed g r) (F.fm (co M)) {T ∈ mixed g r | f T = 0}
def TRN : Prop := ∀ (A A' : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (Spc : Set A → Prop) (X' : Set A') (𝓕' : Set (A' → ℂ))
  (Spc' : Set A' → Prop) (φ : Set A → Set A'), F.Noeth X' 𝓕' → F.Sound0 X' 𝓕' Spc' → Spc X →
  (∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁) → φ ∅ = ∅ →
  Set.BijOn φ {W | F.Closed X 𝓕 W} {W' | F.Closed X' 𝓕' W' ∧ W' ⊆ φ X} →
  (∀ W W₁, F.Closed X 𝓕 W → F.Closed X 𝓕 W₁ → F.Closed X 𝓕 (W ∪ W₁)) → F.Closed X 𝓕 ∅ →
  (∀ S, Spc S ↔ F.Closed X 𝓕 S ∧ Spc' (φ S)) →
  F.Noeth X 𝓕 ∧ F.Sound0 X 𝓕 Spc ∧ F.chains X 𝓕 X = F.chains X' 𝓕' (φ X) ∧
    ((∀ V', F.Subvariety X' 𝓕' V' → V' ⊆ φ X → {W | F.Optimal X' 𝓕' Spc' V' W}.Finite) → F.OptFinite X 𝓕 Spc)
def STM : Prop := ZPth All → ZilberPinkMixed
def STU : Prop := ZPth Kuga → ZilberPinkUniv
theorem hypotheses_lemma1 (h : ZPth All) : ZPth Kuga := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b r 𝔲 D V c _ => h₁ M a b r 𝔲 D V c trivial⟩
end HypothesesPart1
