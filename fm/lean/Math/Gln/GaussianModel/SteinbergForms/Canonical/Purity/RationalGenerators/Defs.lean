import Gln.GaussianModel.SteinbergForms.Canonical.Descent.DescentStep
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Lifts.Defs

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open Cover.Lengths (value)

variable {n : ℕ} [n.AtLeastTwo] {ι κ : Type} [Fintype κ]

def Chart.Window (C : Chart n) (D θ γ δ : ℝ) (w : Fin 2 → ℝ) (B : C.Pt → C.K.Sub κ) : Prop := letI := C.datum
  Nonempty (PairedFactors.Window C.Y ⟨C.scale, C.swap, C.scale_pos⟩ D θ γ δ w B)

variable {C : ι → Chart n} {Q : Common C} (X : Twigs Q)

def Twigs.Lifts : Prop := ∀ w₀ : Fin 2 → ℝ, (∀ k, 0 < w₀ k) → ∀ b > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ k, ∀ᶠ w in 𝓝 w₀, ∀ δ₀ > 0, ∀ e > 0, ∀ᶠ δ in 𝓝[>] 0,
  ∀ (N U) (B : Family C (Fin N)), ∀ θ ≥ 1, ∀ D ≥ 0, Set.Countable U → Disjoint (allSites C) U → (∀ p y, On U (B p y)) → X.Line w δ B →
    ∀ T ∈ X.frames δ₀, Disjoint U T.sites → ∀ p, (C p).Window D θ δ δ w (B p) →
      ∃ s : T.Solves p (B p) (fun y => ball D ⊔ sub (B p y)) U (fun _ => ε) (w + fun _ => ε) (D + θ) e k (θ * ((C p).vol w - b)),
        ((C p).mean fun y => len s.S (ball D ⊔ sub (B p y ⊔ (s.Z y).pow _))) ≤ e * θ * s.ν

structure Stem.Fills {Θ e} (T : Stem Q Θ e) (B : Family C κ) (D θ ξ k ε : ℝ) (w : Fin 2 → ℝ) (l : ι → ℝ) (S : Q.F.Mod κ) : Prop where
  rational : Cover.Rational.Spanned Q.k S
  le : S ≤ ball 0
  lies : Lies (allSites C)ᶜ S
  rk_le : rk (span S) ≤ k * T.μ
  inside (p) : ((C p).mean fun y => gens (Q.mod p S) (ball (D - ξ) ⊔ sub (B p y ⊔ (T.A p y).pow κ))) ≤ T.μ * ξ
  spans (p) : letI := (C p).datum; T.μ * l p ≤ len (Q.mod p S ⊡ lat (germs (C p).Y ((C p).weight fun _ => ε) ((C p).weight (w + fun _ => ε))))
    ((ball (D + θ) ⊔ twist θ (Q.mod p S) ⊔ sub (value (C p).Y fun y => B p y ⊔ (T.A p y).pow κ)).left _)

def Stem.IsRationalFormOf {Θ e} (S : Stem Q Θ e) (T : FrameWithKernels Q) (β : T.Cell) : Prop := S.μ = T.μ β ∧ T.sites ⊆ S.U ∧
  ∃ φ : Q.F.Map Unit Unit, Q.k φ.graph ∧ On S.U φ.graph ∧ φ.range = T.space ∧ S.A = fun p y => ((Q.emb p).onMap φ).preimage (T.K β p y)

def Twigs.Filled : Prop := ∀ w₀ : Fin 2 → ℝ, (∀ k, 0 < w₀ k) → ∀ b > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ k : ℕ, ∀ᶠ w in 𝓝 w₀,
  ∀ᶠ δ₀ in 𝓝[>] 0, ∀ ξ > 0, ∀ θ ≥ 1, ∀ᶠ δ in 𝓝[>] 0,
  ∀ (N U) (B : Family C (Fin (N + 1))), ∀ D ≥ 0, Set.Countable U → Disjoint (allSites C) U → (∀ p y, On U (B p y)) → X.Line w δ B →
    (∀ p, (C p).Window D θ δ δ w (B p) ∧ ((C p).mean fun y => max (exc ⊤ (B p y) - 1) 0) ≤ δ) → ∀ T ∈ X.frames δ₀, Disjoint U T.sites → ∃ᶠ β in T.thin,
      ∃ (e : ℝ) (S : Stem Q (D + θ) e), S.IsRationalFormOf T β ∧ Disjoint S.U U ∧ ∃ M, S.Fills B D θ ξ k ε w (fun p => θ * ((C p).vol w - b)) M

end SteinbergForms.Canonical
