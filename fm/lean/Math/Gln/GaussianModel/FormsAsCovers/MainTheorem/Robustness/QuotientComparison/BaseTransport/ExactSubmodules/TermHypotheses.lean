import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.BaseFunctionValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.PolesAndEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.TransportableSubspaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Yoneda Inner.Folding
open Grand.Limit (Divisors majorant)
open scoped Grand.Volume
local notation "Cvx" => Grand.Limit.IsConvex

structure Inner.Folding.Bundle.LiesOverBase {B : Ground} {P F : Type} [Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H} {A : B.Tame tripleUltrafilter} {h} {f : 𝕏.self.C →ₒ B.E}
    [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (b : Bundle N W H A h f) (𝓑 : ∀ n, Submodule ℚ (𝕏.E n)) (j : F → 𝕏.self.Fn) (ψ : F → B.E)
    (𝓩 : Set (Deg H)) : Prop where
  site : b.Q.site = spectators B
  obeys : Robustness.Along.Obeys b.R j ψ ⊤
  along : ∀ Z ∈ 𝓩, ∀ t > (0 : ℝ), b.IsAlong 𝓑 (t • Z)
  degrees : ∀ Z ∈ 𝓩, ∀ t ≥ (0 : ℝ), t • Z ∈ b.p.degrees
  base {g : Deg H} (cv : Cvx g.1) : (b.R.twist cv).HasBase h f 𝓩
  kills {Ω m} {Z g : Deg H} {t l : ℝ} (c) : Generic.HasNarrowDenominators 𝕏 b.Θ.z.1 Ω → Z ∈ 𝓩 → 0 ≤ t → Cvx (t • Z + g).1 → 0 ≤ g.1 →
    (∀ p ∈ Ω, (b.Θ.β * (m + 1) : ℕ) * b.Θ.W.1 p ≤ g.1 p + l * b.Θ.z.1 p) →
    ∀ ⦃x y : Deg H⦄, Cvx x.1 → Cvx y.1 → ∀ s ∈ 𝕏.self.all.sec ↑(y - x - g), b.R.on c m x y (fun _ => s) = 0

namespace Term
variable {P P₀ : Type} [Divisors P] [FormsAsCovers.Graph.Meets 1 P₀] {d : ℕ} [NeZero d] {X : Model P d} {L : Lin} [World L] [Arith L] {𝓦 : Counted P₀} {A : 𝓦.Atlas} {pull : (P₀ → ℝ) → P → ℝ}
  {𝔽 : Powers.CoverField L} [Summit.Closed.IsCover 𝔽] {𝓣 : 𝔽.Two} {holds : 𝓦.Holds 𝓣} {f : A.model.Lower X pull} {E : Submodule ℚ 𝓦.E}
  {H : (convex P).Convex} {Y : X.Over} {i : Op (Far.Const L) →ₒ Y.flat.C} {home : ClosureSquareData i} {Φ : Floor (Y := Y.flat) H f home 𝔽} {Γ : Type} [Group Γ]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {ζ : Zone (Weil L) Γ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
  {inf : rows.Infinite} [Algebra ℚ (Op (home.tame ζ count apart).L)] [∀ (c : (home.ground ζ count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

set_option maxHeartbeats 1600000 in
theorem Floor.Undoes.isFloored (undoes : Φ.Undoes holds) (stock : ∀ ψ ∈ E, AbsorbsExponent A holds ψ) (low : ∃ K, A.model.IsBig (K : (convex _).Convex) ∧ ∀ v, Yoneda.poles Φ.flowed v ∈ Deg K)
    (large : ∃ δ > (0 : ℝ), δ • majorant ≤ H.1) (c : (home.ground ζ count apart).Cell tripleUltrafilter) {M : Y.flat.Mod H} {K : Products.GradedSubmodules M} {ω o h s j n W} [NeZero n] {V : Piece (Φ.sites ζ count apart inf) K ω o h s} {Λ : RegularPieceModule V j}
    (a : Λ.AdaptedRay n) {p : V.inner.Poles (Φ.sites ζ count apart inf).splits}
    (poles : ∀ {u y}, (Λ.inner.allPoles (Φ.sites ζ count apart inf).splits).Mem u y → IsUnit y.1 → (∃ m : ℕ, X.Effective ↑(Φ.baseComparison₃.deg (m, m) - u)) → p.Mem u y)
    (S : Inner.Folding.Term (𝔸 := Windows.root a.𝔸) (g := (ω.first · • h)) (V.G.under (.root _)) (p.under (.root _)) (Λ.inner.under (.root _)) (j.comp (CompatibleModelChange.root Y.flat).j) a.Θ W)
    {k} (consts : ∀ x, emb (Bunch Y.flat.C) (Op home.Ω) (Bunch.incl (UltraPower.diag late (UltraPower.diag late (Y.flat.change.j x)))) = k x) {𝓩 S₀} {r : ℕ}
    (each : ∀ Z ∈ 𝓩, Robustness.Along.IsBase (Y := X.self) Z f S₀ (within A E) ∧ Z.1 ≤ r • a.Θ.Φ.1) :
    Bundle.LiesOverBase ⟨S⟩ (Robustness.Along.exps f (within A E)) (bareHom holds f)
      (fun x => QuaternionForms.move (spectators (home.ground ζ count apart)).1 (value holds f home k x)) 𝓩 := by
  obtain rfl := funext consts
  have lean := Λ.isLean (undoes.isMonomial ζ count apart inf stock low.choose_spec.1 low.choose_spec.2)
  have on {Z} (m : Z ∈ 𝓩) := (each Z m).1.isFilled.onBase
  have degrees (Z) (m : Z ∈ 𝓩) (t : ℝ) (z : 0 ≤ t) := a.mem_degrees c lean poles ((on m).smul z) (Divisors.smul_mem z (each Z m).1.cvx) (k := ⌈t⌉₊ * r) <|
    (smul_le_smul_of_nonneg_right (Nat.le_ceil t) (each Z m).1.bounded.choose_spec.2.1).trans (by rw [Nat.cast_smul_eq_nsmul, mul_smul]; exact nsmul_le_nsmul_right (each Z m).2 _)
  exact ⟨Placing.site_eq _, undoes.obeys Λ, fun Z m t z => ⟨⟨_, _, _, rfl, lean⟩, 1, one_pos, (one_smul ℝ (t • Z)).symm ▸ degrees Z m t z.le⟩, degrees,
    fun cv => a.hasBase c lean cv fun Z m => ⟨on m, (each Z m).1.cvx, (each Z m).1.bounded.choose_spec.2.1, (each Z m).2⟩,
    fun c fading m z dom pos le => a.kills c lean fading large ((on m).smul z) (Divisors.smul_mem z (each _ m).1.cvx) dom pos le⟩

end Term
end FormsAsCovers.Summit.Prime
