import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.CommonData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Fibres (polars)
open UltraPower (diag)
open Prime.Term (TestConstants Query Floor)

attribute [local instance] Prime.Settled.field

theorem exists_sites : ∃ rows shared : Set Site, (rows ∪ shared).Countable ∧ Disjoint rows shared ∧ rows.Infinite ∧ shared.Infinite :=
  have f : ℕ ↪ Site := ⟨((↑) : ℕ → ℝ), Nat.cast_injective (R := ℝ)⟩
  ⟨.range (f.trans GaussianFoundations.TestsBoundedBy.even), .range (f.trans GaussianFoundations.TestsBoundedBy.odd), (Set.countable_range _).union (Set.countable_range _),
    Set.disjoint_range_iff.2 fun _ _ => by simp, Set.infinite_range_of_injective (f.trans _).2, Set.infinite_range_of_injective (f.trans _).2⟩

variable {G : Given} {C : Choices G} [C.HasGrids] {𝔸 : C.base.counted.Atlas}

namespace AssembledFrameData
open Grand Grand.Variety GaussianFoundations QuaternionForms

variable {Q H} {F : C.Frame Q H} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η} {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {δ : Dials} {m : ℝ} (P : 𝔅.Placing δ m)
  (S : C.Shared 𝔸) (s : ℚ) (r : ℝ) (w : Prime.Weight C.Λ)

set_option genSizeOf false in
set_option genInjectivity false in
structure Internal.Term {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (x : Query.Task P.place) where
  n : F.ι
  inf : rows.Infinite
  Φ : Floor (Y := 𝔅.𝕊.stage.Y n) (i := 𝔅.i) H (ground g) 𝔅.home C.surface.F
  (D steps b : ℕ)
  T : (x.job 𝔅.late).Data w.zone count apart inf (Fin letters) 𝔅.θ 𝔅.γ D steps b n Φ
  flows : S.B.Flows (Y := (𝔅.𝕊.Z n).base) (fun r => (.log (r 0), .log (r 1))) Φ
  fits : Φ.Fits F.frame w.zone count apart inf S.B.C n steps ((P.place x.toSpot).β n) 𝔅.𝒬.L.f
  exact : Floor.IsExact (Y := (𝔅.𝕊.Z n).base) F Φ n steps ((P.place x.toSpot).β n) 𝔅.𝒬.L.f
  few : steps < ((P.place x.toSpot).β n + 1) ^ 3
  aim : T.bed.AdaptedRay δ.N
  (base : Deg H) (l : ℝ)
  aimed : Fibres.Finer.IsAimed (Y := (𝔅.𝕊.Z n).base) C s a 1 Φ w aim base (-P.o x.toSpot n) l

abbrev Placing.Term {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (x : Query.Task P.place) := Internal.Term P S s w count apart x

variable {P S s w} in
set_option maxHeartbeats 1600000 in
def Placing.Term.HasRankFunctions {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart} [NeZero δ.N] [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)]
    [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {x} (t : P.Term S s w count apart x)
    (p : (∀ c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter, c.Sub → c.Sub → ℝ) → Prop) : Prop :=
  letI l := π.k * δ.E / r * (F.N t.n ^ (C.factorParameters a (some 1)).lines.length * t.l)
  letI j := ((Grand.Variety.emb (Prime.Yoneda.Bunch (𝔅.𝕊.stage.Y t.n).C) (Op 𝔅.home.Ω)).comp Prime.Yoneda.Bunch.incl).comp (Prime.CompatibleModelChange.root (𝔅.𝕊.stage.Y t.n)).j
  ∃ (L : ℝ) (q : ∀ 𝕋 : ℕ → Summit.Near.EvenSiteBaseChange C.top.self, (ℕ → Set (C.Top → ℝ)) → (ℤˣ → (∀ m, (t.aim.Θ.D.stage (𝕋 m).base.Cᵐᵒᵖ m).Mod) → ℝ) → Prop),
    (∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) (O : Prime.CellChoice j c), ∃ μ : O.StrongRankData δ.K t.aim.Θ.D (18 * δ.K ^ 2 + 1) l L (size + 2 : ℝ)⁻¹ t.aim.Θ.Φ, q O.𝕋 μ.E μ.τ) ∧
    ∀ ⦃u⦄ (ours : t.aim.PieceTestData t.T.V.poles (P.k x.toSpot) δ.W δ.K (18 * δ.K ^ 2 + 1) l (size + 2 : ℝ)⁻¹ δ.E u), ours.L = L →
      (∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) (O : Prime.CellChoice j c), ∃ μ : O.StrongRankData δ.K t.aim.Θ.D (18 * δ.K ^ 2 + 1) l L (size + 2 : ℝ)⁻¹ t.aim.Θ.Φ,
        μ.τ = ours.τ O.𝕋 ∧ q O.𝕋 μ.E μ.τ) → p u ∧
      ours.IsLargeOrder (C.chosenFactorData s 1 (a 1).1) ((Fibres.points (C.factorParameters a (some 1)).lines).rename ((F.N t.n : ℝ) • ·)) (-P.o x.toSpot t.n) (π.k * δ.E / r) (P.terms s)

def Placing.EventuallyHasRankFunctions (Ψ : ℕ → C.T.P → ℝ) : Prop := ∃ (rows shared : Set Site) (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared), rows.Infinite ∧ shared.Infinite ∧
  ∀ [NeZero δ.N] [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)] [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)],
  (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter → ∀ β > 0, ∃ Ours : ∀ ⦃x⦄, P.Term S s w count apart x → (∀ c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter, c.Sub → c.Sub → ℝ) → Prop,
    (∀ x : Query.Task P.place, x.A ≤ cost → ∀ D b, ∀ᶠ n in F.frame.𝒰, ∀ i, ∃ z W base : Deg H, (z.1 = C.fast ∘ C.place 0 ∧ W.1 = (C.bandData.B s ∘ C.place 0)⁺) ∧
      ((∃ u, Prime.Strong.Sinks C u ∧ base.1 = u ∘ C.place 0) ∧ (S.supportCondition s).Opens C.top (C.place 0) z base ∧ (S.supportCondition s).Suits C.top (C.place 0) z W base) ∧
      Grand.Limit.IsConvex (base.1 - Ψ i ∘ C.place 0) ∧ ∀ t : P.Term S s w count apart x, t.n = n ∧ t.D = D ∧ t.b = b ∧ t.base = base ∧ t.aim.Θ.β = β →
        Placing.Term.HasRankFunctions r t (Ours t)) ∧
    (∀ x : Query.Task P.place, x.A ≤ cost → ∀ k r, ∀ᶠ n in F.frame.𝒰, ∀ t : P.Term S s w count apart x, t.n = n → ∀ u, Ours t u → ∀ α ≥ π.α / 384,
      ∃ a : Fin letters → Op (𝔅.home.tame w.zone count apart).L,
      (∀ i, a i ∈ t.T.V.letters t.T.V.poles ∧ Lies (rows ∪ shared) (a i)) ∧
        Prime.Decide (𝔅.home.tame w.zone count apart) (fun _ : Unit => t.T.V.plain t.T.V.poles) (fun _ => u) (fun _ => a) (2 * η) α k {()} r) ∧
    ∀ (x : ℕ → Query.Task P.place) (t : ∀ l, P.Term S s w count apart (x l)) (u : ℕ → _), (∀ l, Ours (t l) (u l)) → ∀ α ≥ π.α / 384, ∀ k s r,
      ∃ a : ℕ → Fin letters → Op (𝔅.home.tame w.zone count apart).L, (∀ l i, a l i ∈ ((t l).T.V.plain (t l).T.V.poles).ops ∧ Lies (rows ∪ shared) (a l i)) ∧
        Prime.Decide (𝔅.home.tame w.zone count apart) (fun l => (t l).T.V.plain (t l).T.V.poles) u a (2 * η) α k s r

end AssembledFrameData
end FormsAsCovers.Summit.Main
