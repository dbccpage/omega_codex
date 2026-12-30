import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.AgreementAndComparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
open FibreRefinement (LocalTestData)
open FormsAsCovers.Summit.Prime.Term (Floor Footing)

variable {G : Main.Given} (C : Main.Choices G) [C.HasGrids] (s : ℝ)

set_option maxHeartbeats 800000 in
def PowerCellFormulaAt (a : Fin 2 → Main.Choices.signs) (k : Option (Fin 2)) {A : C.base.counted.Atlas} {H : (Summit.convex C.Top).Convex} {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)}
    {Y : C.top.Over} {i} {home : ClosureSquareData i} (Φ : Floor (Y := Y.flat) H f home C.surface.F) (p : Prime.Weight C.Λ) (u v : Deg H) (x y : ℝ) (z W g : Deg H) (β : ℕ) : Prop :=
  ∀ {D : Summit.Generic.Scale ℕ (Y.flat.all.rich H)} {h n l T}, 0 < n → Transport.IsAmple (Y.flat.all.rich H) h →
    D.IsOn z W h g β n → FibreRefinement.IsLinearTest C.N G.φ (factorConditions C s a k).factors (cutoffAt G.n C.bandData.ρ s) (fun p => (C.pr (C.place 0 p)).det) (C.factorParameters a k).lines l T D →
    Φ.IsLevel p D h g ∧
  ∀ {rows shared : Set Site} (count apart inf) (cell : (home.ground p.zone (rows := rows) (shared := shared) count apart).Cell tripleUltrafilter), cell.IsPower →
    ∀ {Θ : ℕ → ℕ → Transport.Test H}, (∀ m j χ, Θ m j χ = fdeg G.n * x * y * MeasureTheory.integral ((home.hosts.banded p.zone).length (cell.slow m)) fun v =>
      letI y := (C.tower.towerLevels.C j).q (p.graph v); l⁻¹ * cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ y) ^ (factorConditions C s a k).factors.length * C.density a k j H (T χ) y) →
    IsTiedTo (Φ.sites p.zone count apart inf) (home.inner C.surface.F p.zone count apart) cell D h u v Θ

set_option maxHeartbeats 800000 in
def PowerCellFormulaAll (Ψ : ℕ → C.T.P → ℝ) (A : C.base.counted.Atlas) : Prop := ∀ᶠ H : (Summit.convex C.Top).Convex in polars C.Top, ∃ β₀ : Depth C.toScene, C.top.IsBig H.1 →
  ∀ (B : Footing C.toScene A C.surface.F), B.𝓣 = C.surface.two → ∀ {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {Y : C.top.Over} [Summit.Generic.HasStandard (Y.flat.all.axes H)]
    {i} (home : ClosureSquareData i), (Laurent.UltraPower.diag Variety.late).comp ((Laurent.UltraPower.diag Variety.late).comp (baseConstsEmbedding Y.flat (marked C.holds) f)) = i →
  ∀ p : Prime.Weight C.Λ, (∃ (j : ℕ) (φ : _), p.ψ = φ ∘ (C.tower.towerLevels.C j).q) → (∀ v, p.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ C.radius) → ∃ m,
  ∀ {Φ : Floor (Y := Y.flat) H f home C.surface.F}, B.Flows (fun r => (.log (r 0), .log (r 1))) Φ → ∃ (u v : Deg H) (x y : ℝ),
    (0 < x ∧ 0 < y ∧ u.1 = x • C.fast ∘ C.place 0 ∧ v.1 = y • C.slow ∘ C.place 0) ∧ FibreRefinement.AreLegs u v Φ.baseComparison₃ ∧
    (u.1 = C.base.pull (zerosOf Φ.flowed (1, 0)) ∘ C.place 0 ∧ v.1 = C.base.pull (zerosOf Φ.flowed (0, 1)) ∘ C.place 0) ∧
    (x = Real.exp Φ.guest.s * Real.log 2 ∧ y = Real.exp Φ.guest.t * Real.log 2) ∧
    (∀ ⦃w⦄, (C.T.ballBase C.target.square.full).Descends w → ∃ e, FibreRefinement.Slant C.top (w ∘ C.place 0) u.1 v.1 e) ∧
  ∀ {g z W : Deg H} {w}, (C.T.ballBase C.target.square.full).Descends w → g.1 = w ∘ C.place 0 → Limit.IsConvex (g.1 - Ψ m ∘ C.place 0) → z.1 = C.fast ∘ C.place 0 →
    W.1 = (C.bandData.B s ∘ C.place 0)⁺ → ∀ᶠ t : ℕ in atTop, ∀ β ≥ β₀ home p, ∀ a k, PowerCellFormulaAt C s a k Φ p u v x y z W (g + t • (u + v)) β

variable {C s} {A : C.base.counted.Atlas}

set_option maxHeartbeats 1600000 in
theorem exists_powerCellFormulaAll (h : ∀ a k, ∃ Ψ : ℕ → C.T.P → ℝ, (∀ m, Summit.Exact.IsBase C.o (C.pr · |>.det) 0 (Ψ m)) ∧ RoundAgreementOnRays C s a k Ψ A) :
    ∃ Ψ : ℕ → C.T.P → ℝ, (∀ m, Summit.Exact.IsBase C.o (C.pr · |>.det) 0 (Ψ m)) ∧ PowerCellFormulaAll C s Ψ A := by
  classical
  choose Ψ base owns using fun x : (Fin 2 → Main.Choices.signs) × Option (Fin 2) => h x.1 x.2
  have first : (Fin 2 → Main.Choices.signs) × Option (Fin 2) := (fun _ => ⟨1, by simp⟩, none)
  obtain ⟨e, onto⟩ := exists_surjective_nat ((Fin 2 → Main.Choices.signs) × Option (Fin 2) → ℕ)
  refine ⟨fun m => ∑ x, Ψ x (e m x), fun m => Finset.sum_induction_nonempty _ _ (fun _ _ => .add) ⟨first, Finset.mem_univ _⟩ fun x _ => base x _, (eventually_all.2 owns).mono ?_⟩
  intro H owns
  choose β₀ owns using owns
  refine ⟨fun M p => Finset.univ.sup fun x => β₀ x M p, ?_⟩
  intro big B two f Y _ i home same p level narrow
  choose m owns using fun x => owns x big B two (f := f) (Y := Y) home same p level narrow
  obtain ⟨m, rfl⟩ := onto m
  refine ⟨m, fun {Φ} flows => ?_⟩
  obtain ⟨u, v, x, y, one, legs, zeros, times, slants, -⟩ := owns first flows
  refine ⟨u, v, x, y, one, legs, zeros, times, slants, fun {g z W w} down eg wide ez eW => ?_⟩
  suffices ∀ j : (Fin 2 → Main.Choices.signs) × Option (Fin 2), ∀ᶠ t : ℕ in atTop, ∀ β ≥ β₀ j home p, PowerCellFormulaAt C s j.1 j.2 Φ p u v x y z W (g + t • (u + v)) β from
    (eventually_all.2 this).mono fun _ k β large a j => k (a, j) β (Finset.sup_le_iff.1 large _ (Finset.mem_univ _))
  intro j
  obtain ⟨u', v', x', y', -, -, zeros', times', -, owns⟩ := owns j flows
  obtain ⟨rfl, rfl, rfl, rfl⟩ : u' = u ∧ v' = v ∧ x' = x ∧ y' = y :=
    ⟨Subtype.ext (zeros'.1.trans zeros.1.symm), Subtype.ext (zeros'.2.trans zeros.2.symm), times'.1.trans times.1.symm, times'.2.trans times.2.symm⟩
  have rest : Limit.IsConvex (∑ x ∈ Finset.univ.erase j, Ψ x (e m x)) := sum_mem (S := (Summit.convex C.T.P).Convex) fun x _ => (base x _).basic.convex C.family.dets (zero_mem _)
  beta_reduce at wide
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at wide
  exact owns down eg ((wide.add ((Summit.Near.Top.lifting C 0).hom.some.isPull.convex rest)).congr fun _ => by dsimp only [Pi.sub_apply, Pi.add_apply, Function.comp]; ring) ez eW

end FormsAsCovers.Summit.Fibres.Finer
