import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.Legs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.RoundComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ProfileIntegral
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.CommonAtlasCountable

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
open FibreRefinement (LocalTestData)
open FormsAsCovers.Summit.Prime.Term (Floor Footing)

theorem FibreRefinement.IsLinearTest.special {n N d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [Graph.IsGauss (Grand.Fld n)] [NeZero N] [NeZero d]
    {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {D : Summit.Generic.Scale ℕ (Y.all.rich H)} {φ l ρ c lines x T} (h : FibreRefinement.IsLinearTest (n := n) N φ l ρ c lines x T D) :
    FibreRefinement.IsSpecialTest (n := n) N φ l ρ c D := ⟨x, fun R _ _ _ => let ⟨_, _, _, _, _, k⟩ := h R; ⟨_, _, k⟩⟩

variable {G : Main.Given} (C : Main.Choices G) [C.HasGrids] (s : ℝ) (a : Fin 2 → FormsAsCovers.Summit.Main.Choices.signs) (k : Option (Fin 2))

@[reducible] def factorConditions := C.demand s ((k.elim [0, 1] ([·])).map fun i => (i, (a i).1)) (by cases k <;> simp)

set_option maxHeartbeats 800000 in
def RoundAgreementOnRays (Ψ : ℕ → C.T.P → ℝ) (A : C.base.counted.Atlas) : Prop := ∀ᶠ H : (Summit.convex C.Top).Convex in polars C.Top, ∃ β₀ : Depth C.toScene, C.top.IsBig H.1 →
  ∀ (B : Footing C.toScene A C.surface.F), B.𝓣 = C.surface.two → ∀ {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {Y : C.top.Over} [Summit.Generic.HasStandard (Y.flat.all.axes H)]
    {i} (home : ClosureSquareData i), (Laurent.UltraPower.diag Variety.late).comp ((Laurent.UltraPower.diag Variety.late).comp (baseConstsEmbedding Y.flat (marked C.holds) f)) = i →
  ∀ p : Prime.Weight C.Λ, (∃ (j : ℕ) (φ : _), p.ψ = φ ∘ (C.tower.towerLevels.C j).q) → (∀ v, p.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ C.radius) → ∃ m,
  ∀ {Φ : Floor (Y := Y.flat) H f home C.surface.F}, B.Flows (fun r => (.log (r 0), .log (r 1))) Φ → ∃ (u v : Deg H) (x y : ℝ),
    (0 < x ∧ 0 < y ∧ u.1 = x • C.fast ∘ C.place 0 ∧ v.1 = y • C.slow ∘ C.place 0) ∧ FibreRefinement.AreLegs u v Φ.baseComparison₃ ∧
    (u.1 = C.base.pull (zerosOf Φ.flowed (1, 0)) ∘ C.place 0 ∧ v.1 = C.base.pull (zerosOf Φ.flowed (0, 1)) ∘ C.place 0) ∧
    (x = Real.exp Φ.guest.s * Real.log 2 ∧ y = Real.exp Φ.guest.t * Real.log 2) ∧
    (∀ ⦃w⦄, (C.T.ballBase C.target.square.full).Descends w → ∃ e, FibreRefinement.Slant C.top (w ∘ C.place 0) u.1 v.1 e) ∧
  ∀ {g z W : Deg H} {w}, (C.T.ballBase C.target.square.full).Descends w → g.1 = w ∘ C.place 0 → Limit.IsConvex (g.1 - Ψ m ∘ C.place 0) → z.1 = C.fast ∘ C.place 0 →
    W.1 = (C.bandData.B s ∘ C.place 0)⁺ → ∀ᶠ t : ℕ in atTop, ∀ β ≥ β₀ home p, ∀ {D : Summit.Generic.Scale ℕ (Y.flat.all.rich H)} {h n l T}, 0 < n → Transport.IsAmple (Y.flat.all.rich H) h →
    D.IsOn z W h (g + t • (u + v)) β n → FibreRefinement.IsLinearTest C.N G.φ (factorConditions C s a k).factors (cutoffAt G.n C.bandData.ρ s) (fun p => (C.pr (C.place 0 p)).det) (C.factorParameters a k).lines l T D →
    Φ.IsLevel p D h (g + t • (u + v)) ∧
  ∀ {rows shared : Set Site} (count apart inf) (cell : (home.ground p.zone (rows := rows) (shared := shared) count apart).Cell tripleUltrafilter), cell.IsPower →
    ∀ {Θ : ℕ → ℕ → Transport.Test H}, (∀ m j χ, Θ m j χ = fdeg G.n * x * y * MeasureTheory.integral ((home.hosts.banded p.zone).length (cell.slow m)) fun v =>
      letI y := (C.tower.towerLevels.C j).q (p.graph v); l⁻¹ * cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ y) ^ (factorConditions C s a k).factors.length * C.density a k j H (T χ) y) →
    IsTiedTo (Φ.sites p.zone count apart inf) (home.inner C.surface.F p.zone count apart) cell D h u v Θ

variable {C s a k} in
set_option maxHeartbeats 1200000 in
theorem isOwned_of_isConvex_of_isMet {Ψ Ψ' : ℕ → C.T.P → ℝ} {U : ℕ → Main.Upper C.toScene} {A} (degrees : C.HasDegrees) (cofinal : ∀ E : LieCover C.Λ, ∀ᶠ k in atTop, E.cover.field ≤ (U k).surface.F.field)
    (cv : ∀ m, Limit.IsConvex (Ψ m) ∧ Limit.IsConvex (Ψ' m))
    (met : ∀ᶠ H in polars C.Top, (factorConditions C s a k).IsMet C.dim U (F := C.surface.F) le_rfl C.surface.two (Ψ · ∘ C.place 0) A H)
    (own : ∀ᶠ H in polars C.Top, (factorConditions C s a k).IsOwn C.dim C.surface.two C.tower (C.factorParameters a k).lines (C.density a k) (Ψ' · ∘ C.place 0) A H) :
    RoundAgreementOnRays C s a k (fun m => Ψ m.unpair.1 + Ψ' m.unpair.2) A := by
  refine (met.and (own.and ((factorConditions C s a k).exists_suits (d := C.dim) 0).choose_spec.2)).mono ?_
  rintro H ⟨met, own, ⟨fast, slow⟩, -⟩
  replace met (𝓣 : {𝓣 // 𝓣 = C.surface.two}) : (factorConditions C s a k).IsMet C.dim U (F := C.surface.F) le_rfl 𝓣.1 (Ψ · ∘ C.place 0) A H := by rw [𝓣.2]; exact met
  replace own (𝓣 : {𝓣 // 𝓣 = C.surface.two}) : (factorConditions C s a k).IsOwn C.dim 𝓣.1 C.tower (C.factorParameters a k).lines (C.density a k) (Ψ' · ∘ C.place 0) A H := by rw [𝓣.2]; exact own
  choose β₁ met using met; choose β₂ own using own
  refine ⟨fun M p => β₁ ⟨_, rfl⟩ M p ⊔ β₂ ⟨_, rfl⟩ M p, ?_⟩
  rintro big B two f Y _ i home same p ⟨j, level⟩ narrow
  have under : (CoverField.of (C.tower.towerLevels.C j).cover).field ≤ C.surface.F.field := by obtain ⟨F, e, l⟩ := C.tower.under j; rwa [← e]
  obtain ⟨m, met⟩ := met ⟨B.𝓣, two⟩ (hasUnits_top C) big home same p ⟨C.tower.towerLevels.C j, under, level⟩ narrow
  obtain ⟨m', own⟩ := own ⟨B.𝓣, two⟩ (hasUnits_top C) big home same p ⟨C.tower.towerLevels.C j, under, level⟩ narrow
  refine ⟨m.pair m', ?_⟩
  rintro Φ ⟨r, pos, N, Λ, dom, E, line, rfl, times⟩
  obtain ⟨_, -, low⟩ := Prime.Term.exists_polarisation (B.flows r pos).1
  have clears := (B.flows r pos).1.clears N Λ dom low
  obtain ⟨u, v, x, y, legs⟩ := exists_flowed f B degrees fast slow pos
  have tie := areLegs_of_eq_zerosOf (f := f) (Y := Y.flat) (z := u) (z' := v) (B.flows r pos).1 N Λ dom legs.zeros
  refine ⟨u, v, x, y, ⟨legs.pos.1, legs.pos.2, legs.fast, legs.slow⟩, tie, legs.zeros, ?_, fun _ => legs.slant, ?_⟩
  · have key {x t : ℝ} {j} (e : x = r j * Real.log 2) (k : t = .log (r j)) : x = Real.exp t * Real.log 2 := by rw [e, k, Real.exp_log (Rat.cast_pos.2 (pos j))]
    exact ⟨key legs.times.1 (congrArg Prod.fst times), key legs.times.2 (congrArg Prod.snd times)⟩
  intro g z W w down eg wide ez eW
  obtain ⟨_, slant⟩ := legs.slant down
  rw [← eg] at slant
  have unit : (x⁻¹, 0) ≥ (0 : ℝ × ℝ) := ⟨(inv_pos.2 legs.pos.1).le, le_rfl⟩
  replace met := met B.fixes pos (B.flows r pos).1 N Λ dom E (Prod.ext_iff.1 times) clears legs.zeros slant
    ((wide.add ((factorConditions C s a k).convex (cv m').2)).congr fun _ => by simp only [Nat.unpair_pair]; dsimp; ring) eW _ unit
  replace own := own B.fixes pos (B.flows r pos).1 N Λ dom E (Prod.ext_iff.1 times) clears legs.zeros slant
    ((wide.add ((factorConditions C s a k).convex (cv m).1)).congr fun _ => by simp only [Nat.unpair_pair]; dsimp; ring) eW _ unit
  refine (met.and own).mono fun t e β large => ?_
  replace large := (congrArg (fun x => β₁ x home p ⊔ β₂ x home p) (Subtype.ext two : ⟨B.𝓣, two⟩ = ⟨_, rfl⟩)).trans_le large
  intro D h n l T n0 am on test
  rw [legs.unit ez] at on
  have special : FibreRefinement.IsSpecialTest C.N G.φ (factorConditions C s a k).factors (cutoffAt G.n C.bandData.ρ s) (fun p => (C.pr (C.place 0 p)).det) D := test.special
  refine ⟨⟨⟨U, cofinal, eventually_principal.1 e.1 β (le_sup_left.trans large) n0 am on special⟩, clears, _, _, _, _, t, legs.zeros, slant, rfl⟩,
    fun count apart inf cell power Θ eq => ?_⟩
  rw [← legs.area] at eq
  have last := eventually_principal.1 e.2 β (le_sup_right.trans large) n0 am on test count apart inf cell power (Θ := Θ) eq
  exact last

def IsOwned : Prop := ∀ s a k, ∃ Ψ : ℕ → C.T.P → ℝ, (∀ m, Summit.Exact.IsBase C.o (C.pr · |>.det) 0 (Ψ m)) ∧ ∀ᶠ A in C.halved C.surface.two, ∀ atlases,
  letI D : Main.Choices G := { C with atlases }; ∀ [D.HasGrids], D.HasDegrees → RoundAgreementOnRays D s a k Ψ A

variable (G) in
omit [C.HasGrids] in
set_option maxHeartbeats 1200000 in
theorem eventually_isOwned : ∀ᶠ C : Main.Choices G in Main.choices G, ∀ [C.HasGrids], C.tower.Obeys (Prime.IsTied C.L G.n) → C.tower.Rises (Prime.AreTied C.L G.n) → IsOwned C := by
  refine Main.eventually_choices.2 fun X => .of_forall fun b => .of_forall fun o => .of_forall fun N => .of_forall fun ε T => ?_
  obtain no | ⟨S₀, η₀, κ₀, ⟨K₀⟩, ⟨B₀⟩, ⟨Z₀⟩⟩ := em' (∃ S η κ, Nonempty (Main.Classes X T o η κ S) ∧ Nonempty (Main.Tower X S) ∧ Nonempty (Main.Atlases X))
  · exact .of_forall fun S => .of_forall fun η => .of_forall fun κ K B => .of_forall fun _ => .of_forall fun _ a s => (no ⟨S, η, κ, ⟨K⟩, ⟨B⟩, ⟨_, _, a, s⟩⟩).elim
  let C₀ : Main.Choices G := ⟨X, b, o, N, ε, T, η₀, κ₀, S₀, K₀, B₀, Z₀⟩
  refine (eventually_isOwn (𝕊 := X) (P := C₀.Top) C₀.dim X.surface.two N K₀.kit.suits.tame (G.bad.eventually_cofinite_notMem.mono G.form.satake)).mono fun S main =>
    .of_forall fun η => .of_forall fun κ K B => .of_forall fun one => .of_forall fun two above spare => ?_
  let C : Main.Choices G := ⟨X, b, o, N, ε, T, η, κ, S, K, B, one, two, above, spare⟩
  intro (_ : C.HasGrids) obeys rises s a k
  obtain ⟨U, cofinal⟩ := rises.exists_cofinal_seq_finer_bases
  obtain ⟨Ψ, lean, met⟩ := (factorConditions C s a k).exists_halved C.dim U (F := C.surface.F) le_rfl obeys (obeys.exhausts.le 0)
  obtain ⟨Ψ', lean', own⟩ := main obeys rises (factorConditions C s a k) rfl rfl rfl (side := C.place (k.getD 0)) (Summit.Near.Top.lifting C _).pulls (Summit.Near.Top.lifting C _).unit
    (fun q => (C.twin (C.down q)).base _ 0) (lines := (C.factorParameters a k).lines) (lin := C.density a k) fun j => by
      rw [show (factorConditions C s a k).factors = (C.factorParameters a k).forms by cases k <;> rfl]; exact C.isRule a k j
  have base {u} (k : X.IsLean o u) : Summit.Exact.IsBase C.o (C.pr · |>.det) 0 u := ⟨k.basic, by simpa using k.le⟩
  exact ⟨fun m => Ψ m.unpair.1 + Ψ' m.unpair.2, fun m => (base (lean _)).add (base (lean' _)), ((met X.surface.two).and own).mono fun A h atlases _ degrees =>
    isOwned_of_isConvex_of_isMet (C := { C with atlases }) degrees cofinal (fun m => ⟨(lean m).descends.convex, (lean' m).descends.convex⟩) h.1 h.2⟩

end FormsAsCovers.Summit.Fibres.Finer
