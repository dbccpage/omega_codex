import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.TwoPowerCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.TestWithRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.RoundAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.BoundedField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.ScaleLowerBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
open FibreRefinement (LocalTestData)

def Agrees {P F : Type} [Laurent.OpField F] [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Variety.Consts Y.C F] [Variety.Serves Y.C F]
    {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter) (D : Summit.Generic.Scale ℕ (Y.all.rich H))
    (g : Deg H) : Prop := ∃ (Ω : Type) (_ : Laurent.OpField Ω) (φ : F →ₒ Ω) (Γ : Plane S φ T.reserved) (𝓢 : Subring (Up Γ.E)) (loc : 𝓢 →+* N.splits.ring) (cost : ℝ),
  Γ.HasPencils ∧ FibreRefinement.IsBoundedField Γ N loc A' ∧ ∀ o : Deg H, Limit.IsConvex o.1 → FibreRefinement.AllFit o T → FibreRefinement.AgreeOnGerms o Γ N loc cell D g cost

variable {G : Main.Given} {𝕊 : Main.Scene G} {P : Type} [Divisors P] (δ : LocalTestData 𝕊 P) (d : ℕ) [NeZero d] (U : ℕ → Main.Upper 𝕊) {F : CoverField 𝕊.L} [Closed.IsCover F]
  (le : F.field ≤ 𝕊.surface.F.field) (𝓣 : F.Two)

def AreLevel (p : Prime.Weight 𝕊.Λ) {C : Type} [Laurent.OpField C] {i : Laurent.Op (Far.Const 𝕊.L) →ₒ C} {M : ClosureSquareData i} {rows shared : Set Site} {count apart}
    (cell : Bool → (M.ground p.zone (rows := rows) (shared := shared) count apart).Cell tripleUltrafilter) : Prop := (∀ b, (cell b).IsPower) ∧
  ∀ (D : LieCover 𝕊.Λ) g, 𝕊.recurrence.Holds (D.q ∘ 𝕊.Fr) g → ∀ (u : ℝ → ℝ) m, letI f σ := u (GaussianFoundations.Flow.pos _ (D.q (p.graph σ))) * g (D.q (p.graph σ))
    MeasureTheory.integral ((M.hosts.banded p.zone).length ((cell true).slow m)) f = MeasureTheory.integral ((M.hosts.banded p.zone).length ((cell false).slow m)) f

abbrev Depth {G : Main.Given} (𝕊 : Main.Scene G) := ∀ {K : Type} [Laurent.OpField K] {i : Laurent.Op (Far.Const 𝕊.L) →ₒ K}, ClosureSquareData i → Prime.Weight 𝕊.Λ → ℕ

def depthOf {G : Main.Given} {𝕊 : Main.Scene G} (p : Prime.Weight 𝕊.Λ) (s : ℝ) : ℕ := ⌈(Prime.exists_index 𝕊.Λ).choose * (⨆ v, p.ψ v) / s / fdeg G.n⌉₊

set_option maxHeartbeats 800000 in
def FibreRefinement.LocalTestData.IsMet (Ψ : ℕ → P → ℝ) (A : 𝕊.base.counted.Atlas) (K : (Summit.convex P).Convex) : Prop := ∃ β₀ : Depth 𝕊,
  ∀ {X : Summit.Model P d} {f : A.model.Lower X (𝕊.base.pull · ∘ δ.place)}, HasUnits X → X.IsBig K → ∀ {Y : X.Over} {i} (M : ClosureSquareData i),
    (Laurent.UltraPower.diag Variety.late).comp ((Laurent.UltraPower.diag Variety.late).comp (baseConstsEmbedding Y.flat (marked 𝕊.holds) f)) = i →
  ∀ (p : Prime.Weight 𝕊.Λ), (∃ C : LieCover 𝕊.Λ, C.cover.field ≤ 𝕊.surface.F.field ∧ ∃ Ψ, p.ψ = Ψ ∘ C.q) → (∀ v, p.ψ v ≠ 0 → |(FormsAsCovers.Close.flow 𝕊.Λ).pos v - δ.σ| ≤ δ.w) → ∃ k,
  ∀ {V} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {r : Fin 2 → ℚ}, (∀ s, Fixes B s) → (∀ j, 0 < r j) → letI H := (marked (W := 𝕊.base.counted) (𝕊.holds.restrict le 𝓣)).flow r
    ∀ (h : Prime.Yoneda.IsBase H B A) (N : ConstantCompositum (toFn H f Y.flat)) (Λ : (Prime.Yoneda.thin N.change B).Layout) (dom : ∀ v, 𝕊.base.pull (Prime.Yoneda.poles H v) ∘ δ.place ∈ Deg K)
      (E : M.CompositumEmbedding N.change), E.s = .log (r 0) ∧ E.t = .log (r 1) → (h.baseComparison₂ N Λ dom).Clears →
  ∀ {Φ z z' W : Deg K} {e}, z.1 = δ.pull (zerosOf H (1, 0)) ∧ z'.1 = δ.pull (zerosOf H (0, 1)) → FibreRefinement.Slant X Φ.1 z.1 z'.1 e → Limit.IsConvex (Φ.1 - Ψ k) → W.1 = δ.Z → ∀ u ≥ 0,
    ∀ᶠ t : ℕ in atTop, ∀ᶠ b : ℕ in 𝓟 (.Ici (β₀ M p)), ∀ {D : Summit.Generic.Scale ℕ (Y.flat.all.rich K)} {g n}, 0 < n → Transport.IsAmple (Y.flat.all.rich K) g →
      D.IsOn (plane z z' u) W g (Φ + t • (z + z')) b n → FibreRefinement.IsSpecialTest δ.N δ.φ δ.factors δ.ρ (δ.pr · |>.det) D →
  ∀ {rows shared : Set Site} (count apart inf) (cell), AreLevel p (M := M) (rows := rows) (shared := shared) (count := count) (apart := apart) cell →
    ∀ j, Agrees (h.sites N Λ dom E p.zone count apart inf) (M.inner (U j).surface.F p.zone count apart) cell D g

set_option maxHeartbeats 1600000 in
theorem FibreRefinement.LocalTestData.exists_halved {S} {tower : Main.Tower 𝕊 S} (obeys : tower.Obeys (Prime.IsTied 𝕊.L G.n)) {j} (storey : (CoverField.of (tower.towerLevels.C j).cover).field ≤ F.field) :
    ∃ Ψ : ℕ → 𝕊.T.P → ℝ, (∀ k, 𝕊.IsLean δ.o (Ψ k)) ∧ ∀ 𝓣, ∀ᶠ A in 𝕊.base.counted.models ⊓ 𝓟 {A | AbsorbsPowersOfHalf (W := 𝕊.base.counted) (𝕊.holds.restrict le 𝓣) A},
      ∀ᶠ K in polars P, δ.IsMet d U le 𝓣 (Ψ · ∘ δ.place) A K := by
  choose Ψ cv suits using δ.exists_suits (d := d)
  obtain ⟨_, 𝒩, coarse⟩ := (obeys.serves j).exists_isCoarse 𝕊.target.square.full
  refine ⟨Ψ, cv, fun 𝓣 => ((Filter.eventually_inf_principal (f := 𝕊.base.counted.models) (s := {A | AbsorbsPowersOfHalf (W := 𝕊.base.counted) (𝕊.holds.restrict le 𝓣) A}) |>.2
    (.of_forall fun _ => id)).and (Filter.mem_inf_of_left (eventually_countable_forall.2 fun x : ℕ × ℕ =>
    eventually_covers 𝓣 d (U x.1) (coarse.mono storey le) δ.tame δ.satake δ.few δ.families δ.family.dets δ.above δ.cut (δ.isRoof_and_tsupport_and_eq x.2).1 δ.bad))).mono ?_⟩
  rintro A ⟨halved, all⟩
  choose 𝓤 matched covers using all
  refine ((eventually_countable_forall.2 suits).and (eventually_countable_forall.2 covers)).mono ?_
  rintro K ⟨suits, covers⟩
  choose mem need suits using suits
  refine ⟨fun M p => need (depthOf p (Classical.epsilon fun s => s > 0 ∧ ∀ u : Main.Upper 𝕊, ∃ c ∈ Set.Icc s 6, ∀ j, M.hosts.BandEquationsMatch p.zone u.B (u.D j).labels (u.s j) c)), ?_⟩
  rintro X f rich big Y _ M rfl p ⟨C, under, _, level⟩ narrow
  obtain ⟨i, l⟩ := (obeys.exhausts.eventually under).exists
  obtain ⟨_, level⟩ := p.level_above level l
  have least := Classical.epsilon_spec (obeys.exists_least p level M)
  beta_reduce
  generalize Classical.epsilon (α := ℝ) _ = s at least ⊢
  obtain ⟨s0, least⟩ := least
  have f0 : (0 : ℝ) < fdeg G.n := mod_cast Module.finrank_pos
  have large : _ ≤ (depthOf p s : ℝ) := Nat.le_ceil _
  refine ⟨depthOf p s, ?_⟩
  generalize depthOf p s = k at large ⊢
  intro V B r fixes pos h N Λ dom E times clears Φ z z' W e legs slant wide supportCondition u u0
  obtain ⟨fast, slow⟩ := mem k
  have poles := zerosOf_poles (f := f) (le := le) (𝓣 := 𝓣) (y := ⟨_, fast⟩) (y' := ⟨_, slow⟩) pos δ.above ⟨rfl, rfl⟩
  obtain rfl := Subtype.ext (poles.1.trans legs.1.symm); obtain rfl := Subtype.ext (poles.2.trans legs.2.symm)
  refine (suits k (Y := Y.flat) ⟨rfl, rfl⟩ slant wide supportCondition u u0).mono fun t => (·.mono ?_)
  intro b suited D g n n0 am on test rows shared count apart inf cell ⟨power, equal⟩ j
  obtain ⟨ray⟩ := suited n0 am on
  obtain ⟨κ, κ0, below⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun b => show ∀ᶠ κ : ℕ in atTop, ∀ m, (M.hosts.banded p.zone).Below (κ / 2) m ((cell b).slow m) from
    let ⟨r, h⟩ := FormsAsCovers.Summit.Prime.Banded.exists_below (cell b); ((tendsto_natCast_atTop_atTop.atTop_div_const two_pos).eventually_ge_atTop r).mono fun _ l m x =>
      ⟨(h m x).1.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _)), (h m x).2.trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (Laurent.rank_le_one _)))⟩)).exists
  obtain ⟨A', N', 𝒥, R, _, div, served⟩ := exists_served E Λ h dom (E.host p.zone count apart Λ (M.group F p.zone) fun _ => id) (h.placing N Λ dom (C := M.ground p.zone count apart) inf) (U j)
    ((obeys.eventually_storey (U j) i).mono fun _ => p.level_above level) (matched (j, k)) halved fixes pos times rfl (nonempty_finerBase M pos) rich big.nonneg δ.above ray (δ.isRoof_and_tsupport_and_eq k).1 s0
    (least (U j)) (fun v ne => by
      rw [(δ.isRoof_and_tsupport_and_eq k).2.2 _ (narrow v ne), ← div_le_iff₀' s0, ← div_le_iff₀' f0]; grw [le_ciSup (p.2.bddAbove_range_of_hasCompactSupport p.3) v, large]; linarith)
    (δ.cut.1.continuous.fun_pow δ.factors.length) power κ0 below (covers (j, k) D test) (.of_forall fun m => .of_forall fun n => by
      rintro _ ⟨g, solves, rfl⟩; exact equal _ g (by rw [𝕊.recurrence_eq]; exact solves) (δ.ρ · ^ δ.factors.length) m)
  exact ⟨_, _, _, 𝒥.plane Λ h dom R, _, _, ray.cost * κ, served.pencils, 𝒥.isBoundedField Λ h dom R p.zone count apart inf div clears, fun o start fit 𝓔 L a ν ℛ x germ tidy =>
    served.exists_agree germ clears (fun b c => ((fit 𝓔 L tidy).2 b c).1) (fun b c => ((fit 𝓔 L tidy).2 b c).2.1) (fit 𝓔 L tidy).1 start⟩

end FormsAsCovers.Summit.Fibres.Finer
