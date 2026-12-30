import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.BandsOnBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.PowerCellGerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.Jets

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
open FibreRefinement (LocalTestData)

def IsTiedTo {P F : Type} [Laurent.OpField F] [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Variety.Consts Y.C F] [Variety.Serves Y.C F]
    {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A) (A' : B.Tame tripleUltrafilter) (cell : B.Cell tripleUltrafilter) (D : Summit.Generic.Scale ℕ (Y.all.rich H))
    (g z z' : Deg H) (Θ : ℕ → ℕ → Transport.Test H) : Prop :=
  ∃ (Ω : Type) (_ : Laurent.OpField Ω) (φ : F →ₒ Ω) (Γ : Plane S φ T.reserved) (𝓢 : Subring (Up Γ.E)) (loc : 𝓢 →+* N.splits.ring) (cost cost' : ℝ),
  Γ.HasPencils ∧ FibreRefinement.IsBoundedField Γ N loc A' ∧ (∀ o : Deg H, Limit.IsConvex o.1 → FibreRefinement.AllFit o T → FibreRefinement.TiedOnGerms o Γ N loc cell D g z z' Θ cost cost') ∧
    ∃ line, Γ.IsLine (T := T) line

variable {G : Main.Given} {𝕊 : Main.Scene G} {P : Type} [Divisors P] (δ : LocalTestData 𝕊 P) (d : ℕ) [NeZero d] (𝓣 : 𝕊.surface.F.Two) {S} (tower : Main.Tower 𝕊 S) (lines : List (P → ℝ))
  (lin : ∀ (j) (H : (Summit.convex P).Convex), (Deg H → ℝ) →ₗ[ℝ] FormsAsCovers.Close.flow (tower.towerLevels.C j).labels → ℝ)

set_option maxHeartbeats 800000 in
def FibreRefinement.LocalTestData.IsOwn (Ψ : ℕ → P → ℝ) (A : 𝕊.base.counted.Atlas) (K : (Summit.convex P).Convex) : Prop := ∃ β₀ : Depth 𝕊,
  ∀ {X : Summit.Model P d} {f : A.model.Lower X (𝕊.base.pull · ∘ δ.place)}, HasUnits X → X.IsBig K → ∀ {Y : X.Over} [Summit.Generic.HasStandard (Y.flat.all.axes K)] {i} (M : ClosureSquareData i),
    (Laurent.UltraPower.diag Variety.late).comp ((Laurent.UltraPower.diag Variety.late).comp (baseConstsEmbedding Y.flat (marked 𝕊.holds) f)) = i →
  ∀ (p : Prime.Weight 𝕊.Λ), (∃ C : LieCover 𝕊.Λ, C.cover.field ≤ 𝕊.surface.F.field ∧ ∃ Ψ, p.ψ = Ψ ∘ C.q) → (∀ v, p.ψ v ≠ 0 → |(FormsAsCovers.Close.flow 𝕊.Λ).pos v - δ.σ| ≤ δ.w) → ∃ k,
  ∀ {V} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {r : Fin 2 → ℚ}, (∀ s, Fixes B s) → (∀ j, 0 < r j) → letI H := (marked (W := 𝕊.base.counted) (𝕊.holds.restrict le_rfl 𝓣)).flow r
    ∀ (h : Prime.Yoneda.IsBase H B A) (N : ConstantCompositum (toFn H f Y.flat)) (Λ : (Prime.Yoneda.thin N.change B).Layout) (dom : ∀ v, 𝕊.base.pull (Prime.Yoneda.poles H v) ∘ δ.place ∈ Deg K)
      (E : M.CompositumEmbedding N.change), E.s = .log (r 0) ∧ E.t = .log (r 1) → (h.baseComparison₂ N Λ dom).Clears →
  ∀ {Φ z z' W : Deg K} {e}, z.1 = δ.pull (zerosOf H (1, 0)) ∧ z'.1 = δ.pull (zerosOf H (0, 1)) → FibreRefinement.Slant X Φ.1 z.1 z'.1 e → Limit.IsConvex (Φ.1 - Ψ k) → W.1 = δ.Z → ∀ u ≥ 0,
    ∀ᶠ t : ℕ in atTop, ∀ᶠ b : ℕ in 𝓟 (.Ici (β₀ M p)), ∀ {D : Summit.Generic.Scale ℕ (Y.flat.all.rich K)} {g n}, 0 < n → Transport.IsAmple (Y.flat.all.rich K) g →
      D.IsOn (plane z z' u) W g (Φ + t • (z + z')) b n → ∀ {x T}, FibreRefinement.IsLinearTest δ.N δ.φ δ.factors δ.ρ (δ.pr · |>.det) lines x T D →
  ∀ {rows shared : Set Site} (count apart inf) (cell : (M.ground p.zone (rows := rows) (shared := shared) count apart).Cell tripleUltrafilter), cell.IsPower →
    ∀ {Θ : ℕ → ℕ → Transport.Test K}, (∀ m j χ, Θ m j χ = ((lengths 𝕊.L G.n r).1 * (lengths 𝕊.L G.n r).2)⁻¹ * MeasureTheory.integral ((M.hosts.banded p.zone).length (cell.slow m)) fun v =>
      letI y := (tower.towerLevels.C j).q (p.graph v); x⁻¹ * δ.ρ (GaussianFoundations.Flow.pos _ y) ^ δ.factors.length * lin j K (T χ) y) →
    IsTiedTo (h.sites N Λ dom E p.zone count apart inf) (M.inner 𝕊.surface.F p.zone count apart) cell D g z z' Θ

omit [Divisors P] in
theorem divisor_eq_of_under_eq {a b : P → 𝕊.T.P} (h : ∀ p, 𝕊.T.under (a p) = 𝕊.T.under (b p)) {E : (tamed 𝕊).Place → ℝ} {g}
    (m : InClass (P := Only (unitsWithPowersOfTwo 𝕊.target.square.full ⊤)) (chainOf (tamed 𝕊)) E g) : letI u := 𝕊.base.pull (lowering 𝕊.target.square.full E); u ∘ a = u ∘ b := by
  obtain ⟨ψ, e⟩ := ((tamed 𝕊).counted.mem_units _).1 m.2.2
  obtain ⟨φ, χ, val⟩ := 𝕊.T.exists_lowExp 𝕊.target.square.full ψ
  have poles := (isAbove_over (ρ := id) 𝕊.target.square.full fun _ => id).poles
  have unit : 𝕊.base.pull (lowering 𝕊.target.square.full ((tamed 𝕊).counted.val · ψ)) = (𝕊.base.val · ψ) := by rw [lowering_val]; exact (Counted.Base.descends_unit (B := 𝕊.base) ψ).pull_eq
  have split : E = ((tamed 𝕊).counted.val · ψ) + (g.1 • fast (chainOf (tamed 𝕊)) + g.2 • Finer.slow (chainOf (tamed 𝕊))) := by rw [e, plane_apply, sub_add_cancel]
  have key (p) : 𝕊.base.pull (lowering 𝕊.target.square.full E) p = (fun x : Grand.Chain (Graph.base G.n) × (ℕ → ℝ) =>
      x.1.val φ + FormsAsCovers.Period.Over.extra x.2 χ + (g.1 * fast id x.1 + g.2 * Finer.slow id x.1)) (𝕊.T.under p) := by
    rw [split]; simp only [map_add, map_smul, unit]
    exact congrArg₂ (· + ·) (val p) (congrArg₂ (g.1 * · + g.2 * ·) (congrFun poles.1 p) (congrFun poles.2 p))
  exact funext fun p => by rw [Function.comp_apply, Function.comp_apply, key, key, h]

variable (𝕊 P) in
set_option maxHeartbeats 6400000 in
theorem eventually_isOwn (N) [NeZero N] {φ} (tame : Tests.Cusp.IsTame N φ) (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (G.α v)) : ∀ᶠ S in atTop, ∀ {tower : Main.Tower 𝕊 S},
    tower.Obeys (Prime.IsTied 𝕊.L G.n) → tower.Rises (Prime.AreTied 𝕊.L G.n) → ∀ δ : LocalTestData 𝕊 P, δ.N = N → δ.φ = φ → δ.bad = S → 
    ∀ {side : P → 𝕊.T.P} (pulls : Exact.Pulls side) (unit : ∀ u ∈ Limit.units 𝕊.T.P, u ∘ side ∈ Limit.units P), (∀ p, 𝕊.T.under (side p) = 𝕊.T.under (δ.place p)) → ∀ {lines lin},
    (∀ j, IsRule (n := G.n) δ.N d δ.φ ((tower.towerLevels.pull (σ := side) pulls unit).X j).base δ.factors lines (𝕊.recurrence.solutions ((tower.towerLevels.C j).q ∘ 𝕊.Fr)) (lin j)) →
    ∃ Ψ : ℕ → 𝕊.T.P → ℝ, (∀ k, 𝕊.IsLean δ.o (Ψ k)) ∧ ∀ᶠ A in 𝕊.base.counted.models ⊓ 𝓟 {A | AbsorbsPowersOfHalf (W := 𝕊.base.counted) (𝕊.holds.restrict le_rfl 𝓣) A},
      ∀ᶠ K in polars P, δ.IsOwn d 𝓣 tower lines lin (Ψ · ∘ δ.place) A K := by
  refine (FibreRefinement.exists_linears (P := P) (P' := (selfLink 𝕊).base.Place) (P₀ := Only (unitsWithPowersOfTwo 𝕊.target.square.full ⊤)) (m := 2) d 𝕊.abs 𝕊.isTrue 𝕊.frob G.two_le tame satake
    (G.bad.eventually_cofinite_notMem.mono G.ramanujan)).mono ?_
  rintro S main tower obeys rises δ rfl rfl rfl side pulls unit twins lines lin rule
  obtain ⟨exhausts, s, tied, low⟩ := rises.low
  obtain ⟨⟨𝓣', V', B', fixes', ties⟩, _, 𝒩, coarse⟩ := And.intro (tied exhausts.le 𝕊.surface.two) ((obeys.serves 0).exists_isCoarse 𝕊.target.square.full)
  choose Ψ cv suits using δ.exists_suits (d := d)
  have det : (fun p => (𝕊.T.place (side p)).1.det) = (δ.pr · |>.det) := funext fun p => (congrArg Prod.fst (twins p)).trans (δ.det p).symm
  have above := isAbove_over (ρ := side) 𝕊.target.square.full unit
  rw [det] at above
  rw [𝕊.recurrence_eq] at rule
  choose 𝓥 polar few covers using fun i : ℕ × ℕ => letI X := (tower.towerLevels.pull (σ := side) pulls unit).X i.1
    main δ.few (tower.towerLevels.C i.1) (baseBands (low i.1)) δ.families δ.family.dets (isChains_link ..) (coarse.all (low 0)).legs (above.only _) ((isAbove_link ..).only _)
      (let l := (tower.towerLevels.X i.1).lies 𝕊.T.places.dets.fixed; ⟨fun _ => l.1 _, fun _ => l.2 _, fun _ => l.3 _⟩) (low_thetas (low i.1)) (top := X.base) (τ := X.order) (det ▸ X.orders)
      (det ▸ X.hasDegrees (det ▸ δ.family.dets :)) (fun p _ _ m => low_order (X := tower.towerLevels.X i.1) (side p) m)
      (fun p _ _ m => (low_order (X := tower.towerLevels.X i.1) _ m).trans (toSelf_eq _ p).symm)
      (fun J => ⟨_, (low_fibre (low i.1) J).1, congrArg (· ∘ side) (low_fibre (low i.1) J).2, funext fun p => (congrFun (low_fibre (low i.1) J).2 _).trans (toSelf_eq _ p).symm⟩)
      (rule i.1) δ.cut (δ.isRoof_and_tsupport_and_eq i.2).1
  refine ⟨Ψ, cv, (Eventually.and (mem_inf_of_right (mem_principal_self _)) (mem_inf_of_left
    ((coarse.all (low 0)).eventually_matched 𝓣 (Set.countable_iUnion few) (Set.iUnion_subset polar)))).mono ?_⟩
  rintro A ⟨halved, matched⟩
  refine ((eventually_countable_forall.2 suits).and (eventually_countable_forall.2 covers)).mono ?_
  rintro K ⟨suits, covers⟩
  choose mem need suits using suits
  refine ⟨fun M p => need (depthOf p (ties M.R).choose), ?_⟩
  rintro X f rich big Y _ _ M rfl p ⟨C, under, _, level⟩ narrow
  obtain ⟨i, l⟩ := (obeys.exhausts.eventually under).exists
  obtain ⟨_, level⟩ := p.level_above level l
  have spec := (ties M.R).choose_spec M.hosts
  beta_reduce
  generalize (ties M.R).choose = c at spec ⊢
  obtain ⟨s0, ties⟩ := spec
  have f0 : (0 : ℝ) < fdeg G.n := mod_cast Module.finrank_pos
  have large : _ ≤ (depthOf p c : ℝ) := Nat.le_ceil _
  refine ⟨depthOf p c, ?_⟩
  generalize depthOf p c = k at large ⊢
  intro V B r fixes pos h N Λ dom E times clears Φ z z' W e legs slant wide supportCondition u u0
  obtain ⟨fast, slow⟩ := mem k
  have poles := zerosOf_poles (f := f) (le := le_rfl) (𝓣 := 𝓣) (y := ⟨_, fast⟩) (y' := ⟨_, slow⟩) pos δ.above ⟨rfl, rfl⟩
  obtain rfl := Subtype.ext (poles.1.trans legs.1.symm); obtain rfl := Subtype.ext (poles.2.trans legs.2.symm)
  refine (suits k (Y := Y.flat) ⟨rfl, rfl⟩ slant wide supportCondition u u0).mono fun t => (·.mono ?_)
  intro b suited D g n n0 am on x T test rows shared count apart inf cell power Θ means
  obtain ⟨ray⟩ := suited n0 am on
  obtain ⟨κ, κ0, below⟩ := ((eventually_gt_atTop 0).and (show ∀ᶠ κ : ℕ in atTop, ∀ m, (M.hosts.banded p.zone).Below (κ / 2) m (cell.slow m) from
    let ⟨r, h⟩ := FormsAsCovers.Summit.Prime.Banded.exists_below cell; ((tendsto_natCast_atTop_atTop.atTop_div_const two_pos).eventually_ge_atTop r).mono fun _ l m x =>
      ⟨(h m x).1.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _)), (h m x).2.trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (Laurent.rank_le_one _)))⟩)).exists
  let host := E.host p.zone count apart Λ (M.group 𝕊.surface.F p.zone) fun _ => id
  let placing := h.placing N Λ dom (C := M.ground p.zone count apart) inf
  have one := eventually_tilings (W' := (selfLink 𝕊).base.counted) (D := tower.towerLevels.C) (E := E) (chainOf (selfLink 𝕊).base) (𝕊.target.square.full.holds.restrict le_rfl 𝓣') B' host placing rfl fixes'
    (fun j => (baseBands (low j)).order) s0 (ties p.zone) (fun j ψ prof ε pos => by
      obtain ⟨χ, a, b, ⟨x, mem, names⟩, tight⟩ := (low j).tight (twin 𝕊) (by simpa only [place_twin] using! isChains_link ..) twin_unit ψ prof ε pos
      refine ⟨_, _, a, b, ⟨_, mem, rfl⟩, (Total.Hom.refl 𝕊.T).mono_equation 𝕊.target.square.full 𝕊.target.square.full le_rfl 𝓣' (χ := χ)
        (by simpa only [← Grand.InvertibleMatrixClass.emb_comp, Total.sqMap_comp] using names), ?_⟩
      simp only [place_twin] at tight
      refine (congrArg (Summit.Cover.IsTight _ _ ψ ε · a b) (funext fun v => ?_)).mpr tight
      exact neg_eq_iff_eq_neg.2 (((Total.Hom.refl 𝕊.T).val_square _ _ 0 χ v).trans (by simp))) (Set.countable_singleton cell) (forall_eq.2 power)
  have two := Counted.aligned_le (eventually_all_divides (W := (selfLink 𝕊).base.counted) 𝕊.surface.moderate (𝕊.target.square.full.holds.restrict le_rfl 𝓣'))
  have three := eventually_joint (E := E) (W' := (selfLink 𝕊).base.counted) (𝕊.target.square.full.holds.restrict le_rfl 𝓣') B' host placing le_rfl pos times fixes halved
  obtain ⟨A', tilings, div, joint, base, f', link⟩ :=
    (one.and (Eventually.and two (three.and (((Total.Hom.refl 𝕊.T).eventually_flowed 𝕊.target.square.full 𝕊.target.square.full le_rfl B' pos).and ((selfLink 𝕊).eventually_hom A))))).exists
  obtain ⟨N'⟩ := nonempty_finerBase M pos base
  obtain ⟨𝒥, R, pencils⟩ := joint N'
  have := Joint.serves N' N
  obtain ⟨cost, cost', tied⟩ := Prime.Yoneda.exists_tiedOnGerms (host := host) (placing := placing) (ray := ray) pencils
    (fun off _ t => matched.exists_powerCell_comparison_data (D := tower.towerLevels.C) 𝒥 R link fixes rich big.nonneg δ.above ray (δ.isRoof_and_tsupport_and_eq k).1 off t fun j => ⟨_, Set.subset_iUnion 𝓥 (j, k), 
      (covers (j, k) D test).congr fun _ _ m => divisor_eq_of_under_eq twins m⟩)
    (areLegs_of_eq_zerosOf h N Λ dom (zerosOf_poles (f := f) (le := le_rfl) (𝓣 := 𝓣) pos δ.above ray.poles))
    rich (fun j => FormsAsCovers.Close.Recurrence.finiteDimensional_solutions _ (FormsAsCovers.Cover.Eqns.isChebotarev_onto 𝕊.frob.isChebotarev (tower.towerLevels.C j).onto)
      (FormsAsCovers.Close.lie_flow _ (tower.towerLevels.C j).lie)) (fun _ _ m => m.1) (fun _ => ((δ.cut.1.continuous.comp (Flow.continuous_pos _)).fun_pow _).const_mul _) κ0 ⟨s0, (ties p.zone 0).le⟩
    (fun v ne => by rw [(δ.isRoof_and_tsupport_and_eq k).2.2 _ (narrow v ne), ← div_le_iff₀' s0, ← div_le_iff₀' f0]; grw [le_ciSup (p.2.bddAbove_range_of_hasCompactSupport p.3) v, large]; linarith) (fun m γ γ0 =>
      ((tower.nested i).and (exhausts.eventually_twist p M.hosts ((M.hosts.banded p.zone).term cell m) (below m) (half_pos γ0))).mono fun j fine =>
        tilings 𝒥 R _ rfl (below m) (mul_div_cancel₀ _ two_ne_zero).le j (p.level_above level fine.1) ⟨_, half_lt_self γ0, fine.2⟩) means clears
  rw [show ray.y = ⟨_, fast⟩ from Subtype.ext ray.poles.1, show ray.y' = ⟨_, slow⟩ from Subtype.ext ray.poles.2] at tied
  exact ⟨_, _, _, 𝒥.plane Λ h dom R, _, _, cost, cost', pencils, 𝒥.isBoundedField Λ h dom R p.zone count apart inf div clears, tied, 𝒥.exists_line Λ h dom R⟩

end FormsAsCovers.Summit.Fibres.Finer
