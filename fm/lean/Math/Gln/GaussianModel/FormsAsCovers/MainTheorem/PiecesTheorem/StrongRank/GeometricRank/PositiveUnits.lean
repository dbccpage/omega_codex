import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayContainsDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.AdditionalUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.BaseAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.InvariantShapes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.SameConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ChoicesExist

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

section
variable {L₂ Ω : Lin} [World L₂] [GaussianFoundations.Sheaves L₂] [GaussianFoundations.Places L₂] [Tensor Ω] [Complete Ω] [Products Ω] {𝓡 : Integers.Realisation (absolute L) L₂} {k : SubField Ω} [Volume.Exact k] {σ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {F F' : CoverField L} [Summit.Closed.IsCover F] [Summit.Closed.IsCover F']

def HasDepthBound (H : ContainsCurveConstants 𝓡 k σ) (z : Zone (Weil L) G) (Γ : LanglandsGroupTheory.Labels W (Fld n)) (s : Set ((FormsAsCovers.Close.flow Γ → ℝ) × (ℕ → InvertibleMatrixClass F.Sq))) (c : ℝ) : Prop :=
  ∀ ⦃ψ x⦄ (m : ℕ), Profile ψ → 0 < ∫ y, ψ y → (m + 1 : ℝ) • z.ψ ≤ c • lifted Γ ψ → x ∈ s → ψ ≤ x.1 → H.Kills ((H.banded z).box m).ρ x.2

theorem HasDepthBound.above {H : ContainsCurveConstants 𝓡 k σ} {z : Zone (Weil L) G} {Γ : LanglandsGroupTheory.Labels W (Fld n)} {s c} (h : HasDepthBound (F := F) H z Γ s c) (le : F.field ≤ F'.field) :
    HasDepthBound H z Γ ((fun x => (x.1, (InvertibleMatrixClass.emb (sqMap le) <| x.2 ·))) '' s) c := by
  rintro ψ _ m prof pos under ⟨x, mem, rfl⟩ less γ γ0
  exact (h m prof pos under mem less γ γ0).mono fun i ⟨a, e, q, g, r, eq, rest⟩ => ⟨Auto.hom (sqMap le).toHom a, by rw [← InvertibleMatrixClass.emb_matrixClass, e], q, g, r, .trans (congrArg (· * _) (turned_sqMap σ le a)) eq, rest⟩

end

variable [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S : Surface L n}
  (T : Total 𝓖 𝓗 S) (full : T.IsFull)

open FormsAsCovers.Near FormsAsCovers.Near.Diagonal FormsAsCovers.Summit.Model FormsAsCovers.Summit.Model.Over in
set_option maxHeartbeats 1600000 in
theorem eventually_hasDepthBound {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ₀ : LanglandsGroupTheory.Labels W (Fld n)} {F : CoverField L} [Summit.Closed.IsCover F] (le : F.field ≤ S.F.field)
    (𝓣 : F.Two) {s : Set ((FormsAsCovers.Close.flow Λ₀ → ℝ) × (ℕ → InvertibleMatrixClass F.Sq))} {ι : Type} [Countable ι] {width place : ι → ℝ} {w : ι → T.P → ℝ}
    (above : ∀ i, Summit.Cover.IsAbove (fun ψ u => ∃ x χ, (ψ, x) ∈ s ∧ (∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x ·) (S.unit χ)) ∧
      u = fun p => extra (T.place p).2 χ) (width i) (place i) (w i)) : ∃ κ : ι → ℝ, (∀ i, 0 < κ i) ∧
    ∀ᶠ A in (T.toBase full).counted.aligned, ∀ {V} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {H : Marked _ (T.toBase full).counted} {ρ} (h : IsBase H B A),
      H.Scales (full.holds.restrict le 𝓣) ρ → (∀ s, Fixes B s) → ∀ {P : Type} [Limit.Divisors P] {d} {X : Model P d} {pull} {f : A.model.Lower X pull} {Y : X.Over} {π : P → T.P},
      (∀ χ, pull (fun p => extra (T.place p.1).2 χ) = fun p => extra (T.place (π p)).2 χ) →
      ∀ (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) {K₀} (low : ∀ v, Yoneda.poles H v ∈ Deg K₀) {M : (f.under Y).Mod K₀}
        {flat : Model.Over.Flat fun _ => M} (_ : (h.baseComparison U Λ low).Trivial flat), (h.baseComparison U Λ low).IsEven flat → ∀ {K} (dom : ∀ v, pull (Yoneda.poles H v) ∈ Deg K)
        {L₂ Ω : Lin} [World L₂] [GaussianFoundations.Sheaves L₂] [GaussianFoundations.Places L₂] [Tensor Ω] [Complete Ω] [Products Ω] {𝓡 : Integers.Realisation (absolute L) L₂} {k : SubField Ω} [Volume.Exact k]
        [Wild k] {σ} {hosts : ContainsCurveConstants 𝓡 k σ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {z : Zone (Weil L) G} {rows shared : Set Site}
        {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {𝓐 : ((hosts.banded z).ground count apart).Tame tripleUltrafilter} (host : Yoneda.Host 𝓐 Λ.exchange.toTwin)
        (p : Placing _ (h.baseComparison₂ U Λ dom)) {c ψ} (i), HasDepthBound hosts z Λ₀ s c →
      (∀ a, host.ψ (Bunch.incl (U.hom a)) = Laurent.OpHom.ofFEmb ((σ.comp (Closed.toClosure _)).comp (FormsAsCovers.Summit.turn _ (.log (ρ 0)) (.log (ρ 1)))) a) →
      Profile ψ → 0 < ∫ y, ψ y → (∀ y, 0 < ψ y → |(FormsAsCovers.Close.flow Λ₀).pos y - place i| ≤ width i) → z.ψ ≤ c • lifted Λ₀ ψ →
      (w i ∘ π ⊔ 0 ∈ Deg K ∧ -(w i ∘ π) ⊔ 0 ∈ Deg K → Sites.IsPositive (host.sites p) (w i ∘ π)) ∧
        ∀ β : ℕ, (∀ y, ψ y ≤ β * κ i) → ∀ cell m, (host.sites p).HasPoles cell m ((β * (m + 1)) • (w i ∘ π ⊔ 0)) := by
  choose κ κ0 good using above
  refine ⟨κ, κ0, ?_⟩
  choose x χ mem agree eq using fun j : ι × ℚ => good j.1 j.2 (fun y => if |(FormsAsCovers.Close.flow Λ₀).pos y - place j.1| ≤ width j.1 then j.2 * κ j.1 else 0) fun y => by split <;> simp_all
  filter_upwards [T.eventually_absorbs_all full le 𝓣 (x := fun j => (x j)⁻¹) (χ := (-χ ·)) fun j H m => by
    have k : S.isUnits.Agrees (χ j) fun i => Auto.hom (sqMap le).toHom (x j i).rep := fun H m => by simpa only [← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep] using agree j H m
    simpa only [Pi.inv_apply, ← map_inv, ← InvertibleMatrixClass.emb_matrixClass, matrixClass_inv, InvertibleMatrixClass.matrixClass_rep] using k.inv H m] with A absorbs
  intro V B H ρ h scales fixes P _ d X pull f Y π up U Λ K₀ low M flat R even K dom L₂ Ω _ _ _ _ _ _ 𝓡 k _ _ σ hosts G _ _ _ _ _ z rows shared count apart 𝓐 host p c ψ i ties same prof
    pos near under
  choose k ζ val mono poles using fun t => h.exists_poles (hosts := hosts) (z := z) scales fixes (absorbs (i, t)) U Λ low R even dom
  have value (t : ℚ) : pull ((T.toBase full).counted.val · (T.equation full (-χ (i, t)))) = (t : ℝ) • w i ∘ π :=
    .trans (congrArg pull (funext fun p => (T.val_square full ..).trans (by simp [extra]))) ((up (χ (i, t))).trans (congrArg (· ∘ π) (eq (i, t))).symm)
  obtain ⟨b, top⟩ := prof.continuous.bddAbove_range_of_hasCompactSupport prof.compact
  obtain ⟨β, β0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (κ0 i)).eventually_ge_atTop b)).exists
  have one : w i ∘ π = (X.val _ · (ζ 1)) := by rw [val, value]; simp
  refine (and_iff_right_of_imp fun deep deg => ⟨⟨_, _, one, fun t => (mono t).imp fun _ m => ⟨m.1, m.2, ?_⟩⟩, ⟨β, β0, deep β fun y => (top ⟨y, rfl⟩).trans big⟩, deg⟩).2
    fun β big cell m => poles (β * (m + 1) : ℕ) host p same ?_
    (ties (ψ := (m + 1 : ℝ) • ψ) m ⟨fun y => mul_nonneg (by positivity) (prof.1 y), prof.2.const_smul _, prof.3.mul_left⟩
      ((mul_pos m.cast_add_one_pos pos).trans_eq (MeasureTheory.integral_const_mul ..).symm) ?_ (mem _) fun y => ?_) cell
  · convert m.3 using 2; rw [val, value, one]; ext; simp [Val.map_rat]
  · rw [value, Rat.cast_natCast, Nat.cast_smul_eq_nsmul]; exact nsmul_le_nsmul_right le_sup_left _
  · rw [show lifted Λ₀ ((m + 1 : ℝ) • ψ) = (m + 1 : ℝ) • lifted Λ₀ ψ from 
      funext fun u => by simp only [lifted, Fast.extendedProfile, Function.extend, Function.comp_apply, Pi.smul_apply]; split <;> simp [mul_left_comm], smul_comm]
    exact smul_le_smul_of_nonneg_left under (by positivity)
  dsimp only [Pi.smul_apply, smul_eq_mul]; split
  · grw [big y]; push_cast; linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 (mt (near y) ‹_›))

open FormsAsCovers.Near FormsAsCovers.Near.Diagonal FormsAsCovers.Summit.Model FormsAsCovers.Summit.Model.Over in
set_option maxHeartbeats 1600000 in
theorem eventually_hasDepthBound_floor {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ₀ : LanglandsGroupTheory.Labels W (Fld n)} {F : CoverField L} [Summit.Closed.IsCover F] (le : F.field ≤ S.F.field)
    (𝓣 : F.Two) {s : Set ((FormsAsCovers.Close.flow Λ₀ → ℝ) × (ℕ → InvertibleMatrixClass F.Sq))} {ι : Type} [Countable ι] {width place : ι → ℝ} {w : ι → T.P → ℝ}
    (above : ∀ i, Summit.Cover.IsAbove (fun ψ u => ∃ x χ, (ψ, x) ∈ s ∧ (∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x ·) (S.unit χ)) ∧
      u = fun p => extra (T.place p).2 χ) (width i) (place i) (w i)) : ∃ κ : ι → ℝ, (∀ i, 0 < κ i) ∧
    ∀ᶠ A in (T.toBase full).counted.aligned, ∀ {V} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {H : Marked _ (T.toBase full).counted} {ρ} (h : IsBase H B A),
      H.Scales (full.holds.restrict le 𝓣) ρ → (∀ s, Fixes B s) → ∀ {K₀ : (convex _).Convex}, A.model.IsBig K₀ → (∀ v, Yoneda.poles H v ∈ Deg K₀) →
      ∀ {P : Type} [Limit.Divisors P] {d} {X : Model P d} {pull} {f : A.model.Lower X pull} {Y : X.Over} {π : P → T.P},
      (∀ χ, pull (fun p => extra (T.place p.1).2 χ) = fun p => extra (T.place (π p)).2 χ) → ∀ {j : Laurent.OpHom (Op (Grand.Far.Const L)) Y.flat.C} {home : ClosureSquareData j}
        (U : ConstantCompositum (toFn H f Y.flat)) (Λ : (thin U.change B).Layout) {K} (dom : ∀ v, pull (Yoneda.poles H v) ∈ Deg K) (E : home.CompositumEmbedding U.change) {G : Type} [Group G]
        [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable)
        (apart : Disjoint rows shared) (inf : rows.Infinite) {c ψ} (i), 
      HasDepthBound home.hosts z Λ₀ s c → E.s = .log (ρ 0) ∧ E.t = .log (ρ 1) →
      Profile ψ → 0 < ∫ y, ψ y → (∀ y, 0 < ψ y → |(FormsAsCovers.Close.flow Λ₀).pos y - place i| ≤ width i) → z.ψ ≤ c • lifted Λ₀ ψ →
      (w i ∘ π ⊔ 0 ∈ Deg K ∧ -(w i ∘ π) ⊔ 0 ∈ Deg K → Sites.IsPositive (h.sites U Λ dom E z count apart inf) (w i ∘ π)) ∧
        ∀ β : ℕ, (∀ y, ψ y ≤ β * κ i) → ∀ cell m, (h.sites U Λ dom E z count apart inf).HasPoles cell m ((β * (m + 1)) • (w i ∘ π ⊔ 0)) := by
  refine (T.eventually_hasDepthBound full le 𝓣 above).imp fun κ => .imp_right (·.mono fun A positive => ?_)
  intro V B H ρ h scales fixes K₀ big low P _ d X pull f Y π up j home U Λ K dom E G _ _ _ _ _ z rows shared count apart inf c ψ i ties flow
  obtain ⟨D, g, a, tidy⟩ := exists_tidy (Free.sheaf (f.under Y) (inv_pos.2 h.big) K₀)
  obtain ⟨_, γ, b, -⟩ := exists_tidy (Free.sheaf (f.under Y) one_pos K₀)
  obtain ⟨flat⟩ : Nonempty (Model.Over.Flat fun _ => D.M) := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (D.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  obtain ⟨line, even⟩ := (h.lowPencils U Λ low).isLine (E := D) flat big h.big tidy ((Yoneda.hasSectionRanks_sheaf _ _ K₀).of_iso g a.iso) fun p => by
    rw [(h.lowPencils U Λ low).vol_eq rfl ((Yoneda.hasSectionRanks_sheaf _ one_pos K₀).of_iso γ b.iso) p, mul_comm]; exact mul_inv_cancel_right₀ h.big.ne' _
  obtain ⟨R⟩ := line.nonempty_trivial (h.sites U Λ dom E z count apart inf).order
  exact positive h scales fixes up U Λ low R even dom (hosts := home.hosts) (E.host z count apart Λ (home.group _ z) fun _ => id) (h.placing U Λ dom inf) i ties
    (flow.1 ▸ flow.2 ▸ E.same)

end FormsAsCovers.Summit.Total

namespace FormsAsCovers.Summit.Prime.Strong
open Filter Summit.Main Yoneda FormsAsCovers.Powers
open FormsAsCovers.Close (flow)
open FormsAsCovers.Period.Over (extra)
open FormsAsCovers.Cover.ClassField (sqMap)

variable {G : Given} {C : Choices G}

theorem exists_profile (p : Weight C.Λ) (D : LieCover C.Λ) {s w c : ℝ} (w0 : 0 < w) (c0 : 0 < c) (narrow : ∀ v, p.ψ v ≠ 0 → |(flow C.Λ).pos v - s| ≤ w / 2) :
    ∃ ψ, Period.Profile ψ ∧ 0 < ∫ y, ψ y ∧ (∀ y, 0 < ψ y → |(flow D.labels).pos y - s| ≤ w) ∧ p.zone.ψ ≤ c • lifted D.labels ψ := by
  have d : (0 : ℝ) < Grand.fdeg G.n := mod_cast Module.finrank_pos
  obtain ⟨b, top⟩ := Continuous.bddAbove_range_of_hasCompactSupport (f := p.zone.ψ) p.continuous_lifted p.zone.profile.compact
  obtain ⟨M, M0, large⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (b / (c * Grand.fdeg G.n * (w / 2))))).exists
  let ψ (y : flow D.labels) := M * max (w - |(flow D.labels).pos y - s|) 0
  have near (y) (ne : ψ y ≠ 0) : |(flow D.labels).pos y - s| ≤ w := not_lt.1 fun l => ne (mul_eq_zero_of_right _ (max_eq_right (sub_nonpos.2 l.le)))
  have prof : Period.Profile ψ := ⟨fun _ => mul_nonneg M0.le (le_max_right ..), by fun_prop, .intro (Period.isCompact_abs_pos_sub_le w s) fun y => not_imp_comm.1 (near y)⟩
  refine ⟨ψ, prof, prof.2.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (flow D.labels).real s) prof.3 prof.1 (by simp [ψ, M0.ne', w0]), fun y l => near y l.ne', fun u => ?_⟩
  obtain z | z := eq_or_ne (p.zone.ψ u) 0
  · exact z.trans_le (mul_nonneg c0.le (mul_nonneg d.le (Function.extend_nonneg (f := ⇑(Period.Fast.incl D.labels)) (g := ψ) (e := 0) prof.1 le_rfl _)))
  have inside := narrow (p.graph ⟨u, subset_tsupport _ z⟩) (ne_of_eq_of_ne (padded_of (p.graph ⟨u, subset_tsupport _ z⟩)).symm (right_ne_zero_of_mul z))
  rw [Pi.smul_apply, p.lifted_graph ψ ⟨u, subset_tsupport _ z⟩]
  dsimp only [ψ, smul_eq_mul]
  grw [top ⟨u, rfl⟩, ← le_max_left, D.restricts.pos, inside, (div_le_iff₀ (by positivity)).1 large]; exact le_of_eq (by ring)

def ConcaveBand.IsPositive {s A 𝔽} [Summit.Closed.IsCover 𝔽] (b : ConcaveBand C s) (B : Term.Footing C.toScene A 𝔽) (w : ℝ) : Prop :=
  ∀ {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {H} {Y : C.top.Over} {i home} {Φ : Term.Floor (Y := Y.flat) (i := i) H f home 𝔽}, B.Flows (fun ρ => (.log (ρ 0), .log (ρ 1))) Φ →
  ∀ p : Weight C.Λ, (∀ v, p.ψ v ≠ 0 → |(flow C.Λ).pos v - s| ≤ w) → ∀ {rows shared : Set GaussianFoundations.Site} (count : (rows ∪ shared).Countable) (apart inf k),
    b.wanted k ∘ C.place 0 ⊔ 0 ∈ Deg H ∧ -(b.wanted k ∘ C.place 0) ⊔ 0 ∈ Deg H → Sites.IsPositive (Φ.sites p.zone count apart inf) (b.wanted k ∘ C.place 0)

def ConcaveBand.IsDeep {s A 𝔽} [Summit.Closed.IsCover 𝔽] (b : ConcaveBand C s) (B : Term.Footing C.toScene A 𝔽) (w : ℝ) : Prop :=
  ∃ β : ∀ ⦃K : Type⦄ [GaussianFoundations.Laurent.OpField K] ⦃i : GaussianFoundations.Laurent.OpHom (GaussianFoundations.Laurent.Op (Grand.Far.Const C.L)) K⦄, ClosureSquareData i → Weight C.Λ → ℕ,
  ∀ {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {H} {Y : C.top.Over} {i home} {Φ : Term.Floor (Y := Y.flat) (i := i) H f home 𝔽}, B.Flows (fun ρ => (.log (ρ 0), .log (ρ 1))) Φ →
  ∀ p : Weight C.Λ, (∀ v, p.ψ v ≠ 0 → |(flow C.Λ).pos v - s| ≤ w) → ∀ {rows shared : Set GaussianFoundations.Site} (count : (rows ∪ shared).Countable) (apart inf), ∀ k ≥ β home p, ∀ c m,
    (Φ.sites p.zone count apart inf).HasPoles c m ((k * (m + 1)) • (b.u ∘ C.place 0 ⊔ 0))

theorem pull_extra (χ) : C.base.pull (fun p => extra (C.T.place p.1).2 χ) = fun p => extra (C.T.place p).2 χ :=
  C.base.pull_eq (v := fun p => extra (C.T.place p).2 χ) fun p z => (val_equation χ p).symm.trans congr($(C.base.val_zero z) _)

end FormsAsCovers.Summit.Prime.Strong
