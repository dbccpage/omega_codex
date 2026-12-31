import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.QuotientPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.OpenUnitPole
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.SubquotientBrackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RationalPositionBand

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Powers FormsAsCovers.Near Model Model.Over Yoneda Robustness.Link.Wide
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {o h z W Φ : Deg H} {ω : Windows}

section
variable {M : Y.Mod H} {Z : Products.GradedSubmodules M} {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {Ξ : Exchange Y.C F} {T : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A}

theorem isOpen_base {L : Flat fun _ => M} {ν : Deg H → ℕ} (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (ν a)) : Sites.IsOpen (T.deg 1) R :=
  ⟨T.isConvex zero_le_one, T.nonneg zero_le_one, fun c m a k =>
    let ⟨_, x, y⟩ := Sites.exists_inverse R c m (r := 1) (Sites.joins_one (b := a + T.deg 1) Y k (k.add (T.isConvex zero_le_one)) (le_add_of_nonneg_right (T.nonneg zero_le_one))) (by simp; rfl)
    ⟨(congrArg Mx.rk x).ge.trans (Mx.rk_mul_le_right ..), (congrArg Mx.rk y).ge.trans (Mx.rk_mul_le_left ..)⟩⟩

structure RegularPieceModule (V : Piece N Z ω o h n) (j : Y.C →ₒ B.E) where
  {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ}
  R (a : Deg H) : Cvx a.1 → N.Row L (a + o) (ν a)
  π : (Sites.inner R).Map V.inner
  eq : E.M = V.bed
  bed : Sites.IsBaseLattice R
  full (c : B.Cell tripleUltrafilter) (m : ℕ) {a : Deg H} : Cvx a.1 → Mx.rk (V.inner.on c m a a 1) ≤ Mx.rk ((π.app a).map (c.loc m <| A.ι ·))
  regular : (Sites.inner R).genericCone.IsRegular
  based : (Sites.inner R).IsBased j
  off (x : Up F) : Lies B.rowsᶜ (N.Φ (QuaternionForms.move T.free x))
  matrix : ∃ f : E.M ⟶ V.Q, (∀ a, Function.Surjective (f.app a)) ∧ ∀ (a : Deg H) (k : Cvx a.1), ∃ Z, NearSectionPair.IsMatrix f (R a k).1.1 (V.R a k).1.1 Z ∧
    (π.app a).map A.ι = ((V.R a k).U.map (emb _ (Up F)) * Z * (R a k).V.map (emb _ (Up F))).map N.Φ

variable {V : Piece N Z ω o h n} {j : Y.C →ₒ B.E}

variable (V) in
abbrev Piece.window (k : ω.Idx) : Prime.Window Y H d := ⟨ω.stride k • h, (Y.all.of (ω.stride k • h) <| V.x k ·), fun _ => Tests.Filtration.of_mem ..⟩

namespace RegularPieceModule
variable (Λ : RegularPieceModule V j) {𝓑 : ∀ k, Submodule ℚ (X.E k)} {β : ℕ}

abbrev inner := Sites.inner Λ.R

theorem isLean (mono : ∀ k, ∀ φ ∈ 𝓑 k, ∃ x, T.IsMonomial φ x) : Λ.inner.IsLean 𝓑 :=
  have := Λ.E.plain.space; Sites.isLean Λ.R Λ.E.regular Λ.bed.cvx Λ.bed.big Λ.bed.thick Λ.regular Λ.off mono

theorem suited (c : B.Cell tripleUltrafilter) (suit : Sites.IsSuited z W Φ Λ.R β) (lean : Λ.inner.IsLean 𝓑) {Ψ : Deg H} (on : OnBase 𝓑 Ψ) (cv : Cvx Ψ.1 ∧ 0 ≤ Ψ.1)
    (base : ∃ r : ℕ, X.Effective ↑(r • T.deg 1 - Ψ)) : Sites.IsSuited z W (Φ + Ψ) Λ.R β := by
  obtain ⟨⟨r, a⟩, s, b⟩ := And.intro suit.base base
  exact suit.add cv (fun x p => (Sites.exists_pole c Λ.R lean (on.smul p) (Divisors.smul_mem p cv.1)).elim fun _ => Inner.exists_unit _)
    ⟨r + s, by rw [add_nsmul, add_sub_add_comm]; exact a.add b⟩

set_option maxHeartbeats 1600000 in
theorem exists_term [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (c : B.Cell tripleUltrafilter) {p : V.inner.Poles N.splits}
    (poles : ∀ {u y}, (Λ.inner.allPoles N.splits).Mem u y → IsUnit y.1 → (∃ m : ℕ, X.Effective ↑(T.deg (m, m) - u)) → p.Mem u y) {t L₀} (le : Generic.IsBounded Y z W t L₀)
    (natural : ∀ (b : ℕ) ⦃g⦄, Transport.IsAmple (Y.all.rich H) g → Generic.IsNatural (Y.all.rich H) (Generic.kind Y z (b • W)) g t)
    (am : Transport.IsAmple (Y.all.rich H) (ω.step • h)) (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ (ω.step • h).1) (cv : Cvx h.1) (cz : Cvx z.1) (z0 : 0 ≤ z.1) {k w : ℕ}
    (rows : ∀ m ∈ Finset.Icc 1 w, ∃ i, ω.start i = m * ω.step + k) : ∃ l > (0 : ℝ), ∀ {m Φ β} [NeZero m], Generic.reach d ≤ m → Sites.IsSuited z W Φ Λ.R β →
      ∃ (Θ : Strong.Ray Y H m) (S : Inner.Folding.Term (𝔸 := V.window) (g := (ω.first · • h)) V.G p Λ.inner j Θ w), (S.tuple = V.plain p ∧ S.o = k • h ∧ S.π = Λ.π) ∧
        (Θ.𝔹 = V.axes.𝔸 ∧ Θ.z = z ∧ Θ.W = W ∧ Θ.Φ = Φ ∧ Θ.β = β) ∧ ∀ (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] (E : (Y.all.axes H).Mod R), Θ.D.t E = l⁻¹ * t E := by
  refine (le.exists_ray natural V.axes am eff cz z0).imp fun l => .imp_right fun ray m Φ β _ wide suit => ?_
  obtain ⟨y, unit, pole⟩ := one_smul ℝ (Φ - z) ▸ suit.rest ⟨c⟩ 1 zero_le_one
  have all := suit.suits Λ.regular c pole
  obtain ⟨Θ, ⟨axes, rfl, rfl, rfl, rfl, rfl⟩, test⟩ := ray β wide suit.dom suit.unit.2 all.pole.1.1 ⟨unit, pole.2.1⟩
  have low {u : Deg H} (l : u.1 ≤ Θ.Φ.1) : ∃ m : ℕ, X.Effective ↑(T.deg (m, m) - u) := suit.base.imp fun r e => by
    rw [show ((r, r) : ℝ × ℝ) = r • 1 by simp [Prod.ext_iff], map_nsmul]; exact e.mono (sub_le_sub_left l _)
  replace unit := unit.map (Subring.subtype _)
  refine ⟨Θ, ⟨V.x, fun k i => Tests.Filtration.value_of (V.x_mem k i), k • h, (convex P).Convex.nsmul_mem cv k, fun m i => ?_,
    ⟨poles all.pole.1 unit (low le_rfl), poles all.unit.1 isUnit_one (low Θ.le.2), poles pole unit (low (sub_le_self _ z0))⟩, suit.isReady c Λ.regular Λ.based pole, Λ.π, rfl, Λ.full⟩,
    ⟨rfl, rfl, rfl⟩, ⟨axes, rfl, rfl, rfl, rfl⟩, test⟩
  obtain ⟨i, e⟩ := rows m i
  rw [axes]
  refine ⟨.inl i, by rw [V.axes.deg, smul_smul, ← add_nsmul, ← e]; rfl, (Prime.Window.mk.injEq ..).mpr ⟨V.axes.deg.symm, funext fun j => congr(($V.axes.cen j).1).symm⟩⟩

end RegularPieceModule
end

variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M} {L : Lin} [World L] [Arith L] {𝓦 : Counted P₀} {A : 𝓦.Atlas} {pull : (P₀ → ℝ) → P → ℝ}
  {i : Op (Far.Const L) →ₒ Y.flat.C} {f : A.model.Lower X pull} {home : ClosureSquareData i} {F : CoverField L} [Closed.IsCover F] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] {ζ : Zone (Weil L) G} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {K : (convex P₀).Convex}

set_option maxHeartbeats 1600000 in
theorem Floor.nonempty_closed_plain_image (Φ : Floor H f home F) (V : Piece (Φ.sites ζ count apart inf) Z ω o h n) (halves : HasHalves Φ.flowed Φ.B A) (wide : A.model.IsBig K)
    (low : ∀ v, poles Φ.flowed v ∈ Deg K) (big : X.IsBig H) (high : Cvx (o - Φ.baseComparison₃.deg 1).1) : Nonempty (RegularPieceModule V ((emb (Bunch Y.flat.C) (Op home.Ω)).comp Bunch.incl)) := by
  obtain ⟨E, _, _, R, π, eq, bed, matrix, full⟩ := V.exists_module_rk_inner_le big (Φ.base.hasPencils Φ.U Φ.Λ Φ.dom) high (Φ.guest.isDeep Φ.Λ ζ count apart _)
    ⟨by simpa [axis] using Φ.base.isPencil Φ.U Φ.Λ Φ.dom Y.flat.flat 0 one_pos, by simpa [axis] using Φ.base.isPencil Φ.U Φ.Λ Φ.dom Y.flat.flat 1 one_pos⟩
  obtain ⟨Γ, -⟩ := Φ.base.exists_plane Φ.dom Φ.U Φ.Λ rfl wide low halves (Φ.sites ζ count apart inf).order
  exact ⟨R, π, eq, bed, full, Sites.isRegular Γ R (Φ.base.clears Φ.U Φ.Λ Φ.dom low) E.regular bed.cvx,
    (congrArg _ (DFunLike.ext _ _ fun _ => Φ.guest.const _)).mp (Host.isBased ..), Host.lies_free _ _, matrix⟩

end Prime.Term

namespace Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open scoped Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) (full : T.IsFull)

open FormsAsCovers.Near FormsAsCovers.Near.Diagonal FormsAsCovers.Summit.Model FormsAsCovers.Summit.Model.Over in
set_option maxHeartbeats 1600000 in
theorem eventually_floor {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ₀ : LanglandsGroupTheory.Labels W (Fld n)} {F : CoverField L} [Summit.Closed.IsCover F] (le : F.field ≤ S.F.field)
    (𝓣 : F.Two) {s : Set ((FormsAsCovers.Close.flow Λ₀ → ℝ) × (ℕ → InvertibleMatrixClass F.Sq))} {ι : Type} [Countable ι] {width place : ι → ℝ} {w : ι → T.P → ℝ}
    (above : ∀ i, Summit.Cover.IsAbove (fun ψ u => ∃ x χ, (ψ, x) ∈ s ∧ (∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x ·) (S.unit χ)) ∧
      u = fun p => extra (T.place p).2 χ) (width i) (place i) (w i)) :
    ∀ᶠ A in (T.toBase full).counted.aligned, ∀ {V} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {H : Marked _ (T.toBase full).counted} {ρ} (h : IsBase H B A),
      H.Scales (full.holds.restrict le 𝓣) ρ → (∀ s, Fixes B s) → ∀ {K₀ : (convex _).Convex}, A.model.IsBig K₀ → (∀ v, Yoneda.poles H v ∈ Deg K₀) →
      ∀ {P : Type} [Limit.Divisors P] {d} {X : Model P d} {pull} {f : A.model.Lower X pull} {Y : X.Over} {π : P → T.P},
      (∀ χ, pull (fun p => extra (T.place p.1).2 χ) = fun p => extra (T.place (π p)).2 χ) → ∀ {j : Laurent.OpHom (Op (Grand.Far.Const L)) Y.flat.C} {home : ClosureSquareData j}
        (U : ConstantCompositum (toFn H f Y.flat)) (Λ : (thin U.change B).Layout) {K} (dom : ∀ v, pull (Yoneda.poles H v) ∈ Deg K) (E : home.CompositumEmbedding U.change) {G : Type} [Group G]
        [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable)
        (apart : Disjoint rows shared) (inf : rows.Infinite) {c ψ} (i), 
      (∃ (𝓢 : F.Two) (V : _) (B : FormsAsCovers.Near.Diagonal.Base 𝓢 V), home.hosts.BandEquationsMatch z B Λ₀ s c) → E.s = .log (ρ 0) ∧ E.t = .log (ρ 1) →
      Profile ψ → 0 < ∫ y, ψ y → (∀ y, 0 < ψ y → |(FormsAsCovers.Close.flow Λ₀).pos y - place i| ≤ width i) → z.ψ ≤ c • lifted Λ₀ ψ →
      w i ∘ π ⊔ 0 ∈ Deg K ∧ -(w i ∘ π) ⊔ 0 ∈ Deg K → Sites.IsPositive (h.sites U Λ dom E z count apart inf) (w i ∘ π) := by
  filter_upwards [T.eventually_positive full le 𝓣 above] with A positive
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
