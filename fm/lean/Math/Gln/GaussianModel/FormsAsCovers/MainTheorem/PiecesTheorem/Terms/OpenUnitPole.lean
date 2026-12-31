import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.RoundPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Pencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Spans

noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Powers Model Model.Over Yoneda
open Grand.Limit (Divisors)

variable {P P₀ : Type} [Divisors P] [FormsAsCovers.Graph.Meets 1 P₀] {d n : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {o h : Deg H} {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows}
  {L : Lin} [World L] [Arith L] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {i : Op (Far.Const L) →ₒ Y.flat.C} {f : A.model.Lower X pull} {home : ClosureSquareData i} {F : CoverField L}
  [Closed.IsCover F] (Φ : Floor H f home F) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {z : Zone (Weil L) G} {rows shared : Set Site}
  {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {K : (convex P₀).Convex}

theorem Floor.thin (three : 2 < d) (cv : Limit.IsConvex h.1) (pos : 0 < X.vol h) (v) {U : P → ℝ} (c : Limit.IsConvex U) : ∃ p, (Φ.baseComparison₃.deg v).1 p < U p + h.1 p :=
  (Φ.base.hasLegs Φ.U Φ.Λ Φ.dom).exists_lt three c cv pos v

theorem Floor.broad (three : 2 < d) (cv : Limit.IsConvex h.1) (pos : 0 < X.vol h) {m : ℕ} {u : Deg H} {U : P → ℝ} (k : X.Effective ↑(Φ.baseComparison₃.deg (m, m) - u)) (c : Limit.IsConvex U) :
    ∃ p, u.1 p < U p + h.1 p := by
  by_contra! le
  have top := Φ.baseComparison₃.isConvex (v := (m, m)) (and_self_iff.2 m.cast_nonneg)
  have e : X.Effective ((Φ.baseComparison₃.deg (m, m)).1 - h.1) := (k.add (.of_convex c)).mono fun p => by
    simp only [Pi.add_apply, Submodule.coe_sub, Pi.sub_apply]; linarith only [le p]
  simpa using Φ.thin three top (pos.trans_le (e.vol_le cv top)) (m, m) .zero

omit [Closed.IsCover F] in
theorem poles_flow (H : Marked F W) {ρ : Fin 2 → ℚ} (pos : ∀ j, 0 ≤ ρ j) (v : ℝ × ℝ) : poles (H.flow ρ) v = poles H (v.1 * ρ 0, v.2 * ρ 1) := funext fun p => by
  simp only [poles, Marked.flow, map_rat_smul, Rat.smul_def, mul_assoc, mul_max_of_nonneg _ _ (Rat.cast_nonneg (K := ℝ) |>.2 (pos _)), mul_zero]

set_option maxHeartbeats 800000 in
include z count apart inf in
theorem Floor.exists_pencils (halves : HasHalves Φ.flowed Φ.B A) (big : A.model.IsBig K) (low : ∀ v, poles Φ.flowed v ∈ Deg K) :
    ∃ (Ω : Type) (_ : OpField Ω) (φ : Φ.U.F →ₒ Ω) (W : Yoneda.Plane Φ.Λ.exchange φ Φ.baseComparison₃.reserved), W.HasPencils := by
  have k := Φ.base.lowPencils Φ.U Φ.Λ low
  have base : 0 < A.model.vol ((Φ.base.baseComparison Φ.U Φ.Λ low).deg 1) := Φ.base.big
  obtain ⟨E, g, a, tidy⟩ := exists_tidy (Free.sheaf (f.under Y) (inv_pos.2 base) K)
  obtain ⟨flat⟩ : Nonempty (Flat fun _ => E.M) := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (E.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  obtain ⟨line, even⟩ := k.isLine flat big base tidy ((Yoneda.hasSectionRanks_sheaf _ (inv_pos.2 base) K).of_iso g a.iso) fun p => by
    rw [k.vol_eq rfl (Yoneda.hasSectionRanks_sheaf (f.under Y) one_pos K) p]; field_simp
  obtain ⟨R⟩ := line.nonempty_trivial (Φ.sites z count apart inf).order
  exact ⟨_, _, _, R.plane even, Φ.base.plane_hasPencils Φ.U Φ.Λ Φ.dom low halves R even⟩

set_option maxHeartbeats 800000 in
theorem Floor.hasAdmissiblePoles_of_unit_pole (V : Piece (Φ.sites z count apart inf) Z ω o h n) (c) (halves : HasHalves Φ.flowed Φ.B A) (big : A.model.IsBig K) (low : ∀ v, poles Φ.flowed v ∈ Deg K) (three : 2 < d)
    (cv : Limit.IsConvex h.1) (pos : 0 < X.vol h) (high : Limit.IsConvex (o - Φ.baseComparison₃.deg 1).1) (liftingCondition : IsFed M) (unit : (Sites.poles c V.R).Mem (Φ.baseComparison₃.deg 1) 1)
    {p : V.inner.Poles (Φ.sites z count apart inf).splits} (le : ∀ {u y}, (Sites.basePoles (R := V.R) c).Mem u y → p.Mem u y)
    (back : ∀ {u y}, p.Mem u y → IsUnit y.1 ∧ ∃ m : ℕ, X.Effective ↑(Φ.baseComparison₃.deg (m, m) - u)) :
    V.HasAdmissiblePoles p := by
  have k := Φ.base.lowPencils Φ.U Φ.Λ low
  have base : 0 < A.model.vol ((Φ.base.baseComparison Φ.U Φ.Λ low).deg 1) := Φ.base.big
  obtain ⟨E, g, a, tidy⟩ := exists_tidy (Free.sheaf (f.under Y) (inv_pos.2 base) K)
  obtain ⟨flat⟩ : Nonempty (Flat fun _ => E.M) := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (E.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  obtain ⟨line, even⟩ := k.isLine flat big base tidy ((Yoneda.hasSectionRanks_sheaf _ (inv_pos.2 base) K).of_iso g a.iso) fun p => by
    rw [k.vol_eq rfl (Yoneda.hasSectionRanks_sheaf (f.under Y) one_pos K) p]; field_simp
  obtain ⟨R⟩ := line.nonempty_trivial (Φ.sites z count apart inf).order
  have spans : Sites.IsSpanning (Φ.sites z count apart inf) (R.plane even) V.Q o := ⟨Φ.base.plane_hasPencils Φ.U Φ.Λ Φ.dom low halves R even, Φ.base.clears Φ.U Φ.Λ Φ.dom low, Φ.base.hasLegs Φ.U Φ.Λ Φ.dom,
    fun few l => by apply IsBase.lies_Φ <;> assumption, V.taut.thick, (liftingCondition.quot Z).multiple V.multiple V.taut.1, fun a => have := V.taut.space a; inferInstance, high⟩
  refine (V.hasAdmissiblePoles_basePoles c spans unit cv (Φ.thin three cv pos)).extend (fun m => ⟨m.1.2, m.1.1.2⟩) le
    (fun m => ⟨⟨?_, rfl⟩, 0, _, .zero, (zero_add _).le⟩) back cv (fun k _ => (back k).2.elim fun _ => Φ.broad three cv pos) spans
  rw [show ((m, m) : ℝ × ℝ) = m • 1 by simp [Prod.ext_iff], map_nsmul]; exact unit.1.nsmul m

end FormsAsCovers.Summit.Prime.Term
