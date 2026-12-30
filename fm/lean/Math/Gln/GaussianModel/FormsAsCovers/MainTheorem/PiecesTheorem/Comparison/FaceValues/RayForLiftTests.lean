import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.ValueOnRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.LiftTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.CommonRay

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open scoped Grand.Volume
open FormsAsCovers.Summit.Prime.Term (Floor Piece RegularPieceModule Windows)
open RamanujanBound (BigLength)
local notation "Cvx" => Grand.Limit.IsConvex

variable {G : Main.Given} (C : Main.Choices G) [C.HasGrids] (s : ℝ) (a : Fin 2 → FormsAsCovers.Summit.Main.Choices.signs)

set_option maxHeartbeats 3200000 in
theorem eventually_lent : ∀ᶠ H : (Summit.convex C.Top).Convex in polars C.Top, (∃ δ > (0 : ℝ), δ • Limit.majorant ≤ H.1) → ∀ {A : C.base.counted.Atlas}
    {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {Y : C.top.Over} {i} {home : ClosureSquareData i} {Φ : Floor (Y := Y.flat) H f home C.surface.F} {p : Prime.Weight C.Λ} {rows shared : Set Site}
    {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {c h : Deg H} {r n : ℕ}
    {V : Piece (Φ.sites p.zone count apart inf) Z ω c h r} {j} {Λ : RegularPieceModule V j} (aim : Λ.AdaptedRay n) {u v x y β k},
    aim.Θ.z.1 = C.fast ∘ C.place 0 → aim.Θ.W.1 = (C.bandData.B s ∘ C.place 0)⁺ → aim.Clears → FibreRefinement.IsPencilRay Φ.baseComparison₃ aim.Ξ.ray u v → PowerCellFormulaAt C s a k Φ p u v x y aim.Θ.z aim.Θ.W aim.Θ.Φ β →
    Sites.IsSuited aim.Θ.z aim.Θ.W aim.Θ.Φ Λ.R β → (∀ x, j x ∈ (home.ground p.zone count apart).consts) →
    ∀ {t : Summit.Generic.Test (C.top.self.all.axes H)} {o g : Deg H} {l : ℝ} {N : ℕ}, IsGroundTest C s a aim.Θ.z t k →
    Transport.IsAmple (Y.flat.all.rich H) g → (∃ δ > (0 : ℝ), δ • H.1 ≤ g.1) → 0 < C.top.vol g → 0 < l → Summit.Generic.reach C.dim ≤ N →
    (∀ (b : ℕ) e, Cvx (e - g).1 → ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.flat.all.axes H).Mod R}, (Summit.Generic.kind Y.flat aim.Θ.z (b • aim.Θ.W)).Has e E →
      |t.shifted Y.flat o E| ≤ l * Transport.size e E) →
    ∀ cell : (home.ground p.zone count apart).Cell tripleUltrafilter, cell.IsPower →
      ∀ {θ : ℕ → ℕ → Transport.Test H}, (∀ m j χ, θ m j χ = fdeg G.n * x * y * MeasureTheory.integral ((home.hosts.banded p.zone).length (cell.slow m)) fun v =>
        letI y := (C.tower.towerLevels.C j).q (p.graph v); l⁻¹ * cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ y) ^ (factorConditions C s a k).factors.length *
          C.density a k j H (Products.Rough.shift o χ) y) →
      aim.IsLent (home.inner C.surface.F p.zone count apart) cell u v g β N (t.shifted Y.flat o) l θ := by
  refine (eventually_above C s a).mono ?_
  intro H above large A f Y i home Φ p rows shared count apart inf M Z ω c h r n V j Λ aim u v x y β k ez eW clears own owns suit consts t o g l N test am eff vol l0 wide le cell power θ formula
  obtain ⟨natural, linear⟩ := above large Y.flat o ez eW test
  have unit (b : ℕ) (e) (cv : Cvx (e - g).1) :
      Prime.Lift.IsUnitTest (Y.flat.all.rich H) (Summit.Generic.kind Y.flat aim.Θ.z (b • aim.Θ.W)) e fun _ _ _ _ E => l⁻¹ * t.shifted Y.flat o E :=
    ⟨(natural b (am.imp fun δ => .imp_right fun k => sub_add_sub_cancel e g _ ▸ add_mem cv k)).smul (inv_pos.2 l0), fun has => by
      rw [abs_mul, abs_of_pos (inv_pos.2 l0), inv_mul_le_iff₀ l0]; exact le b e cv has⟩
  obtain ⟨Θ, ⟨eg, eβ, eq⟩, lends⟩ := clears.exists_ray own cell wide suit (ez ▸ (Summit.Near.Top.plus_legs C).1.1) am eff (by omega) vol unit
  have on := Θ.on
  rw [lends.same.1, lends.same.2.1, lends.same.2.2.1, eβ] at on
  have same (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.flat.all.axes H).Mod R) : Θ.D.t E = l⁻¹ * t.shifted Y.flat o E := by rw [eq]
  have tied := (owns (D := Θ.D) ((Summit.Generic.reach_pos _).trans_le wide) Θ.ample.1 on (linear Θ.D l0.ne' (fun m => ⟨_, on.kind m⟩) same)).2 count apart inf cell power formula
  obtain ⟨val, -, const⟩ := home.inner_spec (F' := C.surface.F) p.zone count apart
  have alg : Algebra ℚ (Op (home.inner C.surface.F p.zone count apart).L) := FormsAsCovers.Graph.JointVariety.ratAlgebra <|
    (RingEquiv.ofLeftInverse (f := (home.inner C.surface.F p.zone count apart).ι.toRingHom) (Function.leftInverse_invFun (home.inner _ p.zone count apart).ι.injective)).symm.toRingHom.comp <|
      (((UltraPower.diag tripleUltrafilter).comp j).toRingHom.comp (algebraMap ℚ Y.flat.C)).codRestrict _ fun x => const _ fun _ => consts (algebraMap ℚ Y.flat.C x)
  have fit : FibreRefinement.AllFit c Φ.baseComparison₃ := by
    obtain ⟨_, _, _, Γ, _, _, _, _, pencils, -⟩ := tied
    obtain ⟨-, _, _, slow⟩ : Summit.Generic.IsPencil Y.flat.flat (Φ.baseComparison₃.deg (0, 1)) := by simpa [axis] using Φ.base.isPencil Φ.U Φ.Λ Φ.dom Y.flat.flat 1 one_pos
    have := FibreRefinement.allFit Γ (Φ.sites p.zone count apart inf) (Φ.base.hasPencils Φ.U Φ.Λ Φ.dom) pencils (isLeg_deg_fst_and_snd Φ.base Φ.U Φ.Λ Φ.dom) Λ.bed.big slow Λ.bed.base
    exact this
  refine ⟨l0, ⟨⟨alg⟩, _, val⟩, consts, fit, Θ, ⟨eg, eβ, same⟩, lends, fun m => ?_, tied⟩
  rw [eq, on.kind, on.degree, eg]
  exact unit _ _ (by rw [add_sub_cancel_left]; exact nsmul_mem suit.dom.nef _)

end FormsAsCovers.Summit.Fibres.Finer
