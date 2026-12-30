import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.BaseDegrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.TermHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.PolytopeDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.BaseAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayContainsDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.SquareMatrices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Yoneda Summit.Main Inner.Folding
open Grand.Limit (Divisors majorant)
open Robustness.Good (IsSolid tameSize)
open OpHom (ofFEmb)
open scoped Grand.Volume
local notation "Cvx" => Grand.Limit.IsConvex

namespace Term
variable {G : Given} (C : Choices G) {u : C.T.P → ℝ}

def solidCone : Strong.Cone C.T.P := ⟨⟨⟨⟨{u | IsSolid C u}, IsSolid.add⟩, IsSolid.zero⟩, fun t _ h => IsSolid.smul h t.2⟩, fun _ => IsSolid.convex, fun _ _ => IsSolid.sup⟩

def vertices := (Robustness.Good.exists_vertices C).choose

variable {C}

theorem isMixed_of_solid (h : IsSolid C u) : Strong.IsMixed C u := fun θ z => (h.2 θ z).imp fun _ => .imp_right fun l p => abs_le.2 <| by
  constructor <;> linarith only [l p, mul_le_mul_of_nonneg_left (Robustness.Good.tameSize_mem (C := C) p).2 z.le]

theorem solid_place (h : IsSolid C u) (i) : u ∘ C.place i = u ∘ C.place 0 := funext fun q => eq_of_forall_dist_le fun _ pos => by
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt pos (majorant (C.place i q) + majorant (C.place 0 q))
  obtain ⟨Δ, -, near⟩ := isMixed_of_solid h ε ε0
  have same : C.base.val (C.place i q) = C.base.val (C.place 0 q) := AddMonoidHom.ext fun ψ =>
    let ⟨φ, χ, e⟩ := C.T.exists_lowExp C.target.square.full ψ
    (e _).trans (.trans (congrArg₂ (fun (c : Grand.Chain _) y => c.val φ + FormsAsCovers.Period.Over.extra y χ) (C.T.det_twin _ i 0) (C.T.extra_twin _ i 0)) (e _).symm)
  exact (dist_triangle_right ..).trans ((add_le_add (same ▸ near (C.place i q)) (near (C.place 0 q))).trans (by linarith only [small]))

theorem _root_.FormsAsCovers.Summit.Prime.Strong.ConcaveBand.eventually_le {s} (b : Strong.ConcaveBand C s) : ∀ᶠ c : ℝ in atTop, ∀ l : ℕ, ∀ p ∈ Fibres.sharp C.pr,
    b.W p ≤ c * (C.bandData.B s p - l * C.fast p)⁺ + c * l * C.fast p := by
  obtain ⟨k, le⟩ := b.inside
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 0] with c large pos l p m
  rw [mul_assoc, ← mul_add]
  exact (le p m).trans (mul_le_mul large (sup_le (sub_le_iff_le_add.1 (le_posPart _)) (add_nonneg (posPart_nonneg _) (mul_nonneg l.cast_nonneg (Chain.z_nonneg _)))) (posPart_nonneg _) pos)

namespace Footing
variable [Summit.Closed.IsCover C.surface.F] {A : C.base.counted.Atlas} (B : Footing C.toScene A C.surface.F)

abbrev holds := C.holds.restrict B.le B.𝓣

def AbsorbsExponent : Prop := ∀ ψ ∈ vertices C, Term.AbsorbsExponent A B.holds ψ

variable (C) in
theorem eventually_stocked : ∀ᶠ A in C.base.counted.aligned, ∀ B : Footing C.toScene A C.surface.F, B.AbsorbsExponent := by
  have : Countable (vertices C) := (Robustness.Good.exists_vertices C).choose_spec.1
  have same {F : Powers.CoverField C.L} (X : F.Sq.Sub (Unit ⊕ Unit)) : FormsAsCovers.Cover.ClassField.sqMap (le_refl F.field) X = X := by
    have e {ι : Type} [Finite ι] (A : F.lin.Sub ι) : SubField.inclusion (le_refl F.field) A = A := F.incl.isometry.injective (by simp)
    exact Powers.CoverField.ext_legs _ (.id _) (by simp [e]) (by simp [e]) X
  have onto : Function.Surjective (ofFEmb (C.holds.restrict le_rfl C.surface.two).emb) := fun y => (C.target.square.full.surjective_square C.receives y).imp fun x =>
    .trans (Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact (congrArg (C.holds.emb ·) (same x.graph)).trans (graph_ofFEmb C.holds.emb x).symm))
  filter_upwards [Counted.aligned_le (eventually_countable_forall.2 fun ψ : vertices C => Term.eventually_stocked (W := C.base.counted) _ onto ψ.1)] with A h B ψ m
  exact h ⟨ψ, m⟩

variable {B} in
theorem Flows.undoes {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {H} {Y : C.top.Over} {i home} {Φ : Floor (Y := Y.flat) (i := i) H f home C.surface.F}
    (h : B.Flows (fun ρ => (.log (ρ 0), .log (ρ 1))) Φ) : Φ.Undoes B.holds := by
  obtain ⟨ρ, pos, _, _, _, _, _, rfl, e⟩ := h; exact ⟨B.fixes, ρ, scales_flow _ pos, e⟩

variable {B} (stock : B.AbsorbsExponent) (f : A.model.Lower C.top (C.base.pull · ∘ C.place 0))
include stock

theorem AbsorbsExponent.eventually_isBase : ∀ᶠ H : (convex _).Convex in Fibres.polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ {u} {a : ℝ} {Z : Deg H}, IsSolid C u → 0 < a → tameSize C ≤ a • u →
    Z.1 = u ∘ C.place 0 → ∀ t > (0 : ℝ), Robustness.Along.IsBase (Y := C.top.self) (t • Z) f (bareHom B.holds f).toRingHom.range (within A (vertices C)) := by
  have pulls {u} (c : Cvx u) : Cvx (u ∘ C.place 0) := C.lower.isPull.convex c
  filter_upwards [Term.eventually_isBase B.holds f stock (val := (C.base.val <| C.place 0 ·)) fun ψ _ => congrFun (Counted.Base.descends_unit (B := C.base) ψ).pull_eq _]
    with H key ⟨δ, δ0, large⟩ u a Z solid a0 low eq t t0
  have above {u} (c : Cvx u) : ∃ M > 0, ∀ p, u (C.place 0 p) ≤ M * H.1 p := let ⟨M, l⟩ := Divisors.exists_le (pulls c)
    ⟨max 1 M * δ⁻¹, by positivity, fun p => ((le_of_abs_le (l p)).trans
      (mul_le_mul le_sup_right ((le_inv_mul_iff₀ δ0).2 (large p)) (Limit.majorant_pos p).le (zero_le_one.trans le_sup_left))).trans (mul_assoc ..).ge⟩
  replace eq : (t • Z).1 = (t • u) ∘ C.place 0 := congrArg (t • ·) eq
  replace low : tameSize C ≤ (a / t) • t • u := by rwa [smul_smul, div_mul_cancel₀ _ t0.ne']
  replace solid := solid.smul t0.le; replace a0 := div_pos a0 t0
  have s0 (p) := (Robustness.Good.tameSize_mem (C := C) p).1
  refine key ?_ ?_ (fun ψ => ?_) (fun θ z => ?_) <;> rw [eq]
  · exact pulls solid.1
  · exact (above solid.1).imp fun M ⟨z, l⟩ => ⟨z, fun _ => nonneg_of_mul_nonneg_right ((s0 _).trans (low _)) a0, l⟩
  · obtain ⟨M, l⟩ := (C.T.isTame C.target.square.full).bound ψ
    exact ⟨|M| * (a / t), fun p => ((le_of_abs_le (l _)).trans (mul_le_mul (le_abs_self M) (low _) (s0 _) (abs_nonneg M))).trans (mul_assoc ..).ge⟩
  obtain ⟨M, M0, l⟩ := above Divisors.majorant_mem
  exact ((Robustness.Good.exists_vertices C).choose_spec.2 solid a0 low _ (div_pos z M0)).imp fun s k p => (k (C.place 0 p)).imp_right <| .imp fun _ => .imp_right fun k =>
    k.trans (add_le_add le_rfl (by grw [l p, ← mul_assoc, div_mul_cancel₀ _ M0.ne']))

end Footing
end Term
end FormsAsCovers.Summit.Prime
