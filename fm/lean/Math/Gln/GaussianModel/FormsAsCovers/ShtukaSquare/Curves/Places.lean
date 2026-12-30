import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Defs
import Gln.GaussianModel.AllRanks.Values.CommonBase
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand Grand.Value

section
open Analysis
open MeasureTheory Filter Topology Set 𝔸
open Chain (Loose Radii Side)
variable {n : ℕ} {E G : Test (Fin n) ℝ →ₗ[ℝ] ℝ} {B : Test (Fin n) ℝ}
variable [NeZero n]

theorem exists_chain_green_eq_of_tested {c : Loose n} (t : AdmissibleBump c.fwd.green G B) (g : IsOrder G) : ∃ d : Chain n, d.fwd.green = c.fwd.green ∧ ∀ φ, d.val φ = G φ.val := by
  let d := c.toChain (c.begins.tempered (t.grows_first g)) (c.begins'.tempered (t.grows g.cont))
  have k := g.cont.sub (T := d.G) fun _ => d.exists_abs_G_le
  obtain ⟨κ, h⟩ := t.exists_const (E := G - d.G) g (fun _ _ _ => ⟨_, k, fun _ _ => rfl⟩) fun f o z => by
    rw [LinearMap.sub_apply, sub_sub_cancel]; exact d.tendsto_G ⟨f, o.2.self_of_nhds, z⟩
  obtain ⟨C, -, l⟩ := Test.norm_integral_le (Fin n) ℝ
  have m : Cont (ι := Fin n) (κ • Test.mass) := fun _ => Test.BoundedAt.of_gauge fun f => (norm_mul_le_of_le (a₁ := κ) le_rfl (l f)).trans_eq (mul_assoc ..).symm
  refine ⟨d, rfl, fun φ => .symm ?_⟩
  simpa [sub_eq_zero] using (k.sub m).origin (fun f o => sub_eq_zero.2 (h f o)) (fun φ => by
    have : d.G (Chain.shrink 2 φ.val) = _ := tendsto_nhds_unique (d.tendsto_G (halve φ))
      (((d.tendsto_G φ).comp ((d.fwd.scale 2).tendsto_atBot.prodMap (d.fwd.scale 2).tendsto_atTop)).congr fun _ => (green_shrink ..).symm)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, this, g.shrink, mass_shrink two_ne_zero]) φ

end

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Filter Topology MeasureTheory

theorem exists_linked (n : ℕ) [NeZero n] : ∃ t : Set (Linked n), t.Countable ∧ ∀ {E : Type} [VField E] (A : Maass.Curve (lin E) (FarGroup n) (FarGroup n)) [A.IsLine] {G},
    IsOrder G → (∀ d ∈ t, d.HoldsOn A G) → ∃ c : Chain n, IsChainOf A c ∧ ∀ φ, c.val φ = G φ.val := by
  obtain ⟨t, B, k, h⟩ := Analysis.exists_list n
  refine ⟨t, k, fun A _ G g holds => ?_⟩
  obtain ⟨L, _, _, j, F, _, e, _, z, -, fr, he⟩ := FunField.exists_closed A 1 (.id _)
  let R : Ball.Green F.Space := open Ball in ⟨radii _, rad _, fun r => (isRad_rad r).pos, fun r => (isRad_rad r).one, fun r => (isRad_rad r).even, rad_bot, rad_top, good_rad,
    fun φ u l => ((good_rad l).P_tor φ u).trans (by rw [← shell_eq l]; rfl), rad_semi, rad_dom⟩
  obtain ⟨c, green⟩ := Ball.Radii.exists_loose (n := n) R.toRadii (NeZero.ne n)
  exact (exists_chain_green_eq_of_tested (h c.fwd.green G fun d m => green ▸ Analysis.passes R g.cont ((holds d m).holds z fr he)) g).imp fun d =>
    And.imp_left fun same => ⟨L, _, ‹_›, j, F, _, ‹_›, e, z, fr, he, same.trans green⟩

open Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {n : ℕ} [NeZero n] {P β J : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P]
  {C : Curve Ω (FarGroup n) P} [C.IsLine] {v : C.Var} {φ : Base.Flow v} {l : Filter (Frame Ω (FarGroup n) P)} [Finite β] {h : β → Lens φ} {c : β → ℝ}
  [Countable J] {𝒰 : Ultrafilter J} [Unbounded (𝒰 : Filter J)] {u : Exponent n → J → InvertibleMatrixClass Ω} (r : Rational φ l) (b : ∀ i, (h i).IsBase (c i) l id)
  (scales : ∀ i, (h i).Scales) (a : AreUnits (fun i => (h i).toHeight) (fun i => (h i).ρ) 𝒰 u) (S : ModeratePlaces (fun i => (h i).toHeight) 𝒰)
include r b scales a

theorem ae_isChainOf (inv : ∀ i (σ : Exponent n), disc ((h i).ρ (Chain.shrink 2 σ.val)) ((h i).ρ σ) = 0) : ∃ G : S.Index → Exponent n → ℝ,
    (∀ σ, ∀ᵐ x ∂S.μ, G x σ = S.order (u σ) x) ∧
      ∀ᵐ x ∂S.μ, (∃ A, IsLineAt C v.base (S.place x) A) ∧ ∀ A, IsLineAt C v.base (S.place x) A → ∃ c : Chain n, IsChainOf A c ∧ ∀ σ, c.val σ = G x σ := by
  obtain ⟨G, m, g, ord⟩ := a.exists_isOrder S inv
  obtain ⟨t, ct, k⟩ := exists_linked n
  refine ⟨fun x σ => G x σ.val, ord, ?_⟩
  filter_upwards [ae_line S fun N => ((r.bases b).frequently_run N.cast_add_one_pos Set.countable_empty).exists.imp fun _ => And.left,
    (ae_ball_iff ct).2 fun d _ => r.ae_holdsOn b scales a S m g ord d] with x ex holds
  exact ⟨ex, fun A line => have := line.line; k A (g x) fun d m => holds d m A line⟩

end FormsAsCovers.Blur.Curves
