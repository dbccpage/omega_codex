import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.RealRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.InteriorBetweenRows

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open GaussianFoundations.Galois
open Middle (Legs)
open Robustness.Inner (Slight)
open scoped Grand.Volume NNReal
variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}

def Exhibits {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (ℓ : QuaternionForms.Gauge R) (δ : ℝ) (η : ℝ≥0) (U G K Z : Submodule R V) : Prop :=
  ∀ I, ℓ U I ≤ .ofReal δ ∧ ℓ I U ≤ .ofReal δ → ℓ I G ≤ η ∧ ℓ G (I ⊔ K) ≤ η ∧ ℓ K Z ≤ η ∧ ℓ (G ⊓ Z) K ≤ η

theorem _root_.FormsAsCovers.Summit.Robustness.Middle.Input.exists_theta {m ϑ} {a : ℚ} (D : Middle.Input E T m) (units : E.HasUnits ϑ) (a0 : 0 ≤ a) (t b) (pos : 0 < ε) :
    ∃ θ ∈ E.terms.good.sec a, E.terms.limit θ = 𝔠.Θ a ∧ ∀ᶠ q in E.T.𝒰, letI I := (D.row t b q).map (Robustness.Bridge.onValues E.S E.R D.V q (E.letter θ q))
      E.T.ℓ q (D.turned ϑ a t b q) I ≤ .ofReal ε ∧ E.T.ℓ q I (D.turned ϑ a t b q) ≤ .ofReal ε := by
  obtain ⟨θ, good, eq⟩ := E.free.holds.exists_good (𝔠.Θ_mem a0)
  obtain ⟨U, is, same⟩ := D.exists_turned (t := t) units a0 rfl b
  have is' := (D.is_lim b t fun _ => le_rfl).map (add_comm a t ▸ (D.lattices b).maps_good E.free.holds good (TestsBoundedBy.even.trans TestsBoundedBy.even) t)
  rw [eq, ← QuaternionForms.moveHom_apply _ (𝔠.Θ a), 
    show QuaternionForms.moveHom (TestsBoundedBy.even.trans TestsBoundedBy.even) (𝔠.Θ a) = _ from (QuaternionForms.exists_move_eq _ _).elim fun g e => e.trans ((𝔠.Θ_scalar _).2 g)] at is'
  simp only [← Transport.move_trans] at is'
  replace pos := ENNReal.ofReal_pos.2 pos
  exact ⟨θ, good, eq, (same.and ((Robustness.Bridge.ultralimit_eq_zero_iff.1 ((is.len is').symm.trans (E.T.G.self _)) _ pos).and
    (Robustness.Bridge.ultralimit_eq_zero_iff.1 ((is'.len is).symm.trans (E.T.G.self _)) _ pos))).mono fun _ k => k.1 ▸ k.2⟩

theorem _root_.FormsAsCovers.Summit.Robustness.Middle.Input.shows_of {m ϑ j t b η} {a : ℚ} (D : Middle.Input E T m) (units : E.HasUnits ϑ) (a0 : 0 ≤ a) (pos : 0 < ε)
    {U G C Z : ∀ q, Submodule (E.R q) (D.V q)} (eU : ∀ q, D.turned ϑ a t b q = U q) (eZ : ∀ q, D.Z j (t + a) b q = Z q)
    (h : ∀ᶠ q in E.T.𝒰, Exhibits (E.T.ℓ q) ε η (U q) (G q) (C q) (Z q)) : D.Shows j a t b η G C := by
  obtain ⟨θ, good, eq, near⟩ := D.exists_theta units a0 t b pos
  obtain rfl := funext eU
  obtain rfl := funext eZ
  replace h := (h.and near).mono fun _ k => k.1 _ k.2
  refine ⟨⟨θ, good, eq, ?_, ?_, ?_⟩, ?_⟩ <;> refine Robustness.Bridge.ultralimit_le (h.mono fun _ k => ?_)
  exacts [k.1, k.2.1, (Gauge.mono_left _ inf_le_left).trans k.2.2.1, k.2.2.2]

theorem lies_shows {F V : Type} [OpField F] [AddCommGroup V] [Module Fᵐᵒᵖ V] {I U G G₀ G₁ R R₀ R₁ Z : Submodule Fᵐᵒᵖ V} {δ x y z : ℝ} (δ0 : 0 < δ) (x0 : 0 < x) (y0 : 0 < y)
    (into : Inner.Lies δ U I) (onto : Inner.Lies δ I U) (lo : G₀ ≤ U) (hi : U ≤ G₁) (sub : Z ≤ R₁) (ker : Rk R₀ Z ≤ 2 * .ofReal δ) (nest : Rk G₁ G ≤ .ofReal (y * δ))
    (flat : (Rk G (G₀ ⊔ R) ≤ .ofReal (x * δ) ∧ Rk (G ⊓ R₁) R ≤ .ofReal (x * δ)) ∧ Rk (G ⊓ R) R₀ ≤ .ofReal (x * δ)) (le : x + y + 2 ≤ z) :
    Inner.Lies (z * δ) I G ∧ Inner.Lies (z * δ) G (I ⊔ G ⊓ R) ∧ Inner.Lies (z * δ) (G ⊓ R) Z ∧ Inner.Lies (z * δ) (G ⊓ Z) (G ⊓ R) := by
  have p := (mul_pos x0 δ0).le
  have inside : Inner.Lies (y * δ) U (U ⊓ G) := ⟨by positivity, (Rk.self_inf ..).trans_le ((Rk.mono_left hi).trans nest)⟩
  have top := (Inner.Lies.mk p flat.1.1).trans (((Inner.Lies.of_le lo).trans inside).sup .refl)
  refine ⟨((onto.trans inside).trans (.of_le inf_le_right)).mono ?_, ((Inner.Lies.mk top.1 (le_of_eq_of_le ?_ top.2)).trans (((Inner.Lies.of_le (inf_le_left (b := G))).trans into).sup .refl)).mono ?_,
    ((Inner.Lies.mk p flat.2).trans (b := 2 * δ) ⟨by positivity, by simpa using ker⟩).mono ?_,
    (Inner.Lies.mk p (((Rk.anti_right (inf_le_inf_right _ inf_le_left)).trans_eq (Rk.self_inf ..)).trans ((Rk.mono_left (inf_le_inf_left _ sub)).trans flat.1.2))).mono ?_⟩
  on_goal 2 => rw [inf_comm G, ← sup_inf_assoc_of_le _ inf_le_right, inf_comm, Rk.self_inf]
  all_goals nlinarith

variable (X K) in
theorem exists_exhibits : ∃ Λ : ℝ≥0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {δ : ℝ≥0} {a x} {B S S' T' : InteriorAlongRays.Degs C}, Inner.IsInner K δ a 𝒰 C → (δ : ℝ) ≤ 32⁻¹ →
    x ∈ Set.Icc 0 (a / 8) → (∀ i, (C i).InNefDegreeRange 32⁻¹ (K - 1) (B i)) → (∀ᶠ i in 𝒰, Cvx (S i)) → Slight 𝒰 C (fun i => |(S i).1 - ((B i).1 + (a / 8) • (C i).e.1)| - (a / 8 - x) • (C i).e.1) →
    Inner.Within 𝒰 C B 0 x S' → Inner.Within 𝒰 C B (a - a / 4) (a + a / 4) T' → ∀ᶠ i in 𝒰, ∀ ⦃G R U Z⦄, G = (C i).Γ.row (S i) → R = (C i).Rel.row (S i + a • (C i).e) →
    (C i).Γ.row (B i) ≤ U → U ≤ (C i).Γ.row (S' i) → Z ≤ (C i).Rel.row (T' i) → Rk ((C i).Rel.row (B i + a • (C i).e)) Z ≤ 2 * .ofReal δ → Exhibits Rk δ (Λ * δ) U G (G ⊓ R) Z := by
  obtain ⟨⟨Λ, _, level⟩, L, L0, nested⟩ := And.intro (Fine.exists_level K X) (Inner.exists_nested X K)
  obtain ⟨z, le⟩ : ∃ z : ℝ≥0, 2 * (Λ + 1) + L + 2 ≤ z := ⟨_, Real.le_coe_toNNReal _⟩
  refine ⟨z, fun {_ 𝒰 C δ a x B S S' T'} inner small ⟨x0, _⟩ win cv near first second => ?_⟩
  obtain ⟨⟨a0, _⟩, edge⟩ := And.intro (And.intro inner.nonneg inner.le) inner.edge
  have self {y u v : ℝ} (z : 0 ≤ y) (lo : u ≤ y) (hi : y ≤ v) : Inner.Within 𝒰 C B u v fun i => B i + y • (C i).e :=
    Fine.within_of (a := y) (x := 0) edge (.of_forall fun i => ((win i).shift z).nef) (.of_nonpos (.of_forall fun _ => by simp))
  have source {u} (lo : u ≤ x) : Inner.Within 𝒰 C B u (a / 4) S := Fine.within_of edge cv near
  have cell : Fine.IsCell 𝒰 C K 32⁻¹ 0 a (a / 4) B S fun i => S i + a • (C i).e := ⟨.of_forall win, source (by linarith), cv.mono fun i k => k.add (Cvx.smul (C i).e_nef a0),
    (source (u := -(a / 4)) (by linarith)).2.le fun _ _ => by dsimp; linarith only, (source le_rfl).3.le fun _ _ => by dsimp; linarith only⟩
  have flat {S T S' T'} (c) (c' : Fine.IsCell 𝒰 C K 32⁻¹ 0 a (a / 4) B S' T') :=
    (level inner small (B := B) (S := S) (T := T) c c' le_rfl (.of_forall fun i => by simpa using Transport.Dom.zero (zero_mem (C i).A.nef))).mono fun _ k => k.2.2 rfl
  filter_upwards [flat cell ⟨cell.1, self le_rfl (by linarith) (by linarith), second⟩, flat ⟨cell.1, cell.2, self a0 (by linarith) (by linarith)⟩ cell,
    nested (w := 32⁻¹) (B := fun i => B i + x • (C i).e) inner.toIsCover (by simp) ((first.1.and cv).mono fun i k => ⟨((win i).shift x0).mono, k⟩) first.3 (source le_rfl).2]
  rintro i one two three _ _ U Z rfl rfl lo hi sub ker I k
  simp only [mul_zero, zero_add, zero_smul, add_zero] at one two
  have := lies_shows (x := 2 * (Λ + 1)) inner.pos (by positivity) L0 ⟨δ.2, k.1⟩ ⟨δ.2, k.2⟩ lo hi sub ker three.1 ⟨one, two.2⟩ le
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ⟨this.1.2, this.2.1.2, this.2.2.1.2, this.2.2.2.2⟩

end FormsAsCovers.Summit.Robustness.Covers
