import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageCommutes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset Fibres Grand.GradedComplexes Generic NumberField GenericFibreTheory.Rational
open Grand.Limit (Divisors IsConvex majorant_pos)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open MvPolynomial (supported rename)
variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} [NeZero d] [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {ρ : P' → P}
  {H : (convex P).Convex} {z B : Deg H} {Z W V : P → ℝ} {η ε : ℝ}

theorem pulls_line : Summit.Exact.Pulls (Prod.fst : P × ℝ → P) := fun _ => Line.isConvex_fst

theorem flat_line : IsConvex (Prod.snd : P × ℝ → ℝ) ∧ IsConvex (-Prod.snd : P × ℝ → ℝ) := ⟨(Line.isConvex_snd 1).congr (by simp), (Line.isConvex_snd (-1)).congr (by simp)⟩

theorem units_line {n} {c : P → Grand.Chain n} (h : Tests.Flat.IsUnits c) : Tests.Flat.IsUnits fun x : P × ℝ => c x.1 := by
  obtain ⟨k, C, l⟩ := h.bound
  exact ⟨fun φ => Submodule.mem_sup_left ⟨_, h.unit φ, rfl⟩, k, C, fun φ x => (l φ x.1).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg x.2)) (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (l φ x.1)) (majorant_pos _)))⟩

section
variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]

theorem has_tw {p} {E : (Y.all.axes H).Mod R} (am : IsAmple (Y.all.rich H) p) (k : (Generic.kind Y z B).Has p E) (g) : (Generic.kind Y z B).Has p ((tw _ R g).obj E) :=
  have l := loose_tw am k.loose g
  ⟨l.thick, fun _ m => Generic.kills_iff.1 (Tests.Mods.kills_twist_obj.2 (Generic.kills_iff.2 (k.kill _ m))), l.unit⟩

variable {Y' : X'.Over} {H' : (convex P').Convex} (e : Proper Y Y' ρ) (m : H.1 ∘ ρ ∈ Deg H') (κ : Ranks.Kind (Y'.all.deg H')) (h : Deg H) (p a : Deg H')

variable (η) in
structure Proper.Rounds (M : GrMod (Y'.all.deg H') (Spaces R)) (Q : (Y'.all.axes H').Mod R) : Prop where
  ample : IsAmple (Y'.all.rich H') p
  base : Dom (Y'.all.rich H') p (e.deg m h)
  twist : Dom (Y'.all.rich H') p a
  near : ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q), ∀ n ∈ Icc 1 (Generic.reach d), letI c := e.deg m (n • h) + a
    (κ.Inverts Z c ∧ κ.Inverts M c) ∧ isoError (u.app c) + isoError (v.app c) + Frame.irreg Q c ≤ η

end

section
variable {ι : Type} (D : Generic.Scale ι (Y.all.rich H)) {Y' : ι → X'.Over} {H' : ι → (convex P').Convex} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)]
  (e : ∀ i, Proper Y (Y' i) ρ) (m : ∀ i, H.1 ∘ ρ ∈ Deg (H' i)) {B : ι → Deg H} {p a : ∀ i, Deg (H' i)} {Q : ∀ i, ((Y' i).all.axes (H' i)).Mod (R i)}

variable (z B) in
abbrev kindAbove (i) := Generic.kind (Y' i) ((e i).deg (m i) z) ((e i).deg (m i) (B i))

variable (z B p Q) in
def DeepAbove : Prop := ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in D.𝒰, (kindAbove z e m B i).Has (p i) (Q i) ∧ (kindAbove z e m B i).gauge (p i) θ (Q i) ≤ ε

variable {D e m} (q : DeepAbove z D e m B p Q) (kind : ∀ i, D.κ i = Generic.kind Y z (B i)) (pz : 0 ≤ z.1) (pB : ∀ i, 0 ≤ (B i).1)
include q kind pz pB

theorem DeepAbove.cx (dom : ∀ᶠ i in D.𝒰, IsAmple ((Y' i).all.rich _) (p i) ∧ Dom ((Y' i).all.rich _) (p i) ((e i).deg (m i) (D.h i)) ∧ Dom ((Y' i).all.rich _) (p i) (a i)) :
    Ranks.IsDeep (L := fun i => D.stage (R i) i) D.𝒰 fun i => (e i).cx (m i) ((tw _ _ (a i)).obj (Q i)) := fun ε pos => by
  filter_upwards [q _ (div_pos pos (Proper.price_directImageConstant_pos (d := d) (d' := d'))), Ioc_mem_nhdsGT one_half_pos] with θ k o
  filter_upwards [k, dom] with i ⟨has, le⟩ ⟨am, x, y⟩
  rw [kind]
  exact ⟨(e i).has_cx (m i) pz (pB i) (D.ample i).nef am (has_tw am has _), ((e i).gauge_directImage_le (m i) (D.ample i).nef am.nef x y ⟨o.1.le, o.2⟩).trans ((le_div_iff₀' Proper.price_directImageConstant_pos).1 le)⟩

theorem DeepAbove.bracket {M : ∀ i, GrMod _ (Spaces (R i))} (near : ∀ᶠ i in D.𝒰, (e i).Rounds η (m i) (kindAbove z e m B i) (D.h i) (p i) (a i) (M i) (Q i)) (s : ℤˣ) (pos : 0 < ε) :
    ∀ᶠ i in D.𝒰, |D.bracket s (fun i => ((e i).map (m i)).res ((M i).twist (a i))) - (s : ℤ) * D.t ((e i).cx (m i) ((tw _ _ (a i)).obj (Q i)))| ≤ 3 * Generic.reach d ^ 2 * η + ε := by
  refine abs_rank_sub (D.extends_bracket R s) (q.cx kind pz pB (near.mono fun _ k => ⟨k.1, k.2, k.3⟩)) ?_ pos
  filter_upwards [near, (q 1 one_pos).exists.choose_spec] with i ⟨am, _, _, _, u, v, k⟩ ⟨has, _⟩
  rw [kind]
  exact (e i).isNear_directImage (m i) u v pz ((e i).has_cx (m i) pz (pB i) (D.ample i).nef am (has_tw am has _)) has.inverts k

end

variable {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n} {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ}
  (Φ : PullbackFormula Z pr f σ)

variable (z B) in
structure IsFiniteScale (ξ : Tests.Poly P) {ι : Type} (D : Generic.Scale ι (Y.all.rich H)) (b : ι → ℕ) (c : ℝ) : Prop where
  within : Φ.Within (Deg H)
  poly : ξ ∈ supported ℝ (Deg H)
  convex : IsConvex z.1
  nonneg : 0 ≤ z.1
  supportCondition : B.1 = Z
  kind (i : ι) : D.κ i = Generic.kind Y z (b i • B)
  ne : c ≠ 0
  sums (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : Sums (R := R) Y z Φ.1 ξ (c * D.t ·)

variable (d') in
set_option maxHeartbeats 800000 in
theorem bracket_line {ζ : Summit.Exact.Class P} {υ C : P' → ℝ} (ext : Fibres.Extends pr W ζ f σ) (k : Summit.Exact.Pulls ρ) (U : Tests.Flat.IsUnits fun p => (pr (ρ p)).chain)
    (dV : V ∈ (whole P).Div) (le : V ≤ W ⊔ 0) (flat : IsConvex υ ∧ IsConvex (-υ)) (dC : C ∈ (whole P').Div) (pC : 0 ≤ C)
    (strict : ∀ p, ρ p ∈ sharp pr → 0 < C p → υ p ≤ max (V (ρ p)) 0) : ∃ S ∈ polars P',
    ∀ {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H} {ι : Type} {D : Generic.Scale ι (Y.all.rich H)} {z B ξ b c}, IsFiniteScale z B Φ ξ D b c →
    ∀ {X' : Summit.Model P' d'} {Y' : ι → X'.Over} {H' : ι → _} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)]
      {e : ∀ i, Proper Y (Y' i) ρ} {m : ∀ i, H.1 ∘ ρ ∈ Deg (H' i)} {p a : ∀ i, Deg (H' i)} {M : ∀ i, GrMod _ (Spaces (R i))} {Q} {Λ : ι → ℝ} {η : ℝ},
      DeepAbove z D e m (b · • B) p Q → (∀ᶠ i in D.𝒰, (e i).Rounds η (m i) (kindAbove z e m (b · • B) i) (D.h i) (p i) (a i) (M i) (Q i)) →
      (∀ᶠ i in D.𝒰, H' i ∈ S ∧ SeesOnly (Y' i) ((e i).deg (m i) z) (ρ ⁻¹' sharp pr) ∧ (a i).1 = Λ i • (υ ⊔ 0) ∧ LiesOn C (Q i) ∧
        ∀ n ≤ d, Tests.Mods.row (Q i) ((e i).deg (m i) (n • D.h i)) ≤ η) → ∀ (s : ℤˣ), ∀ ε > 0, ∀ᶠ i in D.𝒰,
      |D.bracket s (fun i => ((e i).map (m i)).res ((M i).twist (a i))) - (s : ℤ) * (Λ i * hilbertTest (H' i) d' (ζ.pull ρ) (Summit.Exact.point (V ∘ ρ) υ)
        (Fibres.derive _ (Tests.Cox.const d' 0) (ξ.rename (· ∘ ρ)) (Q i).obj.chi) / c)| ≤ (3 * Generic.reach d ^ 2 + d + 1) * η + ε := by
  refine ⟨_, sums_slope d' (Φ.pull k U) (ext.pull k U) (div_comp k dV) (le <| ρ ·) flat dC pC strict, ?_⟩
  intro d _ X Y H ι D z B ξ b c h X' Y' H' R _ _ _ e m p a M Q Λ η q near rest s ε pos
  obtain rfl := h.supportCondition
  have pB i : 0 ≤ (b i • B).1 := nsmul_nonneg Φ.eff.2 _
  have deep := q.cx (a := fun _ => 0) h.kind h.nonneg pB (near.mono fun _ k => ⟨k.1, k.2, by simpa [Dom] using k.1.nef⟩)
  filter_upwards [q.bracket h.kind h.nonneg pB near s (half_pos pos), D.norm deep.modulus (half_pos pos), deep.has, (q 1 one_pos).exists.choose_spec, near, rest]
    with i main norm low ⟨has, _⟩ near ⟨slope, sees, eq, on, rows⟩
  replace slope := slope ((e i).isPull.convex h.convex) (fun _ => h.nonneg _) sees ((e i).sums Φ (m i) k U h.within h.poly h.nonneg (h.sums (R i))) (isAway_of near.1 has)
    ((liesOn_iff_kills (g := (e i).deg (m i) B) fun _ => Φ.eff.2 _).2 ⟨b i, Generic.kills_iff.2 (has.kill _ rfl)⟩) on
  replace norm := norm (c := 1) low fun _ _ => (one_mul _).le
  have small : size (D.h i) ((e i).cx (m i) ((tw _ _ 0).obj (Q i))) ≤ (d + 1) * η := by
    rw [size_eq_sum]
    refine (sum_le_card_nsmul _ _ η fun n o => ?_).trans_eq (by simp)
    exact ((Far.Line.row_direct ..).trans ((Tests.Mods.row_tw ..).trans (congrArg _ (add_zero _)))).trans_le (rows n (mem_range_succ_iff.1 o))
  have zero := @slope 0 0 (zero_smul ..).symm
  replace slope := slope eq
  rw [zero_mul, add_zero] at zero
  rw [← zero, ← sub_eq_iff_eq_add', ← mul_sub] at slope
  rw [← slope, mul_div_cancel_left₀ _ h.ne]
  simp only [NNReal.coe_one, one_mul] at norm
  rw [abs_le] at main norm ⊢
  clear * - main norm small
  obtain rfl | rfl := Int.units_eq_one_or s <;> push_cast at main ⊢ <;> constructor <;> linarith [main.1, main.2, norm.1, norm.2]

end FormsAsCovers.Summit.Robustness.Link
