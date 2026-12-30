import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ScaleInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Slope

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Generic

section

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Filter Finset Fibres Robustness
open Grand (HasField Fld)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (Inside IsFinite on isClosed_thick log_sub_mem)
open MvPolynomial (supported)
open FormsAsCovers.Tests.Cox (ob)
variable {P : Type} [Divisors P] {Z D : P → ℝ} {n N d : ℕ} [NeZero d] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] {pr : P → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

def PullbackFormula.IsUnder (Φ : PullbackFormula Z pr f σ) (H : P → ℝ) : Prop := IsConvex H ∧ ∃ m : ℕ, ∀ l : ℕ, (Φ.sectionSystem.chart l).patch.Bounded ((l + 1 : ℝ) ^ m • on (sharp pr) H)

theorem PullbackFormula.exists_under (Φ : PullbackFormula Z pr f σ) : ∃ H, Φ.IsUnder H := by
  obtain ⟨_, m, b⟩ := Φ.sectionSystem.bounded
  obtain ⟨H, cH, rfl⟩ := Atlas.Net.Bounded.convex (N := Φ.sectionSystem.net) b
  exact ⟨H, cH, m, b⟩

theorem PullbackFormula.IsUnder.bound {Φ : PullbackFormula Z pr f σ} {H} (under : Φ.IsUnder H) (C) :
    ∃ a : ℝ → ℕ → ℝ, (∀ R, Summable (a R)) ∧ ∀ᶠ S in (whole P).rich, ∀ ⦃Q β χ⦄, IsFinite (whole P) S (sharp pr) Q C →
    S.IsTest (fun M => Q M ∧ S.LiesOn Z M) β χ → ∀ R ≥ (1 : ℝ), R • S.H - H ∈ S.Nef → ∀ l, ∃ s, IsTerm Φ.1 S (fun M => Q M ∧ S.LiesOn Z M) χ l s ∧
      ∀ M, Q M → S.LiesOn Z M → |s M| ≤ a R l * β * S.mass M := by
  obtain ⟨⟨c, adm⟩, cH, m, b⟩ := And.intro Φ.supportCondition.admits under
  obtain ⟨a, sum, le⟩ := exists_terms (N := Φ.sectionSystem.net) b adm Φ.supportCondition.convexOn (Φ.sectionSystem.rapid Φ.rapid) C
  refine ⟨(a <| 2 * ·), fun _ => sum _, (exists_inside (le.and (Φ.isTerm_on Φ.eff.2 adm)) Φ.within cH).mono fun S k Q β χ fin t R one nef l => ?_⟩
  obtain ⟨V, T, ι, I, e, big, ⟨le, main⟩, has⟩ := k fin R (by linarith) nef
  refine ⟨_, main I has has.1 t l, fun M q o => ?_⟩
  obtain ⟨M, rfl⟩ := I.range.1 q
  rw [I.injective.extend_apply, I.mass]
  exact (le e _ _ l (by linarith) big (I.isTest t fun M o => ⟨I.mem M, (I.liesOn has.1 Φ.eff.2).1 o⟩)).le ((I.liesOn has.1 Φ.eff.2).2 o)

end

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Robustness Robustness.Ranks Fibres Grand.GradedComplexes NumberField
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Cox (ob const)
open FormsAsCovers.Near.Copy (whole)
open Infinity.True.Finite (isClosed_thick)
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Tests.Cox (IsomorphismClass.out isoClass_out)

variable {P ι : Type} [Divisors P] {Z G G' : P → ℝ} {n N : ℕ} (d : ℕ) [NeZero d] [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr pr' : P → Graph.Pair n}
  {f f' : Tests.Global.Lattices n N → ℝ} {σ σ' : ℝ} {Φ : PullbackFormula Z pr f σ} {Ψ : PullbackFormula Z pr' f' σ'}

theorem PullbackFormula.IsUnder.pull {P' : Type} [Divisors P'] {ρ : P' → P} (under : Φ.IsUnder G) (k : Summit.Exact.Pulls ρ) (U) : (Φ.pull k U).IsUnder (G ∘ ρ) :=
  haveI m : FormsAsCovers.Summit.Fibres.MapsTo (sharp fun p => pr (ρ p)) (sharp pr) ρ := ⟨k, fun p => p.2⟩
  ⟨k under.1, under.2.imp fun j b l => by have := m.bounded (b l); exact this⟩

variable {d} in
noncomputable abbrev changePolarisation (X : Summit.Model P d) : Link.Proper X.self X.self id := Link.Proper.self X.self

set_option maxHeartbeats 1600000 in
theorem PullbackFormula.IsUnder.descends (under : Φ.IsUnder G) (U : Tests.Flat.IsUnits fun p => (pr p).chain) {r : ℝ} (one : 1 ≤ r) : ∃ B, ∀ᶠ H' in polars P, ∀ {X : Summit.Model P d} {H} {z : Deg H}
    (m : H.1 ∘ id ∈ Deg H'), Deg H = Deg H' → IsConvex (r • H.1 - G) → IsConvex z.1 → 0 ≤ z.1 → SeesOnly X.self z (sharp pr) → SeesOnly X.self ((changePolarisation X).deg m z) (sharp pr) →
      ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {β ξ ζ χ τ}, Descends (R := R) Z z (changePolarisation X) m β ζ χ → Doubles X.self ((changePolarisation X).deg m z) Φ.1 ξ χ τ →
        Descends Z z (changePolarisation X) m (B * β) (ξ * ζ) (τ <| IsomorphismClass.out ·) := by
  obtain ⟨a, sum, terms⟩ := under.bound (Infinity.True.Finite.const d 0)
  specialize sum r
  have k : Summit.Exact.Pulls (id : P → P) := .id
  obtain ⟨𝒮, late, sub⟩ := mem_comap.1 ((polars_values (eventually_theories_of_rich (d := d) terms)).and ((polars_mem (Submodule.subset_span under.1)).and (Φ.within.comap Deg)))
  refine ⟨|∑' l, a r l|, ?_⟩
  filter_upwards [preimage_mem_comap late, polars_values (eventually_theories_of_rich (d := d) (term_unique (Ω := sharp pr) (Φ.pull k U).1 (Φ.pull k U).eff.1 (Φ.pull k U).eff.2 le_rfl))]
    with H' late unique X H z m eq big cz pz sees₀ sees R _ _ _ β ξ ζ χ τ ⟨χ₀, test, same'⟩ ⟨s', term', val⟩
  obtain ⟨rich, div, has⟩ := sub (show Deg H ∈ 𝒮 from eq ▸ late)
  let Y := X.self; let Y' := X.self; let e := changePolarisation X; let ρ : P → P := id; let T := theoryOf H' R Y'
  have cv : IsConvex (e.deg m z).1 := cz
  replace term' (l) : IsTerm (Φ.pull k U).1 T (Lives Z Y' (e.deg m z)) (T.op ξ χ) l (s' l) :=
    ⟨(term' l).1, fun x M a b => ((term' l).2 x M a b).trans (congrArg (T.op · _ M) (MvPolynomial.rename_id_apply _).symm)⟩
  choose s term less using rich Y R ((isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).isFinite (sees₀ R) (Y.all.regular H)) test r one
    ⟨r • Tests.Space.polar H - ⟨G, div⟩, big, rfl⟩
  have bound (l M) (k : Lives Z Y z M) := less l M k.1 k.2
  have sums {M} (m : Lives Z Y z M) := (Summable.of_norm_bounded (f := (s · M)) ((sum.mul_right β).mul_right _) (bound · M m)).hasSum
  have total : (theoryOf H R Y).IsTest (Lives Z Y z) (|∑' l, a r l| * β) (∑' l, s l ·) :=
    ⟨fun _ _ _ e x y z => (sums y).unique (by simpa only [(term _).1 e x y z] using (sums x).add (sums z)), mul_nonneg (abs_nonneg _) test.2, fun {M} m =>
      ((sums m).norm_le_of_bounded ((sum.hasSum.mul_right β).mul_right _) (bound · M m)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) test.2) (Tests.Sheaves.mass_nonneg ..))⟩
  have pos : 0 ≤ (e.deg m z).1 := fun _ => pz _
  have c := e.commutes R Z m
  have mem {M : T.Ob} (k : Lives (Z ∘ ρ) Y' (e.deg m z) M) (g : Deg H') : Lives Z Y z (descent e m (T.twist g M)) := have k := k.twist cv pos g
    ⟨Link.away_iso (e.isAway_directImage m has.1 Φ.eff.2 pz k.1 (by rw [LiesOn, isoClass_out]; exact k.2)) (FormsAsCovers.Tests.Cox.outIso _).symm, c.liesOn has.1 Φ.eff.2 k.2 k.2⟩
  have same {ξ χ χ' M} (e : ∀ g : Deg H', χ (T.twist g M) = χ' (T.twist g M)) : T.op ξ χ M = T.op ξ χ' M := by rw [op_derive, op_derive, funext e]
  have next (l) : IsTerm (Φ.pull k U).1 T (Lives (Z ∘ ρ) Y' (e.deg m z)) (T.op ξ χ) l (T.op (ξ * ζ) (s l <| descent e m ·)) := by
    refine ⟨fun _ _ _ t x y z => ?_, fun x M live o => ?_⟩
    · rw [op_derive, op_derive, op_derive, ← Pi.add_apply, ← map_add]
      exact congrArg (Fibres.derive H' _ _ · 0) (funext fun g => (term l).1 (c.ext (T.ext_twist _ t) (x.twist cv pos _).2 (z.twist cv pos _).2) (mem x _) (mem y _) (mem z _))
    refine (same (χ' := T.op ((Φ.pull k U).ζ l x) (χ₀ <| descent e m ·)) fun g => ((term l).2 x _ (mem live _)
      (c.liesOn (has.2 l x).1 (Φ.div l x).2 (live.twist cv pos _).2 (o.imp fun _ => T.kills_twist _))).trans (by
        rw [← MvPolynomial.rename_id_apply (Φ.ζ l x)]
        exact op_along c (Lives.thick (Z := Z ∘ ρ) cv pos sees) (Lives.thick cz pz sees₀) (fun M k => ⟨k.2, T.twist_zero M ▸ mem k 0⟩) (has.2 l x).2 test.1 _ (live.twist cv pos g))).trans ?_
    rw [← Tests.Sheaves.op_mul, mul_comm, ← mul_assoc, Tests.Sheaves.op_mul, ← Tests.Sheaves.op_mul (χ := χ)]
    exact same fun g => (same' _ (live.twist cv pos _)).symm
  refine ⟨_, total, fun M live => ?_⟩
  refine (val _ live.1 (by rw [isoClass_out]; exact live.2)).trans ?_
  simp only [isoClass_out]
  refine (tsum_congr fun l => (unique Y' R ((isClosed_thick (R := R) (Y'.all.cox H') (Y'.narrow H') (g := e.deg m z) cv pos).isFinite (sees R) (Y'.all.regular H')) (term' l) (next l)
    (fun _ a b => ⟨⟨a, b⟩, a, b⟩) _ live.1 live.2).trans (op_derive ..)).trans (.trans ?_ (op_derive ..).symm)
  suffices ∀ x, HasSum (fun l => Fibres.translate H' x (fun g => s l (descent e m (T.twist g M))) 0) (Fibres.translate H' x (fun g => ∑' l, s l (descent e m (T.twist g M))) 0) from (this _).tsum_eq
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [map_add]; exact a.add b
  | single g c => simpa [Fibres.translate] using (Summable.of_norm_bounded ((sum.mul_right β).mul_right _) fun l => bound l _ (mem live g)).hasSum.mul_left c

set_option maxHeartbeats 1600000 in
theorem exists_full (first : Φ.IsUnder G) (second : Ψ.IsUnder G') (U : Tests.Flat.IsUnits fun p => (pr p).chain) (U' : Tests.Flat.IsUnits fun p => (pr' p).chain) (θ : MvPolynomial ι ℝ) {r : ℝ}
    (one : 1 ≤ r) : ∃ B > 0, ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {z W h : Deg H} {v : ι → Deg H} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {ζ s} {b : ℕ}
      {E : (X.self.all.axes H).Mod R}, W.1 = Z → IsConvex z.1 → 0 ≤ z.1 →
      (∀ (H' : (convex P).Convex) (y : Deg H'), H'.1 = h.1 ∨ H' = H → y.1 = z.1 → SeesOnly X.self y (sharp pr) ∧ SeesOnly X.self y (sharp pr')) → IsAmple (X.self.all.rich H) h → (∀ i, Dom (X.self.all.rich H) h (v i)) →
      IsConvex (r • h.1 - G') → (kind X.self z (b • W)).Has h E → Sums X.self z Ψ.1 ζ s → (ζ = θ.rename (v · |>.1) → |s E| ≤ B * size h E) ∧
        ∀ {ξ τ}, IsConvex (r • h.1 - G) → Doubles X.self z Φ.1 ξ (s <| IsomorphismClass.out ·) τ → ξ * ζ = θ.rename (v · |>.1) → |τ E| ≤ B * size h E := by
  obtain ⟨⟨A, x⟩, B, y⟩ := And.intro (first.descends d U one) (second.descends d U' one)
  obtain ⟨C, C0, le⟩ := exists_descends_le d d θ 1
  refine ⟨C * (|B * 1| + |A * (B * 1)|) + 1, by positivity, ?_⟩
  filter_upwards [x, y] with H x y X z W h v R _ _ _ ζ s b E supportCondition cz pz sees am dom big has sums
  subst supportCondition
  let L : (convex P).Convex := ⟨h.1, am.nef⟩
  have eq : Deg L = Deg H := (deg_le h.2).antisymm (deg_le (let ⟨K, k⟩ := (am.eventually (Tests.Space.polar H)).exists; ⟨K, by first | exact ⟨k.1, k.2⟩ | exact ⟨k.2, k.1⟩⟩))
  have mem : L.1 ∘ id ∈ Deg H := h.2
  have low := sees L ⟨z, eq.ge z.2⟩ (.inl rfl) rfl; have high := sees H z (.inr rfl) rfl
  have key {β ξ τ} {Φ : Formula W.1} {ζ χ} (k : Descends (R := R) W.1 (⟨z, eq.ge z.2⟩ : Deg L) (changePolarisation X) mem β ξ (τ <| IsomorphismClass.out ·)) (sums : Doubles X.self z Φ ζ χ τ)
      (e : ξ = θ.rename (v · |>.1)) (l : |β| ≤ |B * 1| + |A * (B * 1)|) : |τ E| ≤ (C * (|B * 1| + |A * (B * 1)|) + 1) * size h E := by
    obtain ⟨s, -, sum⟩ := sums
    have away := isAway_of am has; have on := liesOn_of has Ψ.eff.2
    have := le (e := changePolarisation X) (m := mem) (z := ⟨z, eq.ge z.2⟩) (b := b) (W := (⟨W, eq.ge W.2⟩ : Deg L))
      (e ▸ k) pz Ψ.eff.2 am dom ((Dom.refl am.nef).congr (one_smul ..).symm rfl) has
    rw [sum _ (away.out cz pz) (by rw [isoClass_out]; exact on), isoClass_out, ← sum E away on] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by grw [l]; simp) (size_nonneg ..))
  replace y := y (z := ⟨z, eq.ge z.2⟩) mem eq big cz pz low.2 high.2 (descends_euler (R := R) (β := 1) _ mem (by rw [map_one]; exact Robustness.isTest_euler L R X.self _)) sums
  rw [mul_one ζ] at y
  exact ⟨(key y sums · (le_add_of_nonneg_right (abs_nonneg _))), fun big sums e => key (x mem eq big cz pz low.1 high.1 y sums) sums e (le_add_of_nonneg_left (abs_nonneg _))⟩

end FormsAsCovers.Summit.Generic
