import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ThreeTestValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.FactorDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayChoiceProperties

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Summit.Prime.Strong Robustness Robustness.Ranks Fibres NumberField Generic
open FormsAsCovers.Tests.Cox (IsomorphismClass.out)
open GaussianFoundations.Laurent (Op)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Generic (kind reach PullbackFormula Sums SeesOnly)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)
open FormsAsCovers.Summit.Far.Lift (numbers huge)
open FormsAsCovers.Shear (tw twAdd twZero)
open Split (nef_of)


local notation "Cvx" => Grand.Limit.IsConvex

variable {P R : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Ring R] [Algebra ℚ R] [BigLength R]

variable {n L : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero L] [NeZero n] {φ ψ : Tests.Global.Lattices n L → ℝ} {σ σ' : ℝ} {Z : P → ℝ} {pr pr' : P → Graph.Pair n}
  {Φ : PullbackFormula Z pr φ σ} {Ψ : PullbackFormula Z pr' ψ σ'} {z W u g a b : Deg H} {t s τ : Generic.Test (X.self.all.axes H)} {B₁ B₂ B₃ x y : ℝ}

noncomputable abbrev shifted (t : Generic.Test (X.self.all.axes H)) (a : Deg H) : Generic.Test (X.self.all.axes H) := fun _ _ _ _ E => t ((tw _ _ a).obj E)

theorem HasFull.twist (k : HasFull X z W u t B₁) (am : IsAmple (X.self.all.rich H) u) (pos : 0 ≤ x) (dom : Dom (X.self.all.rich H) (x • u) a) : HasFull X z W u (shifted t a) (B₁ * cost d x) :=
  ⟨mul_pos k.1 (cost_twist_constant_pos ..), fun {_ _ _ _ _ h E} (cv : h - u ∈ (X.self.all.rich H).nef) has => have high := Split.ample_of am cv
    (k.2 cv (First.has_tw high has a)).trans ((mul_le_mul_of_nonneg_left (size_tw high.nef (dom.mono (nef_of ((X.self.all.rich H).nef.smul_mem pos cv))) E) k.1.le).trans (mul_assoc ..).ge)⟩

set_option maxHeartbeats 1600000 in
theorem TestTriple.twist (k : TestTriple X Φ Ψ z W u g t s τ B₁ B₂ B₃) (cz : Cvx z.1) (pz : 0 ≤ z.1) (am : IsAmple (X.self.all.rich H) u) (low : IsAmple (X.self.all.rich H) g) (pos : 0 ≤ x ∧ 0 ≤ y)
    (add : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], (theoryOf H R X.self).Additive (Lives Z X.self z) (s <| IsomorphismClass.out ·))
    (p : Dom (X.self.all.rich H) (x • u) a) (q : Dom (X.self.all.rich H) (y • g) b) :
    TestTriple X Φ Ψ z W u g (shifted t a) (shifted s b) (shifted (shifted τ b) a) (B₁ * cost d x) (B₂ * cost d y) (B₃ * cost d y * cost d x) := by
  obtain ⟨⟨ξ, ζ, sums⟩, ⟨θ, one⟩, θ', two⟩ := And.intro k.sums (And.intro (exists_twisted_poly d a) (exists_twisted_poly d b))
  have sees := k.sees cz le_rfl
  refine ⟨k.supportCondition, k.sees, ⟨θ * ξ, θ' * ζ, fun R _ _ _ => ?_⟩, k.first.twist am pos.1 p, k.second.twist low pos.2 q,
    (k.double.twist (am.add low.nef) pos.2 (q.mono (nef_of ((X.self.all.rich H).nef.smul_mem pos.2 am.nef)))).twist (am.add low.nef) pos.1
      (p.mono (nef_of ((X.self.all.rich H).nef.smul_mem pos.1 low.nef)))⟩
  let T := theoryOf H R X.self
  have euler := (Robustness.isTest_euler H R X.self (Lives Z X.self z)).1
  have second := two cz pz sees.2 euler (sums R).2.1
  have same (E) := (X.self.all.cox H).twist_eq (R := R) (g := b) (reg := X.self.all.regular H) (M := E)
  have away {E : (X.self.all.axes H).Mod R} (x : IsAway X.self z E) (y : T.LiesOn Z (Tests.Cox.ob E)) : IsAway X.self z ((tw _ _ b).obj E) ∧ T.LiesOn Z (Tests.Cox.ob ((tw _ _ b).obj E)) :=
    ⟨(Infinity.True.Finite.isClosed_thick (R := R) (X.self.all.cox H) (X.self.narrow H) (g := z) cz pz).twist b x, (congrArg (T.LiesOn Z) (same E)).mp (y.imp fun _ => T.kills_twist _)⟩
  have eq (M) (live : Lives Z X.self z M) : s (IsomorphismClass.out (T.twist b M)) = shifted s b (IsomorphismClass.out M) := by
    obtain ⟨f, -, sum⟩ := (sums R).2.1
    have k := away live.1 (by rw [Tests.Cox.isoClass_out]; exact live.2)
    exact (sum _ (live.twist cz pz b).1 (by rw [Tests.Cox.isoClass_out]; exact (live.twist cz pz b).2)).trans ((tsum_congr fun l =>
      congrArg (f l) ((Tests.Cox.isoClass_out _).trans ((congrArg (T.twist b) (Tests.Cox.isoClass_out M)).symm.trans (same _)))).trans (sum _ k.1 k.2).symm)
  obtain ⟨f, term, sum⟩ := (sums R).2.2
  refine ⟨one cz pz sees.1 euler (sums R).1, second, one (τ := (shifted τ b ·)) cz pz sees.1 (fun _ _ _ e x y w => ?_) ⟨fun l M => f l (T.twist b M), fun l =>
    ⟨fun _ _ _ t x y z => (term l).1 (T.ext_twist _ t) (x.twist cz pz b) (y.twist cz pz b) (z.twist cz pz b), fun x M live on =>
      ((term l).2 x _ (live.twist cz pz b) (on.imp fun _ => T.kills_twist _)).trans ?_⟩, fun E x y => (sum _ (away x y).1 (away x y).2).trans (tsum_congr fun l => congrArg _ (same E).symm)⟩⟩
  · beta_reduce; rw [← eq _ x, ← eq _ y, ← eq _ w]; exact add R (T.ext_twist _ e) (x.twist cz pz b) (y.twist cz pz b) (w.twist cz pz b)
  simp only [← Tests.Sheaves.op_mul]
  rw [op_derive, op_derive]
  have div (g : Deg H) : g.1 ∈ T.Div := (X.self.all.cox H).mem_div.2 ⟨g, rfl⟩
  exact congrArg (Fibres.derive H _ _ · 0) (funext fun g => (congrArg (s <| IsomorphismClass.out ·) (by rw [← T.twist_add (div g) (div b), add_comm, T.twist_add (div b) (div g)])).trans (eq _ (live.twist cz pz g)))

variable (d Φ Ψ) in
theorem eventually_exists_three_tests : ∀ᶠ H in polars P, ∀ (X : Summit.Model P d) {z : Deg H} ξ ζ, Cvx z.1 → 0 ≤ z.1 → SeesOnly X.self z (sharp pr) ∧ SeesOnly X.self z (sharp pr') →
    ∃ t s τ : Generic.Test (X.self.all.axes H), ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], (Sums X.self z Φ.1 ξ (t (R := R)) ∧ Sums X.self z Ψ.1 ζ (s (R := R)) ∧
      Generic.Doubles X.self z Φ.1 ξ (s <| IsomorphismClass.out ·) (τ (R := R))) ∧ (theoryOf H R X.self).Additive (Lives Z X.self z) (s <| IsomorphismClass.out ·) := by
  filter_upwards [First.isTest_double d Φ, First.isTest_double d Ψ] with H one two X z ξ ζ cz pz sees
  obtain ⟨⟨_, one⟩, _, two⟩ := And.intro (one X.self cz pz sees.1 ξ) (two X.self cz pz sees.2 ζ)
  choose t x using fun (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) => (one (Robustness.isTest_euler H R X.self _)).1
  choose s y using fun (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) => (two (Robustness.isTest_euler H R X.self _)).1
  have test (R : Type) (a : Ring R) (b : Algebra ℚ R) (c : BigLength R) := (two (Robustness.isTest_euler H R X.self _)).2 _ (y R a b c)
  choose τ w using fun (R : Type) (a : Ring R) (b : Algebra ℚ R) (c : BigLength R) => (one (test R a b c)).1
  exact ⟨t, s, τ, fun R _ _ _ => ⟨⟨x .., y .., w ..⟩, (test ..).1⟩⟩

variable (d) in
theorem exists_hasFull {ι : Type} {G G'} (first : Φ.IsUnder G) (second : Ψ.IsUnder G') (U : Tests.Flat.IsUnits fun p => (pr p).chain) (U' : Tests.Flat.IsUnits fun p => (pr' p).chain)
    (θ : MvPolynomial ι ℝ) {r : ℝ} (one : 1 ≤ r) : ∃ B > 0, ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {z W u : Deg H} {v : ι → Deg H} {ζ} {s : Generic.Test (X.self.all.axes H)},
      W.1 = Z → Cvx z.1 → 0 ≤ z.1 → (∀ (H' : (convex P).Convex) (y : Deg H'), H'.1 = u.1 ∨ H' = H → y.1 = z.1 → SeesOnly X.self y (sharp pr) ∧ SeesOnly X.self y (sharp pr')) → IsAmple (X.self.all.rich H) u →
      (∀ i, Dom (X.self.all.rich H) u (v i)) → Cvx (r • u.1 - G') → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums X.self z Ψ.1 ζ (s (R := R))) →
      (ζ = θ.rename (v · |>.1) → HasFull X z W u s B) ∧ ∀ {ξ} {τ : Generic.Test (X.self.all.axes H)}, Cvx (r • u.1 - G) →
        (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Generic.Doubles X.self z Φ.1 ξ (s <| IsomorphismClass.out ·) (τ (R := R))) → ξ * ζ = θ.rename (v · |>.1) → HasFull X z W u τ B := by
  obtain ⟨B, pos, k⟩ := exists_full d first second U U' θ one
  have more' := mul_pos pos (cost_twist_constant_pos d 1)
  refine ⟨_, more', k.mono fun H k X z W u v ζ s supportCondition cz pz sees am dom big sums => ?_⟩
  have key {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {b : ℕ} {h} {E : (X.self.all.axes H).Mod R} (cv : h - u ∈ (X.self.all.rich H).nef) (has : (kind X.self z (b • W)).Has h E) :=
    k supportCondition cz pz sees am dom big (First.has_any (Split.ample_of am cv) am.nef has) (sums R)
  have le {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {h} (E : (X.self.all.axes H).Mod R) (cv : h - u ∈ (X.self.all.rich H).nef) : B * size u E ≤ B * cost d 1 * size h E := by
    grw [size_le (Split.ample_of am cv).nef (((Dom.refl am.nef).mono cv).congr (one_smul ℝ h).symm rfl), mul_assoc]
  exact ⟨fun e => ⟨more', fun cv has => ((key cv has).1 e).trans (le _ cv)⟩, fun big sums e => ⟨more', fun cv has => ((key cv has).2 big (sums _) e).trans (le _ cv)⟩⟩

theorem HasFull.shrink (k : HasFull X z W (x • u) t B₁) (am : IsAmple (X.self.all.rich H) u) (pos : 0 < x) : HasFull X z W u t (B₁ * cost d x) :=
  ⟨mul_pos k.1 (cost_twist_constant_pos ..), fun {_ _ _ _ _ h E} (cv : h - u ∈ (X.self.all.rich H).nef) has => have high := Split.ample_of am cv
    (k.2 (h := x • h) (nef_of (b := x • h - x • u) ((X.self.all.rich H).nef.smul_mem pos.le cv)) (First.has_any high (high.smul pos).nef has)).trans
      ((mul_le_mul_of_nonneg_left (size_le high.nef (.refl (high.smul pos).nef) E) k.1.le).trans (mul_assoc ..).ge)⟩

def Spans (u : Deg H) (N : ℝ) (l : List (P → ℝ)) : Prop := ∀ υ ∈ l, ∃ v : Deg H, v.1 = N • (υ ⊔ 0) ∧ Cvx v.1 ∧ Cvx (u - v).1

theorem Spans.exists_vars {N l} (k : Spans u N l) (cv : Cvx u.1) :
    ∃ v : (P → ℝ) → Deg H, (∀ i, Dom (X.self.all.rich H) u (v i)) ∧ (Fibres.points l).rename (N • ·) = (l.map MvPolynomial.X).prod.rename (R := ℝ) (v · |>.1) := by
  have each (υ) : ∃ v, Dom (X.self.all.rich H) u v ∧ (υ ∈ l → v.1 = N • (υ ⊔ 0)) := (em (υ ∈ l)).elim (fun m => (k υ m).imp fun _ k => ⟨.of_nef k.2.1 k.2.2, fun _ => k.1⟩)
    fun no => ⟨0, .of_nef (zero_mem _) (by rwa [sub_zero]), (no · |>.elim)⟩
  choose v dom eq using each
  simp only [Fibres.points, map_list_prod, List.map_map]
  exact ⟨v, dom, congrArg _ (List.map_congr_left fun υ m => by simp [eq υ m])⟩

end FormsAsCovers.Summit.Prime.Lift

namespace FormsAsCovers.Summit.Main.Choices

open Prime.Lift Transport Filter Generic RamanujanBound
open Grand.Limit (IsConvex majorant)

variable {G : Given} (C : Choices G) [C.HasGrids] (s : ℝ) (a : Fin 2 → signs)

set_option maxHeartbeats 3200000 in
theorem exists_sixPartsOrZero : ∃ (B : Option (Fin 2) → ℝ) (D : Fin 2 → C.T.P → ℝ), (∀ i, 0 < B i) ∧ (∀ i, IsConvex (D i)) ∧ ∀ᶠ H in Fibres.polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
    ∀ ⦃z W : Deg H⦄ (N : ℝ), z.1 = C.fast ∘ C.place 0 → W.1 = (C.bandData.B s ∘ C.place 0)⁺ → letI ξ (i : Fin 2) := (Fibres.points (C.factorParameters a (some i)).lines).rename (N • ·)
    ∃ t₁ t₂ τ : Generic.Test (C.top.self.all.axes H), (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], (Sums C.top.self z (C.chosenFactorData s 1 (a 1).1).1 (ξ 1) (t₁ (R := R)) ∧
      Sums C.top.self z (C.chosenFactorData s 0 (a 0).1).1 (ξ 0) (t₂ (R := R)) ∧ Generic.Doubles C.top.self z (C.chosenFactorData s 1 (a 1).1).1 (ξ 1) (t₂ <| Tests.Cox.IsomorphismClass.out ·) (τ (R := R))) ∧
        (Robustness.theoryOf H R C.top.self).Additive (Lives (C.bandData.B s ∘ C.place 0)⁺ C.top.self z) (t₂ <| Tests.Cox.IsomorphismClass.out ·)) ∧
      ∀ (u : Fin 2 → Deg H) (r : Fin 2 → ℝ), (∀ i, IsAmple (C.top.self.all.rich H) (u i) ∧ 0 < r i ∧ IsConvex (r i • (u i).1 - D i ∘ C.place i) ∧
        Prime.Lift.Spans (r i • u i) N (C.factorParameters a (some i)).lines) → (∀ i, ∃ δ > (0 : ℝ), δ • majorant ≤ (u i).1) →
        TestTriple C.top (C.chosenFactorData s 1 (a 1).1) (C.chosenFactorData s 0 (a 0).1) z W (u 1) (u 0) t₁ t₂ τ
          (B (some 1) * cost C.dim (r 1)) (B (some 0) * cost C.dim (r 0)) (B none * cost C.dim (r 1 + r 0)) := by
  choose D cv under using fun i => (C.exists_isConvex_isUnder_comp_place s i (a i).1).choose_spec
  have U (i) : Tests.Flat.IsUnits fun p => (C.pr (C.place i p)).chain := ⟨(C.family_top i).chains.2, (C.family_top i).chains.3⟩
  choose B pos one using fun i => exists_hasFull C.dim (under i) (under i) (U i) (U i) ((C.factorParameters a (some i)).lines.map MvPolynomial.X).prod le_rfl
  obtain ⟨B₃, pos₃, two⟩ := exists_hasFull C.dim (under 1) (under 0) (U 1) (U 0) (((C.factorParameters a (some 1)).lines ++ (C.factorParameters a (some 0)).lines).map MvPolynomial.X).prod le_rfl
  refine ⟨(Option.elim · B₃ B), D, Option.rec pos₃ pos, cv, ?_⟩
  filter_upwards [eventually_all.2 one, two, eventually_exists_three_tests C.dim (C.chosenFactorData s 1 (a 1).1) (C.chosenFactorData s 0 (a 0).1)] with H one two tests large z W N ez eW
  obtain ⟨cz, pz⟩ : IsConvex z.1 ∧ 0 ≤ z.1 := ez ▸ (Summit.Near.Top.plus_legs C).1
  have sees (i) {y : Deg H} (cv : IsConvex y.1) (le : z ≤ y) := Prime.Strong.seesOnly_top C i C.top.self large cv (ez.ge.trans le)
  have other (i) {u : Deg H} {r : ℝ} (pos : 0 < r) (k : ∃ δ > (0 : ℝ), δ • majorant ≤ u.1) (H' : (convex C.Top).Convex) (y : Deg H') (e : H'.1 = (r • u).1 ∨ H' = H) (same : y.1 = z.1) :=
    Prime.Strong.seesOnly_top C i C.top.self (u := y) (e.elim (fun e => let ⟨δ, p, l⟩ := k; ⟨r * δ, mul_pos pos p, by rw [e, mul_smul]; exact smul_le_smul_of_nonneg_left l pos.le⟩) (· ▸ large))
      (same ▸ cz) (same.trans ez).ge
  obtain ⟨t₁, t₂, τ, sums⟩ := tests C.top _ _ cz pz ⟨sees 1 cz le_rfl, sees 0 cz le_rfl⟩
  refine ⟨t₁, t₂, τ, sums, fun u r k strict => ?_⟩
  have full (i) {t : Generic.Test (C.top.self.all.axes H)} (sums) : HasFull C.top z W (u i) t (B i * cost C.dim (r i)) :=
    let ⟨am, pos, big, spans⟩ := k i; let ⟨_, dom, eq⟩ := spans.exists_vars (X := C.top) (am.smul pos).nef
    ((one i (ζ := (Fibres.points (C.factorParameters a (some i)).lines).rename (N • ·)) (s := t) eW cz pz (fun _ y e f => ⟨other i pos (strict i) _ y e f, other i pos (strict i) _ y e f⟩) (am.smul pos) dom
      (by rw [one_smul]; exact big) sums).1 eq).shrink am pos
  have am := (k 1).1.add (k 0).1.nef; have pos := add_pos (k 1).2.1 (k 0).2.1
  have both : ∃ δ > (0 : ℝ), δ • majorant ≤ (u 1 + u 0).1 := let ⟨x, p, k⟩ := strict 1; let ⟨y, q, l⟩ := strict 0; ⟨x + y, add_pos p q, (add_smul ..).trans_le (add_le_add k l)⟩
  have more (i) : (r 1 + r 0) • (u 1 + u 0) - r i • u i ∈ (C.top.self.all.rich H).nef := by
    have x (i j) := (C.top.self.all.rich H).nef.smul_mem (k i).2.1.le (k j).1.nef
    revert i; exact Fin.forall_fin_two.2 ⟨Prime.Split.nef_of (add_mem (x 1 1) (add_mem (x 1 0) (x 0 1))), Prime.Split.nef_of (add_mem (x 0 0) (add_mem (x 1 0) (x 0 1)))⟩
  have up (i) {v} (l : IsConvex (r i • (u i).1 - v)) : IsConvex (((r 1 + r 0) • (u 1 + u 0)).1 - v) := (congrArg IsConvex (sub_add_sub_cancel _ (r i • (u i).1) v)).mp (IsConvex.add (more i) l)
  have spans (i) : Prime.Lift.Spans ((r 1 + r 0) • (u 1 + u 0)) N _ := fun υ m => ((k i).2.2.2 υ m).imp fun _ => .imp_right (.imp_right (up i))
  obtain ⟨_, dom, eq⟩ := Prime.Lift.Spans.exists_vars (X := C.top) (List.forall_mem_append.2 ⟨spans 1, spans 0⟩) (am.smul pos).nef
  exact ⟨eW, fun cv le => ⟨sees 1 cv le, sees 0 cv le⟩, ⟨_, _, fun R _ _ _ => (sums R).1⟩, full 1 fun R _ _ _ => (sums R).1.1, full 0 fun R _ _ _ => (sums R).1.2.1,
    ((two (s := t₂) eW cz pz (fun _ y e f => ⟨other 1 pos both _ y e f, other 0 pos both _ y e f⟩) (am.smul pos) dom (by rw [one_smul]; exact up 0 (k 0).2.2.1) fun R _ _ _ => (sums R).1.2.1).2
      (by rw [one_smul]; exact up 1 (k 1).2.2.1) (fun R _ _ _ => (sums R).1.2.2) (.trans (by simp [Fibres.points]) eq)).shrink am pos⟩

end FormsAsCovers.Summit.Main.Choices
