import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ValuesFromDensities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ScaleInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.DoubleTestNatural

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

set_option hygiene false in
local notation "↓↓" => Link.Proper.cx (groundProper Y) (Subtype.property (Tests.Space.polar H))

variable (d) in
theorem one_le_huge : 1 ≤ huge d := le_trans (by norm_num) (Far.Lift.le_huge (r := d) (n := 0))

theorem doubles_iso {z W h : Deg H} {Φ : Formula W.1} {ξ χ τ} {b : ℕ} {E F : (Y.all.axes H).Mod R} (k : Generic.Doubles Y z Φ ξ χ τ) (pos : 0 ≤ W.1) (am : IsAmple (Y.all.rich H) h)
    (x : (kind Y z (b • W)).Has h E) (y : (kind Y z (b • W)).Has h F) (e : Nonempty (E ≅ F)) : τ E = τ F :=
  let ⟨s, _, sum⟩ := k
  (sum E (isAway_of am x) (liesOn_of x pos)).trans ((tsum_congr fun l => congrArg (s l) (FormsAsCovers.Tests.Cox.ob_eq_ob_iff_nonempty_iso.2 e)).trans (sum F (isAway_of am y) (liesOn_of y pos)).symm)

variable {n L : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero L] [NeZero n] {φ ψ : Tests.Global.Lattices n L → ℝ} {σ σ' : ℝ} {Z : P → ℝ} {pr pr' : P → Graph.Pair n}

variable (X) in
def HasFull (z W u : Deg H) (t : Generic.Test (X.self.all.axes H)) (B : ℝ) : Prop := 0 < B ∧ ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {b : ℕ} {h : Deg H} {E : (X.self.all.axes H).Mod R},
  Cvx (h - u).1 → (kind X.self z (b • W)).Has h E → |t E| ≤ B * size h E

theorem HasFull.mono {y z W u : Deg H} {t B} (k : HasFull X y W u t B) (pos : 0 ≤ y.1) (le : y ≤ z) : HasFull X z W u t B := ⟨k.1, fun {R _ _ _ b _ _} cv has => by
  have sub := implies_factor (𝔸 := X.self.all.axes H) (kind X.self z (b • W)) ((X.self.all.cox H).form y) ((X.self.all.cox H).form (z - y))
  rw [(X.self.all.cox H).form_sub pos le] at sub
  exact k.2 cv ((sub R).2.1 _ _ has)⟩

variable (X) in
structure TestTriple (Φ : PullbackFormula Z pr φ σ) (Ψ : PullbackFormula Z pr' ψ σ') (z W u g : Deg H) (t s τ : Generic.Test (X.self.all.axes H)) (B₁ B₂ B₃ : ℝ) : Prop where
  supportCondition : W.1 = Z
  sees {y : Deg H} : Cvx y.1 → z ≤ y → SeesOnly X.self y (sharp pr) ∧ SeesOnly X.self y (sharp pr')
  sums : ∃ ξ ζ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums X.self z Φ.1 ξ (t (R := R)) ∧ Sums X.self z Ψ.1 ζ (s (R := R)) ∧
    Generic.Doubles X.self z Φ.1 ξ (s <| IsomorphismClass.out ·) (τ (R := R))
  first : HasFull X z W u t B₁
  second : HasFull X z W g s B₂
  double : HasFull X z W (u + g) τ B₃

section

variable {B : Ground} {N J : ℕ} {A : B.Tame tripleUltrafilter} {Q : Inner Y H A} {split : B.SplitsAt tripleUltrafilter} {p : Q.Poles split} {z W Φ g : Deg H} [Algebra ℚ (Op A.L)]
  [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (Θ : Ray X.self H N) (S : Setting p z W Φ g J) (c : B.Cell tripleUltrafilter)

def Setting.FaceTestValueNear (I : Sizes) (i : Bool) (h a o : Deg H) (t : Generic.Test (X.self.all.axes H)) (ρ v e : ℝ) : Prop := ∃ w Ξ u x,
  IsCentre (S.R i) S.corner w I.o I.T I.q I.K S.x g h a Ξ I.δ ∧ IsAmple (Y.all.rich H) u ∧ (∀ n ≤ Generic.reach d, n • u + x ∈ Ξ) ∧ ∀ᶠ m : ℕ in hyperfilter ℕ,
    Lift.RoundingTestNear (kind Y Θ.z ((Θ.β * (m + 1)) • Θ.W)) (u + (S.D.w m + 1) • Φ) ((((S.R i).twist S.cv).module split c m).twist (x + a)) (t <| ↓↓ <| (tw _ _ (o - x)).obj ·) ρ v e

structure TestValueConditions (I : Sizes) (δ₂ : ℝ) (t s τ : Generic.Test (X.self.all.axes H)) (row : Deg H) (a : Bool → Deg H) (ρ ρ₂ : ℝ) (u₁ : Fin (d + 1) → ℝ) (v : Bool → ℝ) (u e₁ e₂ e₃ : ℝ) : Prop where
  second (i) : S.FaceTestValueNear Θ c { I with δ := δ₂ } false g (a i) 0 s ρ₂ (v i) e₂
  first (k : Fin (d + 1)) : S.FaceTestValueNear Θ c I true (Θ.𝔹.h + g) row ((k + (numbers d).o) • g) t ρ (u₁ k) e₁
  double : S.FaceTestValueNear Θ c I true (Θ.𝔹.h + g) row 0 τ ρ u e₃

end

variable (d n L) in
set_option maxHeartbeats 4000000 in
theorem exists_joined : ∃ (o b w e : ℕ) (C₀ : ℝ), 1 ≤ C₀ ∧ ∀ {K o₀ T q J}, AreSizes d K o₀ T q J → e + Generic.reach d ≤ J → ∃ C > (0 : ℝ), ∀ {P : Type} [Divisors P] {Z ψ σ' φ σ}
    {pr pr' : P → Graph.Pair n} (Φ₁ : PullbackFormula (N := L) Z pr φ σ) (Φ₂ : PullbackFormula (N := L) Z pr' ψ σ'), ∀ᶠ H in polars P, ∀ {B : Ground} {N'} {X : Summit.Model P d} {Y : X.Over} {A : B.Tame tripleUltrafilter}
    {Q : Inner Y H A} {split} {p : Q.Poles split} {z Φ g row : Deg H} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {Θ : Ray X.self H N'} {S : Setting p z Θ.W Φ g J}
    {c : B.Cell tripleUltrafilter} {t s τ} {a : Bool → Deg H} {v : Bool → ℝ} {δ δ₂ ε ρ ρ₂ l u e₁ e₂ e₃ B₁ B₂ B₃ κ : ℝ} {u₁ : Fin (d + 1) → ℝ},
    TestTriple X Φ₁ Φ₂ Θ.z Θ.W Θ.𝔹.h g t s τ B₁ B₂ B₃ → huge d * |ε| * B₂ ≤ 1 → firstNorm d B₁ B₃ ε < κ → (∀ s ∈ injective X.self H, S.T.ev s ∈ injective X.self H) →
    (∀ m, S.D.n' m = (b + 1) * S.D.n m ∧ S.D.n' m ≤ Θ.β * (m + 1) ∧ Θ.D.h m = Θ.𝔹.h + (S.D.w m + 1) • Φ) → Cvx Θ.z.1 → Θ.z ≤ z ∧ Cvx (Φ - Θ.z).1 ∧ 0 < l →
    (∀ m {V : Type} [Ring V] [Algebra ℚ V] [BigLength V] {K : (X.self.all.axes H).Mod V}, (Θ.D.κ m).Has (Θ.D.h m) K → t K = l * Θ.D.t K) → (0 < δ ∧ C * δ ≤ ρ) ∧ 0 < δ₂ ∧ C * δ₂ ≤ ρ₂ →
    (∀ i, S.Sees ⟨o₀, T, q, K, δ₂⟩ false g (a i) g (d + (numbers d).o)) → S.Sees ⟨o₀, T, q, K, δ⟩ true (Θ.𝔹.h + g) row Θ.𝔹.h (Generic.reach d) →
    TestValueConditions Θ S c ⟨o₀, T, q, K, δ⟩ δ₂ t s τ row a ρ ρ₂ u₁ v u e₁ e₂ e₃ →
    Nonempty (Values ⟨o₀, T, q, K, δ⟩ row Θ S c s ε o w C₀ ρ ρ₂ δ₂ a v (B₂ * ((Scale.slack d + 1) * ρ₂) + e₂) ((∑ k, ((numbers d).z k).re * u₁ k + ε * u) / huge d / κ)
      ((weightNorm d * (cost d (d + (numbers d).o) * B₁ * ((Scale.slack d + 1) * ρ) + e₁) + |ε| * (B₃ * ((Scale.slack d + 1) * ρ) + e₃)) / huge d / κ) (l / κ)) := by
  obtain ⟨o, b, w, e, C₀, one, values⟩ := exists_values d n L
  refine ⟨o, b, w, e, C₀, one, fun {K o₀ T q J} sizes large => ?_⟩
  obtain ⟨C, C0, worth⟩ := sizes.faceTestValueNear_of_over (by omega)
  refine ⟨C, C0, fun {P _ Z _ _ _ _ pr pr'} Φ₁ Φ₂ => ?_⟩
  filter_upwards [values Φ₁, natural_of_any d Φ₁, natural_of_any d Φ₂, Generic.natural_of_doubles (d := d) Φ₁ Φ₂, canLift_any d Φ₂, First.isTest_double d Φ₂] with H values nat₁ nat₂ nat₃ can tests
  intro B N' X Y A Q split p z Φ g row _ _ Θ S c t s τ a v δ δ₂ ε ρ ρ₂ l u e₁ e₂ e₃ B₁ B₂ B₃ κ u₁ k small heavy halves ray cz pole value tiny ends middle ⟨second, first, double⟩
  have ⟨_, _, centre, _⟩ := middle
  obtain ⟨ξ, ζ, sums⟩ := k.sums
  have p₀ := Θ.le.1; have pz := p₀.trans pole.1; have pW : 0 ≤ Θ.W.1 := k.supportCondition ▸ Φ₁.eff.2; have nef : Cvx z.1 := (S.D.fits 0).nef; have sees := k.sees nef pole.1
  have more (m) (u : Deg H) : u + (S.D.w m + 1) • Φ - u ∈ (X.self.all.rich H).nef := nef_of (nsmul_mem (show Φ ∈ (X.self.all.rich H).nef from S.D.cvx) (S.D.w m + 1))
  have high (m) : IsAmple (X.self.all.rich H) (Θ.𝔹.h + g + (S.D.w m + 1) • Φ) := Split.ample_of centre.ample (more m _)
  have two (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : Sums X.self z Φ₂.1 ζ (s (R := R)) := Generic.Doubles.of_le p₀ pole.1 (sums R).2.1
  replace nat₁ := (nat₁ (Y := X.self) (t := t) k.supportCondition nef pz sees.1 fun R _ _ _ => Generic.Doubles.of_le p₀ pole.1 (sums R).1).2
  replace nat₂ := (nat₂ (Y := X.self) (t := s) k.supportCondition nef pz sees.2 two).2
  replace nat₃ := (nat₃ (Y := X.self) (t := s) (τ := τ) k.supportCondition nef pz sees.1 sees.2 fun R _ _ _ => ⟨two R, (sums R).2.2.of_le p₀ pole.1⟩).2
  have unit {u h t B} {b : ℕ} (k : HasFull X Θ.z Θ.W u t B) (nat : Generic.IsNatural (X.self.all.rich H) (kind X.self z (b • Θ.W)) h t) (cv : h - u ∈ (X.self.all.rich H).nef) :
      IsUnitTest (X.self.all.rich H) (kind X.self z (b • Θ.W)) h fun _ _ _ _ E => B⁻¹ * t E :=
    ⟨nat.smul (inv_pos.2 k.1), fun has => by rw [abs_mul, abs_inv, abs_of_pos k.1, inv_mul_le_iff₀ k.1]; exact (k.mono p₀ pole.1).2 cv has⟩
  have back {m κ h V B η v e} {t : (X.self.all.axes H).Mod (Op (c.Λ m).L)ᵐᵒᵖ → ℝ} (pos : 0 < B) (k : RoundingTestNear κ h V (B⁻¹ * t ·) η (B⁻¹ * v) ((Scale.slack d + 1) * η + |B⁻¹| * e)) :
      RoundingTestNear κ h V t η v (B * ((Scale.slack d + 1) * η) + e) := by
    simpa only [mul_inv_cancel_left₀ pos.ne', abs_inv, abs_of_pos pos, mul_add B] using k.mul B
  have flat {m h} {b : ℕ} {E : (Y.all.axes H).Mod (Op (c.Λ m).L)ᵐᵒᵖ} {Ψ : Formula Z} {ξ χ τ} (sums : Generic.Doubles X.self Θ.z Ψ ξ χ τ) (am : IsAmple (Y.all.rich H) h)
      (has : (kind Y Θ.z (b • Θ.W)).Has h E) (o x) {F} (other : (kind X.self Θ.z (b • Θ.W)).Has h (↓↓ E) → (kind X.self Θ.z (b • Θ.W)).Has h F)
      (e : Nonempty (F ≅ (tw _ _ o).obj (↓↓ E))) : τ F = τ (↓↓ ((tw _ _ (o - x)).obj ((tw _ _ x).obj E))) := by
    obtain rfl := k.supportCondition
    have up {E : (Y.all.axes H).Mod (Op (c.Λ m).L)ᵐᵒᵖ} (has : (kind Y Θ.z (b • Θ.W)).Has h E) : (kind X.self Θ.z (b • Θ.W)).Has h (↓↓ E) :=
      (groundProper Y).has_cx (Tests.Space.polar H).2 p₀ (nsmul_nonneg pW b) am.nef am has
    let f := ((groundProper Y).proper (Tests.Space.polar H).2).axes
    exact doubles_iso (Y := X.self) sums pW am (other (up has)) (up (First.has_tw am (First.has_tw am has x) _))
      (e.map (· ≪≫ (Far.Line.direct_tw f o E).some.symm ≪≫ (Far.Line.direct_iso f (twAdd (add_sub_cancel x o) E).symm).some))
  obtain ⟨⟨β, euler⟩, γ, tests⟩ := And.intro (exists_isTest X.self H 1) (tests X.self nef pz sees.2 ζ)
  have norm (m) {b : ℕ} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (X.self.all.axes H).Mod R} (has : (kind X.self z (b • Θ.W)).Has (g + (S.D.w m + 1) • Φ) E) :=
    (k.second.mono p₀ pole.1).2 (more m g) has
  refine values (h := Θ.𝔹.h + g) (I := ⟨o₀, T, q, K, δ⟩) (t := t) (τ := τ) (β := γ * β) halves k.supportCondition rfl (by have := reach_pos d; omega)
    (List.forall_mem_cons.2 ⟨⟨nef, sees.1⟩, List.forall_mem_singleton.2 ⟨cz, (k.sees cz le_rfl).1⟩⟩)
    (fun R _ _ _ => ⟨(sums R).1, ⟨_, _, two R⟩, (tests (χ := Period.Local.euler) ?_).2 _ (two R), (sums R).2.2.of_le p₀ pole.1, fun m b E has => ?_⟩)
    (can S.D.fits k.supportCondition pz sees.2 (fun m b => nat₂ b (S.D.fits m).ample) small fun R _ _ _ => ⟨two R, fun m _ _ => norm m⟩) ends
    ⟨middle, by rw [add_sub_cancel_left]; exact S.D.nef⟩ ray pole value (fun i => ?_) (fun j => ?_) ?_ k.first.1.le heavy
    fun R _ _ _ b h E cv => ⟨fun y m => (k.first.mono p₀ ((show ∀ y ∈ [z, Θ.z], Θ.z ≤ y by simpa using pole.1) y m)).2 cv, (k.double.mono p₀ pole.1).2⟩
  · have k := euler R; rw [map_one] at k
    exact ⟨by intro _ _ _ e _ _ _; apply k.1 e <;> trivial, k.2, by intro _ _; apply k.3; trivial⟩
  · have := size_nonneg (g + (S.D.w m + 1) • Φ) E; have := k.second.1
    grw [abs_mul, norm m has, ← mul_assoc, (le_mul_of_one_le_left (b := |ε| * B₂) (by positivity) (one_le_huge d)).trans ((mul_assoc ..).ge.trans small), one_mul]
  · obtain ⟨_, _, _, x, centre, am, rows, val⟩ := second i
    filter_upwards [worth c tiny.2.1 centre am rows ⟨⟨cz, p₀⟩, pole.1, pole.2.1⟩ pW, val] with m key val
    exact back k.second.1 (key (val.mul B₂⁻¹) tiny.2.2 ((S.D.le m).trans (ray m).2.1) (unit k.second (nat₂ _ (S.D.fits m).ample) (more m g)) fun E _ has =>
      congrArg _ (flat (sums _).2.1 (Split.ample_of am (more m _)) has 0 x id ⟨(twZero rfl _).symm⟩))
  · obtain ⟨_, _, _, x, centre, am, rows, val⟩ := first j
    filter_upwards [worth c tiny.1.1 centre am rows ⟨⟨cz, p₀⟩, pole.1, pole.2.1⟩ pW, val] with m key val
    have cu : Θ.𝔹.h ∈ (X.self.all.rich H).nef := Weak.isConvex_of_ample Θ.ample.1
    have test := (unit k.first (nat₁ (S.D.n' m) (high m)) (nef_of (S.D.fits m).ample.nef)).twist (x := d + (numbers d).o) (a := (j + (numbers d).o) • (g + (S.D.w m + 1) • Φ)) (high m)
      (((((Dom.refl (S.D.fits m).ample.nef).mono (nef_of cu)).smul (j + (numbers d).o).cast_nonneg).of_le (high m).nef (mod_cast by omega)).congr rfl (Nat.cast_smul_eq_nsmul ..))
    simp only [← mul_assoc, ← mul_inv] at test
    refine back (mul_pos (cost_twist_constant_pos ..) k.first.1) (key (val.mul _) tiny.1.2 ((S.D.le m).trans (ray m).2.1) test fun E withExtraUnit has => congrArg _
      (flat (sums _).1 (Split.ample_of am (more m _)) has _ x (First.has_tw (A := X.self.all.rich H) (Split.ample_of am (more m _)) · _) ?_))
    rw [smul_add, smul_smul]
    exact @twist_pole _ _ _ _ _ _ _ _ _ _ _ E _ (withExtraUnit.unit _ (Set.mem_insert ..)) _ _
  obtain ⟨_, _, _, x, centre, am, rows, val⟩ := double
  filter_upwards [worth c tiny.1.1 centre am rows ⟨⟨cz, p₀⟩, pole.1, pole.2.1⟩ pW, val] with m key val
  exact back k.double.1 (key (val.mul B₃⁻¹) tiny.1.2 ((S.D.le m).trans (ray m).2.1) (unit k.double (nat₃ _ (high m)) (more m _)) fun E _ has => 
    congrArg _ (flat (sums _).2.2 (Split.ample_of am (more m _)) has 0 x id ⟨(twZero rfl _).symm⟩))

end FormsAsCovers.Summit.Prime.Lift
