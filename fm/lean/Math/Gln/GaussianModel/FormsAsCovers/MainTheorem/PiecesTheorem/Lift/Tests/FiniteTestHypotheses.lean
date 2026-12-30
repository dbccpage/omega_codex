import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.GenericHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.FullNorm

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Finset Robustness Robustness.Ranks Fibres NumberField Generic
open Grand.Limit (Divisors)
open FormsAsCovers.Tests.Cox (ob IsomorphismClass.out)
open FormsAsCovers.Summit.Far.Lift (numbers huge)
open FormsAsCovers.Shear (tw)
open Split (nef_of)

variable {P : Type} [Divisors P] {Z : P → ℝ} {n N d : ℕ} [NeZero d] [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n}
  {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ}

theorem exists_depths {X : Summit.Model P d} {H} {z W Φ g : Deg H} (am : IsAmple (X.self.all.rich H) g) (cz : z ∈ (X.self.all.rich H).nef) (big : Φ - z ∈ (X.self.all.rich H).nef)
    (ne : ∀ j : ℕ, g + j • Φ ≠ 0) (dom : Dom (X.self.all.rich H) Φ W) (concave : ∃ k : ℕ, Grand.Limit.IsConvex (k • z - W).1)
    {K J : ℕ} (large : K ≤ J ∧ d < J ∧ huge d ≤ J) (K0 : 0 < K) {n b n' : ℕ → ℕ} (le : n ≤ b) (less : b ≤ n') (pos : ∀ m, 0 < n' m) :
    ∃ D : Depths X z W Φ g K, D.n = n ∧ D.n' = b ∧ ∀ m, D.w m + 1 = J * n' m := by
  have nef : Φ ∈ (X.self.all.rich H).nef := nef_of (add_mem big cz)
  have key {x : ℝ} {W} (dom : Dom (X.self.all.rich H) Φ W) (pos : 0 < x) (l : x ≤ J) {b m} (u : b ≤ n' m) : Dom (X.self.all.rich H) (x⁻¹ • (g + (J * n' m) • Φ)) (b • W) :=
    (((dom.smul b.cast_nonneg).of_le nef (show _ ≤ x⁻¹ * (J * n' m) by rw [le_inv_mul_iff₀ pos]; gcongr)).mono
      (nef_of ((X.self.all.rich H).nef.smul_mem (inv_pos.2 pos).le am.nef))).congr rfl (Nat.cast_smul_eq_nsmul ..)
  have more (m) := Nat.le_mul_of_pos_right J (pos m)
  have eq (m) : J * n' m - 1 + 1 = J * n' m := by have := more m; omega
  refine ⟨⟨n, b, (J * n' · - 1), le, am.nef, fun m => by have := more m; omega, fun m => ?_, fun _ => ne _, fun m => ?_, big⟩, rfl, rfl, eq⟩ <;> rw [eq]
  · exact ⟨am.add (nsmul_mem nef _), cz, (key ((Dom.refl cz).mono big) Far.Lift.huge_pos large.2.2 (pos m)).congr rfl (one_nsmul z), concave⟩
  exact List.forall_mem_cons.2 ⟨key dom (mod_cast K0) (mod_cast large.1) ((le m).trans (less m)), List.forall_mem_singleton.2 (key dom (mod_cast K0) (mod_cast large.1) (less m))⟩

variable (d) in
theorem canLift_any (Φ : PullbackFormula Z pr f σ) : ∀ᶠ H in polars P, ∀ {ξ} {X : Summit.Model P d} {z W : Deg H} {h : ℕ → Deg H} (k : ∀ m, Fits X z W (h m)) {t : Generic.Test (X.self.all.axes H)} {ε B},
    W.1 = Z → 0 ≤ z.1 → SeesOnly X.self z (sharp pr) → (∀ m (b : ℕ), Generic.IsNatural (X.self.all.rich H) (kind X.self z (b • W)) (h m) t) → huge d * |ε| * B ≤ 1 →
    (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums X.self z Φ.1 ξ (t (R := R)) ∧
      ∀ m (b : ℕ) (E : (X.self.all.axes H).Mod R), (kind X.self z (b • W)).Has (h m) E → |t E| ≤ B * size (h m) E) → CanLift k t ε :=
  (computes_ground (d := d) (Φ := Φ.1) (sharp pr)).mono fun _ scale _ _ _ _ _ k _ _ _ e pz sees natural tiny sums =>
    ⟨⟨pz, e ▸ Φ.eff.2⟩, fun m R _ _ _ => (k m).isTest (e ▸ Φ.eff.2) (natural m) tiny ((sums R).2 m), fun V _ p => (scale e (k 0).nef pz sees _ V (sums _).1 (sums _).1 p ·)⟩

theorem doubles_out {X : Summit.Model P d} {Y : X.Over} {H} {z : Deg H} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Φ : Formula Z} {ξ χ τ} (k : Generic.Doubles (R := R) Y z Φ ξ χ τ)
    (cz : Grand.Limit.IsConvex z.1) (pz : 0 ≤ z.1) {E} (x : IsAway Y z E) (y : (theoryOf H R Y).LiesOn Z (ob E)) : τ (IsomorphismClass.out (ob E)) = τ E := by
  obtain ⟨_, -, e⟩ := k
  have same : ob (IsomorphismClass.out (ob E)) = ob E := Quotient.out_eq _
  rw [e E x y, e _ (x.out cz pz) (by rwa [same]), same]

variable (d) in
theorem eventually_norm (Φ : PullbackFormula Z pr f σ) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {z W p : Deg H} (ξ β), W.1 = Z → Grand.Limit.IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) →
    IsAmple (Y.all.rich H) p → ∃ B ≥ 0, ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {χ τ}, (theoryOf H R Y).IsTest (Lives Z Y z) β χ → Generic.Doubles Y z Φ.1 ξ χ τ →
      ∀ {h E}, h - p ∈ (Y.all.rich H).nef → First.IsNil h (kind Y z W) ((Y.all.cox H).form W) E → |τ E| ≤ B * size h E := by
  refine (First.isTest_double d Φ).mono fun H all X Y z W p ξ β e cz pz sees am => ?_
  obtain ⟨B, all⟩ := all Y cz pz sees ξ
  obtain ⟨K, dom, K0⟩ := ((am.eventually (Y.all.axes H).h).and (eventually_ge_atTop 0)).exists
  have := cost_twist_constant_pos d K
  refine ⟨|B * β| * cost d K, by positivity, fun {R} _ _ _ χ τ test sums h E le nil => ?_⟩
  have ample := Split.ample_of am le
  obtain ⟨x, y⟩ := nil.lives ample (e ▸ Φ.eff.2)
  subst e
  have k := ((all test).2 τ sums).3 (M := ob E) ⟨x.out cz pz, y⟩
  beta_reduce at k
  rw [doubles_out sums cz pz x y, show (theoryOf H R Y).mass (ob E) = ‖E‖ from Tests.Cox.mass_isoClass, ← size_polar] at k
  rw [mul_assoc]
  exact k.trans (mul_le_mul (le_abs_self _) (size_le ample.nef (dom.mono (nef_of ((Y.all.rich H).nef.smul_mem K0 le))) E) (size_nonneg ..) (abs_nonneg _))

variable (d) in
noncomputable def firstNorm (B D ε : ℝ) : ℝ := B ⊔ (∑ n : Fin (d + 1), |((numbers d).z n).re / huge d| * (B * cost d (n + (numbers d).o)) + |ε / huge d| * D)

variable (d n N) in
set_option maxHeartbeats 1600000 in
theorem exists_doubles : ∃ (o b w e : ℕ) (C : ℝ), 0 < e ∧ 1 ≤ C ∧ ∀ {f : Tests.Global.Lattices n N → ℝ} {σ}
    {P : Type} [Divisors P] {Z} {pr : P → Graph.Pair n} (Φ : PullbackFormula Z pr f σ), ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over}
    {z W g p : Deg H} {s t τ : Generic.Test (Y.all.axes H)} {ξ β ε}, letI A := Y.all.rich H; Rate.Moves (Y.all.deg H) .univ → IsAmple A g → p - g ∈ A.nef → W.1 = Z → z ∈ A.nef → 0 ≤ z.1 →
    SeesOnly Y z (sharp pr) → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums Y z Φ.1 ξ (t (R := R)) ∧ (∃ (Ψ : Formula Z) (ζ : _), Sums Y z Ψ ζ (s (R := R))) ∧
      (theoryOf H R Y).IsTest (Lives Z Y z) β (s <| IsomorphismClass.out ·) ∧ Generic.Doubles Y z Φ.1 ξ (s <| IsomorphismClass.out ·) (τ (R := R))) →
    ∀ {B D L : ℝ}, 0 ≤ B → firstNorm d B D ε < L → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (b : ℕ) h (E : (Y.all.axes H).Mod R), h - p ∈ A.nef → (kind Y z (b • W)).Has h E →
      |t E| ≤ B * size h E ∧ |τ E| ≤ D * size h E) → ∀ (j : Deg H) (m : ℕ), j - (d + 1) • z ∈ A.nef → Dom A ((e : ℝ)⁻¹ • (g + j)) (((b + 1) * m) • W) →
      ∀ {R V : Type} [GaussianFoundations.Laurent.OpField R] [Algebra ℚ Rᵐᵒᵖ] [Ring V] [Algebra ℚ V] [BigLength V] {T : Halves _},
      (∀ (b : ℕ) (E : (Y.all.axes H).Mod Rᵐᵒᵖ), (kind Y z (b • W)).Has (g + j) E → |ε * s E| ≤ size (g + j) E) → (∀ s ∈ (kind Y z W).U, T.ev s ∈ (kind Y z W).U) →
      ∀ Λ : Lifter (R := Rᵐᵒᵖ) T (kind Y z (((b + 1) * m) • W)) (g + j) (numbers d).N (fun E => ((Far.Lift.charge (g + j) E).re + ε * s E) / huge d) V,
        Λ.Doubles A (p + j) (kind Y z (m • W)) (t · / L)
          (fun E => ((First.weights d (g + j)).linearCombination ℝ (fun a => t ((tw _ _ a).obj E)) + ε / huge d * τ E) / L) (breadth d) o w C := by
  obtain ⟨o, b, w, e, C, e0, main⟩ := First.exists_round (n := n) (N := N) (d := d) (numbers d).N (breadth d)
  refine ⟨o, b, w, e, max C 1, e0, le_max_right .., fun {_ _ P} _ Z pr Φ => (main Φ).mono ?_⟩
  intro H main X Y z W g p s t τ ξ β ε moves am le eq cz pz sees sums B D L B0 large norm j m wide dom R V _ _ _ _ _ T small even Λ S J π _ η pos has reg flat
  have ample := Split.ample_of am le
  have big := (sup_lt_iff.1 large).1; replace large := (sup_lt_iff.1 large).2.le
  have cv : j ∈ (Y.all.rich H).nef := nef_of (add_mem wide (nsmul_mem cz (d + 1)))
  have low := am.add cv; have high := ample.add cv
  have more : p + j - p ∈ (Y.all.rich H).nef := nef_of cv
  have less : p + j - (g + j) ∈ (Y.all.rich H).nef := nef_of le
  obtain ⟨source, ⟨_, _, finite⟩, test, doubles⟩ := sums Rᵐᵒᵖ
  have eff : 0 ≤ W.1 := eq ▸ Φ.eff.2
  replace norm {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} (nil : First.IsNil (p + j) (kind Y z W) ((Y.all.cox H).form W) E) :=
    norm R nil.2.choose _ E more ⟨nil.1.thick, fun _ m => Set.mem_singleton_iff.1 m ▸ kills_iff.1 (First.form_nsmul (Y := Y) eff nil.2.choose ▸ nil.2.choose_spec), nil.1.unit⟩
  refine (main (s := (s ·)) (t := t) moves low eq cz pz sees less (nef_of (b := g + j - (d + 1) • z) (add_mem am.nef wide)) dom source (sums V).1 test doubles
    (B0.trans_lt big) (fun E nil => ⟨?_, ?_, ?_⟩) (fun E nil => (norm nil).1.trans (mul_le_mul_of_nonneg_right big.le (size_nonneg ..))) Λ even π pos has (fun _ _ => le_rfl)
    (fun c m => reg c (by rw [Nat.cast_smul_eq_nsmul]; exact ⟨nef_of (add_mem m.1 (nsmul_mem high.nef (w + 1))), m.2⟩)) flat).elim fun _ ⟨Q, x, y, _, u, l, _⟩ =>
      have k := mul_le_mul_of_nonneg_right (le_max_left C 1) pos.le; ⟨_, Q, near_iso x (.refl _) k, near_iso y (.refl _) k, l.trans k,
        fun θ m => (u θ m).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Kind.gauge_nonneg m.1))⟩
  · have k := First.IsNil.lives (W := W) nil high eff
    exact (doubles_out finite cz pz k.1 (eq ▸ k.2)).symm
  · exact nil.2.elim fun b l => small b E (First.has_any high low.nef ⟨nil.1.thick, fun _ m => Set.mem_singleton_iff.1 m ▸ kills_iff.1 (First.form_nsmul (Y := Y) eff b ▸ l), nil.1.unit⟩)
  have := size_nonneg (p + j) E
  simp only [First.weights, map_sum, Finsupp.linearCombination_single, smul_eq_mul]
  grw [abs_add_le, abs_sum_le_sum_abs, ← large, add_mul, sum_mul]
  simp only [abs_mul, mul_assoc]
  gcongr with n; swap; exact (norm nil).2
  exact (norm (nil.twist high _)).1.trans (mul_le_mul_of_nonneg_left (size_tw high.nef
    ((((Dom.refl low.nef).mono less).smul (by positivity)).congr rfl (by module)) E) B0)

end FormsAsCovers.Summit.Prime.Lift
