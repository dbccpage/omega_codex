import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.UniformLine

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound Robustness.Link
open Grand.Limit (Divisors IsConvex majorant)
open Fibres (polars sharp)
open Products.Rough (shift)
open Robustness.Covers (Cvx)
open Robustness.Degrees (IsLean)
open FormsAsCovers.Shear (tw)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}
variable {P₀ : Type} [Divisors P₀] {d₀ m M S : ℕ} {X₀ : Summit.Model P₀ d₀} {β : Type} [Finite β] {A : β → (convex P).Convex} [Grand.HasField m]
  [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld m))] [NeZero M] [NeZero m] {pr : P → Graph.Pair m} {F : Tests.Global.Lattices m M → ℝ} {σ c ι : ℝ} {ξ : β → Tests.Poly P}
  {π : P → P₀} {V z : P₀ → ℝ} {Q J : ℕ → P₀ → ℝ} {𝒞 : Cone P} {Z : P₀ × ℝ → ℝ}

set_option maxHeartbeats 1600000 in
theorem Factor.eventually_rounds (T : Factor X X₀ pr F σ π V z Q 𝒞) (ι0 : 0 < ι) (heavy : ι⁻¹ ≤ S) (cZ : IsConvex Z) (c0 : 0 ≤ c)
    (steady : BoundsBandWeight X₀.line (fun H => T.r⁻¹ • lineTest d₀ T.ζ V T.r H) Q Z V (fun i => strict (V - (i : ℝ) • z) T.r) ι) (major : ∀ j, IsConvex (J j) ∧ V⁺ ≤ J j)
    (vars : ∀ k, ∀ u ∈ (ξ k).vars, u ∈ Deg (A k)) (K) {b : ℝ} (b0 : 0 < b) : ∀ᶠ j in atTop, ∃ (B : (convex _).Convex) (R : P₀ → ℝ) (l : _), IsConvex R ∧
      ∀ {H} {W : Deg H} (Λ : Ribs X W), B.1 ∘ Prod.map π (id : ℝ → ℝ) ∈ Deg Λ.H' → Λ.τ = T.r⁻¹ • lineTest d (T.ζ.pull π) (V ∘ π) T.r Λ.H' →
      (∀ i, (Λ.Ω i).1 = (S : ℝ) • ribbonData c T.r V z Z i ∘ Prod.map π id ∧ (Λ.w i).K.1 = (strict (V - (i : ℝ) • z) T.r)⁺ ∘ Prod.map π id ∧ (Λ.F i).1 = fun p => Z (π p, 0) + J i (π p)) →
      ∀ k (q : ℚ), 0 < q → ∀ ⦃U : Deg H⦄, U.1 = b • Q j ∘ π + (q : ℝ) • (A k).1 → (Λ.turn ((ξ k).rename ((q : ℝ) • ·))).Rounds U K S (R ∘ π) l := by
  have r0 := T.pos; have S0 := (inv_pos.2 ι0).trans_le heavy
  have lifted (k) : ∀ u ∈ ((ξ k).rename (· ∘ (Prod.fst : P × ℝ → P))).vars, u ∈ Deg ⟨_, convex_fst (A k).2⟩ := fun _ m =>
    let ⟨u, m, e⟩ := MvPolynomial.mem_vars_rename _ _ m; e ▸ (vars k u m).imp fun _ => .imp convex_fst convex_fst
  choose C _ linear using fun k => exists_linear X.line X₀.line (Tests.Cox.const (d + 1) 0) (lifted k) K
  obtain ⟨C', C0, most⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 (eventually_ge_atTop <| C ·))).exists
  refine (steady b b0).elim fun a k => k.2.mono fun j bounds => ?_
  let G (i : ℕ) := strict (V - (i : ℝ) • z) T.r
  have roofs (i : ℕ) := (isConvex_roof_and_dominates (G := G i) (convex_strict ((T.nef.2.1.add (T.nef.2.2.const_mul i.cast_nonneg)).congr fun _ => by dsimp; ring) _)).1
  have cF (i) := (convex_mid cZ).add (major i).1
  obtain ⟨H₀, big₀, bounds, terms, mZ, mQ, mends, mG⟩ := Fibres.exists_big_polar X₀.line (bounds.and (T.vars.and (((eventually_deg cZ).and (eventually_deg (convex_fst (convex_mid cZ)))).and
    ((eventually_deg (convex_fst (T.polytope j))).and ((eventually_deg convex_ends).and
      (eventually_countable_forall.2 fun i => (eventually_deg (roofs i)).and (eventually_deg (convex_fst (major i).1))))))))
  choose! l l0 bounds using (bounds big₀).2
  obtain ⟨e, e0, -, sloped⟩ := ((eventually_gt_atTop 0).and (Robustness.ExactTestTheory.eventually_sloped H₀.2)).exists
  refine ⟨H₀, fun p => (2 * e)⁻¹ * H₀.1 (p, 0), fun ρ => C' * l (ρ * (2 * e)⁻¹), (convex_mid H₀.2).const_mul (by positivity), fun {H W} Λ dom₀ test eqs k x x0 U eU => ?_⟩
  have cA := convex_fst (Divisors.smul_mem (Rat.cast_pos.2 x0).le (A k).2)
  refine ⟨(2 * e)⁻¹ • ((⟨_, dom₀⟩ : Deg Λ.H') + e • Λ.k.tips), ((T.hom.line.isPull.convex H₀.2).add (convex_ends.const_mul e0.le)).const_mul (by positivity), fun y => ?_,
    funext fun p => show (2 * e)⁻¹ * (H₀.1 (π p, 0) + e * |0|) = _ by simp, fun ρ ρ0 => ⟨mul_pos C0 (l0 _ (by positivity)), fun E long => ?_⟩⟩
  · change (2 * e)⁻¹ * (H₀.1 (π y.1, y.2) + e * |y.2|) - (2 * e)⁻¹ * (H₀.1 (π y.1, 0) + e * |0|) ∈ _
    have := abs_le.1 (sloped (π y.1, y.2))
    rw [← mul_sub, abs_zero, Set.mem_Icc, le_inv_mul_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]; constructor <;> linarith only [this.1, this.2]
  replace long : (S : ℝ) ≤ E := mod_cast long; have E0 := S0.trans_le long
  refine (bounds (ρ * (2 * e)⁻¹) (by positivity) (S / E) ⟨by positivity, (div_le_one E0).2 long⟩ 1 one_pos).mono fun i bounds o n p g late past twist => ?_
  have n0 (m) : (0 : ℝ) < n m := Nat.cast_pos.2 (late m).pos
  obtain ⟨q, eq⟩ : ∃ q : ℕ → Deg H₀, ∀ m x, (q m).1 x = b * Q j x.1 + ρ * (2 * e)⁻¹ * H₀.1 x + E * n m * (Z (x.1, 0) + J o x.1 + |x.2| + (S / E * (Z x + J o x.1) + S / E * convexMajorant (G i) x)) :=
    ⟨fun m => b • ⟨_, mQ⟩ + (ρ * (2 * e)⁻¹) • (convex _).polar H₀ + (E * n m : ℝ) • (⟨_, mZ.2⟩ + ⟨_, (mG o).2⟩ + ⟨_, mends⟩ +
      ((S / E : ℝ) • (⟨_, mZ.1⟩ + ⟨_, (mG o).2⟩) + (S / E : ℝ) • ⟨_, (mG i).1⟩)), fun _ _ => rfl⟩
  have nef (m) : IsConvex (q m).1 := ((((convex_fst (T.polytope j)).const_mul b0.le).add (IsConvex.const_mul (c := ρ * (2 * e)⁻¹) H₀.2 (by positivity))).add
    ((((convex_fst (cF o)).add convex_ends).add (((cZ.add (convex_fst (major o).1)).add (roofs i)).const_mul (div_pos S0 E0).le)).const_mul (mul_pos E0 (n0 m)).le)).congr fun _ => by
      rw [eq]; dsimp; ring
  have thick (m) : (E * n m : ℝ) * (E : ℝ)⁻¹ = n m := by field_simp
  obtain ⟨-, norm, -⟩ := bounds (E : ℝ)⁻¹ ⟨by positivity, by grw [← heavy]; exact le_of_eq (by field_simp)⟩ (major o) (mG o).2 (N := fun m => E * n m) (q := q)
    (fun m => (Nat.one_le_cast.2 (late m).pos).trans (thick m).ge) ((tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (late · |>.le) tendsto_id)).const_mul_atTop E0) nef
    fun m => IsConvex.zero.congr fun _ => by rw [eq]; exact (sub_self _).symm
  have turn {ξ' : Tests.Poly P} (x : ℝ) (τ : Test Λ.H') (g) : x • turned d ξ' 0 τ ∘ₗ shift g = turned d ξ' g (x • τ) := by rw [twisted_shift, zero_add]; rfl
  rw [show (Λ.turn _).test E n g = _ from funext fun _ => turn .., test]
  refine (linear k (A' := ⟨_, cA⟩) ⟨x, Rat.cast_pos.2 x0, by rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl, rfl⟩ T.hom.line dom₀ norm (l0 _ (by positivity)).le
    (fun m _ _ _ _ M => congrArg (fun y => E * n m * (T.r⁻¹ * y)) ((hilbertTest_pull T.hom.line dom₀ terms M).trans (by simp only [lineTest, Summit.Exact.Class.pull_pull]; rfl))) nef (fun m => ?_)
    fun m => forall_eq.2 ⟨smul_nonneg (by positivity) (smul_nonneg (by positivity) (posPart_nonneg _)), show _ = n m • (Λ.w i).K.1 by
      rw [smul_smul, thick, ← Nat.cast_smul_eq_nsmul ℝ, (eqs i).2.1]; rfl⟩).mono (mul_le_mul_of_nonneg_right (most k) (l0 _ (by positivity)).le)
  have all : IsConvex fun y => (Λ.ray E n p m).1 y - ((q m).1 (π y.1, y.2) + x * (A k).1 y.1) :=
    (((isConvex_val (past m)).add (convex_ends.const_mul (half_pos ρ0).le)).add (T.hom.line.isPull.convex ((((convex_fst (cF o)).const_mul (sub_nonneg.2 long)).add
      (((convex_fst (convex_mid cZ)).add (convex_ends.const_mul (c := c + 2 * T.r) (by positivity))).const_mul S0.le)).const_mul (n0 m).le))).congr fun y => by
      change (p m).1 y - (U.1 y.1 + 0 * Λ.H'.1 y + n m * (2 * E * (Λ.F o).1 y.1 + (Λ.Ω i).1 y)) - ρ * ((2 * e)⁻¹ * (H₀.1 (π y.1, y.2) + e * |y.2|)) + _ + _ = (p m).1 y + E * n m * |y.2| - _
      rw [eq, eU, (eqs i).1, (eqs o).2.2]; dsimp [Prod.map, ribbonData, G]; field_simp; ring
  exact ⟨(all.add cA).congr fun _ => by dsimp [Prod.map]; ring, (all.add (T.hom.line.isPull.convex (nef m))).congr fun _ => by dsimp [Prod.map]; ring, twist m⟩

end FormsAsCovers.Summit.Prime.Strong
