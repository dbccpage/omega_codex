import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.GroundRingTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Points

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main.Choices
open Filter RamanujanBound
open Grand.Limit (IsConvex majorant)
open FormsAsCovers.Summit.Generic (Sums Doubles)
open FormsAsCovers.Summit.Prime.Lift (IsTurned shifted doubles_plain isTurned_of)
variable {G : Given} (C : Choices G) [C.HasGrids] (s : ℝ) (a : Fin 2 → signs)

def AreNatural {H : (Summit.convex C.Top).Convex} (z : Deg H) (N : ℝ) (t₁ t₂ τ : Generic.Test (C.top.self.all.axes H)) : Prop :=
  letI ξ (i : Fin 2) := (Fibres.points (C.factorParameters a (some i)).lines).rename (N • ·); ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    Sums C.top.self z (C.chosenFactorData s 1 (a 1).1).1 (ξ 1) (t₁ (R := R)) ∧ Sums C.top.self z (C.chosenFactorData s 0 (a 0).1).1 (ξ 0) (t₂ (R := R)) ∧
      Doubles C.top.self z (C.chosenFactorData s 1 (a 1).1).1 (ξ 1) (t₂ <| Tests.Cox.IsomorphismClass.out ·) (τ (R := R))

def IsTwisted {H : (Summit.convex C.Top).Convex} (z : Deg H) (N : ℝ) (k : Option (Fin 2)) (t : Generic.Test (C.top.self.all.axes H)) (b : Deg H) : Prop :=
  ∃ u, Fibres.Finer.IsGroundTest C s a z u k ∧ IsTurned C.top (C.bandData.B s ∘ C.place 0)⁺ z t u (N ^ (C.factorParameters a k).lines.length) b

variable {C s a} in
theorem IsTwisted.exists_isGroundTest_isTurned {H : (Summit.convex C.Top).Convex} {z W : Deg H} {N k t b} (h : C.IsTwisted s a z N k t b) (e : W.1 = (C.bandData.B s ∘ C.place 0)⁺) :
    ∃ u, Fibres.Finer.IsGroundTest C s a z u k ∧ IsTurned C.top W.1 z t u (N ^ (C.factorParameters a k).lines.length) b := e ▸ h

theorem points_none : Fibres.points (C.factorParameters a none).lines = Fibres.points (C.factorParameters a (some 1)).lines * Fibres.points (C.factorParameters a (some 0)).lines := by
  have key (a b c e : C.Top → ℝ) : Fibres.points [a, b, c, e] = Fibres.points [b, e] * Fibres.points [a, c] := by simp only [Fibres.points, List.map, List.prod_cons, List.prod_nil]; ring
  exact key _ _ _ _

set_option maxHeartbeats 1600000 in
theorem eventually_twisted : ∀ᶠ H in Fibres.polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃z : Deg H⦄ ⦃N t₁ t₂ τ⦄, z.1 = C.fast ∘ C.place 0 → N ≠ 0 → C.AreNatural s a z N t₁ t₂ τ →
    ∀ b c, C.IsTwisted s a z N (some 1) (shifted t₁ b) b ∧ C.IsTwisted s a z N (some 0) (shifted t₂ c) c ∧ C.IsTwisted s a z N none (shifted (shifted τ c) b) (c + b) := by
  refine (Prime.Lift.First.isTest_double C.dim (C.chosenFactorData s 0 (a 0).1)).mp ((eventually_all.2 fun i => (C.factorParameters a (some i)).lines.finite_toSet.eventually_all.2 fun υ m =>
    show ∀ᶠ H in Fibres.polars C.Top, υ ⊔ 0 ∈ Deg H from Fibres.polars_mem (Tests.Space.mem_div (Y := Summit.convex C.Top) (Prime.Strong.convex_lines (C := C) a i υ m).1)).mono ?_)
  intro H mem tests big z N t₁ t₂ τ ez N0 natural b c
  obtain ⟨cz, pz⟩ : IsConvex z.1 ∧ 0 ≤ z.1 := ez ▸ (Summit.Near.Top.plus_legs C).1
  have sees := Prime.Strong.seesOnly_top C 0 C.top.self big cz ez.ge
  obtain ⟨_, tests⟩ := tests C.top.self cz pz sees ((Fibres.points (C.factorParameters a (some 0)).lines).rename (N • ·))
  have ne (n : ℕ) := pow_ne_zero n N0
  have plain (i) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Z} {Φ : Fibres.Formula Z} {t : (C.top.self.all.axes H).Mod R → ℝ}
      (k : Sums C.top.self z Φ ((Fibres.points (C.factorParameters a (some i)).lines).rename (N • ·)) t) :
      Sums C.top.self z Φ (Fibres.points (C.factorParameters a (some i)).lines) ((N ^ (C.factorParameters a (some i)).lines.length)⁻¹ * t ·) :=
    doubles_plain (mem i) (Generic.Lives.thick cz pz sees) ⟨_, Robustness.isTest_euler H R C.top.self _⟩ k (one_smul ℝ _).symm (inv_mul_cancel₀ (ne _))
  refine ⟨⟨_, ?_, isTurned_of (fun R _ _ _ => ⟨Period.Local.euler, (natural R).1⟩) (ne _) b⟩, ⟨_, ?_, isTurned_of (fun R _ _ _ => ⟨Period.Local.euler, (natural R).2.1⟩) (ne _) c⟩,
    _, ?_, (isTurned_of (fun R _ _ _ => ⟨_, (natural R).2.2⟩) (ne _) c).twist b⟩
  · exact fun R _ _ _ => plain 1 (natural R).1
  · exact fun R _ _ _ => plain 0 (natural R).2.1
  exact ⟨1, fun _ _ _ _ E => (N ^ (C.factorParameters a (some 0)).lines.length)⁻¹ * t₂ E, _, _, C.points_none a, fun R _ _ _ => ⟨plain 0 (natural R).2.1,
    doubles_plain (k := (N ^ 2)⁻¹) (mem 1) (Generic.Lives.thick cz pz sees) ⟨_, (tests (Robustness.isTest_euler H R C.top.self _)).2 _ (natural R).2.1⟩ (natural R).2.2 rfl
      (show (N ^ 4)⁻¹ * N ^ 2 = _ by field_simp)⟩⟩

end FormsAsCovers.Summit.Main.Choices
