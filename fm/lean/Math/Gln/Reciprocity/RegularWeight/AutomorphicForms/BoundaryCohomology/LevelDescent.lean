import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Mathlib.RepresentationTheory.Coinduced
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.ElementarySymmetricFunctions
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
section
open CategoryTheory ArithmeticGroupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps MiddleDegreeVanishing.FunctionModuleTranslation MiddleDegreeVanishing.CosetTrivialization
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology
namespace LevelDescentEmbedding
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
variable {K' K : Subgroup 𝒢} {Δ : Type} [Group Δ] {a' : (Level.triv S K').Act T} {π : K →* Δ}
variable (D : Datum a' π) (ι : Γ →* 𝒢) (N : Rep.{0} S Δ)
def evE : (equivariantFunctionRep D ι (coind1 N)).V ≃ₗ[T] (coefficientModule a' (1 : Representation S Γ N.V) ι).V :=
  LinearEquiv.ofBijective (evalOne D ι N).l (evalOne_bij D ι N)
theorem evE_rho (γ : Γ) (x : (equivariantFunctionRep D ι (coind1 N)).V) :
    evE D ι N ((equivariantFunctionRep D ι (coind1 N)).ρ γ x) = (coefficientModule a' (1 : Representation S Γ N.V) ι).ρ γ (evE D ι N x) :=
  (evalOne D ι N).h γ x
theorem evE_symm_rho (γ : Γ) (y : (coefficientModule a' (1 : Representation S Γ N.V) ι).V) :
    (evE D ι N).symm ((coefficientModule a' (1 : Representation S Γ N.V) ι).ρ γ y) = (equivariantFunctionRep D ι (coind1 N)).ρ γ ((evE D ι N).symm y) :=
  (evE D ι N).injective (by rw [evE_rho, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
def shiftShortExact : RepShortExact (equivariantFunctionRep D ι N) (coefficientModule a' (1 : Representation S Γ N.V) ι) (equivariantFunctionRep D ι (shift N)) where
  i := ⟨(evE D ι N).toLinearMap ∘ₗ (exactM D ι (dimensionShiftShortExact N)).i.l, fun γ x => by
    show evE D ι N _ = _
    rw [(exactM D ι (dimensionShiftShortExact N)).i.h γ x]; exact evE_rho D ι N γ _⟩
  p := ⟨(exactM D ι (dimensionShiftShortExact N)).p.l ∘ₗ (evE D ι N).symm.toLinearMap, fun γ y => by
    show (exactM D ι (dimensionShiftShortExact N)).p.l ((evE D ι N).symm _) = _
    rw [evE_symm_rho]; exact (exactM D ι (dimensionShiftShortExact N)).p.h γ _⟩
  inj := (evE D ι N).injective.comp (exactM D ι (dimensionShiftShortExact N)).inj
  ex y := by
    refine ((exactM D ι (dimensionShiftShortExact N)).ex ((evE D ι N).symm y)).trans ?_
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, by show evE D ι N _ = y; rw [hx, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨x, hx⟩; exact ⟨x, by rw [← hx]; exact ((evE D ι N).symm_apply_apply _).symm⟩
  surj z := by
    obtain ⟨x, hx⟩ := (exactM D ι (dimensionShiftShortExact N)).surj z
    exact ⟨evE D ι N x, by show (exactM D ι (dimensionShiftShortExact N)).p.l ((evE D ι N).symm (evE D ι N x)) = z; rw [(evE D ι N).symm_apply_apply x, hx]⟩
theorem shift_tors (c : S) (h : ∀ v : N.V, c • v = 0) (v : (shift N).V) : c • v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    show Submodule.Quotient.mk (c • x) = 0
    have : c • x = 0 := funext fun d => h (x d)
    rw [this]; rfl
end LevelDescentEmbedding
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InvariantQuotientAction
variable {T Γ G : Type} [CommRing T] [Group Γ] [Group G] (ι : Γ →* G) (K : Subgroup G) {Γ₀ : Subgroup Γ} (M : Rep.{0} T Γ₀)
def rightInvariantFunctions₃ : Submodule T (G → M.V) where
  carrier := {h | ∀ k ∈ K, ∀ y, h (y * k) = h y}
  add_mem' ha hb k hk y := by simp [ha k hk y, hb k hk y]
  zero_mem' k hk y := rfl
  smul_mem' c h hh k hk y := by simp [hh k hk y]
def rhoP : Representation T Γ₀ (rightInvariantFunctions₃ K M) where
  toFun γ :=
    { toFun := fun h => ⟨fun y => M.ρ γ (h.1 ((ι γ.1)⁻¹ * y)), fun k hk y => by
        show M.ρ γ (h.1 _) = M.ρ γ (h.1 _)
        rw [← mul_assoc, h.2 k hk]⟩
      map_add' := fun _ _ => Subtype.ext (funext fun y => map_add _ _ _)
      map_smul' := fun t h => Subtype.ext (funext fun y => map_smul _ _ _) }
  map_one' := LinearMap.ext fun h => Subtype.ext (funext fun y => by simp)
  map_mul' x y := LinearMap.ext fun h => Subtype.ext (funext fun z => by
    show M.ρ (x * y) (h.1 _) = M.ρ x (M.ρ y (h.1 _)); simp [mul_assoc])
abbrev rightInvariantFunctionsRep : Rep.{0} T Γ₀ := Rep.of (rhoP ι K M)
theorem rightInvariantFunctionsRepresentation_apply (γ : Γ₀) (h : rightInvariantFunctions₃ K M) (y : G) : (rhoP ι K M γ h).1 y = M.ρ γ (h.1 ((ι γ.1)⁻¹ * y)) := rfl
abbrev trivialLevelAction : (ArithmeticGroupCohomology.Level.triv T K).Act T := ArithmeticGroupCohomology.Level.scalarHeckeAction _
abbrev coN : Submodule T (Γ → M.V) := Representation.coindV Γ₀.subtype M.ρ
theorem fn_inv (f : ArithmeticGroupCohomology.Fn (trivialLevelAction K (T := T)) (coN M)) (k : G) (hk : k ∈ K) (y : G) : f.val (y * k) = f.val y := by
  have := f.2 ⟨k, hk⟩ y
  exact this.trans (by show ((1 : Tˣ) : T) • f.val y = _; rw [Units.val_one, one_smul])
theorem fn_smul (t : T) (f : ArithmeticGroupCohomology.Fn (trivialLevelAction K (T := T)) (coN M)) (y : G) : (t • f).val y = t • f.val y := by
  rw [ArithmeticGroupCohomology.Fn.smul_val]
  show ArithmeticGroupCohomology.transl _ (algebraMap T (MonoidAlgebra T G) t) f.val y = _
  rw [MonoidAlgebra.coe_algebraMap]
  simp [ArithmeticGroupCohomology.transl_single]
def fwd (f : ArithmeticGroupCohomology.Fn (trivialLevelAction K (T := T)) (coN M)) : Representation.coindV Γ₀.subtype (rhoP ι K M) :=
  ⟨fun γ => ⟨fun y => (f.val ((ι γ)⁻¹ * y)).1 γ, fun k hk y => by
      show (f.val _).1 γ = (f.val _).1 γ
      rw [← mul_assoc, fn_inv K M f k hk]⟩, fun g h => Subtype.ext (funext fun y => by
    show (f.val ((ι (g.1 * h))⁻¹ * y)).1 (g.1 * h) = M.ρ g ((f.val ((ι h)⁻¹ * ((ι g.1)⁻¹ * y))).1 h)
    have e : (ι (g.1 * h))⁻¹ * y = (ι h)⁻¹ * ((ι g.1)⁻¹ * y) := by simp [mul_assoc]
    rw [e]
    exact (f.val _).2 g h)⟩
def bwd (H : Representation.coindV Γ₀.subtype (rhoP ι K M)) : ArithmeticGroupCohomology.Fn (trivialLevelAction K (T := T)) (coN M) :=
  ⟨fun x => ⟨fun γ => (H.1 γ).1 (ι γ * x), fun g h => by
      show (H.1 (g.1 * h)).1 (ι (g.1 * h) * x) = M.ρ g ((H.1 h).1 (ι h * x))
      rw [show H.1 (g.1 * h) = rhoP ι K M g (H.1 h) from H.2 g h, rightInvariantFunctionsRepresentation_apply, map_mul, mul_assoc, inv_mul_cancel_left]⟩, fun k x => Subtype.ext (funext fun γ => by
    show (H.1 γ).1 (ι γ * (x * k.1)) = ((1 : Tˣ) : T) • (H.1 γ).1 (ι γ * x)
    rw [Units.val_one, one_smul, ← mul_assoc, (H.1 γ).2 k.1 k.2])⟩
def equ : ArithmeticGroupCohomology.Fn (trivialLevelAction K (T := T)) (coN M) ≃ₗ[T] Representation.coindV Γ₀.subtype (rhoP ι K M) where
  toFun := fwd ι K M
  invFun := bwd ι K M
  map_add' f f' := Subtype.ext (funext fun γ => Subtype.ext (funext fun y => rfl))
  map_smul' t f := Subtype.ext (funext fun γ => Subtype.ext (funext fun y => by
    show ((t • f).val ((ι γ)⁻¹ * y)).1 γ = t • (f.val ((ι γ)⁻¹ * y)).1 γ
    rw [fn_smul]; rfl))
  left_inv f := ArithmeticGroupCohomology.Fn.ext fun x => Subtype.ext (funext fun γ => by
    show (f.val ((ι γ)⁻¹ * (ι γ * x))).1 γ = (f.val x).1 γ
    rw [inv_mul_cancel_left])
  right_inv H := Subtype.ext (funext fun γ => Subtype.ext (funext fun y => by
    show (H.1 γ).1 (ι γ * ((ι γ)⁻¹ * y)) = (H.1 γ).1 y
    rw [mul_inv_cancel_left]))
theorem levelDescent_equiv_comm_action (γ : Γ) (f : ArithmeticGroupCohomology.Fn (trivialLevelAction K (T := T)) (coN M)) :
    equ ι K M ((coefficientModule (trivialLevelAction K (T := T)) (Representation.coind Γ₀.subtype M.ρ) ι).ρ γ f) =
      (Rep.coind Γ₀.subtype (rightInvariantFunctionsRep ι K M)).ρ γ (equ ι K M f) :=
  Subtype.ext (funext fun δ => Subtype.ext (funext fun y => by
    show (f.val ((ι γ)⁻¹ * ((ι δ)⁻¹ * y))).1 (δ * γ) = (f.val ((ι (δ * γ))⁻¹ * y)).1 (δ * γ)
    rw [map_mul, mul_inv_rev, mul_assoc]))
variable {K} (g : G) (hg : ∀ γ : Γ₀, g⁻¹ * ι γ.1 * g ∈ K)
include hg in
theorem mem_iff (γ : Γ₀) (y : G) : g⁻¹ * ((ι γ.1)⁻¹ * y) ∈ K ↔ g⁻¹ * y ∈ K := by
  have h1 : g⁻¹ * ι γ.1⁻¹ * g ∈ K := hg γ⁻¹
  have e : g⁻¹ * ((ι γ.1)⁻¹ * y) = (g⁻¹ * ι γ.1⁻¹ * g) * (g⁻¹ * y) := by simp [mul_assoc]
  rw [e, Subgroup.mul_mem_cancel_left K h1]
open Classical in
def pL : M.V →ₗ[T] rightInvariantFunctions₃ K M where
  toFun m := ⟨fun y => if g⁻¹ * y ∈ K then m else 0, fun k hk y => by
    show (if g⁻¹ * (y * k) ∈ K then m else 0) = if g⁻¹ * y ∈ K then m else 0
    rw [← mul_assoc, Subgroup.mul_mem_cancel_right K hk]⟩
  map_add' m m' := Subtype.ext (funext fun y => by
    show (if g⁻¹ * y ∈ K then m + m' else 0) = (if g⁻¹ * y ∈ K then m else 0) + if g⁻¹ * y ∈ K then m' else 0
    split_ifs <;> simp)
  map_smul' t m := Subtype.ext (funext fun y => by
    show (if g⁻¹ * y ∈ K then t • m else 0) = t • if g⁻¹ * y ∈ K then m else 0
    split_ifs <;> simp)
def sL : rightInvariantFunctions₃ K M →ₗ[T] M.V where
  toFun h := h.1 g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
include hg in
theorem pL_equivariant (γ : Γ₀) (m : M.V) : pL M g (M.ρ γ m) = rhoP ι K M γ (pL M g m) := by
  classical
  refine Subtype.ext (funext fun y => ?_)
  show (if g⁻¹ * y ∈ K then M.ρ γ m else 0) = M.ρ γ (if g⁻¹ * ((ι γ.1)⁻¹ * y) ∈ K then m else 0)
  rw [mem_iff ι g hg γ y]
  split_ifs <;> simp
include hg in
theorem sL_comm (γ : Γ₀) (h : rightInvariantFunctions₃ K M) : sL M g (rhoP ι K M γ h) = M.ρ γ (sL M g h) := by
  show M.ρ γ (h.1 ((ι γ.1)⁻¹ * g)) = M.ρ γ (h.1 g)
  have h1 : g⁻¹ * ι γ.1⁻¹ * g ∈ K := hg γ⁻¹
  have e : (ι γ.1)⁻¹ * g = g * (g⁻¹ * ι γ.1⁻¹ * g) := by simp [mul_assoc]
  rw [e, h.2 _ h1]
theorem levelMap_comp_apply (m : M.V) : sL (K := K) M g (pL M g m) = m := by
  classical
  show (if g⁻¹ * g ∈ K then m else 0) = m
  rw [if_pos (by simp [K.one_mem])]
end InvariantQuotientAction
end AutomorphicCohomology
end
end
section

open AutomorphyLiftingStatement (Ql Ol)

noncomputable section
namespace Classicality
namespace RootNormBound
variable {l : ℕ} [Fact l.Prime]

theorem norm_root {Q : Polynomial (Ql l)} (hQ : Q.Monic) (hc : ∀ i, ‖Q.coeff i‖ ≤ 1) {x : Ql l} (hx : Q.eval x = 0) :
    ‖x‖ ≤ 1 := by
  have hl : Q ∈ Polynomial.lifts (algebraMap (Ol l) (Ql l)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hc n)⟩, rfl⟩
  obtain ⟨q, hq, _, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
  have hi : IsIntegral (Ol l) x := ⟨q, hm, by rw [← Polynomial.eval_map, hq, hx]⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2

section
variable {A T M : Type} [CommRing A] [CommRing T] [AddCommGroup M] [Module T M] [Module A M]

theorem pow_apply (u : T) (g : M →ₗ[A] M) (hg : ∀ x, g x = u • x) (N : Submodule A M) (hN : ∀ x ∈ N, g x ∈ N)
    (n : ℕ) (w : N) : (((g.restrict hN) ^ n) w : M) = u ^ n • (w : M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_smul, ← ih, LinearMap.restrict_apply]
    exact hg _

theorem aeval_apply (α : A →+* T) (hs : ∀ (a : A) (x : M), a • x = α a • x) (u : T) (g : M →ₗ[A] M)
    (hg : ∀ x, g x = u • x) (N : Submodule A M) (hN : ∀ x ∈ N, g x ∈ N) (p : Polynomial A) (w : N) :
    ((Polynomial.aeval (g.restrict hN) p) w : M) = p.eval₂ α u • (w : M) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq, Polynomial.eval₂_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, Submodule.coe_smul, hs,
      pow_apply u g hg N hN, Polynomial.eval₂_monomial, mul_smul]
end

section
variable {A T M : Type} [CommRing A] [CommRing T] [AddCommGroup M] [Module T M]

theorem norm_lc (α : A →+* T) (c r : ℕ) (y : Fin r → M) (hF : ∀ x : M, ∃ a : Fin r → A, (l : T) ^ c • x = ∑ k, α (a k) • y k)
    (z : T →+* Ql l) (hα : ∀ a, ‖z (α a)‖ ≤ 1) (hK : ∀ b, (∀ x : M, b • x = 0) → z b = 0) (t : T) :
    ‖(l : Ql l) ^ c * z t‖ ≤ 1 := by
  let _ : Module A M := Module.compHom M α
  have hs : ∀ (a : A) (x : M), a • x = α a • x := fun _ _ => rfl
  have hmem : ∀ x : M, (l : T) ^ c • x ∈ Submodule.span A (Set.range y) := by
    intro x
    obtain ⟨a, ha⟩ := hF x
    rw [ha]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let u : T := (l : T) ^ c * t
  let g : M →ₗ[A] M :=
    { toFun := fun x => u • x
      map_add' := smul_add u
      map_smul' := fun a x => by
        simp only [RingHom.id_apply]
        rw [hs, hs, smul_smul, smul_smul, mul_comm] }
  have hN : ∀ x ∈ Submodule.span A (Set.range y), g x ∈ Submodule.span A (Set.range y) := fun x _ => by
    change ((l : T) ^ c * t) • x ∈ _
    rw [mul_smul]
    exact hmem _
  have : Module.Finite A (Submodule.span A (Set.range y)) := Module.Finite.span_of_finite A (Set.finite_range y)
  obtain ⟨p, hp, hp0⟩ := LinearMap.exists_monic_and_aeval_eq_zero A (g.restrict hN)
  have hkill : ∀ x : M, ((l : T) ^ c * p.eval₂ α u) • x = 0 := by
    intro x
    rw [mul_comm, mul_smul]
    have := aeval_apply α hs u g (fun _ => rfl) _ hN p ⟨_, hmem x⟩
    rw [hp0] at this
    exact this.symm
  have hz := hK _ hkill
  rw [map_mul, map_pow, map_natCast, Polynomial.hom_eval₂] at hz
  have hl0 : ((l : Ql l)) ^ c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hz' := (mul_eq_zero.1 hz).resolve_left hl0
  have hu : z u = (l : Ql l) ^ c * z t := by simp [u]
  rw [← hu]
  refine norm_root (hp.map (z.comp α)) (fun i => by rw [Polynomial.coeff_map]; exact hα _) ?_
  rw [Polynomial.eval_map]
  exact hz'

theorem norm_le_one (α : A →+* T) (hF : IsFiniteUpToPower α l M) (z : T →+* Ql l) (hα : ∀ a, ‖z (α a)‖ ≤ 1)
    (hK : ∀ b, (∀ x : M, b • x = 0) → z b = 0) (t : T) : ‖z t‖ ≤ 1 := by
  obtain ⟨c, r, y, hy⟩ := hF
  by_contra h
  rw [not_le] at h
  have hl : 0 < ‖(l : Ql l)‖ ^ c := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) c
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖(l : Ql l)‖ ^ c)⁻¹ h
  have := norm_lc α c r y hy z hα hK (t ^ n)
  rw [norm_mul, norm_pow, map_pow, norm_pow] at this
  have := (inv_lt_iff_one_lt_mul₀' hl).1 hn
  linarith
end
end RootNormBound
end Classicality
end
end
section

open Classicality

noncomputable section
namespace ChangeOfWeight
namespace T
namespace LaurentSymmetricFunctions
def LaurentSubalgebra (T : Type) [CommRing T] (q m M : ℕ) : Subalgebra T (LevelLaurentRing T q m M) :=
  Algebra.adjoin T (Set.range (fun z => (levelLaurentUnit T q m M z : LevelLaurentRing T q m M)) ∪
    Set.range (fun z => ((levelLaurentUnit T q m M z)⁻¹ : (LevelLaurentRing T q m M)ˣ).val))
def Subst : Prop := ∀ (T : Type) [CommRing T] (q m M : ℕ) (P : PlaceRankIndex q m → LevelLaurentRing T q m M), (∀ _ : PlaceRankIndex q m, M ≠ 0) →
  (∀ z, P z ∈ LaurentSubalgebra T q m M) → (∀ (w : NormFunctor.WQ q m) z, w • P z = P (w • z)) → ∀ r : LevelLaurentRing T q m M, (∀ w : NormFunctor.WQ q m, w • r = r) →
  ∃ g ∈ LaurentSubalgebra T q m M, (∀ w : NormFunctor.WQ q m, w • g = g) ∧ r - g ∈ NormFunctor.diamondEliminationIdeal (laurentDeltaUnit T q m M) P
def LaurentInvariantsGenerated : Prop := ∀ (T : Type) [CommRing T] (q m M : ℕ) (B : Subring (LevelLaurentRing T q m M)),
  Set.range (algebraMap T (LevelLaurentRing T q m M)) ⊆ B →
  (∀ i k, k ≤ m → NormFunctor.elementarySymmetricValue (fun a => (levelLaurentUnit T q m M (i, a) : LevelLaurentRing T q m M)) k ∈ B) →
  (∀ i, ∃ u ∈ B, u * NormFunctor.elementarySymmetricValue (fun a => (levelLaurentUnit T q m M (i, a) : LevelLaurentRing T q m M)) m = 1) →
  ∀ g ∈ LaurentSubalgebra T q m M, (∀ w : NormFunctor.WQ q m, w • g = g) → g ∈ B
end LaurentSymmetricFunctions
end T
end ChangeOfWeight
end
end
section

open Classicality

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace T
namespace LaurentMonomialUnits
open LaurentSymmetricFunctions NormFunctor.DiamondLaurentRing

variable {T : Type} [CommRing T] {q m M : ℕ}

def monomialUnitHom : Multiplicative (DiamondLaurentExponent (PlaceRankIndex q m) M) →* (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ :=
  MonoidHom.toHomUnits (AddMonoidAlgebra.of T (DiamondLaurentExponent (PlaceRankIndex q m) M))

theorem coe_monomialUnitHom (p : DiamondLaurentExponent (PlaceRankIndex q m) M) :
    ((monomialUnitHom (Multiplicative.ofAdd p) : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) = AddMonoidAlgebra.single p 1 := rfl

theorem diamondUnit_pow_eq_single (z : PlaceRankIndex q m) (k : ℕ) : ((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) ^ k =
    AddMonoidAlgebra.single (k • ((Pi.single z 1 : PlaceRankIndex q m → ZMod M), (0 : PlaceRankIndex q m → ℤ))) 1 := by
  have e : (diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) = monomialUnitHom (Multiplicative.ofAdd ((Pi.single z 1 : PlaceRankIndex q m → ZMod M), (0 : PlaceRankIndex q m → ℤ))) :=
    Units.ext (by rw [coe_monomialUnitHom]; show AddMonoidAlgebra.single _ _ = _; congr <;> funext a b <;> exact Subsingleton.elim _ _)
  rw [e, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, coe_monomialUnitHom]

theorem t_zpow (z : PlaceRankIndex q m) (k : ℤ) : ((tUnit z ^ k : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) =
    AddMonoidAlgebra.single (k • ((0 : PlaceRankIndex q m → ZMod M), (Pi.single z 1 : PlaceRankIndex q m → ℤ))) 1 := by
  have e : (tUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) = monomialUnitHom (Multiplicative.ofAdd ((0 : PlaceRankIndex q m → ZMod M), (Pi.single z 1 : PlaceRankIndex q m → ℤ))) :=
    Units.ext (by rw [coe_monomialUnitHom]; show AddMonoidAlgebra.single _ _ = _; congr <;> funext a b <;> exact Subsingleton.elim _ _)
  rw [e, ← map_zpow, ← ofAdd_zsmul, coe_monomialUnitHom]

theorem prod_single (f : PlaceRankIndex q m → DiamondLaurentExponent (PlaceRankIndex q m) M) :
    ∏ z, (AddMonoidAlgebra.single (f z) 1 : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) = AddMonoidAlgebra.single (∑ z, f z) 1 := by
  have := map_prod (AddMonoidAlgebra.of T (DiamondLaurentExponent (PlaceRankIndex q m) M)) (fun z => Multiplicative.ofAdd (f z)) Finset.univ
  rw [← ofAdd_sum] at this
  exact this.symm

theorem single_eq (hM : ∀ _ : PlaceRankIndex q m, M ≠ 0) (p : DiamondLaurentExponent (PlaceRankIndex q m) M) : (AddMonoidAlgebra.single p 1 : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) =
    (∏ z, ((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) ^ (p.1 z).val) * ∏ z, ((tUnit z ^ p.2 z : (DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ) : DiamondLaurentAlgebra T (PlaceRankIndex q m) M) := by
  simp_rw [diamondUnit_pow_eq_single, t_zpow]
  rw [prod_single, prod_single]
  rw [AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  ext y
  · haveI : NeZero M := ⟨hM y⟩
    simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    rw [ZMod.cast_eq_val, Pi.natCast_apply, ZMod.natCast_zmod_val]
  · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

end LaurentMonomialUnits
end T
end ChangeOfWeight
end
end
section

open MvPolynomial Classicality AutomorphicCohomology.BlockVariableSplitting

noncomputable section
namespace AutomorphicCohomology
namespace PolynomialToLaurentMap
variable (T : Type) [CommRing T] (q m M : ℕ)

def aevalLaurentVariables : MvPolynomial (Fin q × Fin m) T →ₐ[T] LevelLaurentRing T q m M := aeval fun z => (levelLaurentUnit T q m M z : LevelLaurentRing T q m M)

def expo : ((Fin q × Fin m) →₀ ℕ) →+ NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (Fin q × Fin m) M where
  toFun d := (0, fun y => ((d y : ℕ) : ℤ))
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem expo_injective₂ : Function.Injective (expo q m M) := by
  intro a b h
  ext y
  have := congrFun (congrArg Prod.snd h) y
  simpa [expo] using this

def mapDomainExponentHom : MvPolynomial (Fin q × Fin m) T →+* LevelLaurentRing T q m M := AddMonoidAlgebra.mapDomainRingHom T (expo q m M)

theorem mapDomainExponentHom_apply (p : MvPolynomial (Fin q × Fin m) T) :
    (mapDomainExponentHom T q m M p : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) M) = AddMonoidAlgebra.mapDomain (expo q m M) p := rfl

theorem phiT_toRingHom : (aevalLaurentVariables T q m M).toRingHom = mapDomainExponentHom T q m M := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalLaurentVariables, aeval_C]
    rw [mapDomainExponentHom_apply, C_apply]
    erw [AddMonoidAlgebra.mapDomain_single]
    rw [map_zero]
    rfl
  · intro z
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalLaurentVariables, aeval_X]
    rw [mapDomainExponentHom_apply, X, monomial]
    erw [AddMonoidAlgebra.mapDomain_single]
    unfold levelLaurentUnit NormFunctor.DiamondLaurentRing.tUnit
    dsimp only
    congr 1
    ext y
    · rfl
    · simp [expo, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem phiT_injective : Function.Injective (aevalLaurentVariables T q m M) := by
  intro a b h
  have h' : mapDomainExponentHom T q m M a = mapDomainExponentHom T q m M b := by
    rw [← phiT_toRingHom]; exact h
  have h'' := congrArg (fun x : LevelLaurentRing T q m M => (x : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (Fin q × Fin m) M)) h'
  simp only [mapDomainExponentHom_apply] at h''
  exact AddMonoidAlgebra.mapDomain_injective (expo_injective₂ q m M) h''

theorem phiT_rename (σ : NormFunctor.WQ q m) (p : MvPolynomial (Fin q × Fin m) T) :
    aevalLaurentVariables T q m M (rename (blockwisePermPosition σ) p) = σ • aevalLaurentVariables T q m M p := by
  have : (aevalLaurentVariables T q m M).toRingHom.comp (rename (blockwisePermPosition σ)).toRingHom =
      (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (LevelLaurentRing T q m M) σ).comp (aevalLaurentVariables T q m M).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, aevalLaurentVariables, aeval_C,
        MulSemiringAction.toRingHom_apply]
      exact (NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) σ c).symm
    · intro z
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, aevalLaurentVariables, aeval_X,
        MulSemiringAction.toRingHom_apply]
      exact (NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q m) σ z).symm
  exact DFunLike.congr_fun this p

end PolynomialToLaurentMap
end AutomorphicCohomology
end
end
section

open MvPolynomial Classicality AutomorphicCohomology.BlockVariableSplitting AutomorphicCohomology.PolynomialToLaurentMap

noncomputable section
namespace AutomorphicCohomology
namespace VariableProductDenominator
variable (T : Type) [CommRing T] (q m M : ℕ)

def prodVariables₂ : MvPolynomial (Fin q × Fin m) T := ∏ z, X z

def dProd : LevelLaurentRing T q m M := aevalLaurentVariables T q m M (prodVariables₂ T q m)

theorem rotW_bijective (σ : NormFunctor.WQ q m) : Function.Bijective (blockwisePermPosition σ) := by
  refine ⟨fun a b h => ?_, fun z => ⟨(z.1, (σ z.1).symm z.2), by simp [blockwisePermPosition]⟩⟩
  rcases a with ⟨i, a⟩; rcases b with ⟨j, b⟩
  simp only [blockwisePermPosition, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simpa using h2

theorem rename_rotW_prodVariables (σ : NormFunctor.WQ q m) : rename (blockwisePermPosition σ) (prodVariables₂ T q m) = prodVariables₂ T q m := by
  simp only [prodVariables₂, map_prod, rename_X]
  exact (rotW_bijective q m σ).prod_comp (fun z => (X z : MvPolynomial (Fin q × Fin m) T))

theorem smul_dProd (σ : NormFunctor.WQ q m) : σ • dProd T q m M = dProd T q m M := by
  rw [dProd, ← phiT_rename, rename_rotW_prodVariables]

theorem exists_phiT_eq_dProd_pow_mul (g : LevelLaurentRing T q m M) (hg : g ∈ ChangeOfWeight.T.LaurentSymmetricFunctions.LaurentSubalgebra T q m M) :
    ∃ N : ℕ, ∃ p, aevalLaurentVariables T q m M p = dProd T q m M ^ N * g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨0, X z, by simp [aevalLaurentVariables]⟩
    · refine ⟨1, ∏ y ∈ Finset.univ.erase z, X y, ?_⟩
      rw [pow_one, dProd, prodVariables₂, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)]
      simp only [aevalLaurentVariables, aeval_X]
      rw [mul_comm ((levelLaurentUnit T q m M z : LevelLaurentRing T q m M)), mul_assoc, Units.mul_inv, mul_one]
  | algebraMap r => exact ⟨0, C r, by simp [aevalLaurentVariables]⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, p1, h1⟩ := hx
    obtain ⟨N2, p2, h2⟩ := hy
    refine ⟨N1 + N2, prodVariables₂ T q m ^ N2 * p1 + prodVariables₂ T q m ^ N1 * p2, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, h1, h2, ← dProd]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨N1, p1, h1⟩ := hx
    obtain ⟨N2, p2, h2⟩ := hy
    refine ⟨N1 + N2, p1 * p2, ?_⟩
    rw [map_mul, h1, h2]
    ring

end VariableProductDenominator
end AutomorphicCohomology
end
end
section

open MvPolynomial Classicality AutomorphicCohomology.BlockVariableSplitting AutomorphicCohomology.PolynomialToLaurentMap

noncomputable section
namespace AutomorphicCohomology
namespace LaurentInvariantGeneration
variable (T : Type) [CommRing T] (q m M : ℕ)

theorem phiT_blkE_eq_esymm (i : Fin q) (k : ℕ) :
    aevalLaurentVariables T q m M (blockwiseEsymm T m i k) = NormFunctor.elementarySymmetricValue (fun a => (levelLaurentUnit T q m M (i, a) : LevelLaurentRing T q m M)) k := by
  simp [blockwiseEsymm, aevalLaurentVariables, esymm, NormFunctor.elementarySymmetricValue, map_sum, map_prod]

theorem esymm_top_laurentVariables (i : Fin q) :
    NormFunctor.elementarySymmetricValue (fun a => (levelLaurentUnit T q m M (i, a) : LevelLaurentRing T q m M)) m = ∏ a, (levelLaurentUnit T q m M (i, a) : LevelLaurentRing T q m M) := by
  have h : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  rw [NormFunctor.elementarySymmetricValue, h, Finset.sum_singleton]

theorem dProd_eq : VariableProductDenominator.dProd T q m M = ∏ i, NormFunctor.elementarySymmetricValue (fun a => (levelLaurentUnit T q m M (i, a) : LevelLaurentRing T q m M)) m := by
  simp only [esymm_top_laurentVariables, VariableProductDenominator.dProd, VariableProductDenominator.prodVariables₂, map_prod, aevalLaurentVariables, aeval_X]
  exact Fintype.prod_prod_type _

end LaurentInvariantGeneration

theorem laurentInvariantsGenerated_holds : ChangeOfWeight.T.LaurentSymmetricFunctions.LaurentInvariantsGenerated := by
  intro T _ q m M B hT hE hU g hg hw
  let B' : Subalgebra T (LevelLaurentRing T q m M) := { B with algebraMap_mem' := fun c => hT ⟨c, rfl⟩ }
  obtain ⟨N, p, hp⟩ := VariableProductDenominator.exists_phiT_eq_dProd_pow_mul T q m M g hg
  have hinv : ∀ σ : NormFunctor.WQ q m, rename (blockwisePermPosition σ) p = p := by
    intro σ
    apply phiT_injective T q m M
    rw [phiT_rename, hp, smul_mul', smul_pow', VariableProductDenominator.smul_dProd, hw]
  have hpB : p ∈ Algebra.adjoin T (BlockVariableSplitting.gens T q m) := BlockSymmetricPolynomials.blk_all m q T p hinv
  have hle : Algebra.adjoin T (BlockVariableSplitting.gens T q m) ≤ B'.comap (aevalLaurentVariables T q m M) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨⟨i, k⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_comap]
    change aevalLaurentVariables T q m M (blockwiseEsymm T m i (k.val + 1)) ∈ B
    rw [LaurentInvariantGeneration.phiT_blkE_eq_esymm]
    exact hE i _ k.isLt
  have hDg : VariableProductDenominator.dProd T q m M ^ N * g ∈ B := by
    rw [← hp]; exact hle hpB
  choose u hu hu1 using hU
  have hD : (∏ i, u i) * VariableProductDenominator.dProd T q m M = 1 := by
    rw [LaurentInvariantGeneration.dProd_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hu1 i
  have hg' : g = (∏ i, u i) ^ N * (VariableProductDenominator.dProd T q m M ^ N * g) := by
    rw [← mul_assoc, ← mul_pow, hD, one_pow, one_mul]
  rw [hg']
  exact B.mul_mem (B.pow_mem (B.prod_mem fun i _ => hu i) _) hDg

end AutomorphicCohomology

end
end
section

open scoped Matrix

namespace ChangeOfWeight.T.BlockConjugationCharpoly
variable {R : Type} [CommRing R] {m : ℕ}

theorem toBlocks11_mul (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply]
  rfl

theorem toBlocks21_mul₂ (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    (A * B).toBlocks₂₁ = A.toBlocks₂₁ * B.toBlocks₁₁ + A.toBlocks₂₂ * B.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply]
  rfl

theorem toBlocks22_mul₂ (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    (A * B).toBlocks₂₂ = A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply]
  rfl

theorem charpoly_eq_of_conj₄ (X N M : Matrix (Fin m) (Fin m) R) (hu : IsUnit X.det) (h : M * X = X * N) :
    N.charpoly = M.charpoly := by
  have hN : N = X⁻¹ * (M * X) := by rw [h, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rw [hN, Matrix.charpoly_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]

theorem charpoly_mul_mul_eq_of_mul_eq_one (T N T' : Matrix (Fin m) (Fin m) R) (h : T * T' = 1) :
    (T * N * T').charpoly = N.charpoly := by
  have h' : T' * T = 1 := mul_eq_one_comm.mp h
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, h', one_mul]

theorem detBlk (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (h12 : A.toBlocks₁₂ = 0)
    (h21 : A.toBlocks₂₁ = 0) : A.det = A.toBlocks₁₁.det * A.toBlocks₂₂.det := by
  have hA : A = Matrix.fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
    rw [h12, h21]
  rw [hA, Matrix.det_fromBlocks_zero₂₁]
  simp

theorem detUnit [IsLocalRing R] (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)
    (h : ∀ i j, (A - 1) i j ∈ IsLocalRing.maximalIdeal R) : IsUnit A.det := by
  set π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
  have hm : π.mapMatrix A = 1 := by
    ext i j
    have := h i j
    rw [Matrix.sub_apply, ← Ideal.Quotient.eq] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hd : π A.det = 1 := by rw [RingHom.map_det, hm, Matrix.det_one]
  by_contra hn
  have hmem : A.det ∈ IsLocalRing.maximalIdeal R := hn
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact one_ne_zero (hd.symm.trans hmem)

theorem conjBlk (A M N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (h12 : A.toBlocks₁₂ = 0)
    (h21 : A.toBlocks₂₁ = 0) (hu : IsUnit A.det) (h : M * A = A * N) :
    N.toBlocks₁₁.charpoly = M.toBlocks₁₁.charpoly ∧ N.toBlocks₂₂.charpoly = M.toBlocks₂₂.charpoly := by
  rw [detBlk A h12 h21] at hu
  have h1 : IsUnit A.toBlocks₁₁.det := isUnit_of_mul_isUnit_left hu
  have h2 : IsUnit A.toBlocks₂₂.det := isUnit_of_mul_isUnit_right hu
  constructor
  · apply charpoly_eq_of_conj₄ _ _ _ h1
    have := congrArg Matrix.toBlocks₁₁ h
    rw [toBlocks11_mul, toBlocks11_mul, h12, h21] at this
    simpa using this
  · apply charpoly_eq_of_conj₄ _ _ _ h2
    have := congrArg Matrix.toBlocks₂₂ h
    rw [toBlocks22_mul₂, toBlocks22_mul₂, h12, h21] at this
    simpa using this

theorem conjEv (T Rg T' : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (hT12 : T.toBlocks₁₂ = 0)
    (hT'21 : T'.toBlocks₂₁ = 0) (h : T * T' = 1) :
    (T * Rg * T').toBlocks₁₁.charpoly = Rg.toBlocks₁₁.charpoly := by
  have e1 : (T * Rg * T').toBlocks₁₁ = T.toBlocks₁₁ * Rg.toBlocks₁₁ * T'.toBlocks₁₁ := by
    rw [toBlocks11_mul, toBlocks11_mul, hT12, hT'21]; simp
  have e2 : T.toBlocks₁₁ * T'.toBlocks₁₁ = 1 := by
    have := congrArg Matrix.toBlocks₁₁ h
    rw [toBlocks11_mul, hT12, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁] at this
    simpa using this
  rw [e1, charpoly_mul_mul_eq_of_mul_eq_one _ _ _ e2]

theorem charpoly_toBlocks22_conj_eq_toBlocks11 (T Rg T' : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (hT22 : T.toBlocks₂₂ = 0)
    (hT'22 : T'.toBlocks₂₂ = 0) (h : T * T' = 1) :
    (T * Rg * T').toBlocks₂₂.charpoly = Rg.toBlocks₁₁.charpoly := by
  have e1 : (T * Rg * T').toBlocks₂₂ = T.toBlocks₂₁ * Rg.toBlocks₁₁ * T'.toBlocks₁₂ := by
    rw [toBlocks22_mul₂, toBlocks21_mul₂, hT22, hT'22]; simp
  have e2 : T.toBlocks₂₁ * T'.toBlocks₁₂ = 1 := by
    have := congrArg Matrix.toBlocks₂₂ h
    rw [toBlocks22_mul₂, hT22, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂] at this
    simpa using this
  rw [e1, charpoly_mul_mul_eq_of_mul_eq_one _ _ _ e2]

end ChangeOfWeight.T.BlockConjugationCharpoly
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing

noncomputable section
namespace ChangeOfWeight.T.BlockCharpolyBaseChange
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem charpoly_block_conj (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ) (hA : Z.A U) (g τ : G) (hg : g ∈ Gal D.L)
    (hτ : τ ∈ Gal D.F) (hLF : Gal D.L ≤ Gal D.F) (P : D.T)
    (hd : τ * g * τ⁻¹ ∈ dgp D.F D.T D.c (Sum.inl P)) :
    (Z.r fun _ => g).toBlocks₁₁.charpoly =
      (if τ ∈ Gal D.L then ((D.ρ (Sum.inl P) (τ * g * τ⁻¹)).map Z.f).toBlocks₁₁
        else ((D.ρ (Sum.inl P) (τ * g * τ⁻¹)).map Z.f).toBlocks₂₂).charpoly := by
  have hcls := hA.cls (Sum.inl P) (τ * g * τ⁻¹) hd
  obtain ⟨hgz, hmax⟩ := hA.gz (Sum.inl P)
  have hu := BlockConjugationCharpoly.detUnit _ hmax
  obtain ⟨c1, c2⟩ := BlockConjugationCharpoly.conjBlk _ _ _ hgz.1 hgz.2.1 hu hcls
  beta_reduce at c1 c2
  have hτi : τ⁻¹ ∈ Gal D.F := inv_mem hτ
  have hgF : g ∈ Gal D.F := hLF hg
  have hmul : (Z.r fun _ => τ * g * τ⁻¹) =
      Z.r (fun _ => τ) * Z.r (fun _ => g) * Z.r (fun _ => τ⁻¹) := by
    have e1 := hA.mul (fun _ => τ) (fun _ => g) (fun _ => hτ) (fun _ => hgF)
    have e2 := hA.mul ((fun _ => τ) * fun _ => g) (fun _ => τ⁻¹) (fun _ => mul_mem hτ hgF) (fun _ => hτi)
    rw [← e1, ← e2]
    rfl
  have hone : Z.r (fun _ => τ) * Z.r (fun _ => τ⁻¹) = 1 := by
    have e := hA.mul (fun _ => τ) (fun _ => τ⁻¹) (fun _ => hτ) (fun _ => hτi)
    have e' : ((fun _ => τ) * fun _ => τ⁻¹ : ℕ → G) = 1 := funext fun _ => mul_inv_cancel τ
    rw [← e, e', hA.one]
  split_ifs with hτL
  · rw [← c1, hmul]
    exact (BlockConjugationCharpoly.conjEv _ _ _ (hA.ev _ (fun _ => hτL)).1 (hA.ev _ (fun _ => inv_mem hτL)).2 hone).symm
  · have hτiL : τ⁻¹ ∉ Gal D.L := fun h => hτL (inv_inv τ ▸ inv_mem h)
    rw [← c2, hmul]
    exact (BlockConjugationCharpoly.charpoly_toBlocks22_conj_eq_toBlocks11 _ _ _ (hA.od _ (fun _ => hτ) (fun _ => hτL)).2
      (hA.od _ (fun _ => hτi) (fun _ => hτiL)).2 hone).symm

theorem charpoly_toBlocks_coeff_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (e : ℕ) :
    ((M.map f).toBlocks₁₁.charpoly).coeff e = f ((M.toBlocks₁₁.charpoly).coeff e) := by
  rw [show (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f from rfl, Matrix.charpoly_map, Polynomial.coeff_map]

theorem charpoly_ite_toBlocks_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : Prop) [Decidable p]
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    (if p then (M.map f).toBlocks₁₁ else (M.map f).toBlocks₂₂).charpoly =
      (if p then M.toBlocks₁₁ else M.toBlocks₂₂).charpoly.map f := by
  split_ifs
  · rw [show (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f from rfl, Matrix.charpoly_map]
  · rw [show (M.map f).toBlocks₂₂ = M.toBlocks₂₂.map f from rfl, Matrix.charpoly_map]

end ChangeOfWeight.T.BlockCharpolyBaseChange
end
end
