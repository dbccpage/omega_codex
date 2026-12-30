import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Universality
import Gln.GaussianModel.RankTwo.Square.Reciprocity.Basic

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Square Lin.Sub Filter Topology MeasureTheory ValuedField Real Mirror
open scoped MatrixGroups

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (Y : Coordinate W) {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  {N α ι κ μ ν : Type} [Finite α] [Finite ι] [Finite κ] [Finite μ] [Finite ν] {n : ℕ} (b : Bool) (s : Leg) (F : Far W)

def Mirror.moved (m : Member) : Member := if b then m * .ofLegs s s else (m * .ofLegs s s).mirror

def SameLaw : Prop := ∀ ⦃α ι κ : Type⦄ [Finite α] [Finite ι] [Finite κ] {n} (p : α → Equiv.Perm Site) (x : α → Fin n × Member) {B} (M : Mat ι κ) {θ : ℝ},
  Q.IsFn₂ B → 0 < θ → ∃ T : ∀ {I : Type}, Ultrafilter I → (I → ℝ) → ℝ, ∀ b (s : Leg), ∀ᶠ F in typicalFar W, ∀ u (t : F.I → ℝ) C, F.HasUnit Q u → (∀ᶠ i in F.𝒰, |t i - log (F.p i)| ≤ C) →
    (F.w.pow n fun z => test (u * s * θ) M <|
      (atFar Θ b s F fun _ => B).relImage (blockOf (fun y : Fin n × Member => F.value Y.toRules (z y.1) (moved b s y.2)) p x)) = T F.𝒰 t

namespace Mirror

abbrev side : IntMat := if b then 1 else .fricke

theorem exists_normal (g : Mat μ ν) (h : Mat μ (ι ⊕ κ)) : ∃ (g' : Mat (ι ⊕ μ) (ν ⊕ ι)) (h' : Mat (ι ⊕ μ) κ), ∀ {K : Lin} (X : K.Sub ι) (C : K.Sub μ),
    ((C ⊓ ker g).map h).relImage X = (X.prod C ⊓ ker g').map h' := by
  refine ⟨(g.comp .snd).pair (Mat.comp (.comp .fst h) .snd - .fst), Mat.comp (.comp .snd h) .snd, fun X C => ?_⟩
  ext y; constructor
  · simp only [mem_relImage]
    rintro ⟨x, m, c, ⟨k, z⟩, e⟩
    exact ⟨Sum.elim x c, by simp_all, by simp_all⟩
  rintro ⟨z, m, rfl⟩
  simp [funext_iff, sub_eq_zero] at m
  exact ⟨h.app (z ∘ .inr), by simpa [Function.comp_def, m] using ⟨_, ⟨m.1.2, funext m.2.1⟩, rfl⟩, by simp [Function.comp_def]⟩

variable (ι κ) in
theorem exists_normal' : ∃ (g : Mat (ι ⊕ ι ⊕ κ) (Unit ⊕ ι)) (h : Mat (ι ⊕ ι ⊕ κ) κ), ∀ {K : Lin} (X : K.Sub ι) (C : K.Sub (ι ⊕ κ)), C.relImage X = (X.prod C ⊓ ker g).map h := by
  simpa [Lin.Sub.ker, comap_zero] using exists_normal (0 : Mat (ι ⊕ κ) Unit) (1 : Mat _ (ι ⊕ κ))

variable {Y F} in
theorem HasStandard.mean (h : HasStandard Y F) {k} (l : IsLevel F k) (γ) (Φ : (Fin n → Lattices.Lat × (Member → F.K.Sub Unit)) → ℝ)
    (m : Measurable fun z : F.I → Fin n → G × Motives.Qbar => Φ fun k => F.data Y.toRules (z · k)) (b : Bdd Φ) :
    (F.w.pow n fun z => Φ fun k => F.data Y.toRules (z k)) = (Weight.loeb F.𝒰 fun i => std (k i)).pow n fun z => Φ fun k => F.data Y.toRules (point F (ofInt γ) (z k)) := by
  simpa only [Weight.map_pow, Weight.map_apply] using ((h k l γ).pow Φ m b).symm

theorem bdd_test {K : Lin} [Tensor K] [ValuedField K] {P : Type*} {θ : ℝ} (o : 0 < θ) (M : Mat ι κ) (X : P → K.Sub ι) : Bdd fun z => test θ M (X z) :=
  ⟨Nat.card ι, fun _ => (abs_of_nonneg (test_nonneg _ _ o.le)).trans_le ((test_le_rk _ _ o).trans (rk_le_card _))⟩

variable [M : Q.HasMembers Y]
include M

theorem atFar_anchor (g : F.I → Anchor) (m) : (atFar Θ b s F fun i => Y.fn (g i) m) =
    F.member Y.toRules (fun i => .ofPoint ((g i).g * ofInt (side b)) (F.p i).leg 1 (if b then (g i).sheet else -(g i).sheet)) (moved b s m) := by
  refine congrArg F.limit.lim (funext fun i => .trans ?_ (HasMembers.mirror_fn_position Y ⟨_, if b then _ else _⟩ _ Q _))
  rw [turned_eq b s (M.isFn ..), HasMembers.scale_fn Y _ _ Q]
  have e (a : Anchor) (m : Member) : mirror Θ (Y.fn ⟨a.g * fricke, -a.sheet⟩ m.mirror) = Y.fn a m := by
    rw [← Anchor.mirror, ← HasMembers.mirror_fn Y _ _ Q, mirror_mirror (M.isFn ..).mem]
  cases b <;> simp [moved, side, -map_mul, e, RayPrime.frob]

theorem atFar_block (p : α → Equiv.Perm Site) (x : α → N × Member) (z : F.I → N → Anchor) : (atFar Θ b s F fun i => blockFn Y p x (z i)) =
    blockOf (fun y : N × Member => atFar Θ b s F fun i => Y.fn (z i y.1) y.2) p x := by
  have _ k m : HasLim fun i => turned Θ b s (Y.fn (z i k) m) (F.p i).frob := .of_on Y.countable fun _ => on_turned b s (M.isFn ..) (fun _ => Y.on _) _
  simp [atFar, turned_blockFn Y b s p x Q]

theorem atFar_blockFn (p : α → Equiv.Perm Site) (x : α → N × Member) (z : F.I → N → G) : (atFar Θ b s F fun i => blockFn Y p x (z i ·)) =
    blockOf (fun y : N × Member => F.value Y.toRules (point F (ofInt (side b)) (z · y.1)) (moved b s y.2)) p x := by
  simp only [atFar_block Y Q, atFar_anchor Y Q, Far.value, far_zero, neg_zero, ite_self]

end Mirror

theorem sameLaw [Q.HasMembers Y] [Q.Pointwise] [Q.Taylor] [Q.Reciprocity] [Q.Rationals] [HasCopies L] [Q.Kernels] [Q.Margins]
    (same : ∀ p, Θ.primes.div p = W.primes.div p) : SameLaw Y Q := by
  intro α ι κ _ _ _ n p x B M θ a o
  obtain ⟨g, h, normal⟩ := exists_normal' (Σ _ : α, Unit) ι
  have block := stable_blockFn Y p Q x
  obtain ⟨Ψ, all⟩ := (block.prod (.fixed a)).universal same g h
  refine ⟨fun 𝒰 t => (Weight.loeb 𝒰 fun i => std ⌊t i⌋).pow n fun z => min |Ψ 𝒰 (fun i k => z k i) κ M θ| (Nat.card ι), fun b s => ?_⟩
  filter_upwards [typicalFar_le_mostFar (all b s), typical_hasStandard Y] with F all random u t C unit near
  have level : IsLevel F fun i => ⌊t i⌋ := by
    refine ((Ultrafilter.eventually_exists_mem_iff (Set.finite_Icc (-⌈C + 1⌉) ⌈C + 1⌉)).1 (near.mono fun i l => ⟨⌊t i⌋ - ⌊log (F.p i)⌋, ?_, by simp⟩)).imp fun _ => And.right
    constructor <;> rify <;> linarith [abs_le.1 l, Int.le_ceil (C + 1), Int.floor_le (t i), Int.floor_le (log (F.p i)), Int.lt_floor_add_one (t i), Int.lt_floor_add_one (log (F.p i))]
  have pos : 0 < u * s * θ := by have := unit.pos; positivity
  refine (random.mean level (side b) (fun z => test (u * s * θ) M ((atFar Θ b s F fun _ => B).relImage (blockOf (fun y : Fin n × Member => (z y.1).2 (moved b s y.2)) p x)))
    (((ValuedLimit.Definable.block (fun y : Fin n × Member => F.definable_value_pi Y.toRules y.1 (moved b s y.2)) p x).image _).measurable_test M pos) (bdd_test pos ..)).trans ?_
  refine Weight.congr_ae _ ((ae_pow_of_typical (all u unit _ level)).mono fun z e => ?_) (bdd_test pos ..) ⟨Nat.card ι, fun _ => by rw [abs_of_nonneg (by positivity)]; simp⟩
  dsimp only
  rw [← e κ M θ o, block.atFar_prod b s (.fixed a), ← normal, atFar_blockFn Y Q, abs_of_nonneg (test_nonneg _ _ pos.le), min_eq_left ((test_le_rk _ _ pos).trans (rk_le_card _))]

end RankTwoForms.Points
