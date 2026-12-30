import Gln.GaussianModel.Ramanujan.Module.RoughAngles
import Gln.GaussianModel.Ramanujan.Module.Large.DirectImageOfTwist
import Gln.GaussianModel.Ramanujan.Stability.Straightening.Main

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Real Filter Slicing
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r} {R : Type} [Ring R] [BigLength R]

structure Standard (s : Scale r) (σ : Stability (𝔸.Mod R)) : Prop where
  Z_U (E) : (s.lines R).Z ((FinPart.map (𝔸.U R)).obj E) = σ.Z E
  turns_U : σ.Turns (s.lines R).toSlicing (FinPart.map (𝔸.U R)).obj (s.ε / 8)
  below_of_U {θ E} : (s.lines R).below θ ((FinPart.map (𝔸.U R)).obj E) → σ.below (θ + s.ε / 8) E
  upper_of_U {θ X} : (s.lines R).Upper θ ((𝔸.U R).obj X) → σ.Upper (θ - s.ε / 8) X
  cut_of_U {θ X V} (L : (lines r).Mod R) : IsExt L.obj ((𝔸.U R).obj X) V → (s.lines R).Upper (θ + s.ε / 4) V →
    ∃ (A : 𝔸.Mod R) (Q : 𝔸.Large R), IsExt A.obj X Q ∧ σ.below θ A ∧ σ.Upper θ Q ∧ (s.lines R).Upper (θ - s.ε / 8) ((𝔸.U R).obj Q)

def Hom.pushCompUnderlyingIso (φ : Hom 𝔸' 𝔸) (R : Type) [Ring R] [BigLength R] : φ.push R ⋙ 𝔸'.U R ≅ 𝔸.U R :=
  have : φ.ring.comp 𝔸'.toSpace.ring = 𝔸.toSpace.ring := MvPolynomial.ringHom_ext' (Subsingleton.elim ..) (by simp [φ.ring_x])
  Functor.isoWhiskerRight (φ.pushComp R 𝔸'.toSpace 𝔸.toSpace (by simp [φ.deg_h]) (RingHom.congr_fun this)) (up r R)

namespace Standard
variable {s : Scale r} {σ : Stability (𝔸.Mod R)} (h : Standard s σ) (E : 𝔸.Mod R)
include h

theorem Z_eq : σ.Z E = ∑ n : Fin (r + 1), s.coef n * E.obj.chi (n.1 • 𝔸.h) := (h.Z_U E).symm.trans (Z_lines_U s E)

theorem mass_le_U : σ.mass E ≤ (s.lines R).mass ((FinPart.map (𝔸.U R)).obj E) :=
  Stability.mass_le_map h.turns_U (by linarith [s.le, two_le_pi]) (fun E => (h.Z_U E).symm) E

theorem mass_U_le : (s.lines R).mass ((FinPart.map (𝔸.U R)).obj E) ≤ 2 * σ.mass E :=
  Stability.mass_map_le h.turns_U (by linarith [s.le]) (fun E => (h.Z_U E).symm) E

omit h in
private theorem norm_le_U : ‖E‖ ≤ s.K * (s.lines R).mass ((FinPart.map (𝔸.U R)).obj E) :=
  le_trans (ENNReal.toReal_mono ((FinPart.map (𝔸.U R)).obj E).property.ne (le_esize_U E.obj)) (s.mass_le_K _).2

theorem mass_le : σ.mass E ≤ s.C * ‖E‖ := by
  have l : ‖(FinPart.map (𝔸.U R)).obj E‖ ≤ s.K * ‖E‖ :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) E.property.ne) (esize_U_le_K s E.obj)).trans (by simp [FinPart.norm_def])
  have := E.norm_nonneg
  grw [h.mass_le_U, (s.mass_le_K _).1, l, ← mul_assoc, s.le_C (x := s.K * s.K) 1 2 0]

theorem norm_le : ‖E‖ ≤ s.C * σ.mass E := by
  have := σ.mass_nonneg E
  grw [norm_le_U (s := s), h.mass_U_le, ← mul_assoc, s.le_C (x := s.K * 2) 2 1 0]

theorem turns_of_U {σ' : Stability (𝔸'.Mod R)} (h' : Standard s σ') {F : 𝔸.Mod R → 𝔸'.Mod R} {T} (t : (s.lines R).Turns (s.lines R).toSlicing T (s.ε / 16))
    (e : ∀ E, (𝔸'.U R).obj (F E).obj ≅ (T ((FinPart.map (𝔸.U R)).obj E)).obj) : σ.Turns σ'.toSlicing F s.ε := by
  have := s.pos
  exact ⟨fun _ E b => (h'.below_of_U ((t.below (h.turns_U.below b)).of_iso (ObjectProperty.isoMk _ (e E).symm))).mono,
    fun _ E a => upper_obj.1 (h'.upper_of_U ((t.above (h.turns_U.above a)).upper.of_iso (e E).symm)).mono⟩

theorem turns_twist {n : ℤ} (l : |n| ≤ s.v) : σ.Turns σ.toSlicing (FinPart.map (𝔸.twist R (n • 𝔸.h))).obj s.ε :=
  h.turns_of_U h (s.turns_diagonal R l) fun E => (𝔸.twistU R n).app E.obj

theorem mass_lo_le : σ.mass (σ.lo (-s.ε) E) ≤ s.C * (E.obj.hsum s (.Iio 0)).toReal := by
  have := s.pos; have := s.le; have := s.cost_one_le_constant; have := two_le_pi
  grw [h.mass_le_U, ← (s.lines R).mass_iso ((h.turns_U.below (σ.below_lo (-s.ε) E)).loIso),
    s.mass_lo_ext ((σ.isExt (-s.ε) E).map (FinPart.map (𝔸.U R))).inv (-s.ε / 2) (-s.ε + s.ε / 8), mass_lo_U,
    (s.lines R).mass_eq_zero.2 (isZero_lo.2 ((h.turns_U.above (σ.above_hi (-s.ε) E)).shift (θ := -s.ε / 2) (-1))), ← s.le_C 1 2 2 rfl]
  exact le_of_eq (by ring)

theorem mass_hi_le : σ.mass (σ.hi s.ε E) ≤ s.C * (E.obj.hsum s (.Ioi 0)).toReal := by
  have := s.pos; have := s.le; have := s.cost_one_le_constant; have := two_le_pi
  grw [h.mass_le_U, ← (s.lines R).mass_iso ((h.turns_U.above (σ.above_hi s.ε E)).hiIso),
    s.mass_hi_ext ((σ.isExt s.ε E).map (FinPart.map (𝔸.U R))).rot (s.ε / 2) (s.ε - s.ε / 8), mass_hi_U,
    (s.lines R).mass_eq_zero.2 (isZero_hi.2 ((h.turns_U.below (σ.below_lo s.ε E)).shift (θ := s.ε / 2) 1)), ← s.le_C 1 2 2 rfl]
  exact le_of_eq (by ring)

theorem turns_push (φ : Hom 𝔸' 𝔸) {σ' : Stability (𝔸'.Mod R)} (h' : Standard s σ') :
    σ.Turns σ'.toSlicing (FinPart.map (φ.push R)).obj s.ε :=
  h.turns_of_U h' ((Turns.refl _).mono (by linarith [s.pos])) fun E => (φ.pushCompUnderlyingIso R).app E.obj

theorem exists_cut {X : 𝔸.Large R} (neg : X.hsum s (.Iio 0) = 0) (fin : X.hsum s {0} ≠ ∞) {θ : ℝ} (l : θ ≤ 3) :
    ∃ (A : 𝔸.Mod R) (Q : 𝔸.Large R), IsExt A.obj X Q ∧ σ.below θ A ∧ σ.Upper θ Q ∧ (s.lines R).Upper (θ - s.ε / 8) ((𝔸.U R).obj Q) ∧
      σ.above (-s.ε) A ∧ ‖A‖ ≤ s.C * (X.hsum s {0}).toReal := by
  have := s.pos; have := s.le; have := s.cost_one_le_constant; have := pi_gt_d2
  obtain ⟨L, V, i, _, t, -, ge, small⟩ := exists_sections s neg fin
  obtain ⟨A, Q, ⟨a, _, t'⟩, b, u, u'⟩ := h.cut_of_U (θ := θ) L t.isExt (s.upper_of_box ge)
  refine ⟨A, Q, t'.isExt, b, u, u', ?_, ?_⟩
  · have x := h.upper_of_U (upper_U s neg)
    rcases le_total θ (-s.ε) with c | c
    · exact .zero (b.isZero (upper_obj.1 (t'.isExt.upper₁ (θ := θ) x.mono u)))
    · exact upper_obj.1 (t'.isExt.upper₁ x.mono u)
  obtain ⟨v, e⟩ := t.lift ((𝔸.U R).map a) (s.upper_of_box (θ := θ + s.ε / 8) ge (by angles) _ (h.turns_U.below b) _)
  obtain ⟨C, _, c⟩ := IsTri.cone (ObjectProperty.homMk v : (FinPart.map (𝔸.U R)).obj A ⟶ L)
  obtain ⟨_, _, o, -⟩ := (FinPart.isTri_iff.1 c).exists_octahedron t (show IsTri (v ≫ i) _ from e ▸ t'.map (𝔸.U R))
  have up : (s.lines R).above (θ - s.ε / 8) C := upper_obj.1 (o.isExt.upper₁ u' (s.upper_of_box (θ := 3) ge))
  grw [norm_le_U (s := s), ← (s.lines R).mass_iso (h.turns_U.below b).loIso, s.mass_lo_ext c.isExt.inv (θ + s.ε / 4) (θ + s.ε / 8),
    (s.lines R).mass_lo_le _ L, (s.mass_le_K L).1, small, (s.lines R).mass_eq_zero.2 (isZero_lo.2 (up.shift (θ := θ + s.ε / 4) (-1))), ← s.le_C 1 3 1 rfl]
  exact le_of_eq (by ring)

end Standard

variable (𝔸) in
theorem eventually_turns (g : G) : ∃ v, ∀ s : Scale r, v ≤ s.v → ∀ (R : Type) [Ring R] [BigLength R] (σ : Stability (𝔸.Mod R)),
    Standard s σ → σ.Turns σ.toSlicing (FinPart.map (𝔸.twist R g)).obj s.ε := by
  choose M ind using 𝔸.exists_twist_induction
  refine ⟨M g + M (-g), fun s l R _ _ σ h => ?_⟩
  have := s.pos
  have low g (l : M g ≤ s.v) : σ.Lowers σ.toSlicing (FinPart.map (𝔸.twist R g)).obj s.ε := fun θ E a =>
    upper_obj.1 <| Upper.mono <| h.upper_of_U <| ind g R E.obj (-1) (fun X => (s.lines R).Upper (θ - s.ε / 8 - s.ε / 16) ((up r R).obj X))
      (fun _ _ _ t => (t.map (up r R)).upper₂) (fun _ _ i u => u.retract (i.map _))
      (fun _ u => (u.shift (-1)).of_iso (((up r R).commShiftIso (-1 : ℤ)).app _).symm) fun n b =>
        ((s.turns_diagonal R (n := n) (by omega)).above (h.turns_U.above a)).upper.of_iso
          (((𝔸.twistU R n).app _).symm ≪≫ (up r R).mapIso ((𝔸.toSpace.pushTwist R n _ rfl).app _))
  refine ⟨(raises_iff_lowers fun A B => ?_).2 (low (-g) (by omega)), low g (by omega)⟩
  have e := (𝔸.twistAdd R (-g) g 0 (by simp) ≪≫ 𝔸.twistZero R).app B.obj
  rw [FinPart.perp_iff, FinPart.perp_iff, ← Perp.map_iff (𝔸.twist R g) (A := A.obj)]
  exact ⟨(·.of_iso (.refl _) e.symm), (·.of_iso (.refl _) e)⟩

end RamanujanBound.Axes
