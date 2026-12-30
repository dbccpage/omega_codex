import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.LinearDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.CellDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.DensityMeasure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Charts

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple cost)
open Prime.Split (part)
open scoped NNReal

variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J : Site ↪ Site} {a b h o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  {Q : Subquotient L J near} {α : Acts F' w w' O (Y.all.cox H) y y'} {φ : O.B' →+* ℕ → Y.flat.Fn} {A : Language.Rich (O.axes (Y.all.axes H))}

local notation "𝐭" => twists Φ z z'

theorem mrank_twist {G B S α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Fintype α] [Fintype β]
    (M : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces K)) (g) (a : α → G) (b : β → G) (s) : mrank a b s (M.twist g) = mrank (a · + g) (b · + g) s M := rfl

variable (f : Q.Feeds z z' l l' α φ) (mod : Q.IsModule O φ V)
include f mod

omit [NeZero d] in
theorem Subquotient.Feeds.mrank_eq {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → Deg H} {b : κ → Deg H} {x : ι → κ → Y.all.Alg H} (p : ∀ i, a i ∈ Q.good) (q : ∀ j, b j ∈ Q.good)
    (k : ∀ i j, x i j ∈ Y.all.deg H (b j - a i)) :
    .ofReal (mrank a b (O.hom <| x · ·) V) = Grand.ParametrisedFamilies.gauge _ (Summit.Generic.matrix ((part Q.upper).mod (part Q.lower)) a b x).range ⊥ := by
  choose s mem eq using fun i j => Tests.Filtration.exists_of (k i j)
  rw [mod.rank p q fun i j => ⟨O.mem (k i j), Q.mem (mem i j), eq i j ▸ f.left _ _ (mem i j)⟩, Transport.Frame.gauge_eq, Prime.rank_mod _ _ _ _ k, Subquotient.rank]
  refine (ENNReal.ofReal_toReal (Rk.ne_top (M := ∀ j, L.mod.obj (b j)) _ _)).trans ?_
  simp only [← Q.gen_eq (p _), ← Q.tors_eq (Q.round (q _)), Summit.Generic.matrix, ← eq, moved_act J L (mem _ _) (add_sub_cancel ..)]; rfl

def mirrorCostConstant (d : ℕ) [NeZero d] : ℝ := cost d 1 ⊔ (d + 1) * 2 * cost d ((d + 1) * 1) * 1

set_option maxHeartbeats 800000 in
theorem Subquotient.Feeds.exists_mirrors (slant : Slant X Φ.1 z.1 z'.1 e) (nef : ∀ {g}, g ∈ A.nef ↔ IsConvex g.1) (round : h ∈ A.nef) (good : b ∈ Q.good) {M p μ η : ℝ} {u 𝓡 ν} {c : ℝ≥0}
    {C : (O.axes (Y.all.axes H)).Mod K} (light : IsLight A 𝓡 (sections α) (h + M • 𝐭 1 + p • z) (μ / c) C ν)
    (rounds : Rounds (roundingRows h Φ z z' A M p) (V.twist b) C (η / c)) (c0 : 0 < c) (le : u ∈ Set.Icc 0 (p, M)) :
    ∃ T : Strong.Rounded Y (h + 𝐭 (0, u)) η (ν · * (2 * (mirrorCostConstant d * μ))), T.chi = (c : ℝ) • (coarse C).out.obj.chi ∧ Mirrors T c (part Q.upper) (part Q.lower) b := by
  have cv {v} (p : 0 ≤ v) := nef.2 (slant.isConvex p)
  have M0 : 0 ≤ M := le.1.2.trans le.2.2; have short := add_mem round (cv (v := (0, u)) ⟨le_rfl, le.1⟩)
  have rest : h + M • 𝐭 1 + p • z - (h + 𝐭 (0, u)) ∈ A.nef := Set.mem_of_eq_of_mem (by ext; simp [twists]; ring)
    (cv (v := (M, M + (p - u.1), M - u.2)) ⟨M0, add_nonneg M0 (sub_nonneg.2 le.2.1), sub_nonneg.2 le.2.2⟩)
  have k := light.enlarge (ρ := 1) (by simpa using add_mem rest short) le_rfl ((Transport.Dom.of_nef short rest).congr (one_smul ..).symm rfl)
  rw [← mul_div_assoc, show (ν <| · * 1) = ν by simp] at k
  refine ⟨k.rounded rounds c0 short (fun s m => .inl ⟨s, m, rfl⟩) fun n m => mem_roundingRows slant nef round le (mem_Icc.1 m).2, rfl, fun _ _ _ _ x y s m => ?_⟩
  have row (a : Summit.Generic.window (Strong.bare Y H) (h + 𝐭 (0, u)) (Summit.Generic.reach d)) : a + b ∈ Q.good := by
    obtain ⟨_, n, -, rfl | ⟨_, ⟨⟩, _⟩⟩ := a; exact add_comm b _ ▸ Q.up good (nef.1 (nsmul_mem short n))
  have key := f.mrank_eq mod (a := fun i => (x i).1 + b) (b := fun j => (y j).1 + b) (x := s) (row <| x ·) (row <| y ·) fun i j => (add_sub_add_right_eq_sub _ (x i).1 b).symm ▸ m i j
  refine congrArg ((c : ENNReal) * ·) (.trans ?_ key)
  dsimp only [IsLight.rounded]
  rw [gauge_range_eq_rank, mrank_restrict O.hom _ m, mrank_twist]

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
