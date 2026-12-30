import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.CoefficientField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.CoveredApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.FineSheaves.FreeThickening

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  {N K k : ℕ} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}

theorem Setting.input_kills [Consts (Legs 𝔠) X.self.Fn] {far} {E : Middle.Scene 𝔠 X N far} (A : Setting E H c T k 𝓣 ε) (γ) (i : Fin k) {q s}
    (m : s ∈ X.self.secs ↑((A.level (E.index (K + 1)) - A.level (E.index K)) • (A.r q).Z - A.z i q)) : (A.input γ).Kills K q s := fun t j => by
  rw [Middle.Input.row, A.input_Γ γ (E.index K), A.input_Z γ j t (E.index (K + 1))]
  suffices A.row t (A.level (E.index K)) q ≤ (A.sub j t (A.level (E.index (K + 1))) q).comap ((A.S q).ρ (up _ (A.coeff.hom q.1 (ev (ev ((E.S q.1).ι (od s))))))) from this
  obtain e | ⟨z, h⟩ := A.whole.lat_cases (A.level (E.index K)) t q
  · exact e.trans_le bot_le
  obtain ⟨σ, m, e : X.self.fn σ = ev (ev (od s))⟩ := move_mem_sections_of_mem TestsBoundedBy.even (move_mem_sections_of_mem TestsBoundedBy.even (move_mem_sections_of_mem TestsBoundedBy.odd m))
  rw [← map_ev, ← map_ev, ← e, A.coeff.eq, up_raise, ← Diagonal.PartialClassEmbedding.fn_ground, row, A.whole.lat_eq z (A.le_level _) h]
  have z' : 0 ≤ t - (A.piece j (some i)).s := sub_nonneg.2 z
  exact ((A.S q).wide (A.whole.cvx z (A.le_level _) q) ((A.piece j (some i)).cvx z' (A.le_level (E.index (K + 1))) q)
    (fn_mem_wideSec (Diagonal.PartialClassEmbedding.ground_mem _ (X.self.sec_le (le_of_eq (by simp only [piece, whole]; push_cast; module)) m)))).1.trans
      (Submodule.comap_mono (le_iSup_of_le (some i) ((A.piece j (some i)).lat_eq z' (A.le_level _) h).ge))

def freeCoverPerm : 𝔖 := (exists_perm (.refl _) (TestsBoundedBy.even.trans (TestsBoundedBy.odd.trans (TestsBoundedBy.even.trans TestsBoundedBy.even)))).choose

theorem freeCoverPerm_smul {K : Type} [OpField K] (c : K) : freeCoverPerm • ev c = ev (ev (ev (od (ev c)))) := by
  have : freeCoverPerm • _ = _ := (exists_perm _ _).choose_spec c
  simpa only [Transport.move_id, ← Transport.move_trans] using! this

variable {P₀ : Type} [Divisors P₀] {d₀ : ℕ} [NeZero d] {X₀ : Summit.Model P₀ d₀} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Far.Halves.Half X₀ X π} {Q : ℕ → P₀ → ℝ}
  (R : Robustness.Whole.Rays half Q H) (B : half.AveragingModelData 𝔠.M.X Q) {F : Robustness.Whole.Level → Type} [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] {U : Set (X.self.all.Alg H)}
  {Z : Robustness.Whole.Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H))} {pos : 0 < N} {𝓑 : Finset ℕ} {mem : ∀ t ∈ Finset.Icc 1 N, t * R.k ∈ 𝓑}

set_option maxHeartbeats 800000 in
def isOdd : letI := B.consts; ∀ (A : Setting (R.scene B F U Z N pos 𝓑 mem) H c T k 𝓣 ε), (∀ i φ, A.coeff.hom i φ = φ) → ∀ t q,
    Robustness.Whole.IsOdd (Diagonal.flatGroundFieldEmbedding (A.Y' q)) (B.nearlyExactPairing q.1.1) (Robustness.Whole.parts (A.input freeCoverPerm) t q) := fun A same t q =>
  letI := B.consts
  let j : UltraPower X.F tripleUltrafilter →ₒ (A.Y' q).flat.Fn := ⟨up _, fun g => (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun f => by
    rw [UltraPower.smul_mk, up_mk, up_mk]; exact (congrArg mk₃ (funext fun x => map_smul (Transport.ground (A.Y' q)) g (f x))).trans (smul_mk₃ ..).symm, norm_hom _⟩
  { j := j
    ρ := A.all freeCoverPerm q
    eq φ ξ := congrArg (fun φ => A.all freeCoverPerm q (up _ φ) ξ) (same q.1 φ).symm
    same := up_raise _
    closed := A.closed _ q
    injects _ _ _ _ _ _ _ _ _ := (B.weaves q.1.1).pure.isInjects (j := j) (up_mk _)
    spans b := A.odd freeCoverPerm q freeCoverPerm_smul b t }

end FormsAsCovers.Summit.Robustness.Covers
