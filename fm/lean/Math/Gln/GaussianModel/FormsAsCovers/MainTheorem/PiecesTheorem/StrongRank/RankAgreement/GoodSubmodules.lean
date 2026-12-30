import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.ComparisonRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.SubmoduleDefects

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Finset
open Generic (koszul)
open FormsAsCovers.Summit.Strong.Defect (twists slots home IsDefect exists_defect)
open scoped ENNReal
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {K P : Type} [OpField K] [Limit.Divisors P] {d : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}

def Yields {W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (𝔹 : Axes (𝕐.all.deg H) d) (j : ℕ) (good : ∀ k, Generic.Part (twists W (slots 𝔹.h j k)) → Prop) (n : ℕ) (ε : ℝ)
    (Y X : Generic.Part W) (b : ℝ) : Prop := ∀ L : ℝ, ∃ k, ∀ ⦃ν⦄, IsMeasure 𝔹 (good k) n ε ν →
  (∀ ⦃X Y η m⦄, good k X → good k Y → X ≤ Y → 0 < η → 0 ≤ m → IsSlim 𝔹 n ε Y X η m → ∀ s, ν s Y X ≤ L * η + m) → ∀ s, |ν s (home 𝔹.h j k Y) (home 𝔹.h j k X)| ≤ b

theorem exists_complex [Algebra ℚ K] {A : Type} [Ring A] {F : Tests.Filtration (convex P) d A} {W : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (good : ∀ a : Deg H, Cvx a.1 → (F.axes H).Good W a)
    (fin : ∀ a, elen (W.obj a) ≠ ∞) : ∃ (E : (F.axes H).Mod Kᵐᵒᵖ) (f : W ⟶ Transport.Frame.rowsOf E),
      ∀ c ∈ (F.rich H).nef, Transport.Frame.irreg E c = 0 ∧ Summit.Strong.Defect.IsNull f c := by
  have m := GradedComplexes.fin_of_good (g := (0 : Deg H)) fun n => ⟨good _ (Summit.Near.ray_convex .zero n), fin _⟩
  refine ⟨⟨_, m⟩, Products.Rough.toRowsOf m, fun c p => ?_⟩
  have : Products.Rough.HasLengths W := fun a => ⟨fin a⟩
  refine ⟨?_, (Products.Rough.lens_toRowsOf m (good c p)).imp (fun e => ((ENNReal.toReal_eq_zero_iff _).1 e).resolve_right (Rk.ne_top _ _))
    fun e => ((ENNReal.toReal_eq_zero_iff _).1 e).resolve_right (Rk.ne_top _ _)⟩
  have e : (((F.axes H).of Kᵐᵒᵖ).obj W).hl c = _ := funext (Axes.Large.cohomologyLength_of_good₂ (good c p))
  rw [Transport.Frame.irreg, Language.Thick.len_coh]; dsimp only [Tests.Mods.row]; erw [e]; rw [Axes.finiteSupportSum, ite_eq_left ⟨0, by simp +contextual⟩]; simp

end

set_option maxHeartbeats 1600000 in
theorem exists_yields (d n : ℕ) [NeZero d] : ∃ (top j : ℕ) (C : ℝ), ∀ {K P I : Type} [OpField K] [Algebra ℚ K] [Limit.Divisors P] [Countable I] {𝕏 : Model P d} {𝕐 : 𝕏.Over}
    {H : (convex P).Convex} {W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (runs : Runs I W) {Φ : Pole 𝕐.all H} {𝔹 : Axes (𝕐.all.deg H) d} {X Y : Generic.Part W} {δ ε : ℝ},
    Transport.IsAmple (𝕐.all.rich H) 𝔹.h → (∀ i, ∃ z : Subring.center 𝕐.Ring, 𝕐.all.value (𝔹.x i) = z) → (𝕐.all.axes H).NoZero (.range (𝔹.x · ^ 1)) → Φ.Inverts W →
    (∀ a : Deg H, Cvx a.1 → (𝕐.all.axes H).Good W a) → (∀ a, elen (W.obj a) ≠ ∞) → runs.Keeps Φ X → runs.Keeps Φ Y → X ≤ Y → 0 < δ → ε ∈ Set.Icc 0 1 →
    (∀ t ∈ Icc 1 top, letI a := t • 𝔹.h; koszul 𝔹 (Y.mod X) a ≤ .ofReal δ ∧ koszul 𝔹 (Generic.Part.mod ⊤ X) a ≤ .ofReal δ ∧ ε * (Rk (Y.row a) (X.row a)).toReal ≤ δ) →
    Yields 𝔹 j (fun k => (runs.twists (slots 𝔹.h j k)).Keeps Φ) (n + 1) ε Y X (C * δ) := by
  obtain ⟨top, j, C, defect⟩ := exists_defect d (n + 1) (by omega)
  refine ⟨top, j, 2 * C, fun {K P I} _ _ _ _ 𝕏 𝕐 H W runs Φ 𝔹 X Y δ ε am cen no inv reg fin x y le δ0 mem small L => ?_⟩
  simp only [pow_one] at no
  have same := Runs.same I Φ cen am no
  obtain ⟨E, f, null⟩ := exists_complex (F := Runs.far I Φ) (fun _ p => runs.good inv reg p) fin
  obtain ⟨k, defect⟩ := (defect (A := (Runs.far I Φ).rich H) (Runs.axes I Φ 𝔹 cen) f (X := runs.lift inv x) (Y := runs.lift inv y) L (Runs.moves I Φ) am null le (add_pos δ0 δ0) mem
    fun t m => by
      obtain ⟨a, b, c⟩ := small t m
      simpa only [← runs.koszul_lift inv, gauge_eq, ENNReal.ofReal_add δ0.le δ0.le] using! And.intro (Summit.Strong.Defect.koszul_regular (a := t • 𝔹.h) _ fin reg (am.same no) am.nef
        ((convex P).Convex.nsmul_mem am.nef t) le b a) (le_add_of_le_of_nonneg c δ0.le)).exists
  refine ⟨k, fun ν h bound s => ?_⟩
  have good := runs.keeps (u := slots 𝔹.h j k) inv
  refine (defect (fun b Y X => ν (cond b s (-s)) (runs.parts inv Y) (runs.parts inv X)) ⟨fun _ X Y Z => h.add _ (good X) (good Y) (good Z), fun _ X => h.zero _ (good X),
    fun _ X Y X' Y' η p q u v l => h.near _ (good X) (good Y) (good X') (good Y') p q u v (le_trans ?_ (l 1 (by simp))) l, fun {X Y η m} le η0 small each => ?_⟩ true).trans_eq (by ring)
  · have : Products.Rough.HasLengths W := fun a => ⟨fin a⟩
    have key {a} {X Y X' Y' : Submodule Kᵐᵒᵖ ((twists W (slots 𝔹.h j k)).obj a)} (u : X ≤ X') (v : Y ≤ Y') : 0 ≤ (Rk Y X).toReal + (Rk Y' X').toReal - 2 * (Rk Y X').toReal := by
      linarith only [ENNReal.toReal_mono (Rk.ne_top Y X) (Rk.anti_right u), ENNReal.toReal_mono (Rk.ne_top Y' X') (Rk.mono_left v)]
    simp only [gauge_eq]; exact key (u _) (v _)
  have m0 : 0 ≤ m := (mul_nonneg mem.1 ENNReal.toReal_nonneg).trans (small 1 (by simp)).2
  have slim : IsSlim 𝔹 (n + 1) ε (runs.parts inv Y) (runs.parts inv X) η m := fun t i => ⟨(small t i).imp_left (runs.koszul_parts inv cen Y X).trans_le,
    (each t i).imp (runs.koszul_parts inv cen Y ⊥).trans_le (runs.koszul_parts inv cen X ⊥).trans_le⟩
  refine ⟨?_, fun _ => bound (good X) (good Y) le η0 m0 slim _⟩
  have := h.close (good X) (good Y) le η0 m0 slim
  obtain rfl | rfl := Int.units_eq_one_or s; exacts [this, add_comm (ν 1 ..) _ ▸ this]

end FormsAsCovers.Summit.Prime.Strong
