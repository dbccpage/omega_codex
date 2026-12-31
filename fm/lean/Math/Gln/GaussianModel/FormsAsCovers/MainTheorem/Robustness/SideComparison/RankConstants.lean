import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankPullback
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.LargeCentreInterval

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Join

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Compare
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal
open scoped NNReal

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d : ℕ} [NeZero d] {X : Summit.Model P d} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ}

variable (d) in
structure Dial where
  C : ℝ
  z : Fin (d + 1) → ℂ
  one : 1 ≤ C
  sum : ∑ n, z n = 1
  all (i : Transport.Frame.Case d) (h : i.G) : IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ
  sharp {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H k} (am : IsAmple (Y.all.rich H) k) : IsSharp (Y.all.rich H) k C z (Exact.frame Y am)
  w : Framing d C
  late : d + 2 ≤ w.o
  K : ℕ
  long : w.o + 1 ≤ K
  meters {P P₀ ι : Type} [Divisors P] [Divisors P₀] {X : Summit.Model P d} {pull : (P₀ → ℝ) → P → ℝ} {U} {𝒰 : Ultrafilter ι} {L : ι → Compare.Level X pull U} (𝕋) {t : ∀ i, Test (L i).H} :
    (∀ᶠ i : ι in 𝒰, AreSmall X.self (L i).D ((K : ℝ)⁻¹ • (L i).p)) → Transport.Deep X 𝒰 t (L · |>.D) (L · |>.p) 1 → Nonempty (TestRanks w.o K 𝒰 L 𝕋 C t)

instance : Nonempty (Dial d) := by
  obtain ⟨C, z, one, sum, all, sharp⟩ := Exact.frame_constants d
  obtain ⟨w, late⟩ := Exact.exists_framing d C
  obtain ⟨K, meter, long⟩ := ((exists_meter one sum all w.o (2 * d + 3) (one_le_two.trans w.two) (3 * d + 2 + 2) w.b w.N w.C).and (eventually_ge_atTop (w.o + 1))).exists
  refine ⟨C, z, one, sum, all, sharp, w, late, K, long, ?_⟩
  intro P P₀ ι _ _ X pull U 𝒰 L 𝕋 t small deep
  have f (i) := sharp (𝕋 i).base.flat (Exact.ample_level (L i) _)
  choose ρ rank reads using fun b => meter (𝒰 := 𝒰) (Y := fun i => (𝕋 i).base.flat) (t := cond b t (-t)) (D := (L · |>.D)) f (fun i => w.window (Y := (𝕋 i).base.flat) (f i))
    (small.mono fun i s => ⟨(L i).big, s⟩) (b.rec (by
      simpa only [cond, Transport.Deep, Transport.HasNormBoundUpToThinness, Transport.Bounded, Transport.value, Pi.neg_apply, LinearMap.neg_apply, abs_neg] using deep) deep)
  exact ⟨ρ, rank, reads⟩

variable (d) in
irreducible_def dial : Dial d := Classical.arbitrary _

variable (X) in
abbrev evenly : Mover X := (Twister.even X).mover

omit [NeZero d] in
theorem evenly_central {s} (c : s ∈ Subring.center X.self.Ring) : (evenly X).ring s = s := by
  obtain ⟨g, _, -, e⟩ := exists_even fun _ : Unit => s
  obtain ⟨θ, -, θ', -, inv, k⟩ := X.self.hasSwaps g s
  exact (e ()).2.2.trans (by rw [← k, Subring.mem_center_iff.1 c, mul_assoc, inv, mul_one])

variable {𝒰 : Ultrafilter ι} {L : ι → Compare.Level X pull U} {𝕋 : ι → EvenSiteBaseChange X.self} {t : ∀ i, Test (L i).H} {σ : Bool → Ground (L · |>.H) 𝕋 → ℝ}

variable (𝒰 L 𝕋 t σ) in
def Reads : Prop := ∃ μ : TestRanks (dial d).w.o (dial d).K 𝒰 L 𝕋 (dial d).C t, σ = fun b M => (μ.meter b).final ((evenly X).turn.moved.obj <| M ·)

variable (d) in
def lag : ℕ := (dial d).w.o + (2 * d + 3)

variable (𝕋) in
theorem exists_reads {N : ℕ} (le : (dial d).K ≤ N) (small : ∀ᶠ i : ι in 𝒰, AreSmall X.self (L i).D ((N : ℝ)⁻¹ • (L i).p)) (deep : Transport.Deep X 𝒰 t (L · |>.D) (L · |>.p) 1) :
    ∃ σ, Reads 𝒰 L 𝕋 t σ := ⟨_, ((dial d).meters 𝕋 (small.mono fun i s => small_of_le s (L i).ample.nef
  (inv_anti₀ (Nat.cast_pos.2 ((Nat.succ_pos _).trans_le (dial d).long)) (Nat.cast_le.2 le))) deep).some, rfl⟩

variable (d) in
theorem eventually_governs : ∀ᶠ N : ℕ in atTop, ∀ {P P₀ ι : Type} [Divisors P] [Divisors P₀] {X : Summit.Model P d} {pull : (P₀ → ℝ) → P → ℝ} {U} {𝒰 : Ultrafilter ι}
    {L : ι → Compare.Level X pull U} {𝕋 t σ} {b : ℝ}, Reads 𝒰 L 𝕋 t σ →
    (∀ᶠ i : ι in 𝒰, (L i).IsProper ∧ AreSmall X.self (L i).D ((N : ℝ)⁻¹ • (L i).p) ∧ Diagonal.SheafComparison.HasNorm X (t i) (L i).p b) →
      Governs (𝕋 := 𝕋) (h := (L · |>.p)) N 𝒰 (L · |>.ample) (L · |>.D) t (N * (1 + b)) (σ true) (σ false) := by
  refine (Values.eventually_governs (dial d).one (dial d).sum (dial d).all ((dial d).w.rounds _) (dial d).K).mono fun N main => ?_
  rintro P P₀ ι _ _ X pull U 𝒰 L 𝕋 t _ b ⟨μ, rfl⟩ good
  have sound := (Twister.even X).isSound
  have g := main (𝕋 := 𝕋) (h := (L · |>.p)) (fun i => (dial d).sharp (𝕋 i).base.flat (Exact.ample_level (L i) _)) (D := (L · |>.D)) (t := t) (μ.rank true) (μ.rank false)
    (μ.reads true) (μ.reads false) (good.mono fun _ => .imp_left (·.large))
  exact g.moved ((sound.trans sound).trans sound) (fun s c => show (evenly X).ring ((evenly X).ring ((evenly X).ring s)) = s by simp only [evenly_central c])
    (good.mono fun _ k => ⟨k.1.nonneg, fun _ m => (k.2.1 _ m).1⟩)

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_compares : ∃ n₀ : ℕ, ∀ᶠ R : ℕ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d₀} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull U}
    {f : X₀.Hom X pull} {𝒰 : Ultrafilter ι} {L : ι → Compare.Level X pull U} {𝕋 : ι → EvenSiteBaseChange X.self} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)]
    {φ : ∀ i, X.self.all.Alg (L i).H →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)} {G : ∀ i, Sub (X.self.all.deg (L i).H) (φ i)} {N : ∀ i, Bool → Sub (X.self.all.deg (L i).H) (φ i)}
    {η : ℝ≥0} {B s a ε : ℝ} {t : ∀ i, Test (L i).H} (_ : Compare.Alike f 𝒰 (evenly X) G N n η), 0 ≤ s → 0 ≤ a → 0 ≤ ε → HasNearQuotientTests f 𝒰 L t (lag d) a ε →
    (∀ᶠ i : ι in 𝒰, IsSuited n₀ R n η B s (G i) (N i)) → ∃ S ∈ 𝒰, ∀ ⦃κ : Type⦄ ⦃𝒱 : Ultrafilter κ⦄ ⦃v : κ → ι⦄ ⦃σ⦄, (∀ᶠ j : κ in 𝒱, v j ∈ S) →
      Reads 𝒱 (L <| v ·) (𝕋 <| v ·) (fun j => t (v j)) σ → ∀ b,
        |σ b (fun j => (G (v j)).sp (N (v j) true)) - σ b fun j => (G (v j)).sp (N (v j) false)| ≤ C * (η + a * η + ε * (s + η)) := by
  refine (Compare.exists_compares (dial d).w (dial d).late (dial d).long (dial d).sharp).imp fun _ k => k.mono fun _ => .imp fun _ k => k.mono fun _ main => ?_
  intro P P₀ ι _ _ d₀ X X₀ pull U f 𝒰 L 𝕋 V _ _ φ G N η B s a ε t A s0 a0 ε0 settles good
  refine (main A s0 a0 ε0 settles good).imp fun _ => .imp_right fun near => ?_
  rintro κ 𝒱 v _ mem ⟨μ, rfl⟩
  exact near mem μ

end FormsAsCovers.Summit.Robustness.Join
