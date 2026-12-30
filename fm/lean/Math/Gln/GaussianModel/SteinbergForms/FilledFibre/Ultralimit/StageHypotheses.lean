import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Actions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Basic

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg volume)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type}

variable (n K 𝒰 X Λ) in
structure RegularFormGerms extends Germs K 𝒰 X (Divisor n) where
  pts : Finset (Wall n) → Set (I → X)
  pts_anti : Antitone pts
  exists_regions (W) : ∃ C : ℕ → I → Set X, ∀ x, x ∈ pts W ↔ ∃ k, ∀ᶠ i in 𝒰, x i ∈ C k i
  ord : (I → X) → Wall n → ℝ
  ord_coord : ∃ W, ∀ x ∈ pts W, ∀ k, IsLeast (Set.range fun i => ord x (.coord k i)) 0
  metric : Λ → Fin 2 → (I → X) → ℝ
  gauss : Λ
  gauss_metric : metric gauss = 0
  regular : Divisor n → AddSubgroup (I → X → Bop K)
  regular_mono : Monotone regular
  const_mem {c} : Limited 𝒰 c → (∀ i, (c i).On sitesᶜ) → (fun i _ => c i) ∈ regular 0
  mul_mem {D E a b} : a ∈ regular D → b ∈ regular E → a * b ∈ regular (D + E)
  perm_mem {D a} {g : Equiv.Perm Site} : a ∈ regular D → (∀ s ∈ sites, g s = s) → g • a ∈ regular D
  exists_on {D a} : a ∈ regular D → ∃ S ⊆ sitesᶜ, S.Countable ∧ ∀ i x, (a i x).On S
  bounded {D a} : a ∈ regular D → ∃ C W, ∀ x ∈ pts W, ∀ᶠ i in 𝒰, ‖a i (x i)‖ ≤ (ℓ : ℝ) ^ (C + Finsupp.linearCombination ℝ (ord x) D)
  clear : Finset (Wall n) → (I → X → Bop K) → Prop
  clear_one (W) : clear W 1
  clear_of_mem {F a} : a ∈ regular F → ∀ᶠ W in atTop, clear W a
  acts {F a} : a ∈ regular F → ∀ᶠ W in atTop, ∀ D E, D.support ⊆ W → E - D = F → ∃ A, Limited 𝒰 A ∧ toGerms.Acts (pts W) a (fun _ => D) (fun _ => E) 1 A

def RegularFormGerms.weight (Z : RegularFormGerms n K 𝒰 X Λ) (v : Λ) (x : I → X) (D : Divisor n) : ℝ :=
  Finsupp.linearCombination ℝ (Z.ord x) D + ∑ k, deg D k * Z.metric v k x

variable (n K 𝒰 X Λ) in
structure Stages extends RegularFormGerms n K 𝒰 X Λ where
  core : Set Site
  core_subset : core ⊆ sites
  spare : (sites \ core).Infinite
  unit : ℝ
  unit_pos : 0 < unit
  proj : Divisor n → I → Bop K
  isProj (D i) : IsProj (proj D i)
  on_proj (D i) : (proj D i).On core
  rank_proj (D) : Tendsto (fun i => copies i * (proj D i).rank) 𝒰 (𝓝 (unit * volume D))
  acts_proj (D) : toGerms.Acts (pts D.support) 1 (fun _ => D) (fun _ => D) 1 (proj D)
  rel_bounded (D) : ∃ N ∈ near, ∀ x ∈ pts D.support, ∃ t, ∀ᶠ i in 𝒰, Rel i {y | (i, x i, y) ∈ N} D D t 1 0
  Idx : Λ → I → Type
  [fintype : ∀ v i, Fintype (Idx v i)]
  pt (v i) : Idx v i → X
  mass (v i) : Weight (Idx v i)
  [isMean : ∀ v i, (mass v i).IsMean]
  pt_mem (v) (j : ∀ i, Idx v i) (W) : (fun i => pt v i (j i)) ∈ pts W
  height : Λ → Divisor n →ₗ[ℝ] ℝ
  height_eq (v) (j : ∀ i, Idx v i) (D) : toRegularFormGerms.weight v (fun i => pt v i (j i)) D = height v D
  block (v) (E : Divisor n) (i) : Idx v i → Bop K
  blocks (v E i) : Stage.Blocks core (block v E i)
  rank_block (v E) : ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ j, |copies i * (block v E i j).rank - unit * volume E * (mass v i).prob {j}| ≤ ε * (mass v i).prob {j}
  read (v : Λ) (D E : Divisor n) : I → Bop K
  limited_read (v D E) : Limited 𝒰 (read v D E)
  on_read (v D E i) : (read v D E i).On core
  sum_read (v D E i) : (∑ j, block v E i j) * read v D E i = read v D E i
  read_rel (v D D' E) {N} (C t : ℝ) : N ∈ near → ∃ s, ∀ᶠ i in 𝒰, ∀ j u u', Deep C u → Deep C u' → Rel i {y | (i, pt v i j, y) ∈ N} D D' s u u' →
    Deep t (block v E i j * (read v D E i * u - read v D' E i * u'))
  lift : Λ → Divisor n → I → Bop K
  limited_lift (v D) : Limited 𝒰 (lift v D)
  lift_sum (v D i) : lift v D i * ∑ j, block v D i j = lift v D i
  read_lift (v D t) : Tendsto (fun i => copies i * (∑ j, block v D i j - read v D D i * lift v D i).len t) 𝒰 (𝓝 0)
  null_read {v w D} {c t : ℝ} (E) : (∀ j : ∀ i, Idx w i, toRegularFormGerms.weight v (fun i => pt w i (j i)) D ≤ c) → t < height v D - c →
    Tendsto (fun i => copies i * (read w D E i * lift v D i).len t) 𝒰 (𝓝 0)
  len_read (v) {D E} : deg D ≤ deg E ∨ deg E ≤ deg D → ∀ ε > 0,
    ∀ᶠ i in 𝒰, unit * min (volume D) (volume E) - ε ≤ copies i * (read v D E i * lift v D i).len 1
  deep_gauss (D) : ∀ ε > 0, ∀ᶠ i in 𝒰, Deep (height gauss D - ε) (lift gauss D i) ∧ Deep (-height gauss D - ε) (read gauss D D i)

attribute [instance] Stages.fintype Stages.isMean

structure IsSlow (𝒰 : Ultrafilter I) (l : Filter (I → ℕ)) : Prop where
  neBot : l.NeBot
  countableInter : CountableInterFilter l
  tendsto : ∀ᶠ m in l, Tendsto m 𝒰 atTop
  diag {P : ℕ → I → Prop} : (∀ k, ∀ᶠ i in 𝒰, P k i) → ∀ᶠ m in l, ∀ᶠ i in 𝒰, P (m i) i

def RegularFormGerms.Integral (Z : RegularFormGerms n K 𝒰 X Λ) (v : Λ) (D : Divisor n) (a : I → X → Bop K) : Prop :=
  a ∈ Z.regular D ∧ ∃ W, ∀ x ∈ Z.pts W, ∀ t < -Z.weight v x D, ∀ᶠ i in 𝒰, Deep t (a i (x i))

def Stages.Makes (Z : Stages n K 𝒰 X Λ) (v w : Λ) (φ : I → X → X) (W : Finset (Wall n)) (A : Set (I → X))
    (Good : (D E : Divisor n) → (θ ε : ℝ) → Set Site → (I → Bop K) → (I → X → Bop K) → Prop) : Prop :=
  ∀ ⦃α ρ : Type⦄ [Finite α] [Finite ρ] {D E : α → Divisor n} {θ : α → ℝ} {y : α → I → Bop K} {P Q : ρ → Divisor n} {p q : ρ → I → Bop K}
    {c : ρ → I → X → Bop K} {ε : ℝ} {S : Set Site}, 0 < ε → (∀ j, 0 < θ j) → S.Countable → (∀ j, (D j).support ⊆ W) → (∀ j, (E j).support ⊆ W) →
    (∀ j, Limited 𝒰 (y j) ∧ Tendsto (fun i => Z.copies i * (y j i).len (-Z.height v (D j))) 𝒰 (𝓝 0)) →
    (∀ r, (P r).support ⊆ W ∧ (Q r).support ⊆ W ∧ Limited 𝒰 (p r) ∧ Limited 𝒰 (q r) ∧ (∃ S ⊆ Z.sitesᶜ, S.Countable ∧ ∀ i x, (c r i x).On S) ∧
      Z.clear W (c r) ∧ Z.Acts (Z.pts W) (c r) (fun _ => P r) (fun _ => Q r) (p r) (q r)) →
    ∃ Φ : Divisor n → (I → Bop K) →+ I → X → Bop K,
      (∀ r, ∀ x ∈ A, ∀ t, ∀ δ > 0, ∀ᶠ i in 𝒰, Small t δ (c r i (φ i (x i)) * Φ (P r) (p r) i (x i) - Φ (Q r) (q r) i (x i))) ∧ ∀ j,
        let u := Z.lift v (D j) * y j
        Good (D j) (E j) (θ j) ε S u (Φ (D j) u) ∧ ∀ᶠ i in 𝒰, Z.copies i * (Z.read v (D j) (D j) i * u i).len (θ j - Z.height v (D j)) ≤
          Z.unit * volume (D j) * (Z.mass w i fun l => (Φ (D j) u i (Z.pt w i l)).len (θ j - Z.height v (D j))) + ε

structure Stages.Twigs (Z : Stages n K 𝒰 X Λ) where
  Frac : Λ → Divisor n → (I → X → Bop K) → Prop
  mem {v D a} : Frac v D a → a ∈ Z.regular D
  deep {v D a} : Frac v D a → ∃ W, ∀ x ∈ Z.pts W, ∀ t < -Z.weight v x D, ∀ᶠ i in 𝒰, Deep t (a i (x i))
  slow : Filter (I → ℕ)
  isSlow : IsSlow 𝒰 slow
  perm {v D a} {g : Equiv.Perm Site} : Frac v D a → (∀ s ∈ Z.sites, g s = s) → Frac v D (g • a)
  diag {v D E} {ε : ℕ → ℝ} {a : ℕ → I → X → Bop K} : Tendsto ε atTop (𝓝 0) → (∀ k, Frac v (D + ε k • E) (a k)) →
    ∀ᶠ m in slow, Z.Integral v D fun i => a (m i) i
  diag_std [NeZero n] {v D} {ε : ℕ → ℝ} {a : ℕ → I → X → Bop K} : Tendsto ε atTop (𝓝 0) → (∀ k, Frac v (D + ε k • Divisor.std n 1) (a k)) →
    ∀ᶠ m in slow, Frac v D fun i => a (m i) i
  Alike : Λ → Λ → (I → X → X) → Prop
  walls : Finset (Wall n)
  make (v) {W} : walls ⊆ W → Z.Makes v v (fun _ => id) W (Z.pts W) fun D E θ ε S u a => Frac v D a ∧
    ∃ (N : ℕ) (r : Fin N → I → X → Bop K), (∀ l, Z.Integral v E (r l) ∧ ∀ i, Off S (r l i)) ∧ ∀ᶠ i in 𝒰,
      Z.unit * volume E * (Z.mass v i fun l => (a i (Z.pt v i l)).len (θ - Z.height v D)) ≤ Z.copies i * len (Finset.univ.sup fun l =>
        (Stage.mix (Z.block v (D + E) i) (r l i ∘ Z.pt v i) * (Z.read v D (D + E) i * u i)).lattice) (ball (θ - Z.height v (D + E))) + ε
  moved {v w φ W} : Alike v w φ → walls ⊆ W → Z.Makes v w φ W (.range fun (l : ∀ i, Z.Idx w i) i => Z.pt w i (l i)) fun D _ _ _ _ _ a =>
    (∃ S ⊆ Z.sitesᶜ, S.Countable ∧ ∀ i x, (a i x).On S) ∧ ∀ t < -Z.height v D, ∀ᶠ i in 𝒰, ∀ l, Deep t (a i (Z.pt w i l))

end SteinbergForms.Filling
