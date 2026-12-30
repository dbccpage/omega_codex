import Gln.GaussianModel.RankTwo.Square.FarImages.LocalImages
import Gln.GaussianModel.RankTwo.Square.ModerateSize.RegularPlaces
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Set Real
open GaussianFoundations.Sheaf (box box_eq_pi)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ α : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

@[fun_prop] theorem Mirror.bdd_reductionRankModulo (θ : ℝ) (X Y : PrimePlace L → L.Sub ι) : Bdd fun x => Q.reductionRankModulo x θ (X x) (Y x) :=
  .of_mem fun _ => ⟨Q.reductionRankModulo_nonneg .., Q.reductionRankModulo_le_card ..⟩

@[fun_prop] theorem Mirror.bdd_loss (θ : ℝ) (X Y : PrimePlace L → L.Sub ι) : Bdd fun x => Q.loss x θ (X x) (Y x) := by unfold loss; fun_prop

namespace Mirror

structure Random where
  w : Weight (PrimePlace L)
  (δ Λ : ℝ)
  mass_eq : w.mass = 1
  regular : ∀ᶠ x in w.ae, Q.Regular x
  pos : 0 < δ
  nonneg : 0 ≤ Λ
  liouville {ι : Type} [Finite ι] {X Y : L.Sub ι} : Bdl X → Bdl Y → w (Q.loss · δ X Y) ≤ Λ * (ht X + ht Y - ht (X ⊓ Y))

namespace Random
variable {Q} (R : Random Q) {P : Class L} (σ : PrimePlace L → PartialRankEmbedding P L) {c c' : ℝ} {X Y : L.Sub ι}

attribute [simp] mass_eq
instance : R.w.IsMean := ⟨R.mass_eq⟩

theorem mono {f g : PrimePlace L → ℝ} (h : ∀ x, Q.Regular x → f x ≤ g x) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) : R.w f ≤ R.w g :=
  R.w.mono_ae (R.regular.mono h) a b

macro "expand_mean" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.mul_const,
  Weight.div_const, Weight.const, Weight.map_sum, Random.mass_eq, one_mul] $[$l]?)

theorem loss_le (x : Bdl X) (y : Bdl Y) : R.w (Q.loss · R.δ X Y) ≤ R.Λ * ht X + R.Λ * ht Y := by
  linarith [R.liouville x y, mul_nonneg R.nonneg (ht_nonneg (Bdl.inf x y))]

structure Small (c : ℝ) (X : L.Sub ι) : Prop where
  mem : P X
  bdl : Bdl X
  ht_le : R.Λ * ht X ≤ c
  congruent : R.w (fun x => Q.reductionRankModulo x R.δ X (σ x X)) ≤ c

theorem swap (m : P X) : R.w (fun x => Q.reductionRankModulo x R.δ (σ x X) X) = R.w fun x => Q.reductionRankModulo x R.δ X (σ x X) :=
  R.w.congr_ae <| R.regular.mono fun x r => by rw [Q.reductionRankModulo_swap X _ r.pos R.pos, (σ x).rk_eq m]; ring

namespace Small
variable {R σ} (s : R.Small σ c X)
include s

theorem nonneg : 0 ≤ c := (mul_nonneg R.nonneg (ht_nonneg s.bdl)).trans s.ht_le

theorem mono (l : c ≤ c') : R.Small σ c' X := ⟨s.1, s.2, s.3.trans l, s.4.trans l⟩

protected theorem id : R.Small (fun _ => .id P) c X := ⟨s.1, s.2, s.3, by simpa using s.nonneg⟩

theorem congr {P' : Class L} {σ' : PrimePlace L → PartialRankEmbedding P' L} (m : P' X) (e : ∀ x, σ' x X = σ x X) : R.Small σ' c X :=
  ⟨m, s.2, s.3, by simpa only [e] using s.4⟩

theorem inf (t : R.Small σ c' Y) : R.Small σ (2 * (c + c')) (X ⊓ Y) := by
  refine ⟨P.inf s.1 t.1, Bdl.inf s.2 t.2, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (ht_inf_le s.2 t.2) R.nonneg, s.3, t.3, s.nonneg, t.nonneg]
  have := R.mono fun x _ => (Q.reductionRankModulo_inf_le x R.δ (σ x X ⊓ σ x Y) X Y).trans <| add_le_add_left
    (add_le_add (Q.reductionRankModulo_mono x _ inf_le_left le_rfl) (Q.reductionRankModulo_mono x _ inf_le_right le_rfl)) _
  expand_mean at this
  rw [← R.swap σ (P.inf s.1 t.1)]; simp only [(σ _).map_inf s.1 t.1]
  linarith [R.swap σ s.1, R.swap σ t.1, R.loss_le s.2 t.2, s.3, t.3, s.4, t.4]

theorem map (f : Mat ι κ) : R.Small σ (2 * c) (X.map f) := by
  refine ⟨P.map s.1, Bdl.map s.2, by linarith [mul_le_mul_of_nonneg_left (ht_map_le f s.2) R.nonneg, s.3, s.nonneg], ?_⟩
  have := R.mono fun x _ => Q.reductionRankModulo_map_le x R.δ X (σ x X) f
  expand_mean at this
  have k : Neutral (ker f : L.Sub ι) := Neutral.comap Neutral.bot
  have l := R.loss_le s.2 k.1
  simp only [(σ _).map_map f s.1]; rw [k.2] at l; linarith [s.3, s.4]

theorem prod {Y : L.Sub κ} (t : R.Small σ c' Y) : R.Small σ (c + c') (X.prod Y) :=
  ⟨P.prod s.1 t.1, Bdl.prod s.2 t.2, by rw [ht_prod s.2 t.2]; linarith [s.3, t.3], by simpa [s.1, t.1] using add_le_add s.4 t.4⟩

theorem reindex (e : ι ≃ κ) : R.Small σ c (X.reindex e) := ⟨P.reindex s.1, Bdl.reindex s.2, ht_reindex e s.2 ▸ s.3, by simpa [s.1] using s.4⟩

theorem loss (t : R.Small σ c' Y) : R.w (fun x => Q.loss x R.δ (σ x X) (σ x Y)) ≤ 2 * (c + c') := by
  have := R.mono (f := fun x => Q.loss x R.δ (σ x X) (σ x Y)) (g := fun x => Q.loss x R.δ X Y + Q.reductionRankModulo x R.δ X (σ x X) + Q.reductionRankModulo x R.δ (σ x Y) Y)
    fun x _ => by
      simp only [Square.loss, (σ x).exc_apply_apply s.1 t.1]
      linarith [Q.reductionRankModulo_triangle x R.δ X (σ x X) Y, Q.reductionRankModulo_triangle x R.δ (σ x X) (σ x Y) Y]
  expand_mean at this
  linarith [R.swap σ t.1, R.loss_le s.2 t.2, s.3, t.3, s.4, t.4]

omit s

theorem pi [Finite α] {X : α → L.Sub ι} (s : ∀ a, R.Small σ c (X a)) : R.Small σ (Nat.card α * c) (pi X) := by
  have := Fintype.ofFinite α
  refine ⟨P.pi fun a => (s a).1, Bdl.pi fun a => (s a).2, ?_, ?_⟩
  · simpa [ht_pi fun a => (s a).2, Finset.mul_sum] using Finset.sum_le_sum (s := .univ) fun a _ => (s a).3
  refine (R.mono (g := fun x => ∑ a, Q.reductionRankModulo x R.δ (X a) (σ x (X a))) fun x r => by simp [r.reductionRankModulo_eq R.pos, fun a => (s a).1]).trans ?_
  simpa using Finset.sum_le_sum (s := .univ) fun a _ => (s a).4

theorem box {X : ι → L.Sub Unit} (s : ∀ a, R.Small σ c (X a)) : R.Small σ (Nat.card ι * c) (box X) := box_eq_pi X ▸ (pi s).reindex _

theorem pow {X : L.Sub Unit} (s : R.Small σ c X) (ι : Type) [Finite ι] : R.Small σ (Nat.card ι * c) (X.pow ι) := box fun _ => s

end Small
end Random

variable (Θ) in
abbrev frob (x : PrimePlace L) : PartialRankEmbedding Θ.field.toClass L := (Θ.tr x.1.frob).toPartialRankEmbedding

variable {Q} (F : Q.Factor) {x : PrimePlace L} {ξ : Posn} {ℓ h δ : ℝ}

theorem reductionRankModulo_strip (u : 0 < Q.unit x) (l : 0 ≤ ℓ) (p : 0 ≤ h) (d : 0 ≤ δ) :
    F.width * Q.reductionRankModulo x (δ * exp ξ.1) (F.K (strip ξ ℓ h)) (F.K (strip (ξ + x.1.frob) ℓ h)) ≤ ℓ * δ := by
  have w := F.width_pos
  have key {k} (n : 0 ≤ k) (m : k ≤ h) (z : Q.reductionRankModulo x (δ * exp ξ.1) (F.K (strip ξ ℓ h)) (F.K (strip (ξ + x.1.frob) ℓ k)) = 0) :
      F.width * Q.reductionRankModulo x (δ * exp ξ.1) (F.K (strip ξ ℓ h)) (F.K (strip (ξ + x.1.frob) ℓ h)) ≤ ℓ * h - ℓ * k := by
    grw [Q.reductionRankModulo_triangle x _ _ (F.K (strip (ξ + x.1.frob) ℓ k)), z, zero_add, Q.reductionRankModulo_le_excess, F.width_mul_exc_kernel_le (by profile) (by profile)]
    rw [sup_eq_right.2 (strip_mono m), mass_strip l, mass_strip l]
  rcases le_total δ h with k | k
  · have := F.reductionRankModulo_strips (χ := 0) (ξ := ξ) (t := ξ + x.1.frob) (n := 1) (ℓ := ℓ) u (by simp) .zero (sub_nonneg.2 k) (sub_le_self _ d)
    linarith [key (sub_nonneg.2 k) (sub_le_self _ d) (by simpa [(log_prime_pos _).le] using this)]
  · nlinarith [key le_rfl p (Q.reductionRankModulo_of_le _ _ (by simp))]

theorem Random.small_strip (R : Random Q) (n : 0 ≤ ξ.1) (l : 0 ≤ ℓ) (p : 0 ≤ h) (b : Bdl (F.K (strip ξ ℓ h))) {c}
    (k : R.Λ * ht (F.K (strip ξ ℓ h)) ≤ c) (d : ℓ * R.δ ≤ F.width * c) : R.Small (frob Θ) c (F.K (strip ξ ℓ h)) := by
  refine ⟨F.K_mem _, b, k, (R.mono (g := fun _ => c) fun x r => le_of_mul_le_mul_left ?_ F.width_pos).trans (by simp)⟩
  have := F.width_pos
  grw [← d, ← reductionRankModulo_strip F (ξ := ξ) r.pos l p R.pos.le, ← Q.reductionRankModulo_mono_depth _ _ (le_mul_of_one_le_right R.pos.le (one_le_exp n))]
  rw [F.tr_K (by profile), shift_strip]

end Mirror
end RankTwoForms.Square
