import Gln.GaussianModel.RankTwo.Planes.Problem
import Gln.GaussianModel.RankTwo.BaseField.Divisors
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Defs

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Filter NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

def power (p : RayPrime) (θ : ℝ) : L.Div := (θ * Real.log p) • (W.wide datum.emb).div (some p.ideal)

theorem power_eq (p : RayPrime) (θ : ℝ) : power W p θ = (θ * Real.log p / fldDeg) • W.primes.div p := by
  rw [power, W.primes_div, smul_smul, div_mul_cancel₀ _ (mod_cast fldDeg_pos.ne')]

structure Modulus (V : L.Div) : Prop extends PosDiv V where
  finite : ∃ (S : Finset Nat.Primes) (c : ℝ), V ≤ c • ∑ p ∈ S, W.splitting.div p

def OffAux {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (𝔭 : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ f : Fld →+* K, e.comp f = datum.emb ∧ RingOfIntegers.mapRingHom f auxMu ∉ 𝔭.asIdeal

inductive Congruent (V : L.Div) : ℝ → Problem → Problem → Prop
  | near {h P Q} : Near h P Q → Congruent V h P Q
  | frobenius {g : G} {s w : Leg} {h : ℝ} {c : Cls} (p : RayPrime) (i j : ℕ) : 0 ≤ h → (i ≠ 0 → V ≤ power W p (h * s)) → (j ≠ 0 → V ≤ power W p (h * w)) →
    Congruent V h (.ofPoint g s w c) (.ofPoint g (p.leg ^ i * s) (p.leg ^ j * w) c)
  | directionsOn {B : G} {s w : Leg} {h : ℝ} {c : Cls} {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (α α' : K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (D : HeightOneSpectrum (𝓞 K) → ℝ) : (w : ℝ) ≤ s → 0 ≤ h →
    (∀ 𝔭 ∈ S, 0 ≤ D 𝔭 ∧ ∀ k : ℕ, (k : ℝ) ≤ s / w →
      Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1 ∧ Spot.abs (some 𝔭) (Ring.choose α k - Ring.choose α' k) ≤ Real.exp (-D 𝔭)) →
    V ≤ ∑ 𝔭 ∈ S, (h * w * D 𝔭) • (W.wide e).div (some 𝔭) → (c = 0 ∨ ∀ 𝔭 ∈ S, OffAux e 𝔭) → Congruent V h (.on c B s w (e α)) (.on c B s w (e α'))
  | symm {h P Q} : Congruent V h P Q → Congruent V h Q P
  | trans {h h' P Q R} : Congruent V h P Q → Congruent V h' Q R → Congruent V (h + h') P R
  | mono {h h' P Q} : Congruent V h P Q → h ≤ h' → Congruent V h' P Q

variable {W} in
theorem Congruent.directions {V} {B : G} {s w : Leg} {h : ℝ} {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (α α' : K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (D : HeightOneSpectrum (𝓞 K) → ℝ) (l : (w : ℝ) ≤ s) (k : 0 ≤ h) (H : ∀ 𝔭 ∈ S, 0 ≤ D 𝔭 ∧ ∀ k : ℕ, (k : ℝ) ≤ s / w →
      Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1 ∧ Spot.abs (some 𝔭) (Ring.choose α k - Ring.choose α' k) ≤ Real.exp (-D 𝔭))
    (v : V ≤ ∑ 𝔭 ∈ S, (h * w * D 𝔭) • (W.wide e).div (some 𝔭)) : Congruent W V h ⟨B, s, w, e α⟩ ⟨B, s, w, e α'⟩ := .directionsOn e α α' S D l k H v (.inl rfl)

structure Rules where
  val : Problem → L.Sub Unit
  ex : Problem → ℝ
  defect : L.Div → Problem → ℝ
  C : ℝ
  sites : Set Site
  one_le : 1 ≤ C
  countable : sites.Countable
  on (P) : On sites (val P)
  rk_val (P) : rk (val P) = 1 / 2
  bdl (P) : Bdl (val P)
  ex_nonneg (P) : 0 ≤ ex P
  ex_le (P) : ex P ≤ C
  exists_ex_le : ∀ ε > 0, ∃ B s w, ex ⟨B, s, w, 0⟩ ≤ ε
  defect_nonneg (V P) : 0 ≤ defect V P
  defect_le (V P) : defect V P ≤ C
  ex_near {h P Q} : Near h P Q → |ex P - ex Q| ≤ C * h
  dist_near {h P Q} : Near h P Q → dist (val P) (val Q) ^ 2 ≤ C * h
  ht_bound {P l} : P.Bound (sizeConst * l) ∧ IsBoundedSheet P.sheet → ht (val P) ≤ C * l
  sum_bound {P l} {J : Type} (S : Finset J) (V : J → L.Div) : P.Bound (sizeConst * l) ∧ IsBoundedSheet P.sheet → (∀ j ∈ S, Modulus W (V j)) →
    (S : Set J).Pairwise (fun j k => V j ⊓ V k = 0) → ∑ j ∈ S, ddeg (V j) * defect (V j) P ≤ C * l
  ex_congruent {V h P Q} : Modulus W V → Congruent W V h P Q → |ex P + defect V P - (ex Q + defect V Q)| ≤ C * h
  dist_congruent {V h P Q} : Modulus W V → Congruent W V h P Q → distAt V (val P) (val Q) ^ 2 ≤ C * h + defect V P + defect V Q

structure Coordinate extends Rules W where
  ex_scale (B s w t) : ex ⟨B, t * s, t * w, 0⟩ = ex ⟨B, s, w, 0⟩

variable {W} (Y : Rules W)

theorem Rules.val_eq {P Q} (n : Near 0 P Q) : Y.val P = Y.val Q := by simpa using Y.dist_near n
theorem Rules.ex_eq {P Q} (n : Near 0 P Q) : Y.ex P = Y.ex Q := by simpa [sub_eq_zero] using Y.ex_near n
theorem Rules.defect_eq {V P Q} (m : Modulus W V) (n : Near 0 P Q) : Y.defect V P = Y.defect V Q := by
  simpa [sub_eq_zero, Y.ex_eq n] using Y.ex_congruent m (.near n)

theorem Rules.ht_le {P l} : P.Size l → ht (Y.val P) ≤ Y.C * l := fun ⟨_, n, b⟩ => Y.val_eq n ▸ Y.ht_bound b

theorem Rules.sum_defect {P l} {J : Type} (S : Finset J) (V : J → L.Div) : P.Size l → (∀ j ∈ S, Modulus W (V j)) →
    (S : Set J).Pairwise (fun j k => V j ⊓ V k = 0) → ∑ j ∈ S, ddeg (V j) * Y.defect (V j) P ≤ Y.C * l := fun ⟨_, n, b⟩ m d =>
  (Finset.sum_congr rfl fun j h => by rw [Y.defect_eq (m j h) n]).trans_le (Y.sum_bound S V b m d)

def Rules.Moves : Prop := ∃ c > 0, ∀ ε > 0, ∃ (B B' : G) (s w : Leg), (w : ℝ) ≤ s ∧
  Y.ex ⟨B, s, w, 0⟩ ≤ ε ∧ Y.ex ⟨B', s, w, 0⟩ ≤ ε ∧ c ≤ dist (Y.val ⟨B, s, w, 0⟩) (Y.val ⟨B', s, w, 0⟩)

def Rules.HasDegree : Prop := ∀ B, ∃ c > 0, ∀ᶠ r : Leg in atTop.comap Leg.toReal, ∀ w : Leg, ∀ᶠ ζ : ℕ in atTop, ∀ A, Bdl A →
  dist A (Y.val ⟨B * upper (ζ : Adele), r * w, w, 0⟩) ≤ c → c * (r * w) * Real.log ζ ≤ ht A

end RankTwoForms.Planes
