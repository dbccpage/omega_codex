import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.Points.RandomPoints.LoebMeasure
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Convert
import Gln.GaussianModel.RankTwo.Lattices.RandomPoints

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

def RandomLaw (μ : RayPrime → Measure G) : Prop := ∀ J : ℕ, ∀ ε > 0, ∀ᶠ p : RayPrime in cofinite, Lattices.Random (Γm (p.asIdeal ^ J)) ε (μ p)

theorem exists_net (R : ℝ) {δ : ℝ} (d : 0 < δ) : ∃ r : SimpleFunc G G, ∀ g, move (r g * g⁻¹) < δ ∨ r g = 1 ∧ R < size g := by
  have o (c : G) : IsOpen {g : G | move (c * g⁻¹) < δ} := isOpen_lt (by fun_prop) (by fun_prop)
  have (s : Finset G) : ∃ r : SimpleFunc G G, ∀ g, move (r g * g⁻¹) < δ ∨ r g = 1 ∧ ∀ c ∈ s, ¬move (c * g⁻¹) < δ := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨.const _ 1, by simp⟩
    | cons c s _ h =>
      obtain ⟨r, h⟩ := h
      refine ⟨.piecewise _ (o c).measurableSet (.const _ c) r, fun g => ?_⟩
      by_cases k : move (c * g⁻¹) < δ
      · simp [k]
      · simpa [k, not_lt.1 k] using h g
  obtain ⟨s, k⟩ := (isCompact_size_le R).elim_finite_subcover _ o fun g _ => Set.mem_iUnion.2 ⟨g, by simpa⟩
  exact (this s).imp fun r h g => (h g).imp_right <| .imp_right fun n => lt_of_not_ge fun l => let ⟨c, m, h⟩ := Set.mem_iUnion₂.1 (k l); n c m h

def net (P : ℕ) : SimpleFunc Lattices.Lat G := (exists_net P (Nat.one_div_pos_of_nat (n := P))).choose.comp basis measurable_basis

theorem net_spec (P Λ) : move (net P Λ * (basis Λ)⁻¹) < 1 / (P + 1) ∨ net P Λ = 1 ∧ P < altitude Λ :=
  (exists_net P (Nat.one_div_pos_of_nat (n := P))).choose_spec _

theorem size_net (P Λ) : size (net P Λ) ≤ 3 * altitude Λ := by
  rcases net_spec P Λ with h | ⟨h, -⟩
  · have : size (net P Λ * (basis Λ)⁻¹) ≤ move (net P Λ * (basis Λ)⁻¹) + size 1 := by
      convert nrm_add_le ((net P Λ * (basis Λ)⁻¹).1 - 1) 1 <;> simp [size, Lattices.move]
    grw [h, Nat.one_div_le_one_div (Nat.zero_le P)] at this
    grw [← inv_mul_cancel_right (net P Λ) (basis Λ), size_mul_le, this]
    exacts [by norm_num [altitude], (size_pos _).le]
  · rw [h, size_one]; linarith [two_le_altitude Λ]

def netLaw (P : ℕ) : Weight G := (Weight.ofMeasure volume).map (net P)

instance (P) : (netLaw P).IsMean := inferInstanceAs (Weight.map _ _).IsMean
instance (P) : (netLaw P).IsFinite := Weight.isFinite_map _ (net P).finite_range

theorem netLaw_apply (P f) : netLaw P f = ∫ Λ, f (net P Λ) := Weight.ofMeasure_apply ((net P).map f).integrable_of_isFiniteMeasure

theorem netLaw_log_size : ∃ C, ∀ P, (netLaw P fun B => (size B).log) ≤ C := ⟨∫ Λ, 3 * altitude Λ, fun P => (netLaw_apply ..).trans_le <|
  integral_mono ((net P).map fun B => (size B).log).integrable_of_isFiniteMeasure (integrable_altitude.const_mul 3) fun _ =>
    (Real.log_le_self (size_pos _).le).trans (size_net ..)⟩

abbrev SmallNumbers.points (σ : SmallNumbers W) (P : ℕ) : Weight (G × Qbar) := (netLaw P).prod (σ.law P)

namespace Far
variable [Sheaves L] [Places L] (F : Far W) {β γ : Type*} (Y : Rules W)

instance (priority := high) {X : Type} : MeasurableSpace (F.I → X) := .generateFrom (.range (internalSet F.𝒰))

instance {X : Type} : Loeb (fun _ : F.I => X) F.𝒰 := ⟨rfl⟩

structure Like (c : F.Pt → β) (w : Weight F.Pt) : Prop where
  isMean : w.IsMean
  apply (Φ : β → ℝ) (m : Measurable fun z => Φ (c z)) (b : Bdd Φ := by fun_prop) : (w fun z => Φ (c z)) = F.w fun z => Φ (c z)

abbrev IsRandom (w : Weight F.Pt) : Prop := F.Like (fun z => (F.plane z, F.value Y z)) w

abbrev meanOf (μ : RayPrime → Measure G) [∀ p, IsProbabilityMeasure (μ p)] : Weight F.Pt :=
  (Weight.loeb F.𝒰 fun i => μ (F.p i)).map fun g i => (g i, 0)

abbrev small (σ : SmallNumbers W) (P : F.I → ℕ) : Weight F.Pt :=
  (Weight.ulim F.𝒰 fun i => σ.points (P i)).map fun z i => fromLine (F.p i) (z i).1 (z i).2

variable {F} {c : F.Pt → β} {w : Weight F.Pt}

theorem Like.comp (h : F.Like c w) (e : β → γ) : F.Like (fun z => e (c z)) w := ⟨h.isMean, fun Φ m b => h.apply (fun x => Φ (e x)) m⟩

theorem Like.pow (h : F.Like c w) {n} (Φ : (Fin n → β) → ℝ) (m : Measurable fun z : F.I → Fin n → G × Qbar => Φ fun k => c (z · k)) (b : Bdd Φ := by fun_prop) :
    (w.pow n fun z => Φ fun k => c (z k)) = F.w.pow n fun z => Φ fun k => c (z k) := by
  induction n with
  | zero => rfl
  | succ n k =>
    have e (x : F.Pt) (y : Fin n → F.Pt) : (fun k => c ((Fin.cons x y : _ → F.Pt) k)) = Fin.cons (c x) fun k => c (y k) := Fin.comp_cons ..
    have e' (x : F.Pt) (y : F.I → Fin n → G × Qbar) : (fun k => c fun i => (Fin.cons (x i) (y i) : _ → G × Qbar) k) = Fin.cons (c x) fun k => c (y · k) :=
      funext (Fin.cases rfl fun _ => rfl)
    simp only [Weight.pow_succ_apply, e]
    refine (w.congr fun x => k (fun y => Φ (Fin.cons (c x) y)) ?_ (b.comp _)).trans
      (h.apply (fun x => F.w.pow n fun y => Φ (Fin.cons x fun k => c (y k))) ?_ (Weight.bdd_apply _ (b.comp _)))
    · simpa only [Function.comp_def, e'] using m.comp (Loeb.measurable_map F.𝒰 fun i (y : Fin n → G × Qbar) => Fin.cons (x i) y)
    · simpa only [e', Weight.map_apply] using (F.isLimit_w.pow n).measurable_apply (fun _ (x : G × Qbar) y => Fin.cons x y) m (b.comp _)

end Far

structure SameMeans [Sheaves L] [Places L] (Y : Rules W) : Prop where
  random {μ} [∀ p, IsProbabilityMeasure (μ p)] : RandomLaw μ → ∀ᶠ F in typicalFar W, F.IsRandom Y (F.meanOf μ)
  small (σ) : ∀ᶠ F in typicalFar W, F.Like (F.value Y) (F.small σ fun i => dyadicBase (F.p i))

end RankTwoForms.Points
