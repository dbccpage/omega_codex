import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Power
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Entropy

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Symmetry
open Galois MeasureTheory _root_.GaussianFoundations.Flag Set Real
open scoped RealInnerProductSpace

variable {L Ω : Lin} [Tensor L] [Tensor Ω] {T : Type} [MeasurableSpace T] {f g : T → ℝ}

theorem bounded (u : Label L T) (h : Observable f) : ∃ a b, (flagOf u f).LawSupportedIn (Icc a b) :=
  let ⟨_, b⟩ := h.2; ⟨_, _, lawSupportedIn_flagOf u h measurableSet_Icc fun t => abs_le.1 (b t)⟩

theorem weight (u : Label L T) (h : Observable f) (p : ∀ t, 0 ≤ f t) : IsWeight (flagOf u f) :=
  let ⟨_, b⟩ := h.2; ⟨_, lawSupportedIn_flagOf u h measurableSet_Icc fun t => ⟨p t, (abs_le.1 (b t)).2⟩⟩

theorem boltzmannNormalizedExp_flagOf (u : Label L T) (h : Observable f) : boltzmannNormalizedExp (flagOf u f) = flagOf u fun t => exp (f t - logMeanExp (flagOf u f)) := by
  obtain ⟨C, b⟩ := h.2
  rw [boltzmannNormalizedExp_eq (lawSupportedIn_flagOf u h measurableSet_Icc fun t => abs_le.1 (b t)), comp_flagOf u h]; simp [(abs_le.1 (b _)).2]

theorem times_flagOf [Complete L] (u : Label L T) (h : Observable f) (k : Observable g) (p : ∀ t, 0 ≤ f t) (q : ∀ t, 0 ≤ g t) :
    times (flagOf u f) (flagOf u g) = flagOf u fun t => f t * g t := by
  refine times_eq (weight u h p) (weight u k q) (fun a _ b b0 => ?_) (by rw [mean_flagOf u (h.mul k), pair_flagOf u h k])
  rw [flagOf_apply _ h, flagOf_apply _ k, flagOf_apply _ (h.mul k), ← u.inter (h.measurableSet a) (k.measurableSet b)]
  exact u.mono ((h.mul k).measurableSet _) fun t m => mul_le_mul m.1 m.2 b0 (p t)

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (M : MatrixGroup G) (P : Spins) (β : ℝ) (u : Label L G) (ξ : M.E)

def energy : RankOneConstantFlag L := flagOf u fun g => 2 * (β * ⟪ξ, M g⟫)

def order : RankOneConstantFlag L := boltzmannNormalizedExp (energy M β u ξ)

def Ψ (μ : Measure G) (ξ : M.E) : ℝ := log (∫ g, exp (2 * (β * ⟪ξ, M g⟫)) ∂μ) - β * ‖ξ‖ ^ 2

def Coupled (C : RankOneConstantFlag L) : Prop :=
  ∃ w : Label L (G × G), w.map Prod.fst = u ∧ w.map Prod.snd = u.image (P.copy 1) ∧ C = flagOf w fun p => β * ⟪M p.1, M p.2⟫

theorem img_order (φ : Emb L Ω) : img φ (order M β u ξ) = order M β (u.image φ) ξ := by
  simp only [order, energy, ← img_flagOf]; exact (boltzmannNormalizedExp_map (Map.isEmb_ofEmb φ).1).symm

variable {M P β u} {C ρ : RankOneConstantFlag L}

theorem Coupled.image (j : SitedFieldEmbedding L Ω) : Coupled M P β u C → Coupled M P β (u.image j.toEmb) (img j.toEmb C) := fun ⟨w, a, b, e⟩ =>
  ⟨w.image j.toEmb, by rw [← Label.image_map, a], by rw [← Label.image_map, b, Label.image_perm], e ▸ img_flagOf ..⟩

variable [CompactSpace G] [BorelSpace G] [Complete L]

theorem logMeanExp_energy : logMeanExp (energy M β u ξ) = Ψ M β u.law ξ + β * ‖ξ‖ ^ 2 := by
  rw [logMeanExp, energy, integral_flagOf u .of_continuous exp, Ψ, sub_add_cancel]

theorem order_eq : order M β u ξ = flagOf u fun g => exp (2 * (β * ⟪ξ, M g⟫) - logMeanExp (energy M β u ξ)) := boltzmannNormalizedExp_flagOf u .of_continuous

theorem isState_order {S} (o : u.In (On S)) : IsState S (order M β u ξ) := by
  obtain ⟨_, _, b⟩ := bounded u (f := fun g => 2 * (β * ⟪ξ, M g⟫)) .of_continuous
  refine ⟨?_, ?_, mean_boltzmannNormalizedExp b⟩ <;> rw [order_eq]
  exacts [flagOf_mem o _, weight u .of_continuous fun _ => exp_nonneg _]

theorem integrable {E : Type} [NormedAddCommGroup E] {f : G → E} (μ : Measure G) [IsFiniteMeasure μ] (c : Continuous f := by fun_prop) : Integrable f μ :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

variable [TopologicalSpace.MetrizableSpace G] (c : Coupled M P β u C) (o : u.In (On (P.sites {0})))
include c o

theorem Coupled.le_Φ (b0 : 0 ≤ β) : Ψ M β u.law ξ ≤ P.Φ 2 C (order M β u ξ) := by
  obtain ⟨w, a, b, rfl⟩ := c
  obtain ⟨_, _, s⟩ := bounded u (f := fun g => 2 * (β * ⟪ξ, M g⟫)) .of_continuous
  have law : w.law = u.law.prod u.law := congrArg Label.law <| Label.ext_prod
    (w' := u.prod (u.image (P.copy 1)) fun V V' => P.indep (o V) (P.on_copy (o V') 1)) (by simpa using a) (by simpa using b)
  have e : entropy (order M β u ξ) + pair (order M β u ξ) (energy M β u ξ) = _ := (entropy_boltzmannNormalizedExp s).trans (logMeanExp_energy ξ)
  obtain ⟨r, k, p, q⟩ : ∃ r : G → ℝ, Continuous r ∧ (∀ g, 0 ≤ r g) ∧ order M β u ξ = flagOf u r := by
    refine ⟨_, ?_, ?_, order_eq ξ⟩; exacts [by fun_prop, fun _ => exp_nonneg _]
  obtain ⟨η, m⟩ : ∃ η, ∀ x, ∫ g, r g * ⟪x, M g⟫ ∂u.law = ⟪η, x⟫ :=
    ⟨∫ g, r g • M g ∂u.law, fun x => by rw [real_inner_comm, ← integral_inner (integrable _)]; simp [real_inner_smul_right]⟩
  rw [Spins.Φ, P.statePower_succ, P.statePower_one (isState_order ξ o).bounded, eq_sub_of_add_eq e, q, energy, pair_flagOf u .of_continuous .of_continuous,
    img_flagOf, ← b, show flagOf u r = flagOf (w.map Prod.fst) r by rw [a], flagOf_map .of_continuous, flagOf_map .of_continuous,
    times_flagOf w .of_continuous .of_continuous (fun _ => p _) fun _ => p _, pair_flagOf w .of_continuous .of_continuous, law,
    integral_prod _ (Observable.integrable .of_continuous _)]
  simp only [mul_assoc, mul_left_comm (r _) β, mul_left_comm (r _) 2, integral_const_mul, m, real_inner_self_eq_norm_sq]
  linear_combination β * (sq_nonneg ‖η - ξ‖ + norm_sub_sq_real η ξ)

theorem Coupled.Φ_le [Lemma72] (h : IsState (P.sites {0}) ρ) : ∃ ξ, P.Φ 2 C ρ ≤ Ψ M β u.law ξ - dist ρ (order M β u ξ) ^ 2 / 4 := by
  obtain ⟨w, a, b, rfl⟩ := c
  have e := Map.isEmb_ofEmb (ι := Unit) (P.copy (L := L) 1)
  obtain ⟨ν, _, first, second⟩ := Lemma72.out (ρ' := img (P.copy 1) ρ) w h
    ⟨fun t => P.on_compl (P.on_copy (h.on t) 1), IsWeight.map h.bounded _, (e.mean ρ).trans h.mean⟩ (a ▸ o) (b ▸ fun V => P.on_compl (P.on_copy (o V) 1))
  let F (x : M.E) := pair ρ (flagOf u fun g => β * ⟪x, M g⟫)
  have k : ConcaveOn ℝ univ F := ⟨convex_univ, fun x _ y _ s t p q _ => by
    simp only [F, smul_eq_mul]
    rw [← pair_smul_right _ _ p, ← pair_smul_right _ _ q, smul_flagOf u .of_continuous p, smul_flagOf u .of_continuous q]
    refine (le_pair_flagOf_add u .of_continuous .of_continuous ρ).trans_eq ?_
    simp [inner_add_left, real_inner_smul_left, mul_add, mul_left_comm]⟩
  have c := k.continuousOn isOpen_univ
  have j := k.le_map_integral c isClosed_univ (f := M) (μ := ν) (by simp) (integrable ν) (integrable ν ((continuousOn_univ.1 c).comp M.continuous))
  have m x := integral_inner (𝕜 := ℝ) (integrable (f := M) ν) x
  generalize ∫ g, M g ∂ν = ξ at j m
  replace first := (first (fun p => β * ⟪M p.1, M p.2⟫) (by fun_prop)).2
  replace second := second (fun g => 2 * (β * ⟪ξ, M g⟫)) (by fun_prop)
  obtain ⟨_, _, s⟩ := bounded u (f := fun g => 2 * (β * ⟪ξ, M g⟫)) .of_continuous
  have third : _ ≤ logMeanExp (energy M β u ξ) - dist ρ (order M β u ξ) ^ 2 / 2 := gibbs_pinsker h.bounded.choose_spec h.mean s
  rw [logMeanExp_energy, energy, ← smul_flagOf u .of_continuous zero_le_two, pair_smul_right _ _ zero_le_two] at third
  simp only [a, b, ← img_flagOf, e.pair, integral_const_mul, m, real_inner_self_eq_norm_sq] at first second
  refine ⟨ξ, ?_⟩
  rw [Spins.Φ, P.statePower_succ, P.statePower_one h.bounded]; simp only [Ψ, F] at j third ⊢; linarith

end GaussianFoundations.Nullstellensatz.Symmetry
