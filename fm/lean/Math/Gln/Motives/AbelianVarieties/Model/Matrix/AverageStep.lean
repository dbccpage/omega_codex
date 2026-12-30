import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Bundles
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Length

noncomputable section
namespace ShtukaTheory.Theta.Mx.Avg
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Lin.Sub MeasureTheory
open GaussianFoundations.Motives (Aut)

section
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] {β : Type*} (A : Finset β) (V : β → L.Div) (u : ℝ) (U : β → L.Sub Unit)

def marked : L.Sheaf Unit := A.inf fun a => sheaf (U a) ⊔ ideal (V a)

def core : L.Sub Unit := sat (Step ⊥ (marked A V U) (-u))

theorem core_smul (τ : Aut L) : core A V u (fun a => τ • U a) = τ • core A V u U := by
  have e : marked A V (fun a => τ • U a) = Aut.onSheaf τ (marked A V U) := by simp [marked]
  have k := Aut.step_onSheaf τ ⊥ (marked A V U) (-u)
  rw [Lax.map_bot] at k
  rw [core, e, k, Aut.sat_onSheaf, Aut.emb_unit, core]

variable {U} in
theorem on_core {S : Set Site} (h : ∀ a, On S (U a)) : On S (core A V u U) :=
  Lies.on_sat (Lies.Step (Class.bot _) (Class.finsetInf _ fun a _ => Class.sup _ (lies_sheaf (h a)) (lies_ideal _)) _)

theorem bundle_core : Bdl (core A V u U) := isBundle_sat _

theorem height_step_le : height (Step ⊥ (marked A V U) (-u)) ≤ u * rk (core A V u U) := by
  have := above_Step (bot_le (a := marked A V U)) (-u) ⊥ le_rfl bot_le
  simp only [Lax.map_bot, rk_bot, height_bot] at this
  rw [core]; linarith

theorem ht_core_le (hu : 0 ≤ u) : ht (core A V u U) ≤ u :=
  (ht_sat_le _).trans ((height_step_le A V u U).trans (mul_le_of_le_one_right hu (rk_le_one _)))

variable {A V U}

theorem height_sup_ideal {D : L.Div} {X : L.Sub Unit} (p : 0 ≤ D) (h : Bdl X) : height (sheaf X ⊔ ideal D) = (1 - rk X) * ddeg D := by
  have : height (sheaf X ⊓ ideal D) = ht X + rk X * ddeg D := by simpa using height_inf_ideal p h
  linarith [height_sup_add_inf (sheaf X) (ideal D), height_sheaf h, height_ideal p]

theorem ideal_le_marked (p : ∀ a, 0 ≤ V a) : ideal (∑ a ∈ A, V a) ≤ marked A V U :=
  Finset.le_inf fun _ m => le_sup_of_le_right (ideal_anti (Finset.single_le_sum (fun a _ => p a) m))

theorem height_marked (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0) (b : ∀ a ∈ A, Bdl (U a)) :
    height (marked A V U) = ∑ a ∈ A, (1 - rk (U a)) * ddeg (V a) := by
  induction A using Finset.cons_induction with
  | empty => simp [marked]
  | cons a s n ih =>
    rw [Finset.forall_mem_cons] at b
    have z : V a ⊓ ∑ a ∈ s, V a = 0 := Reduction.inf_sum_eq_zero (p a) fun a' m => d (ne_of_mem_of_not_mem m n).symm
    have t : (sheaf (U a) ⊔ ideal (V a)) ⊔ marked s V U = ⊤ := by
      rw [eq_top_iff, ← ideal_zero, ← z, ideal_inf (p a) (Finset.sum_nonneg fun a _ => p a)]
      exact sup_le_sup le_sup_right (ideal_le_marked p)
    have k := height_sup_add_inf (sheaf (U a) ⊔ ideal (V a)) (marked s V U)
    rw [t, height_top, zero_add, ih b.2, height_sup_ideal (p a) b.1] at k
    rw [Finset.sum_cons, ← k, marked, Finset.inf_cons, marked]

theorem rk_core_le {q s : ℝ} (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0) (b : ∀ a ∈ A, Bdl (U a))
    (r : ∀ a ∈ A, rk (U a) ≤ q) (e : ∑ a ∈ A, ddeg (V a) = s) : (s - u) * rk (core A V u U) ≤ s * q := by
  have h1 : (1 - q) * s ≤ height (marked A V U) := by
    rw [height_marked p d b, ← e, Finset.mul_sum]
    exact Finset.sum_le_sum fun a m => mul_le_mul_of_nonneg_right (sub_le_sub_left (r a m) 1) (height_ideal (p a) ▸ height_nonneg _)
  have h2 := height_step_le A V u U
  have h3 := height_sup_add_inf (marked A V U) (sheaf (core A V u U))
  have h4 : marked A V U ⊓ sheaf (core A V u U) = _ := Step_saturated bot_le (-u)
  have h5 : height (marked A V U ⊔ sheaf (core A V u U)) ≤ height (sheaf (core A V u U) ⊔ ideal (∑ a ∈ A, V a)) :=
    height_anti (sup_le le_sup_right (le_sup_of_le_left (ideal_le_marked p))) (by simp)
  rw [height_sup_ideal (Finset.sum_nonneg fun a _ => p a) (bundle_core ..), map_sum, e] at h5
  rw [h4] at h3
  linarith [height_nonneg (sheaf (core A V u U))]

variable {ι : Type} [Finite ι] {F : L.Sheaf ι}

theorem below_cut (s : Finset β) (p : β → Mat ι Unit) {K' K : β → L.Sheaf Unit} {a : ℝ} (l : ∀ j, K' j ≤ K j)
    (b : ∀ j, Below (K' j) (K j) a) (h : ∀ j, F.map (p j) ≤ K j) : Below (F ⊓ s.inf fun j => (K' j).comap (p j)) F a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih =>
    have := ((b j).of_map (p j) (l j) (h j) rfl).inf ih inf_le_left inf_le_left
    rwa [inf_idem, ← inf_inf_distrib_left, ← Finset.inf_cons (f := fun j => (K' j).comap (p j))] at this

theorem sat_finsetInf {G : β → L.Sheaf ι} (h : ∀ a, sat (G a) = ⊤) : sat (A.inf G) = ⊤ := by simp [h]

theorem len_le_sum {G : β → L.Sheaf ι} (h : ∀ a, sat (G a) = ⊤) : len F (A.inf G) ≤ ∑ a ∈ A, len F (G a) := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.inf_cons, Finset.sum_cons]
    exact (len_inf_le (h a ▸ le_top) (sat_finsetInf h ▸ le_top)).trans (add_le_add le_rfl ih)

end

theorem excess_le_excess_sub_excess {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {f t y a b : α} (l : y ≤ t) (h : a ≤ f ⊓ t) (k : y ≤ b) :
    exc a b ≤ exc f y - exc f t := by
  refine (excess_mono₃ h k).trans_eq ?_
  simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]; ring

theorem lintegral_le {α : Type*} [MeasurableSpace α] {m : Measure α} {ρ g : α → ENNReal} (mρ : Measurable ρ) (total : ∫⁻ ω, ρ ω ∂m = 1)
    {bad : Set α} {ε a b : ENNReal} (small : m.withDensity ρ bad ≤ ε) (h : ∀ ω, g ω ≤ ρ ω * b) (k : ∀ ω ∉ bad, g ω ≤ ρ ω * a) :
    ∫⁻ ω, g ω ∂m ≤ a + ε * b := by
  have mB := measurableSet_toMeasurable (m.withDensity ρ) bad
  rw [← measure_toMeasurable, withDensity_apply _ mB] at small
  rw [← lintegral_add_compl _ mB, add_comm]
  refine add_le_add ?_ ?_
  · refine (setLIntegral_mono' mB.compl fun ω n => k ω fun i => n (subset_toMeasurable _ _ i)).trans
      ((setLIntegral_le_lintegral _ _).trans_eq ?_)
    rw [lintegral_mul_const _ mρ, total, one_mul]
  · refine (lintegral_mono h).trans ?_
    rw [lintegral_mul_const _ mρ]
    gcongr

end ShtukaTheory.Theta.Mx.Avg
