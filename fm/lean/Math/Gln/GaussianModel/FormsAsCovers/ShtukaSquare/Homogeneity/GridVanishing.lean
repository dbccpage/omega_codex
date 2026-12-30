import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Homogeneity.Defs

noncomputable section
namespace FormsAsCovers.Blur.Homog
open GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal

theorem sum_le_sup {O M E : Type} [Ring O] [AddCommGroup M] [Module O M] (G : Gauge O) {X Z : E → Submodule O M} {P : Submodule O M}
    (h : ∀ e e', e' ≠ e → X e ≤ Z e') (p : ∀ e, P ≤ Z e) (s : Finset E) : ∑ e ∈ s, G (X e) (Z e) ≤ G (s.sup X) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s n ih =>
    rw [Finset.sum_insert n, Finset.sup_insert, sup_comm, G.sup_left, add_comm]
    exact add_le_add ih (G.anti_right (sup_le (Finset.sup_le fun e' m => h e' e fun q => n (q ▸ m)) (p e)))

namespace Lattices
variable {R ℬ E : Type} [Sections R] {Y : Space R} (V : Lattices Y ℬ) {o b : ℬ} {σ τ s : R} {a c w t T r r' : ℝ} {η : ℝ≥0∞}

theorem smul_mem' {ξ t' r''} (h : s ∈ V.A b a r) (m : ξ ∈ V.L b t r') (e : a + t = t') (l : r'' ≤ r + r') : s • ξ ∈ V.L b t' r'' :=
  V.anti _ _ l (e ▸ V.smul_mem h m)

theorem mul_mem' {t' r''} (h : s ∈ V.A b a r) (m : σ ∈ V.A b t r') (e : a + t = t') (l : r'' ≤ r + r') : s * σ ∈ V.A b t' r'' :=
  V.A_anti _ _ l (e ▸ V.mul_mem h m)

theorem smul_mem₀ {ξ} (h : s ∈ V.A b a 0) (m : ξ ∈ V.L b t r) : s • ξ ∈ V.L b (a + t) r := V.smul_mem' h m rfl (zero_add _).ge

theorem le_map_add_ker {Z} (l : Z ≤ V.L b t r) (σ w r') : V.Len Z (V.L b t r') ≤ V.Len (Z.map (V.mul σ)) (V.L b (w + t) r') + V.ker b σ w t r r' := by
  rw [V.Len.map_left]
  refine (V.Len.anti_right (inf_le_right (a := (V.L b (w + t) r').comap (V.mul σ)))).trans ?_
  rw [V.Len.inf_right]
  exact add_le_add le_rfl (V.Len.mono_left (inf_le_inf_right _ l))

theorem ker_mul (h : τ ∈ V.A b a 0) : V.ker b (σ * τ) (w + a) t r r' ≤ V.ker b σ w (a + t) r r' + V.ker b τ a t r r' := by
  refine (V.le_map_add_ker inf_le_left τ a r').trans (add_le_add (V.Len.mono_left ?_) le_rfl)
  rintro _ ⟨ξ, ⟨m, k⟩, rfl⟩
  exact ⟨V.smul_mem₀ h m, by simpa [mul_smul, add_assoc] using k⟩

structure Peak (o : ℬ) (b : E → ℬ) (e : E) (c t r r' : ℝ) (η : ℝ≥0∞) (ℓ : R) : Prop where
  commute (s : R) : Commute ℓ s
  mem : ℓ ∈ V.A o c 0
  zero (e') : e' ≠ e → ℓ ∈ V.A (b e') c r'
  ker : V.ker (b e) ℓ c t r r' ≤ η

structure Inside (b o : ℬ) : Prop where
  A (a r : ℝ) : V.A o a r ≤ V.A b a r
  L (t r : ℝ) : V.L o t r ≤ V.L b t r

def jets (o : ℬ) (b : E → ℬ) (T r' : ℝ) : Submodule V.O Y.Amb := V.L o T 0 ⊓ ⨅ e, V.L (b e) T r'

variable {V} {b : E → ℬ}

theorem mem_jets {ξ} : ξ ∈ V.jets o b T r' ↔ ξ ∈ V.L o T 0 ∧ ∀ e, ξ ∈ V.L (b e) T r' := by simp [jets]

variable [Fintype E] (i : ∀ e, V.Inside (b e) o) (l : ∀ e, V.L (b e) t r ≤ V.L o t 0) (p : 0 ≤ r') (h : σ ∈ V.A o w 0)
include i l p h

theorem sum_ker_le (k : ∀ e, ∃ ℓ, V.Peak o b e c t r r' η ℓ) :
    ∑ e, V.ker (b e) σ w t r r' + V.Len (V.jets o b (c + t) r') (V.L o (c + t) r') ≤
      Fintype.card E * η + V.ker o σ w (c + t) 0 r' + V.Len (V.jets o b (w + (c + t)) r') (V.L o (w + (c + t)) r') := by
  choose ℓ k using k
  let Z e := V.L (b e) t r ⊓ (V.L (b e) (w + t) r').comap (V.mul σ)
  let W := V.L o (c + t) 0 ⊓ (V.jets o b (w + (c + t)) r').comap (V.mul σ)
  have z (e e') (n : e' ≠ e) : (Z e).map (V.mul (ℓ e)) ≤ V.L (b e') (c + t) r' := by
    rintro _ ⟨ξ, m, rfl⟩
    exact V.smul_mem' ((k e).zero e' n) ((i e').L _ _ (l e m.1)) rfl (add_zero _).ge
  have zW (e) : (Z e).map (V.mul (ℓ e)) ≤ W := by
    rintro _ ⟨ξ, m, rfl⟩
    have := V.smul_mem₀ (k e).mem (l e m.1)
    refine ⟨this, mem_jets.2 ⟨V.smul_mem₀ h this, fun e' => ?_⟩⟩
    obtain rfl | n := eq_or_ne e' e
    · simp only [mul_apply]
      rw [← mul_smul, ← ((k e').commute σ).eq, mul_smul]
      exact V.smul_mem' ((i e').A _ _ (k e').mem) m.2 (by ring) (zero_add _).ge
    · exact V.smul_mem₀ ((i e').A _ _ h) (z e e' n ⟨ξ, m, rfl⟩)
  have jW : V.jets o b (c + t) r' ≤ W := fun ξ m =>
    ⟨m.1, mem_jets.2 ⟨V.smul_mem₀ h m.1, fun e => V.smul_mem₀ ((i e).A _ _ h) ((mem_jets.1 m).2 e)⟩⟩
  have Lj : V.L o (c + t) r' ≤ V.jets o b (c + t) r' := fun ξ m => mem_jets.2 ⟨V.anti _ _ p m, fun e => (i e).L _ _ m⟩
  have one : ∑ e, V.ker (b e) σ w t r r' ≤ V.Len W (V.jets o b (c + t) r') + Fintype.card E * η := by
    refine (Finset.sum_le_sum fun e _ => (V.le_map_add_ker (Z := Z e) inf_le_left (ℓ e) c r').trans (add_le_add le_rfl (k e).ker)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add ((sum_le_sup V.Len z (fun e ξ m => (mem_jets.1 m).2 e) _).trans (V.Len.mono_left (Finset.sup_le fun e _ => zW e))) (by simp)
  have two := (V.le_map_add_ker (Z := W) inf_le_left σ w r').trans
    (add_le_add (V.Len.mono_left (Submodule.map_le_iff_le_comap.2 (inf_le_right : W ≤ _))) le_rfl)
  rw [← V.Len.add_of_le jW Lj] at two
  grw [one, add_right_comm, two]
  exact le_of_eq (by ring)

theorem exists_ker_le [Nonempty E] {k : ℕ} (pos : 0 < k) (peak : ∀ j < k, ∀ e, ∃ ℓ, V.Peak o b e (c + j * w) t r r' η ℓ)
    (ker : ∀ j < k, V.ker o σ w (c + j * w + t) 0 r' ≤ η)
    (len : V.Len (V.L o (c + k * w + t) 0) (V.L o (c + k * w + t) r') ≤ k * Fintype.card E * η) : ∃ e, V.ker (b e) σ w t r r' ≤ 3 * η := by
  let P (j : ℕ) := V.Len (V.jets o b (c + j * w + t) r') (V.L o (c + j * w + t) r')
  obtain ⟨e, min⟩ := Finite.exists_min fun e => V.ker (b e) σ w t r r'
  have S : Fintype.card E * V.ker (b e) σ w t r r' ≤ ∑ e, V.ker (b e) σ w t r r' := by
    simpa using Finset.card_nsmul_le_sum .univ _ _ fun e _ => min e
  have le : η ≤ Fintype.card E * η := le_mul_of_one_le_left' (mod_cast Fintype.card_pos)
  have main (j) (q : j ≤ k) : j * Fintype.card E * V.ker (b e) σ w t r r' ≤ j * Fintype.card E * (2 * η) + P j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := sum_ker_le i l p h (peak j q)
      rw [show w + (c + j * w + t) = c + (j + 1 : ℕ) * w + t by push_cast; ring] at step
      grw [← S, (ker j q).trans le] at step
      calc _ = j * Fintype.card E * V.ker (b e) σ w t r r' + Fintype.card E * V.ker (b e) σ w t r r' := by push_cast; ring
        _ ≤ j * Fintype.card E * (2 * η) + (Fintype.card E * V.ker (b e) σ w t r r' + P j) := by
          grw [ih (by omega)]; exact le_of_eq (by ring)
        _ ≤ j * Fintype.card E * (2 * η) + (Fintype.card E * η + Fintype.card E * η + P (j + 1)) := add_le_add le_rfl step
        _ = _ := by push_cast; ring
  refine ⟨e, (ENNReal.mul_le_mul_iff_right (a := k * Fintype.card E) (by simp [pos.ne']) (ENNReal.mul_ne_top (by simp) (by simp))).1 ((main k le_rfl).trans ?_)⟩
  grw [show P k ≤ _ from (V.Len.mono_left inf_le_left).trans len]
  exact le_of_eq (by ring)

end Lattices
end FormsAsCovers.Blur.Homog
