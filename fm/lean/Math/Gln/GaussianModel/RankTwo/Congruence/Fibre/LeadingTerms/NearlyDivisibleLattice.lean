import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Charts

namespace RankTwoForms.Congruence.Fibre.Choice
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {M S Y Z : K.Mod Unit} {θ σ Λ : ℝ}

theorem mul_len_le (v : Z ≲ M) (p : 0 ≤ θ) (n : ℕ) : n * len (twist (n * θ) Z) (M ⊔ twist θ (twist (n * θ) Z)) + len (twist (n * θ) Z) M ≤ len Z M := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Nat.cast_succ, show (n + 1) * θ = θ + n * θ by ring, ← twist_twist]
    have v : twist (n * θ) Z ≲ M := by within
    generalize twist (n * θ) Z = U at *
    have : len (twist θ U) (M ⊔ twist θ (twist θ U)) ≤ len U (M ⊔ twist θ U) := by
      rw [← len_twist θ U (M ⊔ twist θ U), Hom.map_sup]; exact len_mono_right _ (sup_le_sup_right (twist_le M p) _)
    have e := len_eq_of_le_left (twist_le U p) M
    rw [sup_comm] at e
    linear_combination h + (n + 1) * this - e

theorem len_le_add {J : K.Mod Unit} (B : K.Sub Unit) (j : J ≤ M) (i : M ≤ S) (v : S ≲ M) (b : S ≲ ball 0) (p : 0 ≤ θ) :
    len J (twist θ M ⊔ sub B) ≤ len J (twist θ S ⊔ sub B) + len S (M ⊔ (twist θ S ⊔ sub B)) := by
  have l := sup_le_sup_right ((twist θ).mono i) (sub B)
  have e₁ := len_eq_of_le_left i (twist θ M ⊔ sub B)
  have e₂ := len_eq_of_le_left (twist_le S p) (twist θ M ⊔ sub B)
  have e₃ := len_twist θ S (M ⊔ sub B)
  rw [← sup_assoc, sup_of_le_left (twist_le M p)] at e₁
  rw [← sup_assoc, sup_of_le_left ((twist θ).mono i)] at e₂
  rw [Hom.map_sup, twist_sub] at e₃
  linarith [len_eq_of_le_right J l, len_eq_of_le_right M l, len_eq_of_le_left i (twist θ S ⊔ sub B),
    len_mono_left (inf_le_inf_right (twist θ S ⊔ sub B) j) (twist θ M ⊔ sub B)]

theorem hull_le_larger {w : Weight P} {A : P → K.Sub Unit} (steady : ∀ d : Chart S, w.SteadyUnderRelations (d.ker A)) (c : Chart M) (d : Chart S) (e : M ⊔ twist σ Z = S)
    (i : Y ≤ M) (v : Z ≲ M) (b : M ≲ ball 0) (p : 0 < σ) (l : 0 ≤ Λ) :
    w.hull Λ (c.leads Y) (c.kernel A) ≤ w.hull Λ (d.leads Y) (d.kernel A) + Λ * (w fun z => len Z (M ⊔ sub (A z))) / σ := by
  have le : M ≤ S := e ▸ le_sup_left
  have ge : S ≲ M := by subst e; within
  have t : Tendsto (fun n : ℕ => σ / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat σ, (eventually_gt_atTop 0).mono fun n _ => Set.mem_Ioi.2 (by positivity)⟩
  refine ge_of_tendsto (((d.tendsto_hull (steady d) (i.trans le) Λ).comp t).add_const _) ((eventually_gt_atTop 0).mono fun n n0 => ?_)
  have q : 0 < σ / n := by positivity
  have nq : n * (σ / n) = σ := by field_simp
  have key (J) (j : J ≤ Y) : w.lenShare (vanish M A fun _ => σ / n) J ≤ w.lenShare (vanish S A fun _ => σ / n) J + (w fun z => len Z (M ⊔ sub (A z))) / n := by
    have b₁ := bdd_len J (vanish S A fun _ => σ / n)
    have b₂ := bdd_len Z fun z => M ⊔ sub (A z)
    rw [← w.div_const, w.lenShare_def, w.lenShare_def, ← w.map_add]
    refine w.mono (fun z => (len_le_add (A z) (j.trans i) le ge (ge.trans b) q.le).trans (add_le_add le_rfl ?_)) (bdd_len J _)
    have h := mul_len_le (show Z ≲ M ⊔ sub (A z) by within) q.le n
    rw [nq] at h
    rw [le_div_iff₀' (by positivity)]
    refine le_trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg) (len_nonneg ..)) h
    nth_rw 1 [← e, sup_comm M, len_sup_of_le le_sup_left]
    exact len_mono_right _ (sup_le (sup_le_sup_left le_sup_right _) (le_sup_of_le_right (le_sup_of_le_left ((twist _).mono (e ▸ le_sup_right)))))
  have := (c.hull_le w A i (σ / n) Λ).trans
    (w.lenHull_le_lenHull_add fun J j _ => (mul_le_mul_of_nonneg_left (key J j) l).trans_eq (mul_add ..))
  refine le_of_mul_le_mul_left (this.trans_eq ?_) q
  simp only [Function.comp]; field_simp

end RankTwoForms.Congruence.Fibre.Choice
