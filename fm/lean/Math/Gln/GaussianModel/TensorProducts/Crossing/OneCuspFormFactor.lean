import Gln.GaussianModel.TensorProducts.Crossing.Restriction
import Gln.GaussianModel.TensorProducts.Hodge.Defs
import Gln.GaussianModel.TensorProducts.CuspForms.TruncatedWeights

namespace GaussianTensorProducts.Cross
open Grand Grand.Limit Finset Theory _root_.GaussianTensorProducts.Cycle Real Site NumberField

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R B B' α β : ι → ℝ} {𝒯 : Theory R P} {ϑ W u x E x' E' : ι → P → ℝ} {n N : ℕ} {ρ s : ℝ}
  {c : P → Chain n} {F : GL (Fin n) 𝔸 → ℂ} {A : GaussianFoundations.Ideles.Place ℚ → Fin n → ℂ} {q j : ι → ℕ}

theorem factorCutoff_one (r : 0 < ρ) (l : |s| ≤ ρ / 2) : factorCutoff ρ s = 1 := Complex.ofReal_eq_one.2 (plateau_eq_one (half_pos r) (abs_le.1 l).1 (abs_le.1 l).2)

theorem abs_of_factorCutoff (r : 0 < ρ) (h : factorCutoff ρ s ≠ 0) : |s| < ρ := by
  have := plateau_ne_zero (by linarith) (half_pos r) (Complex.ofReal_ne_zero.1 h); grind

theorem place_eq {q : ℕ} (pr : q.Prime) : (place q).asIdeal = .span {↑q} := by
  refine (Ideal.map_span ..).trans ?_
  simp [pr]

theorem exists_hecke (vec : IsVector N A F) (r : 0 < ρ) (prime : ∀ i, (q i).Prime) (away : ∀ i, ¬q i ∣ N) (ne : ∀ i, j i ≠ 0) (b : Bounded R fun i => (q i : ℝ) ^ j i) :
    Bounded R (fun i => power (q i) (j i) (A (place (q i)))) ∧ ∃ (L : ∀ i, Frames n (q i) (j i)) (δ : ι → ℝ), Negligible R δ ∧
      ∀ i g k β, |position (Chain.join g k) - j i * log (q i) - β| ≤ ρ / 2 →
        ‖(L i).op (cuspWeight F (factorCutoff ρ) (R i) β) (Chain.join g k) - power (q i) (j i) (A (place (q i))) * trunc F (R i) (Chain.join g k)‖ ≤ δ i := by
  choose L e using fun i => exists_frames (prime i) (place_eq (prime i)) (ne i) vec.isCuspForm (vec.satake _ (mt (mem_place (place_eq (prime i))).1 (away i)))
  have total := Bounded.sum_many (f := fun i x => ‖((L i).ν x : ℂ)‖) ((b.pow (n * n)).of_nonneg (by simp) fun i => mod_cast (L i).card_le)
    (bounded_nu (L := fun a : Σ i, (L i).ι => (L a.1).1) (b.comp _) (·.2)).norm
  have le {G : GL (Fin n) 𝔸 → ℂ} {C} (l : ∀ h, ‖G h‖ ≤ C) (i h) : ‖(L i).op G h‖ ≤ (∑ x, ‖((L i).ν x : ℂ)‖) * C :=
    (norm_sum_le_of_le _ fun _ _ => norm_mul_le_of_le le_rfl (l _)).trans (by have := (norm_nonneg _).trans (l 1); rw [← sum_mul]; gcongr; simp)
  have bound : Bounded R fun i => power (q i) (j i) (A (place (q i))) := by
    obtain ⟨⟨h, z⟩, C, l⟩ := And.intro (Function.ne_iff.1 vec.ne_zero) vec.bounded
    obtain ⟨g, γ, _, ⟨k, rfl⟩, rfl⟩ := 𝔸.exists_joinGL_mul h
    rw [vec.right] at z
    exact (((total.mul (.const C)).of_le fun i => le l i (Chain.join g k)).div_const (F (Chain.join g k))).congr fun i => div_eq_of_eq_mul z (e i g k)
  refine ⟨bound, L, _, (total.mul_negligible (vec.negligible_floor R)).add (bound.norm.mul_negligible (vec.negligible_floor R)), fun i g k β l =>
    (norm_sub_le_of_le (le (norm_trunc_sub F (R i)) i (Chain.join g k)) (norm_mul_le_of_le le_rfl (norm_trunc_sub F (R i) (Chain.join g k)))).trans_eq' ?_⟩
  rw [mul_sub, ← e]
  simp only [Frames.op, mul_sub, sum_sub_distrib, sub_sub_sub_cancel_right]
  congr 2
  exact sum_congr rfl fun x o => by rw [cuspWeight, position_frame, (mem_filter.1 o).2, factorCutoff_one r l, one_mul]

theorem factor {σ : Site 𝒯 (fun i => zp (q i)) ϑ} (hW : σ.Small W) (hu : 𝒯.Slim u) (vec : IsVector N A F) (hn : n ≠ 0) (r : 0 < ρ) (r' : ρ ≤ 1 / 8)
    (w : 𝒯.Weighs (fun _ => c) B α x E fun i => cuspWeight F (factorCutoff ρ) (R i) (α i)) (w' : 𝒯.Weighs (fun _ => c) B' β x' E' fun i => cuspWeight F (factorCutoff ρ) (R i) (β i))
    (k : 𝒯.IsTest ϑ fun i => test n (fun p => weight (cuspWeight F (factorCutoff ρ) (R i) (β i)) (c p)) (x' i) (E' i))
    (prime : ∀ i, (q i).Prime) (away : ∀ i, ¬q i ∣ N) (bq : Bounded R fun i => (q i : ℝ)) (b : Bounded R fun i => (q i : ℝ) ^ j i)
    (obeys : ∀ i, ∀ p ∈ 𝒯.good i, Obeys (c p) (tau p)) (cases : j = 0 ∨ Apart 𝒯 (fun _ => c) (fun i => zp (q i)) q j α β) (le : ∀ i, ∀ p ∈ 𝒯.good i, ϑ i p ≤ E i p)
    (deep : ∀ i, ∀ p ∈ σ.S i, 0 < u i p → W i p = zp (q i) p ∧ u i p + 2 * zp (q i) p ≤ E i p)
    (core : ∀ i, ∀ p ∈ σ.S i, weight (cuspWeight F (factorCutoff ρ) (R i) (α i)) (c p) ≠ 0 ∧ |spot (α i) p - α i| ≤ ρ / 2 ∧ |spot (α i) p - j i * log (q i) - β i| ≤ ρ / 2) :
    σ.Eqv W (fun i => dv (u i) * (theta (dv (x i)) (dv (x i) - dv (E i)) n * test n (fun p => weight (cuspWeight F (factorCutoff ρ) (R i) (β i)) (c p)) (x' i) (E' i)))
      fun i => dv (u i) * (lab (fun p => power (q i) (j i) (A (place (q i))) * weight (cuspWeight F (factorCutoff ρ) (R i) (α i)) (c p)) *
        (dv (x i) * (dv (x i) - dv (E i))) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have key {i p} (o : p ∈ σ.S i) : ∃ h, At (c p) h ∧ Reaches (B i) (c p) (position h) ∧ |position h - α i| ≤ ρ / 2 ∧ |position h - j i * log (q i) - β i| ≤ ρ / 2 := by
    obtain ⟨h, z, a, t, l⟩ := exists_lattice w (σ.good o) (core i p o).1
    replace l := l _ (obeys i p (σ.good o))
    exact ⟨h, a, t, spot_eq (α := α i) (l.1.trans_le l.2).ne' (by linarith [abs_of_factorCutoff r (left_ne_zero_of_mul z)]) ▸ (core i p o).2⟩
  have last {X} := theta_mul (X := X) hW w.ends le fun i p o => let ⟨_, _, t, l, _⟩ := key o; ⟨_, by linarith, t⟩
  have Θ := hW.refl (test_theta (.dv σ.isCuttingDivisor_theta w.isCut.good) (.sub (.dv σ.isCuttingDivisor_theta w.isCut.good) (.dv σ.isCuttingDivisor_theta w.slim.1)) (m + 1))
  have label {a} (b : Bounded R a) := Label.mul (.const σ.isCuttingDivisor_theta b) (lower_test w.label σ.isCuttingDivisor_theta le)
  have du := hW.refl (.dv σ.isCuttingDivisor_theta hu.1)
  obtain rfl | apart := cases
  · have := restrict_zero hW w.label w'.label w.isCut.good w'.isCut.good le k fun i p o => by
      obtain ⟨h, a, t, l, l'⟩ := key o
      simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, sub_zero] at l'
      have e : weight (cuspWeight F (factorCutoff ρ) (R i) (α i)) (c p) = cuspWeight F (factorCutoff ρ) (R i) (β i) h :=
        (weight_at w (σ.good o) a (by linarith)).trans (by simp only [cuspWeight, factorCutoff_one r l, factorCutoff_one r l'])
      have u := w.eq i p (σ.good o) _ (by linarith) t
      have v := w'.eq i p (σ.good o) _ (by linarith) ((w'.height i).reaches (w.isCut.sharp.pos i p (σ.good o)).choose_spec a (e ▸ (core i p o).1))
      exact ⟨(weight_at w' (σ.good o) a (by linarith)).trans e.symm, v.1.trans u.1.symm, v.2.trans u.2.symm⟩
    exact du.mul ((Θ.mul this).trans (((hW.refl (label (.const (m + 1 : ℂ)))).mul (last (.inl rfl))).congr (fun _ => mul_left_comm ..) (by simp [power])))
  obtain ⟨bound, L, δ, d, e⟩ := exists_hecke vec r prime away apart.ne b
  have := restrict hW hu w.ends w' apart k L (b.mul bq) (label bound) d deep fun i p o => let ⟨_, _, t, l, l'⟩ := key o; ⟨_, by linarith, t, fun g k a z => by
    rw [← z] at l l'
    rw [weight_at w (σ.good o) a (by linarith), cuspWeight.eq_1 _ _ _ (α i), factorCutoff_one r l, one_mul]; exact e i g k _ l'⟩
  exact ((Θ.mul this).congr (fun _ => mul_left_comm ..) fun _ => by ring).trans (du.mul ((hW.refl (label bound)).mul (last (.inr rfl))))

theorem finsum_spot {p α} {ψ : ℝ → ℂ} (o : Obeys (c p) (tau p)) (h : ∀ s, ψ s ≠ 0 → |s - α| < 1 / 4 ∧ valueAt F (c p) s ≠ 0) : ∑ᶠ s, ψ s = ψ (spot α p) :=
  finsum_eq_single _ _ fun s ne => by_contra fun z => by
    classical
    obtain ⟨⟨g, a, rfl⟩, -⟩ := dite_ne_right_iff.1 (h s z).2
    exact ne (spot_eq (a.stays.duration_pos.trans_le (duration_le o a.stays)).ne' (h _ z).1).symm

theorem weight_spot {p α t χ} (o : Obeys (c p) (tau p)) (h : ∀ s, χ s ≠ 0 → |s| < 1 / 4) :
    weight (cuspWeight F χ t α) (c p) = χ (spot α p - α) * valueAt (trunc F t) (c p) (spot α p) := by
  refine .trans (finsum_congr fun s => ?_) (finsum_spot (ψ := fun s => χ (s - α) * valueAt (trunc F t) (c p) s) o fun _ z => (mul_ne_zero_iff.1 z).imp_left (h _))
  unfold valueAt; split_ifs with k
  · rw [cuspWeight, k.choose_spec.2]
  simp

end GaussianTensorProducts.Cross
