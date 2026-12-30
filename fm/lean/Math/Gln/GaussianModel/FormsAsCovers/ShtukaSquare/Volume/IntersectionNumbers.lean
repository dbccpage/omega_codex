import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeVolume

noncomputable section
namespace FormsAsCovers.Blur.Volume
open Grand Grand.Toric Grand.Lower Finset Filter Topology
open Grand.Chow (of)
open Grand.Volume (vol)

variable {E : Type} [AddCommGroup E] {d m : ℕ} (Y : Numbers E d) {V : Set (Val E)} {P Q Z Z' : Val E → ℝ} (ζ ζ' : E)

def Sees (V : Set (Val E)) : Prop := ∀ D : Val E → ℝ, (∀ G ∈ V, D G = 0) → ∀ x, Y.num (of D * x) = 0

theorem pow_mul_mono (p : IsPolytope P) (q : IsPolytope Q) (z : IsPolytope Z) (z' : IsPolytope Z') (l : P ≤ Q) :
    Y.num (of Z * (of Z' * of P ^ m)) ≤ Y.num (of Z * (of Z' * of Q ^ m)) := by
  simpa [Fin.prod_univ_succ, Fin.forall_fin_succ, p, q, z, z', l] using
    Y.prod_mono (s := univ) (F := Fin.cons Z (Fin.cons Z' fun _ : Fin m => P)) (F' := Fin.cons Z (Fin.cons Z' fun _ => Q))

variable {Y}

theorem Sees.congr (h : Sees Y V) (p : IsToric P) (q : IsToric Q) (e : ∀ G ∈ V, P G = Q G) (x) : Y.num (of P * x) = Y.num (of Q * x) := by
  simpa [Chow.of_sub p q, sub_mul, sub_eq_zero] using h (P - Q) (fun G m => sub_eq_zero.2 (e G m)) x

theorem Sees.mono (h : Sees Y V) (p : IsPolytope P) (q : IsPolytope Q) (l : ∀ G ∈ V, 0 < G ζ → 0 < G ζ' → P G ≤ Q G) :
    Y.num (of (seg ζ) * (of (seg ζ') * of P ^ m)) ≤ Y.num (of (seg ζ) * (of (seg ζ') * of Q ^ m)) := by
  refine (pow_mul_mono Y p (p.sup q) (by simp) (by simp) le_sup_left).trans (sub_eq_zero.1 ?_).le
  have d := (p.sup q).toric.sub q.toric
  obtain ⟨M, e⟩ : ∃ M, M = (P ⊔ Q - Q) ⊓ seg ζ ⊓ seg ζ' := ⟨_, rfl⟩
  have t : IsToric M := e ▸ (d.inf (by simp)).inf (by simp)
  have apart := Chow.prod_eq_zero (s := univ) (D := ![P ⊔ Q - Q - M, seg ζ - M, seg ζ' - M]) fun G => by simp [Fin.exists_fin_succ, e]; grind
  simp only [Fin.prod_univ_three, Matrix.cons_val, Chow.of_sub d t, Chow.of_sub (isToric_seg _) t, Chow.of_sub (p.sup q).toric q.toric] at apart
  obtain ⟨w, pow⟩ := sub_dvd_pow_sub_pow (of (P ⊔ Q)) (of Q) m
  rw [← map_sub]
  convert h M (fun G v => by have := l G v; simp [e, seg]; grind)
    (w * ((of (seg ζ) - of M) * (of (seg ζ') - of M) + (of (P ⊔ Q) - of Q) * (of (seg ζ) + of (seg ζ') - of M))) using 2
  linear_combination w * apart + of (seg ζ) * of (seg ζ') * pow

theorem of_seg_neg : of (seg (-ζ)) = of (seg ζ) := by
  rw [← Chow.of_sub_unit (isToric_seg ζ) ζ]; congr 1; ext G; simp [seg]; grind

theorem expand (A : Chow E) (t m : ℕ) : (A + t • (of (seg ζ) + of (seg ζ'))) ^ (m + 2) =
    A ^ (m + 2) + t • (m + 2) • (A ^ (m + 1) * (of (seg ζ) + of (seg ζ'))) + t ^ 2 • ((m + 2) * (m + 1)) • (of (seg ζ) * (of (seg ζ') * A ^ m)) := by
  have a : of (seg ζ) ^ 2 = 0 := Chow.of_posPart_sq ζ
  have b : of (seg ζ') ^ 2 = 0 := Chow.of_posPart_sq ζ'
  generalize of (seg ζ) = z, of (seg ζ') = z' at a b
  simp only [nsmul_eq_mul]
  induction m with
  | zero => push_cast; linear_combination (t : Chow E) ^ 2 * (a + b)
  | succ m i => rw [pow_succ, i]; push_cast; linear_combination (t : Chow E) ^ 2 * (m + 2) * A ^ m * (A * (a + b) + t * (m + 1) * (z' * a + z * b))

variable (Y)

theorem tendsto_vol (dim : d = m + 2) (p : IsPolytope P) : Tendsto (fun t : ℕ => vol Y (P + t • cube ![ζ, ζ']) / t ^ 2) atTop
    (𝓝 (Y.num (of (seg ζ) * (of (seg ζ') * of P ^ m)) / m.factorial)) := by
  subst dim
  have inv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have := ((((inv.pow 2).mul_const (Y.num (of P ^ (m + 2)))).add (inv.mul_const ((m + 2) * Y.num (of P ^ (m + 1) * (of (seg ζ) + of (seg ζ')))))).div_const
    ((m + 2).factorial : ℝ)).add_const (Y.num (of (seg ζ) * (of (seg ζ') * of P ^ m)) / m.factorial)
  simp only [zero_pow two_ne_zero, zero_mul, zero_add, zero_div] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun t pos => ?_)
  have : of (cube ![ζ, ζ']) = of (seg ζ) + of (seg ζ') := by simp [cube, Chow.of_add]
  simp only [vol, Chow.of_add p.toric ((isPolytope_cube _).nsmul t).toric, Chow.of_nsmul (isPolytope_cube _).toric, this, expand, map_add, map_nsmul]
  simp only [nsmul_eq_mul, Nat.factorial_succ]; push_cast; field_simp; ring

theorem sum_seg_pow {ι : Type} (e : ι → E) (s : Finset ι) : (∑ j ∈ s, of (seg (e j))) ^ (#s + 1) = 0 := by
  induction s using cons_induction with
  | empty => simp
  | cons j s _ i =>
    rw [sum_cons, card_cons]
    exact (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (Chow.of_posPart_sq (e j)) i (by omega)

theorem exists_pos (dim : d = m + 2) {e : Fin d → E} {i j} (ne : i ≠ j) (pos : 0 < vol Y (cube e)) :
    ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < Y.num (of (seg (e i)) * (of (seg (e j)) * of Q ^ m)) := by
  subst dim
  have q : IsPolytope (∑ l ∈ {i, j}ᶜ, seg (e l)) := by fun_prop
  refine ⟨_, q, sum_nonneg fun _ _ => seg_nonneg _, ?_⟩
  have nil := sum_seg_pow e {i, j}ᶜ
  rw [← Chow.of_sum (by simp), card_compl, card_pair ne, Fintype.card_fin, Nat.add_sub_cancel] at nil
  rw [vol, cube, ← sum_compl_add_sum {i, j}, Chow.of_add q.toric (by fun_prop), sum_pair ne, Chow.of_add (isToric_seg _) (isToric_seg _),
    ← one_nsmul (of (seg _) + _), expand, pow_succ _ (m + 1), nil] at pos
  simp only [zero_mul, smul_zero, zero_add, one_pow, one_nsmul, map_nsmul] at pos
  rwa [nsmul_eq_mul, div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (by positivity)] at pos

end FormsAsCovers.Blur.Volume
