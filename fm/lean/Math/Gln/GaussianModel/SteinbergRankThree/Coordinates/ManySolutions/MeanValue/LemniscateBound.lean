import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.SeparatedPoints
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Main

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Mean
open Polynomial Finset Filter Half Matrix
open Maass (Scale)
open Real (exp)

variable [Datum] {σ : Scale} {α : Type} {ι κ : σ → Type} [∀ i, Fintype (ι i)] {𝕜 : Coef} {a : Cl} {f Q : Cl[X]} {D : ℕ} {ρ A : ℝ} {t : ℕ → Fin D → Cl}

def polys (𝕜 : Coef) : Subring Cl[X] where
  carrier := {f | ∀ n, f.coeff n ∈ 𝕜}
  zero_mem' := by simp
  one_mem' n := by rw [coeff_one]; split_ifs <;> simp
  neg_mem' := by simp
  add_mem' a b n := by simpa using add_mem (a n) (b n)
  mul_mem' a b n := by rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (a _) (b _)

theorem C_mem (h : a ∈ 𝕜) : C a ∈ polys 𝕜 := fun n => by rw [coeff_C]; split_ifs <;> simp [h]
theorem X_mem : X ∈ polys 𝕜 := fun n => by rw [coeff_X]; split_ifs <;> simp
theorem taylor_mem (h : f ∈ polys 𝕜) (m : a ∈ 𝕜) : taylor a f ∈ polys 𝕜 := by
  rw [taylor_apply, comp_eq_sum_left]; exact sum_mem fun n _ => mul_mem (C_mem (h n)) (pow_mem (add_mem X_mem (C_mem m)) _)
theorem eval_mem (h : f ∈ polys 𝕜) (m : a ∈ 𝕜) : f.eval a ∈ 𝕜 := by simpa using taylor_mem h m 0

theorem eventually_polys (f : Cl[X]) : ∀ᶠ 𝕜 in atTop, f ∈ polys 𝕜 :=
  (f.support.eventually_all.2 fun n _ => Coef.eventually_mem (f.coeff n)).mono fun 𝕜 h n => by
    by_cases z : f.coeff n = 0 <;> simp [z, h]

def expand (a : Cl) : Cl[X] →ₐ[Cl] MvPolynomial Unit Cl := (MvPolynomial.uniqueAlgEquiv Cl Unit).symm.toAlgHom.comp (taylorAlgHom a)

theorem coeff_expand (e) : (expand a f).coeff e = (taylor a f).coeff (e ()) := MvPolynomial.coeff_uniqueAlgEquiv_symm ..
@[simp] theorem expand_C (c) : expand a (C c) = .C c := (expand a).commutes c
@[simp] theorem expand_X : expand a X = .X () + .C a := by simp [expand]
theorem eval_expand (ε : Unit → Cl) : (expand a f).eval ε = f.eval (ε () + a) := by
  induction f using root_induction <;> simp [*]

def boxAt (a : Cl) (n : σ → ℕ) (c : σ → Cl) (b : Tests α κ ι Cl[X]) := box n fun m i => (b m i).map fun f => expand a (f * C (c i)⁻¹)

theorem boxAt_mulVec {n c} {b : Tests α κ ι Cl[X]} {m i x} (y : ι i → Cl[X]) (h : ∀ e u, x (e, u) = (taylor a (y u)).coeff (e () : Fin (n i))) (e r) :
    (boxAt a n c b m i *ᵥ x) (e, r) = (taylor a ((b m i *ᵥ y) r)).coeff (e ()) * (c i)⁻¹ := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, map_sum, finsetSum_coeff, sum_mul, h]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_comm _ (y u), taylor_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show range (e () : ℕ).succ = {k ∈ range (n i) | k ≤ (e ()).1} by grind, sum_filter, sum_range, sum_mul]
  refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun k => ?_
  simp only [boxAt, box, of_apply, map_apply, MvPolynomial.coeff_monomial_mul', coeff_expand]
  simp [expo, Finsupp.le_def, Unique.forall_iff]
  split_ifs <;> ring

theorem Points.first (h : Points D Q ρ A t) {n q d : ℕ} {c : ℝ} (p : 0 ≤ c) {f : Fin (q + 1) → Cl[X]} (deg : ∀ j, (f j).natDegree < (d + 1) * (D * n))
    {j} (z : ∀ k < j, f k = 0) (J : ∀ (i : Fin (q + 1 + d)) l, Jet (t i l) ρ n (c * ‖Q.eval (t i l)‖ ^ ((q + 1 + d) * n))
      (∑ k : Fin (q + 1), (X ^ (D * n)) ^ k.1 * (Q ^ n) ^ (q - k) * f k)) :
    Jet 0 ρ (D * n) (c * (A * ‖Q.eval 0‖) ^ n * ‖Q.eval 0‖ ^ (d * n)) (f j) := by
  have := h.one_le
  have H := h.hermite (f := ∑ k : Fin (q + 1), (X ^ (D * n)) ^ (k - j : ℕ) * (Q ^ n) ^ (q - (k - j)) * f k) (n := n) (k := q + 1 + d) p ?_ (fun i l => ?_) (D * n)
  · rw [← ((h.flat_zero.pow n).pow q).jet_mul h.pos]
    convert H.add h.pos (jet_of_dvd (f := -∑ k ∈ univ.erase j, (X ^ (D * n)) ^ (k - j : ℕ) * (Q ^ n) ^ (q - (k - j)) * f k) (by positivity) ?_) using 1
    · simp; ring
    · simp [mul_comm]
    · refine (dvd_sum fun k m => ?_).neg_right
      obtain l | l := (ne_of_mem_erase m).lt_or_gt
      · simp [z k l]
      · rw [C_0, sub_zero, mul_assoc]; exact (dvd_pow_self _ (by omega)).mul_right _
  · have := deg j
    rw [show n * ((q + 1 + d) * D) = q * (D * n) + (d + 1) * (D * n) by ring]
    refine (natDegree_sum_le_of_forall_le _ _ (n := q * (D * n) + ((d + 1) * (D * n) - 1)) fun k _ => ?_).trans_lt (by omega)
    refine natDegree_mul_le_of_le ?_ (Nat.le_sub_one_of_lt (deg k))
    grw [natDegree_mul_le]; simp only [natDegree_pow, natDegree_X, mul_one]
    grw [h.degree.le, mul_comm n, ← add_mul]; gcongr; omega
  · rw [← (((h.far i l).pow (D * n)).pow j).jet_mul h.pos]
    convert ((((h.flat i l).pow n).pow j).jet_mul h.pos).2 (J i l) using 1
    · simp [pow_mul, h.norm_eq]
    simp only [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    obtain o | o := lt_or_ge k j
    · simp [z k o]
    obtain ⟨e, E⟩ := Nat.exists_eq_add_of_le o
    rw [show q - (k - j) = q - k + j by omega]; simp only [E, Nat.add_sub_cancel_left]; ring

theorem Points.norm_coeff_le (h : Points D Q ρ A t) {n q k e d : ℕ} (a : k ≤ q) (b : e ≤ D * n) (c : d < n) (i j) :
    ‖(taylor (t i j) ((X ^ (D * n)) ^ k * (Q ^ n) ^ (q - k) * X ^ e)).coeff d * (Q.eval (t i j) ^ ((q + 1) * n))⁻¹‖ ≤ (ρ ^ (D + 1))⁻¹ ^ n := by
  have p := h.pos
  have l := (flat_X.1 (h.far i j)).le
  have := p.trans_le l
  have J := (((((h.far i j).pow (D * n)).pow k).mul (((h.flat i j).pow n).pow (q - k))).mul ((h.far i j).pow e)).jet p d c
  grw [norm_mul, (le_div_iff₀ (pow_pos p d)).2 J]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le a
  calc _ = ‖t i j‖ ^ e / ‖t i j‖ ^ (D * n) / ρ ^ d := by simp [← h.norm_eq]; field_simp; ring
    _ = 1 / ‖t i j‖ ^ (D * n - e) / ρ ^ d := by rw [pow_sub₀ _ this.ne' b]; field_simp
    _ ≤ 1 / ρ ^ (D * n) / ρ ^ n := by
        gcongr 1 / ?_ / ?_
        · grw [← l]; exact pow_le_pow_of_le_one p.le h.le_one (by omega)
        · exact pow_le_pow_of_le_one p.le h.le_one c.le
    _ = _ := by ring

open GaussianFoundations RankTwoForms in
theorem Points.compare [Finite α] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (Y : α → K.Sub Unit) (M : ℝ) (h : Points D Q ρ A t)
    {b : Tests α κ ι Cl[X]} {n : σ → ℕ} {q d : ℕ} (deg : ∀ m i r u, (b m i r u).natDegree ≤ d * (D * n i))
    (mQ : Q ∈ polys 𝕜) (mt : ∀ (i : Fin (q + 1 + d)) j, t i j ∈ 𝕜)
    (thin : ∀ᶠ i in σ.𝒰, 0 < n i ∧ ((ρ ^ (D + 1))⁻¹ ⊔ A * ‖Q.eval 0‖ / ρ ^ D) ^ n i ≤ exp (σ.N i))
    (o₀ : Over 𝕜 (boxAt 0 (D * n ·) (fun s => Q.eval 0 ^ (d * n s)) b))
    (o : ∀ (i : Fin (q + 1 + d)) j, Over 𝕜 (boxAt (t i j) n (fun s => Q.eval (t i j) ^ (d * n s)) b)) :
    D * ((q + 1) * length Y M (boxAt 0 (D * n ·) (fun s => Q.eval 0 ^ (d * n s)) b)) ≤
      ∑ (i : Fin (q + 1 + d)) (j), (length Y M (boxAt (t i j) n (fun s => Q.eval (t i j) ^ (d * n s)) b) + 2) := by
  classical
  have := sum_length_le Y (M := M) (p := D) (β := Fin (q + 1)) (γ := Fin (q + 1 + d) × Fin D) (↑) (fun _ => o₀) (fun k => o k.1 k.2) ?_ zero_le_one ?_
  · simpa using this
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [thin, o₀.nonempty] with i ⟨p, _⟩ ⟨_, u⟩
    have : Nonempty _ := ⟨u⟩
    simp; field_simp
  have p := h.pos
  have := h.one_le
  filter_upwards [thin] with i ⟨n₀, l⟩
  let E (k : Fin (q + 1)) := (X ^ (D * n i)) ^ k.1 * (Q ^ n i) ^ (q - k)
  refine ⟨.of fun u v => if u.2.2 = v.2.2 then (taylor (t u.1.1 u.1.2) (E v.1 * X ^ (v.2.1 ()).1)).coeff (u.2.1 ()) *
    (Q.eval (t u.1.1 u.1.2) ^ ((q + 1) * n i))⁻¹ else 0, fun u v => ?_, ?_⟩
  · rw [of_apply]; split_ifs; swap
    · simp [Real.exp_nonneg]
    refine ⟨mul_mem (taylor_mem (by apply_rules [mul_mem, pow_mem, X_mem]) (mt ..) _) (inv_mem (pow_mem (eval_mem mQ (mt ..)) _)), ?_⟩
    refine (h.norm_coeff_le v.1.is_le (v.2.1 ()).2.le (u.2.1 ()).2 ..).trans ?_
    grw [one_mul, ← l, ← le_sup_left]
  rintro m j x - z H ⟨e, r⟩
  let y (k u) : Cl[X] := ∑ e : Unit → Fin (D * n i), X ^ (e ()).1 * C (x (k, e, u))
  have J := h.first (f := fun k => (b m i *ᵥ y k) r) (n := n i) (d := d) (j := j) (Real.exp_nonneg (-(M + 1) * σ.N i)) (fun k => ?_)
    (fun k l => by simp [mulVec, dotProduct, y, z (k, _) l]) (fun s s' k l => ?_) _ (e ()).2
  · have := norm_pos_iff.2 h.zero
    rw [boxAt_mulVec (y j)]; swap
    · intro e u
      simp only [taylor_zero, y, finsetSum_coeff, coeff_mul_C, coeff_X_pow]
      rw [Fintype.sum_eq_single e fun k n => by rw [ite_eq_right fun h => n (funext fun _ => Fin.ext h.symm), zero_mul]]; simp
    grw [norm_mul, (le_div_iff₀ (pow_pos p _)).2 J, ← pow_le_pow_of_le_one p.le h.le_one (e ()).2.le]
    calc _ = exp (-(M + 1) * σ.N i) * (A * ‖Q.eval 0‖ / ρ ^ D) ^ n i := by rw [div_pow, ← pow_mul, norm_inv, norm_pow]; field_simp
      _ ≤ exp (-(M + 1) * σ.N i) * exp (σ.N i) := by grw [← l, ← le_sup_right]
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · have := (e ()).pos
    refine (natDegree_sum_le_of_forall_le _ _ fun u _ => natDegree_mul_le_of_le (deg ..)
      (natDegree_sum_le_of_forall_le _ _ (n := D * n i - 1) fun e _ => ?_)).trans_lt (by rw [add_mul]; omega)
    grw [natDegree_mul_C_le, natDegree_X_pow]; omega
  · have := norm_pos_iff.2 ((h.flat s s').ne_zero p)
    grw [← H (s, s') (fun _ => ⟨k, l⟩, r), pow_le_one₀ p.le h.le_one,
      boxAt_mulVec (C (Q.eval (t s s') ^ ((q + 1) * n i))⁻¹ • ∑ k, E k • y k)]
    · simp only [mulVec_smul, mulVec_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, taylor_mul, taylor_C, coeff_C_mul, norm_mul, norm_inv, norm_pow, E]
      apply le_of_eq; field_simp; ring
    · intro e u
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, y, mul_sum, map_sum, finsetSum_coeff, mulVec, dotProduct, Fintype.sum_prod_type,
        of_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]
      refine sum_congr rfl fun k _ => sum_congr rfl fun e' _ => ?_
      simp only [← mul_assoc (E k), taylor_mul, taylor_C, coeff_C_mul, coeff_mul_C]; ring

end SteinbergRankThree.Coordinates.Many.Mean
