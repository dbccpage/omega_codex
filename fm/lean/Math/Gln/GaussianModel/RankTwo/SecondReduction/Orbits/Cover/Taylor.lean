import Gln.GaussianModel.RankTwo.Planes.Polynomials.AdmissibleRing
import Gln.GaussianModel.RankTwo.Lattices.BaseField

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations Maass Planes Filter Polynomial Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {R : (τ → Qbar) → Prop} [PolyClosed R] {a b : Qbar[X]} {e e' : τ → ℕ}

def series (a : Qbar[X]) (w : ℕ → Qbar[X]) (f : Qbar[X]) : Qbar[X] := (taylor a (f.map C)).sum fun r c => c * w r

theorem isOper_series (h : a ∈ powerRing R) {w : τ → ℕ → Qbar[X]} (k : ∀ r, Short r → IsPoly R fun i => w i (r i)) :
    IsOper R fun i => series a (w i) := by
  refine .of_monomials (fun i => ⟨fun f g => ?_, fun c f => ?_⟩) fun n s => ?_
  · simp only [series, Polynomial.map_add, map_add]; exact sum_add_index _ _ _ (by simp) (by simp [add_mul])
  · simp only [series, Polynomial.map_smul, map_smul]
    rw [sum_smul_index _ _ _ (by simp), smul_eq_C_mul, sum_def, sum_def, Finset.mul_sum]; simp only [mul_assoc]
  refine (IsPoly.sum (f := fun i r => a ^ (n i - r) * (n i).choose r * w i r) s fun r t =>
    ((h (s.mono (.of_forall fun _ => Nat.sub_le ..))).mul (.choose s r)).mul (k r t)).congr (.of_forall fun i => ?_)
  rw [series, sum_over_range' _ (by simp) (n i + 1) (by simp)]
  simp [coeff_X_add_C_pow]

theorem exists_head (h : a ∈ powerRing R) (h' : b ∈ powerRing R) (e : τ → ℕ) : ∃ T U, IsOper R T ∧ IsOper R U ∧
    ∀ i f, f.comp (a + b) = T i f + b ^ e i * U i f ∧ ∀ x n, (X - C x) ^ (n + e i) ∣ f → (a - C x) ^ n ∣ T i f := by
  have ite {p : τ → Prop} [DecidablePred p] {f g} (h : IsPoly R f) (k : IsPoly R g) : IsPoly R fun i => if p i then f i else g i :=
    (τ.𝒰.em p).elim (fun e => h.congr (e.mono fun _ e => by simp [e])) fun e => k.congr (e.mono fun _ e => by simp [e])
  refine ⟨_, _, isOper_series (w := fun i r => if r < e i then b ^ r else 0) h fun r s => ite (h' s) .zero,
    isOper_series (w := fun i r => if r < e i then 0 else b ^ (r - e i)) h fun r s => ite .zero (h' (s.mono (.of_forall fun _ => Nat.sub_le ..))),
    fun i f => ⟨?_, ?_⟩⟩
  · rw [comp, ← eval_map, add_comm, ← taylor_eval, eval_eq_sum]
    simp only [series, sum_def, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with l
    · simp
    · rw [← pow_sub_mul_pow b (not_lt.1 l)]; ring
  · rintro x n ⟨g, rfl⟩
    refine dvd_sum fun r _ => ?_
    dsimp only; split_ifs with l
    · refine Dvd.dvd.mul_right ?_ _
      rw [Polynomial.map_mul, taylor_mul, coeff_mul]
      refine dvd_sum fun p m => Dvd.dvd.mul_right ?_ _
      rw [show taylor a (((X - C x) ^ (n + e i) : Qbar[X]).map C) = (X + C (a - C x)) ^ (n + e i) by simp [add_sub_assoc], coeff_X_add_C_pow]
      exact (pow_dvd_pow _ (by have := mem_antidiagonal.1 m; omega)).mul_right _
    · simp

variable (R) in
def Fermat (q : ℕ) : Prop := ∀ j, Powers R (intEmb j) ∧ Powers R ((intEmb j ^ q - intEmb j) / q)

theorem exists_fermat {q : ℕ} (p : q.Prime) {S : Subring Qbar[X]} {j} (x : X ∈ S) (h : C j ∈ S) (k : C ((j ^ q - j) / q) ∈ S) :
    ∃ g ∈ S, X ^ q - C j = (X - C j) ^ q + C (q : Qbar) * g := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq (R := S) p ⟨_, sub_mem x h⟩ ⟨_, h⟩
  replace e := congrArg Subtype.val e
  have f := congrArg C (mul_div_cancel₀ (j ^ q - j) (Nat.cast_ne_zero.2 p.ne_zero))
  push_cast at e
  simp only [sub_add_cancel, C_mul, C_sub, C_pow, map_natCast] at e f ⊢
  exact ⟨_, add_mem k (mul_mem (mul_mem (sub_mem x h) h) r.2), by linear_combination e - f⟩

theorem exists_compare {q : ℕ} (p : q.Prime) (fer : Fermat R q) {s : Finset FldInt} (d : (s : Set FldInt).Pairwise fun j k => Distinct R (intEmb j) (intEmb k)) (h : Short e) (h' : Short e') :
    ∃ T U, IsOper R T ∧ IsOper R U ∧ ∀ i f, ∏ j ∈ s, (X - C (intEmb j)) ^ (q * e i) ∣ f - T i f - C ((q : Qbar) ^ e' i) * U i f ∧
      ∀ x n, (∀ j ∈ s, (X - C (x + (intEmb j))) ^ (n + (e i + e' i)) ∣ f) → (X - X ^ q - C x) ^ n ∣ T i f := by
  have c (j) : C (intEmb j) ∈ powerRing R := (fer j).1.mem
  have x : X ∈ powerRing R := X_mem_powerRing
  choose T U t u k using fun j => exists_head (add_mem (c j) (sub_mem x (pow_mem x q))) (sub_mem (pow_mem x q) (c j)) fun i => e i + e' i
  choose g m fermat using fun j => exists_fermat p x (c j) (fer j).2.mem
  choose A B _ b add using fun j => exists_add_pow (pow_mem (sub_mem x (c j)) q) (mul_mem (Powers.nat q).mem (m j)) h h'
  have bez : (s : Set FldInt).Pairwise fun j k => Bezout R (fun i => (X - C (intEmb j)) ^ (q * e i)) fun i => (X - C (intEmb k)) ^ (q * e i) :=
    d.mono' fun _ _ d => .pow (fer _).1 (fer _).1 d (h.mul q) (h.mul q)
  obtain ⟨E, poly, idem⟩ := exists_idempotents (fun j _ => IsPoly.pow (sub_mem x (c j)) (h.mul q)) bez
  refine ⟨_, _, .sum fun j n => (IsOper.mul (poly j n)).comp (t j),
    .sum fun j n => (IsOper.mul (poly j n)).comp ((IsOper.mul ((b j).mul (m j h'))).comp (u j)), fun i f => ⟨?_, fun y n z => ?_⟩⟩
  · refine prod_dvd_of_coprime (bez.mono' fun _ _ ⟨_, _, _, _, e⟩ => ⟨_, _, e i⟩) fun j n => ?_
    obtain ⟨w, v⟩ := idem i (fun j => T j i f + C ((q : Qbar) ^ e' i) * (B j i * g j ^ e' i * U j i f)) j n
    have o := (k j i f).1
    rw [show C (intEmb j) + (X - X ^ q) + (X ^ q - C (intEmb j)) = X by ring, comp_X, fermat, ← add] at o
    simp only [mul_add, sum_add_distrib, mul_left_comm _ (C _), ← Finset.mul_sum] at v
    exact ⟨A j i * U j i f - w, by rw [pow_mul, C_pow] at *; linear_combination o - v⟩
  · refine dvd_sum fun j m => Dvd.dvd.mul_left ?_ _
    convert (k j i f).2 _ n (z j m) using 2; rw [C_add]; ring

end RankTwoForms.Integers.Orbits.Cover
