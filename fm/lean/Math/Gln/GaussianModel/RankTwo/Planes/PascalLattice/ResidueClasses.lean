import Gln.GaussianModel.RankTwo.Planes.PascalLattice.MixedLattice
import Gln.GaussianModel.RankTwo.Planes.PascalLattice.Mahler

noncomputable section
namespace RankTwoForms.Planes.Pascal.Classes
open Finset Filter fwdDiff Polynomial
open GaussianFoundations.Motives (Qbar)
variable {K : Subfield Qbar} {S W a x y : ℝ} {p : RayPrime} {k n : ℕ} {f g : Pt → Qbar} {u v : ℤ_[p.1] → ZMod (p.1 ^ k)}

def unif (p : RayPrime) : ℤ_[p.1] := p.split.toPadicInt p.gen

theorem unif_dvd {t : ℤ_[p.1]} : unif p ^ n ∣ t ↔ t.toZModPow n = 0 := by
  have e : ‖unif p ^ n‖ = p.1 ^ (-n : ℤ) := by simp [show ‖unif p‖ = _ from p.norm_gen]
  have q : 0 < ‖unif p ^ n‖ := e ▸ zpow_pos (mod_cast p.2.pos) _
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← e]
  generalize unif p ^ n = z at q
  exact ⟨fun ⟨c, e⟩ => by grw [e, norm_mul, c.norm_le_one, mul_one], fun l => ⟨⟨t / z, (norm_div ..).trans_le ((div_le_one q).2 l)⟩,
    Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.1 (show 0 < ‖z.1‖ from q))).symm⟩⟩

@[simp] theorem unif_ne_zero : unif p ≠ 0 := norm_ne_zero_iff.1 (by simp [show ‖unif p‖ = _ from p.norm_gen, p.2.ne_zero])

theorem exists_nat (n : ℕ) (t : ℤ_[p.1]) : ∃ j : ℕ, unif p ^ n ∣ t - j :=
  (ZMod.natCast_zmod_surjective (t.toZModPow n)).imp fun _ e => by simp [unif_dvd, e]

def chooseMod (p : RayPrime) (k : ℕ) (a : ℤ_[p.1]) (i : ℕ) : ZMod (p.1 ^ k) := (Ring.choose a i).toZModPow k

def Periodic (u : ℤ_[p.1] → ZMod (p.1 ^ k)) : Prop := ∀ᶠ M : ℕ in atTop, ∀ a b, unif p ^ M ∣ a - b → u a = u b

theorem periodic_choose (p : RayPrime) (k i) : Periodic (p := p) (chooseMod p k · i) := by
  have P : (1 : ℝ) < p.1 := mod_cast p.2.one_lt
  obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (PadicInt.continuous_choose (p := p.1) i))
    (p.1 ^ (-k : ℤ)) (by positivity)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt P).inv_tendsto_atTop.eventually_lt_const d] with M l a b h
  rw [chooseMod, chooseMod, ← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact (H (by obtain ⟨c, e⟩ := h; grw [dist_eq_norm, e, norm_mul, c.norm_le_one]; simpa [show ‖unif p‖ = _ from p.norm_gen] using l)).le

theorem Periodic.newton (h : Periodic u) (d : Δ_[1] ^[n] u = 0) : ∃ c : ℕ → ZMod (p.1 ^ k), ∀ t, u t = ∑ l ∈ range n, chooseMod p k t l * c l := by
  obtain ⟨M, A, B⟩ := (h.and ((range n).eventually_all.2 fun l _ => periodic_choose p k l)).exists
  refine ⟨fun l => Δ_[1] ^[l] (fun t : ℤ => u t) 0, fun t => ?_⟩
  obtain ⟨j, J⟩ := exists_nat M t
  rw [A _ _ J, ← Int.cast_natCast, Pascal.newton (n := n) (f := fun t => u t) (funext fun t => by simpa [fwdDiff_iter_eq_sum_shift] using congrFun d t)]
  exact sum_congr rfl fun l m => by simp only [B l m _ _ J]; simp [chooseMod, Ring.choose_natCast]

theorem Periodic.step (h : Periodic u) {e : ℕ} {q} (c : unif p ^ e ∣ q) (d : ((X + 1) ^ p.1 ^ e - 1) ^ n ∈ Mahler.ann u) : Δ_[q] ^[n] u = 0 := by
  obtain ⟨M, A, l⟩ := (h.and (eventually_ge_atTop e)).exists
  obtain ⟨j, J⟩ := exists_nat M q
  obtain ⟨i, I⟩ : p.1 ^ e ∣ j := by simpa [unif_dvd, ZMod.natCast_eq_zero_iff] using c.sub ((pow_dvd_pow _ l).trans J)
  rw [← (Mahler.mem_ann (q := j)).1 (Ideal.mem_of_dvd _ (pow_dvd_pow_of_dvd (I ▸ pow_one_sub_dvd_pow_mul_sub_one ..) n) d)]
  ext t; simp only [fwdDiff_iter_eq_sum_shift]; congr! 2 with i
  exact A _ _ (by simpa [mul_sub] using J.mul_left i)

theorem diff_choose (p : RayPrime) (k i q) : Δ_[q] ^[i + 1] (chooseMod p k · i) = 0 := by
  refine (periodic_choose p k i).step (e := 0) (by simp) (Mahler.mem_ann.2 ?_)
  induction i with
  | zero => ext; simp [chooseMod]
  | succ i ih => rw [← ih, Function.iterate_succ_apply]; congr 1; ext t; simp [fwdDiff, chooseMod, Ring.choose_succ_succ]

def Degree (x : ℝ) (u : ℤ_[p.1] → ZMod (p.1 ^ k)) : Prop := Periodic u ∧ ∃ n : ℕ, (∀ l < n, (l : ℝ) ≤ x) ∧ Δ_[1] ^[n] u = 0

theorem degree_restrict (p : RayPrime) (k e i : ℕ) (b : ℤ_[p.1]) :
    Degree (p := p) (i / p.1 ^ e + if e = 0 then 0 else k) fun t => chooseMod p k (b + unif p ^ e * t) i := by
  have H {n} (h : Δ_[unif p ^ e] ^[n] (chooseMod p k · i) = 0) : Δ_[1] ^[n] (fun t => chooseMod p k (b + unif p ^ e * t) i) = 0 :=
    funext fun t => by simpa [fwdDiff_iter_eq_sum_shift, mul_add, add_mul, add_assoc, mul_comm] using congrFun h (b + unif p ^ e * t)
  refine ⟨(periodic_choose p k i).mono fun _ h _ _ d => h _ _ (by simpa [mul_sub] using d.mul_left (unif p ^ e)), ?_⟩
  split_ifs with z
  · exact ⟨i + 1, by simp [z], H (diff_choose ..)⟩
  refine ⟨i / p.1 ^ e + k, fun l L => (Nat.cast_le.2 L.le).trans (by simpa using Nat.cast_div_le (α := ℝ) (m := i) (n := p.1 ^ e)), ?_⟩
  have A := Ideal.pow_mem_of_pow_mem _ ((Mahler.mem_ann (q := 1)).2 (diff_choose p k i _)) (Nat.lt_mul_div_succ i (pow_pos p.2.pos e))
  rw [pow_one, add_sub_cancel_right, pow_mul] at A
  exact H ((periodic_choose p k i).step dvd_rfl (Mahler.step (Mahler.frobenius p.2 e) A (by omega)))

def spread (e : ℕ) (b : ℤ_[p.1]) (u : ℤ_[p.1] → ZMod (p.1 ^ k)) : ℤ_[p.1] → ZMod (p.1 ^ k) := Function.extend (b + unif p ^ e * ·) u 0

theorem spread_apply (e b t) : spread e b u (b + unif p ^ e * t) = u t := Function.Injective.extend_apply (fun _ _ => by simp) ..
theorem spread_eq_zero {e b t} (h : ¬unif p ^ e ∣ t - b) : spread e b u t = 0 := Function.extend_apply' _ _ _ fun ⟨_, e⟩ => h (by simp [← e])

theorem spread_cases (u : ℤ_[p.1] → ZMod (p.1 ^ k)) (e b t) :
    (∃ s, ∀ z, spread e b u (t + unif p ^ e * z) = u (s + z)) ∨ ∀ z, spread e b u (t + unif p ^ e * z) = 0 :=
  (em (unif p ^ e ∣ t - b)).imp (fun ⟨s, h⟩ => ⟨s, fun z => by rw [← spread_apply (u := u) e b, mul_add, ← h]; ring_nf⟩)
    fun h z => spread_eq_zero (by rwa [add_sub_right_comm, dvd_add_left (dvd_mul_right ..)])

theorem degree_glue (p : RayPrime) (k e i : ℕ) (b : ℤ_[p.1]) :
    Degree (p := p) (p.1 ^ e * (i + if e = 0 then 0 else k)) (spread e b (chooseMod p k · i)) := by
  have C := spread_cases (p := p) (chooseMod p k · i) e b
  constructor
  · filter_upwards [(tendsto_sub_atTop_nat e).eventually (periodic_choose p k i), eventually_ge_atTop e] with M H l a t ⟨z, E⟩
    rw [← pow_mul_pow_sub _ l, mul_assoc, sub_eq_iff_eq_add'] at E
    conv_rhs => rw [← add_zero t, ← mul_zero (unif p ^ e)]
    obtain ⟨s, h⟩ | h := C t <;> rw [E, h, h]
    exact H _ _ (by simp)
  have A : Δ_[((p.1 ^ e : ℕ) : ℤ_[p.1])] ^[i + 1] (spread (p := p) e b (chooseMod p k · i)) = 0 := by
    obtain ⟨q, Q⟩ := (unif_dvd (p := p)).2 ((map_natCast ..).trans (ZMod.natCast_self (p.1 ^ e)))
    ext t; simp only [Q, fwdDiff_iter_eq_sum_shift, ← mul_smul_comm _ (unif p ^ e)]
    obtain ⟨s, h⟩ | h := C t <;> simp only [h]
    exacts [(fwdDiff_iter_eq_sum_shift ..).symm.trans (congrFun (diff_choose p k i q) s), by simp]
  split_ifs with z
  · exact ⟨i + 1, by simp [z], by simpa [z] using A⟩
  refine ⟨p.1 ^ e * (i + k), fun l L => (Nat.cast_le.2 L.le).trans (by simp), ?_⟩
  rw [← Nat.cast_one, ← Mahler.mem_ann, pow_one, add_sub_cancel_right, pow_mul]
  exact Mahler.step (dvd_sub_comm.1 (Mahler.frobenius p.2 e)) (Mahler.mem_ann.2 A) (by omega)

def Cong (p : RayPrime) (k : ℕ) (x y : Qbar) : Prop := ∀ π, p.asIdeal ^ k ≤ .span {π} → IsIntegral ℤ ((x - y) / intEmb π)

namespace Cong

theorem trans {x y z} (a : Cong p k x y) (b : Cong p k y z) : Cong p k x z := fun π l => by simpa [← add_div] using (a π l).add (b π l)

theorem sum {ι : Type} {s : Finset ι} {c x y : ι → Qbar} (m : ∀ i ∈ s, c i ∈ subfieldIntegers₃ K) (h : ∀ i ∈ s, Cong p k (x i) (y i)) :
    Cong p k (∑ i ∈ s, c i * x i) (∑ i ∈ s, c i * y i) := fun π l => by
  simpa [← sum_sub_distrib, ← mul_sub, sum_div, mul_div_assoc] using IsIntegral.sum _ fun i k => (mem_subfieldIntegers.1 (m i k)).2.mul (h i k π l)

theorem int (a b : FldInt) (h : p.split.residuePow k a = p.split.residuePow k b) : Cong p k (intEmb a) (intEmb b) := fun π l => by
  obtain ⟨z, e⟩ := Ideal.mem_span_singleton.1 (l (show a - b ∈ p.ideal.asIdeal ^ k from p.ideal_split ▸ p.split.mem_ideal_pow.2 ((map_sub _ a b).trans (sub_eq_zero.2 h))))
  rw [← map_sub, e]; by_cases n : intEmb π = 0 <;> simp [n, isIntegral_zero, integral_map intEmb z]

end Cong

def Weight (K : Subfield Qbar) (p : RayPrime) (k : ℕ) (S W : ℝ) (f : Pt → Qbar) : Prop := ∃ g, IsInt K 0 S W g ∧ ∀ t, Cong p k (f t) (g t)

theorem Weight.congr (h : Weight K p k S W f) (c : ∀ t, Cong p k (g t) (f t)) : Weight K p k S W g := h.imp fun _ h => ⟨h.1, fun t => (c t).trans (h.2 t)⟩

theorem Weight.sum {ι : Type} {s : Finset ι} {c : ι → Qbar} {f : ι → Pt → Qbar} (m : ∀ i ∈ s, c i ∈ subfieldIntegers₃ K)
    (h : ∀ i ∈ s, Weight K p k S W (f i)) : Weight K p k S W fun t => ∑ i ∈ s, c i * f i t := by
  choose! g a b using h
  exact ⟨∑ i ∈ s, c i • g i, .sum fun i h => (a i h).smul (m i h), fun t => by simpa using Cong.sum m fun i h => b i h t⟩

theorem expand (p : RayPrime) (k) (s : 0 < S) (w : 0 < W) (h : IsInt K 0 S W f) : ∃ c : ℕ × ℕ → Qbar, (∀ m ∈ triangle S W, c m ∈ subfieldIntegers₃ K) ∧
    ∀ t, Cong p k (f t) (∑ m ∈ triangle S W, c m * (binomMod p.split k m t).val) := by
  obtain ⟨c, C, E⟩ := exists_sum_binom s w _ h.1 fun _ _ => h.2 _
  obtain ⟨d, b, -, o, B⟩ := exists_approx {p.split} k (triangle S W)
  refine ⟨c, C, fun t => .trans ?_ (.sum (x := fun m => intEmb (b m t)) C fun m M => map_natCast intEmb _ ▸ .int _ _ (by simp [(B m M).2.1]))⟩
  intro π l; convert IsIntegral.mul (Cong.int (p := p) (k := k) 1 d (by simp [o]) π l) (mem_subfieldIntegers.1 (h.2 t)).2 using 1
  rw [sum_congr rfl fun m M => by rw [(B m M).1, mul_left_comm], ← mul_sum, ← E]; simp; ring

theorem binomMod_eq (m t) : binomMod p.split k m t = chooseMod p k (p.split.toPadicInt (t 0)) m.1 * chooseMod p k (p.split.toPadicInt (t 1)) m.2 := rfl

theorem padic_bubble (b t : FldInt) : p.split.toPadicInt (b + p.gen ^ n * t) = p.split.toPadicInt b + unif p ^ n * p.split.toPadicInt t := by simp [unif]

theorem Degree.mul (h : Degree x u) (h' : Degree y v) (F : fldRange ≤ K) (s : 0 < S) (w : 0 < W) (q : 0 < a)
    (l : x / S + y / W ≤ a) : Weight K p k (a * S) (a * W) fun t => (u (p.split.toPadicInt (t 0)) * v (p.split.toPadicInt (t 1))).val := by
  obtain ⟨⟨P, n, A, d⟩, P', n', A', d'⟩ := And.intro h h'
  obtain ⟨⟨c, C⟩, c', C'⟩ := And.intro (P.newton d) (P'.newton d')
  obtain ⟨_, b, -, -, B⟩ := exists_approx {p.split} k (range n ×ˢ range n')
  refine ⟨∑ m ∈ range n ×ˢ range n', ((c m.1 * c' m.2).val : Qbar) • fun t => intEmb (b m t),
    .sum fun m M => .smul ((B m M).2.2 _ _ _ F (by positivity) (by positivity) ?_) (natCast_mem ..), fun t => ?_⟩
  · simp only [mem_product, mem_range] at M
    refine (mem_triangle_mul s w q).2 (le_trans ?_ l); gcongr; exacts [A _ M.1, A' _ M.2]
  convert Cong.int (p := p) (k := k) (u (p.split.toPadicInt (t 0)) * v (p.split.toPadicInt (t 1))).val (∑ m ∈ range n ×ˢ range n', (c m.1 * c' m.2).val * b m t) ?_ using 1
  iterate 2 simp [-ZMod.natCast_val]
  rw [map_natCast, ZMod.natCast_zmod_val, C, C', sum_mul_sum, ← sum_product', map_sum]
  exact sum_congr rfl fun m M => by rw [map_mul, map_natCast, ZMod.natCast_zmod_val, (B m M).2.1 _ (by simp) k le_rfl, binomMod_eq]; ring

variable (e : Fin 2 → ℕ) (F : fldRange ≤ K) (s : 0 < S) (w : 0 < W) (l : 1 + (if e 0 = 0 then 0 else k / S) + (if e 1 = 0 then 0 else k / W) ≤ a)
include F s w l

theorem restrict (b : Pt) (h : IsInt K 0 (p.1 ^ e 0 * S) (p.1 ^ e 1 * W) f) :
    Weight K p k (a * S) (a * W) fun t => f fun j => b j + p.gen ^ e j * t j := by
  have := p.2.pos
  obtain ⟨c, C, E⟩ := expand p k (by positivity) (by positivity) h
  refine Weight.congr ?_ fun t => E fun j => b j + p.gen ^ e j * t j
  refine Weight.sum C fun m M => ?_
  have := (degree_restrict p k (e 0) m.1 (p.split.toPadicInt (b 0))).mul (degree_restrict p k (e 1) m.2 (p.split.toPadicInt (b 1))) F s w (l.trans_lt' (by positivity))
  simp only [binomMod_eq, padic_bubble (p := p)] at this ⊢
  refine this ?_
  rw [mem_triangle (by positivity) (by positivity)] at M
  simp only [add_div, div_div, ite_div, zero_div, Nat.cast_ite, Nat.cast_zero]; linarith

theorem glue {ι : Type} [Finite ι] {b : ι → Pt} {g : ι → Pt → Qbar} (d : ∀ i i', (∀ j, b i j - b i' j ∈ p.asIdeal ^ e j) → i = i')
    (h : ∀ i, IsInt K 0 S W (g i)) : ∃ f, IsInt K 0 (a * (p.1 ^ e 0 * S)) (a * (p.1 ^ e 1 * W)) f ∧
      ∀ i (t : Pt), Cong p k (g i t) (f fun j => b i j + p.gen ^ e j * t j) := by
  have := p.2.pos; have := Fintype.ofFinite ι
  choose c C E using fun i => expand p k s w (h i)
  obtain ⟨f, I, H⟩ := Weight.sum (s := univ) (c := fun _ => 1) (fun _ _ => one_mem _) fun i _ => Weight.sum (C i) fun m M =>
    (degree_glue p k (e 0) m.1 (p.split.toPadicInt (b i 0))).mul (S := p.1 ^ e 0 * S) (W := p.1 ^ e 1 * W) (degree_glue p k (e 1) m.2 (p.split.toPadicInt (b i 1))) F
      (by positivity) (by positivity) (l.trans_lt' (by positivity)) <| by
    rw [mem_triangle s w] at M
    rw [mul_div_mul_left _ _ (by positivity), mul_div_mul_left _ _ (by positivity)]
    simp only [add_div, ite_div, zero_div, Nat.cast_ite, Nat.cast_zero]; linarith
  refine ⟨f, I, fun i t => (E i t).trans ?_⟩
  convert H fun j => b i j + p.gen ^ e j * t j using 1
  beta_reduce; rw [Fintype.sum_eq_single i fun i' n => ?_]
  · simp only [padic_bubble (p := p), spread_apply, binomMod_eq, one_mul]
  obtain ⟨j, n⟩ := not_forall.1 (mt (d i i') n.symm)
  have (u : _ → ZMod (p.1 ^ k)) : spread (e j) (p.split.toPadicInt (b i' j)) u (p.split.toPadicInt (b i j + p.gen ^ e j * t j)) = 0 := by
    refine spread_eq_zero fun d => n (show _ ∈ p.ideal.asIdeal ^ _ from p.ideal_split ▸ p.split.mem_ideal_pow.2 (unif_dvd.1 ?_))
    rwa [padic_bubble, add_sub_right_comm, dvd_add_left (dvd_mul_right ..), ← map_sub] at d
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp only [this]; simp

end RankTwoForms.Planes.Pascal.Classes
