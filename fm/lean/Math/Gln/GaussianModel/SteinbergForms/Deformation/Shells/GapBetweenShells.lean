import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Torsion
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.MooreDeterminant

noncomputable section

namespace SteinbergForms.Deform.Shell

open SteinbergRankThree.Half Filter Topology IsUltrametricDist
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal

theorem index_bijective {n : ℕ} (p : 0 < n) : Function.Bijective fun a : Fin n × ℤ => a.1 + n * a.2 := by
  have := NeZero.of_pos p
  convert ((Equiv.prodComm _ _).trans (Int.divModEquiv n).symm).bijective using 1; ext; simp; ring

theorem exists_index {n : ℕ} (p : 0 < n) (i : ℤ) : ∃ (j : Fin n) (t : ℤ), j + n * t = i := Prod.exists.1 ((index_bijective p).2 i)

variable [SteinbergRankThree.Datum] {n d : ℕ} {top b : ℤ → ℝ} {μ ζ : ℤ → Cl} {w : ℤ → ℤ → Cl} {k ν : ℤ} {v y : ℝ}

structure Sorted (n : ℕ) (b : ℤ → ℝ) (ζ : ℤ → Cl) : Prop extends Rising n 1 b where
  shift (i t : ℤ) : ζ (i + n * t) = ℓ ^ t * ζ i
  nnnorm (i) : ‖ζ i‖₊ = lev (b i)
  indep (a : ℤ) (r) : (∀ j : Fin r, b (a + j) = b a) → Independent fun j : Fin r => ζ (a + j) / ζ a

theorem Sorted.add_mul (h : Sorted n b ζ) (i t : ℤ) : b (i + n * t) = t + b i := by
  rw [← lev_inj, ← h.nnnorm, h.shift, nnnorm_mul, nnnorm_ell_zpow, h.nnnorm, lev_add]

theorem Rising.mean_le_two (h : Rising n 1 b) (k) : mean b k ≤ b k + 2 := h.mean_le_add (fun k => by linarith [(h.step k).2]) k

theorem Expansion.periods (E : Expansion n d top μ w) (ν k t : ℤ) : w (ν + d * t) (k + n * t) = w ν k := by
  simpa [mul_comm] using Function.Periodic.zsmul (f := fun a : ℤ × ℤ => w a.1 a.2) (c := ((d : ℤ), (n : ℤ))) (fun a => E.period a.1 a.2) t (ν, k)

theorem Expansion.lt_of_two (E : Expansion n 1 top μ w) (l : 2 ≤ n) (h : ∀ i ∈ ({k, k + 1} : Set ℤ), ν + ℓ ^ i * v < top i ∧ ‖μ i‖₊ < lev (ν + ℓ ^ i * v)) :
    ‖w ν 0‖₊ < lev v := by
  by_contra! c
  obtain ⟨y, e⟩ := exists_lev (lev_pos.trans_le c).ne'
  rw [e, lev_le] at c
  have p := lev_lt_one.1 (e ▸ E.lt_one ν 0)
  have q : 1 < (ℓ : ℝ) ^ (n : ℤ) := one_lt_zpow₀ one_lt (by omega)
  have x (i) : ‖w i 0‖₊ = lev ((ℓ ^ (n : ℤ)) ^ (ν - i) * y) := by
    rw [← E.periods i 0 (ν - i), ← zpow_mul, zero_add, (E.roots _).eq_iff]; simpa
  generalize hQ : (ℓ : ℝ) ^ (n : ℤ) = Q at q x
  have o := one_pos.trans q
  have tie (k) (m : ν + ℓ ^ k * v < top k ∧ ‖μ k‖₊ < lev (ν + ℓ ^ k * v)) : ∃ t : ℤ, Q ^ t = ℓ ^ k * (Q ^ ν * y * (Q - 1)) := by
    obtain ⟨t, a, b⟩ := exists_mem_Ico_zpow (x := ℓ ^ k * (Q ^ ν * y * (Q - 1))) (by have := pos; have := sub_pos.2 q; positivity) q
    refine ⟨t, a.eq_of_not_lt fun a => ?_⟩
    let g (i : ℤ) : ℝ := i + ℓ ^ k * (Q ^ (ν - i) * y)
    have s (i) : g (i + 1) - g i = 1 - ℓ ^ k * (Q ^ ν * y * (Q - 1)) / Q ^ (i + 1) := by
      simp only [g, zpow_sub₀ o.ne', zpow_add_one₀ o.ne']; push_cast; field_simp; ring
    have min (i) (n : i ≠ t) : g t < g i := by
      obtain n | n := n.lt_or_gt
      · refine gt_of_steps n fun j z => sub_neg.1 ?_
        rw [s, sub_neg, one_lt_div (by positivity)]; exact (zpow_le_zpow_right₀ q.le z).trans_lt a
      · refine lt_of_steps n fun j z => sub_pos.1 ?_
        rw [s, sub_pos, div_lt_one (by positivity)]; exact b.trans_le (zpow_le_zpow_right₀ q.le (by omega))
    have z : g t ≤ ν + ℓ ^ k * v := le_trans ((eq_or_ne ν t).elim (fun e => (congrArg g e).ge) fun n => (min ν n).le) (by simp [g]; gcongr)
    exact m.2.not_ge ((lev_le.2 z).trans (E.single (z.trans_lt m.1) ((E.term_eq k).2 (x t)) fun i n => ((E.term_eq k).2 (x i)).trans_lt (lev_lt.2 (min i n))).ge)
  obtain ⟨s, a⟩ := tie k (h _ (by simp))
  obtain ⟨t, b⟩ := tie (k + 1) (h _ (by simp))
  rw [zpow_add_one₀ pos.ne', mul_right_comm, ← a, ← hQ, ← zpow_mul, ← zpow_mul, ← zpow_add_one₀ pos.ne', zpow_right_inj₀ pos one_lt.ne'] at b
  have := Int.le_of_dvd one_pos (⟨t - s, by linarith⟩ : (n : ℤ) ∣ 1); omega

theorem Sorted.jump (h : Sorted n b ζ) (l : 2 ≤ n) {μ : Fin n → ℤ → Cl} (E : ∀ j : Fin n, ∃ w, Expansion n 1 (b · + 3 - b j) (μ j) w)
    (z : ∀ k, ‖∑ j : Fin n, ζ j * μ j k‖₊ < lev (b k + 2)) (lo : ∀ (j : Fin n) k, ‖μ j k‖₊ < lev (mean b (k - 1) - b j)) (j : Fin n) (k) :
    ‖μ j k‖₊ ≤ lev (mean b k - b j) := by
  choose w E using E
  have p := Shell.pos
  obtain ⟨η, e⟩ : ∃ η : ℤ → ℤ → Cl, ∀ (j : Fin n) (t : ℤ), η (j + n * t) = w j t :=
    ⟨_, fun j t => (index_bijective h.n_pos).1.extend_apply (fun a => w a.1 a.2) 0 (j, t)⟩
  have R (i) : IsRoots (η i) := by obtain ⟨j, t, rfl⟩ := exists_index h.n_pos i; exact e j t ▸ (E j).roots t
  have pred (k) : mean b (k - 1) = b k + ℓ ^ k * (polygon b k / ℓ) := by
    have := h.mean_succ (k - 1); rw [sub_add_cancel, mean] at this; field_simp; linarith
  suffices ∀ i, ‖η i 0‖₊ ≤ lev (polygon b i) from (E j).le (by linarith [h.mean_le_two k]) fun t =>
    (((E j).term_le k).2 (e j t ▸ this _)).trans (lev_le.2 (by linarith [h.mean_le_term k (j + n * t), h.add_mul j t]))
  have strict (i) : ‖η i 0‖₊ < lev (polygon b i / ℓ) := by
    obtain ⟨j, t, x⟩ := exists_index h.n_pos i
    have y := x ▸ h.add_mul j t
    rw [(x ▸ e j t : η i = _)]
    refine (E j).lt_of_two l (k := i) fun k m => ?_
    have : t + ℓ ^ k * (polygon b i / ℓ) = mean b (k - 1) - b j := by
      obtain rfl | rfl := m
      · linarith [pred k]
      · rw [add_sub_cancel_right, mean, zpow_add_one₀ p.ne', y]; field_simp; ring
    exact this ▸ ⟨by linarith [h.mean_le_two (k - 1), h.mono (show k - 1 ≤ k by omega)], lo j k⟩
  by_contra c
  obtain ⟨θ, ⟨x, y⟩, le, i, eq⟩ := exists_tight h.n_pos (a := fun i => ‖η i i‖₊) (lo := fun i => mean b (i - 1) - b i) (hi := fun i => mean b i - b i) 0
    (fun i => by
      obtain ⟨j, t, rfl⟩ := exists_index h.n_pos i
      rw [e, ← (E j).period, ← e]; simp [mul_add, add_assoc])
    (by simp [add_sub_right_comm _ (n : ℤ), h.mean_period, h.period]) (by simp [h.mean_period, h.period])
    (by simpa only [pred, add_sub_cancel_left, (R _).lt_iff]) (by simpa only [mean, add_sub_cancel_left, (R _).le_iff])
  obtain ⟨t, t₁, t₂, s⟩ : ∃ t < (1 : ℝ), 1 < ℓ * t ∧ ∀ k, (1 - θ) * (mean b (k - 1) - b k) + θ * (mean b k - b k) = ℓ ^ k * (t * polygon b k) :=
    ⟨(1 - θ) / ℓ + θ, by linarith [div_lt_self (sub_pos.2 y) one_lt], by field_simp; nlinarith [two_le], fun k => by rw [pred, mean]; ring⟩
  simp only [s, (R _).le_iff, (R _).eq_iff] at le eq
  obtain ⟨a, r, I⟩ := h.exists_class i
  have mem (j : Fin r) : b (a + j) = b i := (I _).2 (by omega)
  obtain ⟨o, ho⟩ : ∃ o : Fin r, a + o = i := have := (I i).1 rfl; ⟨⟨(i - a).toNat, by omega⟩, by simp; omega⟩
  have ba : b a = b i := (I _).2 (by have := o.2; omega)
  have N (k) := ((R i).eq_iff k).2 eq
  have term (j k) : ‖ζ j * η j k‖₊ ≤ lev (b j + ℓ ^ k * (t * polygon b j)) := by
    rw [nnnorm_mul, h.nnnorm, lev_add]; gcongr; exact ((R j).le_iff k).2 (le j)
  refine ((h.indep a r (ba ▸ mem)).right (c := fun j => η (a + j) a / η i a) (fun j => ?_) (fun u m => ?_) o).ne (by simp [ho, N])
  · rw [nnnorm_div, N, div_le_one lev_pos, (R _).le_iff, ← h.polygon_congr (mem j)]; exact le _
  simp only [div_pow, ← (R _).add, div_mul_div_comm, ← Finset.sum_div]
  have bk : b (a + u) = b i := mem ⟨u, m⟩
  generalize a + u = k at bk
  rw [nnnorm_div, nnnorm_mul, N, h.nnnorm, ← lev_add, div_lt_one lev_pos, ba]
  have two : b i + ℓ ^ k * (t * polygon b i) ≤ b k + 2 := by
    rw [← bk, ← h.polygon_congr bk]; grw [mul_le_of_le_one_left (h.polygon_nonneg k) t₁.le]; exact h.mean_le_two k
  obtain ⟨S, mS⟩ : ∃ S : Fin n → Finset ℤ, ∀ j ν, ν ∈ S j ↔ j + n * ν ∈ Finset.Ico a (a + r) :=
    ⟨fun j => (Finset.Ico a (a + r)).preimage (fun ν : ℤ => j + n * ν) fun _ _ _ _ e => by simpa [h.n_pos.ne'] using e, fun _ _ => Finset.mem_preimage⟩
  have hS (j ν) : ν ∈ S j ↔ b (j + n * ν) = b i := by simp [mS, I]
  have : ∑ j : Fin r, ζ (a + j) * η (a + j) k = ∑ j : Fin n, ζ j * ∑ ν ∈ S j, ℓ ^ ν * w j ν k := by
    trans ∑ j ∈ Finset.Ico a (a + r), ζ j * η j k
    · simp [Int.Ico_eq_finset_map, Finset.sum_range]
    simp only [Finset.mul_sum, Finset.sum_sigma']
    refine (Finset.sum_nbij (fun c : (_ : Fin n) × ℤ => c.1 + n * c.2) (by simp [mS]) (fun c _ d _ e => ?_) (fun c m => ?_) fun c _ => ?_).symm
    · exact (Equiv.sigmaEquivProd _ _).injective ((index_bijective h.n_pos).1 e)
    · obtain ⟨j, t, rfl⟩ := exists_index h.n_pos c; exact ⟨⟨j, t⟩, by simpa [mS] using m, rfl⟩
    · simp only [h.shift, e]; ring
  rw [this]; refine (lt_congr ?_).1 ((z k).trans_le (lev_le.2 two))
  rw [← Finset.sum_sub_distrib]; refine sum_lt lev_pos fun j _ => ?_
  have f (ν : ℤ) : lev (b j) * ‖ℓ ^ ν * w j ν k‖₊ = ‖ζ (j + n * ν) * η (j + n * ν) k‖₊ := by rw [← h.nnnorm, ← nnnorm_mul, h.shift, e]; ring_nf
  rw [← mul_sub, nnnorm_mul, h.nnnorm, lev_mul_lt]
  refine (E j).lead _ (by linarith) (fun ν m => ?_) fun ν m => ?_ <;> rw [hS] at m
  · rw [← lev_mul_le, f, ← m, ← h.polygon_congr m]; exact term ..
  · rw [← lev_mul_lt, f, ← bk, ← h.polygon_congr bk]; exact (term ..).trans_lt (lev_lt.2 (h.term_lt t₁ t₂ (bk ▸ m)))

end SteinbergForms.Deform.Shell
