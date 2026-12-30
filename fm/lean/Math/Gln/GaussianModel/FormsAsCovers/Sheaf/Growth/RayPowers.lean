import Gln.GaussianModel.AllRanks.Variety.Amalgam
import Gln.GaussianModel.AllRanks.Variety.Rays
import Gln.GaussianModel.AllRanks.Volume.Hull

namespace FormsAsCovers.Sheaf.Growth

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set
open Grand.Volume (tail corank)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {Λ η μ δ θ C : ℝ} {e n : ℕ} {x : F} {V : Set F}

def powers (x : F) (n : ℕ) : Set F := (x ^ ·) '' Iic n

theorem finite_prod (R : Ray K F e μ δ) : R.prod.Finite :=
  (List.prod_induction Set.Finite (fun _ _ => .mul) finite_one (List.forall_mem_map.2 fun k _ => R.finite k)).subset (R.prod_subset (L := R.trivial.toFinset.toList) (by simp))

theorem exists_twist (R : Ray K F e μ δ) (scalar : ∀ g : 𝔖, g • x = x) (q : ℕ) :
    ∃ W : Ray K F 0 1 0, (∀ l, ∀ k < 2 ^ l, W.V (l, k) = powers x (q / 4 ^ l) * R.V (l, k)) ∧ W.prod ⊆ powers x (2 * q) * R.prod := by
  let w (k : ℕ × ℕ) := if k.2 < 2 ^ k.1 then q / 4 ^ k.1 else 0
  let V k := powers x (w k) * R.V k
  have apart (j : ℕ) (s : F) : x ^ j ⫫ s := .of_fixed fun g => by rw [smul_pow', scalar]
  have one k : 1 ∈ V k := ⟨1, ⟨0, by simp⟩, 1, R.one_mem k, by simp⟩
  have supp k (h : w k ≠ 0) : k ∈ Finset.range q ×ˢ Finset.range q := by
    have a := k.1.lt_two_pow_self; have b := Nat.pow_le_pow_left (by omega : 2 ≤ 4) k.1
    simp [w] at h ⊢; omega
  refine ⟨⟨V, one, fun k => ((finite_Iic _).image _).mul (R.finite k), (R.trivial.union ((Finset.finite_toSet _).subset (t := {k | w k ≠ 0}) supp)).subset fun k => ?_,
    fun k k' n => ?_, fun _ => by simpa using one_le_excess (one _) le_rfl⟩, by simp +contextual [V, w], ?_⟩
  · contrapose; simp +contextual [V, powers, show Iic 0 = {0} from Iic_bot, singleton_one]
  · rintro _ ⟨_, ⟨i, -, rfl⟩, a, u, rfl⟩ _ ⟨_, ⟨j, -, rfl⟩, b, v, rfl⟩
    exact mul_apart (apart ..) (mul_apart (apart ..) (R.apart n a u b v).symm).symm
  have prod (L : List (ℕ × ℕ)) : (L.map V).prod ⊆ powers x (L.map w).sum * (L.map R.V).prod := by
    induction L with
    | nil => simp [powers]
    | cons k L ih =>
      rintro _ ⟨_, ⟨_, ⟨i, l, rfl⟩, a, u, rfl⟩, _, m, rfl⟩
      obtain ⟨_, ⟨j, l', rfl⟩, b, v, rfl⟩ := ih m
      exact ⟨_, ⟨i + j, Nat.add_le_add l l', pow_add ..⟩, _, mul_mem_mul u v, (apart ..).commute.mul_mul_mul_comm ..⟩
  refine fun z ⟨L, n, m⟩ => mul_subset_mul (image_mono (Iic_subset_Iic.2 ?_)) (R.subset_prod n) (prod L m)
  rw [← List.sum_toFinset _ n]
  refine (Finset.sum_le_sum_of_ne_zero fun k _ => supp k).trans ?_
  rw [Finset.sum_product]
  refine (Finset.sum_le_sum fun l _ => ?_).trans ((Nat.geom_sum_le le_rfl q q).trans (by omega))
  simp only [w, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  grw [Finset.card_le_card (t := .range (2 ^ l)) (by simp [Finset.subset_iff]), Finset.card_range, show 4 = 2 * 2 from rfl, mul_pow, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_le]

variable [Serves K F]

theorem le_Rk {Y : Submodule Kᵐᵒᵖ F} (f : V.Finite) (p : 0 < Λ) (h : ∀ v ∈ span Kᵐᵒᵖ V, v ∈ Y → ‖v‖ ≤ θ) : .ofReal (Λ * (excess K Λ V ∅ - θ)) ≤ Rk (span Kᵐᵒᵖ V) Y := by
  by_contra! lt
  obtain ⟨t, t0, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
  have := f.fintype
  obtain ⟨c, big, mem⟩ := exists_relations (K := K) (V := ((↑) : V → F)) (Y := Y) (t := t) (by rwa [Subtype.range_coe])
  obtain ⟨z, m, all⟩ := exists_sample K (finite_range fun b => comb K ((↑) : V → F) (c · b))
  replace m : z ∈ span Kᵐᵒᵖ V ⊓ Y := (span_le (p := span Kᵐᵒᵖ V ⊓ Y)).2 (range_subset_iff.2 fun b => ⟨sum_mem fun v _ => Submodule.smul_mem _ _ (subset_span v.2), mem b⟩) m
  have few := Rk_le_of_relations (Y := ideal K z) (c := c) fun b => all _ ⟨b, rfl⟩
  have : excess K Λ V ∅ ≤ t / Λ + ‖z‖ := excess_le (by positivity) (by simpa [mul_div_cancel₀ _ p.ne'] using few.trans (ENNReal.ofReal_le_ofReal (sub_le_comm.1 big.le)))
  linarith [(div_lt_iff₀' p).2 (ENNReal.ofReal_lt_ofReal_iff'.1 b).1, h z m.1 m.2]

theorem le_excess_powers (f : V.Finite) (p : 0 < Λ) (one : 1 ≤ C)
    (lead : ∀ j ≤ n, ∀ v : ℕ → F, (∀ i, v i ∈ span Kᵐᵒᵖ V) → ‖v j‖ ≤ C * ‖∑ i ∈ .range (j + 1), x ^ i * v i‖ + θ) :
    (excess K Λ V ∅ - θ) / C ≤ excess K (Λ * (n + 1)) (powers x n * V) ∅ := le_excess fun y r z few => by
  let S (j : ℕ) := ⨆ i ∈ Finset.range j, (span Kᵐᵒᵖ V).map (lmul K (x ^ i))
  have all j (l : j ≤ n + 1) : j * .ofReal (Λ * (excess K Λ V ∅ - (C * ‖y‖ + θ))) ≤ Rk (S j) (ideal K y) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show S (j + 1) = _ ⊔ S j by simp only [S, Finset.range_add_one, Finset.iSup_insert]; rfl, sup_comm, Rk.sup_left, Rk.map_left, Nat.cast_succ, add_one_mul]
      refine add_le_add (ih (by omega)) (le_Rk f p fun v m k => ?_)
      obtain ⟨w, a, _, ⟨c, rfl⟩, eq : w + y * c = x ^ j * v⟩ := Submodule.mem_sup.1 k
      obtain ⟨w, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum ..).1 a
      choose u mem k using (w · |>.2)
      have := lead j (by omega) (Function.update (-u) j v) ((Function.forall_update_iff _ fun _ v => v ∈ span Kᵐᵒᵖ V).2 ⟨m, fun i _ => neg_mem (mem i)⟩)
      rw [Finset.sum_range_succ, Function.update_self, Finset.sum_congr rfl (g := (-w · |>.1)) fun i m => by simp [(Finset.mem_range.1 m).ne, ← k], ← eq] at this
      exact this.trans (by simp only [NegMemClass.coe_neg, Finset.sum_neg_distrib, neg_add_cancel_left]; grw [rank_mul_le_left])
  have := (all _ le_rfl).trans <| few.trans' <| Rk.mono (iSup₂_le fun i m => (Submodule.map_span_le ..).2 fun v k =>
    subset_span ⟨_, ⟨i, Finset.mem_range_succ_iff.1 m, rfl⟩, v, k, rfl⟩) (by simp)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), mul_left_comm, ← mul_assoc, Nat.cast_succ,
    mul_le_mul_iff_right₀ (by positivity)] at this
  rw [div_le_iff₀ (by positivity)]; nlinarith

theorem tail_union {A B : Finset F} (sep : Volume.Sep A B) (p : 0 < Λ) (z : 0 < η) (h : 2 * η ≤ tail K (Λ / η) A) :
    1 - tail K Λ (A ∪ B) ≤ (1 - η) * (1 - tail K Λ B) := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨y, near⟩ := Volume.exists_tail_lt p (lt_add_of_pos_right (tail K Λ A) (half_pos e))
  obtain ⟨q, ker, norm⟩ := Volume.exists_cokernel y
  obtain ⟨g, fix, apart⟩ := sep.exists_copy {q}
  obtain ⟨B, rfl⟩ := MulAction.surjective g B
  have one := Volume.le_tail_smul (K := K) (q := q) (S := B) p (by simpa only [inv_smul_smul] using apart.copy g⁻¹)
  have two : ‖y‖ + tail K Λ (q • B) - ε / 2 ≤ tail K Λ (A ∪ B) := Volume.le_tail p fun w => by
    obtain ⟨s, i, sup, inf, sum⟩ := Volume.exists_lattice (K := K) y w
    obtain ⟨j, iff, eq⟩ := Volume.exists_exact q s
    obtain ⟨c, dvd⟩ := (iff y).2 ⟨sup.ge (Submodule.mem_sup_left dvd_rfl), (ker y).2 dvd_rfl⟩
    have a := Volume.corank_submodular (K := K) (A := A) (B := A ∪ B) le_sup_right (le_inf le_rfl (Volume.finsetSpan_mono Finset.subset_union_left)) (ideal K y) (ideal K w)
    have b : corank K (q • B) (ideal K (q * s)) ≤ corank K (A ∪ B) (ideal K s) := ENNReal.toReal_mono Volume.Rk_finsetSpan_ne_top <| by
      rw [Volume.finsetSpan_smul, Rk.map_left]; exact Rk.mono (Volume.finsetSpan_mono Finset.subset_union_right) fun _ => mul_dvd_mul_left q
    grw [← sup, ← inf, ← b, ← div_le_div_iff_of_pos_right p, add_div, add_div] at a
    linarith [Volume.tail_le (K := K) p A i, Volume.tail_le (K := K) p (q • B) (q * s), dvd ▸ rank_mul_le_left j c]
  have t (Λ S) : tail K (F := F) Λ S ≤ 1 := Volume.tail_le_one
  have share : η - ε / 2 ≤ ‖y‖ := by
    have := h.trans (Volume.tail_le (div_pos p z) A y)
    rw [← div_mul] at this; nlinarith [t Λ A, h.trans (t ..), norm_nonneg y]
  rw [← Volume.copy_eq fix, ← Finset.smul_finset_union, Volume.tail_copy, Volume.tail_copy]
  rw [norm] at one
  nlinarith [t Λ B, Volume.tail_nonneg (K := K) (Λ := Λ) (S := B)]

omit [Serves K F] in
theorem exists_amplify (e : ℕ) (z : 0 < η) (one : η ≤ 1) (p : 0 < δ) : ∃ A > 0, ∀ {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] (W : Ray K F 0 1 0), ∀ μ > 0,
    (∀ l, ∀ k < 2 ^ l, 2 * η ≤ excess K (μ / 2 ^ (e * l)) (W.V (l, k)) ∅) → ∃ R : Ray K F (2 * e) (max 1 (μ / A)) δ, R.prod ⊆ W.prod := by
  obtain ⟨c, small⟩ := exists_pow_lt_of_lt_one (lt_min p one_half_pos) (sub_lt_self 1 z)
  refine ⟨2 ^ (e * c) / η, by positivity, fun {K F} _ _ _ _ W μ μ0 rich => ?_⟩
  let ι (k : ℕ × ℕ) (j : ℕ) := (2 * k.1 + c, j + 2 ^ (k.1 + c) * k.2)
  obtain ⟨π, back⟩ : ∃ π : ℕ × ℕ → ℕ × ℕ, ∀ {k j}, j < 2 ^ (k.1 + c) → π (ι k j) = k :=
    ⟨fun k => ((k.1 - c) / 2, k.2 / 2 ^ ((k.1 - c) / 2 + c)), fun h => by simp [ι, Nat.add_mul_div_left, Nat.div_eq_of_lt h]⟩
  let U k n := (Finset.range n).biUnion fun j => (W.finite (ι k j)).toFinset
  let V (k : ℕ × ℕ) : Set F := U k (2 ^ (k.1 + c))
  have mem {k n a} : a ∈ U k n ↔ ∃ j < n, a ∈ W.V (ι k j) := by simp [U]
  have unit k : 1 ∈ V k := mem.2 ⟨0, by simp, W.one_mem _⟩
  refine ⟨⟨V, unit, fun _ => Finset.finite_toSet _, (W.trivial.image π).subset fun k n => ?_, fun k k' n a u b v => ?_, fun {l k} lt => ?_⟩, ?_⟩
  · by_contra out
    exact n (eq_singleton_iff_unique_mem.2 ⟨unit k, fun a m => have ⟨j, l, m⟩ := mem.1 m; (by_contra fun n => out ⟨_, n, back l⟩ : W.V (ι k j) = 1).le m⟩)
  · obtain ⟨⟨i, l, u⟩, j, l', v⟩ := And.intro (mem.1 u) (mem.1 v)
    exact W.apart (fun e => n (by rw [← back l, e, back l'])) a u b v
  · obtain h | h := max_choice 1 (μ / (2 ^ (e * c) / η)) <;> rw [h]
    · exact (sub_le_self _ (by positivity)).trans (one_le_excess (unit _) (div_le_self zero_le_one (one_le_pow₀ one_le_two)))
    have pos := sub_nonneg.2 one
    have all n (le : n ≤ 2 ^ (l + c)) : 1 - tail K (μ / (2 ^ (e * c) / η) / 2 ^ (2 * e * l)) (U (l, k) n) ≤ (1 - η) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        grw [pow_succ', ← ih (by omega), show U (l, k) (n + 1) = _ ∪ U (l, k) n by simp only [U, Finset.range_add_one, Finset.biUnion_insert]; rfl]
        refine tail_union (fun a u b v => have ⟨j, lt, v⟩ := (mem (k := (l, k)) (n := n)).1 v
          W.apart (i := ι (l, k) n) (j := ι (l, k) j) (by simp [ι, lt.ne']) a ((Finite.mem_toFinset _).1 u) b v) (by positivity) z
          ((rich (2 * l + c) (n + 2 ^ (l + c) * k) (by rw [two_mul, add_assoc, pow_add _ l (l + c)]; nlinarith)).trans (excess_mono (le_of_eq ?_) (by simp [ι]) le_rfl))
        field_simp; ring
    refine sub_le_comm.1 ((all _ le_rfl).trans ?_)
    calc _ ≤ (1 - η) ^ (c * (l + 1)) := pow_le_pow_of_le_one pos (by linarith) (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self.le)
      _ ≤ δ * (1 / 2) ^ l := by rw [pow_mul, pow_succ']; gcongr <;> exact small.le.trans (by simp)
      _ = _ := by rw [one_div_pow, mul_one_div]
  have prod (L : List (ℕ × ℕ)) : ∀ z ∈ (L.map V).prod, ∃ M : List _, M.map π = L ∧ z ∈ (M.map W.V).prod := by
    induction L with
    | nil => simp
    | cons k L ih =>
      rintro _ ⟨a, u, b, v, rfl⟩
      obtain ⟨⟨j, l, u⟩, M, e, v⟩ := And.intro (mem.1 u) (ih b v)
      exact ⟨ι k j :: M, by simp [back l, e], mul_mem_mul u v⟩
  exact fun z ⟨L, n, m⟩ => have ⟨M, e, m⟩ := prod L z m; ⟨M, .of_map π (e ▸ n), m⟩

end FormsAsCovers.Sheaf.Growth
