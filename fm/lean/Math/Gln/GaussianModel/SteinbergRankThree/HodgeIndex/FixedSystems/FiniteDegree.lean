import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.Defs

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls

variable {Ω : Lin} [Tensor Ω] {X Y : Sys Ω} {N A N' C : Ω.Sub Unit} {w σ : ℝ}

theorem covers_pow_of_share [Complete Ω] {k : SubField Ω} (r : k.Rich) (x : X.Over k ⊤) (y : Y.Over k ⊤) (s0 : 0 ≤ σ) (s1 : σ ≤ 1)
    (h : ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ, 0 ≤ Λ → σ * (Y * M).hull k Λ + (1 - σ) * M.hull k Λ ≤ (X * M).hull k Λ) (j i : ℕ) :
    Sys.Covers k (2 ^ i * (1 - σ / 2) ^ j) (X ^ j) (Y ^ i) := by
  have p : 0 ≤ 1 - σ / 2 := by linarith
  induction j generalizing i with
  | zero =>
    exact fun M m Λ l => (((y.pow i).mul m).hull_le l).trans
      (le_add_of_nonneg_of_le (Sys.hull_nonneg l) (le_mul_of_one_le_left l (by simpa using one_le_pow₀ (one_le_two (α := ℝ)))))
  | succ j ih =>
    obtain _ | i := i
    · simpa using (Sys.covers_mul r (y.pow 0) (x.pow (j + 1))).mono (pow_nonneg p (j + 1))
    intro M m Λ l
    have a := ih i _ (y.mul m) Λ l
    have b := ih (i + 1) M m Λ l
    have c := h _ ((x.pow j).mul m) Λ l
    rw [← mul_assoc, ← pow_succ] at a
    rw [mul_left_comm Y, ← mul_assoc X, ← pow_succ'] at c
    linear_combination mul_le_mul_of_nonneg_left a s0 + mul_le_mul_of_nonneg_left b (sub_nonneg.2 s1) + c

namespace Polarised.Finite
variable {V : Polarised Ω}

theorem of_width (h : V.Width X w) : V.Finite X := by
  refine ⟨V.width_over h, fun _ e => ⟨w, .of_forall fun n => ⟨X ^ n, ?_, (Sys.Covers.refl _ _).mono e.le⟩⟩⟩
  induction n with
  | zero => simpa using V.width_one
  | succ n ih => simpa [pow_succ, mul_add] using V.width_mul ih h

theorem one : V.Finite 1 := of_width V.width_one

theorem mul (x : V.Finite X) (y : V.Finite Y) : V.Finite (X * Y) := ⟨x.over.mul y.over, fun ε e => by
  obtain ⟨C, c⟩ := x.covered _ (half_pos e)
  obtain ⟨D, d⟩ := y.covered _ (half_pos e)
  refine ⟨C + D, ?_⟩
  filter_upwards [c, d] with n ⟨G, g, c⟩ ⟨H, h, d⟩
  exact ⟨G * H, add_mul C D n ▸ V.width_mul g h, by simpa [mul_pow] using c.mul d (V.width_over h) (x.over.pow n)⟩⟩

theorem pow (x : V.Finite X) (m : ℕ) : V.Finite (X ^ m) := by
  induction m with
  | zero => exact one
  | succ m h => exact pow_succ X m ▸ h.mul x

theorem prod {α : Type*} {s : Finset α} {X : α → Sys Ω} (x : ∀ a ∈ s, V.Finite (X a)) : V.Finite (∏ a ∈ s, X a) :=
  s.prod_induction _ _ (fun _ _ => mul) one x

theorem of_covers (x : V.Finite X) (y : Y.Over V.const V.field) (c : Sys.Covers V.const 0 X Y) : V.Finite Y :=
  ⟨y, fun ε e => (x.covered ε e).imp fun _ h => h.mono fun n ⟨G, g, d⟩ => ⟨G, g, by simpa using d.trans (c.pow x.over y n)⟩⟩

variable [Complete Ω]

theorem _root_.SteinbergRankThree.Hodge.Polarised.one_covers (x : X.Over V.const V.const) : Sys.Covers V.const 0 1 X := fun M m Λ l => by
  simp [mul_comm X, Sys.hull_mul_const V.polarised_const_rich m.source x l]

theorem const (x : X.Over V.const V.const) : V.Finite X := one.of_covers (x.mono le_rfl V.le) (one_covers x)

theorem of_share {Z : Sys Ω} (x : V.Finite X) (y : Y.Over V.const V.field) (z : V.const Z.source) (e : Y.rank + Z.rank = X.rank)
    (h : ∀ M Λ, 0 ≤ Λ → (Y * M).raw V.const Λ + (Z * M).raw V.const Λ ≤ (X * M).raw V.const Λ) : V.Finite Y := by
  have p := x.over.pos
  have s0 := div_pos y.pos p
  have s1 : Y.rank / X.rank ≤ 1 := (div_le_one p).2 (by linarith [Z.rank_nonneg])
  have c := covers_pow_of_share V.polarised_const_rich x.over.top y.top s0.le s1 fun M m Λ l => by
    have := (add_le_add le_rfl (mul_comm M Z ▸ Sys.unnormalizedHull_le_mul V.polarised_const_rich m.source z l)).trans (h M Λ l)
    rw [(y.top.mul m).raw_eq_rank_mul_hull, (x.over.top.mul m).raw_eq_rank_mul_hull, m.raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_mul, eq_sub_of_add_eq' e] at this
    exact le_of_mul_le_mul_left (this.trans_eq' (by field_simp)) (mul_pos p m.pos)
  generalize Y.rank / X.rank = σ at *
  obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one (half_pos one_pos) (show 1 - σ / 2 < 1 by linarith)
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2 * (1 - σ / 2) ^ j) (mul_nonneg two_pos.le (pow_nonneg (by linarith) _)) (by linarith)
  refine ⟨y, fun ε e => ?_⟩
  obtain ⟨C, h⟩ := (x.pow j).covered _ (half_pos e)
  refine ⟨C, ?_⟩
  filter_upwards [h, t.eventually_le_const (half_pos e)] with n ⟨G, g, h⟩ t
  rw [← pow_mul] at h; rw [mul_pow, ← pow_mul] at t
  exact ⟨G, g, (h.trans (c _ n)).mono (by linarith)⟩

theorem sub (x : V.Finite (sys N A)) (c : V.const C) (l : C ≤ N) (p : 0 < exc C A) : V.Finite (sys C A) :=
  have o := Sys.over_sys.1 x.over
  x.of_share (Z := sys N (A ⊔ C)) (Sys.over_sys.2 ⟨c, o.2.1, p⟩) (by simpa using o.1) (by simp [exc_sup_eq_sub_of_le l]) fun M _ z => Sys.mul_add_quot c z l A M

theorem quot (x : V.Finite (sys N A)) (c : V.const C) (l : C ≤ N) (p : 0 < exc N (A ⊔ C)) : V.Finite (sys N (A ⊔ C)) :=
  have o := Sys.over_sys.1 x.over
  x.of_share (Z := sys C A) (Sys.over_sys.2 ⟨o.1, Class.sup _ o.2.1 (V.le c), p⟩) (by simpa) (by simp [exc_sup_eq_sub_of_le l])
    fun M _ z => (add_comm ..).trans_le (Sys.mul_add_quot c z l A M)

theorem of_isSub (x : V.Finite X) (s : Y.IsSub V.const X) (p : 0 < Y.rank) : V.Finite Y := by
  obtain ⟨C, N, A, c, l, rfl, rfl⟩ := s
  exact x.sub c l (by simpa using p)

theorem piece (x : V.Finite (sys N A)) (n : V.const N') (c : V.const C) (l : N' ≤ N) (l' : C ≤ N) (p : 0 < exc N' (A ⊔ C)) :
    V.Finite (sys N' (A ⊔ C)) := (x.quot c l' (p.trans_le (by gcongr))).sub n l p

theorem mix {α : Type} [Fintype α] {p : α → ℝ} {Y : α → Sys Ω} (h : X.IsMix V.const p Y) (y : ∀ a, V.Finite (Y a)) : V.Finite X := by
  classical
  have o (a) := (y a).over
  have x := h.over V.le o
  refine (prod (s := .univ) fun a _ => y a).of_covers x fun M m Λ l => ?_
  rw [h.hull_mul V.polarised_const_rich o m l, ← one_mul (_ + _), ← h.sum_eq x.pos, Finset.sum_mul]
  refine Finset.sum_le_sum fun a i => mul_le_mul_of_nonneg_left ?_ (h.nonneg x.pos a)
  rw [← Finset.mul_prod_erase _ _ i]
  exact Sys.covers_mul V.polarised_const_rich (o a) (.prod fun a _ => o a) M m Λ l

end Polarised.Finite
end SteinbergRankThree.Hodge
