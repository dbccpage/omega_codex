import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.FullSystems.Basic

namespace SteinbergRankThree.Descent.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

section
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {W M : Sys Ω} {η t κ : ℝ}

variable (k W M η t) in
def Host : Prop := ∀ ⦃N Y : Sys Ω⦄ ⦃Λ⦄, N.Over k ⊤ → Y.IsSub k (W * N) → 0 ≤ Λ →
  (N * M).hull k Λ ≤ Y.rank / (W * N).rank * (Y * M).hull k Λ + η * Λ + t * (((W * N).size - Y.size) / (W * N).rank)

theorem host [Complete Ω] (r : k.Rich) (w : W.Over k ⊤) (m : M.Over k ⊤) (e : 0 < η) (t0 : 0 < t) (u : 0 < κ) (full : (1 - η) * κ ≤ W.hull k κ)
    (few : (W * M).hull k (t * κ) ≤ η * (t * κ)) : Host k W M (3 * η) t := fun N Y Λ n y l => by
  have w0 := w.pos; have m0 := m.pos
  obtain ⟨J, j, eq, -⟩ := Sys.exists_minimiser (w.mul m).source (mul_pos t0 u).le
  obtain ⟨X, _, x, -, tame, -, corank⟩ := Petridis.exists_tame r w m j (t * M.rank) (t * M.rank)
  rw [(w.mul m).raw_eq_rank_mul_hull, Sys.rank_mul] at eq
  have h := eq.ge.trans (mul_le_mul_of_nonneg_left few (by positivity))
  have small : J.rank / (W.rank * M.rank) ≤ η :=
    (div_le_iff₀ (by positivity)).2 (le_of_mul_le_mul_left (by linarith [j.size_le]) (mul_pos t0 u))
  have near : W.size - X.size ≤ η * κ * W.rank :=
    le_of_mul_le_mul_left (by linarith [mul_nonneg (mul_pos t0 u).le J.rank_nonneg]) (mul_pos t0 m0)
  have large : (1 - 2 * η) * W.rank ≤ X.rank :=
    le_of_mul_le_mul_left (by linear_combination x.cost_raw_le_size_sub_add_mul_rank u.le - w.raw_eq_rank_mul_hull κ + W.rank * full + near) u
  rw [show J.rank = J.rank / (W.rank * M.rank) * W.rank * M.rank by field_simp] at tame
  linear_combination tame.hull_le r x w m t0.le (by positivity) large n y l + Λ * small

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y Z V : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {η Λ : ℝ}

theorem eventually_hull_lt (x : 𝓕.Rational X) (e : 0 < η) : ∀ᶠ Λ in atTop, 𝓕.hull X Λ < η * Λ := by
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (𝓕.volume (𝓕.cls X) / η ^ 2)] with Λ l big
  rw [div_lt_iff₀ (by positivity)] at big
  have h : 𝓕.hull X Λ ^ 2 ≤ 𝓕.volume (𝓕.cls X) * Λ := by simpa using hull_pow_le x l.le
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith [mul_lt_mul_of_pos_right big l])

theorem eventually_exists_host_of_rational (x : 𝓕.Rational X) (e : 0 < η) : ∀ᶠ W : 𝓕.Pad in 𝓕.late .univ, ∃ t > 0, ∀ᶠ n in 𝓕.𝒰, Host (𝓕.const n) (W.sys n) (X n) (3 * η) t := by
  obtain ⟨L, h, l⟩ := ((eventually_hull_lt x e).and (eventually_gt_atTop 0)).exists
  filter_upwards [(RankTwoForms.Change.tendsto_hullIn_hull x.over l.le).eventually_lt_const h] with W h
  have v : 0 < ∏ i, W.width i := Finset.prod_pos fun i _ => W.width_pos i
  have full := W.isPad.full
  generalize ∏ i, W.width i = w at v full
  refine ⟨L / w, by positivity, ?_⟩
  filter_upwards [W.over, x.over, Stable.eventually_hull_le (W.over.mul x.over) W.κ_pos l.le h,
    Stable.eventually_le_hull (c := (1 - η) * w) W.over W.κ_pos v.le (by linarith [mul_pos e v])] with n o m few many
  refine host (𝓕.term n).rich o.top m.top e (by positivity) (mul_pos v (W.κ_pos n)) (by linarith) ?_
  rwa [← mul_assoc (L / w), div_mul_cancel₀ _ v.ne', ← mul_assoc]

open Lin.Sub RankTwoForms.Descent.Full in
theorem even (h : Full 𝓕 X) : 𝓕.Even X (𝓕.deg X) := by
  have x := h.rational
  obtain ⟨b, y⟩ := exists_upperLe x h.le_fibre
  refine ⟨x.over, fun i ε e => ?_⟩
  have p := deg_nonneg (𝓕 := 𝓕) X i
  have a0 := p.lt_of_ne' (Finset.prod_ne_zero_iff.1 (h.pos.trans_le (Full.vol_le_of_deg x fun _ => le_rfl)).ne' i (Finset.mem_univ i))
  obtain ⟨N, A, rfl⟩ := Norms.exists_reps X
  obtain ⟨B, best⟩ := x.exists_isBest i
  have up := best.tails true p
  have low := best.tails false (half_pos e).le
  rw [sideTail_true, (upper_nonpos y a0 le_rfl (h.le_fibre i)).antisymm (x.upper_nonneg i p)] at up
  rw [sideTail_false, (lower_nonpos y a0 le_rfl (h.le_fibre i) (half_pos e)).antisymm (x.lower_nonneg i (half_pos e).le)] at low
  let a := 𝓕.deg (fun n => sys (N n) (A n)) i
  filter_upwards [x.over, best.subq, ((low.div_const (ε / 2)).add best.near).eventually_le_const (u := ε) (by simpa),
    (((((up.const_mul 2).add ((best.mass x.over).const_mul a)).sub best.ht).add (low.const_mul 3)).add
      ((low.div_const (ε / 2)).const_mul a)).eventually_le_const (u := ε) (by simpa [a])] with n o q near mean
  obtain ⟨k, f, r⟩ := Sys.over_sys.1 o
  have u := 𝓕.unit_pos n
  simp only [Norms.tailHt, Bool.cond_true, Bool.cond_false, div_mul_eq_mul_div, a] at near mean
  refine (Height.even_sys _ k f).2 (isEven_of_tails q (Height.neutral _ k) (by positivity) (by positivity) ?_ ?_) <;>
    rw [((𝓕.term n).height i).emb.exc_apply_apply ((𝓕.term n).le k) f]
  · exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_right near r.le)
  · exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mean u.le) r.le)

theorem exists_bound (x : 𝓕.Bounded X) : ∃ B > 0, ∀ Λ, 0 ≤ Λ → 𝓕.hull X Λ ≤ 𝓕.hull X B := by
  obtain ⟨B, h, b⟩ := ((x.hullOver_eq .univ).and (eventually_gt_atTop 0)).exists
  exact ⟨B, b, fun Λ l => by rw [← hullOver_univ x.over l, ← hullOver_univ x.over b.le, h]; exact x.hullOver_le l⟩

theorem inverse_mul_box (h : Inverse 𝓕 X Y Z) (v : 𝓕.Box V a) : Inverse 𝓕 (X * V) Y (Z * V) where
  left := h.left.mul v.even.rational
  right := h.right
  box := h.box.mul_box v
  sub := by filter_upwards [h.sub, v.even.over] with n s o; rw [Pi.mul_apply, mul_right_comm]; exact s.mul_right o.source
  share := h.share.congr' (v.even.over.mono fun n o => by have := o.pos; simp only [Pi.mul_apply, Sys.rank_mul]; field_simp)
  le α n := by
    simp only [cls_mul h.left v.even.rational, cls_mul h.box.rational v.even.rational, map_add]
    linarith [h.le n, map_add (𝓕.dot α) (𝓕.cls X) (𝓕.cls Y)]

theorem tendsto_hull_mul {α : Type*} {f : Filter α} {V : α → ∀ n, Sys (Ω n)} {a : α → Fin 2 → ℝ} (x : 𝓕.Over X) (v : ∀ j, 𝓕.Box (V j) (a j))
    (t : ∀ i, Tendsto (a · i) f (𝓝 0)) (l : 0 ≤ Λ) : Tendsto (fun j => 𝓕.hull (V j * X) Λ) f (𝓝 (𝓕.hull X Λ)) := by
  rw [← hullOver_univ x l]
  exact (tendsto_hullOver_mul x (.of_forall fun j => (v j).even.rational) (fun i _ => by simpa only [(v _).even.deg_eq] using t i) l).congr
    fun j => by rw [mul_comm, hullOver_univ ((v j).even.over.mul x) l]

end SteinbergRankThree.Descent.Twist
