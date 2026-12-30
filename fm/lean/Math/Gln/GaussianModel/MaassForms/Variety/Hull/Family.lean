import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture
import Gln.GaussianModel.MaassForms.Variety.SlowSequences

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Hulls

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y X' Y' Z K : ∀ n, Sys (Ω n)} {N A A' C : ∀ n, (Ω n).Sub Unit} {κ κ' : I → ℝ} {Λ Λ' t c σ : ℝ} {α : Type*}

theorem Over.hull_mem (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : ∀ᶠ n in 𝓕.𝒰, (X n).hull (𝓕.const n) (Λ * κ n) / κ n ∈ Set.Icc 0 Λ :=
  Eventually.mono x fun n x => have z := mul_nonneg l (p n).le; ⟨div_nonneg (Sys.hull_nonneg z) (p n).le, (div_le_iff₀ (p n)).2 (x.hull_le z)⟩

theorem tendsto_hullIn (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) :
    Tendsto (fun n => (X n).hull (𝓕.const n) (Λ * κ n) / κ n) 𝓕.𝒰 (𝓝 (𝓕.hullIn X κ Λ)) := 𝓕.tendsto_lim (x.hull_mem p l)

theorem hullIn_nonneg (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : 0 ≤ 𝓕.hullIn X κ Λ := (𝓕.lim_mem (x.hull_mem p l)).1
theorem hullIn_le (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : 𝓕.hullIn X κ Λ ≤ Λ := (𝓕.lim_mem (x.hull_mem p l)).2
@[simp] theorem hullIn_zero : 𝓕.hullIn X κ 0 = 0 := by simp [hullIn]
@[simp] theorem hullIn_scale (k) : (𝓕.scale k).hullIn X κ Λ = 𝓕.hullIn X κ Λ := rfl

theorem hullIn_congr (x : ∀ᶠ n in 𝓕.𝒰, X n = Y n) (e : ∀ᶠ n in 𝓕.𝒰, κ n = κ' n) : 𝓕.hullIn X κ Λ = 𝓕.hullIn Y κ' Λ :=
  𝓕.lim_congr (by filter_upwards [x, e] with n x e; rw [x, e])

theorem hullIn_mono (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (h : Λ ≤ Λ') : 𝓕.hullIn X κ Λ ≤ 𝓕.hullIn X κ Λ' :=
  le_of_tendsto_of_tendsto' (tendsto_hullIn x p l) (tendsto_hullIn x p (l.trans h)) fun n => by have := p n; gcongr

theorem hullIn_le_add (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (h : Λ ≤ Λ') : 𝓕.hullIn X κ Λ' ≤ 𝓕.hullIn X κ Λ + (Λ' - Λ) :=
  le_of_tendsto_of_tendsto (tendsto_hullIn x p (l.trans h)) ((tendsto_hullIn x p l).add_const _) <| Eventually.mono x fun n x => by
    have := p n
    dsimp only
    rw [div_add' _ _ _ this.ne', sub_mul]
    exact div_le_div_of_nonneg_right (x.hull_le_add (by positivity) (by gcongr)) this.le

theorem abs_hullIn_sub_le (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (l' : 0 ≤ Λ') : |𝓕.hullIn X κ Λ - 𝓕.hullIn X κ Λ'| ≤ |Λ - Λ'| := by
  wlog h : Λ' ≤ Λ generalizing Λ Λ'
  · rw [abs_sub_comm, abs_sub_comm Λ]; exact this l' l (le_of_not_ge h)
  exact abs_le_abs_of_nonneg (sub_nonneg.2 (hullIn_mono x p l' h)) (by linarith [hullIn_le_add x p l' h])

theorem continuousOn_hullIn (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) : ContinuousOn (𝓕.hullIn X κ) (Set.Ici 0) :=
  (LipschitzOnWith.mk_one fun _ l _ l' => abs_hullIn_sub_le x p l l').continuousOn

theorem hullIn_of_le (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (full : c ≤ 𝓕.hullIn X κ c) (l : 0 ≤ Λ) (h : Λ ≤ c) : 𝓕.hullIn X κ Λ = Λ :=
  (hullIn_le x p l).antisymm (by linarith [hullIn_le_add x p l h])

theorem sum_mul_hullIn_le {s : Finset α} {w L : α → ℝ} (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (w0 : ∀ a ∈ s, 0 ≤ w a) (l : ∀ a ∈ s, 0 ≤ L a)
    (w1 : ∑ a ∈ s, w a ≤ 1) (h : ∑ a ∈ s, w a * L a ≤ Λ) : ∑ a ∈ s, w a * 𝓕.hullIn X κ (L a) ≤ 𝓕.hullIn X κ Λ := by
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun a m => (tendsto_hullIn x p (l a m)).const_mul _)
    (tendsto_hullIn x p ((Finset.sum_nonneg fun a m => mul_nonneg (w0 a m) (l a m)).trans h)) fun n => ?_
  simp only [← mul_div_assoc, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (Sys.sum_mul_hull_le w0 (fun a m => mul_nonneg (l a m) (p n).le) w1 ?_) (p n).le
  simpa only [← mul_assoc, ← Finset.sum_mul] using mul_le_mul_of_nonneg_right h (p n).le

theorem concaveOn_hullIn (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) : ConcaveOn ℝ (Set.Ici 0) (𝓕.hullIn X κ) :=
  ⟨convex_Ici 0, fun u i v j a b r s e => by
    simpa using sum_mul_hullIn_le (s := .univ) (w := ![a, b]) (L := ![u, v]) x p (by simp [r, s]) (by simpa using ⟨i, j⟩) (by simp [e]) le_rfl⟩

theorem mul_hullIn_le (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (t0 : 0 ≤ t) (t1 : t ≤ 1) : t * 𝓕.hullIn X κ Λ ≤ 𝓕.hullIn X κ (t * Λ) := by
  simpa using sum_mul_hullIn_le (s := {()}) x p (fun _ _ => t0) (fun _ _ => l) (by simpa) le_rfl

theorem hullIn_mul_le (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (t1 : 1 ≤ t) : 𝓕.hullIn X κ (t * Λ) ≤ t * 𝓕.hullIn X κ Λ := by
  have z : 0 < t := by linarith
  rw [← inv_mul_le_iff₀ z]
  exact (mul_hullIn_le x p (by positivity) (by positivity) (inv_le_one_of_one_le₀ t1)).trans (by rw [inv_mul_cancel_left₀ z.ne'])

theorem tendsto_hullIn_of_tendsto {L : I → ℝ} (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (z : ∀ᶠ n in 𝓕.𝒰, 0 ≤ L n) (h : Tendsto (fun n => L n / κ n) 𝓕.𝒰 (𝓝 Λ)) :
    Tendsto (fun n => (X n).hull (𝓕.const n) (L n) / κ n) 𝓕.𝒰 (𝓝 (𝓕.hullIn X κ Λ)) := by
  have l : 0 ≤ Λ := ge_of_tendsto h (z.mono fun n z => div_nonneg z (p n).le)
  refine (tendsto_hullIn x p l).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.1 h))
  filter_upwards [x, z] with n x z
  have z' := mul_nonneg l (p n).le
  rw [dist_comm, Real.dist_eq, Real.dist_eq, ← sub_div, div_sub' (p n).ne', abs_div, abs_div, mul_comm (κ n)]
  gcongr ?_ / _
  obtain h | h := le_total (L n) (Λ * κ n)
  · rw [abs_sub_comm, abs_sub_comm (L n)]
    exact abs_le_abs_of_nonneg (sub_nonneg.2 (Sys.hull_mono z h)) (by linarith [x.hull_le_add z h])
  · exact abs_le_abs_of_nonneg (sub_nonneg.2 (Sys.hull_mono z' h)) (by linarith [x.hull_le_add z' h])

theorem hullIn_unit_of_tendsto (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (p' : ∀ n, 0 < κ' n) (h : Tendsto (fun n => κ' n / κ n) 𝓕.𝒰 (𝓝 c)) (c0 : 0 < c)
    (l : 0 ≤ Λ) : 𝓕.hullIn X κ' Λ = 𝓕.hullIn X κ (Λ * c) / c :=
  𝓕.lim_eq <| ((tendsto_hullIn_of_tendsto (L := fun n => Λ * κ' n) x p (.of_forall fun n => mul_nonneg l (p' n).le)
    (by simpa only [mul_div_assoc] using h.const_mul Λ)).div h c0.ne').congr fun n => div_div_div_cancel_right₀ (p n).ne' ..

theorem hullIn_unit (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (c0 : 0 < c) (l : 0 ≤ Λ) : 𝓕.hullIn X (fun n => κ n * c) Λ = 𝓕.hullIn X κ (Λ * c) / c :=
  hullIn_unit_of_tendsto x p (fun n => mul_pos (p n) c0) (tendsto_const_nhds.congr fun n => (mul_div_cancel_left₀ _ (p n).ne').symm) c0 l

theorem Covers.hullIn_le (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : 𝓕.hullIn Y κ Λ ≤ 𝓕.hullIn X κ Λ := by
  refine le_of_forall_pos_le_add fun δ d => ?_
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt d Λ
  refine le_of_tendsto_of_tendsto (tendsto_hullIn y p l) ((tendsto_hullIn x p l).add_const _) ((h ε e).mono fun n h => ?_)
  have := p n
  dsimp only
  rw [div_add' _ _ _ this.ne']
  exact div_le_div_of_nonneg_right ((h.hull_le (by positivity)).trans (by nlinarith)) this.le

theorem hullIn_mix [Fintype α] {Y : α → ∀ n, Sys (Ω n)} {w : I → α → ℝ} {q : α → ℝ} (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsMix (𝓕.const n) (w n) (Y · n))
    (y : ∀ a, 𝓕.Over (Y a)) (lim : ∀ a, Tendsto (w · a) 𝓕.𝒰 (𝓝 (q a))) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) :
    𝓕.hullIn X κ Λ = ∑ a, q a * 𝓕.hullIn (Y a) κ Λ := by
  refine 𝓕.lim_eq ((tendsto_finsetSum _ fun a _ => (lim a).mul (tendsto_hullIn (y a) p l)).congr' ?_)
  filter_upwards [h, eventually_all.2 y] with n h y
  simp only [h.hull (𝓕.term n).rich (fun a => (y a).source) (h.over (𝓕.term n).le y).pos (mul_nonneg l (p n).le), Finset.sum_div, mul_div_assoc]

theorem Over.sub (x : 𝓕.Over X) (s : 0 < σ) (h : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) : 𝓕.Over K := by
  filter_upwards [x, h] with n x h using h.1.over x ((mul_pos s x.pos).trans_le h.2)

theorem hullIn_sub_le (x : 𝓕.Over X) (s : 0 < σ) (h : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) (p : ∀ n, 0 < κ n)
    (l : 0 ≤ Λ) (le : Λ ≤ Λ') : σ * (𝓕.hullIn K κ Λ' - 𝓕.hullIn K κ Λ) ≤ 𝓕.hullIn X κ Λ' - 𝓕.hullIn X κ Λ := by
  have k := x.sub s h
  refine le_of_tendsto_of_tendsto (((tendsto_hullIn k p (l.trans le)).sub (tendsto_hullIn k p l)).const_mul σ)
    ((tendsto_hullIn x p (l.trans le)).sub (tendsto_hullIn x p l)) ?_
  filter_upwards [x, k, h] with n x k h
  have z := mul_nonneg l (p n).le
  have i := mul_le_mul_of_nonneg_right le (p n).le
  have := h.1.unnormalisedHull_sub_le x.source z i
  simp only [x.raw_eq_rank_mul_hull, k.raw_eq_rank_mul_hull] at this
  rw [← sub_div, ← sub_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_of_mul_le_mul_left ?_ x.pos) (p n).le
  linarith [mul_le_mul_of_nonneg_right h.2 (sub_nonneg.2 (Sys.hull_mono (X := K n) (k := 𝓕.const n) z i))]

theorem covers_of_zero (h : ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) 0 (X n) (Y n)) : 𝓕.Covers X Y := fun _ e => h.mono fun _ h => h.mono e.le

theorem Covers.refl (X) : 𝓕.Covers X X := covers_of_zero (.of_forall fun _ => .refl _ _)

theorem Covers.trans (h : 𝓕.Covers X Y) (h' : 𝓕.Covers Y Z) : 𝓕.Covers X Z := fun ε e => by
  filter_upwards [h _ (half_pos e), h' _ (half_pos e)] with n h h' using (h.trans h').mono (by simp)

theorem Covers.mul_right (h : 𝓕.Covers X Y) (z : 𝓕.Over Z) : 𝓕.Covers (X * Z) (Y * Z) := fun ε e => by
  filter_upwards [h ε e, z] with n h z using h.mul_right z

theorem Covers.mul_left (h : 𝓕.Covers X Y) (z : 𝓕.Over Z) : 𝓕.Covers (Z * X) (Z * Y) := by simpa only [mul_comm Z] using h.mul_right z

theorem Covers.mul (h : 𝓕.Covers X Y) (h' : 𝓕.Covers X' Y') (x : 𝓕.Over X') (y : 𝓕.Over Y) : 𝓕.Covers (X * X') (Y * Y') :=
  (h.mul_right x).trans (h'.mul_left y)

theorem Covers.pow (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (m : ℕ) : 𝓕.Covers (X ^ m) (Y ^ m) := by
  induction m with
  | zero => simpa using .refl 1
  | succ m e => simpa only [pow_succ] using e.mul h x (y.pow m)

theorem Covers.slow (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Covers (fun n => X n ^ k n) fun n => Y n ^ k n :=
  slow_forall_pos (fun ε e => slow_of_eventually (p := fun m n => Sys.Covers (𝓕.const n) ε (X n ^ m) (Y n ^ m)) (.of_forall fun m => h.pow x y m ε e))
    fun _ _ _ _ l h => h.mono fun _ h => h.mono l

theorem covers_mul (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Covers (X * Y) X :=
  covers_of_zero (by filter_upwards [x, y] with n using Sys.covers_mul (𝓕.term n).rich)

theorem hullIn_le_mul (x : 𝓕.Over X) (y : 𝓕.Over Y) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : 𝓕.hullIn X κ Λ ≤ 𝓕.hullIn (X * Y) κ Λ :=
  (covers_mul x y).hullIn_le (x.mul y) x p l

theorem incl_of_zero (h : ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) 0 (X n) (Y n)) : 𝓕.Incl X Y := fun _ e => h.mono fun _ h => h.mono e.le

theorem Incl.refl (x : 𝓕.Over X) : 𝓕.Incl X X := incl_of_zero (Eventually.mono x fun _ _ => .refl ..)

theorem Incl.comp (h : 𝓕.Incl X Y) (h' : 𝓕.Incl Y Z) : 𝓕.Incl X Z := fun ε e => by
  filter_upwards [h (ε / 4) (by positivity), h' (min 1 (ε / 4)) (by positivity)] with n h h'
  exact (h.trans h' (by positivity)).mono (by nlinarith [min_le_left 1 (ε / 4), min_le_right 1 (ε / 4)])

set_option linter.unusedVariables false

theorem Incl.trans (h : 𝓕.Incl X Y) (h' : 𝓕.Incl Y Z) (x : 𝓕.Over X) (y : 𝓕.Over Y) (z : 𝓕.Over Z) : 𝓕.Incl X Z := h.comp h'

theorem Incl.mul_right (h : 𝓕.Incl X Y) (z : 𝓕.Over Z) : 𝓕.Incl (X * Z) (Y * Z) := fun ε e => (h ε e).mono fun _ h => h.mul_right _

theorem Incl.mul_left (h : 𝓕.Incl X Y) (z : 𝓕.Over Z) : 𝓕.Incl (Z * X) (Z * Y) := fun ε e => (h ε e).mono fun _ h => h.mul_left _

theorem Incl.mul (h : 𝓕.Incl X Y) (h' : 𝓕.Incl X' Y') : 𝓕.Incl (X * X') (Y * Y') :=
  Incl.comp (Y := Y * X') (fun ε e => (h ε e).mono fun _ h => h.mul_right _) fun ε e => (h' ε e).mono fun _ h => h.mul_left _

theorem Incl.pow (h : 𝓕.Incl X Y) (m : ℕ) : 𝓕.Incl (X ^ m) (Y ^ m) := by
  induction m with
  | zero => simpa using .refl .one
  | succ m e => simpa only [pow_succ] using e.mul h

theorem Incl.covers (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Covers Y X := fun ε e => by
  filter_upwards [h _ (half_pos e), x, y] with n h x y using (h.covers (𝓕.term n).rich x y).mono (by linarith)

theorem Incl.slow (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Incl (fun n => X n ^ k n) fun n => Y n ^ k n :=
  slow_forall_pos (fun ε e => slow_of_eventually (p := fun m n => Sys.Incl (𝓕.const n) ε (X n ^ m) (Y n ^ m)) (.of_forall fun m => h.pow m ε e))
    fun _ _ _ _ l h => h.mono fun _ h => h.mono l

theorem incl_mul (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Incl X (X * Y) :=
  incl_of_zero (Eventually.mono y fun n => Sys.incl_mul (𝓕.term n).rich (𝓕.term n).swaps _)

theorem incl_sys (l : ∀ᶠ n in 𝓕.𝒰, C n ≤ N n) (o : 𝓕.Over fun n => sys (N n) (A n))
    (move : Tendsto (fun n => dist (C n ⊓ A' n) (C n ⊓ A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 0))
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 1)) :
    𝓕.Incl (fun n => sys (C n) (A' n)) fun n => sys (N n) (A n) := fun ε e => by
  filter_upwards [l, o, move.eventually_le_const e, share.eventually_const_le (sub_lt_self 1 e)] with n l o m s
  have p := (Sys.over_sys.1 o).2.2
  exact Sys.incl_sys l ((div_le_iff₀ p).1 m) (by linarith [(le_div_iff₀ p).1 s])

end Maass.Varieties
