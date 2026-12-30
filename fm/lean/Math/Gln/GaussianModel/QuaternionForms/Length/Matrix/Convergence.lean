import Gln.GaussianModel.QuaternionForms.Length.Matrix.Law.Additivity

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}
  {l : Filter α} {f f' : α → Matrix ι κ E} {a a' : Matrix ι κ E} {g : α → Matrix κ μ E} {b : Matrix κ μ E}

theorem tendstoM_iff_rks : Mx.TendstoM f l a ↔ ∀ s, Tendsto (fun n => Mx.rks s (f n - a)) l (𝓝 0) :=
  ⟨fun h s => squeeze_zero (by simp) (fun _ => rks_le_sum ..) (by simpa using tendsto_finsetSum .univ fun i _ => tendsto_finsetSum .univ fun j _ => h i j s),
    fun h i j s => squeeze_zero (by simp) (fun n => rks_entry_le s (f n - a) i j) (h s)⟩

theorem tendstoMean_iff_poleAt : Mx.TendstoMean f l a ↔ ∀ s, Tendsto (fun n => Mx.poleAt s (f n - a)) l (𝓝 0) :=
  ⟨fun h s => tendsto_nhds_bot_mono' (by simpa using tendsto_finsetSum .univ fun i _ => tendsto_finsetSum .univ fun j _ => h i j s) fun _ => poleAt_le_sum ..,
    fun h i j s => tendsto_nhds_bot_mono' (h s) fun n => poleAt_entry_le s (f n - a) i j⟩

theorem MatrixLaw.tendstoM_tr (h : Mx.TendstoM f l a) (n : ℕ) [Fits (Fin (n + 1)) ι] [Fits (Fin (n + 1)) κ] : TendstoM (fun i => tr n (f i)) l (tr n a) := fun s => by
  simpa [rks_tr n, tr_sub, Nat.cast_add_one_ne_zero] using (tendstoM_iff_rks.1 h s).div_const (n + 1 : ℝ)

theorem tendstoM_toOp [DecidableEq ι] [Nonempty ι] {f : α → Matrix ι ι E} {a} : TendstoM (fun n => toOp (f n)) l (toOp a) ↔ Mx.TendstoM f l a := by
  simp only [tendstoM_iff_rks, (like_toOp _).rks, _root_.map_sub]
  exact ⟨fun h s => by simpa using (h s).const_mul (card ι : ℝ), fun h s => by simpa using (h s).div_const (card ι : ℝ)⟩

theorem TendstoM.add (h : Mx.TendstoM f l a) (k : Mx.TendstoM f' l a') : Mx.TendstoM (fun n => f n + f' n) l (a + a') := fun i j => (h i j).add (k i j)
theorem TendstoM.sub (h : Mx.TendstoM f l a) (k : Mx.TendstoM f' l a') : Mx.TendstoM (fun n => f n - f' n) l (a - a') := fun i j => (h i j).sub (k i j)
theorem TendstoM.mul (h : Mx.TendstoM f l a) (k : Mx.TendstoM g l b) : Mx.TendstoM (fun n => f n * g n) l (a * b) :=
  fun i j => QuaternionForms.TendstoM.sum fun m _ => (h i m).mul (k m j)

theorem TendstoM.inverse [DecidableEq ι] {f : α → Matrix ι ι E} {a} (h : Mx.TendstoM f l a) (u : IsUnit a) (k : ∀ᶠ n in l, IsUnit (f n)) :
    Mx.TendstoM (fun n => Ring.inverse (f n)) l (Ring.inverse a) := fun i => by
  have : Nonempty ι := ⟨i⟩
  refine tendstoM_toOp.1 ?_ i
  simpa only [toOp_inverse] using (tendstoM_toOp.2 h).inverse (by simpa) (by simpa)

theorem TendstoM.rks (h : Mx.TendstoM f l a) (s : ℝ) : Tendsto (fun n => Mx.rks s (f n)) l (𝓝 (Mx.rks s a)) := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simpa [rks_tr n] using ((tendstoM_tr h n).rks s).const_mul (n + 1 : ℝ)

theorem TendstoM.lenTo (h : Mx.TendstoM f l a) (s : ℝ) : Tendsto (fun n => Mx.lenTo s (f n)) l (𝓝 (Mx.lenTo s a)) := by
  obtain p | p := le_total s 0
  · simp [lenTo_of_nonpos p, tendsto_const_nhds]
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (fun _ => abs_lenTo_sub_le p ..) (by simpa using (tendstoM_iff_rks.1 h s).const_mul s))

theorem TendstoM.rk_le [l.NeBot] (h : Mx.TendstoM f l a) (k : ∀ᶠ n in l, rk (f n) ≤ r) : rk a ≤ r :=
  le_of_tendsto' (tendsto_rks_atTop a) fun s => le_of_tendsto (h.rks s) (k.mono fun _ => (rks_le_rk ..).trans)

theorem TendstoM.len_le (h : Mx.TendstoM f l a) : Mx.len a ≤ liminf (fun n => Mx.len (f n)) l := by
  obtain rfl | _ := l.eq_or_neBot
  · simp
  exact le_of_tendsto' (tendsto_lenTo a) fun s => (ENNReal.tendsto_ofReal (h.lenTo s)).liminf_eq.ge.trans (liminf_le_liminf (.of_forall fun _ => lenTo_le_len ..))

theorem TendstoM.poleAt_le (h : Mx.TendstoM f l a) (s : ℝ) : Mx.poleAt s a ≤ liminf (fun n => Mx.poleAt s (f n)) l := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simp only [poleAt_tr n]
  grw [ENNReal.liminf_const_mul_of_ne_zero_of_ne_top (by simp) (by simp), (tendstoM_tr h n).poleAt_le]

theorem TendstoM.tendstoMean_of_le_v (h : Mx.TendstoM f l a) (k : ∀ᶠ n in l, s ≤ Mx.v (f n)) : Mx.TendstoMean f l a :=
  fun i j => (h i j).tendstoMean_of_le_v (k.mono fun _ k => le_v.1 k i j)

theorem TendstoMean.tendstoM (h : Mx.TendstoMean f l a) : Mx.TendstoM f l a := fun i j => (h i j).tendstoM
theorem TendstoMean.add (h : Mx.TendstoMean f l a) (k : Mx.TendstoMean f' l a') : Mx.TendstoMean (fun n => f n + f' n) l (a + a') :=
  fun i j => (h i j).add (k i j)
theorem TendstoMean.sub (h : Mx.TendstoMean f l a) (k : Mx.TendstoMean f' l a') : Mx.TendstoMean (fun n => f n - f' n) l (a - a') :=
  fun i j => (h i j).sub (k i j)

theorem TendstoMean.mul (h : Mx.TendstoMean f l a) (k : Mx.TendstoMean g l b) (p : Mx.pole a ≠ ∞) (q : Mx.pole b ≠ ∞) :
    Mx.TendstoMean (fun n => f n * g n) l (a * b) := fun i j s => by
  simp only [mul_apply, ← Finset.sum_sub_distrib]
  exact tendsto_nhds_bot_mono' (by simpa using tendsto_finsetSum .univ fun m _ => (h i m).mul (k m j) (poleAt_ne_top.1 p _ _) (poleAt_ne_top.1 q _ _) s)
    fun _ => QuaternionForms.poleAt_sum_le ..

theorem TendstoMean.poleAt (h : Mx.TendstoMean f l a) (s : ℝ) : Tendsto (fun n => Mx.poleAt s (f n)) l (𝓝 (Mx.poleAt s a)) := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simp only [poleAt_tr n]
  refine ENNReal.Tendsto.const_mul (QuaternionForms.TendstoMean.poleAt (fun s => tendsto_nhds_bot_mono' (tendstoMean_iff_poleAt.1 h s) fun i => ?_) s) (by simp)
  simp only [poleAt_tr n, tr_sub]; exact le_mul_of_one_le_left' le_add_self

end QuaternionForms.Mx
