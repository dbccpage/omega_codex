import Gln.GaussianModel.RankTwo.Descent.Classes.Values
import Gln.GaussianModel.MaassForms.Variety.Cut.Family
import Gln.GaussianModel.MaassForms.Variety.StableHull.Main

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {k' : SubField Ω'} {V Y R D : Sys Ω} {B : Ω.Sub Unit} {j : ℕ} {η η' ε δ u c Λ : ℝ}

def Slices (k : SubField Ω) (V : Sys Ω) (j : ℕ) (η u : ℝ) (Y : Sys Ω) : Prop :=
  ∃ Q C, k Q ∧ Q ≠ ⊥ ∧ Sys.IsCut k V j η C (Y * sys Q ⊥) ∧ (Y * sys Q ⊥).size - C.size ≤ u * (Y * sys Q ⊥).rank

theorem Slices.mono (h : Slices k V j η u Y) (l : η ≤ η') : Slices k V j η' u Y := let ⟨Q, C, q, z, h, c⟩ := h; ⟨Q, C, q, z, h.mono l, c⟩

theorem fill_top (k : SubField Ω) (B : Ω.Sub Unit) : (sys ⊤ B).fill k = sys ⊤ B := by
  obtain ⟨g, n, a⟩ := Sys.exists_perm ⊤ B
  have := (Classical.epsilon_spec (p := fun Z : Ω.Sub Unit => k Z ∧ IsCompl ⊤ Z) ⟨⊥, Class.bot _, isCompl_top_bot⟩).2.disjoint
  rw [top_disjoint] at this
  simpa [Sys.fill, n, a, this, -sys_perm] using sys_perm g ⊤ B

theorem exists_top_pow (B : Ω.Sub Unit) (m : ℕ) : ∃ A, sys ⊤ B ^ m = sys ⊤ A := by
  obtain ⟨N, A, e⟩ := (sys ⊤ B ^ m).exists_rep
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using (congrArg Sys.size e).ge)
  exact ⟨A, e.symm⟩

theorem Slices.map (h : Slices k (sys ⊤ B) j η u Y) (x : Point Ω Ω') (into : ∀ K : Ω.Sub Unit, k K → k' (x K)) (r : (sysAt x Y).rank = Y.rank) :
    Slices k' (sysAt x (sys ⊤ B)) j η u (sysAt x Y) := by
  obtain ⟨Q, _, q, z, ⟨J, C, N, A, b, ⟨c, le, n, a, K, m, l, i, small⟩, rfl, eq⟩, few⟩ := h
  have e : sysAt x Y * sys (x Q) ⊥ = sys (x N) (x A) := by simpa using congr(sysAt x $eq.symm)
  have s : exc (x N) (x A) = exc N A := by rw [← Sys.rank_sys, ← e, ← Sys.rank_sys, eq]; simp [r]
  refine ⟨x Q, sys (x C) (x A), into _ q, by simpa [← rk_eq_zero] using z, ⟨fun l => x (J l), _, _, _, ?_, ?_, rfl, e.symm⟩, by simpa [e, ← eq, s] using few⟩
  · exact ⟨fun l => by simpa [fill_top] using congr(sysAt x $(b.copy l)), fun l => by simp [b.rk_eq, exc], fun l m h => x.indep (b.indep l m h)⟩
  · refine ⟨into _ c, x.mono le, fun l => x.indep (n l), fun l => x.indep (a l), fun l => x (K l), fun l => into _ (m l), fun m => x.mono (l m),
      fun l m h => x.indep (i l m h), s ▸ (Finset.sum_le_sum fun l _ => ?_).trans small⟩
    rw [← x.map_sup_of_indep (a l)]
    exact x.excess_spec_le ..

theorem slices_of_incl [Complete Ω] (r : k.Rich) (cut : Sys.IsCut k V j η D R) (i : Sys.Incl k ε Y R) (y : k Y.source) (o : R.Over k F) (v : k V.source)
    (c0 : 0 ≤ c) (lt : c < Λ) (few : R.hull k Λ ≤ δ * Λ) (e : 2 * ε < 1) (small : η + j * V.rank * (δ + ε) ≤ η' * (1 - 2 * ε))
    (h : R.hull k Λ - D.rank / R.rank * D.hull k c ≤ u * (1 - 2 * ε)) : Slices k V j η' u Y := by
  obtain ⟨Q, N, A, N', A', q, z, eq, rfl, le, move, gen⟩ := i
  rw [Sys.rank_sys] at move gen
  obtain ⟨n', -, pos⟩ := Sys.over_sys.1 o
  have n : k N := Sys.source_mem_sys.1 (eq ▸ Sys.source_mem_mul y (Sys.source_mem_sys.2 q))
  have l := c0.trans_lt lt
  obtain ⟨K, min⟩ : ∃ K, IsMinimiser k Λ N' A' K := ⟨_, isMinimiser n' l.le A'⟩
  obtain ⟨J, b, off⟩ := exists_knife (Fin j) r v ![N, A, N', A', K]
  replace cut := cut.exists_on b (off 2) (off 3)
  obtain ⟨C, cut, rfl⟩ := cut
  have rel : Maass.IsCut k J (j * (exc K A' * V.rank)) K N' A' := ⟨min.mem, min.le, off 2, off 3, fun _ => K, fun _ => min.mem, fun _ => le_rfl,
    fun _ m _ => off 4 m, by simp [fun l => b.excess_sup_eq_mul_rank (N := K) (A := A') l (off 4 l) (off 3 l)]⟩
  have new := (((cut.sup rel).sub (k.inf n (cut.sup rel).const) inf_le_right).of_le inf_le_left (off 0)).move (B := A) b n (off 1)
  have near (A B : Ω.Sub Unit) : exc (N ⊓ A) B ≤ dist (N ⊓ A) (N ⊓ B) := (Hulls.excess_inf_right_of_le₂ inf_le_left B).ge.trans (excess_le_dist₂ ..)
  have d : exc (N ⊓ A') A ≤ ε * exc N' A' := (near ..).trans (dist_comm (N ⊓ A) _ ▸ move)
  have rank : (1 - 2 * ε) * exc N' A' ≤ exc N A := by
    rw [sup_comm, Hulls.exc_sup_eq_sub_of_le le] at gen
    linarith [Hulls.excess_le_add_inf₂ N A' A, near A A']
  have share : exc K A' ≤ δ * exc N' A' := le_of_mul_le_mul_left (by rw [Sys.hull_sys, div_le_iff₀ pos] at few; linarith [min.mul_share_le]) l
  have scale {a b : ℝ} (p : 0 ≤ a) (h : a ≤ b * (1 - 2 * ε) * exc N' A') : a ≤ b * exc N A := by
    rw [mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left rank (nonneg_of_mul_nonneg_left (p.trans h) (mul_pos (sub_pos.2 e) pos)))
  refine ⟨Q, sys (N ⊓ (C ⊔ K)) A, q, z, eq ▸ (new.mono (scale new.nonneg ?_)).sys b (by simp), ?_⟩
  · have := V.rank_nonneg
    grw [d, share, ← small, Fintype.card_fin]
    linarith
  · rw [← eq, Sys.size_sys, Sys.size_sys, Sys.rank_sys, ← excess_eq_rank_sub_rank_inf₂ N (C ⊔ K)]
    refine scale (exc_nonneg ..) (le_trans (b := exc N' (C ⊔ K)) (by gcongr) ?_)
    rw [div_mul_eq_mul_div, Sys.rank_sys, Cut.excess_mul_hull_eq_rawHull cut.const c0, Sys.hull_sys, Sys.rank_sys, ← sub_div, div_le_iff₀ pos, min.eq] at h
    rw [sup_comm, Hulls.exc_sup_eq_sub_of_le cut.le]
    nlinarith [rawHull_le (N := C) (A := A') c0 min.mem, exc_nonneg K A']

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {V Y R D T : ∀ n, Sys (Ω n)}
  {j : I → ℕ} {κ : I → ℝ} {σ τ η u v c Λ : ℝ}

theorem eventually_slices (cut : 𝓕.IsCut V j σ D R) (t : 𝓕.Timed V j τ) (s : 0 < σ) (i : 𝓕.Incl Y R) (y : 𝓕.Over Y) (p : ∀ n, 0 < κ n) (c0 : 0 ≤ c)
    (few : ∀ᶠ Λ in atTop, 𝓕.hullIn R κ Λ ≤ v) (lt : v - σ * 𝓕.hullIn D κ c < u) (e : 0 < η) :
    ∀ᶠ n in 𝓕.𝒰, Slices (𝓕.const n) (V n) (j n) η (u * κ n) (Y n) := by
  have : ∀ᶠ ε in 𝓝 0, 2 * ε < 1 ∧ ε + τ * (ε + ε) < η * (1 - 2 * ε) ∧ v - σ * 𝓕.hullIn D κ c < u * (1 - 2 * ε) := by
    simp only [eventually_and]
    refine ⟨?_, ?_, ?_⟩ <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [lt, e])
  obtain ⟨ε, e, half, small, lt⟩ := this.exists_gt
  obtain ⟨Λ, few, l, big⟩ := (few.and ((eventually_gt_atTop c).and (eventually_gt_atTop (v / ε)))).exists
  have h := tendsto_hullIn cut.over p (c0.trans l.le)
  filter_upwards [cut.cut ε e, i ε e, y, cut.over, t.over, h.eventually_le_const (few.trans_lt ((div_lt_iff₀' e).1 big)),
    ((t.time.mul_const _).const_add _).eventually_le_const small,
    (h.sub (cut.share.mul (tendsto_hullIn (cut.over_left s) p c0))).eventually_le_const ((sub_le_sub_right few _).trans_lt lt)] with n cut i y r v few small le
  rw [← mul_div_assoc, ← sub_div] at le
  rw [div_le_iff₀ (p n)] at few le
  exact slices_of_incl (𝓕.term n).rich cut i y.source r v.source (mul_nonneg c0 (p n).le) (mul_lt_mul_of_pos_right l (p n)) (by linarith) half small (by linarith)

theorem even_of_const {Q : ∀ n, (Ω n).Sub Unit} (o : 𝓕.Over fun n => sys (Q n) ⊥) : 𝓕.Even (fun n => sys (Q n) ⊥) 0 := by
  have := o.rational (a := 0) fun i Λ => o.tilt_le Λ.cast_nonneg (.of_forall fun n => by
    obtain ⟨g, -, a⟩ := Sys.exists_perm (Q n) ⊥
    simp only [Height.tilt, a, Pi.zero_apply, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg ((tiltHt_le_ht (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n) (by simp)).trans (by simp)) (Sys.rank_nonneg _))
  exact this.1.even_zero fun i => (this.2 i).antisymm (deg_nonneg ..)

theorem exists_cut_of_slices {a} (h : ∀ η > 0, ∀ᶠ n in 𝓕.𝒰, Slices (𝓕.const n) (V n) (j n) η (u * κ n) (T n * Y n)) (t : 𝓕.IsPad T κ a) (y : 𝓕.Over Y) (l : 0 < Λ) :
    ∃ Z σ C, 𝓕.Even Z a ∧ 𝓕.IsCut V j σ C (Y * Z) ∧ 𝓕.hull Y Λ ≤ σ * 𝓕.hull C Λ + u := by
  obtain ⟨η, -, e, h⟩ := exists_slow_pos h
  obtain ⟨Q, h⟩ := skolem.1 h
  have q : 𝓕.Over fun n => sys (Q n) ⊥ := h.mono fun _ ⟨_, q, z, _⟩ => Sys.over_const q z
  obtain ⟨σ, C, cut, few⟩ := ((t.box.even.over.mul y).mul q).exists_isCut (h.mono fun _ h => h.imp fun _ h => h.2.2) e
  have le := ((covers_mul y q).hull_le (y.mul q) y l.le).trans (t.hull_le_sub (K := C) (c := u) (σ := σ) (y.mul q) l.le
    (by simpa only [Pi.mul_apply, mul_assoc] using cut.isSub.and few) (by simpa only [Pi.mul_apply, mul_assoc] using cut.share))
  exact ⟨_, σ, C, add_zero a ▸ t.box.even.mul (even_of_const q), by rwa [← mul_assoc, mul_comm Y], le⟩

end RankTwoForms.Descent
