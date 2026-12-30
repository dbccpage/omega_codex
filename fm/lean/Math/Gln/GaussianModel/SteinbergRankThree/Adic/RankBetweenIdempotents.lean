import Gln.GaussianModel.SteinbergRankThree.Adic.Ordinary

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Half Filter Topology Matrix Module
open Fintype (card)
open Maass.Adic (Bounded share Kills)

attribute [-instance] NumberField.IsCMField.starRing

theorem rank_eq_trace_of_mul_self {F n : Type} [Field F] [Fintype n] {p : Matrix n n F} (h : p * p = p) : p.rank = p.trace := by
  classical
  have : LinearMap.IsProj (LinearMap.range p.mulVecLin) p.toLin' := ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; simp [h]⟩
  rw [← trace_toLin'_eq, this.trace]; rfl

variable {σ : Scale} {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]

theorem share_of_empty {F : Type} [NontriviallyNormedField F] (n : ¬∀ᶠ i in σ.𝒰, Nonempty (κ i)) (P : Adic.Cond F κ) : share P = 0 :=
  (Adic.share_le le_rfl fun Y _ => le_of_tendsto (Adic.tendsto_dim Y) ((σ.𝒰.eventually_not.2 n).mono fun i n => by
    have := not_nonempty_iff.1 n; simp)).antisymm (Adic.share_nonneg P)

variable [Datum] {a b : ∀ i, Matrix (ι i) (κ i) Cl} {r : ℝ}

omit [∀ i, Fintype (ι i)] in
theorem ordRank_of_empty (n : ¬∀ᶠ i in σ.𝒰, Nonempty (κ i)) (a : ∀ i, Matrix (ι i) (κ i) Cl) : ordRank a = 1 := by rw [ordRank, share_of_empty n, sub_zero]

omit [∀ i, Fintype (ι i)] in
theorem ordRank_le_of_null (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) (z : NullMatrix fun i => a i - b i) (h : ∀ s > r, ∀ᶠ i in σ.𝒰, (b i).rank ≤ s * card (κ i)) :
    ordRank a ≤ r := by
  have w : Adic.Within (fun i => LinearMap.ker (b i).mulVecLin) (Kills a) := fun x m k =>
    ((z.mul (b := fun i => replicateCol Unit (x i)) (m.imp fun _ h => h.mono fun _ h u _ => h u)).comp fun _ u => (u, ())).congr <| .of_forall fun i =>
      (sub_mulVec (a i) (b i) (x i)).trans (by simpa using k i)
  refine le_of_forall_gt_imp_ge_of_dense fun s l => sub_le_comm.1 (le_trans (ge_of_tendsto (Adic.tendsto_dim _) ?_) w.dim_le)
  filter_upwards [h s l, n] with i h n
  have : ((b i).rank + finrank Cl (LinearMap.ker (b i).mulVecLin) : ℝ) = card (κ i) := mod_cast (b i).mulVecLin.finrank_range_add_finrank_ker.trans (by simp)
  rw [le_div_iff₀ (by positivity)]; linarith

theorem le_ordRank_of_norm (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) (Y : ∀ i, Submodule Cl (κ i → Cl)) (C : ℝ)
    (l : ∀ᶠ i in σ.𝒰, ∀ x ∈ Y i, ‖x‖ ≤ Real.exp (C * σ.N i) * ‖a i *ᵥ x‖) (h : ∀ s < r, ∀ᶠ i in σ.𝒰, s * card (κ i) ≤ finrank Cl (Y i)) : r ≤ ordRank a := by
  refine le_of_forall_lt_imp_le_of_dense fun s p => le_sub_comm.1 ?_
  have k (Z) (w : Adic.Within Z (Kills a)) : Adic.dim Z ≤ 1 - s := le_of_tendsto (Adic.tendsto_dim Z) <| by
    filter_upwards [h s p, n, l, Adic.within_kills.1 w (-C - 1)] with i h n l w
    have d : Disjoint (Y i) (Z i) := Submodule.disjoint_def.2 fun x y z => by
      have := l x y
      grw [(pi_norm_le_iff_of_nonneg (by positivity)).2 (w x z), ← mul_assoc, ← Real.exp_add] at this
      have e : Real.exp (C * σ.N i + (-C - 1) * σ.N i) < 1 := by ring_nf; simpa using σ.N_pos i
      exact norm_le_zero_iff.1 (by nlinarith)
    have : (finrank Cl (Y i) + finrank Cl (Z i) : ℝ) ≤ card (κ i) := mod_cast (Submodule.finrank_add_finrank_le_of_disjoint d).trans (by simp)
    rw [div_le_iff₀ (by positivity)]; linarith
  exact Adic.share_le ((Adic.dim_nonneg _).trans (k (fun _ => ⊥) fun x _ z => by simp_all [Kills])) k

theorem le_ordRank_of_inverse (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) {b : ∀ i, Matrix (κ i) (ι i) Cl} (k : Ordinary b) (e : ∀ᶠ i in σ.𝒰, b i * a i * b i = b i)
    (h : ∀ s < r, ∀ᶠ i in σ.𝒰, s * card (κ i) ≤ (b i).rank) : r ≤ ordRank a := by
  obtain ⟨C, l⟩ := k.bounded
  refine le_ordRank_of_norm n (fun i => LinearMap.range (b i).mulVecLin) C ?_ h
  filter_upwards [l, e]; rintro i l e _ ⟨x, rfl⟩
  simpa [← Matrix.mul_assoc, e] using Adic.norm_mulVec_le (Real.exp_nonneg _) l (a i *ᵥ b i *ᵥ x)

structure HasOrdRank (a : ∀ i, Matrix (ι i) (κ i) Cl) (r : ℝ) : Prop where
  upper : ∃ (q : ∀ i, Matrix (κ i) (κ i) Cl) (f : σ → ℝ), Ordinary q ∧ (NullMatrix fun i => a i - a i * q i) ∧ Tendsto f σ.𝒰 (𝓝 r) ∧
    ∀ i, q i * q i = q i ∧ (q i).rank = f i * card (κ i)
  lower : ∀ s < r, ∃ b : ∀ i, Matrix (κ i) (ι i) Cl, Ordinary b ∧ ∀ᶠ i in σ.𝒰, b i * a i * b i = b i ∧ s * card (κ i) ≤ (b i * a i).rank

theorem HasOrdRank.eq (h : HasOrdRank a r) (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) : ordRank a = r := by
  obtain ⟨q, f, -, z, t, e⟩ := h.upper
  refine le_antisymm (ordRank_le_of_null n z fun s l => (t.eventually_le_const l).mono fun i l => by grw [rank_mul_le_right, (e i).2, l])
    (le_of_forall_lt_imp_le_of_dense fun s l => ?_)
  obtain ⟨b, o, e⟩ := h.lower s l
  exact le_ordRank_of_inverse n o (e.mono fun _ => And.left) fun t l => e.mono fun i e => by grw [l, e.2, rank_mul_le_left]

theorem HasOrdRank.congr (h : HasOrdRank b r) (e : ∀ᶠ i in σ.𝒰, a i = b i) : HasOrdRank a r where
  upper := let ⟨q, f, o, z, t⟩ := h.upper; ⟨q, f, o, z.congr (e.mono fun _ e => by rw [e]), t⟩
  lower s l := (h.lower s l).imp fun _ h => ⟨h.1, by filter_upwards [h.2, e] with i h e; rwa [e]⟩

private theorem of_isProj {𝕜 : Coef} {n : Type} [Fintype n] [DecidableEq n] {Y} {p : Matrix n n 𝕜.field} (h : Adic.IsProj Y p) :
    (1 - p) * (1 - p) = 1 - p ∧ ((1 - p).map (algebraMap 𝕜.field Cl)).rank = (1 - finrank 𝕜.field Y / card n : ℝ) * card n := by
  have i : (1 - p) * (1 - p) = 1 - p := IsIdempotentElem.one_sub (h.mul_eq h le_rfl)
  have t : p.trace = finrank 𝕜.field Y := by rw [← trace_toLin'_eq]; exact LinearMap.IsProj.trace ⟨h.mem, h.fix⟩
  have : ((1 - p).map (algebraMap 𝕜.field Cl)).rank + finrank 𝕜.field Y = card n := Nat.cast_injective (R := Cl) <| by
    rw [Nat.cast_add, rank_eq_trace_of_mul_self (by rw [← Matrix.map_mul, i]), ← AddMonoidHom.map_trace, trace_sub, t]; simp
  refine ⟨i, ?_⟩
  rw [sub_mul, div_mul_cancel_of_imp (by norm_cast; omega), ← this]; simp

theorem hasOrdRank_map {𝕜 : Coef} {a : ∀ i, Matrix (ι i) (κ i) 𝕜.field} (h : Bounded a) :
    HasOrdRank (fun i => (a i).map (algebraMap 𝕜.field Cl)) (1 - share (Kills a)) := by
  classical
  refine ⟨?_, fun s l => ?_⟩
  · obtain ⟨Y, w, t⟩ := (Adic.isCond_kills h).exists_within
    obtain ⟨p, k⟩ := Adic.exists_isProj Y
    have z := Adic.null_of_forall (a := fun i => a i * p i) fun x m => by simpa [Kills] using w _ ((Adic.bounded_proj k).moderate m) fun i => (k i).mem _
    refine ⟨_, _, .of_bounded (Bounded.one.sub (Adic.bounded_proj k)), NullMatrix.congr (a := fun i => (a i * p i).map (algebraMap 𝕜.field Cl)) z
      (.of_forall fun i => ?_), t.const_sub 1, fun i => ⟨by rw [← Matrix.map_mul, (of_isProj (k i)).1], (of_isProj (k i)).2⟩⟩
    rw [← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  obtain ⟨Y, p, b, k, o, e, d⟩ := Adic.exists_outer (lt_sub_comm.1 l)
  refine ⟨_, .of_bounded ((Bounded.one.sub (Adic.bounded_proj k)).mul o), ((Adic.tendsto_dim Y).eventually_le_const d).mono fun i d => ?_⟩
  have : (1 - p i) * b i * a i = 1 - p i := by rw [Matrix.mul_assoc, eq_sub_of_add_eq' (e i), (of_isProj (k i)).1]
  simp only [← Matrix.map_mul, this, ← Matrix.mul_assoc, of_isProj (k i), true_and]; gcongr; linarith

theorem ordRank_map {𝕜 : Coef} {a : ∀ i, Matrix (ι i) (κ i) 𝕜.field} (h : Bounded a) :
    (ordRank fun i => (a i).map (algebraMap 𝕜.field Cl)) = 1 - share (Kills a) := by
  by_cases n : ∀ᶠ i in σ.𝒰, Nonempty (κ i); exacts [(hasOrdRank_map h).eq n, by rw [ordRank_of_empty n, share_of_empty n, sub_zero]]

theorem Ordinary.hasOrdRank (h : Ordinary a) : HasOrdRank a (ordRank a) := by
  obtain ⟨𝕜, b, h, e⟩ := h.eventually_lift.exists
  have := (hasOrdRank_map h).congr e
  by_cases n : ∀ᶠ i in σ.𝒰, Nonempty (κ i); exacts [by rwa [this.eq n], by rwa [share_of_empty n, sub_zero, ← ordRank_of_empty n a] at this]

end SteinbergRankThree
