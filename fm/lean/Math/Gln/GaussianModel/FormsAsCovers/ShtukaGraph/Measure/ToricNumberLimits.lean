import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricDivisorLimits

namespace FormsAsCovers.Graph
open Grand Grand.Place Grand.Limit Filter Topology Finset
open Chow (of)
noncomputable section
variable {E P : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {Q D : Val E → ℝ} {T : ℕ → Val E → ℝ} {u : P → ℝ}

def Computes [Meets d P] (Y : Numbers E m) (val : P → Val E) : Prop :=
  ∀ ⦃j : ℕ⦄ ⦃D : Fin j → Val E → ℝ⦄, (∀ i, IsToric (D i)) → deg (∏ i, cl fun p => D i (val p)) = Y.num (∏ i, of (D i))

namespace Measure.Model
variable [Divisors P] {M : Model P Y d Q}

theorem isPoly_iff (M : Model P Y d Q) : IsPoly u ↔ ∃ Δ, IsPolytope Δ ∧ (fun p => Δ (M.val p)) = u := by
  classical
  refine ⟨fun ⟨s, h, m, e⟩ => ?_, ?_⟩
  · choose! φ k using fun v i => M.mem_units.1 (m v i)
    exact ⟨_, .fun_finsetSup' h fun v _ => isPolytope_unit (φ v), funext fun p => (sup'_congr h rfl fun v i => congrFun (k v i) p).trans (e p).symm⟩
  · rintro ⟨_, ⟨s, h, rfl⟩, rfl⟩
    exact ⟨s.image fun φ p => M.val p φ, h.image _, forall_mem_image.2 fun φ _ => M.mem_units.2 ⟨φ, rfl⟩, fun p => by rw [sup'_image]; rfl⟩

namespace Limits
attribute [instance] ring algebra
variable (Λ : M.Limits)

theorem tendsto_mul {H : Fin d → P → ℝ} {Δ : Fin d → _} (h : M.Near u T) (n : ∀ i, M.Near (H i) (Δ i)) :
    Tendsto (fun k => Y.num (of (T k) * ∏ i, of (Δ i k))) (hyperfilter ℕ) (𝓝 (Λ.deg (Λ.cl u * ∏ i, Λ.cl (H i)))) := by
  simpa [Fin.prod_univ_succ] using Λ.tendsto (u := Fin.cons u H) (T := Fin.cons T Δ) (Fin.cases h n)

theorem deg_mul {Δ : Fin d → _} (a : IsToric D) (p : ∀ i, IsPolytope (Δ i)) :
    Λ.deg (Λ.cl (fun p => D (M.val p)) * ∏ i, Λ.cl fun p => Δ i (M.val p)) = Y.num (of D * ∏ i, of (Δ i)) :=
  tendsto_nhds_unique (Λ.tendsto_mul (M.near_const a) fun i => M.near_const (p i).toric) tendsto_const_nhds

theorem apart {k : ℕ} {u : Fin k → P → ℝ} (a : ∀ i, IsDivisor (u i)) (o : ∀ i, 0 ≤ u i) (z : ∀ p, ∃ i, u i p = 0) : ∏ i, Λ.cl (u i) = 0 := by
  have : Nonempty (Fin k) := (z (Divisors.nonempty P).some).nonempty
  choose T n using fun i => M.exists_near (a i)
  have s (s : Finset (Fin k)) (h : s.Nonempty) : M.Near (s.sup' h (-u ·)) (s.sup' h (-T ·)) := by
    induction h using Nonempty.cons_induction with
    | singleton i => exact (n i).neg
    | cons i s _ h k => simpa only [sup'_cons h] using (n i).neg.sup k
  replace s := s univ univ_nonempty
  rw [show univ.sup' univ_nonempty (-u ·) = 0 from le_antisymm (by simpa) fun p => by simpa using (z p).imp fun _ => Eq.le] at s
  refine Λ.zero (fun i => add_zero (u i) ▸ (n i).add s) fun j => Chow.prod_eq_zero fun G => ?_
  exact (exists_mem_eq_sup' univ_nonempty (-T · j G)).imp fun i e => by simp [e.2]

variable [Module ℚ E]

theorem exists_le {C} (z : 0 < C) : ∃ K, ∀ {u ε} {H : Fin d → P → ℝ}, 0 < ε → IsDivisor u → (∀ p, u p ≤ ε * M.weak p) → (∀ i, IsConvex (H i)) →
    (∀ i p, |H i p| ≤ C * M.weak p) → Λ.deg (Λ.cl u * ∏ i, Λ.cl (H i)) ≤ ε * K := by
  obtain ⟨K, b⟩ := M.exists_le (add_pos z one_pos)
  refine ⟨2 * K, fun {u ε H} e a l c s => ?_⟩
  obtain ⟨T, h⟩ := M.exists_near a
  choose Δ q n using fun i => M.exists_polytopes (c i)
  refine le_of_tendsto (Λ.tendsto_mul h n) ?_
  filter_upwards [Nat.hyperfilter_le_atTop (h.near ε e), eventually_all.2 fun i => (n i).abs_le (s i) one_pos] with k x y
  exact mul_assoc ε 2 K ▸ b (by positivity) (h.toric k) (fun p => by linarith [l p, neg_le_of_abs_le (x p)]) (fun i => (q i).1 k) fun i p => le_of_abs_le (y i p)

theorem exists_le_of_convex {H : Fin d → P → ℝ} (c : ∀ i, IsConvex (H i)) :
    ∃ K, ∀ {u ε}, 0 < ε → IsDivisor u → (∀ p, u p ≤ ε * M.weak p) → Λ.deg (Λ.cl u * ∏ i, Λ.cl (H i)) ≤ ε * K := by
  obtain ⟨C, z, l⟩ := M.abs_le (IsDivisor.sum (s := univ) fun i => (c i).isDivisor.abs)
  exact (Λ.exists_le z).imp fun K b _ _ e a k => b e a k c fun i p => (single_le_sum (fun i _ => abs_nonneg (H i p)) (mem_univ i)).trans (le_of_abs_le (l p))

theorem nonneg {H : Fin d → P → ℝ} (a : IsDivisor u) (o : 0 ≤ u) (c : ∀ i, IsConvex (H i)) : 0 ≤ Λ.deg (Λ.cl u * ∏ i, Λ.cl (H i)) := by
  obtain ⟨K, b⟩ := Λ.exists_le_of_convex c
  simpa using le_zero_of_small fun ε e _ => b (u := -u) e a.neg fun p => (neg_nonpos.2 (o p)).trans (mul_pos e (M.pos p)).le

theorem small {D : ℕ → P → ℝ} {H : Fin d → P → ℝ} (a : ∀ k, IsDivisor (D k)) (anti : Antitone D) (t : ∀ p, Tendsto (D · p) atTop (𝓝 0))
    (h : ∀ i, IsPoly (H i)) : Tendsto (fun k => Λ.deg (Λ.cl (D k) * ∏ i, Λ.cl (H i))) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun k => l.trans_le
    (Λ.nonneg (a k) (fun p => Antitone.le_of_tendsto (fun _ _ l => anti l p) (t p) k) fun i => (h i).convex), fun η z => ?_⟩
  obtain ⟨K, b⟩ := Λ.exists_le_of_convex fun i => (h i).convex
  choose Δ q e using fun i => M.isPoly_iff.1 (h i)
  obtain rfl := funext e
  obtain ⟨φ, ⟨-, N, s, below⟩, w⟩ := M.major
  obtain ⟨ε, e, l⟩ : ∃ ε : ℚ, (0 : ℝ) < ε ∧ ε * (∑' i, N i) * Y.num (of Q * of (∑ i, Δ i) ^ d) < η - ε * K := by
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt z |(∑' i, N i) * Y.num (of Q * of (∑ i, Δ i) ^ d) + K|
    refine (exists_rat_btwn p).imp fun ε ⟨e, k⟩ => ⟨e, ?_⟩
    grw [← k, ← le_abs_self] at l
    linarith
  have ex (k) : ∃ T, IsToric T ∧ ∀ p, |D k p - T (M.val p)| ≤ ε * M.weak p :=
    let ⟨_, n⟩ := M.exists_near (a k); let ⟨j, l⟩ := (n.near ε e).exists; ⟨_, n.toric j, l⟩
  choose T toric near using ex
  have inf (k) := IsToric.finsetInf' (nonempty_Iic (a := k)) fun i _ => toric i
  have o (k) : (0 : Val E → ℝ) ≤ fun G => |G (φ k)| := fun _ => abs_nonneg _
  refine (M.lives.eventually_lt (T := fun k => (ε : ℝ) • fun G => |G (φ k)|) inf (fun _ _ l => inf'_mono _ (Iic_subset_Iic.2 l) _)
    (fun _ => (below _).1.ratCast_smul ε) (fun _ => smul_nonneg e.le (o _)) (under_sum q).1 (fun k => ?_) ((s.hasSum.mul_left _).mul_right _)
    (Set.forall_mem_range.2 fun p u s v lt => ?_) l).mono fun k l => ?_
  · rw [Chow.of_ratCast_smul (below _).1, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((under_sum q).le Y (o k)).trans (posPart_eq_self.2 (o _) ▸ (below _).le (.sum fun i _ => q i))) e.le
  · have r := ((summable_mul_left_iff e.ne').1 s.summable).hasSum
    obtain rfl := (r.mul_left (ε : ℝ)).unique s
    refine ((t p).eventually_le_const (sub_pos.2 lt)).exists.imp fun k l => (inf'_le T (mem_Iic.2 le_rfl) _).trans ?_
    nlinarith [neg_le_of_abs_le (near k p), w p _ r]
  have := b (u := D k - fun p => (Iic k).inf' nonempty_Iic T (M.val p)) e ((a k).sub (M.divisor (inf k))) fun p => by
    rw [Pi.sub_apply, sub_le_comm, Finset.inf'_apply]
    exact le_inf' _ _ fun j m => by linarith [le_of_abs_le (near j p), anti (mem_Iic.1 m) p]
  rw [map_sub, sub_mul, map_sub, Λ.deg_mul (inf k) q] at this
  linarith

abbrev meets : Meets d P where
  Cycle := Λ.R
  cl := Λ.cl
  span := Λ.span
  cl_unit m := by
    obtain ⟨φ, rfl⟩ := M.mem_units.1 m
    simpa using Λ.zero (j := 1) fun _ => M.near_const (isToric_unit φ)
  apart := Λ.apart
  deg := Λ.deg
  graded {k} u n := by
    choose v a e using Λ.exists_divisor
    choose T h using fun u => M.exists_near (a u)
    simpa [Y.graded _ (n.trans_eq M.dim.symm), e, eq_comm] using Λ.tendsto fun i => h (u i)
  nonneg := Λ.nonneg
  weak := M.weak
  le_weak := M.le
  dense c ε e := let ⟨Δ, p, l⟩ := M.dense c ε e; ⟨_, M.isPoly_iff.2 ⟨Δ, p, rfl⟩, l⟩
  bound := let ⟨_, b⟩ := Λ.exists_le one_pos; ⟨_, fun _ _ a c l k => b one_pos a (fun p => by simpa using le_of_abs_le (l p)) c (by simpa)⟩
  small := Λ.small

theorem computes : letI := Λ.meets; Computes Y M.val := fun _ _ a => tendsto_nhds_unique (Λ.tendsto fun i => M.near_const (a i)) tendsto_const_nhds

theorem size (c : IsConvex u) : ∃ K, ∀ {D N}, Below Y d Q D N → 0 ≤ N → Λ.deg (Λ.cl (fun p => D (M.val p)) * Λ.cl u ^ d) ≤ N * K := by
  obtain ⟨Δ, ⟨q, C, z, l⟩, n⟩ := M.exists_polytopes c
  exact (M.exists_le_below z).imp fun K b _ _ a o => by
    simpa using le_of_tendsto' (Λ.tendsto_mul (M.near_const a.1) fun _ => n) fun k => b a o (fun _ => q k) fun _ => l k

theorem livesOn {S : Set P} (h : letI := Λ.meets; IsFull S) : LivesOn Y (M.val '' S) := by
  refine .of_prod M.dim fun D a o anti t Δ q => tendsto_order.2 ⟨fun _ l => .of_forall fun k => l.trans_le (num_nonneg Y (o k) (under_sum q).1), fun ε e => ?_⟩
  have poly (i) := M.isPoly_iff.2 ⟨_, q i, rfl⟩
  obtain ⟨F, div, pos, mono, le, top⟩ := h _ poly
  have e' := half_pos e
  have b (k) := (M.divisor (a k)).sub (IsDivisor.const_mul (div k) (ε / 2))
  refine ((Λ.small (fun k => (b k).max .zero) (fun i j l p => ?_) (fun p => ?_) poly).eventually_lt_const e').mono fun k l => ?_
  · dsimp only; gcongr; exacts [anti l _, mono l _]
  · by_cases m : p ∈ S
    · exact squeeze_zero (by simp) (fun k => max_le (sub_le_self _ (mul_nonneg e'.le (pos k p))) (o k _)) (t _ ⟨p, m, rfl⟩)
    exact tendsto_const_nhds.congr' <| (((top p m).const_mul_atTop e').eventually_ge_atTop (D 0 (M.val p))).mono fun k l =>
      (max_eq_right (sub_nonpos.2 ((anti k.zero_le _).trans l))).symm
  have := Λ.nonneg (u := (fun p => max (D k (M.val p) - ε / 2 * F k p) 0) - ((fun p => D k (M.val p)) - (ε / 2) • F k)) (((b k).max .zero).sub (b k))
    (fun _ => sub_nonneg.2 le_sup_left) fun i => (poly i).convex
  simp only [map_sub, sub_mul, map_smul, smul_mul_assoc, smul_eq_mul, Λ.deg_mul (a k) q] at this
  have le : Λ.deg (Λ.cl (F k) * ∏ i, Λ.cl fun p => Δ i (M.val p)) ≤ 1 := le k
  nlinarith

end Limits
end Measure.Model
end
end FormsAsCovers.Graph
