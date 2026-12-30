import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.VarianceMaximisation

noncomputable section
namespace Maass.HardSubspace₂.Condition
open GaussianFoundations GaussianFoundations.TestsBoundedBy Lin.Sub Filter Topology Maass.HardSubspace₂.Condition.ApproximationWithSubspaces
variable {Γ : Task} {ω : ApproximationWithSubspaces Γ} {ι α : Type} [Finite ι] [Finite α] {t : Tilt Γ.𝒟 ω.L α} {n : ℕ} {γ : ℝ}

section
variable (c : Cut t)

variable {c} in
abbrev piece (j : c.J) : ApproximationWithSubspaces Γ := ⟨⟨j.piece, ω.F.piece j, fun s u => ω.F.piece_y j s u ▸ j.bd_down (ω.bd_y s u)⟩,
  Cut.J.good (ω := ⟨ω.toApprox, ω.good, fun _ => ⊥, fun _ => Bd.bot, fun _ => (On _).bot⟩) j, fun r => j.down (ω.X r), fun r => j.bd_down (ω.bd_X r), fun r => j.on_down (ω.on_X r)⟩

variable {c} in
theorem down_val (j : c.J) (s : Term Γ n) : j.down (ω.val s) ≤ (piece j).val s := by
  induction s with
  | bot => exact j.down.map_bot.le
  | graph => exact j.down.comap_le ..
  | step s u f => exact (j.down.comap_le ..).trans (Lin.Sub.comap_mono f (ω.F.piece_y j s u).ge)
  | inf _ _ a b => exact (j.down.inf_le ..).trans (inf_le_inf a b)
  | comap f _ a => exact (j.down.comap_le ..).trans (Lin.Sub.comap_mono f a)
  | perm g _ a => exact (j.down_perm ..).trans_le ((perm g).mono a)
  | name => exact le_rfl

theorem le_sum_score_sub (r : Name Γ) : t.a * ∑ b, cov (ω.X r) (t.Z b) +
    ∑ j : c.J, j.wt * (r.β * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) ≤
      ∑ j : c.J, j.wt * (score r.stage (piece j) - score r.stage ω) := by
  have z {ι : Type} [Finite ι] (X : ω.L.Sub ι) : ∑ j : c.J, j.wt * (rk (j.down X) - rk X) = 0 := by
    simp [Cut.J.rk_down, c.telescope (cov X)]
  let S b := ω.val (r.S b) ⊓ (ω.X r).comap (r.p b)
  have l (j : c.J) b : rk (j.down (S b)) ≤ rk ((piece j).val (r.S b) ⊓ (j.down (ω.X r)).comap (r.p b)) :=
    rk_mono (down_val j (.inf (r.S b) (.comap (r.p b) r.term)))
  have key (j : c.J) (_ : j ∈ Finset.univ) :
      j.wt * (r.β * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) +
        j.wt * (dg r.D (j.down (ω.X r)) + j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) +
        r.a * (j.wt * (rk (j.down (S true)) - rk (S true)) + j.wt * (rk (j.down (S false)) - rk (S false))) +
        (r.w + 2 * r.β * rk (ω.X r)) * (j.wt * (rk (j.down (ω.X r)) - rk (ω.X r))) ≤
      j.wt * (score r.stage (piece j) - score r.stage ω) + dg r.D (ω.X r) * j.wt := by
    have := j.wt_pos
    simp only [score, Name.stage, objectiveFunctional, Fintype.sum_bool]
    linear_combination j.wt * r.a * (l j true + l j false)
  have := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, z, c.sum_wt] at this
  linarith [c.le_sum_down r.D (ω.bd_X r)]

end

section
variable (t)

def pieces : Filter (ApproximationWithSubspaces Γ) := likely (T := Cut.J) (mesh t) (fun _ j => j.wt) (fun _ j => (piece j)) fun _ j => j.wt_pos.le

def Keeps (i : Stage Γ) : Prop := ∀ d < score i ω, ∀ᶠ B in pieces t, d ≤ score i B

theorem le_lexNearMaxFilter [ω.IsExact] {k} (h : ∀ i < k, Keeps t i) : pieces t ≤ lexNearMaxFilter sharp score ω k := by
  have err {ε} (p : 0 < ε) : ∀ᶠ B in pieces t, Err B.L ε := fun γ q => (eventually_mesh t p).mono fun c l => (Finset.sum_eq_zero fun j _ => by
    split_ifs with x; exacts [mul_zero _, (x (Err.mono j.err l)).elim]).trans_le q.le
  simp only [lexNearMaxFilter, sharp, le_inf_iff, le_iInf_iff, le_principal_iff]
  refine ⟨fun ⟨s, u⟩ ε p => (err p).and (likely_ge (f := fun B : ApproximationWithSubspaces Γ => dg (fun _ => 0) (B.F.y s u)) Cut.sum_wt
    ((eventually_mesh t one_pos).mono fun c l j => Err.subDegree_le_spread_mul_card (Err.mono j.err l) _ ((piece j).bd_y s u)) (fun d q => ?_) (fun γ q => ?_) _ (neg_lt_zero.2 p)), h⟩
  · obtain ⟨δ, q, l⟩ := exists_pos_mul_lt q (Nat.card Γ.ι)
    exact (err q).mono fun B e => (e (B.bd_y s u)).trans (by grw [rk_le_card]; linarith)
  · simpa only [Flags.piece_y, sub_zero] using ω.F.nearly_neutral t (ω.bd_y s) (IsExact.degree_flagStep_nonneg s) u q

theorem exists_eventual_uniform_bound (i) : ∃ M, ∀ᶠ c in mesh t, ∀ j : c.J, score i (piece j) ≤ M := by
  obtain _ | r := i; exact ⟨_, .of_forall fun c j => (ω.F.piece j).norm_le base⟩
  exact (exists_objectiveFunctional_le r).imp fun M h => (eventually_mesh t one_pos).mono fun c l j => h (piece j) (Err.mono j.err l) _ ((piece j).bd_X r)

variable {t} (opt : Optimal sharp score ω) {i : Stage Γ} (h : pieces t ≤ lexNearMaxFilter sharp score ω i)
include opt h

theorem mean_le (p : 0 < γ) : ∀ᶠ c in mesh t, ∑ j : c.J, j.wt * (score i (piece j) - score i ω) ≤ γ :=
  (likely_excess Cut.sum_wt (exists_eventual_uniform_bound t i).choose_spec (fun d l => h (opt i d l)) p).mono fun _ =>
    le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left ..) j.wt_pos.le)

theorem keeps_of_mean (m : ∀ γ > 0, ∀ᶠ c in mesh t, -γ ≤ ∑ j : c.J, j.wt * (score i (piece j) - score i ω)) : Keeps t i :=
  likely_ge Cut.sum_wt (exists_eventual_uniform_bound t i).choose_spec (fun d l => h (opt i d l)) m

end

namespace ApproximationWithSubspaces
variable [ω.IsExact] (opt : Optimal sharp score ω) {r : Name Γ}
include opt

theorem cov_nonpos {Z : ω.L.Sub α} (h : ∀ a, pieces ⟨fun _ => 0, fun _ => Z, a, 0⟩ ≤ lexNearMaxFilter sharp score ω r.stage) : cov (ω.X r) Z ≤ 0 := by
  refine not_lt.1 fun p => ?_
  obtain ⟨a, p, l⟩ := exists_pos_mul_lt p (Nat.card α * (9 / r.β) + 1)
  lift a to NNReal using p.le
  let t : Tilt Γ.𝒟 ω.L α := ⟨fun _ => 0, fun _ => Z, a, 0⟩
  have b : t.Bounded (2 * a) := by simpa [t] using t.bounded_of (R := 0) fun X h => by simpa [t] using Exact.err h
  obtain ⟨c, e, m⟩ := ((eventually_mesh t p).and (mean_le opt (h a) (pow_pos p 2))).exists
  have s := (le_sum_score_sub c r).trans m
  have := r.pos
  grw [← Finset.sum_le_sum (s := .univ) (f := fun j : c.J => j.wt * -(9 / r.β * a ^ 2))] at s
  · rw [← Finset.sum_mul, c.sum_wt, Fintype.sum_bool] at s; simp only [t] at s; nlinarith
  · refine fun j _ => mul_le_mul_of_nonneg_left ?_ j.wt_pos.le
    have := sq_le_sq' (abs_le.1 ((j.abs_μ b).trans (add_le_add le_rfl e))).1 (abs_le.1 ((j.abs_μ b).trans (add_le_add le_rfl e))).2
    generalize rk (j.down (ω.X r)) - rk (ω.X r) = δ
    field_simp; nlinarith [sq_nonneg (2 * r.β * δ - j.μ)]

theorem step (h : pieces t ≤ lexNearMaxFilter sharp score ω r.stage) (z : ∀ b, cov (ω.X r) (t.Z b) = 0) (neg : ∀ s Y, t.Max s Y → cov (ω.X r) Y ≤ 0) :
    Keeps t r.stage ∧ ∀ s Y, t.Max s Y → cov (ω.X r) Y = 0 := by
  have β := r.pos
  have key γ (p : 0 < γ) : ∀ᶠ c in mesh t, r.β / 2 * ∑ j : c.J, j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - γ ≤
      ∑ j : c.J, j.wt * (score r.stage (piece j) - score r.stage ω) := by
    obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (Nat.card α)
    filter_upwards [eventually_mesh t (Real.sqrt_pos.2 (mul_pos β p))] with c e
    have a := le_sum_score_sub c r
    have b := c.sum_nonpos (cov_top (ω.X r)) (cov_bot _) fun k => neg _ _ (c.max k)
    have k (j : c.J) (_ : j ∈ Finset.univ) : r.β / 2 * (j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2) ≤
        j.wt * (r.β * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) +
          j.s * (cov (ω.X r) j.top - cov (ω.X r) j.bot) + η * j.wt := by
      rw [← j.rk_down]; generalize rk (j.down (ω.X r)) - rk (ω.X r) = δ
      have := (Real.le_sqrt (sub_nonneg.2 j.le_μ) (mul_pos β p).le).1 (by linarith [j.μ_le])
      have x : (j.μ - j.s) * δ ≤ r.β / 2 * δ ^ 2 + η := le_of_mul_le_mul_left (by nlinarith [sq_nonneg (r.β * δ - (j.μ - j.s))]) β
      have := j.wt_pos; linear_combination j.wt * x
    have := Finset.sum_le_sum k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, c.sum_wt, z, Finset.sum_const_zero] at this a; linarith
  refine ⟨keeps_of_mean opt h fun γ p => (key γ p).mono fun c => le_trans ?_, fun s Y m => abs_nonpos_iff.1 (not_lt.1 fun p => ?_)⟩
  · simpa [β] using Finset.sum_nonneg fun (j : c.J) _ => mul_nonneg j.wt_pos.le (sq_nonneg _)
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (Nat.card α + 1)
  have q : 0 < r.β / 4 * η ^ 2 := by positivity
  obtain ⟨c, ⟨k, rfl⟩, a, b⟩ := ((frequently_max m).and_eventually ((key _ q).and (mean_le opt h q))).exists
  have v : ∑ j : c.J, j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 ≤ η ^ 2 := le_of_mul_le_mul_left (by linarith) β
  have x (j : c.J) (_ : j ∈ Finset.univ) : η * |cov (ω.X r) j.top - cov (ω.X r) j.bot| ≤
      η ^ 2 * j.wt + j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 := by
    rw [← j.rk_down, abs_mul, abs_of_pos j.wt_pos, ← sq_abs (_ - _)]; generalize |rk (j.down (ω.X r)) - rk (ω.X r)| = δ
    have := j.wt_pos; linear_combination j.wt / 2 * (sq_nonneg (δ - η) + sq_nonneg δ + sq_nonneg η)
  have x := Finset.sum_le_sum x
  have y := c.abs_le_sum (cov (ω.X r)) k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, c.sum_wt, cov_bot, sub_zero] at x y; nlinarith

theorem stages (i : Stage Γ) (t : Tilt Γ.𝒟 ω.L α) (z : ∀ r : Name Γ, r.stage ≤ i → ∀ b, cov (ω.X r) (t.Z b) = 0) :
    Keeps t i ∧ ∀ r : Name Γ, r.stage = i → ∀ s Y, t.Max s Y → cov (ω.X r) Y = 0 := by
  induction i using WellFoundedLT.induction generalizing t with | _ i ih
  have h := le_lexNearMaxFilter t fun k l => (ih k l t fun r m => z r (m.trans l.le)).1
  obtain _ | r := i
  · refine ⟨keeps_of_mean opt h fun γ p => .of_forall fun c => ?_, nofun⟩
    simp only [score, ω.F.sum_norm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c.sum_wt]; linarith
  refine (step opt h (z r le_rfl) fun s Y m => cov_nonpos opt fun a => le_lexNearMaxFilter _ fun k l => (ih k l _ fun u x _ => ?_).1).imp id
    (by rintro h _ ⟨⟩; exact h)
  exact (ih _ (x.trans_lt l) t fun v y => z v (y.trans (x.trans l.le))).2 u rfl s Y m

theorem cov_nonpos_of_lower_stage_eq_zero {Z : ω.L.Sub α} (h : ∀ s : Name Γ, s.stage < r.stage → cov (ω.X s) Z = 0) : cov (ω.X r) Z ≤ 0 :=
  cov_nonpos opt fun a => le_lexNearMaxFilter _ fun i l => (stages opt i ⟨fun _ => 0, fun _ => Z, a, 0⟩ fun s m _ => h s (m.trans_lt l)).1

theorem harmless_step (r : Name Γ) (s) : ∀ u, cov (ω.X r) (ω.F.y s u) = 0 := by
  induction r using (InvImage.wf (Name.stage (Γ := Γ)) wellFounded_lt).induction with | _ r ih
  exact ω.F.cov_eq_zero fun u => cov_nonpos_of_lower_stage_eq_zero opt fun k l => ih k l u

theorem harmless_fibre (f : Mat α ι) {Z : ω.L.Sub α} {Z' : ω.L.Sub ι} (h : ∀ r, cov (ω.X r) Z = 0) (h' : ∀ r, cov (ω.X r) Z' = 0) (r : Name Γ) :
    cov (ω.X r) (Z ⊓ Lin.Sub.comap f Z') = 0 ∧ cov (ω.X r) (Z.map f ⊔ Z') = 0 := by
  induction r using (InvImage.wf (Name.stage (Γ := Γ)) wellFounded_lt).induction with | _ r ih
  have a := cov_nonpos_of_lower_stage_eq_zero opt (Z := Z ⊓ Z'.comap f) fun s l => (ih s l).1
  have b := cov_nonpos_of_lower_stage_eq_zero opt (Z := Z.map f ⊔ Z') fun s l => (ih s l).2
  constructor <;> linarith [cov_fibre (ω.X r) f Z Z', h r, h' r]

def Harmless : Class ω.L where
  Mem Z := ∀ r, cov (ω.X r) Z = 0
  top := by simp
  inf h h' r := by simpa using (harmless_fibre opt 1 h h' r).1
  map h r := by simpa using (harmless_fibre opt _ h (fun _ => cov_bot _) r).2
  comap h r := by simpa using (harmless_fibre opt _ (fun _ => cov_top _) h r).1

theorem harmless_val (s : Term Γ n) : Harmless opt (ω.val s) := by
  induction s with
  | bot => exact Class.bot _
  | graph a => exact Class.comap _ fun r => (cov_comm ..).trans (ω.cov_graph a _)
  | step s u => exact Class.comap _ fun r => harmless_step opt r s u
  | inf _ _ a b => exact Class.inf _ a b
  | comap _ _ a => exact Class.comap _ a
  | perm g _ a => exact fun r => (cov_perm ..).trans (a r)
  | name D m S p a w β q h =>
    let u : Name Γ := ⟨_, D, m, S, p, a, w, β, q⟩
    exact fun r => (stages opt r.stage (ω.tilt u) fun s _ b => (Harmless opt).map (f := p b) (h b) s).2 r rfl _ _ (max_X u opt)

end ApproximationWithSubspaces
end Maass.HardSubspace₂.Condition
