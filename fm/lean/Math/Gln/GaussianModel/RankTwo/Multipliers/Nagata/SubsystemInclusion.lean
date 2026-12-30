import Gln.GaussianModel.RankTwo.Multipliers.Nagata.TermClasses
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Main
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Submodularity

namespace RankTwoForms.Nagata
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {K L : Ground} {u : ℕ → ℕ} {σ : ℝ}

theorem exists_part {Ω : Lin} [Sited Ω] {X : SubsystemClass Ω} {N A} (e : sys N A = X.whole) : ∃ C, subsystemClassMk C N A = X := by
  obtain ⟨C, M, B, rfl⟩ := X.exists_rep
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (e.trans (SubsystemClass.whole_subsystemClassMk ..)).symm
  exact ⟨_, subsystemClassMk_perm ..⟩

theorem exists_below {Ω : Lin} [Sited Ω] {k F : SubField Ω} {X : SubsystemClass Ω} {Z : Sys Ω} (x : X.Over k F) (s : Z.IsSub k X.sub) : ∃ W : SubsystemClass Ω, W.Over k F ∧ W ≤ X ∧ W.sub = Z := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨D, M, B, d, l, rfl, e⟩ := s
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (e.trans (SubsystemClass.sub_subsystemClassMk ..))
  rw [SubsystemClass.over_subsystemClassMk] at x
  exact ⟨subsystemClassMk (perm g D) N _, SubsystemClass.over_subsystemClassMk.2 ⟨k.perm_mem _ d, le_trans (by simpa) x.2.1, x.2.2⟩, subsystemClassMk_le (by simpa), by simp⟩

structure Null (u : ℕ → ℕ) (Q : ℕ → Sys (Fun L.k)) : Prop where
  rational : (fam L u).Rational Q
  deg (i) : (fam L u).deg Q i = 0

theorem Null.cls {Q : ℕ → Sys (Fun L.k)} (q : Null u Q) : (fam L u).cls Q = 0 := Varieties.cls_eq_zero q.deg

theorem Null.up {Q} (q : Null u Q) (f : K.Hom L) : Null u (up f Q) := ⟨rational_up f q.1, deg_up f q.1.over ▸ q.2⟩

theorem Null.of_terms {Q} (h : ∀ᶠ n in 𝒩, L.S.Fixed (Q n) ∧ L.S.cls (Q n) = 0) : Null u Q := by
  obtain ⟨r, d, -⟩ := Varieties.Over.rational_of_terms (𝓕 := fam L u) (a := 0) (h.mono fun _ h => h.1.isOver) (h.mono fun _ h => h.1) fun i c p => h.mono fun n h =>
    ((h.1.cls_fst i).symm.trans congr($(h.2).1 i)).trans_le (mul_pos p ((fam L u).unit_pos n)).le
  exact ⟨r, fun i => (d i).antisymm (Varieties.deg_nonneg ..)⟩

section
variable {C N A N' A' : ℕ → (Fun L.k).Sub Unit}

theorem overSub (x : (fam L u).Over fun n => sys (N n) (A n)) (c : (fam L u).IsSubsystem N A C σ) : L.OverSub fun n => subsystemClassMk (C n) (N n) (A n) :=
  (c.const.and (c.le.and x)).mono fun _ h => by simpa using! h

theorem isSubsystem (u) (x : L.OverSub fun n => subsystemClassMk (C n) (N n) (A n)) (s : Tendsto (fun n => (subsystemClassMk (C n) (N n) (A n)).share) 𝒩 (𝓝 σ)) :
    (fam L u).IsSubsystem N A C σ := by
  simp only [Ground.OverSub, SubsystemClass.over_subsystemClassMk, SubsystemClass.share_subsys] at x s
  exact ⟨x.mono fun _ h => h.1, x.mono fun _ h => h.2.1, s⟩

theorem rational_sub {Y : ℕ → SubsystemClass (Fun L.k)} {X} (y : L.OverSub Y) (x : (fam L u).Rational X) (e : ∀ᶠ n in 𝒩, X n = (Y n).whole)
    (s : Tendsto (fun n => (Y n).share) 𝒩 (𝓝 σ)) (p : 0 < σ) : (fam L u).Rational fun n => (Y n).sub := by
  choose C N A eq using fun n => (Y n).exists_rep
  obtain rfl := funext eq
  simpa using (isSubsystem u y s).rational (x.of_eventuallyEq (e.mono fun _ e => by simpa using e)) p

variable (N A N' A') in
structure Move : Prop where
  first : L.S.V.family.Over fun n => sys (N n) (A n)
  second : L.S.V.family.Over fun n => sys (N' n) (A' n)
  le : ∀ᶠ n in 𝒩, N n ≤ N' n
  kernel : Tendsto (fun n => dist (N n ⊓ A n) (N n ⊓ A' n) / exc (N' n) (A' n)) 𝒩 (𝓝 0)
  share : Tendsto (fun n => exc (N n) (A' n) / exc (N' n) (A' n)) 𝒩 (𝓝 1)

theorem exists_move {X Y} (h : (fam L u).Incl X Y) (x : (fam L u).Over X) (y : (fam L u).Over Y) : ∃ (Q : ℕ → Sys (Fun L.k)) (N A N' A' : _),
    Move N A N' A' ∧ Null u Q ∧ ∀ᶠ n in 𝒩, sys (N n) (A n) = X n * Q n ∧ sys (N' n) (A' n) = Y n := by
  obtain ⟨k, t, h⟩ := (slow_tendsto.and (slow_of_eventually (l := 𝒩) (.of_forall fun m : ℕ => h (1 / (m + 1)) (by positivity)))).exists
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t
  simp only [Sys.Incl, Filter.skolem] at h
  obtain ⟨Q, N, A, N', A', h⟩ := h
  have q : (fam L u).Over fun n => sys (Q n) ⊥ := h.mono fun n h => Sys.over_sys.2 ⟨h.1, Class.bot _, (exc_nonneg ..).lt_of_ne' (by simpa using h.2.1)⟩
  have o : ∀ᶠ n in 𝒩, (sys (N' n) (A' n)).Over L.S.V.const L.S.V.field := (h.and y).mono fun n h => h.1.2.2.2.1 ▸ h.2
  have null {f : ℕ → ℝ} (p : ∀ n, 0 ≤ f n) (l : ∀ᶠ n in 𝒩, f n ≤ 1 / (k n + 1) * (Y n).rank) : Tendsto (fun n => f n / exc (N' n) (A' n)) 𝒩 (𝓝 0) :=
    squeeze_zero' (.of_forall fun n => div_nonneg (p n) (exc_nonneg ..)) ((h.and l).mono fun n ⟨h, l⟩ =>
      div_le_of_le_mul₀ (exc_nonneg ..) (by simp; positivity) (by simpa [← h.2.2.2.1] using l)) small
  refine ⟨_, N, A, N', A', ⟨(h.and (x.mul q)).mono fun n h => by simpa only [h.1.2.2.1] using! h.2, o, h.mono (by tauto), null (fun _ => dist_nonneg) (h.mono (by tauto)), ?_⟩, ?_, h.mono (by tauto)⟩
  · have := (null (fun n => exc_nonneg (N' n) (N n ⊔ A' n)) (h.mono (by tauto))).const_sub 1
    refine (sub_zero (1 : ℝ) ▸ this).congr' ((h.and o).mono fun n ⟨h, o⟩ => ?_)
    simp [sup_comm (N n), Hulls.exc_sup_eq_sub_of_le h.2.2.2.2.1, sub_div, (Sys.over_sys.1 o).2.2.ne']
  · exact .of_terms (q.mono fun n q => Surf.cls_const (by simpa using! q))

namespace Move
variable (m : Move N A N' A')
include m

theorem map (f : L.Hom K) : Move (Fun.map f.emb <| N ·) (Fun.map f.emb <| A ·) (Fun.map f.emb <| N' ·) (Fun.map f.emb <| A' ·) where
  first := (over_up (u := 1) f m.first).mono fun _ h => by rwa [up_apply, SitedFieldEmbedding.sysMap_sys] at h
  second := (over_up (u := 1) f m.second).mono fun _ h => by rwa [up_apply, SitedFieldEmbedding.sysMap_sys] at h
  le := by simpa using m.le
  kernel := by simpa [← Hom.map_inf] using m.kernel
  share := by simpa using m.share

theorem tendsto_sub (l : ∀ᶠ n in 𝒩, C n ≤ N n) : Tendsto (fun n => (exc (C n) (A n) - exc (C n) (A' n)) / exc (N' n) (A' n)) 𝒩 (𝓝 0) :=
  squeeze_zero_norm' (l.mono fun n l => by
    rw [norm_div, Real.norm_of_nonneg (exc_nonneg (N' n) _), ← Hulls.excess_inf_right_of_le₂ l (A n), ← Hulls.excess_inf_right_of_le₂ l (A' n)]
    refine div_le_div_of_nonneg_right (abs_sub_le_iff.2 ?_) (exc_nonneg ..)
    constructor <;> linarith [excess_triangle₄ (C n) (N n ⊓ A n) (N n ⊓ A' n), excess_triangle₄ (C n) (N n ⊓ A' n) (N n ⊓ A n), excess_le_dist₂ (N n ⊓ A n) (N n ⊓ A' n),
      excess_le_dist₂ (N n ⊓ A' n) (N n ⊓ A n), dist_comm (N n ⊓ A' n) (N n ⊓ A n)]) m.kernel

theorem ratio : Tendsto (fun n => exc (N n) (A n) / exc (N' n) (A' n)) 𝒩 (𝓝 1) := by simpa [sub_div] using (m.tendsto_sub (.of_forall fun _ => le_rfl)).add m.share

theorem isSubsystem (c : (fam L u).IsSubsystem N A C σ) : (fam L u).IsSubsystem N' A' C σ := by
  refine ⟨c.const, (c.le.and m.le).mono fun _ h => h.1.trans h.2, ?_⟩
  have := (c.share.mul m.ratio).sub (m.tendsto_sub c.le)
  rw [mul_one, sub_zero] at this
  exact this.congr' (m.first.mono fun n o => by have := (Sys.over_sys.1 o).2.2; field_simp; ring)

theorem ideal (u) : (fam L u).IsSubsystem N' A' N 1 := m.isSubsystem (Varieties.Over.isSubsystem m.first)

theorem tendsto_dist (c : (fam L u).IsSubsystem N A C σ) {r : ℕ → ℝ} {ρ} (t : Tendsto (fun n => r n / exc (N' n) (A' n)) 𝒩 (𝓝 ρ)) (p : 0 < ρ) :
    Tendsto (fun n => dist (C n ⊓ A n) (C n ⊓ A' n) / r n) 𝒩 (𝓝 0) := by
  have : Tendsto (fun n => dist (C n ⊓ A n) (C n ⊓ A' n) / exc (N' n) (A' n)) 𝒩 (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) (c.le.mono fun n l => div_le_div_of_nonneg_right (by
      simpa [dist_eq_excess_add_excess, ← inf_assoc, l] using add_le_add (excess_inf_inf (C n) (N n ⊓ A n) (C n) (N n ⊓ A' n)) (excess_inf_inf (C n) (N n ⊓ A' n) (C n) (N n ⊓ A n)))
      (exc_nonneg ..)) m.kernel
  exact (zero_div ρ ▸ this.div t p.ne').congr' (m.second.mono fun n o => div_div_div_cancel_right₀ (Sys.over_sys.1 o).2.2.ne' ..)

theorem cls_eq (c : (fam L u).IsSubsystem N A C σ) (p : 0 < σ) (r : (fam L u).Rational fun n => sys (N' n) (A' n)) :
    (fam L u).cls (fun n => sys (C n) (A n)) = (fam L u).cls fun n => sys (C n) (A' n) := by
  have x := c.rational ((Varieties.incl_sys m.le r.over m.kernel m.share).rational m.first r) p
  have y := (m.isSubsystem c).rational r p
  have s := (m.isSubsystem c).share
  refine ((Varieties.incl_sys (.of_forall fun _ => le_rfl) y.over (m.tendsto_dist c s p) y.over.isSubsystem.share).cls_le x.over y).antisymm
    ((Varieties.incl_sys (.of_forall fun _ => le_rfl) x.over ?_ x.over.isSubsystem.share).cls_le y.over x)
  simp only [dist_comm]
  exact m.tendsto_dist c (by simpa [sub_div] using (m.tendsto_sub c.le).add s) p

variable (O : Origin K) (z : Centre K L) (B : Ball) (v : ℕ → ℕ) (c : (fam L u).IsSubsystem N A C σ)
include c

theorem overSub : L.OverSub fun n => subsystemClassMk (C n) (N n) (A' n) := by
  filter_upwards [Nagata.overSub m.first c, m.second, m.share.eventually_const_lt one_pos] with n a b p
  rw [SubsystemClass.over_subsystemClassMk] at a ⊢
  exact ⟨a.1, a.2.1, a.2.2.1, (Sys.over_sys.1 b).2.1, (exc_nonneg ..).lt_of_ne' fun e => by simp [e] at p⟩

theorem error_le : O.error z B v (fun n => subsystemClassMk (C n) (N' n) (A' n)) ≤ O.error z B v fun n => subsystemClassMk (C n) (N n) (A n) := by
  have x := Nagata.overSub m.first c
  have t := (m.ratio.mul (O.tendsto_error z B v x)).add m.kernel
  rw [one_mul, add_zero] at t
  refine le_of_tendsto_of_tendsto (O.tendsto_error z B v (Nagata.overSub m.second (m.isSubsystem c))) t ?_
  filter_upwards [x, m.overSub c, Nagata.overSub m.second (m.ideal u)] with n x y i
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀' (SubsystemClass.over_subsystemClassMk.1 i).2.2.2.2]
  grw [(Spot.share_between _ y i).1, Spot.share_move _ y x, excess_le_dist₂ (N n ⊓ A n) (N n ⊓ A' n) |>.trans' (excess_mono₃ le_rfl inf_le_right)]

theorem error_eq (g : O.error z B v (fun n => subsystemClassMk (N n) (N' n) (A' n)) = 1) :
    O.error z B v (fun n => subsystemClassMk (C n) (N n) (A n)) = O.error z B v fun n => subsystemClassMk (C n) (N' n) (A' n) := by
  rw [← O.error_between z B v (m.overSub c) (Nagata.overSub m.second (m.ideal u)) g]
  refine eq_of_forall_dist_le fun ε e => O.abs_error_sub_le z B v (Nagata.overSub m.first c) (m.overSub c) ?_
  filter_upwards [(m.tendsto_dist (u := u) (Varieties.Over.isSubsystem m.first) m.ratio one_pos).eventually_le_const e, m.first] with n h o
  exact (div_le_iff₀ (Sys.over_sys.1 o).2.2).1 h

end Move
end
end RankTwoForms.Nagata
