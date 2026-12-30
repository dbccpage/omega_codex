import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.LayerSumBound

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {B N Q : Amb K P} {U U' : Set Site} {A X : K.Mod Unit} {ν : Numbers}
  {e m : ℝ} {j k : Bool}

def Multiples (𝒦 : Kit K P) (ν : Numbers) (e : ℝ) (k : Bool) (B : Amb K P) (U : Set Site) (A : K.Mod Unit) : Prop := ∃ N L M S g,
  N * L * M = B ∧ (N * L).source * g = A ∧ 𝒦.Divisor ν.Θ e M S g ∧ (∀ i, N.deg i = ν.ε) ∧ 𝒦.Late N ∧ 𝒦.Plain L ∧ Disjoint N.sites L.sites ∧
  Disjoint (N * L).sites S ∧ (N * L).sites ∪ S ⊆ U ∧ L.deg k = ν.d ∧ L.deg (!k) = ν.n ∧ N.gen = 2 ∧ L.gen = 1 ∧ M.gen = 1

theorem _root_.RankTwoForms.Lift.Numbers.Ordered.bounds (h : ν.Ordered) : 2 ≤ ν.Θ ∧ 0 < ν.ε ∧ ν.ε ≤ 1 ∧ 9 * ν.Θ ≤ ν.d ∧ ν.d ≤ ν.n ∧ 2 * ν.n ≤ ν.A := by
  have d : 9 * ν.Θ ≤ ν.d := le_trans (by rw [Numbers.m, Numbers.θ]; nlinarith [h.two_le]) h.m_le
  exact ⟨h.two_le, (inv_pos.2 (by linarith [h.two_le])).trans_le h.ε_mem.1, h.ε_mem.2, d, h.d_le, h.n_le⟩

namespace Multiples

variable (h : 𝒦.Multiples ν e k B U A)

include h

theorem facts : 𝒦.Late B ∧ B.gen = 2 ∧ B.sites ⊆ U ∧ Lies U A ∧ A ≤ B.source := by
  obtain ⟨N, L, M, S, g, rfl, rfl, ⟨_, -, _, _, _, -⟩, -, _, _, _, _, _, -, -, _⟩ := h
  amb

theorem mul (Q : Amb K P) (U') (q : Q.IsConst := by amb) (d : Disjoint U Q.sites := by sites) (l : U ∪ Q.sites ⊆ U' := by sites) :
    𝒦.Multiples ν e k (B * Q) U' (A * Q.source) := by
  obtain ⟨N, L, M, S, g, rfl, rfl, u, deg, _, _, _, _, _, _, _, _, _, _⟩ := h
  exact ⟨N * Q, L, M, S, g, by ac_rfl, by simp only [Amb.mul_source]; ac_rfl, u, by simp [deg, q.deg], by amb⟩

theorem le_dim (o : ν.Ordered) (s : 𝒦.Scale m) (size : B.size ≤ 𝒦.H) : ν.Θ * (ν.ε + ν.d) * (ν.ε + ν.n) ≤ 𝒦.dim B ν.Θ A + 1 := by
  obtain ⟨N, L, M, S, g, rfl, rfl, ⟨_, -, _, _, _, -, points, -⟩, deg, _, _, _, _, _, d, n, _⟩ := h
  have := o.bounds
  have f : 𝒦.Frame (N * L) := by amb
  have df : M.deficit 𝒦.w ν.Θ g ≤ 𝒦.H ^ 9 * 𝒦.η :=
    (Amb.deficit_mono (N := M) (t := 𝒦.H) _ (by degs) (le_refl g)).trans (by rw [M.deficit_eq]; linarith only [points])
  have key := 𝒦.share_le_dim (N * L) M ν.Θ g
  have := mul_le_mul (show (N * L).vol ≤ 𝒦.H ^ 2 by linarith only [f.vol_le]) df (M.deficit_nonneg _ ν.Θ g) (by positivity)
  rw [Amb.mul_vol N L k, deg, deg, d, n] at key this
  rw [M.deficit_eq] at this
  linarith only [key, this, s.tiny 2, s.tiny 11]

theorem branch (o : ν.Ordered) (s : 𝒦.Scale m) (hA : ν.A ≤ m) (p : 𝒦.LiesInModPowOnPage ν.Θ j B A X) : 𝒦.Branch ν.Θ e m (ν.ε + ν.d) j k B U X := by
  obtain ⟨N, L, M, S, g, rfl, rfl, u, deg, _, _, _, _, _, d, _⟩ := h
  have := o.bounds
  have thin := s.thin (Θ := ν.Θ) (N := N * L) (by degs) (by amb) (by degs) k
  rw [Amb.mul_deg, deg, d] at thin
  exact ⟨_, _, M, S, g, 0, rfl, u, thin, p, by simp, by amb, by degs, by degs, ‹_›, ‹_›, fun i => by rcases i.eq_or_eq_not k with rfl | rfl <;> degs⟩

theorem branch_cut (o : ν.Ordered) (s : 𝒦.Scale m) (hA : ν.A ≤ m) (G : 𝒦.Cut k ν.A ν.d) (p : 𝒦.LiesInModPowOnPage ν.Θ j (B * G.Q) (A * G.Γ) X)
    (sol : (B * G.V).share 𝒦.w ν.Θ X ≤ 𝒦.η) (d : Disjoint U G.Q.sites) (l : U ∪ G.Q.sites ⊆ U') : 𝒦.Branch ν.Θ e m ν.ε j k (B * G.Q) U' X := by
  obtain ⟨N, L, M, S, g, rfl, rfl, u, deg, n, pl, dis, _, _, hd, _⟩ := h
  have := o.bounds
  have := s.room
  have q := (G.isMatrix (e := by linarith [s.tiny 2])).const
  have thin := s.thin_cut (Θ := ν.Θ) (by degs) G (by degs) hA n (by degs) pl (by degs) hd dis (by sites)
  rw [deg] at thin
  refine ⟨_, _, M, S, g, _, mul_right_comm .., u, thin, by rwa [Amb.mul_source _ G.Q, mul_right_comm _ _ g], ?_, by amb, by degs, by degs, by sites,
    by sites, fun i => by rcases i.eq_or_eq_not k with rfl | rfl <;> degs⟩
  grw [mul_right_comm _ G.V, sol, s.error_le_one 2]

end Multiples

namespace Data

theorem Equation.amb_plain_sites_gen_deg {G i} (u : 𝒦.Equation ν G i) :
    𝒦.Plain u.amb ∧ u.amb.sites ⊆ u.S ∧ Disjoint (u.S ∪ u.T) G.Q.sites ∧ u.amb.gen = 1 ∧ u.amb.deg i = ν.n ∧ u.amb.deg (!i) = ν.d := by
  have := u.apart
  have := u.apart'
  exact ⟨u.late.plain.mul u.plain u.disjoint, u.subset, by sites, by simp [u.gen, u.gen'], u.deg, u.deg'⟩

namespace TwistedBlockData

variable (r : 𝒦.TwistedBlockData ν)

theorem deg_amb_eq_add (i) : (r.p.amb r.N).deg i = ν.ε + ν.n + ν.d := by
  obtain ⟨-, -, -, -, a, b⟩ := (r.p.u true).amb_plain_sites_gen_deg
  obtain ⟨-, -, -, -, c, d⟩ := (r.p.u false).amb_plain_sites_gen_deg
  rw [Amb.mul_deg, Amb.mul_deg, Amb.mul_deg, Amb.const_deg, r.deg]
  cases i <;> simp only [Bool.not_true, Bool.not_false] at b d <;> linarith

theorem size_ambient_le_two_mul_add : (r.p.amb r.N).size ≤ 2 * (ν.ε + ν.n + ν.d) + 27 := by
  have : (r.p.amb r.N).count ≤ 27 := (add_le_add (add_le_add r.count (r.p.u true).count) (r.p.u false).count :)
  rw [Amb.size_eq, Amb.tot_def, r.deg_amb_eq_add, r.deg_amb_eq_add, two_mul]
  exact add_le_add le_rfl (mod_cast this)

theorem multiples (h : r.p.Matched e) (q : r.p.G.Q.IsConst) (k) : 𝒦.Multiples ν e k (r.p.amb r.N) r.S (r.p.multiples r.N k) := by
  obtain ⟨_, _, _, _, _, _⟩ := (r.p.u k).amb_plain_sites_gen_deg
  obtain ⟨pl, _, _, g, n, d⟩ := (r.p.u !k).amb_plain_sites_gen_deg
  have _ : Disjoint ((r.p.u k).S ∪ (r.p.u k).T) ((r.p.u !k).S ∪ (r.p.u !k).T) := by cases k; exacts [r.p.disjoint.symm, r.p.disjoint]
  have l (i) : (r.p.u i).S ∪ (r.p.u i).T ∪ r.p.G.Q.sites ⊆ r.p.sites := by cases i <;> sites
  have := l k
  have := l !k
  have := r.disjoint
  have := r.subset
  exact ⟨r.N, (r.p.u !k).amb, _, _, _, by rw [← mul_assoc _ (r.p.u k).amb]; cases k; exacts [rfl, congr($(mul_right_comm ..) * _)], rfl,
    h.divisor k, r.deg, r.late, pl, by sites, by sites, by sites, by rwa [Bool.not_not] at d, n, r.gen, g, by degs⟩

end TwistedBlockData

end Data

end RankTwoForms.Lift.Kit
