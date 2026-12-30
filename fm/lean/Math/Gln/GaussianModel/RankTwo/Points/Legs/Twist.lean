import Gln.GaussianModel.RankTwo.Points.Legs.ScalingInvariantBalance
import Gln.GaussianModel.RankTwo.Points.Values.Symmetry

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Real

namespace Legs

theorem size_mirror (m : Member) : m.mirror.size = m.size := by
  simp [Member.size, Member.skew, add_comm, log_div, (m.pos _).ne', abs_sub_comm]

theorem size_mul_le (m u : Member) : (m * u).size ≤ m.size * u.size := by
  have := m.pos 0; have := m.pos 1; have := u.pos 0; have := u.pos 1
  have k : (m * u).skew ≤ m.skew + u.skew := by
    rw [Member.skew, Member.mul_scale, Member.mul_scale, mul_div_mul_comm, log_mul (by positivity) (by positivity)]; exact abs_add_le ..
  rw [Member.size, Member.size, Member.size, mul_mul_mul_comm]
  exact mul_le_mul (by simp; nlinarith) (by nlinarith [m.skew_nonneg, u.skew_nonneg]) (by linarith [(m * u).skew_nonneg]) (by positivity)

theorem total_mirror (s : Multiset Member) : Member.total (s.map Member.mirror) = Member.total s := by simp [Member.total, size_mirror]

theorem total_mul_le (s : Multiset Member) (u : Member) : Member.total (s.map (· * u)) ≤ Member.total s * u.size := by
  simpa [Member.total, Multiset.sum_map_mul_right] using Multiset.sum_map_le_sum_map (s := s) _ _ fun m _ => size_mul_le m u

end Legs

open Legs
variable {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {O X : Sys Ω} {m m' : Member} {σ η κ : ℝ}

theorem Symmetry.isPieceOf (ρ : Symmetry S) : IsPieceOf S.const O X → IsPieceOf S.const (ρ.emb.sysMap O) (ρ.emb.sysMap X) := by
  rintro ⟨C', C, N, A, c', c, l', l, rfl, rfl⟩
  exact ⟨ρ.emb C', ρ.emb C, ρ.emb N, ρ.emb A, (ρ.onto _).2 ⟨_, c', rfl⟩, (ρ.onto _).2 ⟨_, c, rfl⟩, by simpa, by simpa, by simp, by simp⟩

theorem _root_.RankTwoForms.GenericSurface.Completes.mirror (h : S.Completes m m' σ η O κ) : S.Completes m'.mirror m.mirror σ η (S.mirror.sysMap O) κ where
  «over» := S.over_mirror.2 h.over
  pos := h.pos
  piece := let ⟨s, p, r, d⟩ := h.piece
    ⟨s.map Member.mirror, S.mirror_prod ▸ (Symmetry.mirror S).isPieceOf p, by simpa [S.rank_prod] using r, fun i => Member.degree_mirror.trans_le (d _)⟩
  hull j k x y Λ l := by
    have := h.hull k j y x Λ l
    rw [← S.hull_mirror, mul_comm (k * m.scale 0), add_comm, map_mul, S.mirror_prod] at this
    simpa using this

theorem eventually_completes_act (u : Member) (e : 0 < η) : ∀ᶠ η' in 𝓝[>] 0, ∀ ⦃m m' σ O κ⦄, 0 < σ → S.Completes m m' σ η' O κ →
    S.Completes (m * u) (m' * u) σ η ((S.act u).sysMap O) (κ / (u.scale 0 * u.scale 1)) := by
  have small {c : ℝ} (p : 0 < c) : ∀ᶠ η' in 𝓝[>] 0, η' * c ≤ η ∧ ∀ {x}, x * c ≤ η⁻¹ → x ≤ η'⁻¹ := by
    filter_upwards [Ioc_mem_nhdsGT (div_pos e p), Ioc_mem_nhdsGT (mul_pos e p)] with _ x y
    exact ⟨(le_div_iff₀ p).1 x.2, fun l => ((le_div_iff₀ p).2 l).trans (by simpa only [mul_inv, div_eq_mul_inv] using inv_anti₀ y.1 y.2)⟩
  have p := u.pos 0; have q := u.pos 1
  filter_upwards [eventually_all.2 fun i => small (u.pos i), small (mul_pos p q)] with η' each both m m' σ O κ pos h
  obtain ⟨s, piece, r, d⟩ := h.piece
  have := h.pos
  refine ⟨S.over_act.2 h.over, by positivity, ⟨s.map (· * u), S.act_prod ▸ (Symmetry.act S u).isPieceOf piece, by simpa [S.rank_prod] using r,
    fun i => Member.degree_mul.trans_le ?_⟩, fun j k x y Λ l => ?_⟩
  · grw [← (each i).1, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (d i) (u.pos i).le
  obtain ⟨Λ, rfl⟩ := mul_right_surjective₀ (mul_pos p q).ne' Λ
  have H := h.hull j k ((each 0).2 (by rwa [mul_assoc, ← Member.mul_scale])) ((each 1).2 (by rwa [mul_assoc, ← Member.mul_scale])) Λ ⟨nonneg_of_mul_nonneg_left l.1 (mul_pos p q), both.2 l.2⟩
  rw [← S.hull_act (m := u), map_mul, S.act_prod, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate] at H
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right H (mul_pos p q).le).trans both.1)
  conv_rhs => rw [← abs_of_pos (mul_pos p q), ← abs_mul, sub_mul, min_mul_of_nonneg _ _ (mul_pos p q).le]
  simp only [Member.mul_scale]; congr 2 <;> field_simp

variable [Complete Ω] {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w : Weight Q.P} {plane : Q.P → Lattices.Lat}

namespace Sample

theorem Separates.twist (h : Q.Separates w plane) (ρ : Symmetry S) {C : ℝ} (p : 0 < C)
    (l : ∀ s, ∃ s', s'.map ρ.member = s ∧ Member.total s' ≤ Member.total s * C) : (Q.twist ρ).Separates w plane := fun U ε m e => by
  obtain ⟨s, t, J, sub, near⟩ := h m (lt_min e (div_pos e p))
  obtain ⟨s, rfl, l⟩ := l s
  exact ⟨s, l.trans ((le_div_iff₀ p).1 (le_min_iff.1 t).2), J, by simpa, by simpa using (le_min_iff.1 near).1⟩

theorem Separates.mirror (h : Q.Separates w plane) : (Q.twist (.mirror S)).Separates w plane :=
  h.twist _ one_pos fun s => ⟨s.map Member.mirror, by simp, by simp [total_mirror]⟩

theorem Separates.act (h : Q.Separates w plane) (u) : (Q.twist (.act S u)).Separates w plane :=
  h.twist _ u⁻¹.size_pos fun s => ⟨_, by simp, total_mul_le s _⟩

theorem Poised.mirror (h : Q.Poised w) (g : Q.IsGeneric w) : (Q.twist (.mirror S)).Poised w := fun c c' R ε e => by
  have eq (δ r j k) : (blocksAt c c' δ r j k).map Member.mirror = blocksAt c' c δ r k j := by simp [blocksAt, add_comm, -Member.mirror_of]
  refine (h c' c R e).imp fun η => .imp_right fun h σ s => (h σ s).mono fun δ h => h.mono fun r => .imp fun n => .imp_right fun h O κ o => ?_
  obtain ⟨M, m, h⟩ := h _ _ (by simpa only [map_mul, Member.mirror_ofLegs, Member.mirror_mirror] using o.mirror)
  exact ⟨M, (g.isLattice_twist _ (o.over.mul (S.over_prod _))).2 (by simpa [eq] using m), fun j k x y => by simpa [eq, mul_right_comm κ] using h k j y x⟩

theorem Poised.act (h : Q.Poised w) (g : Q.IsGeneric w) (a b) : (Q.twist (.act S (.ofLegs a b))).Poised w := fun c c' R ε e => by
  obtain ⟨η, pos, h⟩ := h (c * a) (c' * b) R (ε := min ε (ε * (a * b))) (by positivity)
  obtain ⟨η', act, pos⟩ := ((eventually_completes_act (S := S) (.ofLegs a b) pos).and self_mem_nhdsWithin).exists
  refine ⟨η', pos, fun σ s => (h σ s).mono fun δ h => h.mono fun r ⟨n, l, h⟩ => ⟨n, (le_min_iff.1 l).1, fun O κ o => ?_⟩⟩
  have eq (j k) : (blocksAt c c' δ r j k).map (· * .ofLegs a b) = blocksAt (c * a) (c' * b) δ r j k := by
    simp only [blocksAt, Multiset.map_add, Multiset.map_replicate, mul_assoc, Legs.ofLegs_mul]
  obtain ⟨M, m, h⟩ := h _ (κ / (a * b)) (by simpa only [mul_assoc, Legs.ofLegs_mul, Member.ofLegs_zero, Member.ofLegs_one] using act s o)
  refine ⟨M, (g.isLattice_twist _ (o.over.mul (S.over_prod _))).2 (by simpa [eq] using m), fun j k x y => ?_⟩
  have := o.pos; have := a.pos; have := b.pos
  simp only [plain_twist, Symmetry.act_member, eq]
  refine le_trans (le_of_eq (by congr 1; simp only [Leg.coe_mul]; field_simp)) ((h j k x y).trans (mul_le_mul_of_nonneg_right ?_ (w.nonneg fun _ => Samp.rank_nonneg ..)))
  grw [min_le_right]; exact le_of_eq (by field_simp)

end Sample
end RankTwoForms.Points
