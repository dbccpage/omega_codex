import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.TruncatedHeightLoad
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.LoadTests

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf

variable {L M N : Ground} {α : M.S.SystemClass₂} {ε K : ℝ}

def Amplifies (ε C u : ℝ) (γ : N.S.SystemClass₂) (G : (Fun N.k).Sub Unit) : Prop := N.S.V.Subsheaf G ∧ ∀ (B : Ground) (f : N.Hom B) α, Nef α →
  dot α (f.cl (N.S.poles G)) ≤ u * (dot α (f.cl γ) + ε * ‖α‖) ∧ u * (dot α (f.cl γ) - ε * ‖α‖) ≤ B.S.trunc α (C * u * ‖α‖) (Fun.map f.emb G)

structure Gauges (α : M.S.SystemClass₂) (ε K C u φ : ℝ) (Y : (Fun M.k).Sub Unit) : Prop where
  lower : M.S.trunc α (K * u) Y ≤ u * φ
  upper {X} : M.S.V.Subsheaf X → u * φ ≤ dot α (M.S.poles X) + ε * ‖M.S.poles X‖ + C * u * dist X Y + ε * u

theorem exists_gauge (d : L.Hom M) (a : Nef α) (e : 0 < ε) (k : 0 < K) : ∃ C ≥ K, ∀ᶠ u in atTop, ∀ {κ : Type} [Finite κ] {R : (Fun L.k).Sub κ} (g) {U : Set Site},
    L.S.V.field R → U.Countable → ∃ (φ : _) (P : Set Site), Testable d φ ∧ P.Countable ∧ Disjoint U P ∧
      ∀ p : Spot M κ, On Pᶜ p.b → Gauges (p.f.cl α) ε K C u (φ p) ((p.restrict d).formula R g) := by
  obtain ⟨C, c, h⟩ := exists_meter a e
  obtain ⟨η, e', small⟩ := exists_pos_mul_lt e (4 * K)
  refine ⟨(C + 1) * K, le_mul_of_one_le_left k.le (by linarith), ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop k).eventually (h η e'), eventually_gt_atTop 0] with u ⟨m, norm, h⟩ u0 κ _ R g U r count
  obtain ⟨δ, d0, tiny⟩ := exists_pos_mul_lt (mul_pos e u0) (4 * m.c)
  obtain ⟨φ, P, t, count, off, near⟩ := exists_testable d m.isOver r g count m.a_pos m.Λ_pos d0
  have := m.c_nonneg
  refine ⟨_, P, (((t.mul this).add (testable_rk d r g m.c')).add (.const (ε * u / 2 - m.c'))).mul (inv_nonneg.2 u0.le), count, off, fun p o => ?_⟩
  have y := (p.restrict d).field_formula r g
  obtain ⟨lo, hi⟩ := abs_le.1 (near p o)
  generalize (p.restrict d).formula R g = Y at *
  simp only [id, TruncatedHeightData.val] at h norm
  refine ⟨?_, fun {X} x => ?_⟩ <;> rw [mul_inv_cancel_left₀ u0.ne']
  · linear_combination (h p.f Y).1 y + m.c * lo + tiny.le / 4 + u / 4 * small.le
  · have l := m.val_le p.f y x.1
    rw [TruncatedHeightData.val, TruncatedHeightData.val, dist_comm] at l
    linear_combination (h p.f X).2 x + m.c * hi + l + dist X Y * norm + tiny.le / 4 + u / 4 * small.le + K * u * dist_nonneg (x := X) (y := Y)

theorem Gauges.abs_sub_le {C C' u φ Y γ G} (h : Gauges α ε K C u φ Y) (g : Amplifies ε C' u γ G) (f : N.Hom M) (a : Nef α) (u0 : 0 < u) (e : 0 ≤ ε) (e1 : ε ≤ 1)
    (c : 0 ≤ C') (k : C' * ‖α‖ ≤ K) (k' : K ≤ C) (near : C * dist (Fun.map f.emb G) Y ≤ ε) : |φ - dot α (f.cl γ)| ≤ ε * (‖α‖ + 2 * ‖γ‖ + 3) := by
  obtain ⟨hi, lo⟩ := g.2 M f α a
  refine abs_sub_le_iff.2 ⟨le_of_mul_le_mul_left ?_ u0, le_of_mul_le_mul_left ?_ u0⟩
  · have p := h.upper (f.change.subsheaf g.1)
    rw [← f.change.cl_poles g.1] at p
    have q := (dot_one_mem (f.change.nef (nef_poles G))).1.trans (g.2 M f _ (M.S.nef_rulings zero_le_one)).1
    have r i : γ.1 i ≤ ‖γ‖ := (le_abs_self _).trans ((norm_le_pi_norm γ.1 i).trans (norm_fst_le γ))
    simp only [dot_rulings_left, Pi.one_apply, IsChange.cl_fst, show ‖((1, 0) : M.S.SystemClass₂)‖ = 1 by simp] at q
    linear_combination p + hi + ε * q + u * near + ε * u * (r 0 + r 1 + e1)
  · have p : M.S.trunc α (C' * u * ‖α‖) Y ≤ M.S.trunc α (K * u) Y :=
      le_ciInf fun X => (trunc_le a (by positivity) X.2 Y).trans (by linear_combination u * dist X.1 Y * k)
    have z : 0 ≤ u * ε * (2 * ‖γ‖ + 2) := by positivity
    linear_combination lo + trunc_le_add a (u := C' * u * ‖α‖) (by positivity) (Fun.map f.emb G) Y + p + h.lower + u * dist (Fun.map f.emb G) Y * (k + k') + u * near + z

end RankTwoForms.Algebraicity₂.Gauss
