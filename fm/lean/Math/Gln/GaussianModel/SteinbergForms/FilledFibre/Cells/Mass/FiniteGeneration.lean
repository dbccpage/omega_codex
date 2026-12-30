import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Levels
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.AlgebraicLevels

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Filter Set SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {T α : Type} {n : ℕ} [NeZero n] {U : Set T} {v : α → T → Cl} {φ : T → Pt n} {Ω : Set (Pt n)} {s : Stage}

theorem regular_of_affinoid (h : s.Affinoid Ω) (maps : MapsTo φ U Ω) (H : ∀ f, s.Analytic Ω f → ∀ ε > 0, ∃ g, s.Analytic Ω g ∧ (fun t => g (φ t)) ∈ regular U v ∧
    ∀ z ∈ Ω, ‖f z - g z‖₊ ≤ ε) : ∀ᶠ t in atTop, ∀ f, s.Analytic Ω f → (fun t => f (φ t)) ∈ closed U (polysIn v t) := by
  obtain ⟨A, M⟩ := h.exists_model
  obtain ⟨c, c₀, dense⟩ := M.dense
  obtain ⟨G, gen⟩ := M.fg
  have (f : G) : ∀ᶠ t in atTop, ∃ e ∈ Rigid.near Ω A, (fun t => f.1 (φ t) - ℓ * e (φ t)) ∈ closed U (polysIn v t) := by
    have a := M.mem.1 (M.le_hull (gen.le (Algebra.subset_adjoin f.2)))
    obtain ⟨g, b, r, l⟩ := H _ a _ (div_pos c₀ ell_pos)
    exact Eventually.mono r fun t r => ⟨_, dense _ (M.mem.2 ((Stage.Analytic.const (inv_mem (natCast_mem _ ℓ))).mul (a.sub b))) fun z m => by
      simpa using (le_div_iff₀' ell_pos).1 (l z m), by simpa using r⟩
  filter_upwards [eventually_all.2 this, eventually_ge_atTop (s.1, ∅)] with t start le f a
  have const (c) (m : c ∈ s.1) : (fun _ => c) ∈ closed U (polysIn v t) := algebraMap_mem _ (⟨c, le.1 m⟩ : t.1.field)
  have step (f) (m : f ∈ A) : ∃ e ∈ Rigid.near Ω A, (fun t => f (φ t) - ℓ * e (φ t)) ∈ closed U (polysIn v t) := by
    replace m := gen.ge m
    induction m using Algebra.adjoin_induction with
    | mem f m => exact start ⟨f, m⟩
    | algebraMap c => exact ⟨0, zero_mem _, by simpa using const c c.2.1⟩
    | add _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, add_mem a.1 b.1, closed.congr (add_mem a.2 b.2) fun _ _ => by simp only [Pi.add_apply]; ring⟩
    | mul f g i j a b =>
      obtain ⟨⟨d, a, x⟩, e, b, y⟩ := And.intro a b
      exact ⟨_, sub_mem (add_mem (mul_mem a (M.le_near (gen.le j))) (mul_mem b (M.le_near (gen.le i)))) (mul_mem (natCast_mem _ ℓ) (mul_mem a b)),
        closed.congr (mul_mem x y) fun _ _ => by simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.natCast_apply]; ring⟩
  have all (N : ℕ) (f) (m : f ∈ Rigid.near Ω A) : ∃ g ∈ closed U (polysIn v t), ∀ x ∈ U, ‖g x - f (φ x)‖ ≤ (ℓ : ℝ)⁻¹ ^ N := by
    induction N generalizing f with
    | zero => exact ⟨0, zero_mem _, fun x o => by simpa using show ‖f (φ x)‖ ≤ 1 from Rigid.uniformLimits_le_integralFunctions M.le m _ (maps o)⟩
    | succ N ih =>
      obtain ⟨F, i, l⟩ := m.2 _ (pow_pos Rigid.inv_ell_pos (N + 1))
      obtain ⟨e, i, a⟩ := step F i
      obtain ⟨g, b, k⟩ := ih e i
      refine ⟨_, add_mem a (mul_mem (const ℓ (natCast_mem _ _)) b), fun x o => near_trans (y := F (φ x)) ?_ ((norm_sub_rev ..).trans_le (l _ (maps o)))⟩
      convert norm_mul_le_of_le (k x o) norm_ell.le using 2
      exacts [by simp only [Pi.add_apply, Pi.mul_apply]; ring, pow_succ ..]
  obtain ⟨B, b⟩ := a.exists_le
  obtain ⟨N, l⟩ := (Rigid.eventually_pow_lt Rigid.inv_ell_lt B c₀).exists
  have m := dense _ (M.mem.2 ((Stage.Analytic.const (pow_mem (natCast_mem _ ℓ) N)).mul a)) fun z m => by grw [← l, ← b z m]; simp
  exact closed.congr (mul_mem (const _ (inv_mem (pow_mem (natCast_mem _ ℓ) N))) (closed.of_near fun ε p => (exists_pow_lt_of_lt_one p Local.inv_p_lt).elim fun N l =>
    (all N _ m).imp fun _ => .imp_right fun k x o => (k x o).trans l.le)) (by simp)

end SteinbergForms.Filling.Cells.Mass
