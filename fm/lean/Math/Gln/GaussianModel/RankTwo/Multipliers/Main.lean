import Gln.GaussianModel.RankTwo.Multipliers.Defs
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Descent
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.NefClasses
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Main
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence

namespace RankTwoForms
open GaussianFoundations Maass Filter Topology Surf Algebraicity₂ Label

namespace Label
variable {K F : Ground}

theorem tendsto_square {u G} (c : (K.scaled u).Converges G) (p : ∀ n, 0 < u n) (s : ℝ) : Tendsto (fun n => dot ((s * u n)⁻¹ • K.S.cls (G n)) ((s * u n)⁻¹ • K.S.cls (G n)))
    (hyperfilter ℕ) (𝓝 ((K.scaled u).dot ((K.scaled u).cls G) ((K.scaled u).cls G) / s ^ 2)) := by
  refine ((c.tendsto_dot c).div_const _).congr fun n => ?_
  have : (K.scaled u).unit n = u n := by simp [Nat.one_le_of_lt (p n)]
  rw [this, Varieties.dot_apply, dot_smul_left, dot_smul_right]
  exact (congrArg (· / _ / _) (K.S.dot_cls _ _).symm).trans (by ring)

theorem eventually_term (O : Origin K) (e : K.Hom F) {a D} {c : ℝ} (n : Nef (a, D)) (n' : Nef (a, -D)) (c0 : 0 < c) : ∃ C : ℕ, ∀ᶠ b : ℕ in atTop, ∃ ε > 0,
    ∀ (Q : Residue e) (γ), Nef γ → dist (Q.near.cl γ) (Q.far.cl (a, D)) ≤ ε → ∃ (P : F.S.SystemClass₂) (σ Λ : ℝ) (q : _),
      ‖P.2 - D‖ ≤ c ∧ 3 * ‖P‖ ≤ C ∧ 0 ≤ σ ∧ Λ ≤ b ^ C ∧ Nonempty (Term (Q.upow (tower q)) b Λ ((F.diag _).cl (σ • P))) := by
  let α : F.S.SystemClass₂ := (a + 1, D)
  obtain ⟨R, r⟩ := exists_nat_gt (3 * ‖α‖)
  have sq : 3 / 2 < dot α α := by
    have := And.intro n.norm_snd_sq_le (And.intro (n.fst_nonneg 0) (n.fst_nonneg 1))
    simp only [dot_self, α, Pi.add_apply, Pi.one_apply] at this ⊢
    linarith
  let U := {P : F.S.SystemClass₂ | 3 / 2 < dot P P ∧ 3 * ‖P‖ < R ∧ ‖P.2 - D‖ < c}
  have o : IsOpen U := by refine (isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and (isOpen_lt ?_ ?_)) <;> fun_prop
  obtain ⟨δ, δ0, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (o.mem_nhds (x := α) ⟨sq, r, by simpa [α]⟩)
  obtain ⟨B₀, small⟩ := O.eventually_small.exists
  classical
  obtain ⟨E, le, jets, C, C0, shared⟩ := ((eventually_ge_atTop B₀.members).and ((eventually_hasJets O).and (exists_shared O e n n' δ0))).exists
  let B : Ball := { B₀ with members := E }
  replace small : O.Small B := small.mono ⟨le, le_rfl⟩
  obtain ⟨k, k0, l, descends⟩ := exists_descends small jets C0
  have ge (x : ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x
  have w := Real.sqrt_pos.2 small.weight_pos
  use k * C * l + R
  filter_upwards [descends, (tendsto_pow_atTop (n := k) (by omega)).eventually shared, ge 100, ge (2 / √(O.weight B)), ge √(O.weight B), ge (O.degree B), ge R,
    eventually_ge_atTop (k * C * l), eventually_gt_atTop 0] with b descends ⟨ε, ε0, shared⟩ big heavy light deg bound price b0
  refine ⟨ε, ε0, fun Q γ nef near => ?_⟩
  obtain ⟨S⟩ := shared Q γ nef near
  obtain ⟨M, large, desc⟩ := descends Q.base S.top S.le_s S.converges S.norm S.variation
  have pow {m} (h : k * C * l ≤ m) : ((S.s ^ l : ℕ) : ℝ) ≤ b ^ m := by norm_cast; grw [S.s_le, ← pow_mul, ← pow_mul, ← mul_assoc]; exact Nat.pow_le_pow_right b0 h
  obtain ⟨P, m, σ, q, σ0, T⟩ := exists_term (U := U) small big ((div_le_iff₀ w).1 heavy) light deg S.top large
    ⟨mod_cast Nat.one_le_pow _ _ ((pow_pos b0 k).trans_le S.le_s), pow price⟩ (fun _ => (nef_cls _).smul (by positivity)) (tendsto_square S.converges S.pos S.s)
    (fun P m => ⟨m.1.le, by linarith [m.2.1]⟩) (S.far.mono fun n ⟨P, nef, m, h⟩ => ⟨P, ball (mem_closedBall_iff_norm.2 m), nef, by
      grw [norm_sub_rev, map_smul, h, one_div]; push_cast; gcongr; linarith⟩) desc
  exact ⟨P, σ, _, q, m.2.2.le, m.2.1.le.trans (mod_cast by omega), σ0, pow (by omega), T⟩

end Label

instance : Multipliers where
  out {K F} O e a D c n n' c0 := by
    obtain ⟨C, h⟩ := eventually_term O e n n' c0
    use 2 * C
    filter_upwards [(tendsto_nat_ceil_atTop.comp tendsto_inv_nhdsGT_zero).eventually h, tendsto_inv_nhdsGT_zero.eventually_ge_atTop 100, self_mem_nhdsWithin]
      with η ⟨ε, ε0, h⟩ big (η0 : 0 < η) β _ card
    refine ⟨ε, ε0, fun Q γ nef near => ?_⟩
    obtain ⟨P, σ, Λ, q, close, norm, σ0, price, ⟨T⟩⟩ := h Q γ nef near
    have le := Nat.le_ceil η⁻¹
    obtain ⟨j⟩ : Nonempty (β ↪ Fin ⌈η⁻¹⌉₊) := Function.Embedding.nonempty_of_card_le (by simpa using card.trans le)
    refine ⟨P.2, _, tower q, close, T.nonempty_labels (big.trans le) j σ0 (map_smul (F.diag _).prim σ P.2) ?_ (inv_le_of_inv_le₀ η0 le) (price.trans ?_)⟩
    · rw [norm_cl, norm_smul, Real.norm_of_nonneg σ0]; push_cast; nlinarith [mul_nonneg σ0 C.cast_nonneg]
    · rw [pow_mul]; gcongr
      exact (Nat.ceil_lt_add_one (inv_pos.2 η0).le).le.trans (by nlinarith)

end RankTwoForms
