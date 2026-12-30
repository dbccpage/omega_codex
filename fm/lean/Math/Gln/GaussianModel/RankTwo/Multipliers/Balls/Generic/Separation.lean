import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.HullComparison
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.FlagProduct
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.IndependentConditions
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.NefClasses
import Gln.GaussianModel.RankTwo.BaseChange.Values.IndependentPoints

noncomputable section
namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Surf Finset Filter Topology

variable {K : Ground} (O : Origin K)

def Separated (B : Ball) : Prop := ∀ η > 0, ∃ Q, ∀ (L : Ground) (f : K.Hom L) (z : Fin Q → Centre K L), (∀ i, (z i).toHom = f) →
  K.S.Independent f.emb f.emb.range (fun i => (z i).value) → ∀ᶠ n : ℕ in atTop, ∀ (α : L.S.SystemClass₂) (a : Fin Q → _), Nef α → 0 < dot α (1, 0) →
    (∀ i, 0 ≼ a i) → (∀ i, Nef (α - a i)) → ∑ i, a i ≼ α → ∃ i, dot (α - a i) (L.S.div (O.ideal (z i) B n)) ≤ η * n * dot α (1, 0)

theorem corank_inf {k : Lin} [Ranked k] {α : Type} (s : Finset α) (X : α → k.Sub Unit) : 1 - rk (s.inf X) ≤ ∑ i ∈ s, (1 - rk (X i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [inf_cons, sum_cons]; linarith [rk_sup_add_inf (X i) (s.inf X), rk_le_one (X i ⊔ s.inf X)]

theorem eventually_separated : ∀ᶠ B in atTop, Separated O B := by
  obtain ⟨W, m, ρ, w, m0, r1, levels⟩ := exists_levels O
  obtain ⟨δ, d0, ed⟩ : ∃ δ : ℝ, 0 < δ ∧ (8 * m : ℝ)⁻¹ = 9 * δ := ⟨(8 * m : ℝ)⁻¹ / 9, by positivity, by ring⟩
  obtain ⟨p, small, p0⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).eventually (ge_mem_nhds (show 0 < δ / (24 * m) by positivity))).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨ε, e0, ee⟩ : ∃ ε : ℝ, 0 < ε ∧ δ = 8 * m * p * ε := ⟨δ / (8 * m * p), by positivity, by field_simp⟩
  have q2 : (2 : ℝ) ≤ 2 ^ p := le_self_pow₀ one_le_two p0.ne'
  replace small : 3 / (2 ^ p - 1) ≤ 2 * ε := by
    rw [ee] at small; field_simp at small
    rw [div_le_iff₀ (by linarith)]; nlinarith
  filter_upwards [eventually_all.2 fun j => O.eventually_localShare_gauss (w j) e0] with B gauss η η0
  have t : Tendsto (fun J : ℕ => (2 : ℝ) ^ (p * J)) atTop atTop := by simpa [pow_mul] using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le q2)
  obtain ⟨J, j3, u1, u2⟩ := ((eventually_ge_atTop 3).and (((t.const_mul_atTop d0).eventually_ge_atTop 2).and
    ((t.const_mul_atTop (mul_pos d0 η0)).eventually_gt_atTop (10 * m)))).exists
  refine ⟨(2 ^ (p * J)) ^ 31, fun L f z base ind => ?_⟩
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun i => gauss j (z i) _ (mul_pos e0 η0), eventually_gt_atTop 0] with n gauss n0 α a nef deg pos rest sum
  by_contra! lo
  obtain ⟨l, len, mem, fixed, low, hull⟩ := levels (p * J) (j3.trans (Nat.le_mul_of_pos_left _ p0)) n n0
  have card : (Fintype.card (Fin ((2 ^ (p * J)) ^ 31)) : ℝ) = (2 ^ (p * J)) ^ 31 := by simp
  have eu := (pow_mul (2 : ℝ) p J).symm; have u3 : (1 : ℝ) ≤ 2 ^ (p * J) := one_le_pow₀ one_le_two
  rw [pow_right_comm] at low hull
  generalize (2 : ℝ) ^ (p * J) = u at u1 u2 u3 card eu low hull
  obtain ⟨T, ct, on⟩ := exists_on_family l.get
  obtain ⟨g, c, -⟩ := exists_copies (Fin l.length) Set.countable_empty ct ct (Set.empty_disjoint _)
  obtain ⟨A, ea⟩ : ∃ A, univ.sup (fun i => perm (g i) (l.get i)) = A := ⟨_, rfl⟩
  have e : (l.map (sys ⊤)).prod = sys ⊤ A := by
    have := prod_sys (N := fun i => perm (g i) ⊤) c.pairwise (by simp) (fun i => On.image (on i) (g i)) univ
    simp only [sys_perm, ea] at this
    simpa using this
  rw [e] at fixed low hull
  have steady (i) : Steady (g · '' T) (fun j => perm (g j) (l.get j)) (z i) (L.S.exact (α - a i) (O.ideal (z i) B n)) (2 ^ p) (4 * ε) := by
    have mem (j) := mem _ (l.get_mem j)
    refine ⟨by linarith, c.pairwise, fun _ => ct.image _, fun j => On.image (on j) _, fun j => by simpa using (mem j).1.1.1, fun j => by simpa using (mem j).1.2, fun j => ?_⟩
    obtain ⟨⟨s, r⟩, k, d, ld, G⟩ := mem j
    have x : K.S.Fixed (sys ⊤ (l.get j)) := fixed_sys.2 ⟨Class.top _, s.1, by simp [exc] at r ⊢; linarith, by rwa [top_inf_eq]⟩
    have h := (gauss k i d ld ρ r1 _ G).dot (rest i)
    rw [(O.isIdeal ..).isExact (rest i) ((z i).fixed_vanishing x), ← sys_perm (g j), Lax.map_top, (z i).vanishing_sys (Class.top _) (K.S.V.field.perm_mem _ s.1),
      top_inf_eq, Lax.map_top, dot_add_right, dot_smul_right, dot_smul_right] at h
    have b : dot (α - a i) (1, 0) ≤ dot α (1, 0) := by have := (pos i).fst; simp at this ⊢; linarith [this.1, this.2]
    refine (add_le_add (le_of_mul_le_mul_right ?_ (lt_trans (by positivity) (lo i)) : _ ≤ 2 * ε) small).trans (by linarith)
    unfold shareOf; linear_combination h + ε * η * n * b + ε * (lo i).le
  have loss : Fintype.card (Fin l.length) * (4 * ε) ≤ J * δ := by simp [len, ee]; linarith
  have u0 : 0 < u := by positivity
  have inv : u⁻¹ ≤ δ := by rw [inv_le_iff_one_le_mul₀ u0]; linarith
  choose X range corank share using fun i => (steady i).exists_small u0 (by omega) loss
  rw [ea] at corank share
  have a0 := sub_nonneg.2 (rk_le_one A)
  have fa : Fun.sys f.emb.toPoint (sys ⊤ A) = sys ⊤ (Fun.map f.emb A) := by simp [Sys.map_sys]
  have := count (X := fun i => Fun.const _ (X i)) (c := 2 * δ) (P := 2 * (m * u ^ 30 * n) * dot α (1, 0)) (fa ▸ f.change.fixed fixed) (fun _ => const_mem _)
    (fun i => O.isIdeal (z i) B n) nef pos rest sum (by positivity) (by positivity) (by positivity) (by grw [card, ← le_self_pow₀ u3 (by simp)]; linarith) ?_
    (fun i => base i ▸ (share i).trans (by linarith)) (fun s i out => ?_) fun i => (lo i).le
  · rw [card] at this
    exact this.not_gt (by linear_combination 2 * u ^ 30 * n * dot α (1, 0) * u2)
  · have := nef.fst_nonneg 0; have := nef.fst_nonneg 1
    grw [nef.dot_le (nef_cls _), ← fa, ← f.change.cl_cls fixed, IsChange.cl_fst, low, low]
    simp; linarith
  have gen := ind.generic le_rfl s out
  rw [← base i] at gen
  have := (steady i).hull_le (u := u ^ 33) (σ := 2 * δ) (X := s.inf X) (by positivity) (by omega) loss gen
    (Class.finsetInf _ fun j k => SubField.sup_right (SubField.mem_iSup j (SubField.mem_iSup k (range j)))) (by
      grw [corank_inf, sum_le_sum fun j _ => corank j, sum_const, nsmul_eq_mul, card_le_univ s, card, eu, ea, inv]; linarith)
  rw [ea, eu, ← pow_succ] at this
  replace this := hull.trans this
  rw [div_eq_inv_mul, ed, mul_le_mul_iff_left₀ (by positivity), shareOf, base i, Hom.map_finsetInf] at this
  linarith

end RankTwoForms.Balls
