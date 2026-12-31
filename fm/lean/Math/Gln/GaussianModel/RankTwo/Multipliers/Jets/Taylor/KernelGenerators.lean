import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Basic
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Words
import Gln.GaussianModel.RankTwo.BaseChange.Values.Main

namespace RankTwoForms.Taylor
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Binomial

variable {K L : Ground} {E F : Sys (Fun K.k)} {δ : ℝ}

def Seed (E F : Sys (Fun K.k)) (δ : ℝ) : Prop := F.Over K.S.V.const K.S.V.field ∧ ∃ Y D C : (Fun K.k).Sub Unit,
  Indep Y D ∧ sys ⊤ Y = E ∧ sys ⊤ D = F ∧ K.S.V.const C ∧ dist (C ⊔ D) (Y ⊔ D) < δ / 4 * (F.rank * E.rank)

theorem Seed.map (h : Seed E F δ) (f : K.Hom L) : Seed ((Fun.map f.emb).sysMap E) ((Fun.map f.emb).sysMap F) δ := by
  obtain ⟨o, Y, D, C, i, rfl, rfl, c, d⟩ := h
  obtain ⟨S, T, -, -, s, y, t⟩ := i.exists_countable
  obtain ⟨C', rfl⟩ := (SitedFieldEmbedding.range_apply _).1 (K.S.const_eq ▸ c)
  exact ⟨Balls.over_map f o, _, _, Fun.map f.emb (Fun.const _ C'), On.indep ((Fun.map f.emb).on y) ((Fun.map f.emb).on t) s, by simp, by simp,
    Balls.map_const f.emb C' ▸ const_mem L _, by rwa [← Hom.map_sup, ← Hom.map_sup, Emb.dist_eq, SitedFieldEmbedding.rank_sysMap, SitedFieldEmbedding.rank_sysMap]⟩

theorem Seed.pos (h : Seed E F δ) : 0 < δ := by
  obtain ⟨-, Y, D, C, -, -, -, -, d⟩ := h
  linarith [pos_of_mul_pos_left (dist_nonneg.trans_lt d) (mul_nonneg F.rank_nonneg E.rank_nonneg)]

theorem exists_seed (O : Origin K) (s) (p : 0 < δ) : ∃ F, K.S.Fixed F ∧ Seed (O.prod s) F δ := by
  obtain ⟨Y, e⟩ := exists_kernel O s
  obtain ⟨-, y, ρ⟩ := Sys.over_sys.1 (e ▸ over_prod O s)
  obtain ⟨T, t, on⟩ := exists_on Y
  have id : Fun.map (.id K.k) = .id _ := by simp
  obtain ⟨A, P, a, flat, -, d, oa, h⟩ := K.S.exists_presents (f := .id _) (Y := fun _ : Unit => Y) (fun _ => SubField.sup_right ⟨Y, y, by simp [id]⟩) t
    (ε := δ * exc ⊤ Y / 32) (by positivity)
  obtain ⟨C, ⟨h, l⟩, -⟩ := h ()
  have near : rk A < 1 ∧ dist (Fun.const _ C ⊔ A) (Y ⊔ A) < δ / 4 * ((1 - rk A) * exc ⊤ Y) := by
    have f := flat.le C
    have q := sub_pos.2 flat.pos
    simp [id] at h
    refine ⟨flat.pos, ?_⟩
    rw [dist_eq_two_mul_excess, (On.indep on oa d).rk_sup]
    have := excess_sup_le₂ (Fun.const _ C) A (Y ⊔ A)
    rw [excess_eq_zero₂.2 (le_sup_right (b := A))] at this
    rw [sup_comm] at h
    rw [excess_eq_rank_sub_rank_inf₂ _ A, ← (Fun.const K.k).rk_eq C] at f
    rw [← (Fun.const K.k).rk_eq C] at l
    simp only [show exc ⊤ Y = 1 - rk Y by simp [excess_eq_rank_sub_rank_inf₂]] at h l f ρ ⊢
    linarith [mul_le_mul_of_nonneg_left l q.le, rk_sup_add_inf (Fun.const _ C) A, mul_pos q (mul_pos p ρ)]
  obtain ⟨D, ⟨r, near⟩, sub⟩ := mem_closure_iff.1 (K.S.dense a) {D | rk D < 1 ∧ dist (Fun.const _ C ⊔ A) (Y ⊔ A) + 2 * dist D A < δ / 4 * ((1 - rk D) * exc ⊤ Y)}
    ((isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))) (by simpa using near)
  obtain ⟨g, fix, off⟩ := exists_perm_off t (On.compl oa d) D
  have rank : exc ⊤ D = 1 - rk D := by simp [excess_eq_rank_sub_rank_inf₂]
  have f : K.S.Fixed (sys ⊤ D) := Surf.fixed_sys.2 ⟨Class.top _, sub.1, by linarith, by simpa using sub⟩
  refine ⟨_, f, f.over.exists.choose_spec, Y, perm g D, _, On.indep_compl on off, e, by simpa using sys_perm g ⊤ D, const_mem K C, ?_⟩
  have : dist (perm g D) A = dist D A := by simpa only [fix] using (perm g).dist_eq D A
  rw [← e, Sys.rank_sys, Sys.rank_sys, rank]
  linarith [dist_triangle4_right (Fun.const _ C ⊔ perm g D) (Y ⊔ perm g D) (Fun.const _ C ⊔ A) (Y ⊔ A), dist_sup_sup Y (perm g D) Y A,
    dist_sup_sup (Fun.const _ C) (perm g D) (Fun.const _ C) A, dist_self Y, dist_self (Fun.const _ C)]

end RankTwoForms.Taylor
