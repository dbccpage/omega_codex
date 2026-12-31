import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField

namespace SteinbergRankThree.Surface

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset _root_.SteinbergRankThree.Frame

open scoped BigOperators

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι : Type} [Finite ι] (S : Surface Ω G P)
  {L : ι → Frame Ω G P} {ψ : ι → Profile G} {s : Set P} {ε : ℝ}

theorem eventually_excess_iInf_special_le (f : ∀ i, S.Fits (L i) (ψ i)) (e : 0 < ε) : ∃ C, ∀ᶠ α in thin G, ∀ X, ∀ T ∈ S.frames,
    ε * exc T.space (⨅ (x) (_ : (⨅ y, rk (block L ψ y ⊓ X)) + 2 * ε ≤ rk (block L ψ x ⊓ X)), T.K x α) ≤ C / T.width * rk T.space := by
  have w i := (f i).toWide
  obtain ⟨C, lo⟩ := S.le_rk_diagonals_special f e
  obtain ⟨_, hi⟩ := S.rk_diagonals_inf w
  refine ⟨C, lo.mono fun α lo X T m => ?_⟩
  obtain ⟨A, c, o, l⟩ := Site.exists_large ((eventually_on X).and (eventually_all.2 fun i => Site.eventually_subset (L i).countable))
  obtain ⟨u, d⟩ := Site.exists_disjoint T.countable c
  have D i := d.symm.mono_right (l i)
  replace lo := lo _ (S.move_mem m u) D X (On.compl o d.symm) _ (ciInf_le (S.isMeet_block w X).bddBelow)
  replace hi := (div_le_iff₀ (Frame.rk_pos _)).1 (sub_nonneg.1 (hi _ (S.move_mem m u) D X (On.compl o d.symm)).1)
  rw [← (perm u).excess_hom_eq]
  simp only [move_space, move_K, move_width, Emb.rk_eq, Emb.map_iInf] at lo hi ⊢
  linarith

theorem exists_sample_block (f : ∀ i, S.Fits (L i) (ψ i)) (h : ∃ᶠ x in S.generic, x ∈ s) (e : 0 < ε) : ∃ (n : ℕ) (x : Fin (n + 1) → P),
    (∀ j, x j ∈ s) ∧ ∀ X, 𝔼 j, rk (block L ψ (x j) ⊓ X) ≤ (⨅ y, rk (block L ψ y ⊓ X)) + ε := by
  classical
  obtain ⟨θ, t, small⟩ := exists_pos_mul_lt e (2 + 2 * Nat.card (ι × Unit))
  obtain ⟨C, special⟩ := S.eventually_excess_iInf_special_le f t
  obtain ⟨T₁, m₁, -⟩ := S.exists_frame one_pos
  obtain ⟨α, special, z, fits⟩ := (special.and (thin_ne_zero.and (S.thin_fits m₁))).exists
  replace z := Divisor.area_pos.2 z
  obtain ⟨δ, p, w, grid⟩ := S.exists_grid fits.small
  obtain ⟨W, w₀, w₁, w₂, w₃⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop w).and ((eventually_ge_atTop (S.bound * α.peak)).and
    (eventually_ge_atTop (C / (θ * θ * δ * α.area)))))).exists
  obtain ⟨T, m, rfl⟩ := S.exists_frame w₀
  have u := T.unit_pos
  obtain ⟨n, x₀, many, l⟩ := grid T m w₁
  have n₀ : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) many
  obtain ⟨x, mem, move⟩ := S.exists_move_generic (T := fun _ : Fin n => T) (ψ := fun _ => α) (fun _ => ⟨m, w₂⟩) (fun _ => h) x₀ T.space
    (ε := T.unit * α.area * (θ * n)) (by positivity)
  simp only [pow_unit] at move
  suffices ∀ X, 𝔼 j, rk (block L ψ (x j) ⊓ X) ≤ (⨅ y, rk (block L ψ y ⊓ X)) + ε by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.cast_pos.1 n₀); exact ⟨n, x, mem, this⟩
  intro X
  specialize special X T m
  set c := ⨅ y, rk (block L ψ y ⊓ X)
  have c₀ : 0 ≤ c := Real.iInf_nonneg fun _ => rk_nonneg _
  set Q := ⨅ (x) (_ : c + 2 * θ ≤ rk (block L ψ x ⊓ X)), T.K x α
  grw [T.rk_space, (div_le_iff₀ (by positivity)).1 w₃, mul_div_cancel_left₀ _ w₀.ne'] at special
  replace special : exc T.space Q ≤ T.unit * α.area * (θ * n) := le_of_mul_le_mul_left (by grw [← many]; linarith) t
  let b j : ℝ := if c + 2 * θ ≤ rk (block L ψ (x j) ⊓ X) then 1 else 0
  have a j : exc (T.space ⊓ Q) (T.K (x j) α) ≤ T.unit * α.area * (1 - b j) := by
    by_cases k : c + 2 * θ ≤ rk (block L ψ (x j) ⊓ X)
    · rw [excess_eq_zero₂.2 (inf_le_right.trans (iInf₂_le (x j) k))]; simp [b, k]
    · simpa [b, k] using (excess_mono₃ (inf_le_left (b := Q)) le_rfl).trans (T.excess_space_le₂ (x j) α)
  replace a := excess_iInf_le_sum a (hasSum_fintype _)
  rw [← inf_univ_eq_iInf, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_one] at a
  have few : 𝔼 j, b j ≤ 2 * θ := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ n₀, ← mul_le_mul_iff_right₀ (mul_pos u z)]
    rw [excess_eq_rank_sub_rank_inf₂] at l
    linarith [excess_triangle₄ T.space (T.space ⊓ Q) (univ.inf fun j => T.K (x j) α), excess_inf_le₂ T.space T.space Q, excess_self₃ T.space,
      excess_eq_rank_sub_rank_inf₂ T.space (univ.inf fun j => T.K (x j) α)]
  have k j : rk (block L ψ (x j) ⊓ X) ≤ c + 2 * θ + Nat.card (ι × Unit) * b j := by
    unfold b; split_ifs <;> linarith [rk_le_card (block L ψ (x j) ⊓ X)]
  have := Fin.pos_iff_nonempty.1 (Nat.cast_pos.1 n₀)
  grw [expect_le_expect fun j _ => k j, expect_add_distrib, Fintype.expect_const, ← mul_expect, few]
  linarith

variable {S}

theorem Var.exists_sample (v : S.Var) {A : Ω.Sub ι} {Y} (a : v.Values A Y) (h : ∃ᶠ x in S.generic, x ∈ s) (e : 0 < ε) :
    ∃ (n : ℕ) (x : Fin (n + 1) → P), (∀ j, x j ∈ s) ∧ ∀ X, v.const X → |(𝔼 j, rk (X ⊔ Y (x j))) - rk (X ⊔ A)| ≤ ε := by
  obtain ⟨_, L, ψ, R, f, r, d, near⟩ := v.exists_expr_values a (ε := ε / 3) (by positivity)
  obtain ⟨n, x, mem, hi⟩ := S.exists_sample_block (fun i => (f i).2) (s := {x | _ ∧ _}) (h.and_eventually near) (ε := ε / 3) (by positivity)
  refine ⟨n, x, fun j => (mem j).1, fun X c => ?_⟩
  have w i := (f i).2.toWide
  have key {Z} (z : v.const Z) : (𝔼 j, rk (block L ψ (x j) ⊓ Z)) - rk (block L ψ v.pt ⊓ Z) ∈ Set.Icc 0 (ε / 3) :=
    ⟨sub_nonneg.2 (le_expect univ_nonempty fun _ _ => v.rk_block_inf_le (fun i => (f i).1) w z _), by
      linarith [hi Z, ciInf_le (S.isMeet_block w Z).bddBelow v.pt]⟩
  obtain ⟨R', r', eq⟩ : ∃ R' : Ω.Sub _, v.const R' ∧ ∀ B, X ⊔ R.relImage B = R'.relImage B :=
    ⟨(X.comap (.snd - .fst)).relComp R, Class.relComp _ (Class.comap _ c) r, fun B => by
      rw [relImage_relComp]; generalize R.relImage B = B; ext y
      simp only [mem_relImage, Lin.Sub.mem_sup, Lin.Sub.Rel]
      exact ⟨fun ⟨p, u, q, w, e⟩ => ⟨q, w, by simpa [← e, Pi.sub_def]⟩, fun ⟨q, w, u⟩ => ⟨y - q, by simpa using u, q, w, by simp⟩⟩⟩
  have lip (B B') : |rk (X ⊔ B) - rk (X ⊔ B')| ≤ dist B B' := (abs_rk_sub_le _ _).trans (by simpa using dist_sup_sup X B X B')
  have p := (abs_expect_le _ _).trans (expect_le univ_nonempty fun j _ => (lip _ _).trans (mem j).2.le)
  have q := (lip _ _).trans d.le
  simp only [eq, rk_relImage, expect_sub_distrib, expect_add_distrib, Fintype.expect_const, abs_le] at p q ⊢
  obtain ⟨_, _⟩ := key (Class.map _ (f := .fst) r')
  obtain ⟨_, _⟩ := key (Class.comap _ (f := .inl) r')
  constructor <;> linarith [p.1, p.2, q.1, q.2]

end SteinbergRankThree.Surface
