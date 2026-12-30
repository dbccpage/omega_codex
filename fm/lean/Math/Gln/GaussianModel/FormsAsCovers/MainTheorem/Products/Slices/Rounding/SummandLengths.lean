import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.ExtremalSlices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.NearlyIsomorphicPairs

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage First
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d q : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g : Point} {U : Setup F}
  {τ : ι → Transport.Test H} {C : ℝ} {K : Rounding F.first} {K' : Rounding F.second} {b : Bounds d} {π : ∀ n, Shifted (E.M n) 0}

theorem test_smooth {𝒟 : Family E} {I} {N Z : E.Sub} (s : 𝒟.Suits U q) (one : 1 ≤ g .slow) (bounds : F.Bounds (grid q 1 1 1) τ C) (h : 𝒟.Def g I) (smooth : Z.IsSmooth g)
    (n : E.plain.Def g (principal N)) (same : ∀ e, Agree (g + e) (principal Z) (principal N)) (spans : ∀ e, Agree (g + e) (𝒟.span e I) (principal N)) :
    I.test τ q g = test τ (grid q 1 1 1) g Z := by
  have a e := (spans e).trans (same e).symm
  have le o e A : exc (g + o) A (𝒟.span o I) ≤ (d + 1) * exc (g + o + e) (span e A) (𝒟.span e (𝒟.span o I)) := by
    rw [(Agree.refl A).exc (a o), (Agree.refl _).exc ((agree_twice s.fine h o e).symm.trans ((add_assoc g o e).symm ▸ a _))]
    exact excess_principal_le_of_smooth (smooth_add smooth o) e A
  have shut := s.defect_le_of_isShut one (e := 0) ⟨h, fun b _ A _ _ _ => by
    rw [add_zero, inv_mul_le_iff₀ (by positivity)]
    exact (le _ (Dir.one.by 1) A).trans (mul_le_mul (by linarith [d.cast_nonneg (α := ℝ)]) (excess_mono₂ le_sup_left le_rfl _) (excess_nonneg₃ ..) (by positivity)),
    fun _ _ => kernel_le_of (Λ := d + 1) s.fine (h.span s.fine (grid_flat ..)) rfl (by positivity) fun A => (le _ _ A).trans (add_zero _).ge⟩
  have p := approx_spec (s.fine.plain h)
  have tame := n.isTame (Family.isFine_plain E)
  rw [Union.large_principal, frequently_pure] at tame
  have near : Tendsto (fun k => apart (grid q 1 1 1) g (approx g I k) Z) atTop (𝓝 0) :=
    sum_const_zero (M := ℝ) (s := F.wideBox (grid q 1 1 1)) ▸ tendsto_finsetSum _ fun o _ => (p.tends o).congr ((agree_bare s.fine h o).trans (a o)).gap
  have eq : I.spanIrregularity q g = quotientIrregularity (grid q 1 1 1) g Z := by
    refine ((tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (mul_zero (F.cost (grid q 1 1 1) : ℝ) ▸ near.const_mul _))).mono_left
      Nat.hyperfilter_le_atTop).limUnder_eq
    have x := quotientIrregularity_le_add_apart_add_jump (grid q 1 1 1) g Z (approx g I k); have y := quotientIrregularity_le_add_apart_add_jump (grid q 1 1 1) g (approx g I k) Z
    simp only [(p.tame k _).jump, jump_congr same, (tame _).jump, sum_const_zero, apart_comm _ _ Z] at x y
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have := s.test_module one bounds h Z
  simp only [(a _).gap, sum_const_zero, ← eq] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (this.trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) bounds.nonneg) (by linarith))))

theorem span_crown (has : (K.both K' E).Has g) {T} (a : Agree g T (crown (E := K'.on E) K (fun n => (π n).pow _) ⊔ (K.both K' E).bot)) (e) :
    Agree (g + e) ((K.both K' E).span e T) (crown (E := K'.on E) K (fun n => (π n).pow _) ⊔ (K.both K' E).bot) :=
  (((a.span e).sup (.refl _)).trans (.of_eq (span_sup_bot e _))).trans
    (.sup ⟨.of_le (span_le ..), (isModule_crown K _ (Rounding.def_of_both (.bot has)).has).gen e⟩ (.refl _))

theorem test_top (good : K.IsGood b) (good' : K'.IsGood b) (s : (K.both K' E).Suits U q) (one : 1 ≤ g .slow) (bounds : F.Bounds (grid q 1 1 1) τ C) (p : IsProj π)
    {χ : ι → Deg H → ℝ} (mem : ∀ n, χ n ∈ polys X H) (eq : ∀ n (a : Deg H), IsConvex a.1 → breadth π n a = χ n a) {T} (t : (K.both K' E).Def g T)
    (a : Agree g T (crown (E := K'.on E) K (fun n => (π n).pow _) ⊔ (K.both K' E).bot)) : ∃ S : Fin (d + 1) → Fin (d + 1) → ℝ,
      (∀ i j, Tendsto (fun n => τ n (Rough.shift (F.deg (g + Dir.one.by i.1 + Dir.two.by j.1) n) (χ n))) F.𝒰 (𝓝 (S i j))) ∧
        T.test τ q g - (K.both K' E).bot.test τ q g = ∑ i, ∑ j, b.f i * b.f j * S i j := by
  obtain ⟨A, ψ, x, rows⟩ := p.exists_hasPoly
  obtain ⟨ψ₀, y⟩ := exists_hasPoly (E := E) (A := ⊥) fun n => isRegular_quot_bot (E.isTame.regular n)
  have val n (a : Deg H) (c : IsConvex a.1) : E.unit n * χ n a = xs ((A n).1 a) ⊥ := by rw [← eq n a c, breadth, rows n a c, summand_apply, mul_div_cancel₀ _ (E.pos n).ne']
  have sub n : ψ₀ n - ψ n = χ n := sub_eq_zero.1 (eq_zero_of_convex (sub_mem (sub_mem (y.mem n) (x.mem n)) (mem n)) fun a c => mul_left_cancel₀ (E.pos n).ne' (by
    simp only [Pi.sub_apply, mul_sub, x.eq n c, y.eq n c, val n a c, dim_quot]
    rw [relLength_eq_zero_of_le (A := ((⊥ : E.Sub) n).1 a) (B := ⊥) le_rfl]; ring))
  have lim r : Tendsto (fun n => τ n (Rough.shift (F.deg r n) (χ n))) F.𝒰 (𝓝 (test τ (grid q 1 1 1) r A)) :=
    (tendsto_smooth bounds (zero_add r ▸ smooth_add x.smooth r) (χ := fun n => E.unit n • Rough.shift (F.deg r n) (χ n)) (fun n => Submodule.smul_mem _ _ (shift_mem (mem n) _))
      fun n a c => val n (a + F.deg r n) (Divisors.add_mem c (F.convex_deg r n))).congr fun n => by rw [map_smul]; exact mul_div_cancel_left₀ _ (E.pos n).ne'
  refine ⟨_, fun i j => lim _, ?_⟩
  obtain ⟨f, f', u, u', h⟩ := exists_twice (E := E) good good'
  obtain ⟨Z, z, same, k⟩ := h x t.has
  obtain ⟨Z₀, z₀, same₀, k₀⟩ := h y t.has
  have base := Rounding.def_of_both (.bot t.has)
  have e : crown (E := K'.on E) K (fun n => (π n).pow _) ⊔ (K.both K' E).bot = principal (part (E := K'.on E) K (fun n => (π n).pow _) ⊔ K.rel _ ⊔ (K.both K' E).base) := by
    rw [principal_sup, principal_sup]; rfl
  rw [test_smooth s one bounds t z (e ▸ (fine K _).plain ((def_crown _ base.has).sup base)) (fun o => e ▸ (same o).trans (agree_crown rows _)) (e ▸ span_crown t.has a),
    test_smooth (N := (K.both K' E).base) s one bounds (.bot t.has) z₀ ((fine K _).plain base)
      (fun o => (same₀ o).trans (.of_eq (by rw [Sub.pow_bot, Sub.pow_bot, Order.Ideal.principal_bot, bot_sup_eq]; rfl))) fun o => .of_eq (Family.span_bot ..)]
  refine .trans (by ring) (tendsto_nhds_unique ((k₀ bounds).sub (k bounds)) ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((tendsto_pi_nhds.1 u i).mul (tendsto_pi_nhds.1 u' j)).mul (lim _)).congr fun n => ?_))
  simp only [← sub, map_sub, mul_sub, sum_sub_distrib]

theorem size_part (good : K.IsGood b) (good' : K'.IsGood b) (h : ∀ᶠ n in F.𝒰, breadth π n (F.deg g n) ≤ C) : (part (E := K'.on E) K fun n => (π n).pow _).size g ≤ b.size ^ 2 * C := by
  have e : part (E := K'.on E) K (fun n => (π n).pow _) = (((proj π).push ⊤).pow K'.toMult).pow K.toMult := by
    rw [Endo.pow_push, Endo.pow_push, Sub.pow_top, Sub.pow_top]; rfl
  refine le_of_tendsto (Sub.tendsto_size ..) (h.mono fun n l => ?_)
  have x := (div_le_iff₀ (K.pos n)).2 (good.size n); have y := (div_le_iff₀ (K'.pos n)).2 (good'.size n)
  have z := div_nonneg (K'.q n).cast_nonneg (K'.pos n).le
  rw [breadth, ← summand_apply] at l
  rw [e, ← Sub.pow_bot (E := K'.on E) K.toMult, term_pow, ← Sub.pow_bot (E := E) K'.toMult, term_pow, sq, mul_assoc]
  exact mul_le_mul x (mul_le_mul y l (term_nonneg ..) (z.trans y)) (mul_nonneg z (term_nonneg ..)) (z.trans y)

end FormsAsCovers.Summit.Products.Second
