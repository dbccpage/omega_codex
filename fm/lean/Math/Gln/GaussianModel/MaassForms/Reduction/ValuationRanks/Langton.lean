import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Lattices
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Reductions

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology
open GaussianFoundations.Places (val)
noncomputable section

variable {L : Lin} [World L] [HasCopies L] [Sheaves L] [Places L] {v : L.Place} {ϖ : Powers v} {E : SubField L} {A J : Type} [Fintype A] [Fintype J] {s t : ℝ}
  {e : L.Map Unit Unit}

omit [HasCopies L] [Sheaves L] [Places L] [Fintype J] in
theorem rk_range_sum (a : J → L.Map Unit Unit) (s : Finset J) : rk (∑ j ∈ s, a j).range ≤ ∑ j ∈ s, rk (a j).range := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => rw [Finset.sum_cons, Finset.sum_cons]; linarith [(a j).rk_image_add_le (∑ j ∈ s, a j) ⊤]

theorem IsSum.exists_part {d : J → L.Map Unit Unit} {K φ} (h : IsSum v d K φ) (c : IsSplitting d) (ϖ : Powers v) (e : L.Map Unit Unit) (s) :
    ∃ P ∈ integers v, P * P = P ∧ (∀ j, P * d j = d j * P) ∧ rk P.range ≤ ∑ j, ϖ.rOn s (K j) e ∧ ϖ.r s (e * φ.1 * (1 - P)) ≤ 0 := by
  classical
  choose b _ k using fun j => ϖ.exists_smith (a := e * φ.1 * d j) .top trivial s
  have mul (j k u) : d j (d k u) = if j = k then d j u else 0 := by rw [← Lin.Map.mul_apply, c.mul_eq]; split <;> rfl
  have inv (j) := (k j).inv; simp only [Lin.Map.mul_apply] at inv
  have ite (a : L.Map Unit Unit) (p : Prop) [Decidable p] (u) : a (if p then u else 0) = if p then a u else 0 := by split <;> simp
  obtain ⟨P, def_⟩ : ∃ P, P = ∑ j, d j * (b j).comp (e * φ.1 * d j) := ⟨_, rfl⟩
  have app (u) : P u = ∑ j, d j (b j (e (φ.1 (d j u)))) := by simp [def_]
  refine ⟨P, def_ ▸ sum_mem fun j _ => mul_mem (pol_neutral (c.const j)).le (k j).source,
    by ext1; simp [app, mul, inv], fun j => by ext1; simp [app, mul, ite], ?_, ?_⟩
  · rw [def_]; refine (rk_range_sum ..).trans (Finset.sum_le_sum fun j _ => (rk_comp_le_right (d j) _).trans ((k j).rk_source.trans_le ?_))
    exact ϖ.le_rOn s e (b := φ.1 * d j) ((integers v).mul_mem h.pol (pol_neutral (c.const j)).le) fun u => (h.range j).le (Lin.Map.mem_image.2 ⟨u, mem_top, rfl⟩)
  · convert Powers.r_sum fun j => (k j).rest using 2
    nth_rw 1 [← c.complete]; ext1; simp [app]

theorem exists_smaller (scale : ϖ.HasScale E) {d : A → J → L.Map Unit Unit} {K : A → J → L.Sub Unit} {φ : A → Aut L} (h : ∀ a, IsSum v (d a) (K a) (φ a))
    (c : ∀ a, IsSplitting (d a)) (b : ∀ a, φ a ∈ ϖ.bounded) (m : E.HasMap e) (p : e ∈ integers v) (idem : e * e = e) (pos : 0 < s) :
    ∃ g ∈ autOver E.toClass ⊓ ϖ.bounded, ∃ t ≥ s / 2, ∀ a ψ, IsSum v (d a) (fun j => g.1.image (K a j)) ψ →
      ϖ.len ψ.1 ≤ ϖ.len (φ a).1 + t * (∑ j, ϖ.rOn s (K a j) e - rk e.range) := by
  choose P int P2 comm small rest using fun a => (h a).exists_part (c a) ϖ e s
  obtain ⟨τ, mτ, k, ie, i⟩ : ∃ τ ∈ autOver E.toClass, ϖ.LiesIn τ (s / 2) s ∧ Indep e.graph τ.1.graph ∧ ∀ a, Indep ((P a).graph.prod ((φ a).1.graph.prod (Lin.Map.tuple (d a)).graph)) τ.1.graph := by
    obtain ⟨τ, m, k⟩ := scale (half_lt_self pos); obtain ⟨S, c, o⟩ := exists_on e.graph
    choose T n o' using fun a => exists_on ((P a).graph.prod ((φ a).1.graph.prod (Lin.Map.tuple (d a)).graph))
    obtain ⟨g, off⟩ := exists_on_compl (c.union (Set.countable_iUnion n)) τ.1.graph; replace m := E.perm_mem g m
    rw [Hom.map_graph] at off m
    exact ⟨copy g τ, m, k.copy g, ⟨_, On.inl o, off⟩, fun a => ⟨_, On.inr (On.mono (o' a) (Set.subset_iUnion T a)), off⟩⟩
  have bτ : τ ∈ ϖ.bounded := ⟨_, _, k⟩
  obtain ⟨g, bg, eg, lg⟩ := exists_dilation (inv_mem bτ) p idem (Indep.symm ((autOver (Apart e.graph)).inv_mem ie.symm))
  have lτ := Powers.le_len bτ k.1
  refine ⟨g, ⟨show E.HasMap g.1 from eg ▸ .add (.sub .one m) (.comp (inv_mem mτ) m), bg⟩, _, lτ, fun a ψ sum => ?_⟩
  obtain ⟨iP, i⟩ := (mem_prod_iff (P := Apart τ.1.graph)).1 (i a); obtain ⟨iφ, id⟩ := mem_prod_iff.1 i
  obtain ⟨f, bf, ef, lf⟩ := exists_dilation bτ (int a) (P2 a) iP
  have out {x : L.Map Unit Unit} (i : Indep x.graph τ.1.graph) (u) : x (τ.1 u) = τ.1 (x u) := by simpa using apply_diag i u
  refine (sum.len_le (ψ := g * φ a * f) (c a) (fun j u => Lin.Map.mem_image.2 ⟨_, ((h a).range j).le (Lin.Map.mem_image.2 ?_), rfl⟩)
    (mul_mem (mul_mem bg (b a)) bf) ?_).trans ?_
  · have x : Indep (d a j).graph τ.1.graph := 
      (congrArg (Apart _).HasMap (by ext; simp)).mp (Class.HasMap.comp (.ofMat (.pull (j, ·))) id)
    have y (u) : P a (d a j u) = d a j (P a u) := DFunLike.congr_fun (comm a j) u
    exact ⟨f.1 u, by simp [ef, out x, y]⟩
  · have : (g * φ a * f).1 = (1 - e) * (φ a).1 * (1 - P a + τ.1 * P a) + e * (φ a).1 * P a + τ⁻¹.1 * (e * (φ a).1 * (1 - P a)) := by
      have (u : Unit → L.M) : τ⁻¹.1 (τ.1 u) = u := DFunLike.congr_fun τ.inv_mul u
      ext1; simp [eg, ef, out ie, out iφ, this]; abel
    have x : τ.1 ∈ integers v := (ϖ.hasValue_zero k.1 (half_pos pos)).pol_eq.le
    rw [this]
    exact add_mem (add_mem (mul_mem (mul_mem (sub_mem (one_mem _) p) (h a).pol) (add_mem (sub_mem (one_mem _) (int a)) (mul_mem x (int a))))
      (mul_mem (mul_mem p (h a).pol) (int a))) ((ϖ.r_at_zero _).ge.trans (neg_add_cancel s ▸ (ϖ.r_comp ..).trans (by simpa using add_nonpos k.2 (rest a))))
  · rw [Powers.len_mul (mul_mem bg (b a)) bf, Powers.len_mul bg (b a), lg, lf, Powers.len_inv bτ]; nlinarith [small a]

theorem exists_least (const : constants L ≤ E) (scale : ϖ.HasScale E) {d : A → J → L.Map Unit Unit} (c : ∀ a, IsSplitting (d a)) {ψ : A → Aut L}
    (m : ∀ a, ψ a ∈ autOver E.toClass ⊓ ϖ.bounded) {ε : ℝ} (pos : 0 < ε) : ∃ Θ ∈ autOver E.toClass ⊓ ϖ.bounded, ∀ s > 0, ∀ e ∈ integers v, E.HasMap e → e * e = e →
      Fintype.card A * rk e.range ≤ ∑ a, ∑ j, ϖ.rOn s (Θ.1.image ((ψ a).1.image (d a j).range)) e + ε / (s / 2) := by
  let B := autOver E.toClass ⊓ ϖ.bounded
  have bij (Θ : Aut L) := Lin.Map.isUnit_iff.1 Θ.isUnit
  choose φ _ h using fun (Θ : B) a => exists_isSum v (K := fun j => Θ.1.1.image ((ψ a).1.image (d a j).range)) const (c a)
    (fun j => Class.HasMap.image Θ.2.1 (Class.HasMap.image (m a).1 (const (((c a).const j).image (Class.top _)))))
    (fun j => by simp [Lin.Map.rk_image_eq, (bij _).1]) fun X l => top_unique fun u _ => by
      obtain ⟨u, rfl⟩ := (bij (Θ * ψ a)).2 u
      rw [← mul_one (Θ * ψ a).1, ← (c a).complete, Finset.mul_sum, Lin.Map.sum_apply]; exact sum_mem fun j _ => l j (by simp)
  have b (Θ a) : φ Θ a ∈ ϖ.bounded := (h Θ a).bounded (c a) (by simp) (mul_mem Θ.2.2 (m a).2)
  obtain ⟨Θ, least⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ Θ, ∑ a, ϖ.len (φ Θ a).1) pos)
  refine ⟨Θ, Θ.2, fun s p e int me idem => ?_⟩
  obtain ⟨g, mg, t, l, k⟩ := exists_smaller scale (h Θ) c (b Θ) me int idem p
  have := (ciInf_le (f := fun Θ => ∑ a, ϖ.len (φ Θ a).1) ⟨0, Set.forall_mem_range.2 fun Θ => Finset.sum_nonneg fun a _ =>
    Powers.le_len (b Θ a) ((ϖ.r_at_zero _).trans_le (h Θ a).pol)⟩ (⟨g, mg⟩ * Θ)).trans
      (Finset.sum_le_sum fun a _ => k a _ (by simpa [Lin.Map.mul_eq_comp] using h (⟨g, mg⟩ * Θ) a))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rw [← sub_le_iff_le_add']
  exact ((le_div_iff₀ ((half_pos p).trans_le l)).2 (by linarith)).trans (div_le_div_of_nonneg_left pos.le (half_pos p) l)

theorem langton (const : constants L ≤ E) (scale : ϖ.HasScale E) (fin : ∀ φ ∈ autOver E.toClass, Tendsto (ϖ.r · φ.1) atTop (𝓝 1))
    {K : A → J → L.Sub Unit} (m : ∀ a j, E (K a j)) (dec : ∀ a, Finset.univ.sup (K a) = ⊤ ∧ ∑ j, rk (K a j) = 1) {η : ℝ} (pos : 0 < η)
    {k : Lin} [Tensor k] {𝒰 : Ultrafilter ℕ} (u : ↑𝒰 ≤ (atTop : Filter ℕ)) {x : Galois.Point (FieldUltrapower 𝒰 L) k} (r : ϖ.depths.IsReduction (𝓝[>] 0) x) :
    ∃ Θ : ℕ → Aut L, (∀ n, Θ n ∈ autOver E.toClass) ∧ ∀ X, E.upow 𝒰 X →
      Fintype.card A * (1 - rk X - η) ≤ ∑ a, ∑ j, exc (x (ulim 𝒰 fun n => (Θ n).1.image (K a j))) (x X) := by
  choose d c e using fun a => exists_splitting (v := v) (fun j => rk_nonneg (K a j)) (dec a).2
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt pos (Fintype.card J)
  have (a : A) : ∃ ψ ∈ autOver E.toClass ⊓ ϖ.bounded, ∀ j, exc (ψ.1.image (d a j).range) (K a j) ≤ δ := by
    obtain ⟨φ, m, h⟩ := exists_isSum v const (c a) (m a) (e a · |>.symm) fun X l => top_unique ((dec a).1.ge.trans (by simpa))
    obtain ⟨s, l, z⟩ := (((fin φ m).eventually_const_lt (sub_lt_self 1 p)).and (eventually_ge_atTop 0)).exists
    refine (exists_bounded_near const m h.pol z).imp fun ψ k => ⟨k.1, fun j => ?_⟩
    rw [← h.range j, Lin.Map.mul_eq_comp, Lin.Map.range.eq_1 (.comp ..), Lin.Map.image_comp]
    grw [Lin.Map.excess_image_le_rk_sub, Lin.Map.image_mono _ le_top, k.2]; linarith
  choose ψ b near using this
  choose Θ mΘ least using fun n : ℕ => exists_least const scale c b (Nat.one_div_pos_of_nat (n := n))
  refine ⟨Θ, (mΘ · |>.1), ?_⟩
  rintro _ ⟨X, _, mX, rfl⟩
  choose q mq i using fun n => exists_proj v (.of_le const) (mX n)
  choose f value t using fun a j => r.tendsto_image (f := fun n => 1 - q n) (fun n => pol_one_sub (i n).pol) fun n => (Θ n).1.image (K a j)
  have le (a j) : x (ulim 𝒰 X) ≤ (f a j).ker := by
    simpa using x.le_preimage (value a j) (Y := ⊥) (by
      simpa using ultralimit_mono₄ (𝒰 := 𝒰) (X := X) (Y := fun n => (1 - q n).ker) (.of_forall fun n _ m => by simp [(i n).fix m]))
  refine le_trans (ge_of_tendsto (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun j _ => t a j) (eventually_nhdsWithin_of_forall fun s z => ?_))
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => (Lin.Map.rk_image ..).trans_le (excess_mono₃ le_rfl (le a j)))
  refine (le_of_tendsto_of_tendsto' ((((tendsto_rk_ultralimit 𝒰 X).const_sub 1).sub_const η).const_mul _)
    ((tendsto_finsetSum .univ fun a _ => tendsto_finsetSum .univ fun j _ => Remote.tendsto_limUnder_of_mem
      (u := fun n => ϖ.rOn s ((Θ n).1.image (K a j)) (1 - q n)) fun n => ⟨ϖ.r_nonneg .., ϖ.r_le_card ..⟩).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left u).div_const (s / 2))) fun n => ?_).trans_eq (by simp)
  have move (a j) := (ϖ.rankOn_le_add_excess s _ (1 - q n) _).trans (add_le_add_right (((Θ n).1.excess_image_le₄ ..).trans (near a j)) _)
  have := least n s z (1 - q n) (pol_one_sub (i n).pol) (.sub .one (mq n)) (by ext1; simp [(i n).fix ((i n).mem _)])
  grw [Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => move a j] at this
  have rank : 1 - rk (X n) ≤ rk (1 - q n).range := by simpa [(i n).range] using (1 - q n).rk_image_add_le (q n) ⊤
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]

end
end Maass.Reduction.ValuationRanks.Valuations
