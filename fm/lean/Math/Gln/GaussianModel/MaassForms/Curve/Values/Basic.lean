import Gln.GaussianModel.MaassForms.Curve.MarkedSections
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.CancellationPoints
import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

theorem excess_inf_eq_of_le (h : S ≤ Y) : exc S (X ⊓ Y) = exc S X := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm X, ← inf_assoc, inf_eq_left.2 h]

theorem excess_sup_eq_of_le (h : Y ≤ X) : exc (S ⊔ Y) X = exc S X := by rw [exc, exc, sup_assoc, sup_eq_right.2 h]

theorem excess_sup_eq_sub (h : X ≤ S) (Y) : exc S (X ⊔ Y) = exc S Y - exc X Y := by simp only [exc, ← sup_assoc, sup_eq_left.2 h]; ring

theorem excess_finsetInf_le₄ {I : Type*} (s : Finset I) (X : I → Ω.Sub ι) : exc S (s.inf X) ≤ ∑ i ∈ s, exc S (X i) :=
  (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ s (fun _ => S) X)

theorem thin_Ioo (p : 0 < ε) : ∀ᶠ α in thin G, 0 < α.mass ∧ α.mass < ε := thin_mass_pos.and (tendsto_mass_thin.eventually (gt_mem_nhds p))

theorem indep_K (o : On T.sitesᶜ X) (E) : Indep X (T.K E) := (On.indep_compl (T.on_K E) o).symm

theorem pow_K_le (T : Frame Ω G P) (E) : (T.K E).pow ι ≤ (T.K 0).pow ι := fun _ h => mem_pow.2 fun i => T.K_le E (mem_pow.1 h i)

theorem mark_eq (T : Frame Ω G P) (E) (X : Ω.Sub ι) : T.mark E X = ((T.K E).pow ι ⊔ X) ⊓ (T.K 0).pow ι :=
  (sup_inf_assoc_of_le _ (pow_K_le T E)).symm

theorem mark_le (T : Frame Ω G P) (E) (X : Ω.Sub ι) : T.mark E X ≤ (T.K 0).pow ι := sup_le (pow_K_le T E) inf_le_right

theorem le_mark (T : Frame Ω G P) (E) (X : Ω.Sub ι) : (T.K E).pow ι ≤ T.mark E X := le_sup_left

theorem mark_bot (T : Frame Ω G P) (E) : T.mark E (⊥ : Ω.Sub ι) = (T.K E).pow ι := by simp [Frame.mark]

theorem excess_mark_le (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) (E S) :
    exc S (T.mark E Y) ≤ exc S (T.mark E X) + T.unit * E.mass * exc X Y := by
  have u := T.unit_pos; have := T.jets_triangle o o' E S
  rw [Frame.jets, Frame.jets] at this; field_simp at this; linarith

theorem excess_pow_le₂ (o : On T.sitesᶜ X) (E S) : exc S ((T.K E).pow ι) ≤ exc S (T.mark E X) + T.unit * E.mass * rk X := by
  simpa [mark_bot] using excess_mark_le o (On _).bot E S

theorem mark_sub (o : On T.sitesᶜ X) (d : Disjoint E D) : (T.sub E).mark D X = T.mark D X ⊓ (T.K E).pow ι := by
  have i := indep_K o
  have e : (T.K E ⊓ T.K D).pow ι = (T.K E).pow ι ⊓ (T.K D).pow ι := by ext; simp [forall_and]
  rw [mark_eq T, inf_assoc, inf_of_le_right (pow_K_le (ι := ι) T E), Frame.mark, Frame.sub_K, Frame.sub_K, add_zero, T.K_add d, e]
  refine le_antisymm (by simp [inf_le_of_right_le, inf_le_of_left_le]) fun z ⟨h, k⟩ => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 h
  have : b ∈ X ⊓ (T.K E ⊔ T.K D).pow ι := ⟨hb, mem_pow.2 fun j =>
    mem_sup.2 ⟨_, mem_pow.1 k j, _, neg_mem (mem_pow.1 ha j), by ext; simp⟩⟩
  rw [inf_pow_sup (i E) (i D)] at this
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.1 this
  refine mem_sup.2 ⟨a + q, mem_inf.2 ⟨?_, add_mem ha hq.2⟩, p, hp, by abel⟩
  convert sub_mem (H := (T.K E).pow ι) k hp.2 using 1; abel

theorem box_le_mark (T T' : Frame Ω G P) (D E) : T.box T' D E ≤ T'.mark E (T.K D) := by
  simp [Frame.box, Frame.mark, inf_le_of_right_le]

theorem excess_box_eq_mark (d : Disjoint T.sites T'.sites) {Y} (l : Y ≤ T.K 0 ⊓ T'.K 0) (D E) : exc Y (T.box T' D E) = exc Y (T'.mark E (T.K D)) := by
  rw [T.box_eq T' d, excess_inf_eq_of_le l, mark_eq, excess_inf_eq_of_le (by simpa using l.trans inf_le_right)]; simp [sup_comm]

theorem thin_follows (T : Frame Ω G P) (ψ : Profile G) (p : 0 < ε) : ∀ᶠ β in thin G, ∀ U : Frame Ω G P, Disjoint T.sites U.sites → ∀ (y : P) Y,
    (∀ φ : Profile G, IsBox ψ (φ.about y) (β.about y) → Y ≤ T.box U (φ.about y) (β.about y)) →
      exc Y (U.mark (β.about y) (T.K (ψ.about y))) ≤ U.unit * β.mass * ε := by
  have t := ((ψ.tendsto_mass_lower.const_sub ψ.mass).const_mul T.unit).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))
  obtain ⟨δ, h, q⟩ := ((t.eventually (gt_mem_nhds (a := ε) (by simpa))).and self_mem_nhdsWithin).exists
  filter_upwards [ψ.thin_isBox (P := P) q] with β b U d y Y l
  have u := U.unit_pos; have := β.mass_nonneg
  have k : ψ.lower δ ≤ ψ := Divisor.le_def.2 (by simp)
  grw [excess_mark_le (On.compl (T.on_K ((ψ.lower δ).about y)) d.symm) (On.compl (T.on_K _) d.symm),
    excess_eq_zero₂.2 ((l _ (b y)).trans (box_le_mark ..)), Divisor.mass_about, excess_le_dist₂, T.dist_K_about_le, ← h]
  simp [tsub_eq_zero_of_le k, Divisor.mass_sub k]

theorem rk_le_of_far {r : ℝ} (l : S ≤ (T.K 0).pow ι) (p : 0 ≤ T.width) (q : 0 < α.mass) (n : 0 ≤ r)
    (h : ∃ᶠ y in far G P, exc S ((T.K (α.about y)).pow ι) ≤ T.unit * α.mass * r) : rk S ≤ T.unit * (T.width + α.mass) * r := by
  obtain ⟨y, h, d⟩ := α.exists_disjoint_cells h
  let N := ⌈T.width / α.mass⌉₊
  have e := (T.K_sum (s := .range N) (d.set_pairwise _)).symm.trans (T.K_eq_bot.2 (by simpa using (div_le_iff₀ q).1 (Nat.le_ceil _)))
  have z : S ⊓ (Finset.range N).inf (fun j => (T.K (α.about (y j))).pow ι) = ⊥ := le_bot_iff.1 fun z ⟨a, b⟩ => mem_bot.2 <| funext fun i =>
    congrFun (mem_bot.1 (e.le ⟨mem_pow.1 (l a) i, mem_finsetInf.2 fun j m => mem_pow.1 (mem_finsetInf.1 b j m) i⟩)) ()
  have k := (excess_finsetInf_le₄ (S := S) (.range N) _).trans (Finset.sum_le_sum fun j _ => h j)
  rw [excess_eq_rank_sub_rank_inf₂, z, rk_bot, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at k
  have u := T.unit_pos
  grw [k, (Nat.ceil_lt_add_one (div_nonneg p q.le)).le]
  exact le_of_eq (by field_simp)

def sol (T : Frame Ω G P) (α : Profile G) (s : Finset P) (X : P → Ω.Sub ι) : Ω.Sub ι := (T.K 0).pow ι ⊓ s.inf fun y => T.mark (α.about y) (X y)

theorem excess_sol_le (l : S ≤ (T.K 0).pow ι) (α s) (X : P → Ω.Sub ι) : exc S (sol T α s X) ≤ ∑ y ∈ s, exc S (T.mark (α.about y) (X y)) := by
  rw [sol, inf_comm, excess_inf_eq_of_le l]; exact excess_finsetInf_le₄ ..

theorem rk_sol_le {s : Finset P} {X : P → Ω.Sub ι} {r : ℝ} (d : (s : Set P).PairwiseDisjoint α.about) (e : T.width = s.card * α.mass)
    (o : ∀ y ∈ s, On T.sitesᶜ (X y)) (h : ∀ y, rk (X y) = r) : rk (sol T α s X) ≤ T.unit * T.width * r := by
  have k := (T.interpolate (S := sol T α s X) d (by simp [e]) o inf_le_left (1 : Mat ι ι)).1
  rw [Finset.sum_congr rfl (g := fun _ => α.mass * r) fun y m => by
    simp [h, Frame.jets, show sol T α s X ≤ T.mark (α.about y) (X y) from inf_le_of_right_le (Finset.inf_le m)]] at k
  simp only [Lin.Sub.map_one, div_le_iff₀ T.unit_pos, Finset.sum_const, nsmul_eq_mul] at k
  rw [e]; linarith

section

variable (c : Cancel T.sites ⊥ (T.K E)) (d : Disjoint E D) (e : E.mass = T.width - D.mass) (l : S ≤ (T.K 0).pow ι) (o : On c.newᶜ S)
include d e l o

theorem excess_down_eq_div₂ (x : On (T.sites ∪ c.new)ᶜ X) : exc (c.down (S ⊔ (T.K D).pow ι)) X = exc S (T.mark D X) / (T.unit * D.mass) := by
  have a := T.rk_K_of_le (E := E) (by simp [e])
  have b := T.rk_K_of_le (E := D) (by linarith [E.mass_nonneg])
  have t := T.rk_K_of_le (E := 0) (by linarith [E.mass_nonneg, D.mass_nonneg, Divisor.mass_zero (G := G) (P := P)])
  have m (X : Ω.Sub ι) (x : On T.sitesᶜ X) : T.mark D X ⊓ (T.K E).pow ι = X ⊓ (T.K E).pow ι := by
    rw [← mark_sub x d]; simp [Frame.mark, T.K_eq_bot.2 (show _ ≤ (E + D).mass by simp [e])]
  have s : (T.K D).pow ι ⊔ (T.K E).pow ι = (T.K 0).pow ι := eq_of_le_of_rk_le (sup_le (pow_K_le ..) (pow_K_le ..)) (by
    have := rk_sup_add_inf (T.mark D (⊥ : Ω.Sub ι)) ((T.K E).pow ι)
    rw [m _ (On _).bot, bot_inf_eq, rk_bot, mark_bot] at this
    simp only [rk_pow, a, b, t, e, Divisor.mass_zero] at this ⊢; linarith)
  have r (Z : Ω.Sub ι) (lo : (T.K D).pow ι ≤ Z) (hi : Z ≤ (T.K 0).pow ι) := (show Z ⊔ (T.K E).pow ι = (T.K 0).pow ι from
    le_antisymm (sup_le hi (pow_K_le ..)) (s ▸ sup_le_sup_right lo _)) ▸ rk_sup_add_inf Z ((T.K E).pow ι)
  have hi := sup_le l (pow_K_le T D)
  have := r _ le_sup_right hi
  have k := r _ (le_inf le_sup_right (le_mark T D X)) (inf_le_of_left_le hi)
  rw [inf_assoc, m X (by sites), inf_comm X, ← inf_assoc] at k
  rw [c.excess_down_left_eq_div (by sites [T.on_K D]) x, ← excess_sup_eq_of_le (le_mark T D X), a, e, rk_bot]
  congr 1
  · rw [show X ⊔ pow ι ⊥ = X by simp, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith
  · ring

theorem rk_value : rk (c.down (S ⊔ (T.K D).pow ι)) = exc S ((T.K D).pow ι) / (T.unit * D.mass) := by
  simpa [mark_bot] using excess_down_eq_div₂ c d e l o (On _).bot

theorem dist_value (x : On (T.sites ∪ c.new)ᶜ X) (p : 0 < D.mass) :
    dist (c.down (S ⊔ (T.K D).pow ι)) X = dist (S ⊔ (T.K D).pow ι) (T.mark D X) / (T.unit * D.mass) := by
  have h : D.mass ≤ T.width := by linarith [E.mass_nonneg]
  have u := T.unit_pos
  rw [dist_eq_two_mul_excess, dist_eq_two_mul_excess, excess_down_eq_div₂ c d e l o x, rk_value c d e l o, excess_sup_eq_of_le (le_mark T D X), T.rk_mark (by sites) h,
    exc.eq_1 S (pow ι _), rk_pow, T.rk_K_of_le h]
  field_simp; ring

end

theorem exists_cancel_K {F : C.Ground} (m : T ∈ F.frames) {μ : ℝ} (p : 0 < μ) (l : μ ≤ T.width) (D : Divisor G P) {R : Set Site} (r : R.Countable) :
    ∃ (E : Divisor G P) (c : Cancel T.sites ⊥ (T.K E)), F.Div E ∧ E.mass = T.width - μ ∧ Disjoint E D ∧ c.In F.const.toClass ∧ Disjoint c.new R := by
  obtain ⟨E, d, e, n⟩ := F.exists_div D (sub_nonneg.2 l)
  obtain ⟨c, h⟩ := F.rich.exists_cancel (old _).bot (Ground.const_K m d) (bot_lt_iff_ne_bot.2 (T.K_eq_bot.not.2 (by simpa [e]))) T.countable
    (On _).bot (T.on_K E) r
  exact ⟨E, c, d, e, n, h⟩

theorem exists_off (F : C.Ground) (w : ℝ) (X : Ω.Sub ι) (Y : Ω.Sub κ) : ∃ T ∈ F.frames, T.width = w ∧ On T.sitesᶜ X ∧ On T.sitesᶜ Y := by
  obtain ⟨R, c, a, b⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨T, m, e, d⟩ := F.exists_frame w c
  exact ⟨T, m, e, On.compl a d, On.compl b d⟩

theorem frequently_rational (F : C.Ground) : ∃ᶠ y in far G P, F.Rational y :=
  (Points.unbounded F.base).mono fun _ ⟨g, e⟩ => e ▸ F.rational_base.smul g

abbrev kernels (F : C.Ground) (y : P) (p : F.frames × Profile G) : Ω.Sub Unit := p.1.1.K (p.2.about y)

theorem adjoin_eq (F : C.Ground) (y : P) : F.adjoin y = F.const.adjoin (kernels F y) := eq_of_forall_ge_iff fun N => by
  simp [F.adjoin_le, SubField.adjoin_le, Frame.Over, kernels]

theorem tendsToType {F : C.Ground} (h : F.Generic x) : TendsToType (far G P) (fun _ => .refl F.const) (kernels F) (kernels F x) := by
  intro I _ p g K c
  have e (y : P) : blockOf (kernels F y) p g =
      (Frame.block (fun a => (g a).1.1.move (p a)) (fun a => (g a).2) y).reindex (Equiv.sigmaEquivProd I Unit).symm := by
    ext; simp [Frame.block, kernels]
  obtain ⟨K, k, rfl⟩ : ∃ K', F.const K' ∧ K = K'.reindex (Equiv.sigmaEquivProd I Unit).symm :=
    ⟨K.reindex (Equiv.sigmaEquivProd I Unit), F.const.reindex c, by ext; simp⟩
  have := Fintype.ofFinite I
  have r (y : P) (K) : rk (blockOf (kernels F y) p g ⊓ K) = rk (blockOf (kernels F x) p g) - exc (blockOf (kernels F y) p g) K := by
    simp [excess_eq_rank_sub_rank_inf₂, Frame.rk_K]
  simp only [r, PartialFieldEmb.refl_apply]; simp only [e, excess_reindex]
  exact (h I _ _ K (fun a => Ground.move_mem (g a).1.2 _) k).const_sub _

variable (v : C.Var)

theorem bundle_const₂ (c : v.const X) : v.Subbundle₃ X := (v.const_iff.1 c).1

theorem h0_le (a : v.field A) (p : 0 ≤ w) : v.h0 A w ≤ w * rk A := by simpa [v.h0_of_nonpos A le_rfl] using v.h0_le_add a p

theorem excess_sections_kernel_pow_of_div (m : T ∈ v.frames) (a : v.dom T A) (d : v.Div E) :
    exc (v.Γ T A) ((T.K E).pow ι) = T.unit * (v.h0 A T.width - v.h0 A (T.width - E.mass)) := by
  rw [excess_eq_rank_sub_rank_inf₂, ← v.Γ_sub m a d, v.rk_Γ m a, v.rk_Γ (Ground.sub_mem m d) a, mul_sub]; rfl

theorem eventually_slope (a : v.Subbundle₃ A) (p : 0 < ε) : ∀ᶠ w in atTop, ∀ μ ∈ Set.Icc 0 w, μ * (rk A - ε) ≤ v.h0 A w - v.h0 A (w - μ) := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (v.ht A / ε)] with w q l μ ⟨n, k⟩
  obtain ⟨t, rfl⟩ : ∃ t, μ = t * w := ⟨μ / w, by field_simp⟩
  have n := nonneg_of_mul_nonneg_left n q
  have c := (v.convexOn_h0 a.1).2 (Set.mem_univ 0) (Set.mem_univ w) n (show 0 ≤ 1 - t by nlinarith) (by ring)
  simp only [smul_eq_mul, v.h0_of_nonpos A le_rfl, mul_zero, zero_add, sub_mul, one_mul] at c
  rw [div_le_iff₀ p] at l
  nlinarith [v.le_ht a w]

end Maass.Values
