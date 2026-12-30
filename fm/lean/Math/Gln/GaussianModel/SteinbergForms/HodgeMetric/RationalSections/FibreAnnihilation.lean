import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.SiegelAnnihilation
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.VarietyAxioms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.SmallDenominators

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations hiding deg
open GaussianFoundations.Galois Maass RankTwoForms Filter Topology Lin.Sub Filling HodgeMetricFramesVote
open SteinbergRankThree (Bop)
open Filling.Divisor (deg)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem)

variable {K : Lin} [Tensor K] [ValuedField K] {P Γ J ι : Type} [Fintype J] [Fintype ι] {S U : Set Site} {ε : ℝ}

omit [ValuedField K] in
theorem image_le_self {f : K.Map Unit Unit} {Z} (i : Indep Z f.graph) : f.image Z ≤ Z := Lin.Map.image_le_iff.2 fun _ m => by simpa using diag_mem i m

theorem preimage_eq_sup {f : K.Map Unit Unit} {Z} (i : Indep Z f.graph) : f.preimage Z = Z ⊔ f.ker := by
  refine (eq_of_le_of_rk_le (sup_le (Lin.Map.image_le_iff.1 (image_le_self i)) (f.preimage_mono bot_le)) ?_).symm
  have := exc_pow_eq_rk_mul_one_sub (X := f.range) (Q := Z) (Class.HasMap.image (P := GaussianFoundations.Apart Z) i.symm (Class.top _))
  rw [pow_unit] at this
  rw [f.rk_preimage, this, (Indep.symm (Class.HasMap.preimage (P := GaussianFoundations.Apart Z) i.symm (Class.bot _))).rk_sup, f.rk_preimage]; simp [mul_comm]

theorem excess_sum_le {α β : Type} [Finite α] [Finite β] (f : J → K.Map α β) (X Z) : exc ((∑ j, f j).image X) Z ≤ ∑ j, exc ((f j).image X) Z :=
  Finset.le_sum_of_subadditive (fun f : K.Map α β => exc (f.image X) Z) (by simp [excess_eq_rank_sub_rank_inf₂]) (fun _ _ => by grw [Lin.Map.image_add_le, excess_sup_le₂]) _ _

variable [SteinbergRankThree.Datum]

theorem corank_pow (c : Bop K) : ∀ l : ℕ, 1 - (c ^ l).rank ≤ l * (1 - c.rank)
  | 0 => by simp
  | l + 1 => by have := Bop.rank_mul_add_rank_mul_le (c ^ l) 1 c; simp [pow_succ] at this ⊢; linarith [corank_pow c l]

theorem excess_row_le_rank_deficiency_sum {W : K.Sub ι} {N Z : K.Sub Unit} (l : Z ≤ N) (oW : On S W) (oN : On S N) (oZ : On S Z) (i : Indep W N) (i' : Indep W Z) (dj : Disjoint S U)
    {z d c : Bop K} {a f : J → Bop K} (u x : J → ι → Bop K) (oz : z.On (S ∪ U)ᶜ) (od : d.On U) (oc : c.On U) (oa : ∀ j, (a j).On U) (of : ∀ j, (f j).On U)
    (hu : ∀ j v, (fun i => Bop.val (u j i) v ()) ∈ W ⊓ N.pow ι) : exc (Bop.toMap (.of fun i (_ : Unit) => ∑ j, a j * u j i)).range (W ⊓ Z.pow ι) ≤
      ∑ i, (exc (Bop.val (z * (d * ∑ j, f j * x j i))).range Z + ∑ j, exc (Bop.val (z * (d * (u j i - c * x j i)))).range Z) +
        rk W * exc N Z * (1 - z.rank + (1 - d.rank) + ∑ j, (1 - d.rank + (a j * c - f j).rank)) := by
  obtain ⟨B, eB⟩ : ∃ B, B = (Bop.val z).ker ⊔ (Bop.val d).ker ⊔ Finset.univ.sup fun j => (Bop.val (a j)).image (Bop.val d).ker ⊔ (Bop.val (a j * c - f j)).range := ⟨_, rfl⟩
  have kz := Class.HasMap.preimage oz (Class.bot _); have kd := Class.HasMap.preimage od (Class.bot _)
  have oB : On Sᶜ B := eB ▸ Class.sup _ (by sites) (Class.finsetSup _ fun j _ => On.mono (Class.sup _ (Class.HasMap.image (oa j) kd)
    (Class.HasMap.image (((oa j).mul oc).sub (of j)) (Class.top _))) dj.subset_compl_left)
  obtain ⟨⟨lz, ld⟩, la⟩ := by simpa only [sup_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_imp_iff] using eB.ge
  have pre (r : Bop K) : exc (Bop.val (z * (d * r))).range Z = exc (Bop.val r).range (Z ⊔ (Bop.val z).ker ⊔ (Bop.val d).ker) := by
    rw [Bop.range_mul, Bop.range_mul, ← FilledFibreForms.excess_preimage₄, ← FilledFibreForms.excess_preimage₄, preimage_eq_sup (On.indep_compl (On.inl oZ) oz),
      preimage_eq_sup (On.indep_compl od (by sites)).symm]
  refine (excess_triangle₄ _ ((Z ⊔ B).pow ι ⊓ (W ⊓ N.pow ι)) _).trans (add_le_add ?_ ?_)
  · rw [excess_inf_right_of_le₃ (Lin.Map.image_le_iff.2 fun v _ => Lin.Map.mem_preimage.2 (by
      convert sum_mem (t := .univ) fun j _ => diag_mem (On.indep (S := S) (by sites) (oa j) dj) (hu j v) using 1
      ext; simp [Bop.toMap_apply, diag_apply])), ← FilledFibreForms.excess_preimage₄,
      show Lin.Map.preimage _ ((Z ⊔ B).pow ι) = Finset.univ.inf fun i => (Bop.val (∑ j, a j * u j i)).preimage (Z ⊔ B) by
        ext; simp [Bop.toMap_apply, -map_sum]]
    refine (excess_finsetInf_le₉ ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [FilledFibreForms.excess_preimage₄, show ∑ j, a j * u j i = ∑ j, f j * x j i + ∑ j, (a j * (u j i - c * x j i) + (a j * c - f j) * x j i) by
      rw [← Finset.sum_add_distrib]; congr! 1; noncomm_ring, map_add]
    grw [Lin.Map.image_add_le, excess_sup_le₂, pre]
    refine add_le_add (excess_mono₃ le_rfl (by order)) ?_
    rw [map_sum]
    refine (excess_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
    grw [map_add, Lin.Map.image_add_le, excess_sup_le₂, pre,
      excess_eq_zero₂.2 (le_sup_of_le_right (((Bop.range_mul _ (x j i)).trans_le (Lin.Map.image_mono _ le_top)).trans (la j).2)), add_zero]
    refine (excess_mono₃ (Bop.range_mul ..).le ?_).trans ((Bop.val (a j)).excess_image_le₄ ..)
    rw [Lin.Map.image_sup]; exact (sup_le_sup (image_le_self (Z := Z ⊔ (Bop.val z).ker) (On.indep_compl (oa j) (by sites)).symm) (la j).1).trans (by order)
  · have r : rk B ≤ 1 - z.rank + (1 - d.rank) + ∑ j, (1 - d.rank + (a j * c - f j).rank) := by
      have k (z : Bop K) : rk (Bop.val z).ker = 1 - z.rank := by simp [Lin.Map.rk_preimage, Bop.rank]
      grw [eB, rk_sup_le, rk_sup_le, k, k, Finset.apply_sup_le_sum (f := rk) rk_bot (rk_sup_le ..)]; gcongr; grw [rk_sup_le, (Bop.val (a _)).rk_image_le, k]; rfl
    rw [show (Z ⊔ B).pow ι ⊓ (W ⊓ N.pow ι) = W ⊓ ((Z ⊔ B) ⊓ N).pow ι by ext; simp only [Lin.Sub.mem_inf, mem_pow, forall_and]; tauto,
      exc_inf_pow_eq_rk_mul (by sites) i', sup_inf_assoc_of_le _ l, excess_of_ge₂ le_sup_left, excess_of_ge₂ l, inf_comm, ← pow_unit B,
      rk_sup_inf_pow (On.indep_compl oN oB) (On.indep_compl oZ oB) l]
    linarith [mul_le_mul_of_nonneg_left r (mul_nonneg (rk_nonneg W) (sub_nonneg.2 (rk_mono l)))]

variable {G : DimGroup} [MulAction G P] {V : Variety K G P} {v : V.Var} {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} [Group Γ] [V.Generating] {T : Y.Toric Γ} (φ : Mapped T v)

def Kills (U : Set Site) (B γ ν δ : ℝ) (c : Y.Pt → Bop K) (f : J → Y.Pt → Bop K) (b : J → K.Map Unit ι) (Z : Y.Pt → K.Sub ι) : Prop :=
  ∃ E : Filling.Divisor n, (∀ k, deg E k ∈ Set.Icc 0 B) ∧ ∃ e ∈ Y.forms E, 1 - Y.gauss.rank e ≤ ν ∧ ∀ w : Y.Vertex, w.mean ∈ φ.good → ∀ a : J → Y.Pt → Bop K,
    (∀ j y, (a j y).On U) → (∀ j, w.rank (a j * c - f j) ≤ γ) →
      (w.mean fun y => exc ((∑ j, (diag ι (Bop.val (a j y))).comp (b j)).image (Bop.val (e y)).range) (Z y)) ≤ δ

theorem exists_kills_inf_twigKernel (e : 0 < ε) : ∃ κ > 0, ∀ B > 0, ∀ (J : Type) [Fintype J], ∃ γ > (0 : ℝ), ∀ {M ψ U} {ι : Type} [Fintype ι] {W : K.Sub ι} {c} {f : J → _}
    {b : J → K.Map Unit ι}, M ∈ v.frames → V.Fits M ψ → ψ ≠ 0 → (∀ k, M.width k ≤ κ * B) → U.Countable → Disjoint U M.sites → On (U ∪ M.sites)ᶜ W → 0 < rk W →
    c ∈ Y.forms (γ • .std n 1) → (∀ j, f j ∈ Y.forms (γ • .std n 1)) → (∀ y, (c y).On U) → (∀ j y, (f j y).On U) → 1 - γ ≤ Y.gauss.rank c →
    (∀ j, (b j).range ≤ W ⊓ M.space.pow ι) → Kills φ U B γ ((1 + ε) * (rk W * (M.unit * ψ.area))) (3 * ε * (rk W * (M.unit * ψ.area))) c f b
      fun y => W ⊓ (M.K (φ.pt y) ψ).pow ι := by
  obtain ⟨κ, κ₀, main⟩ := exists_solves φ e
  refine ⟨κ, κ₀, fun B B₀ J _ => ?_⟩
  obtain ⟨k, h⟩ := main B B₀ J
  obtain ⟨γ, γ₀, small, main⟩ := (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds ((Continuous.tendsto' (f := fun γ : ℝ => k * γ + Fintype.card J * (k * γ + γ))
    (by fun_prop) 0 0 (by simp)).eventually_le_const e)).and h)).exists
  refine ⟨γ, γ₀, fun {M ψ U ι _ W c f b} m fits ne w u off oW W₀ mc mf oc of rc mb => ?_⟩
  have ν₀ := mul_pos W₀ (mul_pos M.unit_pos (Cell.area_pos.2 ne))
  obtain ⟨δ, δ₀, tiny⟩ := exists_pos_mul_lt (mul_pos e ν₀) (Fintype.card J + Fintype.card ι * (1 + Fintype.card J))
  choose b' le near using fun j => exists_bounded (b j) δ₀
  have mem (j x) : (fun i => Bop.val (b' j i ()) x ()) ∈ W ⊓ M.space.pow ι := by
    convert mb j (le j (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)); simp [Bop.toMap_apply]
  obtain ⟨l, lk, E, degree, p, mp, rank, S, sW, z, mz, oz, rz, sol⟩ := main (b := fun j i => b' j i ()) δ₀ m fits ne w u off oW W₀ mc mf oc of mem
  refine ⟨E, degree, p, mp, rank, fun w good a oa ra => ?_⟩
  obtain ⟨x, h₁, h₂⟩ := sol w good
  have row (y) := excess_row_le_rank_deficiency_sum (S := S \ U ∪ M.sites) (U := U) (M.K_le (φ.pt y) ψ) (show On _ W by sites) (On.inr M.on_space) (On.inr (M.on_K ..))
    (by sites [M.on_space]) (by sites [M.on_K (φ.pt y) ψ]) (by sites) (d := c y ^ l) (fun j i => b' j i () * p y) (x · · y) ((oz y).mono (by sites))
    (Subring.pow_mem (Off.subring Uᶜ) (x := c) (by simpa [Off.subring, Off]) l y |>.mono (by simp)) (oc y) (oa · y) (of · y) fun j v => mem j _
  have diff (y) : exc ((∑ j, (diag ι (Bop.val (a j y))).comp (b j)).image (Bop.val (p y)).range)
      (Bop.toMap (.of fun i (_ : Unit) => ∑ j, a j y * (b' j i () * p y))).range ≤ Fintype.card J * δ := by
    rw [show Bop.toMap _ = (∑ j, (diag ι (Bop.val (a j y))).comp (Bop.toMap (b' j))).comp (Bop.val (p y)) by ext; simp [Bop.toMap_apply, diag_apply]]
    grw [Lin.Map.range, Lin.Map.range, Lin.Map.image_comp, Lin.Map.excess_image_le_rk_sub, ← Finset.sum_sub_distrib, ← excess_bot₂, excess_sum_le]
    refine (Finset.sum_le_card_nsmul _ _ δ fun j _ => ?_).trans (by simp)
    grw [excess_bot₂, ← Lin.Map.comp_sub, Lin.Map.image_comp, Lin.Map.rk_image_le, ← near j]; exact rk_mono (Lin.Map.image_mono _ le_top)
  refine (w.mean.mono fun y => (excess_triangle₄ ..).trans (add_le_add (diff y) (row y))).trans ?_
  have rd : (w.mean fun y => 1 - (c y ^ l).rank) ≤ k * γ := (w.mean.mono fun y => corank_pow (c y) l).trans (by
    rw [Weight.const_mul]
    exact mul_le_mul (mod_cast lk) (by simpa [add_comm, Frames.List.rank] using rc.trans_eq (Y.gauss.rank_eq w mc))
      (w.mean.nonneg fun _ => sub_nonneg.2 (Bop.rank_le_one _)) (by simp))
  replace rz : (w.mean fun y => 1 - (z y).rank) ≤ ε := by simpa [add_comm, Frames.List.rank] using rz.trans_eq (Y.gauss.rank_eq w mz.choose_spec)
  simp only [V.exc_K fits, Weight.map_add, Weight.map_sum, Weight.const_mul]
  calc _ ≤ Fintype.card J * δ + (∑ _i : ι, (δ + ∑ _j : J, δ) + rk W * (M.unit * ψ.area) * (ε + k * γ + ∑ _j : J, (k * γ + γ))) := by
        gcongr with i _ j _ j
        exacts [by simp, by simpa [out, -map_sum, -map_mul] using h₂ i, h₁ j i, ra j]
    _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [mul_le_mul_of_nonneg_left small ν₀.le]

theorem kills (F : Framed Y V φ.pt) (all : v.frames = V.frames) (e : 0 < ε) : ∃ C > 0, ∀ {t : ℝ} {D : Filling.Divisor n}, D.Ample → (∀ k, deg D k ≤ t) →
    ∀ (J : Type) [Fintype J], ∃ γ > (0 : ℝ), ∀ {ψ U c} {f : J → _} {b : J → K.Map Unit _}, F.Fits D ψ → ψ ≠ 0 → U.Countable → Disjoint Y.sites U →
    c ∈ Y.forms (γ • .std n 1) → (∀ j, f j ∈ Y.forms (γ • .std n 1)) → (∀ y, (c y).On U) → (∀ j y, (f j y).On U) → 1 - γ ≤ Y.gauss.rank c →
    (∀ j, (b j).range ≤ Y.frame D) → Kills φ U (C * t) γ ((1 + ε) * (F.degree * ψ.area)) (4 * ε * (F.degree * ψ.area)) c f b fun y => F.Z D (φ.pt y) ψ := by
  obtain ⟨κ, κ₀, main⟩ := exists_kills_inf_twigKernel φ e
  obtain ⟨σ, s, pos, width⟩ := F.diagonal
  have s₀ := add_pos (pos 0) (pos 1)
  refine ⟨(s 0 + s 1) / κ, by positivity, fun {t D} ample le J _ => ?_⟩
  have t₀ := (ample 0).trans_le (le 0)
  obtain ⟨γ, γ₀, main⟩ := main ((s 0 + s 1) / κ * t) (by positivity) J
  refine ⟨γ, γ₀, fun {ψ U c f b} fits ne u off mc mf oc of rc mb => ?_⟩
  obtain ⟨M, m, w, _, ⟨dj, ι, _, W, Θ, oW, oΘ, iso, rfl⟩, near⟩ := F.near ample u off {ψ} _ (mul_pos e (mul_pos F.degree_pos (Cell.area_pos.2 ne)))
  cases nonempty_fintype ι
  have unit : rk W * M.unit = F.degree := by
    have := iso.rk_sub
    rw [rk_inf_pow (by sites [M.on_space]), M.rk_space, w, F.rk_frame ample, ← mul_assoc] at this
    exact mul_right_cancel₀ (pos_of_mul_pos_right (F.rk_frame ample ▸ Y.rk_frame_pos ample) F.degree_pos.le).ne' (by simpa only [rk_bot, sub_zero] using this)
  obtain ⟨θ, -, graph, range⟩ := (rich_top (Ω := K)).exists_extension (R := Θ.relSymm) trivial iso.symm.slack
  obtain ⟨E, degree, p, mp, rank, kill⟩ := main (ψ := ψ) (b := fun j => θ.comp (b j)) (all ▸ m) ⟨m, fits.small, w ▸ fits.wide⟩ ne (fun k => by
    rw [w, width, ← mul_assoc, mul_div_cancel₀ _ κ₀.ne']
    exact mul_le_mul (by fin_cases k <;> simp [(pos _).le]) (le _) (ample _).le s₀.le) u dj oW (pos_of_mul_pos_left (unit ▸ F.degree_pos) M.unit_pos.le) mc mf oc of rc
    fun j => ((Lin.Map.image_comp ..).trans_le (θ.image_mono le_top)).trans (range.trans iso.symm.target).le
  rw [← mul_assoc (rk W), unit] at rank kill
  refine ⟨E, degree, p, mp, rank, fun w good a oa ra => ?_⟩
  refine (w.mean.mono (g := fun y => exc ((∑ j, (diag ι (Bop.val (a j y))).comp (θ.comp (b j))).image (Bop.val (p y)).range) (W ⊓ (M.K (φ.pt y) ψ).pow ι) +
    ε * (F.degree * ψ.area)) fun y => (excess_triangle₄ ..).trans (add_le_add ?_ ((excess_le_dist₂ ..).trans (near ψ (by simp) _)))).trans
      (by rw [Weight.map_add, Weight.const, Weight.IsMean.mass_eq]; linarith [kill w good a oa ra])
  refine (excess_mono₃ (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_) le_rfl).trans ((exc_relImage_le₂ Θ Θ ..).trans (by rw [excess_self₃, zero_add]))
  refine mem_relImage.2 ⟨_, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, ?_⟩
  have rel (j) : Θ.Rel (θ (b j x)) (b j x) := by
    obtain ⟨z, r⟩ := iso.mem_target.1 (mb j (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
    rwa [Lin.Map.rel_graph.1 (graph (show Θ.relSymm.Rel (b j x) z by simpa))]
  unfold Lin.Sub.Rel
  convert sum_mem (t := .univ) fun j _ => diag_mem (On.indep_compl (oa j y) oΘ).symm (rel j) using 1
  ext (i | i) <;> simp [diag_apply]

end SteinbergForms.Cover.Rational
