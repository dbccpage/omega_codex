import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.LineBasis
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.MonomialGenerators

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open Generate (std_mono excess_image_le₂)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι μ α : Type} [Fintype ι] [Fintype μ] [Fintype α]
  {S U : Set Site} {A B : Y.Pt → K.Sub Unit} {f : Y.Pt → Bop K} {P z : ι → Y.Pt → Bop K} {t u v w : Fin 2 → ℝ} {e η r s : ℝ}

set_option linter.unusedSectionVars false

noncomputable def worst (U : Set Site) (B : Y.Pt → K.Sub Unit) (r : ℝ) (u : Fin 2 → ℝ) := hallSub U ⊤ r (Y.frame (std n u)) (sections Y _ B)

theorem worst_le : worst U B r u ≤ Y.frame _ := hallSub_le

theorem worst_min (far : Disjoint Y.sites U) (l : r ≤ 1) {V} (o : On Uᶜ V) (le : V ≤ Y.frame (std n u)) :
    exc (worst U B r u) (sections Y _ B) - r * rk (worst U B r u) ≤ exc V (sections Y _ B) - r * rk V := by
  have := hallRank_le (S := U) (N := ⊤) (r := r) (J := sections Y _ B) (Class.top _) (On.mono (Y.on_frame (std n u)) far.subset_compl_right) (by simpa) o le
  simp only [hallRank, pow_top, inf_top_eq] at this
  unfold worst; linarith

theorem image_worst (b : Fam Y U B) (c : U.Countable) (far : Disjoint Y.sites U) (lt : s < r) (l : r ≤ 1) (h : Y.Acts (std n u) (std n v) f) :
    (Y.act _ _ f).image (worst U B s u) ≤ worst U B r v := by
  have on (r u) : On Y.sites (worst U B r u) := hallSub_on (Class.top _) (Y.on_frame _) (Set.union_comm .. ▸ b.reads.on_sections c b.on)
  wlog o : Off U f generalizing f
  · obtain ⟨g, fix, o⟩ := Y.exists_fixing (a := fun _ : Unit => f) (fun _ => ⟨_, h.1⟩) Y.countable c far
    have := this ⟨Y.perm_mem g h.1, h.2.perm fix⟩ (o ())
    rwa [Y.act_perm h.1 h.2 fix, ← On.fixed (on s u) fix, ← On.fixed (on r v) fix, ← Hom.map_image, Emb.le_iff] at this
  obtain ⟨V, -, dV, oV⟩ := exists_sites (a := fun _ : Unit => f) (fun _ => ⟨_, h.1⟩) fun _ => o
  have graph : On Uᶜ (Y.act (std n u) (std n v) f).graph := On.mono (h.on (oV ())) (by grind)
  have off (r u) := On.mono (on r u) far.subset_compl_right
  have sec := b.reads.act_sections h fun y => (On.indep_compl (b.on y) (o y)).symm
  have x := worst_min (B := B) far l (Class.sup _ (Class.HasMap.image graph (off s u)) (off r v)) (sup_le (h.image_le _) worst_le)
  have y := worst_min (B := B) far (lt.le.trans l) (Class.inf _ (off s u) (Class.HasMap.preimage graph (off r v))) (inf_le_left.trans worst_le)
  generalize worst U B s u = X, worst U B r v = Z, Y.act (std n u) (std n v) f = φ at x y sec ⊢
  have a := excess_sup_eq_add₄ X (X ⊓ φ.preimage Z) (sections Y _ B)
  have k := excess_image_le₂ φ X (B := X ⊓ φ.preimage Z ⊔ sections Y _ B) (Z := Z ⊔ sections Y _ B) (by grw [Lin.Map.image_sup, sec, image_le_iff.2 inf_le_right])
  have d := FilledFibreForms.excess_preimage₄ φ X Z
  rw [sup_inf_self] at a; rw [excess_sup_eq_add₄] at x
  refine excess_eq_zero₂.1 (le_antisymm (nonpos_of_mul_nonpos_right ?_ (sub_pos.2 lt)) (exc_nonneg ..))
  linear_combination x + y + k - a - r * (rk_sup_add_rk_inf (φ.image X) Z - excess_eq_rank_sub_rank_inf₂ (φ.image X) Z) + s * (d - excess_eq_rank_sub_rank_inf₂ X (φ.preimage Z))

theorem excess_image_le_add_excess_image {κ : Type} [Finite κ] (f : K.Map ι κ) (X V Z) : exc (f.image X) Z ≤ exc X V + exc (f.image V) Z :=
  (excess_triangle₄ _ (f.image V) _).trans (add_le_add (f.excess_image_le₄ ..) le_rfl)

theorem Solid.le_excess_sections {M V Z} (h : Solid Y U A B P w η) (sp : Generators.Spanning Y u w M) (eq : (v + fun _ => η) = u) (l : (fun _ => η) ≤ u) (le : V ≤ Y.frame (std n v))
    (ideal : ∀ f, Y.Acts (std n v) (std n u) f → (Y.act _ _ f).image V ≤ Z) :
    (1 - η) * vol Y (u + w) ≤ M * (vol Y u - vol Y v * (1 - η) + exc (Y.frame _) V) + Nat.card ι * exc Z (sections Y (std n u) B) := by
  obtain ⟨J, _, a, rfl, row, -, spans⟩ := sp ∅ Set.countable_empty
  have hA {v} (j) : Y.Acts (std n v) (std n (v + w)) (a j) := acts (row j).1.1 (row j).2
  obtain ⟨c, p, mc, rank, mp, o, ins⟩ : ∃ (c : _) (p : ι × J → _), c ∈ Y.forms (std n fun _ => η) ∧ 1 - η ≤ Y.gauss.rank c ∧ (∀ j, p j ∈ Y.forms (std n fun _ => η)) ∧
      (∀ j : Option _, Off Y.sites (j.elim c p)) ∧ ∀ j, Inside B (P j.1 * a j.2 * c - p j) := by
    obtain ⟨t, le, k⟩ := ((eventually_ge_atTop fun _ => η).and (eventually_all.2 fun i => Base.range (h.base i) (h.off i) le_rfl)).exists
    have q := vol_pos (Y := Y) fun _ => h.pos
    obtain ⟨c, m, r, p, mp, ins⟩ := exists_quotient (z := fun (j : ι × J) (_ : Unit) => P j.1 * a j.2) (P := col fun _ : Unit => 1) (e := 0) h.fam h.countable h.far
      (fun j _ => (k j.1).1.mul (hA j.2)) (fun _ _ => acts_one le) (mul_pos q h.pos) fun j => le_of_eq <| excess_eq_zero₂.2 <| by
        rw [range_col, range_col]
        refine (column_le fun _ => ?_).trans ((right_sup (κ := Unit) (Y.act (std n fun _ => η) (std n t) 1).range (sections Y _ B)).trans_le (sup_le_sup_right (fun x m => ?_) _))
        · rw [(k j.1).1.act_mul (hA j.2), image_comp]; exact (image_mono _ le_top).trans (k j.1).2
        obtain ⟨y, -, e⟩ := mem_image.1 (mem_right.1 m ())
        exact mem_image.2 ⟨y, mem_top, by simp [e]⟩
    obtain ⟨T, cT, dT, oT⟩ := exists_sites (a := a) (fun j => ⟨_, (row j).1.1⟩) (row · |>.2)
    obtain ⟨g, fix, o⟩ := Y.exists_fixing (a := fun j : Option _ => j.elim c (p · ())) (Option.rec ⟨_, m⟩ fun j => ⟨_, mp j ()⟩) (h.countable.union cT) Y.countable
      (h.far.union_right dT).symm
    refine ⟨g • c, (g • p · ()), Y.perm_mem g m, by rw [Y.gauss.rank_perm]; nlinarith, fun _ => Y.perm_mem g (mp ..), Option.rec (o none) (o <| some ·), fun j => ?_⟩
    simpa [fun y => On.fixed (On.inl (h.fam.on y)) fix, smul_sub, smul_eq_self (h.on j.1) fun s m => fix s (.inl m), smul_eq_self (oT j.2) fun s m => fix s (.inr m)]
      using (ins j ()).perm g
  have hc : Y.Acts (std n v) (std n u) c := acts mc (o none) eq.le
  obtain ⟨t, lt, act, -, big⟩ := (h.eventually l).exists
  have one := acts_one (Y := Y) lt
  let N := univ.sup fun j => (Y.act (std n u) (std n (u + w)) (a j)).image ((Y.act (std n v) (std n u) c).image V)
  have full : exc (Y.frame _) N ≤ Fintype.card J * (vol Y u - vol Y v * (1 - η) + exc (Y.frame _) V) := by
    have : Y.frame (std n (u + w)) ≤ univ.sup fun j => (Y.act (std n u) (std n (u + w)) (a j)).image (Y.frame _) := by
      simpa [Hom.map_finsetSup, (hA _).image_frame] using span.mono (spans u le_rfl _ rfl)
    refine (excess_mono₃ this le_rfl).trans ((exc_finsetSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (nsmul_eq_mul ..)))
    grw [Lin.Map.excess_image_le₄, excess_triangle₄ _ ((Y.act (std n v) (std n u) c).image (Y.frame _)), Lin.Map.excess_image_le₄, excess_of_ge₂ (hc.image_le _), hc.image_frame,
      ← Y.gauss.le_rk_act hc]
    unfold vol; gcongr; exact rk_nonneg _
  have sub : (column Y (u + w) t P).image N ≤ ((Y.act (std n u) (std n t) 1).image Z ⊔ sections Y _ B).right ι := column_le fun i => image_le_iff.2 <|
    Finset.sup_le fun j _ => image_le_iff.2 <| image_le_iff.2 fun x m => by
      have hp : Y.Acts (std n v) (std n u) (p (i, j)) := acts (mp _) (o (some _)) eq.le
      have := (show Inside B (P i * a j * c - 1 * p (i, j)) by simpa using ins (i, j)).range_le h.fam ((((act i).mul (hA j)).mul hc).sub (one.mul hp)) (mem_image.2 ⟨x, mem_top, rfl⟩)
      rw [(((act i).mul (hA j)).mul hc).act_sub (one.mul hp), ((act i).mul (hA j)).act_mul hc, (act i).act_mul (hA j), one.act_mul hp] at this
      simp only [mem_preimage]
      exact mem_sup.2 ⟨_, mem_image.2 ⟨_, ideal _ hp (mem_image.2 ⟨x, m, rfl⟩), rfl⟩, _, this, by simp⟩
  have range : (column Y (u + w) t P).range = (column Y (u + w) t P).image (Y.frame _) := by
    rw [← image_comp]; congr 1; ext x k
    simpa using congr($((act k.1).comp_one) x k.2).symm
  grw [big, ← le_null, range, excess_image_le_add_excess_image _ _ N, full, sub, excess_right₃, excess_sup_self₆, excess_image_le₂ _ Z (h.image_sections lt)]

variable (Y) in
theorem exists_spans (pw : 0 ≤ w) (pu : ∀ k, 0 < u k) (p : 0 < e) : ∃ k : ℕ, ∀ᶠ η in 𝓝 0, ∀ {ι : Type} [Fintype ι] {U A B} {P : ι → _}, Solid Y U A B P w η →
    ∃ G : K.Sub Unit, On Y.sitesᶜ G ∧ Nat.card ι * rk G ≤ k ∧ Nat.card ι * exc (Y.frame (std n u)) (Y.frame _ ⊓ G.pow _ ⊔ sections Y _ B) ≤ e := by
  obtain ⟨M, sp⟩ := Generators.exists_spanning Y pu w
  obtain ⟨k, pk, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (M * (2 * vol Y (u + w)))).eventually_lt_const p)).exists
  have cont : Continuous fun η => slack Y (u + w) η + η + M * (vol Y u - vol Y (u - fun _ => η) * (1 - η) + 2 * ((1 + η) * vol Y (u + w)) / k) := by unfold slack; fun_prop
  refine ⟨k, ?_⟩
  filter_upwards [cont.continuousAt.eventually_lt (x₀ := 0) (continuousAt_const (y := e)) (by simpa [slack, ← Pi.zero_def, mul_div_assoc] using big),
    eventually_all.2 fun i => eventually_le_nhds (half_pos (pu i))] with η small half ι _ U A B P h
  obtain l | l := le_total (Nat.card ι : ℝ) k
  · exact ⟨⊤, Class.top _, by simpa using l, by simp [excess_eq_zero₂.2 le_sup_left, p.le]⟩
  have pN : (0 : ℝ) < Nat.card ι := (Nat.cast_pos.2 pk).trans_le l
  obtain ⟨r, eq⟩ : ∃ r : ℝ, Nat.card ι * r = k := ⟨_, mul_div_cancel₀ _ pN.ne'⟩
  have pr : 0 < r := pos_of_mul_pos_right (eq ▸ Nat.cast_pos.2 pk) pN.le
  have one : r ≤ 1 := by nlinarith
  obtain ⟨δ, q, tiny⟩ := exists_pos_mul_lt h.pos (Nat.card ι * (vol Y u + 1))
  obtain ⟨Q, G, C, -, rank, dQ, hall, near⟩ := exists_isHall (k := ⊤) (J := fun _ : Unit => sections Y (std n u) B) (N := ⊤) IsRich.out h.countable Y.countable trivial
    (Class.top _) pr.le (by simpa) q fun _ => le_baseConstantPart trivial
  obtain ⟨J, mem, near⟩ := (near ()).2
  have a := hall.near (On.mono (Y.on_frame (std n u)) (h.far.union_right dQ).subset_compl_right) mem (sections Y _ B)
  simp only [hallRank, pow_top, inf_top_eq, rank] at a
  have b := h.le_excess_sections (sp w ⟨pw, le_rfl⟩) (sub_add_cancel ..) (fun i => by linarith [half i, pu i]) worst_le fun _ => image_worst h.fam h.countable h.far (half_lt_self pr) one
  have c : exc (Y.frame _) (worst U B (r / 2) (u - fun _ => η)) ≤ 2 * ((1 + η) * vol Y (u + w)) / k := by
    have x := worst_min (B := B) h.far ((half_le_self pr.le).trans one) (On.mono (Y.on_frame (std n (u - fun _ => η))) h.far.subset_compl_right) le_rfl
    have y := h.card_mul_excess_frame_sections_le_vol (u := u - fun _ => η) fun i => by simp; linarith [half i]
    rw [show ((u - fun _ => η) + w + fun _ => η) = u + w by abel] at y
    rw [le_div_iff₀ (Nat.cast_pos.2 pk), excess_of_ge₂ worst_le, ← eq]
    linear_combination 2 * y + 2 * Nat.card ι * (x + exc_nonneg (worst U B (r / 2) (u - fun _ => η)) (sections Y _ B))
  refine ⟨G, On.mono hall.on_sites (h.far.union_right dQ).subset_compl_left, (rank ▸ eq).le, ?_⟩
  have d := excess_add_le₃ (X := Y.frame (std n u)) (M := Y.frame _ ⊓ G.pow _) (Z := sections Y _ B) (le_sup_of_le_left inf_le_left)
  have few := h.card_mul_excess_frame_sections_le_vol (u := u) fun i => by linarith [half i, pu i]
  have z := mul_nonneg pr.le (sub_nonneg.2 (rk_mono (worst_le (U := U) (B := B) (r := r) (u := u))))
  rw [← worst, ← vol] at a; rw [← vol] at z; unfold slack at small
  linear_combination (Nat.card ι : ℝ) * (d + a + z + near) + few + b + (M : ℝ) * c + small + tiny

variable (Y α) in
theorem eventually_generate (pw : 0 ≤ w) (p : 0 < e) : ∃ k : ℕ, ∀ᶠ η in 𝓝 0, ∀ {ι : Type} [Fintype ι] {U A B} {P : ι → _} {g : α → _}, Solid Y U A B P w η →
    (∀ a, g a ∈ Y.forms (std n w) ∧ Off Y.sites (g a)) → ∃ (t : ι → Fin k → Bop K) (c : _) (F : α → Fin k → _), Y.Narrow e c ∧ (∀ a l, F a l ∈ Y.forms (e • std n 1)) ∧
      ∀ a i, Inside B (P i * g a * c - ∑ l, (fun _ => t i l) * F a l) := by
  have q := half_pos (mul_pos (vol_pos (Y := Y) fun _ => p) p)
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt q (Fintype.card α)
  obtain ⟨k, spans⟩ := exists_spans Y pw (fun _ => p) pos
  refine ⟨k, ?_⟩
  filter_upwards [spans, eventually_le_nhds p] with η spans l ι _ U A B P g h hg
  obtain ⟨G, oG, rank, full⟩ := spans h
  obtain ⟨φ, -, oφ, -, -, -, all⟩ := exists_basis (Fin k) (lat_le_ball (G.pow ι)).within (by simpa using rank) Y.countable (lies_lat.2 (Class.pow _ oG))
  obtain ⟨τ, rfl⟩ := FilledFibreForms.exists_toMap (all.trans_le (lat_le_ball _)).within
  have o (i l) : (τ i l).On Y.sitesᶜ := (HodgeMetricFramesVote.on_ev (a := τ.map fun c (_ : Unit) => c) (y := ())).1 (by rwa [← HodgeMetricFramesVote.toMap_eq]) i l
  obtain ⟨t, le, act, sub, -⟩ := (h.eventually (u := fun _ => e) fun _ => l).exists
  have one := acts_one (Y := Y) le
  have hG (a) : Y.Acts (std n fun _ => e) (std n ((fun _ => e) + w)) (g a) := acts (hg a).1 (hg a).2
  obtain ⟨c, m, r, F, mF, ins⟩ := exists_quotient (u := fun _ => e) (z := fun a i => P i * g a) (P := .of fun i l _ => τ i l) (e := δ) h.fam h.countable h.far
    (fun a i => (act i).mul (hG a)) (fun i l => by simpa using one.mul (.const (o i l))) q fun a => by
      have x : (column Y (fun _ => e) t (P · * g a)).range ≤ (column Y ((fun _ => e) + w) t P).range :=
        image_le_iff.2 fun x _ => mem_preimage.2 (mem_image.2 ⟨Y.act _ _ (g a) x, mem_top, by simp [(act _).act_mul (hG a)]⟩)
      have y : ((Y.act (std n fun _ => e) (std n t) 1).image (Y.frame _ ⊓ G.pow _)).right ι ≤ (acting Y (fun _ => e) t (.of fun i l _ => τ i l)).range := fun z m => by
        choose x m eq using fun i => mem_image.1 (mem_right.1 m i)
        have range : (Bop.toMap τ).range = G.pow ι := by simpa using congr(span $all)
        choose v _ hv using fun j => mem_image.1 (range.ge (show (x · j) ∈ G.pow ι from mem_pow.2 fun i => mem_pow.1 (m i).2 j))
        refine mem_image.2 ⟨fun p => v p.2 p.1, mem_top, funext fun ⟨i, j⟩ => .trans ?_ (congrFun (eq i) j)⟩
        have sum : x i = ∑ l, Reduction.ValuationRanks.Valuations.diag _ (Bop.val (τ i l)) (v · l) := funext fun j => by
          simpa [Bop.toMap_apply, Reduction.ValuationRanks.Valuations.diag_apply] using (congrFun (hv j) i).symm
        have comm (l) : Y.act (std n fun _ => e) (std n t) (fun _ => τ i l) = (Y.act _ _ 1).comp (Reduction.ValuationRanks.Valuations.diag _ (Bop.val (τ i l))) := by
          rw [← one_mul fun _ => τ i l, one.act_mul (.const (o i l)), Y.act_const _ (o i l), ← diag_comm (On.indep_compl (by simpa using (acts_one (Y := Y) le_rfl).on (S := ∅) (by simp)) (o i l)),
            ← Lin.Map.comp_assoc, one.comp_one]
        simp [sum, comm]
      grw [range_col, x, sub, ← y, ← right_sup, ← right_sup, excess_right₃, ← full, excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, add_zero, ← one.image_frame]
      gcongr; exact excess_image_le₂ _ _ (by grw [Lin.Map.image_sup, h.image_sections le])
  exact ⟨τ, c, F, by simpa using narrow_of p m (by linarith) 1, by simpa [smul_std] using mF, ins⟩

end SteinbergForms.Canonical.Folding.Cores
