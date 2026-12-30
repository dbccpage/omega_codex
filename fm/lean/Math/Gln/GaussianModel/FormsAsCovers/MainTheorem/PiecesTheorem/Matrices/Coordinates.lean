import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.PolynomialMatrices

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Letters
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Matrix
open Submodule (span)
open Fintype (card)

variable {K F α β γ : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] [Fintype γ] {v : ℝ × ℝ} {r n : ℝ} (R : Letters K F) (S : Twin K F)

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.area_diag (p : 0 ≤ n) : area (n, n) = n ^ 2 := by simp [area, p, sq]

structure IsCoords (G : R.Λ → β → Up F) : Prop where
  obeys : R.Obeys S G
  univ {γ : Type} [Fintype γ] {G' : R.Λ → γ → Up F} : R.Obeys S G' → ∃ A : Matrix γ β (Up F), ∀ e, A *ᵥ G e = G' e
  large {α : Type} [Fintype α] (e : α → R.Λ) {r : ℝ} : Mx.rk (mx G e) < r → ∀ᶠ n : ℝ in atTop, Rk (R.image S e (n, n)) ⊥ ≤ .ofReal (r * n ^ 2)

variable {R S}

theorem card_le {e : α → R.Λ} {z : Matrix α β (Up F)} (l : S.cols α v ⊓ (R.sum e v).ker ≤ (lin K z).range) (a : 0 < area v) (p : 0 ≤ r)
    (h : Rk (R.image S e v) ⊥ ≤ .ofReal (r * area v)) : card α ≤ r + Mx.rk z := by
  have k := (Rk.map_add_ker (R.sum e v) (S.cols α v)).ge.trans (add_le_add h (S.even_cols inf_le_left l))
  have := Mx.rk_nonneg z
  rw [S.Rk_cols, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), ← add_mul] at k
  exact le_of_mul_le_mul_right k a

theorem eventually_image {y : Matrix γ α (Up F)} {z : Matrix γ β (Up F)} {D : ℝ} (p : ∀ a b, S.IsPoly 0 (y a b)) (q : ∀ a b, S.IsPoly (D, D) (z a b))
    (l : Rk (Mx.img y) (Mx.img z) < .ofReal r) : ∀ᶠ n : ℝ in atTop, Rk (S.image y (n, n)) (S.image z ((n, n) - (D, D))) ≤ .ofReal (r * n ^ 2) := by
  have pos := ENNReal.ofReal_pos.1 (bot_le.trans_lt l)
  have Z := Mx.rk_nonneg z
  have k : Mx.rk (fromCols y z) < r + Mx.rk z := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity), ENNReal.ofReal_add pos.le Z]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top l)
    rw [← Mx.Rk_img, ← Mx.Rk_img, ← Rk.sup_self (Mx.img y), Rk.add_of_le le_sup_right bot_le]
    exact Rk.mono_left (by rintro _ ⟨x, rfl⟩; rw [Mx.lin_apply, fromCols_mulVec]; exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩)
  have t := ((((tendsto_const_nhds (x := D)).div_atTop tendsto_id).const_sub 1).pow 2).const_mul (Mx.rk z) |>.const_add r
  filter_upwards [t.eventually_const_le (by simpa using k), eventually_gt_atTop 0, eventually_ge_atTop D] with n le n0 big
  have a := S.even_cols (v := (n, n)) (z := fromCols y z) (X := S.image y (n, n) ⊔ _) (sup_le (by have := S.image_le (v := (n, n)) p; rwa [sub_zero] at this) (S.image_le q))
    (sup_le (by rintro _ ⟨x, -, rfl⟩; exact ⟨Sum.elim x 0, funext fun _ => by simp [lin_apply]⟩) (by rintro _ ⟨x, -, rfl⟩; exact ⟨Sum.elim 0 x, funext fun _ => by simp [lin_apply]⟩))
  rw [← Rk.add_of_le le_sup_right bot_le, Rk.sup_self] at a
  grw [← S.le_Rk_image z] at a
  refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top a).trans ?_
  rw [Prod.mk_sub_mk, area_diag n0.le, area_diag (sub_nonneg.2 big), ← ENNReal.ofReal_sub _ (by positivity)]
  dsimp at le; field_simp at le
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem exists_finset {M : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] {X : Submodule Kᵐᵒᵖ M} {B : Set M} {r} (g : X.FG) (l : Rk X (span _ B) < r) :
    ∃ t : Finset B, Rk X (⨆ f ∈ t, Kᵐᵒᵖ ∙ f.1) < r := by
  have m : Monotone fun t : Finset B => ⨆ f ∈ t, Kᵐᵒᵖ ∙ f.1 := fun _ _ l => biSup_mono l
  rwa [← iInf_lt_iff, ← Rk.iSup_right (i := ∅) m.directed_le (Rk_ne_top g _), ← iSup_eq_iSup_finset, ← Submodule.span_range_eq_iSup, Subtype.range_coe]

set_option maxHeartbeats 600000 in
theorem IsRow.exists_coords (h : R.IsRow S) : ∃ (k : ℕ) (G : R.Λ → Fin k → Up F), R.IsCoords S G := by
  classical
  let B : Set (R.Λ →₀ Up F) := {f | ∃ (α : Type) (_ : Fintype α) (e : α → R.Λ) (z : _), R.Kills S e z ∧ ∑ i, .single (e i) (z i) = f}
  let N := span (Up F)ᵐᵒᵖ B
  let δ {α : Type} [Fintype α] (e : α → R.Λ) := Free.comb (C := Up F) fun i => Finsupp.single (e i) (1 : Up F)
  have val {α : Type} [Fintype α] (e : α → R.Λ) (z) : δ e z = ∑ i, .single (e i) (z i) := by simp [δ]
  have zero {α : Type} [Fintype α] {e : α → R.Λ} {z} (k : R.Kills S e z) : N.mkQ (δ e z) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, _, _, _, k, (val ..).symm⟩)
  obtain ⟨k, lt⟩ := ENNReal.exists_nat_gt h.finite
  obtain ⟨ι, null⟩ := exists_embedding (K := Up F) (M := _ ⧸ N) (n := k) <| Rk_le_of_finite fun n x _ => by
    choose f e using fun b => N.mkQ_surjective (x b)
    let s := Finset.univ.biUnion (f · |>.support)
    obtain ⟨z, -, kills, l⟩ := h.relations (fun i : s => i.1) 1
    have one : area 1 = 1 := by simp [area]
    refine (Rk.mono_left (X' := (N.mkQ ∘ₗ δ fun i : s => i.1).range) (Submodule.span_le.2 (Set.range_subset_iff.2 fun b => ⟨(f b ·), ?_⟩))).trans ?_
    · rw [← e, LinearMap.comp_apply, val, Finset.sum_coe_sort s fun i => Finsupp.single i (f b i),
        ← (f b).sum_of_support_subset (Finset.subset_biUnion_of_mem (f · |>.support) (Finset.mem_univ b)) _ (by simp), Finsupp.sum_single]
    rw [Rk.range_left]
    refine (Rk.anti_right (Y' := Mx.img z) ?_).trans ?_
    · rintro _ ⟨t, rfl⟩
      rw [Mx.lin_apply, mulVec_eq_sum]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (zero (kills j))
    rw [Mx.Rk_top_img, ENNReal.ofReal_le_natCast, sub_le_iff_le_add]
    exact card_le l (by simp [one]) k.cast_nonneg ((Rk.mono_left le_top).trans (by simpa [one] using lt.le))
  have eq {α : Type} [Fintype α] (e : α → R.Λ) (z) : mx (fun e => ι (N.mkQ (.single e 1))) e *ᵥ z = ι (N.mkQ (δ e z)) := by
    simp only [δ, Free.comb_apply, map_sum, LinearMap.map_smul, mulVec_eq_sum]; rfl
  refine ⟨k, fun e => ι (N.mkQ (.single e 1)), fun α _ e z k => by rw [eq, zero k, map_zero], fun {γ} _ G o => ?_, fun {α} _ e r l => ?_⟩
  · obtain ⟨E, s⟩ := exists_shows null
    obtain ⟨A, -, e⟩ := s.exists_matrix (N.liftQ (Finsupp.lsum ℕ fun e => Mx.lin (mx G fun _ : Unit => e) ∘ₗ .pi fun _ => .id) <| Submodule.span_le.2 <| by
      rintro _ ⟨α, _, e, z, k, rfl⟩; exact funext fun r => by simpa [mulVec, dotProduct] using congrFun (o k) r)
    exact ⟨A, fun _ => (e _).trans (funext fun _ => by simp [mulVec, dotProduct])⟩
  have pos := (Mx.rk_nonneg _).trans_lt l
  replace l : Rk (δ e).range N < .ofReal r := by
    refine lt_of_le_of_lt ?_ ((Mx.Rk_img _).trans_lt ((ENNReal.ofReal_lt_ofReal_iff pos).2 l))
    rw [Mx.img, show Mx.lin _ = ι ∘ₗ N.mkQ ∘ₗ δ e from LinearMap.ext (eq e), LinearMap.range_comp, LinearMap.range_comp, Rk.map_bot]
    simpa [null, Rk.map_bot] using Rk.triangle ((δ e).range.map N.mkQ) ι.ker ⊥
  obtain ⟨t, l⟩ : ∃ t : Finset B, Rk (δ e).range (⨆ f ∈ t, (Up F)ᵐᵒᵖ ∙ f.1) < .ofReal r := by
    exact exists_finset (Submodule.fg_range _) l
  let s := Finset.univ.image e ∪ t.biUnion (·.1.support)
  let y : Matrix s α (Up F) := .of fun l i => Finsupp.single (e i) 1 l
  let z : Matrix s t (Up F) := .of fun l f => f.1.1 l
  have key {β : Type} [Fintype β] (e : β → R.Λ) (z : β → Up F) {f : R.Λ →₀ Up F} (k : ∑ i, .single (e i) (z i) = f) (sub : f.support ⊆ s) (v x) :
      ∑ l : s, R.ψ l v (f l • x) = ∑ i, R.ψ (e i) v (z i • x) := by
    rw [Finset.sum_coe_sort s fun l => R.ψ l v (f l • x), ← f.sum_of_support_subset sub (fun l z => R.ψ l v (z • x)) (by simp), ← k,
      ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_smul])]; simp
  have poly {u c} (p : S.IsPoly u c) (a b : R.Λ) : S.IsPoly u (Finsupp.single a c b) := by rw [Finsupp.single_apply]; split_ifs; exacts [p, .zero]
  obtain ⟨D, k⟩ := Eventually.exists (f := (atTop : Filter ℝ)) <| eventually_all.2 fun f : t => show
      ∀ᶠ D : ℝ in atTop, (∀ l, S.IsPoly (D, D) (z l f)) ∧ ∀ v, ∀ x ∈ S.O (v - (D, D)), ∑ l : s, R.ψ l v (z l f • x) = 0 by
    obtain ⟨β, _, e, c, k, eq⟩ := f.1.2
    refine k.mono fun D k => ⟨fun l => ?_, fun v x m => (key e c eq ((Finset.subset_biUnion_of_mem (·.1.support) f.2).trans Finset.subset_union_right) v x).trans
      ((R.sum_apply ..).symm.trans (k.2 v x m))⟩
    simp only [z, of_apply, ← eq, Finsupp.finsetSum_apply]
    exact Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => poly (k.1 i) ..
  refine (eventually_image (y := y) (z := z) (fun _ _ => poly .one ..) (fun l f => (k f).1 l) (lt_of_le_of_lt ?_ l)).mono fun n => le_trans ?_
  · refine le_trans (Rk.mono ?_ (Submodule.map_le_iff_le_comap.2 (iSup₂_le fun f m => (Submodule.span_singleton_le_iff_mem ..).2 ⟨Pi.single ⟨f, m⟩ 1, ?_⟩)))
      (Rk.map_le (LinearMap.pi fun l : s => Finsupp.lapply l.1) ..)
    · rintro _ ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, by simp only [δ, Free.comb_apply, map_sum, LinearMap.map_smul, Mx.lin_apply, mulVec_eq_sum]; rfl⟩
    · rw [Mx.lin_apply, mulVec_single_one]; rfl
  refine le_trans (Rk.mono ?_ ?_) (Rk.map_le (R.sum (fun l : s => l.1) (n, n)) ..)
  · rintro _ ⟨x, m, rfl⟩
    refine ⟨_, ⟨x, m, rfl⟩, ?_⟩
    simp only [sum_apply, lin_apply, map_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => (key (fun _ : Unit => e i) 1 (by simp) (Finsupp.support_single_subset.trans (by simp [s])) ..).trans (by simp))
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    simp only [sum_apply, lin_apply, map_sum]
    exact Finset.sum_comm.trans (Finset.sum_eq_zero fun f _ => (k f).2 _ _ (m f trivial))

theorem IsCoords.exists_copy {G : R.Λ → β → Up F} (c : R.IsCoords S G) (h : R.IsRow S) (e : α → R.Λ) {X : Type} [MulAction 𝔖 X] [Nominal X] (x : X) :
    ∃ g : 𝔖, Lies S.Aᶜ (g • x) ∧ ∀ y : Matrix α α (Up F), mx G e * y = 0 → mx G e * y.map (MulSemiringAction.toRingHom 𝔖 _ g) = 0 := by
  classical
  choose z off kills l using fun n : ℕ => h.relations e (n, n)
  obtain ⟨g, fix, away⟩ := (lies_pi.2 fun n => lies_pi.2 fun i => lies_pi.2 (off n i)).exists_copy S.countable (Nominal.lies x)
  refine ⟨g, away, fun y null => Mx.rk_eq_zero.1 ((le_of_forall_pos_le_add fun ε p => ?_).antisymm (Mx.rk_nonneg _))⟩
  obtain ⟨n, large, pos⟩ := ((tendsto_natCast_atTop_atTop.eventually ((c.large e (lt_add_of_pos_right _ p)).and (eventually_gt_atTop 0)))).exists
  set φ := MulSemiringAction.toRingHom 𝔖 (Up F) g
  replace fix : (z n).map φ = z n := congrFun fix n
  have a := card_le (r := Mx.rk (mx G e) + ε) (l n) (by rw [area_diag pos.le]; positivity) (by linarith [Mx.rk_nonneg (mx G e)]) (by rwa [area_diag pos.le])
  have b := Mx.rk_sylvester (fromRows ((mx G e).map φ) (mx G e)) (z n)
  have k := rk_add_rk_le (y := fromCols (1 : Matrix β β (Up F)) (0 : Matrix β β (Up F))) (z := fromRows ((mx G e).map φ) (mx G e)) (p := y.map φ) (by
    simp [fromCols_mul_fromRows, ← Matrix.map_mul, null])
  rw [fromRows_mul, c.obeys.mul (kills n), show (mx G e).map φ * z n = 0 by rw [← fix, ← Matrix.map_mul, c.obeys.mul (kills n)]; simp, fromRows_zero, Mx.rk_zero] at b
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Mx.rk_map (Laurent.rank_smul g), fromRows_mul] at k
  linarith [show Mx.rk (mx G e * y.map φ) ≤ _ from Mx.rk_submatrix_le (fromRows ((mx G e).map φ * y.map φ) (mx G e * y.map φ)) .inr id]

end FormsAsCovers.Summit.Prime.Yoneda.Letters
