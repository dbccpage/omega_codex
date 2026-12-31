import Gln.GaussianModel.SteinbergForms.Descent.Samples.NarrowComplex
import Gln.GaussianModel.SteinbergForms.Descent.Samples.RegularSections

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {K Ω : Lin} [Tensor K] [Tensor Ω] {h n s d : ℕ} {γ η ε μ δ : ℝ} {Z : Set Site}

variable (h s) in
abbrev Rainbow := {p : (Fin h → Fin s) × Finset (Fin h × Fin s) // ∀ b, (b, p.1 b) ∉ p.2}

def defect (x : Coin h n s → Ω.Sub Unit) (pick : Fin h → Fin n) (r : Rainbow h s) (X : Cx Ω (Finset (Fin h × Fin s ⊕ Fin h))) : ℝ :=
  ((X.koszul ⊤ (.ofFn .inr)).koszul (Sum.elim (fun k => x (picked pick k)) ⊤) (.ofFn fun b => .inl (b, r.1.1 b))).size (r.1.2.disjSum ∅)

def excess (x : Coin h n s → Ω.Sub Unit) (μ M : ℝ) (q : Fin h → Fin n) (X : (Fin h → Fin n) → Cx Ω (Finset (Fin h × Fin s ⊕ Fin h))) : ℝ :=
  ∑ r, ∑ p, defect x p r (X p) / μ ^ (#r.1.2 + h) - M * ∑ S : Finset _, ∑ T, (X q).h 0 (S.disjSum T) / μ ^ #S

structure Computes (L : Matrix (Vertex h n s) (Vertex h n s) (Op K) →₀ ℝ) (W : Vertex h n s → Set Site) (x : Coin h n s → K.Sub Unit) (μ M : ℝ)
    (q : Fin h → Fin n) : Prop where
  lying : L ∈ lying K W
  diagram {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding K Ω) {D : Diagram Ω _} : D.LiesOn (W ·)ᶜ →
    excess (fun k => j (x k)) μ M q (fun p => (D.comap (Vertex.of p) (Vertex.of p).monotone).toTwoTermComplex) = combine j.toHom D.dg L
  complex : ∃ N ≥ 0, ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding K Ω) (g : Equiv.Perm Site) {E : Cx Ω _}, E.In (fun w => On (g '' W w)ᶜ) →
    combine ((perm g).toHom.comp j.toHom) E.dg L ≤
      excess (fun k => perm g (j (x k))) μ M q (fun p => E.comap (Vertex.of p) (Vertex.of p).monotone) + N * ∑ w, off E w

theorem exists_computes [Complete K] [IsRich K] {V : Coin h n s → Set Site} {π : Coin h n s → Op K} (d : Pairwise fun k l => Disjoint (V k) (V l))
    (p : ∀ k, π k * π k = π k ∧ On (V k) (π k).graph) {W : Vertex h n s → Set Site} (w : ∀ v, ∀ k ∉ used v, V k ⊆ W v) (m : 0 < μ) (M q) :
    ∃ L, Computes L W (fun k => (π k).range) μ M q := by
  choose L l H using fun (r : Rainbow h s) q => exists_combination (V := Sum.elim (fun k => V (picked q k)) fun _ => ∅) (π := Sum.elim (fun k => π (picked q k)) 1)
    (l := (List.ofFn fun b => .inl (b, r.1.1 b)) ++ .ofFn .inr) (W := W) (by rintro (a | a) (b | b) n; exacts [d (by grind [picked_apply]), by simp, by simp, by simp])
    (Sum.forall.2 ⟨fun _ => p _, by simp⟩) (by simp +contextual [List.nodup_append, List.nodup_ofFn, Function.Injective]) (r.1.2.disjSum ∅) (Vertex.of q)
    (Sum.forall.2 ⟨fun k R i => w _ _ (by simpa [Vertex.of]), by simp⟩)
  have e {Ω : Lin} [Tensor Ω] (φ : GaussianFoundations.Hom K Ω) (r : Rainbow h s) (q) (X : Cx Ω _) : defect (fun k => φ (π k).range) q r X =
      (X.koszul (fun k => φ (Sum.elim (fun k => π (picked q k)) 1 k).range) ((List.ofFn fun b => .inl (b, r.1.1 b)) ++ .ofFn .inr)).size (r.1.2.disjSum ∅) := by
    have : (1 : Op K).range = ⊤ := by ext; simp
    rw [koszul_append, defect, koszul_congr (x := ⊤), koszul_congr (x := Sum.elim _ _)] <;> simp [this]
  have o {Ω : Lin} [Tensor Ω] (φ : GaussianFoundations.Hom K Ω) (D : Dg Ω (Vertex h n s)) (v) : combine φ D (.single (.single v v 1) 1) = exc (D.top v) (D.bot v) := by
    rw [combine, Finsupp.linearCombination_single, one_smul, ← Dg.rank_single]
    exact congrArg _ ((Matrix.map_single v v 1 (Op.mapHom φ)).trans (by rw [map_one]))
  refine ⟨∑ r, ∑ p, (μ ^ (#r.1.2 + h))⁻¹ • L r p - M • ∑ S : Finset _, ∑ T, (μ ^ #S)⁻¹ • .single (.single ⟨q, S.disjSum T⟩ ⟨q, S.disjSum T⟩ 1) 1,
    sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (l ..)) (Submodule.smul_mem _ _ <| sum_mem fun _ _ => sum_mem fun _ _ =>
      Submodule.smul_mem _ _ <| Finsupp.single_mem_supported _ _ fun w' w => ?_), fun j D i => ?_,
    ∑ r : Rainbow h s, ∑ _ : Fin h → Fin n, (μ ^ (#r.1.2 + h))⁻¹ * (2 * 2 ^ (h + h)), by positivity, fun j g E i => ?_⟩
  · rw [Matrix.single_apply]; split_ifs with e; exacts [by simp [← e.1, ← e.2], by simp]
  · simp only [excess, e j.toHom, (H _ _ j.toHom 1 (by simp)).1 D (by simpa using! i), map_sub, map_sum, map_smul, o, (presents_toComplex _).h_eq, smul_eq_mul,
      div_eq_inv_mul]; rfl
  simp only [excess, map_sub, map_sum, map_smul, o, smul_eq_mul, div_eq_inv_mul]
  rw [sub_add_eq_add_sub]; refine sub_le_sub ?_ le_rfl
  simp only [sum_mul, ← sum_add_distrib, mul_assoc, ← mul_add]; gcongr with r _ p
  refine ((H r p _ g (by simp)).2 E i).trans_eq ?_
  rw [← e]; simp

variable [Complete Ω] [IsRich Ω]

variable (Ω) in
theorem eventually_defect (p : 0 < γ) (q : Fin h → Fin n) (r : Rainbow h s) (e : 0 < δ) : ∀ᶠ ε in 𝓝[>] 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {x Q μ},
    General C x Q ε → (C.μ = fun _ => μ) → ∀ t : Trial γ C, Disjoint t.Z (⋃ k, Q k) → t.G.In (C.within (On (⋃ k, Q k)ᶜ)) →
      defect x q r ((t.ω.act t.G).comap (Vertex.of q) (Vertex.of q).monotone) / μ ^ #r.1.2 ≤ γ ^ h * (μ ^ h *
        ((cond C).at (delta (univ.image fun b => ((b, r.1.1 b), q b)) + Form.plain (unselectedIndices q) fun _ => bias γ) (r.1.2.map (picked q))).mass (obj C t.G) +
          δ * C.size t.G) + (∑ S, 2 ^ h / C.unit S) * (t.η * C.size t.G) := by
  obtain ⟨⟨i, S⟩, r⟩ := r
  obtain ⟨l, hl⟩ : ∃ l, l = (List.ofFn fun b => (b, i b)).map (picked q) := ⟨_, rfl⟩
  have nd : l.Nodup := by simp +contextual [hl, List.nodup_ofFn, Function.Injective]
  have fin : l.toFinset = univ.image fun b => ((b, i b), q b) := by ext; simp [hl]
  have dis : Disjoint l.toFinset (unselectedIndices q) := by simp [fin, disjoint_left]
  filter_upwards [eventually_general Ω (S := S.map (picked q)) nd (isHeavy_plain_const (unselectedIndices q) p).weak dis (by simpa [fin, disjoint_right] using r) e]
    with ε H C x Q μ gen m t z g
  replace H := H (fun k _ => gen.out k) gen.pairwise g
  rw [unit_eq m, List.toFinset_card_of_nodup nd, show l.length = h by simp [hl]] at H
  obtain ⟨c, sub, corner⟩ := t.honest.corner
  obtain ⟨i₁⟩ := koszul_comm (G := (t.ω.act t.G).comap (Vertex.of q) (Vertex.of q).monotone) (l := .ofFn .inr) (m := .ofFn fun b => .inl (b, i b))
    (List.nodup_ofFn.2 Sum.inr_injective) (by simp) ⊤ (Sum.elim (fun k => x (picked q k)) ⊤)
  obtain ⟨i₂⟩ := koszul_act (T := onto t.ω (Vertex.of q) (Vertex.of q).monotone) (f := picked q) (f' := .inl) (x := x) (x' := Sum.elim (fun k => x (picked q k)) ⊤)
    (fun k => ⟨fun R => by
      rw [← toLeft_disjSum_toRight (u := insert _ R)]; nth_rw 3 [← toLeft_disjSum_toRight (u := R)]
      rw [toRight_insert_inl]; exact (t.honest.sub_eq ..).trans (t.honest.sub_eq ..).symm,
      fun a R => by simp [corner, Vertex.of, low], fun a R => by
        ext ⟨j, u⟩; have := @sub q a (j, u); simp [corner, Vertex.of] at this ⊢; grind⟩) (fun _ => rfl) t.G (.ofFn fun b => (b, i b))
  rw [← hl, List.map_ofFn, onto_act, onto_act] at i₂
  rw [defect, size_eq (i₁.trans (koszulIso i₂ ..)).isQuasi]
  have := t.honest.total (C' := C.drop l.toFinset) (t.honest.disjoint.mono_right all_drop) (isIn_koszul (x := x) (fun k _ => ⟨gen.on k, by
    sites [(gen.out k).on_sites, Set.subset_iUnion Q k, t.honest.disjoint, sites_subset (C := C) k]⟩) t.isIn) q S (agree_drop dis.symm)
  rw [unit_drop, unit_eq m, card_map] at this
  grw [this, H, fin]; gcongr _ + ?_
  rw [mul_left_comm, sum_mul]; refine mul_le_mul_of_nonneg_left (sum_le_sum fun R _ => ?_) t.honest.err_pos.le
  have := C.unit_pos R
  grw [unit_drop, (gen.sections g).size_le nd fun R => (le_div_self (Cx.size_nonneg ..) (C.unit_pos R) unit_le_one).trans (le_size R)]
  simp [hl, div_mul_eq_mul_div]

variable (Ω) in
theorem Slow.exists_excess_le (S : Slow γ h s d) : ∃ M > 0, ∀ {n} (q : Fin h → Fin n) {μ}, 0 < μ → ∀ᶠ ε in 𝓝[>] 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {x Q},
    General C x Q ε → (C.μ = fun _ => μ) → ∃ N ≥ 0, ∀ t : Trial γ C, Disjoint t.Z (⋃ k, Q k) → t.G.In (C.within (On (⋃ k, Q k)ᶜ)) →
      excess x μ (M * (√n ^ h + 1)) q (fun p => (t.ω.act t.G).comap (Vertex.of p) (Vertex.of p).monotone) ≤ N * t.err := by
  obtain ⟨A, pA, mass⟩ := S.exists_mass_le
  obtain ⟨D, pD, sum⟩ := sum_defect_le.{1} h s S.pos
  have pγ := S.pos
  obtain ⟨R, pR, big⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (Fintype.card (Rainbow h s) * (γ ^ h * D)))).exists
  refine ⟨R * A, by positivity, fun {n} q μ pμ => ?_⟩
  obtain ⟨B, pB, size⟩ := exists_size_le_mass (Ω := Ω) (isHeavy_vertex_of_pos (.refl (Coin h n s)) univ univ pγ) (by simp)
  obtain ⟨δ, e, small⟩ := exists_pos_mul_lt pD (Fintype.card (Fin h → Fin n) * B)
  filter_upwards [eventually_all.2 fun r : Rainbow h s => eventually_all.2 fun p : Fin h → Fin n => eventually_defect Ω pγ p r (mul_pos (pow_pos pμ h) e)]
    with ε H C x Q gen m
  have pU : 0 ≤ ∑ S, 2 ^ h / C.unit S := sum_nonneg fun S _ => div_nonneg (by simp) (C.unit_pos S).le
  obtain ⟨N, pN, le⟩ := ((mass C q).mul (M := R * (√n ^ h + 1)) (by positivity)).add
    (Trial.bdd_size.mul (M := Fintype.card (Rainbow h s) * (Fintype.card (Fin h → Fin n) * ((∑ S, 2 ^ h / C.unit S) / μ ^ h))) (by positivity))
  refine ⟨N, pN.le, fun t z g => ?_⟩
  have := (base γ C).mass_nonneg (obj C t.G)
  have key (r : Rainbow h s) (_ : r ∈ univ) : ∑ p, defect x p r ((t.ω.act t.G).comap (Vertex.of p) (Vertex.of p).monotone) / μ ^ (#r.1.2 + h) ≤
      γ ^ h * D * (√n ^ h + 1) * (base γ C).mass (obj C t.G) + Fintype.card (Fin h → Fin n) * ((∑ S, 2 ^ h / C.unit S) / μ ^ h) * (t.η * C.size t.G) := by
    have a := sum_le_sum fun p (_ : p ∈ univ) => H r p gen m t z g
    have b := sum _ n (.refl _) _ (cond C) r.1.1 ∅ (fun p => r.1.2.map (picked p)) (obj C t.G) (by simp)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, map_refl, Function.Embedding.refl_apply] at a b
    simp only [pow_add, ← div_div]; rw [← sum_div, div_le_iff₀ (by positivity)]
    linear_combination (norm := skip) a + γ ^ h * μ ^ h * (b + Fintype.card (Fin h → Fin n) * δ * size C _ (in_cls g) + (base γ C).mass (obj C t.G) * small.le)
    exact le_of_eq (by field)
  have a := sum_le_card_nsmul _ _ _ key
  have b := eventually_top.1 le t
  rw [card_univ, nsmul_eq_mul] at a; simp only [t.abs_err, unit_eq m (Finset.map ..), card_map] at b
  simp only [excess, Cx.h_comap, show ∀ v, Vertex.of q v = (⟨q, v⟩ : Vertex h n s) from fun _ => rfl]
  linear_combination a + b + (√n ^ h + 1) * (base γ C).mass (obj C t.G) * big

theorem eventually_regular {I : Type} [DecidableEq I] [Fintype I] {C : CoinSiteAssignment Ω I} {Y : Diagram Ω (Finset I)} {y} {p : 0 < μ} (H : Y.Regular y p d δ) (e : 0 < δ)
    (m : C.μ = fun _ => μ) (o : ∀ k, On (C.sites k) (y k)) (r : ∀ k, rk (y k) = μ) : ∀ᶠ ε in 𝓝[>] 0, ∀ {x Q}, General C x Q ε →
      Y.toTwoTermComplex.In (C.within (On (⋃ k, Q k)ᶜ)) → ∀ (A : I → Prop) [DecidablePred A],
        Y.Regular (fun k => if A k then x k else y k) p d ((5 ^ Fintype.card I + 2) * δ) := by
  have pu := Y.unit_pos
  choose η pη small using fun S T U : Finset I => exists_pos_mul_lt (by positivity : 0 < δ * (Y.unit * μ ^ #(T ∪ U))) (C.size (Y.toTwoTermComplex.koszul y U.toList))
  filter_upwards [eventually_all.2 fun S => eventually_all.2 fun T => eventually_all.2 fun U => eventually_all.2 fun d : Disjoint S T =>
    eventually_general Ω (S := S) (F := 0) T.nodup_toList (IsBlockProduct.const 0).weak (by simp) (by simpa) (pη S T U)] with ε gen x Q G g A _
  suffices ∀ {S T}, Disjoint S T → (Y.restrict (fun k => if A k then x k else y k) p T).rank S ≤ (Y.restrict y p T).rank S + (5 ^ Fintype.card I + 1) * δ * μ ^ #S from
    ⟨fun d => by linarith [this d, H.rank_le d], fun d l => by linarith [this d, H.small d l]⟩
  intro S R d
  obtain ⟨T, U, rfl, t, u⟩ : ∃ T U, T ∪ U = R ∧ (∀ k ∈ T, A k) ∧ ∀ k ∈ U, ¬A k := ⟨_, _, filter_union_filter_not_eq A R, by simp, by simp⟩
  have nd : (T.toList ++ U.toList).Nodup := by simp [List.nodup_append, nodup_toList]; grind
  have fin : (T.toList ++ U.toList).toFinset = T ∪ U := by simp
  have i : (Y.toTwoTermComplex.koszul y U.toList).In ((C.drop U.toList.toFinset).within (On (⋃ k, Q k)ᶜ)) := isIn_koszul (fun k _ => ⟨On.inl (o k),
    On.compl (o k) (Set.disjoint_iUnion_left.2 fun l => (G.out l).disjoint.mono_right (sites_subset k))⟩) g
  have n (k) (i : k ∈ T.toList) : k ∉ U := fun j => u k j (t k (by simpa using i))
  have a := gen S T U (d.mono_right le_sup_left) (fun k i => (G.out k).congr ((G.out k).disjoint.mono_right all_drop) (by simp [n k i])) G.pairwise i
  have b := mass_delta_le_size (y := y) (S := S) T.nodup_toList (by simpa using disjoint_right.1 (d.mono_right le_sup_left))
    (fun k i => by simp [r, m, o, n k i]) (in_cls i)
  rw [add_zero, Conditions.at, on_zero, mass_single (in_cls (isIn_koszul (fun k i => ⟨On.mono (G.on k) <|
    Set.union_subset_union (by simp [n k i]) (Set.compl_subset_compl.2 all_drop), trivial⟩) (in_top (in_cls i))))] at a
  simp only [unit_drop, unit_eq m] at a b
  grw [b, ← koszul_append y, toList_toFinset T, card_union_of_disjoint (d.mono_right le_sup_left).symm, pow_add, div_le_iff₀ (by positivity)] at a
  have c := off_koszul H e.le (sections_of o (in_cls g)) r nd (S := S) (fin ▸ d)
  have k := (h_koszul (Y := Y) (y := fun k => if A k then x k else y k) p nd (fin ▸ d)).ge.trans Cx.h_le_size
  rw [koszul_append, koszul_congr (y := x) (by simpa using fun k i => by simp [t k i]), koszul_congr (l := U.toList) (y := y) (by simpa using fun k i => by simp [u k i])] at k
  rw [off, h_koszul p nd (fin ▸ d)] at c; rw [fin] at c k
  nth_grw 2 [card_le_univ] at c; swap; simp
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < Y.unit * μ ^ #(T ∪ U))
  linear_combination (norm := skip) k + a + c + μ ^ #S * (small S T U).le
  simp only [CoinSiteAssignment.size, unit_drop]; exact le_of_eq (by field)

end SteinbergForms.Descent.Sample
