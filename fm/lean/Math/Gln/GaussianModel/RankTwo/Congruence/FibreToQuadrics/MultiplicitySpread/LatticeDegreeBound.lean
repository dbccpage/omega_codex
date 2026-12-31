import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.Defs
import Gln.GaussianModel.RankTwo.Congruence.Counting.Main

noncomputable section
namespace RankTwoForms.Congruence.Spread
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology MeasureTheory Leaf Leaf.Column Rows Finset RankTwoForms.Congruence.Count
open Lattices hiding move Lat

theorem typed_of_within {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Leaf.Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {X r o η M N}
    (h : T.Typed X r o η M) (le : N ≤ M) (v : M ≲ N) : T.Typed X r o η N := by
  obtain ⟨⟨b, tame, Y, m, m0, e, order, k, tight⟩, t, ge⟩ := And.intro h v
  refine ⟨by within, tame, Y, m, m0, e.trans (v.span_le.antisymm (span.mono le)), order, t + k, le_trans ?_ tight⟩
  gcongr _ * ?_
  refine Weight.mono _ (fun g => Weight.mono _ (fun q => ?_) (bdd_len ..) (bdd_len ..)) (bdd_tubeLen ..) (bdd_tubeLen ..)
  rw [← len_twist t (ball k) (M ⊔ ball (k + 1) ⊔ _)]
  simp only [Hom.map_sup, twist_ball, twist_sub, add_assoc]; gcongr

theorem eventually_hasCuts [ColumnsHalf] {n₁ n₂ B Λ e : ℝ} (p₁ : 0 < n₁) (p₂ : 0 < n₂) (B0 : 0 ≤ B) (Λ0 : 0 ≤ Λ) (e0 : 0 < e) :
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ θ in 𝓝[>] 0, ∀ {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
      {𝒜 : ∀ i, Leaf.Line (τ i) (F i)} {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Filter I} {S : Primes K 𝓛 l n₁ n₂} {X r κ M s d δ V C}, S.IsFar X r κ M s d B δ →
      S.IsRow V θ η → S.IsColumn C .univ η → ∀ᶠ i in l,
        HasCuts (S.w i) (M i true) (S.tube X i) (sampledSystem₂ ⊤ (V.kernel i) * sampledSystem₂ ⊤ (C.kernel i)) (r i) (V.degree * C.degree) (V.rank * C.rank) Λ e := by
  have γ0 : 0 < e / 3 := by positivity
  filter_upwards [compares p₁ p₂ B0 Λ0 γ0 two_pos, Ioc_mem_nhdsGT one_pos] with η cmp ⟨η0, η1⟩
  filter_upwards [cmp, self_mem_nhdsWithin] with θ cmp (θ0 : 0 < θ) I τ F K _ _ _ 𝒜 𝓛 l S X r κ M s d δ V C far row col
  obtain ⟨cell, sp⟩ : ∃ cell : Lattices.Lat → Fin 2, ∀ j, Splits (cell ⁻¹' {j}) := by
    obtain ⟨U, a, b, c⟩ := exists_light one_pos
    have h := Splits.mk a b c
    classical exact ⟨fun x => if x ∈ U then 0 else 1, Fin.forall_fin_two.2 ⟨by convert h; ext; simp, by convert h.compl; ext; simp⟩⟩
  obtain ⟨e₂, q₂, -, fine₂⟩ := Count.exists_depth (fun _ : Unit => Λ ^ (Λ / (C.degree * C.rank) + 1)) η0
  obtain ⟨e₁, q₁, -, fine₁⟩ := Count.exists_depth (fun _ : Unit => Λ ^ (Λ / (V.degree * V.rank) + 1)) (lt_min θ0 q₂)
  obtain ⟨⟨h, rule, bs⟩, _, rebased⟩ := And.intro far.rule col.rebased
  filter_upwards [cmp sp (fun _ => row) (fun _ _ => col.mono (Set.subset_univ _)) rule q₁ q₂, bs, far.types η ⟨η0, η1⟩,
    far.tendsto_d.eventually (ge_mem_nhds (mul_pos γ0 p₂)), row.sized, rebased] with i cmp bs t md ⟨Z, z, sz⟩ sc N le v J _ Q on oa oj eq
  obtain ⟨R, c, om⟩ := exists_lies_family fun b => cond b N (M i false)
  replace c := c.union (X i).countable
  obtain ⟨W, d₁, copy₁, eq₁, sized⟩ := exists_marked_copy (S.T i) c Z
  obtain ⟨Y, _, R', d₂, oy, copy₂, eq₂⟩ := exists_kernel_copy (c.union W.countable) (C.kernel i)
  rw [z] at copy₁ eq₁
  obtain ⟨W', d₃, -, -, sized'⟩ := exists_marked_copy (S.T i) (c.union W.countable) Z
  have ot := (S.T i).V.on_tube
  have oN : Lies R N := om true
  let A : Congruence.Block (K i) (G × Pt) := ⟨(S.T i).V.tube W, V.rank, V.degree, min θ e₂, e₁⟩
  let A' : Congruence.Block (K i) (G × Pt) := ⟨Y, C.rank, C.degree, η, e₂⟩
  obtain ⟨x, y, -, small, rows, columns⟩ := cmp (M := fun b => cond b N (M i false)) (cond · W W') (fun _ => {(A, A')}) (far.measurable i) bs
    { t with typed := t.typed.imp fun _ => .imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, typed_of_within c le v, d⟩ } md
    (Bool.rec ⟨sized' _ _ sz, show Disjoint _ W'.sites by sites, fun b => Lies.compl (om b) (show Disjoint W'.sites _ by sites)⟩
      ⟨sized _ _ sz, show Disjoint _ W.sites by sites, fun b => Lies.compl (om b) (show Disjoint W.sites _ by sites)⟩) (Set.disjoint_union_left.1 d₃).2
    fun _ _ m => m ▸ ⟨true, ⟨copy₁, rfl, rfl, min_le_left .., rfl⟩, ⟨copy₂, rfl, rfl, le_rfl, rfl⟩, rfl⟩
  have oW z : On (R ∪ (X i).sites)ᶜ (A.kernel z) := On.compl (ot W z) d₁
  have oY z : On (R ∪ (X i).sites ∪ W.sites)ᶜ (A'.kernel z) := On.compl (oy z) d₂
  refine ⟨A, A', ⟨⟨V.rank_pos, V.degree_pos, hasRank_tube (sized _ _ sz), q₁, fine₁ ()⟩, .of_compl (Lies.inl oN) (fun z => On.inr (ot _ z)) oW⟩,
    ⟨⟨C.rank_pos, C.degree_pos, (hasRank_rebased sc).congr (congrArg _ eq₂), q₂, fine₂ ()⟩,
      .of_compl (Lies.inl (Lies.inl oN)) (fun z => Class.sup _ (On.inl (On.inr (ot _ z))) (On.inr (ot W z))) oY⟩, ⟨min_le_right .., η1⟩, rfl, rfl, fun θ t => ?_, ?_⟩
  · rw [← eq₁, ← eq₂, sampledSystem_mul (Class.top _) (fun z => On.inr (ot W z)) (Class.top _) oY, inf_top_eq] at eq
    simpa [unitHull, sup_assoc] using hasHull_of_le (w := S.w i) (r := 1) (κ := 1) (θ := θ) (Λ := t) (I := fun z => (S.T i).V.tube W z ⊔ Y z) (Lies.inl oN)
      (fun z => On.inr (ot (X i) z)) (fun z => Class.sup _ (oW z) (by sites [oy z])) le_rfl J Q on oa oj eq
  rintro a b ⟨U, u, ga⟩ ⟨U', u', gb⟩
  obtain ⟨_, _, -, ⟨r0, -⟩, -⟩ := t.typed
  have := V.rank_pos; have := V.degree_pos; have := C.degree_pos
  have k₁ := rows (fun _ => true) (fun j => S.part i (cell ⁻¹' {j}) (fun z => U.gain e₁ (S.tube X i z) (A.kernel z)) * (V.degree / r i))
    fun j => ⟨_, rfl, U, u, le_of_eq_of_le (by simp only [A]; field_simp) (le_refl (S.part i (cell ⁻¹' {j}) _))⟩
  have k₂ := columns (fun _ => true) (fun j => S.part i (cell ⁻¹' {j}) (fun z => U'.gain e₂ (S.tube X i z ⊔ A.kernel z) (Y z)) * (C.degree / (r i * V.rank)))
    fun j => ⟨_, rfl, U', u', le_of_eq_of_le (by simp only [A, A']; field_simp) (le_refl (S.part i (cell ⁻¹' {j}) _))⟩
  have sum f : ∑ j, S.part i (cell ⁻¹' {j}) f = S.w i f := (S.w i).sum_cells_apply (fun z => cell (neighbour (S.T i).V.p z.1)) f
  simp only [← sum_mul, sum, filter_true, Pi.sub_apply, Pi.add_apply, sum_sub_distrib, sum_add_distrib, A, A'] at k₁ k₂ small ga gb
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) k₁ + k₂ + small + ga * (V.degree / r i) + gb * (C.degree / (r i * V.rank))

end RankTwoForms.Congruence.Spread
