import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Sections

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Rules Lin.Sub Filter Topology

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Z : Flow} {ι : Type} [Finite ι] {ε : ℝ} {K : L.Sub Unit}

theorem excess_finsetInf_subspace_le {L : Lin} [Ranked L] {α : Type*} (S : L.Sub ι) (T : Finset α) (X : α → L.Sub ι) : exc S (T.inf X) ≤ ∑ a ∈ T, exc S (X a) := by
  induction T using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2]
  | cons a T _ h => rw [Finset.inf_cons, Finset.sum_cons]; exact (excess_inf_le₂ ..).trans (by linarith)

theorem rk_cells {C : Rules.Square L Z} (F : Rules.Factor C) {α : Z → ℝ} (t : Thin 1 1 α) (n : ℕ) :
    F.width * rk ((Finset.range n).inf fun k => F.K (Z.shift (Z.real (3 * k)) α)) = max (F.width - n * mass α) 0 := by
  suffices ∃ φ, IsProfile φ ∧ mass φ = n * mass α ∧ (∀ σ, φ σ ≠ 0 → Z.pos σ ≤ 3 * n - 2) ∧
      F.K φ = (Finset.range n).inf fun k => F.K (Z.shift (Z.real (3 * k)) α) by
    obtain ⟨φ, p, m, -, e⟩ := this
    rw [← e, F.rk_K p, m]
  induction n with
  | zero =>
    refine ⟨0, .zero, by simp [mass], by simp, eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left ?_ F.width_pos)⟩
    rw [F.rk_K .zero]; simp [mass]
  | succ n h =>
    obtain ⟨φ, p, m, s, e⟩ := h
    have t' := t.shift (Z.real (3 * n))
    have near σ (h : Z.shift (Z.real (3 * n)) α σ ≠ 0) : |Z.pos σ - 3 * n| ≤ 1 := by simpa using (Z.abs_pos_sub_le ..).trans (t'.near h)
    have sup : Z.shift (Z.real (3 * n)) α + φ = Z.shift (Z.real (3 * n)) α ⊔ φ := funext fun σ => by
      by_cases h : φ σ = 0
      · simp [h, t'.profile.nonneg σ]
      · have : Z.shift (Z.real (3 * n)) α σ = 0 := by_contra fun k => by linarith [(abs_le.1 (near σ k)).1, s σ h]
        simp [this, p.nonneg σ]
    refine ⟨_, t'.profile.add p, by rw [mass_add t'.profile p, m]; simp; ring, fun σ h => ?_, ?_⟩
    · push_cast
      by_cases k : φ σ = 0
      · linarith [(abs_le.1 (near σ (by simpa [k] using h))).2]
      · linarith [s σ k]
    · rw [sup, F.K_sup t'.profile p, e, Finset.range_add_one, Finset.inf_insert]

variable (N : Cover Θ Z)

structure IsKernel (ε : ℝ) (K : L.Sub Unit) : Prop where
  mem : N.field K
  rk_lt : rk K < 1
  tiles : ∃ (n : ℕ) (z : ℕ → Z), n * (1 - rk K) ≤ 1 ∧ rk ((Finset.range n).inf fun k => N.act (z k) K) ≤ ε

variable {N} in
theorem IsKernel.mono (k : IsKernel N ε K) {δ : ℝ} (l : ε ≤ δ) : IsKernel N δ K := ⟨k.1, k.2, k.3.imp fun _ => Exists.imp fun _ => And.imp_right (·.trans l)⟩

theorem HasSections.mono {X : L.Sub ι} {δ : ℝ} (k : rk K < 1) (l : ε ≤ δ) : HasSections K ε X → HasSections K δ X :=
  fun ⟨S, c, p, q⟩ => ⟨S, c, by linarith, by nlinarith⟩

variable {N} in
theorem IsKernel.fills (k : IsKernel N ε K) (φ : Emb L L') {S : L'.Sub ι} {e : ℝ} {l : Filter Z} [l.NeBot]
    (h : ∀ z, Tendsto (fun u => exc S ((φ (N.act (z * u) K)).pow ι)) l (𝓝 e)) : (rk S - Nat.card ι * ε) * (1 - rk K) ≤ e := by
  obtain ⟨n, z, le, small⟩ := k.tiles
  have pos : 0 ≤ e := ge_of_tendsto' (h 1) fun _ => exc_nonneg ..
  have : rk S - Nat.card ι * ε ≤ ∑ _ ∈ Finset.range n, e := ge_of_tendsto' (tendsto_finsetSum _ fun j _ => h (z j)) fun u => by
    have m : ∀ j ∈ Finset.range n, N.field (N.act (z j) K) := fun j _ => N.act.mem _ k.mem
    have e : ((Finset.range n).inf fun j => (φ (N.act (z j * u) K)).pow ι) = (φ (N.act u ((Finset.range n).inf fun j => N.act (z j) K))).pow ι := by
      rw [PHom.map_finsetInf _ m, Hom.map_finsetInf, Finset.apply_inf_eq_inf_comp (fun Q : L'.Sub Unit => Q.pow ι) (fun _ _ => by ext; simp [forall_and]) (by simp)]
      simp [Function.comp_def, k.mem]
    refine le_trans ?_ (excess_finsetInf_subspace_le ..)
    have := rk_le_rk_add_excess S ((Finset.range n).inf fun j => (φ (N.act (z j * u) K)).pow ι)
    nth_rw 1 [e, rk_pow, Emb.rk_eq, PartialRankEmbedding.rk_eq _ (Class.finsetInf _ m)] at this
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.card ι)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  nlinarith [k.rk_lt]

variable [HasCopies L]

theorem exists_kernel (T : Finset (L.Sub Unit)) {R : Set Site} (r : R.Countable) (e : 0 < ε) :
    ∃ K, IsKernel N ε K ∧ On Rᶜ K ∧ ∀ X ∈ T, N.field X → Bdl X → HasSections K ε X := by
  obtain ⟨L', _, _, _, ⟨C⟩⟩ := CoversAreCurves.out N
  have := C.ext.neBot_copies C.keeps C.swaps
  choose S cS oS using fun X : L.Sub Unit => Sited.exists_fixed X
  obtain ⟨w, hw⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and (T.eventually_all.2 fun X _ => eventually_ge_atTop (ht X / ε)))
  obtain ⟨F, wide, d⟩ := C.curve.square.exists_factor (r.union (T.countable_toSet.biUnion fun X _ => cS X)) w
  obtain ⟨one, high⟩ := hw _ wide
  have off X (m : X ∈ T) : On F.sitesᶜ (C.ext X) :=
    C.ext.on_iff.2 ⟨S X, fun s h => d.notMem_of_mem_left (.inr (Set.mem_biUnion m h)), cS X, oS X⟩
  have ev {p : (Z → ℝ) → Prop} (h : ∃ δ > 0, ∀ α, Thin δ 1 α → p α) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ α, Thin δ 1 α → p α :=
    h.elim fun δ h => ((eventually_le_nhds h.1).filter_mono nhdsWithin_le_nhds).mono fun _ l α t => h.2 α (t.mono l)
  have v : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X ∈ T, N.field X → ∀ α, Thin δ 1 α → exc (F.Γ (C.ext X)) (F.K α ⊔ C.ext X) ≤ ε / F.width * mass α :=
    T.eventually_all.2 fun X m => eventually_imp_distrib_left.2 fun x => ev (F.values (C.alg x) (off X m) _ (div_pos e F.width_pos))
  obtain ⟨δ, ⟨p, δ1⟩, v, light⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (v.and (ev ((Thin.mass_le Z (lt_min e one_pos)).imp
    fun _ h => ⟨h.1, h.2 1⟩)))).exists
  obtain ⟨α, t, m⟩ := exists_thin (Z := Z) p
  obtain ⟨mε, m1⟩ := le_min_iff.1 (light α t)
  have μ : 1 - rk (F.K α) = mass α / F.width := by
    have := F.rk_K t.profile
    rw [max_eq_left (by linarith)] at this
    rw [eq_div_iff F.width_pos.ne']; linarith
  obtain ⟨c, dK, mem, tr, sec⟩ := ((C.ext.eventually_dom (F.K α)).and (Eventually.and (C.alg_le_above (F.alg_K α)) ((eventually_countable_forall.2
    fun k : ℕ => (C.ext.eventually_dom (F.K (Z.shift (Z.real (3 * k)) α))).and (C.eventually_tr (F.alg_K α) (Z.real (3 * k)))).and
    (T.eventually_all.2 fun X _ => (C.ext.eventually_dom (F.Γ (C.ext X))).and ((C.ext.eventually_dom (C.ext X)).and (C.ext.eventually_fix X)))))).exists
  have rK : rk (c (F.K α)) = rk (F.K α) := c.emb.rk_eq dK
  refine ⟨c (F.K α), ⟨mem, by linarith [div_pos m F.width_pos], ⌊F.width / mass α⌋₊, fun k => Z.real (3 * k), ?_, ?_⟩,
    (Absolute.copyEmb c).on dK (On.mono (F.on_K α) fun s h k => d.notMem_of_mem_left (.inl k) h), fun X x n b => ?_⟩
  · rw [rK, μ, ← mul_div_assoc, div_le_one F.width_pos, ← le_div_iff₀ m]; exact Nat.floor_le (by positivity)
  · have eq (k : ℕ) : N.act (Z.real (3 * k)) (c (F.K α)) = c (F.K (Z.shift (Z.real (3 * k)) α)) := by rw [← (tr k).2, ← F.tr_K t.profile]; rfl
    simp only [eq]
    rw [← c.emb.map_finsetInf fun k _ => (tr k).1, c.emb.rk_eq (Class.finsetInf _ fun k _ => (tr k).1)]
    refine le_of_mul_le_mul_left ?_ F.width_pos
    rw [rk_cells F (t.mono δ1)]
    exact max_le (by nlinarith [(div_lt_iff₀ m).1 (Nat.lt_floor_add_one (F.width / mass α))]) (by positivity)
  · obtain ⟨dS, dX, fix⟩ := sec X x
    refine ⟨c (F.Γ (C.ext X)), c.neutral dS (C.curve.C.neutral (F.const_Γ _)), ?_, ?_⟩
    · rw [c.emb.rk_eq dS]
      refine le_of_mul_le_mul_left ?_ F.width_pos
      rw [F.rk_Γ _ ⟨C.curve.reg_of_alg (C.alg n), off X x⟩]
      refine le_trans ?_ (le_h0_bot (C.ext.bdl_iff.2 b) le_rfl _)
      rw [C.ext.ht_eq b, Emb.rk_eq]
      linarith [(div_le_iff₀ e).1 (high X x)]
    · have := v X x n α t
      rw [← c.emb.exc_apply_apply dS (Class.sup _ dK dX), c.emb.map_sup dK dX, sup_comm] at this
      rw [rK, μ]
      convert this using 1
      · rw [show c.emb (C.ext X) = X from fix]; simp
      · ring

theorem exists_kernels : ∃ 𝒦 : Filter (L.Sub Unit), 𝒦.NeBot ∧ (∀ ε > 0, ∀ᶠ K in 𝒦, IsKernel N ε K) ∧ (∀ R : Set Site, R.Countable → ∀ᶠ K in 𝒦, On Rᶜ K) ∧
    ∀ X : L.Sub Unit, N.field X → Bdl X → ∀ ε > 0, ∀ᶠ K in 𝒦, HasSections K ε X := by
  classical
  choose K k o s using fun a : Finset (L.Sub Unit) × Finset {R : Set Site // R.Countable} × ℕ =>
    exists_kernel N a.1 (a.2.1.countable_toSet.biUnion fun R _ => R.2) (Nat.one_div_pos_of_nat (n := a.2.2))
  have small {ε : ℝ} (e : 0 < ε) := eventually_atTop.1 (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e)
  refine ⟨Filter.map K atTop, inferInstance, fun ε e => ?_, fun R r => ?_, fun X m b ε e => ?_⟩
  · obtain ⟨n, h⟩ := small e
    exact eventually_map.2 <| (eventually_ge_atTop (∅, ∅, n)).mono fun a l => (k a).mono (h _ l.2.2)
  · exact eventually_map.2 <| (eventually_ge_atTop (∅, {⟨R, r⟩}, 0)).mono fun a l =>
      On.mono (o a) (Set.compl_subset_compl.2 fun s m => Set.mem_biUnion (x := ⟨R, r⟩) (l.2.1 (by simp)) m)
  · obtain ⟨n, h⟩ := small e
    exact eventually_map.2 <| (eventually_ge_atTop ({X}, ∅, n)).mono fun a l => (s a X (l.1 (by simp)) m b).mono (k a).2 (h _ l.2.2)

theorem exists_sections (φ : Ext L L') [φ.copies.NeBot] {α : Type*} (I : Finset α) {A : α → L'.Sub ι} (m : ∀ i, (constants L' ⊔ N.field.image φ.toFieldEmbedding) (A i))
    {R : Set Site} (r : R.Countable) (e : 0 < ε) : ∃ K, IsKernel N ε K ∧ On Rᶜ K ∧ ∀ i ∈ I, HasSections (φ K) ε (A i) := by
  obtain ⟨𝒦, _, k, o, s⟩ := exists_kernels N
  have J : Jets (𝒦.map (φ ·)) := by
    refine ⟨eventually_map.2 ((k ε e).mono fun K k => by simpa using k.2), fun r => eventually_map.2 (by simpa using o _ r), fun κ _ ε e => ?_⟩
    obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (Nat.card κ)
    refine eventually_map.2 ((k δ p).mono fun K k S n => le_trans ?_ (k.fills φ.toEmb (S := S) (l := ⊤) fun z => tendsto_const_nhds.congr fun u => ?_))
    · rw [Emb.rk_eq]; nlinarith [k.2]
    · obtain ⟨c, d, a, a', b, b'⟩ := ((φ.eventually_dom S).and ((φ.eventually_dom (φ (K.pow κ))).and ((φ.eventually_fix (K.pow κ)).and
        ((φ.eventually_dom (φ ((N.act (z * u) K).pow κ))).and (φ.eventually_fix ((N.act (z * u) K).pow κ)))))).exists
      rw [← Lax.map_pow, ← Lax.map_pow, ← c.emb.exc_apply_apply d a, ← c.emb.exc_apply_apply d b]
      change exc (c S) (c (φ _)) = exc (c S) (c (φ _))
      rw [a', b', ← (N.act (z * u)).exc_apply_apply (N.act.constants_le (c.neutral d n)) (Class.pow _ k.mem), N.act.const _ (c.neutral d n), PHom.map_pow _ k.mem]
  obtain ⟨_, _, _, _, ⟨C⟩⟩ := CoversAreCurves.out N
  obtain ⟨B, b, code⟩ := C.code
  have le : constants L' ⊔ N.field.image φ.toFieldEmbedding ≤ fieldOf fun z => φ (N.act z B) := by
    refine sup_le (constants_le_fieldOf _) ((SubField.gc _ _ _).2 ((C.fieldOf_eq b code).ge.trans (fieldOf_le.2 ⟨fun _ _ X n => ?_, fun z => ?_⟩)))
    · exact constants_le_fieldOf _ (φ.neutral_iff.2 n)
    · exact fieldOf_self (fun z => φ (N.act z B)) z
  have : (fieldOf fun z => φ (N.act z B)).toClass ≤ J.cls := by
    rw [fieldOf_toClass]
    refine J.closed.span_le.2 ⟨J.neutral_le, fun p ε e => eventually_map.2 ?_⟩
    filter_upwards [s _ (N.field.perm_mem p.1 (N.act.mem p.2 b)) ((subbundle_perm_iff _).2 (C.ext.bdl_iff.1 (code _ ▸ C.curve.bdl _))) ε e] with K ⟨S, n, x, y⟩
    refine ⟨φ S, φ.neutral_iff.2 n, by simpa using x, ?_⟩
    rwa [← φ.map_perm, ← Lax.map_pow, ← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq]
  exact ((k ε e).and ((o R r).and (I.eventually_all.2 fun i _ => eventually_map.1 (this (le (m i)) ε e)))).exists

theorem exists_tendsto_excess {X Y : L.Sub ι} (x : N.field X) (y : N.field Y) : ∃ e, Tendsto (fun u => exc X (N.act u Y)) (comap Z.pos atTop) (𝓝 e) := by
  obtain ⟨L', _, _, _, ⟨C⟩⟩ := CoversAreCurves.out N
  obtain ⟨p, h⟩ := (distant_inf C.curve (C.alg x) (C.alg y)).exists
  refine ⟨_, ((h.mono_left ((comap_mono atTop_le_cocompact).trans (comap_cocompact_le Z.continuous_pos))).const_sub (rk X)).congr fun u => ?_⟩
  rw [C.tr_ext y, ← Hom.map_inf, Emb.rk_eq, excess_eq_rank_sub_rank_inf₂]

end Maass.Legs.Square
