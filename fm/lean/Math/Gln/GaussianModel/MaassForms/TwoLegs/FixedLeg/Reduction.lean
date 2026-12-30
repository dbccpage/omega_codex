import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.FibreRestriction
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.Defs
import Gln.GaussianModel.MaassForms.Reduction.Primes.PointExtension
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace Maass.Legs.Frozen
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Rules Set
open GaussianFoundations.Nullstellensatz (SitedUltraproduct)

variable {L Ω k : Lin} [World L] [Tensor Ω] [Tensor k] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {R : Set Site} {ι : Type} {ε : ℝ}

def Spans (N : Cover Θ Z) (k : Lin) [Tensor k] (S K : L.Sub Unit) (r : ℝ) : Prop := ∀ (σ : PartialFieldEmb N.field k) (x : CoverPoint N k),
  (∀ ⦃α : Type⦄ [Finite α] ⦃X : L.Sub α⦄, Neutral X → σ X = x X) → r * (1 - rk K) ≤ exc (σ S) (x K)

section
variable {𝒱 : Ultrafilter ℕ} (Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω) [Λ.Termwise] (hat : Point Ω k) {α : Type} [Finite α] {X Y : ℕ → L.Sub Unit}

theorem on_lim (o : ∀ m, On R (X m)) : On R (Λ.lim X) := Λ.on_lim Families.supported_of_countable (.of_forall o)

theorem hat_sup (x : ∀ m, On R (X m)) (y : ∀ m, On Rᶜ (Y m)) : hat (Λ.lim fun m => X m ⊔ Y m) = hat (Λ.lim X) ⊔ hat (Λ.lim Y) := by
  rw [Λ.lim_sup Families.supported_of_countable Families.supported_of_countable, hat.map_sup_of_indep (On.indep_compl (on_lim Λ x) (on_lim Λ y))]

variable (N) in
theorem exists_leg {emb : SitedFieldEmbedding L k} (low : ∀ (α : Type) [Finite α] (X : L.Sub α), hat (Λ.lim fun _ => X) = emb X) (w : ℕ → Z) : ∃ ξ : CoverPoint N k,
    (∀ ⦃α : Type⦄ [Finite α] ⦃X : L.Sub α⦄, Neutral X → ξ X = emb X) ∧ ∀ X : L.Sub Unit, ξ X = hat (Λ.lim fun m => N.act (w m) X) := by
  have s {α : Type} [Finite α] {X : ℕ → L.Sub α} : Families.supported (fun _ => L) X := Families.supported_of_countable
  have const ⦃α : Type⦄ [Finite α] ⦃X : L.Sub α⦄ (n : Neutral X) : hat (Λ.lim fun m => N.act (w m) X) = emb X := by simp only [N.act.const _ n, low]
  refine ⟨⟨fun X => hat (Λ.lim fun m => N.act (w m) X), N.act.constants_le, fun m => ?_, fun a b l => hat.le_comap ?_, fun g _ m => ?_,
    fun f _ n => by rw [const n, const (Neutral.map n), Hom.map_map]⟩, const, fun _ => rfl⟩
  · exact (hat.rk_eq _).trans (tendsto_nhds_unique (Λ.tendsto_rk s) (by simp [m]))
  · exact (Λ.lim_mono s s (.of_forall fun _ => ((N.act _).mono a (N.field.comap b) l).trans ((N.act _).map_comap _ b).le)).trans (Λ.lim_comap _ s).le
  · simp only [PartialFieldEmb.map_perm _ g m, Λ.lim_perm g s, hat.map_perm]

end

variable (N) in
def shifted (z : Z) : CoverPoint N L := .ofPEmb (N.act z).toPartialRankEmbedding N.act.constants_le (N.act z).map_perm

def moved (ξ : CoverPoint N k) (z : Z) : CoverPoint N k := ξ.comp (shifted N z) (fun _ _ _ n => (congrArg _ (N.act.const z n)).mpr n) fun _ _ _ => N.act.mem z

variable [HasCopies L]

variable (N) in
theorem exists_realisation (n : R.Countable) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (ρ : Realisation N L'), Disjoint ρ.curve.σ.sites R := by
  obtain ⟨L', _, _, _, ⟨ρ⟩⟩ := CoversAreCurves.out N
  obtain ⟨S, s, o⟩ := exists_on (ρ.curve.A 1); obtain ⟨T, t, o'⟩ := exists_on (ρ.ext (Θ.A 0))
  obtain ⟨g, d⟩ := ρ.curve.σ.exists_copy (n.union (s.union t))
  simp only [disjoint_union_right] at d
  exact ⟨L', _, _, _, { ρ with
    curve := { ρ.curve with σ := ρ.curve.σ.copy g, off z := On.mono (by simpa using ρ.curve.on_tr z o) d.2.1.subset_compl_left }
    off t := On.mono (by simpa [ρ.tr_theta] using ρ.curve.on_tr (Z.real t) o') d.2.2.subset_compl_left }, d.1⟩

variable [Complete k]

variable (k) in
theorem exists_restriction [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)] {S X : ∀ i, L.Sub (κ i)} (f : ∀ i, Mat (κ i) Unit) (s : ∀ i, N.field (S i))
    (m : ∀ i, N.field (X i)) (b : ∀ i, Bdl (X i)) (count : R.Countable) (oS : ∀ i, On R (S i)) (oX : ∀ i, On R (X i)) (e : 0 < ε) {M : Subgroup Z} (le : M ≤ Z.ker)
    (inv : ∀ i, ∀ g ∈ M, ∃ᶠ u in far Z, exc ((S i ⊓ N.act (g * u) (X i)).map (f i)) ((S i ⊓ N.act u (X i)).map (f i)) ≤ ε) :
    ∃ K, N.field K ∧ rk K < 1 ∧ On Rᶜ K ∧ (∀ g ∈ M, N.act g K = K) ∧ ∀ i, ∃ S' r, N.field S' ∧ Spans N k S' K (r - 2 * ε) ∧ ∀ᶠ u in far Z,
      rk ((S i ⊓ N.act u (X i)).map (f i)) ≤ r + ε ∧ exc S' ((S i ⊓ N.act u (X i)).map (f i) ⊔ N.act u K) ≤ 4 * ε * (1 - rk K) := by
  obtain ⟨L', _, _, _, ρ, dis⟩ := exists_realisation N count
  have off {i} {X : L.Sub (κ i)} (o : On R X) : On ρ.curve.σ.sitesᶜ (ρ.ext X) := ρ.ext.toFieldEmbedding.on (On.mono o dis.subset_compl_left)
  have ext i u : (ρ.ext (S i) ⊓ ρ.curve.tr u (ρ.ext (X i))).map (f i) = ρ.ext ((S i ⊓ N.act u (X i)).map (f i)) := by simp [ρ.tr_ext (m i)]
  obtain ⟨δ, d, h⟩ := (eventually_all.2 fun i => exists_sections ρ.curve (f i) (ρ.alg (s i)) (ρ.alg (m i)) (ρ.ext.bdl_iff.2 (b i)) (off (oS i)) (off (oX i)) e
    (M := M) (by simpa only [ext, Emb.excess_hom_eq] using! inv i)).exists_gt
  have bdd := (Z.isCompact_ker.isBounded.subset (s := M) fun _ m => Z.mem_ker.1 (le m)).thickening (δ := δ)
  have o := Metric.isOpen_thickening (δ := δ) (E := (M : Set Z))
  have prof := isProfile_indicator o.measurableSet bdd d
  set α := (Metric.thickening δ (M : Set Z)).indicator fun _ => δ
  have heavy : 0 < mass α := (mul_pos (ENNReal.toReal_pos (o.measure_ne_zero _ ⟨1, Metric.self_subset_thickening d _ M.one_mem⟩) bdd.measure_lt_top.ne)
    d).trans_eq (MeasureTheory.integral_indicator_const δ o.measurableSet).symm
  have stable g (m : g ∈ M) : Z.shift g α = α := funext fun z => by
    refine indicator_const_eq_indicator_const ?_
    simp only [Metric.mem_thickening_iff]
    exact (Equiv.mulRight g).exists_congr fun a => by simp [M.mul_mem_cancel_right m, ← dist_mul_right (z * g⁻¹) a g]
  obtain ⟨w, wide, h⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass α)).and
    (eventually_all.2 fun i => h i α prof heavy (indicator_le_self' fun _ _ => d.le) support_indicator_subset)).exists
  choose S' r alg fills near using h
  obtain ⟨j, ⟨mK, tr⟩, each⟩ := ((ρ.net_forall_tr (ρ.curve.alg_K w α)).and <| eventually_all.2 fun i => ((ρ.net_fix (X i)).and (ρ.net_forall_tr (ρ.alg (m i)))).and <|
    ((ρ.net_dom (ρ.ext (S i))).and (ρ.net_fix (S i))).and (ρ.algebraic_le_copiedConstants (alg i))).exists
  generalize ρ.netCopy j = c at *
  let τ : PartialFieldEmb ⟨c.dom, c.closed, c.dom_perm⟩ L := ⟨c.emb, c.map_perm⟩
  have dom : c.dom (ρ.curve.K w α) := by simpa using (tr 1).1
  have rank : rk (c (ρ.curve.K w α)) = w - mass α := (c.emb.rk_eq dom).trans ((ρ.curve.rk_K prof w).trans (max_eq_left (sub_nonneg.2 wide)))
  have on : On ρ.curve.σ.sites (c (ρ.curve.K w α)) := τ.on dom (ρ.curve.on_K w α)
  have fixed g (m : g ∈ M) : N.act g (c (ρ.curve.K w α)) = c (ρ.curve.K w α) := by rw [← (tr g).2, ← ρ.curve.K_shift prof, stable g m]
  generalize c (ρ.curve.K w α) = K' at *
  have pos := heavy.trans_le wide
  have : NeZero w := ⟨mod_cast pos.ne'⟩
  obtain ⟨T, t, oT⟩ := exists_on_family fun i => c (S' i)
  obtain ⟨Φ, p, n, oΦ⟩ := (ample (le_refl (constants L))).exists_packing (Fin w) ((count.union t).union ρ.curve.σ.countable)
  have φ := N.act.constants_le n
  have iK := On.indep_compl (On.inr on) oΦ
  have cork : 1 - rk (pack Φ K') = mass α / w := by rw [p.rk_pack iK, rank, Nat.card_fin]; field_simp; ring
  have map {Ω : Lin} [Tensor Ω] (σ : PartialFieldEmb N.field Ω) {X} (m : N.field X) : σ (pack Φ X) = pack (σ Φ) (σ X) := by simp (disch := in_class) [pack]
  refine ⟨pack Φ K', Class.pack _ φ mK, sub_pos.1 (cork ▸ div_pos heavy pos), Class.pack _ (On.mono oΦ (compl_subset_compl.2 (by simp [union_assoc])))
    (On.mono on dis.subset_compl_right), fun g m => by rw [map _ mK, N.act.const g n, fixed g m], fun i => ?_⟩
  obtain ⟨fix, ⟨dS, eS⟩, dS', (mS : N.field (c (S' i)))⟩ := each i
  have iS := On.indep_compl (On.inl (On.inr (oT i))) oΦ
  refine ⟨pack Φ (c (S' i)), r i, Class.pack _ φ mS, fun σ x same => ?_, (near i).mono fun u h => ⟨by simpa only [ext, Emb.rk_eq] using h.1, ?_⟩⟩
  · have : _ ≤ exc (σ (c (S' i))) _ := ((fills i).map τ dS').map σ mS _ (x.on mK on)
    rw [Fibres.corank, x.rk_eq mK, rank, Nat.card_fin] at this
    rw [map σ mS, same n, x.map_pack n p mK iK, (x.isPacking n p).excess_pack_eq_div_card (same n ▸ σ.toPPoint.indep mS φ iS) (x.indep mK φ iK), cork, Nat.card_fin,
      ← mul_div_assoc]
    gcongr; linarith
  have iA := On.indep_compl (On.inl (On.inl (Class.map _ (f := f i) (Class.inf _ (oS i) (N.act.on u (m i) (oX i)))))) oΦ
  have iP := Indep.of_apart ((Apart Φ).pow (κ := Fin w) iA)
  have iu := On.indep_compl (On.inr (N.act.on u mK on)) oΦ
  have := p.excess_pack_eq_div_card iS (iu.sup_left iP)
  rw [p.packs.pack_sup iu.base iP.base, p.packs.pack_pow iA.symm, pow_unit] at this
  rw [map _ mK, N.act.const u n, sup_comm, this, cork, Nat.card_fin, ← mul_div_assoc]
  have d₁ := (tr u).1; have d₂ := (fix.2.2 u).1
  gcongr; refine h.2.trans_eq' ?_
  rw [← c.emb.exc_apply_apply dS' (by in_class), c.emb.map_sup d₁ (by in_class), c.emb.map_pow (by in_class), c.emb.map_map _ (by in_class), c.emb.map_inf dS d₂]
  simp only [(tr u).2, (fix.2.2 u).2, fix.1, eS]

variable {F : Type} [Field F] [NumberField F] [Sheaves L] [Places L] {ℓ : ℕ} {A : Artin F N ℓ} {𝒱 : Ultrafilter ℕ} {Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω} [Λ.Termwise]
  {hat : Point Ω k} {emb : SitedFieldEmbedding L k} {π : ℕ → Cl F} {w : ℕ → Z} {V : ι → Cl F → L.Sub Unit} {ξ : CoverPoint N k}

theorem exists_form (two : TwoLegs N A.rel 𝒱 π V) (count : R.Countable) (oV : ∀ i c, On R (V i c)) (e : 0 < ε) (i) :
    ∃ (κ : Type) (_ : Finite κ) (S X : L.Sub κ) (f : Mat κ Unit), N.field S ∧ N.field X ∧ Bdl X ∧
      ∀ c, ∀ᶠ m in 𝒱, ∀ z, (z, c * π m) ∈ A.rel → dist ((S ⊓ N.act z X).map f) (V i (c * π m)) ≤ 3 * ε := by
  obtain ⟨C, pos, big⟩ := ((eventually_ge_atTop 0).and (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const e)).exists
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (C + 1)
  obtain ⟨S, K, s, m, ne, oK, h⟩ := two {i} R count η p
  have j : 0 < 1 - rk K := by simpa using rk_strictMono ne.lt_top
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, C ≤ n * (1 - rk K) ∧ n * (1 - rk K) ≤ C + 1 := ⟨⌈C / (1 - rk K)⌉₊, (div_le_iff₀ j).1 (Nat.le_ceil _), by
    linarith [(lt_div_iff₀ j).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_nonneg pos j.le))), rk_nonneg K]⟩
  have tiny : rk K ^ n ≤ ε := by
    grw [← big, lo, ← mul_neg, Real.exp_nat_mul]; gcongr; exacts [rk_nonneg _, by simpa using Real.one_sub_le_exp_neg (1 - rk K)]
  obtain ⟨T, sub, t, oT⟩ := On.exists_countable oK
  obtain ⟨g, cp, -⟩ := exists_copies ℕ count t t (subset_compl_iff_disjoint_left.1 sub)
  obtain ⟨κ, _, Y, X, f, y, x, eq⟩ : forms N.field.toClass (shifted N) fun z => (Finset.range n).inf fun a => perm (g a) (S i ⊔ N.act z K) := by
    simp only [Hom.map_sup, ← PartialFieldEmb.map_perm _ _ m]
    exact Families.finsetInf _ fun a _ => Families.sup _ (forms_const (N.field.perm_mem _ (s i))) (forms_moved (N.field.perm_mem _ m))
  obtain ⟨B, b, d, _, bdl⟩ := Twist.exists_finiteHeight N x e
  refine ⟨κ, _, Y, B, f, y, b, N.act.one_apply b ▸ (bdl 1).1, fun c => (h c).mono fun k h z r => ?_⟩
  specialize h z r i (by simp); specialize oV i (c * π k)
  generalize V i (c * π k) = W at *
  have o := N.act.on z m oT
  have off a : On Rᶜ (perm (g a) (N.act z K)) := On.mono (On.image o _) (cp.shared a).subset_compl_left
  have all n : rk ((Finset.range n).inf fun a => perm (g a) (N.act z K)) = rk K ^ n ∧ dist ((Finset.range n).inf fun a => perm (g a) (S i ⊔ N.act z K))
      (((Finset.range n).inf fun a => perm (g a) (N.act z K)) ⊔ W) ≤ n * (η * (1 - rk K)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.range_add_one, Finset.inf_insert]
      rw [(Indep.of_apart ((Apart _).finsetInf fun a l => cp.indep o o (Finset.mem_range.1 l).ne)).symm.rk_inf, ih.1,
        inf_sup_indep (On.indep_compl oV (off n)).symm (On.indep_compl oV (Class.finsetInf _ fun a _ => off a)).symm]
      rw [← (perm (g n)).dist_eq, sup_comm W, Hom.map_sup _ _ W, On.fixed oV (cp.fix n)] at h
      exact ⟨by simp [m, pow_succ'], by grw [dist_inf_inf, h, ih.2]; push_cast; linarith⟩
  have one : dist ((Y ⊓ N.act z X).map f) ((Y ⊓ N.act z B).map f) ≤ ε := by grw [dist_map_le, dist_inf_inf, (N.act z).dist_eq x b, d]; simp
  grw [dist_triangle_left, one, ← show _ = (Y ⊓ N.act z X).map f from eq z, dist_triangle, (all n).2, dist_comm, dist_of_le le_sup_right, rk_sup_le, (all n).1]
  nlinarith

theorem two_legs (two : TwoLegs N A.rel 𝒱 π V) (rel : ∀ m, (w m, π m) ∈ A.rel) (high : Tendsto w 𝒱 (far Z))
    (const : ∀ ⦃α : Type⦄ [Finite α] ⦃X : L.Sub α⦄, Neutral X → ξ X = emb X) (low : ∀ X : L.Sub Unit, hat (Λ.lim fun _ => X) = emb X)
    (leg : ∀ X : L.Sub Unit, ξ X = hat (Λ.lim fun m => N.act (w m) X)) (count : R.Countable) (oV : ∀ i c, On R (V i c)) (mV : ∀ i c, N.field (V i c))
    (I : Finset ι) (e : 0 < ε) : ∃ K, N.field K ∧ rk K < 1 ∧ On Rᶜ K ∧ (∀ g, (g, 1) ∈ A.rel → N.act g K = K) ∧ ∀ i ∈ I, ∃ S, N.field S ∧
      ∀ a b c, (∀ m, (b * w m * a⁻¹, c * π m) ∈ A.rel) →
        dist (emb (N.act a S) ⊔ ξ (N.act b K)) (hat (Λ.lim fun m => N.act a (V i (c * π m))) ⊔ ξ (N.act b K)) ≤ ε * (1 - rk K) := by
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, ε = 75 * η := ⟨ε / 75, by positivity, by ring⟩
  choose κ _ S X f s x b h using fun i : I => exists_form two count oV p i
  obtain ⟨T, t, oS⟩ := exists_on_family S; obtain ⟨U, u, oX⟩ := exists_on_family X
  obtain ⟨K, m, lt, oK, fixed, H⟩ := exists_restriction k f s x b (count.union (t.union u)) (fun i => On.inr (On.inl (oS i))) (fun i => On.inr (On.inr (oX i)))
    (ε := 3 * η + 3 * η) (by positivity) (M := A.rel.comap (.inl Z (Cl F))) (fun g m => by simpa using A.pos_eq m)
    fun i g m => high.frequently <| Eventually.frequently <| (h i 1).mono fun n h =>
      (excess_le_dist₂ ..).trans ((dist_triangle_right ..).trans (add_le_add (h _ (A.rel.mul_mem m (rel n))) (h _ (by simpa using rel n))))
  have off : On Rᶜ K := On.mono oK (by simp)
  refine ⟨K, m, lt, off, fixed, fun i mem => ?_⟩
  obtain ⟨S', r, s', spans, near⟩ := H ⟨i, mem⟩
  refine ⟨S', s', fun a b c rel => ?_⟩
  have far : Tendsto (fun n => b * w n * a⁻¹) 𝒱 (far Z) := by
    simpa only [tendsto_far, Z.pos_mul] using tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ (tendsto_far.1 high))
  have all : ∀ᶠ n in 𝒱, rk (N.act a (V i (c * π n))) ≤ r + 9 * η ∧
      exc (N.act a S') (N.act a (V i (c * π n)) ⊔ N.act (w n) (N.act b K)) ≤ 27 * η * (1 - rk K) := by
    filter_upwards [far.eventually near, h ⟨i, mem⟩ c] with n near h
    specialize h _ (rel n); specialize mV i (c * π n); specialize oV i (c * π n)
    rw [show N.act (w n) (N.act b K) = N.act a (N.act (b * w n * a⁻¹) K) by simp [m]]
    generalize b * w n * a⁻¹ = z at *
    have o := N.act.on z m oK; have k := N.act.mem z m
    have := dist_sup_pow (On.indep_compl (On.inr (Class.map _ (f := f ⟨i, mem⟩) (Class.inf _ (On.inl (oS _)) (On.inr (N.act.on z (x _) (oX _)))))) o)
      (On.indep_compl (On.inl oV) o)
    rw [pow_unit, (N.act z).rk_eq m] at this
    rw [(N.act a).rk_eq mV, ← (N.act a).map_sup mV k, (N.act a).exc_apply_apply s' (N.field.sup mV k)]
    exact ⟨by linarith [near.1, abs_le.1 ((abs_rk_sub_le ..).trans h)],
      (excess_triangle₄ ..).trans ((add_le_add near.2 ((excess_le_dist₂ ..).trans_eq this)).trans (by nlinarith))⟩
  have sup {X : ℕ → L.Sub Unit} : Families.supported (fun _ => L) X := Families.supported_of_countable
  have o₁ n := N.act.on a (mV i (c * π n)) (oV ..); have k := N.act.mem b m; have o₂ := N.act.on b m off
  have one := (hat.rk_eq _).trans_le (le_of_tendsto (Λ.tendsto_rk sup) (all.mono fun _ => And.left))
  have two := (hat.excess_spec_le _ _).trans (le_of_tendsto (Λ.tendsto_excess₂ sup sup) (all.mono fun _ => And.right))
  rw [hat_sup Λ hat o₁ fun _ => N.act.on _ k o₂, ← leg, low] at two
  have three : _ ≤ exc (emb (N.act a S')) (ξ (N.act b K)) := spans (emb.compPartialFieldEmb (N.act a)) (moved ξ b)
    fun _ _ _ n => show emb (N.act a _) = ξ (N.act b _) by simp [N.act.const _ n, const n]
  rw [exc] at three
  grw [dist_eq_two_mul_excess, excess_sup_le₂, two, excess_eq_zero₂.2 le_sup_right, (On.indep_compl (hat.on (on_lim Λ o₁)) (ξ.on k o₂)).rk_sup]
  rw [ξ.rk_eq k, (N.act b).rk_eq m] at three ⊢
  nlinarith

end Maass.Legs.Frozen
