import Gln.GaussianModel.LanglandsGroup.Constants.StableGenerator.ConjugatesOfPowers
import Gln.GaussianModel.LanglandsGroup.Constants.StableGenerator.LimitOfFrames
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Set Metric MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {K N F : SubField Ω} {ι κ T : Type} [Finite ι] [Finite κ] {A : Ω.Sub ι} {R : Set Site} {ε : ℝ}

namespace Powers

theorem pack_iSup {Ψ : Ω.Sub (ι ⊕ κ)} {Q} (p : Packs Ψ Q) (q : On Rᶜ Q) {X : T → Ω.Sub ι} (o : ∀ t, On R (X t)) :
    pack Ψ (⨆ t, X t) = ⨆ t, pack Ψ (X t) :=
  apply_iSup_of_class (On R) continuous_pack.continuousWithinAt p.pack_bot (fun _ _ x y => p.pack_sup ⟨R, x, q⟩ ⟨R, y, q⟩) o

theorem down_iSup {E : Ω.Sub Unit} (c : Cancel R ⊥ E) {X : T → Ω.Sub ι} (o : ∀ t, On c.newᶜ (X t)) (l : ∀ t, X t ≤ E.pow ι) :
    c.down (⨆ t, X t) = ⨆ t, c.down (X t) := by
  classical
  refine tendsto_nhds_unique (((c.continuous_down.tendsto _).comp (Maass.tendsto_finsetSup X)).congr fun s => ?_) (Maass.tendsto_finsetSup _)
  dsimp only [Function.comp]
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s _ ih => rw [Finset.sup_insert, Finset.sup_insert, c.down_sup (o t) (Class.finsetSup _ fun _ _ => o _) (l t), ih]

variable (ι) in
theorem exists_frame [MetricSpace T] [MeasurableSpace T] {μ : Measure T} (rich : F.Rich) {X : T → Ω.Sub κ} (count : R.Countable) (o : ∀ t, On R (X t))
    (hull : F (⨆ t, X t)) (pos : 0 < rk (⨆ t, X t)) (even : ∀ V, rk (⨆ t ∈ V, X t) / rk (⨆ t, X t) ≤ μ.real (cthickening ε V) + ε) :
    ∃ (P : T → Ω.Sub Unit) (S : Set Site), S.Countable ∧ R ⊆ S ∧ (∀ t, On S (P t)) ∧ IsFrame μ ε P ∧
      ∀ B : T → Ω.Sub ι, (∀ t, On Sᶜ (B t)) → F (⨆ t, (B t).tens (X t)) → F (⨆ t, B t ⊓ (P t).pow ι) := by
  have card : (0 : ℝ) < Nat.card κ := pos.trans_le (rk_le_card _)
  have : Nonempty κ := Finite.card_pos_iff.1 (by exact_mod_cast card)
  obtain ⟨Φ, p, m, q⟩ : ∃ Φ : Ω.Sub (κ ⊕ Unit), IsPacking Φ ∧ F Φ ∧ On Rᶜ Φ :=
    let ⟨Φ, p, m⟩ := rich.1 κ; let ⟨π, i⟩ := exists_on_compl count Φ; ⟨_, p.perm π, F.perm_mem π m, i⟩
  obtain ⟨U, cU, sub, u⟩ := Site.exists_large ((Site.eventually_subset count).and (eventually_on Φ))
  have on {Y} (y : On R Y) : On U (pack Φ Y) := (On U).pack u (On.mono y sub)
  have rank {Y} (y : On R Y) := p.rk_pack (On.indep_compl y q)
  obtain ⟨c, inF, -⟩ := rich.exists_cancel (E' := ⊥) (Class.bot _) (F.pack m hull)
    (bot_lt_iff_ne_bot.2 fun e => (div_pos pos card).ne' (by rw [← rank (on_iSup o), e, rk_bot])) cU (Class.bot _) (on (on_iSup o)) count
  have le t := pack_mono (Ψ := Φ) (le_iSup X t)
  have sum (V : Set T) : ⨆ t ∈ V, c.down (pack Φ (X t)) = c.down (pack Φ (⨆ t ∈ V, X t)) := by
    rw [iSup_subtype', iSup_subtype', pack_iSup p.packs (Class.packBase _ q) fun t : V => o t,
      down_iSup c (fun _ => c.off_new (on (o _))) fun _ => by simpa using le _]
  refine ⟨fun t => c.down (pack Φ (X t)), U ∪ c.new, cU.union c.countable, sub.trans subset_union_left,
    fun t => c.on_down_of_subset (On.inl (on (o t))) subset_union_left subset_union_right, ⟨?_, fun V => (le_of_eq ?_).trans (even V)⟩, fun B b h => ?_⟩
  · have := sum univ
    rw [iSup_univ, iSup_univ] at this
    simpa only [this, pow_unit] using c.down_source (κ := Unit)
  · have v : On R (⨆ t ∈ V, X t) := on_iSup fun t => on_iSup fun _ => o t
    rw [sum, c.rk_down_of_le (c.off_new (on v)) (by simp) (by rw [pow_unit]; exact pack_mono (iSup₂_le_iSup ..)), rk_bot, mul_zero, sub_zero, sub_zero,
      rank v, rank (on_iSup o), div_div_div_cancel_right₀ card.ne']
  have new t : On c.newᶜ (B t) := On.mono (b t) (by simp)
  have off t : On Uᶜ (B t) := On.mono (b t) (by simp)
  have := inF.down F.bot (F.pack (F.packAlong m) h)
  rw [pack_iSup (R := R ∪ Uᶜ) (p.along ι) (Class.packBase _ (by simpa using On.inter q u)) fun t => Class.tens _ (On.inr (off t)) (On.inl (o t))] at this
  simp only [p.pack_tens (On.indep_compl u (off _)).symm] at this
  rw [down_iSup c (fun t => Class.inf _ (new t) (Class.pow _ (c.off_new (on (o t))))) fun t => inf_le_right.trans (pow_mono (le t))] at this
  convert this using 3 with t
  rw [c.down_inf (by simp), c.down_off (b t)]
  congr 1; ext; simpa [c.mem_down] using forall_comm

variable {G : Type} [Group G] [TopologicalSpace G] (E : GalExt K N G)

theorem incl_span (V : Set G) (X : N.lin.Sub ι) : N.incl (E.action.span V X) = ⨆ g ∈ V, E g (N.incl X) := by
  rw [show E.action.span V X = ⨆ g ∈ V, E.action g X from eq_of_forall_ge_iff (by simp [Action.span_le_iff])]; simp

theorem on_act {X : N.lin.Sub ι} (o : On R X) (g) : On R (E g (N.incl X)) := E.incl_action g X ▸ N.incl.on ((E.action g).on o)

end Powers

namespace Powers
variable {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [MeasurableSpace G] [BorelSpace G]
  (E : GalExt K N G) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {A : N.lin.Sub ι} (packings : E.action.fixed.HasPackings)
  (tame : E.action.Tame A) (ne : A ≠ ⊥) (generates : ∀ g, E.action g A = A → g = 1) (rich : F.Rich)
  (hulls : ∀ ⦃κ : Type⦄ [Finite κ] ⦃X : Ω.Sub κ⦄, IsPower (N.incl A) X → F (⨆ g, E g X))
include packings tame ne generates rich hulls

theorem exists_rational_frame (e : 0 < ε) : ∃ (P : G → Ω.Sub Unit) (S : Set Site), S.Countable ∧ (∀ g, On S (P g)) ∧ IsFrame μ ε P ∧
    ∀ π, On Sᶜ (perm π A) → F (⨆ g, E g (N.incl (perm π A)) ⊓ (P g).pow ι) := by
  obtain ⟨κ, _, X, x, pos, even⟩ := exists_even μ packings tame ne generates e
  simp only [← N.incl.rk_eq, incl_span, iSup_univ] at pos even
  obtain ⟨R, count, o⟩ := exists_on X
  obtain ⟨P, S, count, sub, p, frame, h⟩ := Powers.exists_frame ι rich count (on_act E o) (hulls (x.image _)) pos even
  refine ⟨P, S, count, p, frame, fun π a => h _ (on_act E a) ?_⟩
  have := hulls (((IsPower.copy π).tens x (On.indep_compl (On.mono o sub) a).symm).image N.incl)
  simp only [← E.incl_action] at this ⊢
  simpa only [Lin.Sub.tens, Hom.map_inf, Lax.map_left, Lax.map_right] using this

theorem exists_rational {𝒰 : Ultrafilter ℕ} (le : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ u : Label (FieldUltrapower 𝒰 Ω) G, u.law = μ ∧ Rational (F.upow 𝒰) u fun g => udiag 𝒰 Ω (E g (N.incl A)) := by
  choose P S count p frame h using fun n => exists_rational_frame E μ packings tame ne generates rich hulls (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨π, a⟩ := exists_on_compl (countable_iUnion count) A
  have copy g : E g (N.incl (perm π A)) = perm π (N.incl (E.action g A)) := by rw [← E.incl_action, SitedFieldEmbedding.map_perm, SitedFieldEmbedding.map_perm]
  refine (rational frame (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left le) (fun n g => On.mono (p n g) (subset_iUnion S n))
    (on_act E a) (E.continuous (N.incl_mem _)) (r := rk A) (fun g => by simp only [copy, Emb.rk_eq]) (fun g η q => ?_)
    fun n => h n π (On.mono a (compl_subset_compl.2 (subset_iUnion S n)))).imp fun u k => ⟨k.1, ?_⟩
  · obtain ⟨Y, y, m⟩ := tame η q
    refine ⟨perm π (N.incl (E.action g Y)), by simpa only [Emb.rk_eq], ?_⟩
    filter_upwards [((continuous_mul_const g⁻¹).tendsto' g 1 (by simp)).eventually m] with s l
    simpa only [copy, Emb.le_iff, Action.mul_apply, Action.apply_inv_apply] using (E.action g).mono l
  · simpa only [copy, ← (udiag _ Ω).map_perm, perm_inv_perm, E.incl_action] using k.2.perm π⁻¹

end Powers

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem isGaloisExt_of_hulls (E : GalExt K N G) (packings : K.HasPackings) (mem : N A)
    (steady : ∀ η > 0, ∃ Y, rk Y ≤ rk A + η ∧ ∀ᶠ g in 𝓝 1, E g A ≤ Y) (generates : ∀ g, E g A = A → g = 1) (rich : F.Rich)
    (hulls : ∀ ⦃κ : Type⦄ [Finite κ] ⦃X : Ω.Sub κ⦄, IsPower A X → F (⨆ g, E g X)) : IsGaloisExt F (F ⊔ ⨆ g, .single (E g A)) := by
  borelize G
  obtain ⟨μ, _, _, _⟩ := Normal.exists_haar G
  have full := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) _ isCompact_univ (by simp)
  obtain ⟨𝒰, le⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  suffices ∃ u : Label (FieldUltrapower 𝒰 Ω) G, u.law = μ ∧ Rational (F.upow 𝒰) u fun g => udiag 𝒰 Ω (E g A) by
    obtain ⟨u, rfl, h⟩ := this
    have := isGaloisExt_of_roots (udiag 𝒰 Ω) (rich.1.upow 𝒰) (fun (_ : Unit) g => E g A) fun _ =>
      ⟨⟨u, full⟩, fun g => udiag 𝒰 Ω (E g A), (udiag 𝒰 Ω).continuous.comp (E.continuous mem), by simp [PartialRankEmbedding.rk_eq _ mem], h, rfl⟩
    rwa [SubField.preimage_diagonal_ultrapower, iSup_const] at this
  obtain ⟨_, rfl, _, _⟩ := Normal.exists_metric G
  obtain rfl | ne := eq_or_ne A ⊥
  · have : Subsingleton G := subsingleton_of_forall_eq 1 fun g => generates g (by simp)
    obtain ⟨u, e, -⟩ := Powers.exists_label (Ω := Ω) (μ := μ) (𝒰 := 𝒰) (P := fun _ _ => ⊤)
      (fun _ => ⟨iSup_const, Subsingleton.set_cases (by simp) (by simp)⟩) tendsto_const_nhds
    exact ⟨u, e, by simpa using Rational.const (F.upow 𝒰).bot⟩
  obtain ⟨A, rfl⟩ := N.exists_incl mem
  refine Powers.exists_rational E μ (fun κ _ _ => ?_) (fun η p => ?_) (fun e => ne (by simp [e])) (fun g e => generates g (by rw [← E.incl_action, e]))
    rich hulls le
  · obtain ⟨Φ, p, m⟩ := packings κ
    obtain ⟨Φ, rfl⟩ := N.exists_incl (E.le m)
    exact ⟨Φ, SubField.isPacking_of_emb _ p, by rwa [E.fixed_action]⟩
  · obtain ⟨Y, y, m⟩ := steady η p
    refine ⟨E.action.span {g | E g (N.incl A) ≤ Y} A, ?_, m.mono fun _ h => E.action.le_span h⟩
    rw [← N.incl.rk_eq, ← N.incl.rk_eq A, Powers.incl_span]
    grw [← y]; exact rk_mono (by simp)

end LanglandsGroupTheory
