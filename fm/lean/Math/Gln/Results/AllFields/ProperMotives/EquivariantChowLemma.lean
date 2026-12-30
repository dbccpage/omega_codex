import Gln.Results.AllFields.ProperMotives.Steps
import Gln.Results.Clauses.Schemes.Modifications.ChowResolutionCover
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Resolution
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.SegreEmbedding

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Complete

open Resolution (IsProjective)

namespace ChowLemma

open SchemeModifications.Cover (isIso_of_le isIso_pullback isIntegral_image)

variable {κ : Type} [Field κ] {X A B : Scheme.{0}} {f : X ⟶ Spec (.of κ)} {a : A ⟶ X} {b : B ⟶ X}

def IsModel (f : X ⟶ Spec (.of κ)) (a : A ⟶ X) : Prop := IsProjective (a ≫ f) ∧ ∃ W : X.Opens, (W : Set X).Nonempty ∧ IsIso (a ∣_ W)

theorem IsModel.proper (h : IsModel f a) : IsProper (a ≫ f) := by
  obtain ⟨n, i, _, hi⟩ := h.1
  have := Space.isProper κ n
  rw [← hi]
  infer_instance

theorem isIso_comp (c : B ⟶ A) (a : A ⟶ X) (W : X.Opens) (h : IsIso (c ∣_ a ⁻¹ᵁ W)) (h' : IsIso (a ∣_ W)) : IsIso ((c ≫ a) ∣_ W) := by
  rw [morphismRestrict_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h h'

theorem IsModel.twist (h : IsModel f a) (e : X ⟶ X) [IsIso e] (he : e ≫ f = f) : IsModel f (a ≫ e) := by
  obtain ⟨proj, W, ⟨x, hx⟩, _⟩ := h
  have eq : e ⁻¹ᵁ (inv e ⁻¹ᵁ W) = W := by rw [← Scheme.Hom.comp_preimage, IsIso.hom_inv_id, Scheme.Hom.id_preimage]
  exact ⟨by rwa [Category.assoc, he], inv e ⁻¹ᵁ W, ⟨e x, eq.ge hx⟩, isIso_comp a e _ (isIso_of_le a eq.le) inferInstance⟩

theorem IsModel.prod [IsIntegral X] [IsSeparated f] (h : IsModel f a) (h' : IsModel f b) : IsModel f (pullback.snd a b ≫ b) := by
  have := h.proper
  have := h'.proper
  have : IsProper a := .of_comp a f
  obtain ⟨⟨n, i, _, hi⟩, W, ne, _⟩ := h
  obtain ⟨⟨n', i', _, hi'⟩, W', ne', _⟩ := h'
  refine ⟨?_, W ⊓ W', nonempty_preirreducible_inter W.2 W'.2 ne ne', ?_⟩
  · let σ : Fin ((n + 1) * n' + n + 1) ≃ Fin (n + 1) × Fin (n' + 1) := (finProdFinEquiv (m := n + 1) (n := n' + 1)).symm
    obtain ⟨μ, hp, hμ⟩ := WeightMonodromyEveryPrime.Segre.exists_segre σ (pullback.fst a b ≫ i) (pullback.snd a b ≫ i')
    have base : μ ≫ Space.π κ _ = pullback.snd a b ≫ b ≫ f := by rw [hp, Category.assoc, hi, pullback.condition_assoc]
    have hq : μ ≫ Space.π κ _ = (pullback.snd a b ≫ i') ≫ Space.π κ n' := by rw [base, Category.assoc, hi']
    refine ⟨_, μ, (IsClosedImmersion.iff_isProper_and_mono μ).2 ⟨?_, ⟨fun u v huv => ?_⟩⟩, base.trans (Category.assoc _ _ _).symm⟩
    · have := Space.isProper κ ((n + 1) * n' + n)
      have : IsProper (μ ≫ Space.π κ _) := by
        rw [base]
        infer_instance
      exact IsProper.of_comp μ (Space.π κ _)
    · obtain ⟨h₁, h₂⟩ := WeightMonodromyEveryPrime.Segre.segre_inj σ hp hq hμ huv
      rw [← Category.assoc, ← Category.assoc, cancel_mono] at h₁ h₂
      exact pullback.hom_ext h₁ h₂
  · have := isIso_of_le a (inf_le_left : W ⊓ W' ≤ W)
    exact isIso_comp _ b _ (isIso_pullback a b _) (isIso_of_le b inf_le_right)

theorem exists_prod [IsIntegral X] [IsSeparated f] (a : ℕ → (A ⟶ X)) (h : ∀ i, IsModel f (a i)) (n : ℕ) :
    ∃ (P : Scheme.{0}) (p : P ⟶ X), IsModel f p ∧ ∀ (T : Scheme.{0}) (t : T ⟶ X), (∃ l, l ≫ p = t) ↔ ∀ i ≤ n, ∃ l, l ≫ a i = t := by
  induction n with
  | zero => exact ⟨A, a 0, h 0, fun T t => ⟨fun l i hi => by rwa [Nat.le_zero.1 hi], fun l => l 0 le_rfl⟩⟩
  | succ n ih =>
    obtain ⟨P, p, hp, H⟩ := ih
    refine ⟨_, _, hp.prod (h (n + 1)), fun T t => ⟨fun ⟨l, hl⟩ i hi => ?_, fun L => ?_⟩⟩
    · obtain hi | rfl := Nat.le_succ_iff.1 hi
      · exact (H T t).1 ⟨l ≫ pullback.fst _ _, by rwa [Category.assoc, pullback.condition]⟩ i hi
      · exact ⟨l ≫ pullback.snd _ _, by rwa [Category.assoc]⟩
    · obtain ⟨l, hl⟩ := (H T t).2 fun i hi => L i (hi.trans n.le_succ)
      obtain ⟨l', hl'⟩ := L _ le_rfl
      exact ⟨pullback.lift l l' (hl.trans hl'.symm), by rwa [pullback.lift_snd_assoc]⟩

theorem IsModel.strict [IsIntegral X] (h : IsModel f a) : ∃ (J : Scheme.{0}) (c : J ⟶ A), IsIntegral J ∧ IsModel f (c ≫ a) ∧
    ∀ (T : Scheme.{0}) (l : T ⟶ A), IsIntegral T → IsDominant (l ≫ a) → ∃ m, m ≫ c = l := by
  have := h.proper
  have := LocallyOfFiniteType.isLocallyNoetherian (a ≫ f)
  obtain ⟨⟨n, i, _, hi⟩, W, ne, iso⟩ := h
  have : Nonempty (a ⁻¹ᵁ W).toScheme := ⟨inv (a ∣_ W) ⟨ne.some, ne.some_mem⟩⟩
  have : IsIntegral (a ⁻¹ᵁ W).toScheme := isIntegral_of_isOpenImmersion (a ∣_ W ≫ W.ι)
  refine ⟨_, (a ⁻¹ᵁ W).ι.imageι, isIntegral_image _, ⟨⟨n, (a ⁻¹ᵁ W).ι.imageι ≫ i, inferInstance, by rw [Category.assoc, Category.assoc, hi]⟩, W, ne,
    isIso_comp _ a W ?_ iso⟩, fun T l _ _ => ?_⟩
  · generalize a ⁻¹ᵁ W = U
    have sq := isPullback_morphismRestrict U.ι.imageι U
    have w : 𝟙 _ ≫ U.ι = U.ι.toImage ≫ U.ι.imageι := by rw [Category.id_comp, Scheme.Hom.toImage_imageι]
    have : Mono (U.ι.imageι ∣_ U) := mono_of_mono_fac sq.w
    have : IsSplitEpi (U.ι.imageι ∣_ U) := ⟨⟨⟨sq.lift _ _ w, sq.lift_fst _ _ w⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  · have ne' : ((l ⁻¹ᵁ (a ⁻¹ᵁ W) : T.Opens) : Set T).Nonempty := (l ≫ a).denseRange.exists_mem_open W.2 ne
    generalize a ⁻¹ᵁ W = U at ne' ⊢
    have : IsDominant (l ⁻¹ᵁ U).ι := ⟨by
      rw [DenseRange, Scheme.Opens.range_ι]
      exact (l ⁻¹ᵁ U).2.dense ne'⟩
    have bot : (l ⁻¹ᵁ U).ι.ker = ⊥ := (IsSchemeTheoreticallyDominant.of_isDominant _).1
    have le := (l ∣_ U).le_ker_comp U.ι
    rw [morphismRestrict_ι, Scheme.Hom.ker_comp, bot, Scheme.IdealSheafData.map_bot] at le
    exact ⟨_, IsClosedImmersion.lift_fac U.ι.imageι l (U.ι.ker.ker_subschemeι.trans_le le)⟩

theorem exists_model [CharZero κ] [IsIntegral X] (f : X ⟶ Spec (.of κ)) [IsProper f] : ∃ (A : Scheme.{0}) (a : A ⟶ X), IsModel f a := by
  obtain ⟨d, Y, O, g, j, π, W, ⟨-, n, i, _, hi⟩, -, -, -, w, ne, -, -, iso, hj⟩ := SchemeModifications.st_cover BlowUps.chow Proper.resolution κ X f
  have := hj inferInstance
  replace hi : i ≫ Space.π κ n = g := hi
  exact ⟨O, π, ⟨n, j ≫ i, inferInstance, by rw [Category.assoc, hi, w]⟩, W, ne, iso⟩

end ChowLemma

open ChowLemma in
theorem chow : St_Chow := by
  intro κ _ _ X f e _ _ he fin
  obtain ⟨A, a, ha⟩ := exists_model f
  obtain ⟨N, pos, hN⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  obtain ⟨E, iso, zero, succ, last⟩ : ∃ E : ℕ → (X ⟶ X), (∀ i, IsIso (E i)) ∧ E 0 = 𝟙 X ∧ (∀ i, E (i + 1) = E i ≫ e) ∧ E (n + 1) = 𝟙 X :=
    ⟨fun i => (e ^ i : End X), fun i => (isUnit_iff_isIso _).1 (fin.isUnit.pow i), pow_zero e, pow_succ' e, hN⟩
  have : IsIso (show X ⟶ X from e) := (isUnit_iff_isIso _).1 fin.isUnit
  have comm (i : ℕ) : E i ≫ f = f := by
    induction i with
    | zero => rw [zero, Category.id_comp]
    | succ i ih => rw [succ, Category.assoc, he, ih]
  obtain ⟨P, p, hp, H⟩ := exists_prod (fun i => a ≫ E i) (fun i => ha.twist _ (comm i)) n
  obtain ⟨J, c, int, hc, lift⟩ := hp.strict
  have step (i : ℕ) (hi : i ≤ n) : ∃ l, l ≫ a ≫ E (i + 1) = (c ≫ p) ≫ e := by
    obtain ⟨l, hl⟩ := (H J _).1 ⟨c, rfl⟩ i hi
    exact ⟨l, by rw [← hl, succ, Category.assoc, Category.assoc]⟩
  obtain ⟨l, hl⟩ := (H J ((c ≫ p) ≫ e)).2 fun i hi => by
    cases i with
    | zero => simpa only [last, zero] using step n le_rfl
    | succ i => exact step i (Nat.le_of_succ_le hi)
  have := hc.proper
  have : IsProper (c ≫ p) := .of_comp _ f
  obtain ⟨proj, W, ne, _⟩ := hc
  have := SchemeModifications.Cover.surjective (c ≫ p) W ne
  obtain ⟨δ, hδ⟩ := lift J l int (by rw [hl]; infer_instance)
  exact ⟨J, c ≫ p, W, δ, int, proj, ne, ‹_›, by rw [← hl, ← hδ, Category.assoc]⟩

end MainClauses.ArithmeticGeometry.Complete
