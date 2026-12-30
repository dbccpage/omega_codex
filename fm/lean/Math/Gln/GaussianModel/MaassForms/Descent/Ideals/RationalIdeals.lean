import Gln.GaussianModel.MaassForms.Descent.Hypotheses
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main

namespace Maass.Descent.Ideals
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory Filter Topology Set

variable {G : HaarGroup} {k₀ R : Lin} [Tensor k₀] [Complete k₀] [Tensor R] {𝒯 : Tame G k₀ R} {α ι κ : Type} [Finite ι] [Finite κ]

variable (𝒯) in
structure View extends Scene G where
  e : G ≃ₜ* G
  ρ : SitedFieldEmbedding R toScene.Ω
  realises : 𝒯.Realises toScene e ρ

@[simp] theorem View.finiteHeight_rho (V : View 𝒯) (A : R.Sub ι) : Bdl (V.ρ A) := V.realises.realisation.bdl A

variable (V : α → View 𝒯)

def TameSheaf (F : ∀ i, (V i).Ω.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : R.Sub κ) (f : Mat κ ι), ∀ i, F i = (sheaf ((V i).ρ X)).map f

def Rational (J : ∀ i, (V i).Ω.Place → ℝ) : Prop :=
  ∃ I : ℕ → ∀ i, (V i).Ω.Sheaf Unit, (∀ n, TameSheaf V (I n)) ∧ ∀ i, TendsTo (I · i) (J i)

def Scales (V V' : View 𝒯) (l : ℝ) : Prop := ∀ (ι : Type) [Finite ι] (A : R.Sub ι), ht (V'.ρ A) = l * ht (V.ρ A)

theorem tameSheaf (X : R.Sub ι) : TameSheaf V fun i => sheaf ((V i).ρ X) := ⟨ι, ‹_›, X, 1, by simp⟩

variable {V}

namespace TameSheaf
variable {F F' : ∀ i, (V i).Ω.Sheaf ι}

protected theorem map (h : TameSheaf V F) (g : Mat ι κ) : TameSheaf V fun i => (F i).map g :=
  let ⟨_, _, X, f, e⟩ := h; ⟨_, ‹_›, X, g.comp f, fun i => by simp only [e, Lin.Sub.map_map]⟩

protected theorem move (h : TameSheaf V F) (g) : TameSheaf V fun i => move g (F i) :=
  let ⟨_, _, X, f, e⟩ := h; ⟨_, ‹_›, perm g X, f, by simp [e, move_sheaf]⟩

protected theorem sup : TameSheaf V F → TameSheaf V F' → TameSheaf V fun i => F i ⊔ F' i := by
  rintro ⟨_, _, X, f, e⟩ ⟨_, _, Y, g, e'⟩
  exact ⟨_, inferInstance, X.prod Y, f.copair g, by simp [e, e', sheaf_prod, map_copair_prod]⟩

protected theorem inf : TameSheaf V F → TameSheaf V F' → TameSheaf V fun i => F i ⊓ F' i := by
  rintro ⟨_, _, X, f, e⟩ ⟨_, _, Y, g, e'⟩
  refine ⟨_, inferInstance, X.prod Y ⊓ ker (g.comp .snd - f.comp .fst), f.comp .fst, fun i => ?_⟩
  simp only [e, e', Hom.map_inf, Lax.map_prod, Hom.map_comap, Lax.map_bot]
  rw [sheaf_inf (Bdl.prod (by simp) (by simp)) (by in_class), sheaf_prod (by simp) (by simp), sheaf_ker]
  ext x; simp only [Lin.Sub.mem_map, mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨⟨y, h, a⟩, z, h', b⟩ => ⟨Sum.elim y z, by simp [h, h', a, b]⟩, fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩⟩

protected theorem sorted {F : ℕ → ∀ i, (V i).Ω.Sheaf ι} (h : ∀ n, TameSheaf V (F n)) : ∀ m k, TameSheaf V fun i => sorted (F · i) m k
  | _, 0 => by simpa using tameSheaf V (⊤ : R.Sub ι)
  | 0, _ + 1 => by simpa [sorted] using tameSheaf V (⊥ : R.Sub ι)
  | m + 1, k + 1 => (TameSheaf.sorted h m (k + 1)).sup ((TameSheaf.sorted h m k).inf (h m))

theorem exists_mul {I I' : ∀ i, (V i).Ω.Sheaf Unit} : TameSheaf V I → TameSheaf V I' →
    ∃ g, (∀ i, Sheaf.Apart (I i) (move g (I' i))) ∧ TameSheaf V fun i => I i * move g (I' i) := by
  rintro ⟨_, _, X, f, e⟩ ⟨_, _, Y, f', e'⟩
  obtain ⟨g, d⟩ := exists_indep X Y
  have s (i) : Sheaf.Apart (sheaf ((V i).ρ X)) (sheaf ((V i).ρ (perm g Y))) := apart_sheaf ((V i).ρ.toPoint.indep d)
  have e' (i) : move g (I' i) = (sheaf ((V i).ρ (perm g Y))).map f' := by simp [e', move_sheaf]
  refine ⟨g, fun i => by have := s i; rw [e, e']; apart, ?_⟩
  convert ((tameSheaf V (X.tens (perm g Y))).map (f.tens f')).map (.pull (Equiv.punitProd Unit).symm) using 2 with i
  rw [e, e', Sheaf.mul_def, Sheaf.smul_def, map_product_map _ _ (s i), sheaf_product (s i), ← sheaf_tens ((V i).finiteHeight_rho _) ((V i).finiteHeight_rho _), reindex_eq_map]
  simp [Lin.Sub.tens]

theorem images (h : TameSheaf V F) (i) : images ((⊤ : Class R).image (V i).ρ.toHom) (F i) :=
  let ⟨_, _, X, f, e⟩ := h; ⟨_, _, _, f, ⟨X, trivial, rfl⟩, (V i).finiteHeight_rho X, (e i).symm⟩

theorem height_eq {i j l} (s : Scales (V i) (V j) l) : TameSheaf V F → height (F j) = l * height (F i) := by
  rintro ⟨_, _, X, f, e⟩
  have := s _ (X ⊓ ker f)
  simp only [Hom.map_inf, Hom.map_comap, Lax.map_bot] at this
  simp only [e, height_map_sheaf f (View.finiteHeight_rho ..), s _ X, mul_sub, this]

end TameSheaf

theorem exists_common_sites [Finite α] (F : ∀ i, (V i).Ω.Sheaf ι) : ∃ S : Set Site, S.Countable ∧ ∀ i, Lies S (F i) := by
  choose S c h using fun i => exists_lies (F i)
  exact ⟨_, countable_iUnion c, fun i => Lies.mono (h i) (subset_iUnion S i)⟩

namespace Rational
variable {J J' : ∀ i, (V i).Ω.Place → ℝ}

theorem isIdeal (h : Rational V J) (i) : IsIdeal (J i) := let ⟨_, _, t⟩ := h; ⟨(t i).1, (t i).2⟩

theorem isRational (h : Rational V J) (i) : IsRational (V i).ρ (J i) := let ⟨_, a, t⟩ := h; ⟨_, fun n => (a n).images i, t i⟩

theorem congr (h : Rational V J) (e : ∀ i, J i =ᵐ[volume] J' i) : Rational V J' := h.imp fun _ h => ⟨h.1, fun i => (h.2 i).congr (e i)⟩

protected theorem zero : Rational V 0 := ⟨fun _ _ => ⊤, fun _ => by simpa using tameSheaf V (⊤ : R.Sub Unit), fun _ => Vanishing.top_zero⟩

protected theorem add : Rational V J → Rational V J' → Rational V (J + J') := by
  rintro ⟨I, a, t⟩ ⟨I', a', t'⟩
  choose g s h using fun n => (a n).exists_mul (a' n)
  exact ⟨_, h, fun i => (t i).mul ((t' i).move g) (s · i)⟩

protected theorem sup : Rational V J → Rational V J' → Rational V (J ⊔ J') :=
  fun ⟨_, a, t⟩ ⟨_, a', t'⟩ => ⟨_, fun n => (a n).inf (a' n), fun i => (t i).inf (t' i)⟩

protected theorem inf : Rational V J → Rational V J' → Rational V (J ⊓ J') :=
  fun ⟨_, a, t⟩ ⟨_, a', t'⟩ => ⟨_, fun n => (a n).sup (a' n), fun i => (t i).sup (t' i)⟩

protected theorem sum {β : Type*} {s : Finset β} {J : β → ∀ i, (V i).Ω.Place → ℝ} (h : ∀ b ∈ s, Rational V (J b)) : Rational V (∑ b ∈ s, J b) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h

theorem integral_eq {i j l} (s : Scales (V i) (V j) l) : Rational V J → ∫ p, J j p = l * ∫ p, J i p :=
  fun ⟨_, a, t⟩ => tendsto_nhds_unique ((t j).height.congr fun n => (a n).height_eq s) ((t i).height.const_mul l)

variable [Finite α]

protected theorem quantile {F : ∀ i, (V i).Ω.Sheaf Unit} (h : TameSheaf V F) {t : ℝ} (l : ∀ i, sheafCorank (F i) < t) :
    Rational V fun i => quantile (F i) t := by
  obtain ⟨S, c, o⟩ := exists_common_sites F
  obtain ⟨g, k, -⟩ := exists_copies ℕ countable_empty c countable_empty (empty_disjoint S)
  exact ⟨_, fun m => .sorted (fun n => h.move (g n)) m ⌈(1 - t - Vanishing.margin m) * m⌉₊,
    fun i => Vanishing.tendsTo_sorted (fun m => ⟨_, fun n _ => Lies.image (o i) (g n), fun _ _ _ l => k.pairwise l.ne⟩) (l i)⟩

theorem of_near (d : ∀ i, IsIdeal (J i)) (h : ∀ ε > 0, ∃ J', Rational V J' ∧ ∀ i, ∫ p, |J i p - J' i p| ≤ ε) : Rational V J := by
  have (n : ℕ) : ∃ I, TameSheaf V I ∧ ∀ i, err (J i) (I i) ≤ 3 * (1 / (n + 1)) := by
    obtain ⟨J', ⟨I, a, t⟩, l⟩ := h (1 / (n + 1)) (by positivity)
    obtain ⟨m, e⟩ := (eventually_all.2 fun i => (t i).err.eventually_lt_const (show (0 : ℝ) < 1 / (n + 1) by positivity)).exists
    exact ⟨_, a m, fun i => by linarith [err_le (d i).1 (t i).1 (I m i), e i, l i]⟩
  choose I a e using this
  exact ⟨I, a, fun i => tendsTo_iff_err.2 ⟨(d i).1, (d i).2,
    squeeze_zero (by simp) (e · i) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ))⟩⟩

theorem of_eventually {β : Type*} {l : Filter β} [l.NeBot] [l.IsCountablyGenerated] {I : β → ∀ i, (V i).Ω.Place → ℝ} (h : ∀ b, Rational V (I b))
    (d : ∀ i, IsIdeal (J i)) (d' : ∀ i, IsIdeal (J' i)) (le : ∀ i b, I b i ≤ᵐ[volume] J' i) (t : ∀ i, ∀ᵐ p, ∀ᶠ b in l, I b i p = J i p) : Rational V J := by
  have (i : α) : Tendsto (fun b => ∫ p, |J i p - I b i p|) l (𝓝 (∫ _ : (V i).Ω.Place, 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun b => ((d i).1.sub ((h b).isIdeal i).1).abs.1) (.of_forall fun b => ?_)
      ((d i).1.add (d' i).1) ((t i).mono fun p t => tendsto_const_nhds.congr' (t.mono fun b e => by simp [e]))
    filter_upwards [(d i).2, ((h b).isIdeal i).2, le i b] with p (_ : 0 ≤ J i p) (_ : 0 ≤ I b i p) _
    simp only [Real.norm_eq_abs, Pi.add_apply]; grind
  exact of_near d fun ε q => (eventually_all.2 fun i => (this i).eventually_le_const (by simpa using q)).exists.elim fun b e => ⟨_, h b, e⟩

theorem lenMod_eq {i j l} (s : Scales (V i) (V j) l) {F : ∀ i, (V i).Ω.Sheaf Unit} (f : TameSheaf V F) :
    Rational V J → lenMod (J j) (F j) = l * lenMod (J i) (F i) := by
  rintro ⟨I, a, t⟩
  choose g d _ using fun n => f.exists_mul (a n)
  have (i : α) := Vanishing.tendsto_height_inf ((t i).move g) fun n => (d n i).symm
  simp only [pow_unit] at this
  linarith [tendsto_nhds_unique ((this j).congr fun n => (f.inf ((a n).move (g n))).height_eq s) ((this i).const_mul l), f.height_eq s]

theorem matches' {i j l} (s : Scales (V i) (V j) l) (h : Rational V J) : Matches (V i).ρ (V j).ρ l (J i) (J j) :=
  ⟨h.integral_eq s, fun K A => by rw [van, van, mul_sub, ← h.lenMod_eq s (tameSheaf V A), ← h.lenMod_eq s ((tameSheaf V K).sup (tameSheaf V A))]⟩

end Rational
end Maass.Descent.Ideals
