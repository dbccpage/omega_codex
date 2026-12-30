import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.ValuedApproximation
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section
namespace SteinbergForms.Absolute.Flat
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {H U S : Set Site} {θ : ℝ}

namespace Window
variable {k : SubField K} {W : Window k H}

structure Slice (W : Window k H) (θ : ℝ) (U : Set Site) where
  pos : 0 < θ
  countable : U.Countable
  disjoint : Disjoint H U
  E : W.I → K.Sub Unit
  fits : W.Fits E (ball θ)
  low (i) : (W.σ i).R ⌈θ⌉₊ ≤ E i
  on_E (i) : On H (E i)
  down (i : W.I) {ι : Type} [Finite ι] : K.Sub ι → K.Sub ι
  mem (i) {ι : Type} [Finite ι] {X : K.Sub ι} : k X → k (down i X)
  on_down (i) {ι : Type} [Finite ι] {X : K.Sub ι} {S} : On S X → On (H ∪ U ∪ S) (down i X)
  spec : ∀ᶠ i in W.𝒰, ∃ c : Cancel H (E i) ((W.σ i).R 0), c.new ⊆ U ∧ ∀ {ι : Type} [Finite ι] (X : K.Sub ι), down i X = c.down X

variable [IsConst k]

theorem on_sections {Y : K.Mod ι} (y : Lies S Y) (i) : On (H ∪ S) (W.sections Y i) :=
  on_best (mul_pos two_pos (W.σ i).p_pos).le (by have := (W.σ i).lies; have := (W.σ i).on_P; sites)

theorem exists_slice (t : W.Tight (ball θ : K.Mod Unit)) (p : 0 < θ) (cU : U.Countable) (big : U.Infinite) (d : Disjoint H U) : Nonempty (W.Slice θ U) := by
  let E (i) := W.sections (ball θ) i ⊓ (W.σ i).R 0 ⊔ (W.σ i).R ⌈θ⌉₊
  have f : W.Fits E (ball θ) := by simpa [p.le, Nat.le_ceil] using (t.fits.inf (W.fits_ball Unit 0)).sup (W.fits_ball Unit ⌈θ⌉₊)
  have o (i) : On H (E i) := (On H).sup ((On H).inf (by simpa using on_sections (lies_ball ∅ θ) i) (Stage.on_R ..)) (Stage.on_R ..)
  have (i : W.I) : ∃ down : ∀ (ι : Type) [Finite ι], K.Sub ι → K.Sub ι, (∀ (ι : Type) [Finite ι] (X : K.Sub ι), k X → k (down ι X)) ∧
      (∀ (ι : Type) [Finite ι] (X : K.Sub ι) (S), On S X → On (H ∪ U ∪ S) (down ι X)) ∧
      (E i < (W.σ i).R 0 → ∃ c : Cancel H (E i) ((W.σ i).R 0), c.new ⊆ U ∧ ∀ {ι : Type} [Finite ι] (X : K.Sub ι), down ι X = c.down X) := by
    by_cases l : E i < (W.σ i).R 0
    swap; · exact ⟨fun _ _ => id, by simp, fun _ _ _ _ => On.inr, by simp [l]⟩
    obtain ⟨c, m, -⟩ := (IsConst.rich (k := k)).exists_cancel (le_baseConstantPart (f.mem i)) (Stage.R_mem ..) l W.countable (o i) (Stage.on_R ..) cU
    obtain ⟨h, into⟩ := exists_into c.countable big
    obtain ⟨g, a, b⟩ := Site.exists_glue₂ W.countable c.countable 1 h c.disjoint (by simpa using d.mono_right into)
    let c' := c.copy g (Set.EqOn.image_eq_self a) (On.fixed (o i) a) (On.fixed ((W.σ i).on_R 0) a)
    have s : c'.new ⊆ U := (Set.image_congr b).trans_subset into
    exact ⟨fun _ _ => c'.down, fun _ _ _ => (m.copy ..).down (f.mem i), fun _ _ _ _ x => On.mono (c'.on_down x) (by gcongr), fun _ => ⟨c', s, fun _ => rfl⟩⟩
  choose down m u spec using this
  refine ⟨p, cU, d, E, f, fun _ => le_sup_right, o, (down · _), fun i _ _ _ => m i _ _, fun i _ _ _ _ => u i _ _ _, ?_⟩
  filter_upwards [((W.fits_ball Unit 0).tendsto_excess₂ f).eventually_ne (b₂ := 0) (by simp [len_ball_ball p.le, p.ne'])] with i n
  exact spec i (lt_of_le_of_ne (sup_le inf_le_right ((W.σ i).antitone (by simp))) fun e => n (by simp [e]))

namespace Slice
variable (s : W.Slice θ U) {X X' : W.I → K.Sub ι} {Y Z : K.Mod ι} {A : K.Sub ι}

def lim (X : W.I → K.Sub ι) : (FieldUltrapower W.𝒰 K).Sub ι := ulim W.𝒰 fun i => s.down i (X i)

instance [HasLim X] : HasLim fun i => s.down i (X i) :=
  have ⟨_, c, o⟩ := HasLim.exists_on X; .of_on ((W.countable.union s.countable).union c) fun i => s.on_down i (o i)

instance : HasLim (W.sections Y) := have ⟨_, c, o⟩ := exists_lies Y; .of_on (W.countable.union c) (on_sections o)

instance (n) : HasLim fun i => (W.σ i).R n := .of_on W.countable fun _ => Stage.on_R ..

theorem fits_pow (ι : Type) [Finite ι] : W.Fits (fun i => (s.E i).pow ι) (ball θ) :=
  ⟨isLat_ball _, fun i => k.pow (s.fits.mem i), by simpa using s.fits.le.pow ι, by
    convert s.fits.size.const_mul (Nat.card ι : ℝ) using 2
    · simp [Stage.size]; ring
    · simp [vol_ball]⟩

theorem excess_lim_eq_len_div [HasLim X] [HasLim X'] (x : W.Fits (fun i => X i ⊔ (s.E i).pow ι) Y) (x' : W.Fits (fun i => X' i ⊔ (s.E i).pow ι) Z)
    (o : ∀ i, On Uᶜ (X i)) (o' : ∀ i, On Uᶜ (X' i)) : exc (s.lim X) (s.lim X') = len (Y ⊓ ball 0) Z / θ := by
  have u := (W.fits_ball Unit 0).tendsto_excess₂ s.fits
  have t := (x.inf (W.fits_ball ι 0)).tendsto_excess₂ x'
  simp only [Int.cast_zero, len_ball_ball s.pos.le, sub_zero, Nat.card_unique, Nat.cast_one, mul_one, pow_unit] at u t
  refine tendsto_nhds_unique (tendsto_exc_ultralimit ..) ((t.div u s.pos.ne').congr' (s.spec.mono fun i ⟨c, l, e⟩ => ?_))
  have := o i; have := o' i; have := s.on_E i; have := s.disjoint
  simp only [e, Pi.div_apply]
  rw [← c.down_sup_kernel (X i), c.excess_down (by sites) (by sites), div_div_div_cancel_right₀ (W.σ i).unit_pos.ne', excess_of_ge₂ c.le]

theorem lim_eq [HasLim X] (x : W.Fits X Y) (z : W.Tight Z) (o : ∀ i, On Uᶜ (X i)) (l : Lies Uᶜ Z) (e : (Y ⊔ ball θ) ⊓ ball 0 = (Z ⊔ ball θ) ⊓ ball 0) :
    s.lim (W.sections Z) = s.lim X := by
  have o' (i) : On Uᶜ (W.sections Z i) := by have := on_sections l i; have := s.disjoint; sites
  have a := x.sup (s.fits_pow ι); have b := z.fits.sup (s.fits_pow ι)
  refine le_antisymm (excess_eq_zero₂.1 ?_) (excess_eq_zero₂.1 ?_)
  · rw [s.excess_lim_eq_len_div b a o' o, ← e, len_of_le inf_le_left, zero_div]
  · rw [s.excess_lim_eq_len_div a b o o', e, len_of_le inf_le_left, zero_div]

def val (A : K.Sub ι) : (FieldUltrapower W.𝒰 K).Sub ι := s.lim (W.sections (lat A ⊔ ball θ))

include s in
theorem tight (h : W.Sharp A) : W.Tight (lat A ⊔ ball θ) := h.cut (by simpa using tight_ball 0) ⟨_, s.fits_pow ι⟩

theorem rk_map (h : W.Sharp A) (o : On Uᶜ A) (f : Mat ι κ) : rk ((s.val A).map f) = test θ f A := by
  have d := s.disjoint
  have off (i) : On Uᶜ (W.sections (lat A ⊔ ball θ) i ⊓ ((W.σ i).R 0).pow ι) := by
    have := on_sections (S := Uᶜ) (Y := lat A ⊔ ball θ) (by sites) i; have := (W.σ i).on_R 0; sites
  have e := s.excess_lim_eq_len_div (X' := fun _ => ⊥) (((s.tight h).fits.inf (W.fits_ball ι 0)).exact (s.fits_pow κ) f).2 (by simpa using s.fits_pow κ)
    (fun i => (On _).map (off i)) (by simp)
  have b : s.lim (fun _ => (⊥ : K.Sub κ)) = ⊥ := (ultralimit_congr₄ (s.spec.mono fun i ⟨c, _, e⟩ => by simp [e])).trans ultralimit_bot
  rw [Int.cast_zero, inf_eq_left.2 (sup_le (lat_le_ball A) (ball_le_ball s.pos.le)), Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_ball_le f θ),
    inf_eq_left.2 (sup_le (map_le_ball f (lat_le_ball A)) (ball_le_ball s.pos.le)), len_sup, ← mul_test f A s.pos, mul_div_cancel_left₀ _ s.pos.ne', b] at e
  rw [← e, excess_bot₂, val, lim, ← ultralimit_map₂]
  refine congrArg rk (ultralimit_congr₄ (s.spec.mono fun i ⟨c, l, e⟩ => ?_))
  rw [e, e, c.down_map (On.mono (off i) (Set.compl_subset_compl.2 l)) inf_le_right, c.down_inf_source]

theorem val_prod {B : K.Sub κ} (a : W.Sharp A) (b : W.Sharp B) (o : On Uᶜ A) (o' : On Uᶜ B) : s.val (A.prod B) = (s.val A).prod (s.val B) := by
  have d := s.disjoint
  refine (s.lim_eq ((s.tight a).fits.prod (s.tight b).fits) (s.tight (a.prod b)) (fun i => ?_) (by sites) (by simp [Lin.Sub.prod_sup])).trans ?_
  · have := on_sections (S := Uᶜ) (Y := lat A ⊔ ball θ) (by sites) i; have := on_sections (S := Uᶜ) (Y := lat B ⊔ ball θ) (by sites) i; sites
  refine (ultralimit_congr₄ (s.spec.mono fun i ⟨c, _, e⟩ => ?_)).trans (ultralimit_prod₂ ..)
  ext; simp only [e, Lin.Sub.mem_prod, c.mem_down, pow_sum, ← Lin.Sub.prod_sup, forall_and]

theorem val_const (a : k A) (o : On (H ∪ U)ᶜ A) : s.val A = udiag W.𝒰 K A := by
  have d := s.disjoint
  have h : On Hᶜ A := by sites
  refine (s.lim_eq ((fits_const a h ⌈θ⌉₊).inf (W.fits_ball ι 0)) (s.tight (.const a h)) (fun i => ?_) (by sites) ?_).trans ?_
  · have := (W.σ i).on_R 0; have := (W.σ i).on_R ⌈θ⌉₊; have := (W.σ i).on_R (-⌈θ⌉₊); sites
  · rw [trunc, inf_assoc, inf_eq_right.2 (inf_le_of_right_le (ball_le_ball (by simp))), sup_inf_assoc_of_le (sub A) (ball_le_ball (by simp)), sup_assoc,
      sup_eq_right.2 (le_sup_of_le_right (ball_le_ball (Nat.le_ceil θ))), lat]; simp
  refine (ultralimit_congr₄ (s.spec.mono fun i ⟨c, l, e⟩ => ?_)).trans (ulim_const_eq_ultrapowerDiagonal A)
  have le : (W.σ i).R 0 ≤ (W.σ i).R (-⌈θ⌉₊) := (W.σ i).antitone (by simp)
  dsimp only
  rw [e, inf_assoc, inf_eq_right.2 (inf_le_of_right_le (pow_mono le)), c.down_inf_source, ← c.down_sup_kernel, sup_assoc,
    sup_eq_right.2 (le_sup_of_le_right (pow_mono (s.low i))), c.down_sup_kernel, c.down_off (by sites)]

end Slice
end Window

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {j : SitedFieldEmbedding k K}

theorem _root_.SteinbergForms.IsTrivialValuationOn.isConst (h : IsTrivialValuationOn j) : IsConst j.range := ⟨j.rich_range, by
  rintro _ _ _ _ f _ ⟨X, -, rfl⟩
  exact lat_map (red_map_of_test (θ := 1) ((j.rk_eq _).trans (h one_pos f X).symm ▸ (congrArg rk (j.map_map f X)).ge))⟩

theorem imitable_of_shifts [IsConst j.range] {T : K.Sub Unit} (slow : Slow j.range T) (sh : Shifts j.range T)
    (scalar : ∀ t, slowField j.range (scalarRel t : K.Sub (Unit ⊕ Unit))) : Imitable j (slowField j.range) := by
  refine ⟨fun X => le_slowField (j.range_self X), fun {θ V} p cV big => ?_⟩
  obtain ⟨H, U, rfl, d, bH, bU⟩ : ∃ H U, H ∪ U = V ∧ Disjoint H U ∧ H.Infinite ∧ U.Infinite := by
    obtain ⟨H, U, rfl, d, e⟩ := big.exists_union_disjoint_cardinal_eq_of_infinite
    have : H.Infinite ↔ U.Infinite := by simp only [← Set.infinite_coe_iff, Cardinal.infinite_iff, e]
    exact ⟨H, U, rfl, d, by simpa [Set.infinite_union, this] using big⟩
  obtain ⟨cH, cU⟩ := Set.countable_union.1 cV
  obtain ⟨W, good⟩ := exists_window cH bH slow sh
  obtain ⟨s⟩ := W.exists_slice ((W.sharp good (scalar θ) (by simp)).tight_ball p.le) p cU bU d
  let e := j.upow W.𝒰
  have (ι : Type) [Finite ι] (A : K.Sub ι) : ∃ B, e B = s.val A := by
    choose X _ h using fun i => s.mem i (X := W.sections (lat A ⊔ ball θ) i) (best_mem _ _ _ (mul_pos two_pos (W.σ i).p_pos).le)
    replace h (i) : j (X i) = _ := h i
    have : HasLim X := .of_imp (fun i => s.down i (W.sections (lat A ⊔ ball θ) i)) fun i _ o => j.on_iff.1 (h i ▸ o)
    exact ⟨ulim _ X, by simp [e, h, Window.Slice.val, Window.Slice.lim]⟩
  choose v eq using this
  have sharp {ι : Type} [Finite ι] {A : K.Sub ι} : ((slowField j.range).toClass ⊓ On (H ∪ U)ᶜ) A → W.Sharp A ∧ On Uᶜ A :=
    fun ⟨m, _⟩ => ⟨W.sharp good m (by sites), by sites⟩
  refine ⟨_, _, upow k W.𝒰, v _, fun f A a => ?_, fun a b => e.eq_iff.1 ?_, fun {_ _ X} o => e.eq_iff.1 ?_, fun {_ _ A S} _ o => e.on_iff.1 ?_⟩
  · rw [← s.rk_map (sharp a).1 (sharp a).2, ← eq, ← Hom.map_map, e.rk_eq]
  · rw [Lax.map_prod, eq, eq, eq, s.val_prod (sharp a).1 (sharp b).1 (sharp a).2 (sharp b).2]
  · rw [eq, s.val_const (j.range_self X) (j.on o)]; simp [e]
  · rw [eq]; exact on_ultralimit (.of_forall fun i => On.mono (s.on_down i (Window.on_sections (S := S) (by sites) i)) (by grind))

end SteinbergForms.Absolute.Flat
