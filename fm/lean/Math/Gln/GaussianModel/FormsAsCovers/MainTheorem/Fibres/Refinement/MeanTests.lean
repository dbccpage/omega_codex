import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxSums

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Filter Topology Transport Finset Robustness.Ranks Generic
open Transport.Frame (rowModuleFunctor length_points_obj)
open Grand.Limit (Divisors)
open FormsAsCovers.Tests (Cox RegularFrom)
open scoped NNReal ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [Algebra ℚ R] [NeZero r] {R₀ : Type} [Ring R₀] [Algebra ℚ R₀] [BigLength R₀] {κ : Kind 𝒜} {h : G} {η μ ε : ℝ}

structure IsRead (κ : Kind 𝒜) (h : G) (ω : ℝ → ℝ) (V : GrMod 𝒜 (ModuleCat.{0} R₀)) (Q : 𝔸.Mod R₀) (η : ℝ) : Prop where
  onto : IsOnto V κ h (reach r)
  near : ∃ M, Casts V ((rowModuleFunctor R₀ 𝒜).obj M) κ h (reach r) η ∧ IsNear κ h (reach r) M Q η
  under : κ.Under h ω Q
  lim : Tendsto ω (𝓝[>] 0) (𝓝 0)

variable (r κ h) in
def Approach {I : Type} (l : Filter I) (c : I → ℝ) (V : I → GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (V₀ : GrMod 𝒜 (ModuleCat.{0} R₀)) : Prop :=
  ∀ ⦃α β : Type⦄ [Fintype α] [Fintype β] (a : α → window κ h (reach r)) (b : β → window κ h (reach r)) (s : α → β → B), (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
    Tendsto (fun q => c q * mrank (a · |>.1) (b · |>.1) s (V q)) l (𝓝 (Grand.ParametrisedFamilies.gauge R₀ (matrix V₀ (a ·) (b ·) s).range ⊥).toReal)

variable (𝒜) in
structure Query (W : Set G) where
  (m n : ℕ)
  a : Fin m → W
  b : Fin n → W
  s : Fin m → Fin n → B
  mem (i j) : s i j ∈ 𝒜 (b j - a i)

abbrev Query.rank {W} (q : Query 𝒜 W) (V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) : ℝ := mrank (q.a · |>.1) (q.b · |>.1) q.s V
abbrev Query.gauge {W} (q : Query 𝒜 W) (V : GrMod 𝒜 (ModuleCat.{0} R₀)) : ℝ := (Grand.ParametrisedFamilies.gauge R₀ (matrix V (q.a ·) (q.b ·) q.s).range ⊥).toReal

attribute [local instance] Abelian.hasFiniteBiproducts

theorem matrix_equiv {C : Type*} [Category C] [Abelian C] {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] {X : α → C} {Y : β → C} (f : ∀ i j, X i ⟶ Y j)
    (e : α' ≃ α) (e' : β' ≃ β) : (biproduct.matrix fun i j => f (e i) (e' j)) = (biproduct.reindex e X).hom ≫ biproduct.matrix f ≫ (biproduct.reindex e' Y).inv :=
  biproduct.hom_ext' _ _ fun _ => biproduct.hom_ext _ _ fun _ => by simp [Function.comp_def]

omit [NeZero r] in
theorem IsShown.mono {L β ν η' μ'} {V} {Q : 𝔸.Mod R} (k : IsShown κ h L β ν V Q η μ) (x : η ≤ η') (y : μ ≤ μ') (p : ∀ a, 0 ≤ β a) (q : ∀ θ ≥ 0, 0 ≤ ν θ) : IsShown κ h L β ν V Q η' μ' :=
  ⟨k.1.imp fun _ ⟨s, n, l⟩ => ⟨s.mono le_rfl x, ⟨n.1, n.2.mono x, (n.3 · · |>.trans x)⟩, fun a => by have := p a; grw [l, x, y]⟩, fun θ m => (k.2 θ m).trans (mul_le_mul_of_nonneg_left y (q θ m.1))⟩

section
variable {ι : Type} {A : Language.Rich 𝔸} (D : Scale ι A) [HasStandard 𝔸] {ω : ι → ℝ → ℝ} {ν : ℝ → ℝ}

theorem agree_const (m : IsModulus D.𝒰 ω) (pos : 0 < ε) (η0 : 0 ≤ η) : ∀ᶠ i in D.𝒰, ∀ {I R R₀ : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Ring R₀] [Algebra ℚ R₀] [BigLength R₀]
    {l : Filter I} {c : I → ℝ} {V : I → GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} {Q : I → 𝔸.Mod R} {V₀} {Q₀ : 𝔸.Mod R₀} {β : G → ℝ}, IsRead (D.κ i) (D.h i) (ω i) V₀ Q₀ η →
    (∀ {α β : Type} [Fintype α] [Fintype β] (a : α → window (D.κ i) (D.h i) (reach r)) (b : β → window (D.κ i) (D.h i) (reach r)) (s : α → β → B), (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
      Tendsto (fun q => c q * mrank (a · |>.1) (b · |>.1) s (V q)) l (𝓝 (Grand.ParametrisedFamilies.gauge R₀ (matrix V₀ (a ·) (b ·) s).range ⊥).toReal)) →
    (∀ᶠ q in l, ∃ M, 0 < c q ∧ Casts ((rowModuleFunctor R 𝒜).obj (V q)) ((rowModuleFunctor R 𝒜).obj M) (D.κ i) (D.h i) (reach r) (η / c q) ∧ IsNear (D.κ i) (D.h i) (reach r) M (Q q) (η / c q) ∧
      (∀ a, c q * len (M.obj a) ≤ β a) ∧ (D.κ i).Under (D.h i) (ω i · / c q) (Q q)) → ∀ᶠ q in l, |c q * D.t (Q q) - D.t Q₀| ≤ Scale.slack r * η + ε := by
  filter_upwards [D.agree m pos η0]
  rintro i agree I R R₀ _ _ _ _ _ _ l c V Q V₀ Q₀ β ⟨onto, ⟨M₀, casts, near⟩, under, lim⟩ ranks good
  obtain ⟨J, big, good⟩ := good.exists_mem
  choose M c0 k using fun q : J => good q q.2
  rw [← map_comap_of_mem (m := (Subtype.val : J → I)) (f := l) (by simpa)]
  refine mem_map.2 (mem_iff_ultrafilter.2 fun U le => ?_)
  replace ranks {α β : Type} [Fintype α] [Fintype β] (a b s m) := (@ranks α β _ _ a b s m).comp (tendsto_comap.mono_left le)
  let S (b : Bool) := (cond b (D.stage R i).c (D.stage R₀ i).c)
  have := @agree J U (fun b _ => (S b).R) (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun _ _ => inferInstance) (Bool.rec 1 fun q => ⟨c q, (c0 q).le⟩)
    (Bool.rec (fun _ => M₀) M) (Bool.rec (fun _ => Q₀) (Q ·)) (Bool.rec (fun _ => η) (η / c ·)) (Bool.rec (fun _ => V₀) fun q => (rowModuleFunctor R 𝒜).obj (V q))
  have cast (q : J) (x : ℝ) : ENNReal.ofNNReal ⟨c q, (c0 q).le⟩ * .ofReal x = .ofReal (c q * x) := by rw [ENNReal.ofReal_mul (c0 q).le, ENNReal.ofReal_eq_coe_nnreal (c0 q).le]; rfl
  refine (this ⟨Bool.forall_bool.2 ⟨fun a m => ⟨_, .of_forall fun _ => (one_mul _).trans_le (ENNReal.coe_toNNReal (casts.finite m)).ge⟩, fun a m => ?_⟩, fun a b s m => ?_⟩
    (Bool.forall_bool.2 ⟨fun a => ⟨1 * len (M₀.obj a), .of_forall fun _ => le_rfl⟩, fun a => ⟨β a, .of_forall (k · |>.2.2.1 a)⟩⟩) (fun _ => onto)
    (Bool.forall_bool.2 ⟨fun _ => casts, (k · |>.1)⟩) (Bool.forall_bool.2 ⟨fun _ => ⟨near, (one_mul η).le⟩, fun q => ⟨(k q).2.1, (mul_div_cancel₀ η (c0 q).ne').le⟩⟩)
    (Bool.forall_bool.2 ⟨fun θ m _ => (one_mul _).trans_le (under θ m), fun θ m q => (le_div_iff₀' (c0 q)).1 ((k q).2.2.2 θ m)⟩) lim).mono
      fun q l => (congrArg (|c q * D.t (Q q) - ·|) (one_mul _)).ge.trans l
  · refine ⟨_, ((ranks (fun _ : Unit => ⟨a, m⟩) (fun _ : Unit => ⟨a, m⟩) 1 (by simpa using SetLike.one_mem_graded 𝒜)).eventually_le_const (lt_add_one _)).mono fun q l =>
      le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal l)⟩
    rw [Function.comp, mrank_unit, Pi.one_apply, Pi.one_apply, GrMod.act_one, rank_of_mono, ← cast]; exact congrArg _ (length_points_obj _)
  have fin : Grand.ParametrisedFamilies.gauge R₀ (matrix V₀ (a ·) (b ·) s).range ⊥ ≠ ∞ := by
    rw [← erank_matrix]; exact ne_top_of_le_ne_top (by rw [objectLength_biproduct]; exact ENNReal.sum_ne_top.2 fun j _ => casts.finite (b j).2) (imageLength_le_tgt _)
  exact ⟨_, fin, Bool.forall_bool.2 ⟨tendsto_const_nhds.congr fun _ => (one_mul _).symm,
    (ENNReal.ofReal_toReal fin ▸ ENNReal.tendsto_ofReal (ranks a b s m) :).congr fun q => (cast ..).symm.trans (congrArg _ (gauge_range_eq_rank ..).symm)⟩⟩

theorem agree_shown (m : IsModulus D.𝒰 ω) (pos : 0 < ε) (η0 : 0 ≤ η) (le : ∀ i, ∀ θ ∈ Set.Icc 0 1, ν θ * μ ≤ ω i θ) : ∀ᶠ i in D.𝒰,
    ∀ {I R R₀ : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Ring R₀] [Algebra ℚ R₀] [BigLength R₀] {l : Filter I} {c : I → ℝ} {V : I → GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)}
    {V₀ β} {Q : I → 𝔸.Mod R} {Q₀ : 𝔸.Mod R₀}, IsRead (D.κ i) (D.h i) (ω i) V₀ Q₀ η → Approach r (D.κ i) (D.h i) l c V V₀ →
    (∀ᶠ q in l, 0 < c q ∧ IsShown (D.κ i) (D.h i) (reach r) β ν (V q) (Q q) (η / c q) (μ / c q)) → ∀ᶠ q in l, |c q * D.t (Q q) - D.t Q₀| ≤ Scale.slack r * η + ε := by
  filter_upwards [agree_const D m pos η0] with i agree I R R₀ _ _ _ _ _ _ l c V V₀ β Q Q₀ read ranks good
  exact agree (β := (β · * (μ + η))) read (@ranks) <| good.mono fun q ⟨c0, ⟨M, shades, near, bound⟩, under⟩ =>
    ⟨M, c0, shades.casts, near, fun a => by grw [bound a]; exact le_of_eq (by field_simp), fun θ m => (under θ m).trans (by dsimp only; grw [← le i θ m, mul_div_assoc])⟩

theorem agree_finite (m : IsModulus D.𝒰 ω) (pos : 0 < ε) (η0 : 0 ≤ η) (le : ∀ i, ∀ θ ∈ Set.Icc 0 1, ν θ * μ ≤ ω i θ) : ∀ᶠ i in D.𝒰,
    ∀ (R : Type) {R₀ : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Ring R₀] [Algebra ℚ R₀] [BigLength R₀] {V₀} {Q₀ : 𝔸.Mod R₀} (β), IsRead (D.κ i) (D.h i) (ω i) V₀ Q₀ η →
    ∃ F : Finset (Query 𝒜 (window (D.κ i) (D.h i) (reach r))), ∃ δ > 0, ∀ ⦃c V⦄ ⦃Q : 𝔸.Mod R⦄, 0 < c → IsShown (D.κ i) (D.h i) (reach r) β ν V Q (η / c) (μ / c) →
      (∀ q ∈ F, |c * q.rank V - q.gauge V₀| ≤ δ) → |c * D.t Q - D.t Q₀| ≤ Scale.slack r * η + ε := by
  classical
  filter_upwards [agree_shown D m pos η0 le] with i agree R R₀ _ _ _ _ _ _ V₀ Q₀ β read
  by_contra! no
  choose c V Q c0 shown near far using fun q : Finset _ × ℕ => no q.1 (1 / (q.2 + 1)) Nat.one_div_pos_of_nat
  refine (agree (l := atTop) read (fun α β _ _ a b s m => ?_) (.of_forall fun q => ⟨c0 q, shown q⟩)).exists.elim (far · |>.not_ge)
  let e := (Fintype.equivFin α).symm; let e' := (Fintype.equivFin β).symm
  let x : Query 𝒜 _ := ⟨_, _, a ∘ e, b ∘ e', fun i j => s (e i) (e' j), fun _ _ => m _ _⟩
  rw [← prod_atTop_atTop_eq, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (((eventually_ge_atTop {x}).prod_inl _).mono fun q l =>
    le_of_eq_of_le (congrArg₂ (|c q * · - ENNReal.toReal ·|) (.symm ?_) (.symm ?_)) (near q x (singleton_subset_iff.1 l))) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)
  · exact (congrArg rank (matrix_equiv (fun i j => (V q).act (a i) (b j) (s i j)) e e')).trans ((rank_epi_comp ..).trans (rank_comp_mono ..))
  rw [← erank_matrix, ← erank_matrix]
  exact (congrArg erank (matrix_equiv (fun i j => V₀.act (a i) (b j) (s i j)) e e')).trans ((imageLength_epi_comp ..).trans (imageLength_comp_mono ..))

end
end FormsAsCovers.Summit.Fibres.Finer
