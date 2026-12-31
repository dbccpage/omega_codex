import Gln.GaussianModel.RankTwo.BaseChange.Values.Presentation
import Gln.GaussianModel.RankTwo.BaseChange.Values.FlatAtIndependentPointsSample
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Values
open scoped BigOperators

variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k'] {ι α : Type} [Finite ι] {R : Set Site} {ε : ℝ}
  (S : Surf E) {T : Surf k} {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'}

variable {S} in
theorem IsChange.field_eq (h : S.IsChange T f) : T.V.field = S.fieldOver f := by
  obtain ⟨c, e⟩ := h
  exact le_antisymm (c.generate (T.const_eq ▸ le_sup_left) fun _ _ _ x => e ▸ fieldOver_map x)
    (S.fieldOver_le (fun _ _ X => T.const_le (SitedFieldEmbedding.range_self _ X)) fun _ _ _ y => by have := c.field y; rwa [e] at this)

@[simp] theorem fieldOver_id : S.fieldOver (.id E) = S.V.field :=
  le_antisymm (S.fieldOver_le (fun _ _ X => S.const_le (SitedFieldEmbedding.range_self _ X)) (by simp)) fun _ _ _ y => by simpa using fieldOver_map (f := .id E) y

theorem exists_flat_terms [Finite α] {y : α → ℕ → k.Sub ι} (h : ∀ b, S.fieldOver f (ulim _ (y b))) (e : 0 < ε) :
    ∃ (R : Set Site) (a : ℕ → E.Sub Unit), R.Countable ∧ (∀ b n, On R (y b n)) ∧ (∀ n, On Rᶜ (a n) ∧ rk (ulim (hyperfilter ℕ) a) ≤ rk (a n)) ∧
      Fun.Flat ε (ulim _ a) ∧ ∀ b, ∃ C, Fun.Presents ε (Fun.map f (ulim _ a)) C (ulim _ (y b)) := by
  have := S.isRich_of_surface
  obtain ⟨R, c, o⟩ := HasLim.exists_on fun p : α × ℕ => y p.1 p.2
  obtain ⟨A, P, -, flat, -, d, oA, p⟩ := S.exists_presents h c e
  obtain ⟨a, rfl, r⟩ := Fun.exists_terms c (On.compl oA d)
  exact ⟨R, a, c, fun b n => o (b, n), r, flat, fun b => (p b).imp fun _ => And.left⟩

theorem eventually_samples {y : ℕ → k.Sub ι} (h : S.fieldOver f (ulim _ y)) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ z : Fin m → ℕ in Fun.tuples m, Fun.Samples ε (ulim _ y) fun a => y (z a) := by
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 2 * (Nat.card ι + 2) * (δ + δ) = ε := ⟨ε / (4 * (Nat.card ι + 2)), by positivity, by field_simp; ring⟩
  obtain ⟨R, a, c, o, r, flat, p⟩ := S.exists_flat_terms (fun _ : Unit => h) d
  obtain ⟨C, p⟩ := p ()
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (pow_pos d 2) (sub_pos.2 flat.pos))).eventually_gt_atTop 9] with m l
  filter_upwards [flat.eventually (fun n => (r n).2) d l, Fun.eventually_forall (p.eventually flat.pos (lt_add_of_pos_right δ d))] with z s q
  have : NeZero m := ⟨fun e => by norm_num [e] at l⟩
  intro K _ σ X
  exact (s.emb f).samples q ((flat.map f).mono (by linarith)) (p.mono (by linarith)) c
    (fun _ => f.on (r _).1) (fun _ => o () _) (SitedFieldEmbedding.on _ (on_ultralimit (.of_forall fun n => (r n).1))) (on_ultralimit (.of_forall (o ()))) σ X

theorem tendsto_rk {I : Type*} {l : Filter I} {K : I → Lin} [∀ i, Tensor (K i)] {σ : ∀ i, SitedFieldEmbedding k (K i)} {C : ∀ i, (K i).Sub ι} {y : ℕ → k.Sub ι} {u : ℕ → ℝ} {c : ℝ}
    (h : S.fieldOver f (ulim _ y)) (t : ∀ n, Tendsto (fun i => rk (C i ⊓ σ i (y n))) l (𝓝 (u n))) (t' : Tendsto u (hyperfilter ℕ) (𝓝 c)) :
    Tendsto (fun i => rk (Fun.const _ (C i) ⊓ Fun.map (σ i) (ulim _ y))) l (𝓝 c) := Metric.tendsto_nhds.2 fun ε e => by
  have e4 : 0 < ε / 4 := by positivity
  obtain ⟨m, s, p⟩ := ((S.eventually_samples h e4).and (eventually_ne_atTop 0)).exists
  have : NeZero m := ⟨p⟩
  obtain ⟨z, s, near⟩ := (s.and (Fun.eventually_forall (Metric.tendsto_nhds.1 t' _ e4))).exists
  filter_upwards [eventually_all.2 fun a => Metric.tendsto_nhds.1 (t (z a)) _ e4] with i d
  have s := abs_le.1 (s (σ i) (C i))
  simp only [Real.dist_eq, abs_lt] at d near ⊢
  have := Finset.expect_le (f := fun a => rk (C i ⊓ σ i (y (z a)))) (a := c + ε / 2) Finset.univ_nonempty fun a _ => by linarith [d a, near a]
  have := Finset.le_expect (f := fun a => rk (C i ⊓ σ i (y (z a)))) (a := c - ε / 2) Finset.univ_nonempty fun a _ => by linarith [d a, near a]
  constructor <;> linarith

theorem _root_.RankTwoForms.Values.dist_turn {Θ : k.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) {X Y : k.Sub ι} (r : rk Y = rk X) :
    dist (turn Θ X) Y = rk ((X.left Unit).prod Y) - 2 * rk (packAlong ι Θ ⊓ (X.left Unit).prod Y) := by
  have e : (packAlong ι Θ ⊓ (X.left Unit).prod Y).map .snd = turn Θ X ⊓ Y := by
    ext y; rw [mem_inf, turn, mem_pack]
    constructor
    · rintro ⟨v, ⟨m, h⟩, rfl⟩
      exact ⟨⟨v ∘ .inl, (mem_prod.1 h).1, by simpa using! (Sum.elim_comp_inl_inr v).symm ▸ m⟩, by simpa using (mem_prod.1 h).2⟩
    · exact fun ⟨⟨x, m, h⟩, n⟩ => ⟨_, ⟨h, mem_prod.2 ⟨m, n⟩⟩, by simp⟩
  have := e ▸ rk_map_eq (f := .snd) (X := packAlong ι Θ ⊓ (X.left Unit).prod Y) fun v m z => by
    obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
    obtain rfl : y = 0 := by simpa using z
    simp [((p.along ι).eq_iff (x' := 0) (y' := 0) m.1 (by simp)).2 rfl]
  rw [← this, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← turnEmb_apply p]; simp [r]; ring

theorem swaps_fieldOver [IsRich k] (f : SitedFieldEmbedding E k) : (Fun.const k).range.Swaps (S.fieldOver f) := fun g R c fix ι _ Y h ε e => by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
  have e5 : 0 < ε / 5 := by positivity
  obtain ⟨m, s, p⟩ := ((S.eventually_samples (f := f) (y := fun n => ((y n).left Unit).prod (perm g (y n)))
    (by rw [ultralimit_prod₂, ultralimit_left, ultralimit_perm]; exact Class.prod _ (Class.left _ h) (SubField.perm_mem _ g h)) e5).and (eventually_ne_atTop 0)).exists
  have : NeZero m := ⟨p⟩
  obtain ⟨z, s⟩ := s.exists
  obtain ⟨Θ, -, o, p, d⟩ := rich_top.exists_swap_family (X := fun a => y (z a)) (fun _ => auxiliaryOperator_top) g c fix e5
  refine ⟨_, SitedFieldEmbedding.range_self _ Θ, SitedFieldEmbedding.on _ o, p.hom _, ?_⟩
  have a := abs_le.1 (Fun.Samples.self s ⊤)
  have b := abs_le.1 (Fun.Samples.self s (packAlong ι Θ))
  replace d := Finset.expect_le Finset.univ_nonempty fun a _ => (d a).le
  simp only [dist_turn p (Emb.rk_eq ..), Finset.expect_sub_distrib, ← Finset.mul_expect] at d
  simp only [ultralimit_prod₂, ultralimit_left, ultralimit_perm, Lax.map_top, top_inf_eq, Hom.map_packAlong] at a b
  rw [dist_turn (p.hom _) (Emb.rk_eq ..)]
  linarith

theorem fieldOver_spec (δ : PSpec (On Rᶜ : Class k) k') (c : R.Countable)
    (o : ∀ {ι : Type} [Finite ι] {Y : k.Sub ι} {U}, On Rᶜ Y → On U Y → On (U ∪ R) (δ Y))
    (b : ∀ {ι : Type} [Finite ι] {X : E.Sub ι}, On Rᶜ X → δ (f X) = f' X) {y : ℕ → k.Sub ι} (r : ∀ n, On Rᶜ (y n))
    (h : S.fieldOver f (ulim _ y)) : S.fieldOver f' (ulim _ fun n => δ (y n)) := by
  refine ((S.fieldOver f').closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨η, e, l⟩ := exists_pos_mul_lt e (2 * (Nat.card ι + 3))
  obtain ⟨U, u, oy⟩ := HasLim.exists_on y
  obtain ⟨A, P, m, flat, -, d, oA, p⟩ := S.exists_presents (fun _ : Unit => h) (u.union c) e
  obtain ⟨C, p, oC⟩ := p ()
  replace oC : On Rᶜ C := On.mono (oC _ (on_ultralimit (.of_forall r))) (by sites)
  obtain ⟨a, _, oa, rfl⟩ := exists_ultralimit_on oA
  have q : Fun.Presents η (Fun.map f' (ulim _ a)) (δ C) (ulim _ fun n => δ (y n)) := by
    refine ⟨le_trans ?_ (p.1.trans_eq (by simp only [Emb.rk_eq])), ?_⟩
    · simp only [SitedFieldEmbedding.uprod_ultralimit, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_pow, ← ultralimit_sup]
      refine le_of_tendsto_of_tendsto' (tendsto_exc_ultralimit ..) (tendsto_exc_ultralimit ..) fun n => ?_
      have oR : On Rᶜ (a n) := by sites [oa n]
      have x : On Rᶜ ((f (a n)).pow ι) := Class.pow _ (f.on oR)
      have := δ.exc_value_le₂ oC (Class.sup _ x (r n))
      rwa [δ.map_sup_of_rk x (r n), δ.map_pow (f.on oR), b oR] at this
      rw [δ.map_pow (f.on oR), b oR, sup_comm, sup_comm _ (δ (y n)), rk_sup_pow (On.indep (On.inl (oy n)) (f.on (oa n)) d),
        rk_sup_pow (On.indep (o (r n) (oy n)) (f'.on (oa n)) d), δ.rk_eq (r n)]
      simp
    · rw [δ.rk_eq oC, rk_ultralimit_eq (by simpa only [δ.rk_eq (r _)] using tendsto_rk_ultralimit _ y)]; exact p.2
  exact (q.exists_mem (flat.map f') (On.indep (on_ultralimit (.of_forall fun n => o (r n) (oy n))) (SitedFieldEmbedding.on _ oA) d) (fieldOver_map m) (S.fieldOver_const _)).imp
    fun _ h => ⟨h.1, h.2.trans_lt l⟩

theorem fieldOver_point {x : Point k k'} (e : x.comp f.toPoint = f'.toPoint) {Y : (Fun k).Sub ι} (h : S.fieldOver f Y) :
    S.fieldOver f' (Fun.point x Y) := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
  simpa using S.fieldOver_spec (f' := f') (x.toPSpec _) Set.countable_empty (fun _ o => On.inl (x.on o)) (fun {_ _ X} _ => congr($e X)) (by simp) h

omit [Complete E] [Complete k] [Complete k'] in
theorem _root_.RankTwoForms.Fun.map_map {σ : SitedFieldEmbedding k k'} (e : σ.comp f = f') (Y : (Fun E).Sub ι) : Fun.map σ (Fun.map f Y) = Fun.map f' Y := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp [← e]

omit [Complete k] [Complete k'] in
theorem _root_.RankTwoForms.Values.restrict_apply {F N : SubField k} (σ : PartialFieldEmb N k') (l : F ≤ N) (X : k.Sub ι) : σ.restrict l X = σ X := rfl

theorem _root_.RankTwoForms.Values.range_sup_le {F F' : SubField k} {M : SubField k'} (τ : PartialFieldEmb (F ⊔ F') k') (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : k.Sub ι⦄, F X → M (τ X))
    (h' : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : k.Sub ι⦄, F' X → M (τ X)) : τ.range ≤ M := by
  let N := (τ.symm.restrict (inf_le_left (b := M))).range
  have e ⦃ι : Type⦄ [Finite ι] ⦃X : k.Sub ι⦄ (x : (F ⊔ F') X) (m : M (τ X)) : N X := ⟨τ X, ⟨τ.range_self x, m⟩, τ.symm_apply_apply x⟩
  refine τ.range_le.2 fun _ _ X x => ?_
  have l : F ≤ N := fun _ _ _ x => e (SubField.sup_left x) (h x)
  have l' : F' ≤ N := fun _ _ _ x => e (SubField.sup_right x) (h' x)
  obtain ⟨Y, y, rfl⟩ := (sup_le l l') x
  exact (τ.apply_symm_apply y.1).symm ▸ y.2

variable {I : Type} (𝒰 : Ultrafilter I) {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] (f : ∀ i, SitedFieldEmbedding E (K i))

theorem exists_exchange : ∃ τ : PartialFieldEmb (S.fieldOver (.ulim 𝒰 f)) (FieldUltraproduct 𝒰 fun i => Fun (K i)),
    τ.range ≤ .uprod 𝒰 (fun i => S.fieldOver (f i)) ∧
    (∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], τ (Fun.const _ (ulim 𝒰 X)) = ulim 𝒰 fun i => Fun.const _ (X i)) ∧
    ∀ {k : Lin} [Tensor k] [Complete k] {g : SitedFieldEmbedding E k} {σ : ∀ i, SitedFieldEmbedding k (K i)} {ι : Type} [Finite ι] {Y : (Fun k).Sub ι},
      (∀ i, (σ i).comp g = f i) → S.fieldOver g Y → τ (Fun.map (.ulim 𝒰 σ) Y) = ulim 𝒰 fun i => Fun.map (σ i) Y := by
  have le : S.V.field.image (Fun.map (.ulim 𝒰 f)) ≤ (Fun.map (.ulim 𝒰 f)).range := (SubField.gc _).monotone_l le_top
  obtain ⟨τ, c, m⟩ := PartialFieldEmb.exists_sup ((Fun.const _).transfer (.uprod 𝒰 fun i => Fun.const (K i)))
    (((Fun.map (.ulim 𝒰 f)).transfer (.ulim 𝒰 fun i => Fun.map (f i))).restrict le) (by
      rintro ι _ _ _ ⟨Y, h, rfl⟩ ⟨C, -, rfl⟩
      obtain ⟨C, _, rfl⟩ := exists_ultralimit_eq C
      rw [restrict_apply, SitedFieldEmbedding.transfer_apply, SitedFieldEmbedding.transfer_apply, SitedFieldEmbedding.uprod_ultralimit, SitedFieldEmbedding.ultralimit_apply, inf_comm, ← ultralimit_inf]
      obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
      refine rk_ultralimit_eq (S.tendsto_rk (f := .id E) (by simpa) (fun n => tendsto_rk_ultralimit 𝒰 _) ?_)
      simpa [inf_comm] using tendsto_rk_ultralimit (hyperfilter ℕ) fun n => ulim 𝒰 fun i => C i ⊓ f i (y n))
  replace c {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X] : τ (Fun.const _ (ulim 𝒰 X)) = ulim 𝒰 fun i => Fun.const _ (X i) := by
    rw [c (SitedFieldEmbedding.range_self ..)]; simp
  replace m {ι : Type} [Finite ι] {Y : (Fun E).Sub ι} (y : S.V.field Y) : τ (Fun.map (.ulim 𝒰 f) Y) = ulim 𝒰 fun i => Fun.map (f i) Y :=
    by rw [m ⟨Y, y, rfl⟩, restrict_apply, SitedFieldEmbedding.transfer_apply, SitedFieldEmbedding.ultralimit_apply]
  refine ⟨τ, range_sup_le τ ?_ ?_, c, fun {k _ _ g σ ι _ Y} e y => ?_⟩
  · rintro ι _ _ ⟨C, -, rfl⟩
    obtain ⟨C, _, rfl⟩ := exists_ultralimit_eq C
    exact c C ▸ SubField.uprod_ultralimit (.of_forall fun _ => S.fieldOver_const _)
  · rintro ι _ _ ⟨Y, y, rfl⟩
    exact m y ▸ SubField.uprod_ultralimit (.of_forall fun _ => fieldOver_map y)
  refine (PartialFieldEmb.equalizer_apply.1 (S.fieldOver_le (F := (τ.equalizer ((Fun.map (.ulim 𝒰 σ)).transfer (.ulim 𝒰 fun i => Fun.map (σ i)))).preimage (Fun.map (.ulim 𝒰 σ)))
    (fun _ _ X => ?_) (fun _ _ Y y => ?_) y)).2.trans (SitedFieldEmbedding.transfer_apply ..) <;>
    rw [SubField.preimage_apply, PartialFieldEmb.equalizer_apply, SitedFieldEmbedding.transfer_apply, and_iff_left (SitedFieldEmbedding.range_self ..)]
  · rw [Fun.map_const]; exact ⟨S.fieldOver_const _, (c _).trans (by simp)⟩
  · rw [Fun.map_map (show (SitedFieldEmbedding.ulim 𝒰 σ).comp g = .ulim 𝒰 f by ext1; simp [← e])]
    exact ⟨fieldOver_map y, (m y).trans (by simp only [SitedFieldEmbedding.ultralimit_apply, Fun.map_map (e _)])⟩

end RankTwoForms.Surf
