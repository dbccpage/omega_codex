import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.ConstantPresentation
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.IndependentPointsSample

noncomputable section
namespace RankTwoForms.Hybrid.MultiSurfaceFunctions.IsFunctions
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms.Values
open scoped BigOperators

variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k'] {I ι α : Type} [Countable I] {𝒰 : Ultrafilter I} [Finite ι]
  {R : Set Site} {ε : ℝ} {F : SubField (FieldUltrapower 𝒰 E)} (S : IsFunctions F) {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'}
include S

theorem spec (δ : PSpec (On Rᶜ : Class k) k') (c : R.Countable)
    (o : ∀ {ι : Type} [Finite ι] {Y : k.Sub ι} {U}, On Rᶜ Y → On U Y → On (U ∪ R) (δ Y))
    (b : ∀ {ι : Type} [Finite ι] {X : E.Sub ι}, On Rᶜ X → δ (f X) = f' X) {y : I → k.Sub ι} (r : ∀ n, On Rᶜ (y n))
    (h : fieldOver F f (ulim 𝒰 y)) : fieldOver F f' (ulim 𝒰 fun n => δ (y n)) := by
  refine ((fieldOver F f').closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨η, e, l⟩ := exists_pos_mul_lt e (2 * (Nat.card ι + 3))
  obtain ⟨U, u, oy⟩ := HasLim.exists_on y
  obtain ⟨A, P, m, flat, -, d, oA, p⟩ := S.exists_presents (fun _ : Unit => h) (u.union c) e
  obtain ⟨C, p, oC⟩ := p ()
  replace oC : On Rᶜ C := On.mono (oC _ (on_ultralimit (.of_forall r))) (by sites)
  obtain ⟨a, _, oa, rfl⟩ := exists_ultralimit_on oA
  have q : Presents η (f'.upow 𝒰 (ulim 𝒰 a)) (δ C) (ulim 𝒰 fun n => δ (y n)) := by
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
    · rw [δ.rk_eq oC, rk_ultralimit_eq (by simpa only [δ.rk_eq (r _)] using tendsto_rk_ultralimit 𝒰 y)]; exact p.2
  exact (q.exists_mem (flat.map f') (On.indep (on_ultralimit (.of_forall fun n => o (r n) (oy n))) (SitedFieldEmbedding.on _ oA) d) (fieldOver_map m) (fieldOver_const _)).imp
    fun _ h => ⟨h.1, h.2.trans_lt l⟩

theorem point {x : Point k k'} (e : x.comp f.toPoint = f'.toPoint) {Y : (FieldUltrapower 𝒰 k).Sub ι} (h : fieldOver F f Y) :
    fieldOver F f' (x.upow 𝒰 Y) := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
  simpa using S.spec (f' := f') (x.toPSpec _) Set.countable_empty (fun _ o => On.inl (x.on o)) (fun {_ _ X} _ => congr($e X)) (by simp) h

variable [IsRich E]

theorem exists_flat_terms [Finite α] {y : α → I → k.Sub ι} (h : ∀ b, fieldOver F f (ulim 𝒰 (y b))) (e : 0 < ε) :
    ∃ (R : Set Site) (a : I → E.Sub Unit), R.Countable ∧ (∀ b n, On R (y b n)) ∧ (∀ n, On Rᶜ (a n) ∧ rk (ulim 𝒰 a) ≤ rk (a n)) ∧
      Flat ε (ulim 𝒰 a) ∧ ∀ b, ∃ C, Presents ε (f.upow 𝒰 (ulim 𝒰 a)) C (ulim 𝒰 (y b)) := by
  obtain ⟨R, c, o⟩ := HasLim.exists_on fun p : α × I => y p.1 p.2
  obtain ⟨A, P, -, flat, -, d, oA, p⟩ := S.exists_presents h c e
  obtain ⟨a, rfl, r⟩ := exists_terms c (On.compl oA d)
  exact ⟨R, a, c, fun b n => o (b, n), r, flat, fun b => (p b).imp fun _ => And.left⟩

theorem eventually_samples {y : I → k.Sub ι} (h : fieldOver F f (ulim 𝒰 y)) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ z : Fin m → I in tuples 𝒰 m, Samples ε (ulim 𝒰 y) fun a => y (z a) := by
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 2 * (Nat.card ι + 2) * (δ + δ) = ε := ⟨ε / (4 * (Nat.card ι + 2)), by positivity, by field_simp; ring⟩
  obtain ⟨R, a, c, o, r, flat, p⟩ := S.exists_flat_terms (fun _ : Unit => h) d
  obtain ⟨C, p⟩ := p ()
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (pow_pos d 2) (sub_pos.2 flat.pos))).eventually_gt_atTop 9] with m l
  filter_upwards [flat.eventually (fun n => (r n).2) d l, eventually_forall (p.eventually flat.pos (lt_add_of_pos_right δ d))] with z s q
  have : NeZero m := ⟨fun e => by norm_num [e] at l⟩
  intro K _ σ X
  exact samples (s.emb f) q ((flat.map f).mono (by linarith)) (p.mono (by linarith)) c
    (fun _ => f.on (r _).1) (fun _ => o () _) (SitedFieldEmbedding.on _ (on_ultralimit (.of_forall fun n => (r n).1))) (on_ultralimit (.of_forall (o ()))) σ X

theorem tendsto_rk {J : Type*} {l : Filter J} {K : J → Lin} [∀ i, Tensor (K i)] {σ : ∀ i, SitedFieldEmbedding k (K i)} {C : ∀ i, (K i).Sub ι} {y : I → k.Sub ι} {u : I → ℝ} {c : ℝ}
    (h : fieldOver F f (ulim 𝒰 y)) (t : ∀ n, Tendsto (fun i => rk (C i ⊓ σ i (y n))) l (𝓝 (u n))) (t' : Tendsto u 𝒰 (𝓝 c)) :
    Tendsto (fun i => rk (udiag 𝒰 _ (C i) ⊓ (σ i).upow 𝒰 (ulim 𝒰 y))) l (𝓝 c) := Metric.tendsto_nhds.2 fun ε e => by
  have e4 : 0 < ε / 4 := by positivity
  obtain ⟨m, s, p⟩ := ((S.eventually_samples h e4).and (eventually_ne_atTop 0)).exists
  have : NeZero m := ⟨p⟩
  obtain ⟨z, s, near⟩ := (s.and (eventually_forall (Metric.tendsto_nhds.1 t' _ e4))).exists
  filter_upwards [eventually_all.2 fun a => Metric.tendsto_nhds.1 (t (z a)) _ e4] with i d
  have s := abs_le.1 (s (σ i) (C i))
  simp only [Real.dist_eq, abs_lt] at d near ⊢
  have := Finset.expect_le (f := fun a => rk (C i ⊓ σ i (y (z a)))) (a := c + ε / 2) Finset.univ_nonempty fun a _ => by linarith [d a, near a]
  have := Finset.le_expect (f := fun a => rk (C i ⊓ σ i (y (z a)))) (a := c - ε / 2) Finset.univ_nonempty fun a _ => by linarith [d a, near a]
  constructor <;> linarith

theorem swaps [IsRich k] (f : SitedFieldEmbedding E k) : (udiag 𝒰 k).range.Swaps (fieldOver F f) := fun g R c fix ι _ Y h ε e => by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
  have e5 : 0 < ε / 5 := by positivity
  obtain ⟨m, s, p⟩ := ((S.eventually_samples (f := f) (y := fun n => ((y n).left Unit).prod (perm g (y n)))
    (by rw [ultralimit_prod₂, ultralimit_left, ultralimit_perm]; exact Class.prod _ (Class.left _ h) (SubField.perm_mem _ g h)) e5).and (eventually_ne_atTop 0)).exists
  have : NeZero m := ⟨p⟩
  obtain ⟨z, s⟩ := s.exists
  obtain ⟨Θ, -, o, p, d⟩ := rich_top.exists_swap_family (X := fun a => y (z a)) (fun _ => auxiliaryOperator_top) g c fix e5
  refine ⟨_, SitedFieldEmbedding.range_self _ Θ, SitedFieldEmbedding.on _ o, p.hom _, ?_⟩
  have a := abs_le.1 (Samples.self s ⊤)
  have b := abs_le.1 (Samples.self s (packAlong ι Θ))
  replace d := Finset.expect_le Finset.univ_nonempty fun a _ => (d a).le
  simp only [dist_turn p (Emb.rk_eq ..), Finset.expect_sub_distrib, ← Finset.mul_expect] at d
  simp only [ultralimit_prod₂, ultralimit_left, ultralimit_perm, Lax.map_top, top_inf_eq, Hom.map_packAlong] at a b
  rw [dist_turn (p.hom _) (Emb.rk_eq ..)]
  linarith

variable {J : Type} (𝒱 : Ultrafilter J) {K : J → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] (f : ∀ i, SitedFieldEmbedding E (K i))

theorem exists_exchange : ∃ τ : PartialFieldEmb (fieldOver F (.ulim 𝒱 f)) (FieldUltraproduct 𝒱 fun i => FieldUltrapower 𝒰 (K i)),
    τ.range ≤ .uprod 𝒱 (fun i => fieldOver F (f i)) ∧
    (∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], τ (udiag 𝒰 _ (ulim 𝒱 X)) = ulim 𝒱 fun i => udiag 𝒰 _ (X i)) ∧
    ∀ {k : Lin} [Tensor k] [Complete k] {g : SitedFieldEmbedding E k} {σ : ∀ i, SitedFieldEmbedding k (K i)} {ι : Type} [Finite ι] {Y : (FieldUltrapower 𝒰 k).Sub ι},
      (∀ i, (σ i).comp g = f i) → fieldOver F g Y → τ ((SitedFieldEmbedding.ulim 𝒱 σ).upow 𝒰 Y) = ulim 𝒱 fun i => (σ i).upow 𝒰 Y := by
  have le : F.image ((SitedFieldEmbedding.ulim 𝒱 f).upow 𝒰) ≤ ((SitedFieldEmbedding.ulim 𝒱 f).upow 𝒰).range := (SubField.gc _).monotone_l le_top
  obtain ⟨τ, c, m⟩ := PartialFieldEmb.exists_sup ((udiag 𝒰 _).transfer (.uprod 𝒱 fun i => udiag 𝒰 (K i)))
    ((((SitedFieldEmbedding.ulim 𝒱 f).upow 𝒰).transfer (.ulim 𝒱 fun i => (f i).upow 𝒰)).restrict le) (by
      rintro ι _ _ _ ⟨Y, h, rfl⟩ ⟨C, -, rfl⟩
      obtain ⟨C, _, rfl⟩ := exists_ultralimit_eq C
      rw [restrict_apply, SitedFieldEmbedding.transfer_apply, SitedFieldEmbedding.transfer_apply, SitedFieldEmbedding.uprod_ultralimit, SitedFieldEmbedding.ultralimit_apply, inf_comm, ← ultralimit_inf]
      obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
      refine rk_ultralimit_eq (S.tendsto_rk (S.fieldOver_id.ge h) (fun n => tendsto_rk_ultralimit 𝒱 _) ?_)
      simpa [inf_comm] using tendsto_rk_ultralimit 𝒰 fun n => ulim 𝒱 fun i => C i ⊓ f i (y n))
  replace c {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X] : τ (udiag 𝒰 _ (ulim 𝒱 X)) = ulim 𝒱 fun i => udiag 𝒰 _ (X i) := by
    rw [c (SitedFieldEmbedding.range_self ..)]; simp
  replace m {ι : Type} [Finite ι] {Y : (FieldUltrapower 𝒰 E).Sub ι} (y : F Y) : τ ((SitedFieldEmbedding.ulim 𝒱 f).upow 𝒰 Y) = ulim 𝒱 fun i => (f i).upow 𝒰 Y :=
    by rw [m ⟨Y, y, rfl⟩, restrict_apply, SitedFieldEmbedding.transfer_apply, SitedFieldEmbedding.ultralimit_apply]
  refine ⟨τ, range_sup_le τ ?_ ?_, c, fun {k _ _ g σ ι _ Y} e y => ?_⟩
  · rintro ι _ _ ⟨C, -, rfl⟩
    obtain ⟨C, _, rfl⟩ := exists_ultralimit_eq C
    exact c C ▸ SubField.uprod_ultralimit (.of_forall fun _ => fieldOver_const _)
  · rintro ι _ _ ⟨Y, y, rfl⟩
    exact m y ▸ SubField.uprod_ultralimit (.of_forall fun _ => fieldOver_map y)
  refine (PartialFieldEmb.equalizer_apply.1 (fieldOver_le (G := (τ.equalizer (((SitedFieldEmbedding.ulim 𝒱 σ).upow 𝒰).transfer (.ulim 𝒱 fun i => (σ i).upow 𝒰))).preimage ((SitedFieldEmbedding.ulim 𝒱 σ).upow 𝒰))
    (fun _ _ X => ?_) (fun _ _ Y y => ?_) y)).2.trans (SitedFieldEmbedding.transfer_apply ..) <;>
    rw [SubField.preimage_apply, PartialFieldEmb.equalizer_apply, SitedFieldEmbedding.transfer_apply, and_iff_left (SitedFieldEmbedding.range_self ..)]
  · rw [ultrapower_diagonal]; exact ⟨fieldOver_const _, (c _).trans (by simp)⟩
  · rw [ultrapower_ultrapower_of_comp_eq (show (SitedFieldEmbedding.ulim 𝒱 σ).comp g = .ulim 𝒱 f by ext1; simp [← e])]
    exact ⟨fieldOver_map y, (m y).trans (by simp only [SitedFieldEmbedding.ultralimit_apply, ultrapower_ultrapower_of_comp_eq (e _)])⟩

end RankTwoForms.Hybrid.MultiSurfaceFunctions.IsFunctions
