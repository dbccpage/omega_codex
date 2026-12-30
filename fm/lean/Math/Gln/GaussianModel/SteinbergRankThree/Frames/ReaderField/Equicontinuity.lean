import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.RationalField
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Actions
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Twist
import Gln.GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

namespace Surface.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {H : HaarGroup} {P : Type} [MulAction H P] {ι : Type} [Finite ι] {S : Surface Ω H P} (v : S.Var)
  {α : Profile H} {A : Ω.Sub ι} {w ε : ℝ}

variable {v} in
theorem Gauge.IsBoundedOnFrames.acts_le (h : (v.jetGauge w α).IsBoundedOnFrames A (2 * ε)) (e : S.IsCell α) : v.acts α A A ≤ ε := by
  obtain ⟨R, -, c, o⟩ := On.exists_countable (on_univ A)
  obtain ⟨T, m, f, l, d⟩ := v.exists_fits_off c e.small w
  have o := On.compl o d
  have p := mul_pos T.unit_pos e.pos
  have := (div_le_iff₀ p).1 (h.2 T ⟨m, f, l⟩ o)
  rw [v.dist_jets_mark m f ⟨h.1, o⟩] at this
  exact le_of_mul_le_mul_left (by linarith) p

theorem acts_inner_self {g : H} (s : tsupport α ⊆ S.nhd) (s' : tsupport ((Scaling.inner g).app α) ⊆ S.nhd) (a : v.field A) :
    v.acts ((Scaling.inner g).app α) (v.act g A) (v.act g A) = v.acts α A A := by
  obtain ⟨R, -, c, o⟩ := On.exists_countable (on_univ A)
  obtain ⟨T, m, f, -, d⟩ := v.exists_fits_off c s 0
  have b : v.dom T A := ⟨a, On.compl o d⟩
  have m' := v.translate_mem m g
  have f' : S.Fits (T.translate g) ((Scaling.inner g).app α) := ⟨v.subset m', s', by simpa using f.wide⟩
  have k {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : v.dom T X) : v.dom (T.translate g) (v.act g X) := ⟨(Map.act v g).field x.1, Jets.on_emb _ x.1 x.2⟩
  have n := v.const_le (v.const.pow (κ := ι) (v.const_space m))
  rw [v.acts_eq m f b b.2, v.acts_eq m' f' (k b) (k b).2, ← v.emb_jets m f (v.act g).toPartialRankEmbedding _ m' f'
    (fun ψ => (v.act_K g m ψ).trans (by rw [T.K_smul, T.translate_K]; congr 1; ext; simp)) (Map.act v g).const k b,
    ← (v.act g).exc_apply_apply (Class.inf _ a n) (v.field_jets m f b), PHom.map_inf _ a n]
  exact congrArg₂ _ congr(exc (_ ⊓ $((v.act_const g (v.const.pow (v.const_space m))).symm)) _) (congrArg (T.unit * ·) (by simp))

def stillField {I : Type*} {F : SubField Ω} {l : Filter I} (τ : I → PartialFieldEmb F Ω) {α : I → Profile H} (e : ∀ᶠ i in l, S.IsCell (α i))
    (m : ∀ {ι : Type} [Finite ι] (i) {X : Ω.Sub ι}, F X → v.field (τ i X)) : SubField Ω where
  Mem A := F A ∧ ∀ ε > 0, ∀ᶠ i in l, v.acts (α i) (τ i A) (τ i A) ≤ ε
  top := ⟨F.top, fun ε p => e.mono fun i e => by simpa [v.acts_const_left e v.field.top v.const.top] using p.le⟩
  inf {_ _ X Y} x y := ⟨F.inf x.1 y.1, fun ε p => by
    filter_upwards [e, x.2 _ (half_pos p), y.2 _ (half_pos p)] with i e a b
    rw [PHom.map_inf _ x.1 y.1]
    linarith [v.acts_sup_add_inf e (m i x.1) (m i y.1) (τ i X) (τ i Y), v.acts_nonneg (α i) (τ i X ⊔ τ i Y) (τ i X ⊔ τ i Y)]⟩
  map x := ⟨F.map x.1, fun ε p => by
    filter_upwards [e, x.2 ε p] with i e a
    have k := m i x.1
    rw [PHom.map_map _ _ x.1, ← v.acts_comap e (v.field.map k)]
    exact (v.acts_mono e (v.field.comap (v.field.map k)) k le_rfl ((Lin.Sub.gc _).le_u_l _)).trans a⟩
  comap x := ⟨F.comap x.1, fun ε p => by
    filter_upwards [e, x.2 ε p] with i e a
    have k := m i x.1
    rw [PHom.map_comap _ _ x.1, v.acts_comap e k]
    exact (v.acts_mono e k k ((Lin.Sub.gc _).l_u_le _) le_rfl).trans a⟩
  perm_mem g _ x := ⟨F.perm_mem g x.1, fun ε p => by
    filter_upwards [e, x.2 ε p] with i e a
    rwa [(τ i).map_perm g x.1, v.acts_perm e (m i x.1)]⟩
  closed ι _ := isClosed_of_closure_subset fun A h => by
    have a : F A := closure_minimal (fun _ x => x.1) (F.closed ι) h
    refine ⟨a, fun ε p => ?_⟩
    obtain ⟨B, b, d⟩ := Metric.mem_closure_iff.1 h (ε / 3) (by positivity)
    filter_upwards [e, b.2 (ε / 3) (by positivity)] with i e k
    linarith [le_of_abs_le (v.abs_acts_sub_le e (m i a) (m i b.1) (τ i A) (τ i B)), (τ i).dist_eq a b.1]

end Surface.Var

namespace GenericPointFieldData
open RankTwoForms Coordinates

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀) {ι : Type} [Finite ι] {ε : ℝ}

theorem exists_compact_mod_Gt : ∃ C : Set Addrˣ, IsCompact C ∧ ∀ h, ∃ g : Gt, g.1 * h ∈ C := by
  obtain ⟨C, _, c, -, k⟩ := cocompact_units
  obtain ⟨B, b, l⟩ := Away.exists_compact_units Datum.lam
  refine ⟨_, c.mul (b.image continuous_central), fun h => ?_⟩
  obtain ⟨z, e⟩ := Forms.exists_central (modulus_pos h)
  obtain ⟨δ, m, -⟩ := k (central z * h) 1 (by simpa using e)
  obtain ⟨a, n⟩ := l z⁻¹
  have comm (z h) : h * central z = central z * h := Units.ext (Algebra.commutes ..).symm
  refine ⟨toGt (δ * Units.map (algebraMap E D).toMonoidHom a), _, m, _, ⟨_, n, rfl⟩, ?_⟩
  change _ * _ = unitAddr _ * h
  rw [mul_assoc, mul_assoc, comm _ h, ← mul_assoc (central z), ← map_mul, mul_inv_cancel_left, map_mul, mul_assoc]
  congr 2; ext1; simp

theorem eventually_dist_gen (q g) (p : 0 < ε) : ∀ᶠ h in 𝓝 g, ∀ s, dist (R.gen (q, s, h)) (R.gen (q, s, g)) ≤ ε := by
  filter_upwards [Metric.equicontinuousAt_iff_right.1
    ((q.1.map j).equicontinuous_scales continuous_id (continuous_const (y := 0)) (continuous_const (y := 0)) g) ε p] with h k s
  refine (R.hasValue _).dist_le (R.hasValue _) (.of_forall fun x => ?_)
  obtain ⟨u, z, rfl⟩ := Lam.exists_smul_point x
  rw [dist_comm]
  simpa [Reader.atPoint_smul_point, reader] using (k (s, u.1⁻¹, z)).le

theorem thin_acts_gen (q) {C : Set Addrˣ} (c : IsCompact C) (p : 0 < ε) :
    ∀ᶠ β : Profile 𝔾 in Maass.thin 𝔾, ∀ g ∈ C, ∀ s, R.v.acts (Real.exp s • β) (R.gen (q, s, g)) (R.gen (q, s, g)) ≤ ε := by
  refine (Eventually.curry (p := fun x : Profile 𝔾 × Addrˣ => ∀ s, R.v.acts (Real.exp s • x.1) (R.gen (q, s, x.2)) (R.gen (q, s, x.2)) ≤ ε)
    (c.mem_prod_nhdsSet_of_forall fun g _ => ?_)).mono fun _ h => h.self_of_nhdsSet
  obtain ⟨_, t⟩ := Presents.tame R.presents R.under (q.1.map j) (isCompact_singleton (x := g))
  have r : 0 < ε / 3 := by positivity
  filter_upwards [(R.S.thin_isCell.and ((t g rfl).jets (mul_pos two_pos r))).prod_mk (R.eventually_dist_gen q g r)] with ⟨β, h⟩ ⟨⟨e, a⟩, d⟩ s
  have x := Real.exp_pos s
  have e : R.S.IsCell (Real.exp s • β) := ⟨(closure_mono fun u => by simp [x.le]).trans e.small, Divisor.area_pos.1 (by simpa [x.le, x] using e.pos)⟩
  have a : R.v.acts _ (R.gen (q, s, g)) (R.gen (q, s, g)) ≤ _ := (a s).acts_le e
  linarith [d s, le_of_abs_le (R.v.abs_acts_sub_le e (R.hasValue (q, s, h)).field (R.hasValue (q, s, g)).field (R.gen (q, s, h)) (R.gen (q, s, g)))]

theorem still_gen (q) (p : 0 < ε) : ∃ θ > 0, ∀ g, ∃ V ∈ 𝓝 (1 : 𝔾), ∀ α : Profile 𝔾, tsupport α ⊆ V → α ≠ 0 → ∀ s, α.peak ≤ θ * Real.exp s →
    R.v.acts α (R.gen (q, s, g)) (R.gen (q, s, g)) ≤ ε := by
  obtain ⟨C, c, k⟩ := exists_compact_mod_Gt
  obtain ⟨V, n, θ, t, h⟩ := eventually_thin.1 (R.thin_acts_gen q c p)
  refine ⟨θ, t, fun g => ?_⟩
  obtain ⟨u, m⟩ := k g
  let τ : Scaling 𝔾 := .inner u
  refine ⟨R.S.nhd ∩ τ.aut '' (R.S.nhd ∩ V), inter_mem R.S.nhd_mem (map_one τ.aut ▸ τ.aut.toHomeomorph.isOpenMap.image_mem_nhds (inter_mem R.S.nhd_mem n)),
    τ.app_bijective.2.forall.2 fun α i z s l => ?_⟩
  obtain ⟨i, o⟩ := Set.subset_inter_iff.1 i
  rw [τ.tsupport_app, Set.image_subset_image_iff τ.aut.injective, Set.subset_inter_iff] at o
  have e : R.v.act u (R.gen (q, s, u.1 * g)) = R.gen (q, s, g) := by
    rw [gen, Presents.act_value R.presents R.under, reader, Reader.translate_scale, ← Reader.translate_mul, inv_mul_cancel_left]; rfl
  have x := Real.exp_pos s
  have y : Real.exp s • (Real.exp s)⁻¹ • α = α := by ext; simp [x.le]
  rw [← e, R.v.acts_inner_self o.1 i (R.hasValue _).field, ← y]
  refine h _ (fun k => z (by rw [← y, k]; ext; rw [Scaling.app_apply]; simp [x.le])) (fun a k => o.2 (subset_tsupport _ (by simpa [x.le] using k))) (fun a => ?_) _ m s
  simpa [x.le, inv_mul_le_iff₀' x] using (α.le_peak a).trans (by simpa [τ] using l : _ ≤ θ * Real.exp s)

variable [IsRich M]

theorem still {A : R.Ω.Sub ι} (a : R.field A) : ∀ ε > 0, ∃ θ > 0, ∀ φ : W.pairs, ∃ V ∈ 𝓝 (1 : 𝔾), ∀ α : Profile 𝔾, tsupport α ⊆ V →
    α.peak ≤ θ * Z.exp φ.1.1 → R.v.acts α (R.act φ A) (R.act φ A) ≤ ε := by
  let l : Filter (W.pairs × Profile 𝔾) := (𝓝[>] 0).bind fun θ => ⨆ φ,
    .map (φ, ·) (.comap (fun α : Profile 𝔾 => tsupport α) (𝓝 1).smallSets ⊓ 𝓟 {α | α ≠ 0 ∧ α.peak ≤ θ * Z.exp φ.1.1})
  have ev {p : _ → Prop} : (∀ᶠ x in l, p x) ↔ ∀ᶠ θ in 𝓝[>] 0, ∀ φ : W.pairs, ∃ V ∈ 𝓝 (1 : 𝔾), ∀ α : Profile 𝔾, tsupport α ⊆ V → α ≠ 0 →
      α.peak ≤ θ * Z.exp φ.1.1 → p (φ, α) := by
    simp only [l, eventually_bind, eventually_iSup, eventually_map, eventually_inf_principal, ((hasBasis_smallSets _).comap _).eventually_iff,
      Set.mem_ofPred_eq, and_imp]; rfl
  have e : ∀ᶠ x in l, R.S.IsCell x.2 := ev.2 (.of_forall fun _ _ => ⟨_, R.S.nhd_mem, fun _ s z _ => ⟨s, z⟩⟩)
  have c {ι : Type} [Finite ι] (X : M.Sub ι) : R.v.const (R.emb X) := R.under.const ⟨_, trivial, rfl⟩
  have le : R.field ≤ R.v.field := SubField.adjoin_le.2 ⟨fun _ _ _ ⟨X, _, k⟩ => k ▸ R.v.const_le (c X), fun a => (R.hasValue a).field⟩
  suffices h : R.field ≤ R.v.stillField (fun x => R.act x.1) e fun _ _ x => le (R.act.mem _ x) by
    intro ε p
    obtain ⟨θ, h, t⟩ := ((ev.1 ((h a).2 ε p)).and self_mem_nhdsWithin).exists
    refine ⟨θ, t, fun φ => (h φ).imp fun V h => ⟨h.1, fun α s k => ?_⟩⟩
    obtain rfl | z := eq_or_ne α 0
    · simpa [Surface.Var.acts] using p.le
    · exact h.2 α s z k
  refine SubField.adjoin_le.2 ⟨fun _ _ _ x => ⟨SubField.le_adjoin _ _ x, fun ε p => e.mono fun i e => ?_⟩,
    fun ⟨q, s, g⟩ => ⟨SubField.adjoin_self _ R.gen _, fun ε p => ev.2 ?_⟩⟩
  · obtain ⟨X, -, rfl⟩ := x
    have k : R.v.const (R.act i.1 (R.emb X)) := R.act_emb i.1 X ▸ c _
    exact (R.v.acts_const_left e (R.v.const_le k) k).trans_le (by simpa using p.le)
  obtain ⟨θ, t, h⟩ := R.still_gen q p
  filter_upwards [Ioc_mem_nhdsGT (mul_pos t (Real.exp_pos s))] with η b φ
  refine (h (φ.1.2⁻¹ * g)).imp fun V h => ⟨h.1, fun α i z k => ?_⟩
  rw [act_gen]
  refine h.2 α i z (s + Z.pos φ.1.1) (k.trans ?_)
  rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right b.2 (Real.exp_pos _).le

end GenericPointFieldData
end SteinbergRankThree
