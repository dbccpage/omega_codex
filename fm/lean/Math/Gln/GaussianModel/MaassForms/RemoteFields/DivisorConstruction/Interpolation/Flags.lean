import Gln.GaussianModel.MaassForms.RemoteFields.DivisorConstruction.Defs
import Gln.GaussianModel.Foundations.Existence.Flags.MeasurableFamilies
import Gln.GaussianModel.Foundations.Flag.Main
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace Maass.Remote.DivisorConstruction.Interpolate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Filter Topology Set
variable {L L' K : Lin} {α β : Type}

structure Shape (α : Type) where
  S : α → Set Site
  s : α → ℝ
  R : Equiv.Perm Site → α → α → Prop
  countable (a) : (S a).Countable

def Shape.ExtendedInclusionRel (P : Shape α) (g : Equiv.Perm Site) (a a' : α) : Prop := P.R g a a' ∨ a = a' ∧ ∀ x ∈ P.S a, g x = x

structure Shape.Has [Sited L] (P : Shape α) (Y : α → L.Sub Unit) : Prop where
  «on» (a) : On (P.S a) (Y a)
  rk_eq (a) : rk (Y a) = P.s a
  le {g a a'} : P.R g a a' → perm g (Y a) ≤ Y a'

theorem Shape.Has.le' [Sited L] {P : Shape α} {Y : α → L.Sub Unit} (h : P.Has Y) {g a a'} (r : P.ExtendedInclusionRel g a a') : perm g (Y a) ≤ Y a' :=
  r.elim h.le fun r => r.1 ▸ (On.fixed (h.on a) r.2).le

structure Flags [Sited L] (P : Shape α) (F : Class L) (w : α → RankOneConstantFlag L) : Prop where
  mem (a t) : F (w a t)
  «on» (a t) : On (P.S a) (w a t)
  flagLawSupportedInUnitInterval (a) : (w a).LawSupportedIn (Icc 0 1)
  le {g a a'} : P.R g a a' → ∀ t, perm g (w a t) ≤ w a' t
  mean (a) : (w a).mean = P.s a

variable {P : Shape α}

theorem Flags.copy [Countable α] [Countable β] [World L] [World L'] (φ : GaussianFoundations.Ext L L') [φ.copies.NeBot] {F : Class L} (cl : F.Closed) {w}
    (h : Flags P (φ.above F) w) (Z : β → L.Sub Unit) : ∃ u, Flags P F u ∧ ∀ a b, (u a).meanOn (Z b) = (w a).meanOn (φ (Z b)) := by
  obtain ⟨c, z, k⟩ := ((eventually_countable_forall.2 fun b => (φ.eventually_dom (φ (Z b))).and (φ.eventually_fix (Z b))).and
    (eventually_countable_forall.2 fun a => eventually_countable_forall.2 fun q : ℚ => (φ.eventually_dom (w a q)).and (h.mem a q))).exists
  have all a : ∀ t, c.dom (w a t) ∧ F (c (w a t)) := (w a).in_of_dense (P := fun X => c.dom X ∧ F (c X))
    (ContinuousOn.preimage_isClosed_of_isClosed (LipschitzOnWith.mk_one fun X x Y y => (c.emb.dist_eq x y).le).continuousOn (c.closed Unit) (cl Unit))
    (Rat.denseRange_cast.mono (range_subset_iff.2 (k a)))
  choose d m using all
  have mono {X Y : L'.Sub Unit} (x : c.dom X) (y : c.dom Y) (l : X ≤ Y) : c X ≤ c Y := by rw [← inf_eq_left, ← c.emb.map_inf x y, inf_eq_left.2 l]
  have flag a : ∃ u : RankOneConstantFlag L, ∀ t, u t = c (w a t) := ⟨⟨fun t => c (w a t), fun s t l => mono (d ..) (d ..) ((w a).antitone l), (w a).law, inferInstance,
    by simp, fun t => by rw [c.emb.rk_eq (d a t), law_Ici], (w a).memLp⟩, fun _ => rfl⟩
  choose u hu using flag
  have pair a {X} (x : c.dom X) : (u a).meanOn (c X) = (w a).meanOn X := by
    simp only [meanOn, hu, ← c.emb.map_inf (d a _) x, c.emb.rk_eq x, c.emb.rk_eq (c.dom.inf (d a _) x)]
  refine ⟨u, ⟨by simpa only [hu], fun a t => ?_, fun a => ?_, fun {g a a'} r t => ?_, fun a => by simpa [h.mean] using pair a c.dom.top⟩,
    fun a b => by rw [← pair a (z b).1, (z b).2]⟩
  · obtain ⟨T, l, n, e⟩ := h.on a t
    exact hu a t ▸ ⟨T, l, n, fun g f => (c.map_perm g (d a t)).symm.trans (congrArg (c ·) (e g f))⟩
  · have := lawSupportedIn_Icc_iff.1 (h.flagLawSupportedInUnitInterval a)
    exact lawSupportedIn_Icc_iff.2 ⟨by simp [hu, this.1], fun t l => by simp [hu, this.2 t l]⟩
  · rw [hu, hu, ← c.map_perm _ (d a t)]
    exact mono (c.dom_perm g (d a t)) (d a' t) (h.le r t)

theorem Flags.down [Tensor L] [Complete L] {F : SubField L} {w} (h : Flags P F.toClass w) :
    ∃ u : α → RankOneConstantFlag F.lin, Flags P ⊤ u ∧ ∀ a, img F.incl.toEmb (u a) = w a := by
  choose u e using fun a => Shadow.exists_img F.incl.toEmb fun t => F.exists_incl (h.mem a t)
  obtain rfl := funext e
  exact ⟨u, ⟨fun _ _ => trivial, fun a t => F.incl.on_iff.1 (h.on a t), fun a => by simpa only [LawSupportedIn, (Map.isEmb_ofEmb _).law] using h.flagLawSupportedInUnitInterval a,
    fun r t => F.incl.le_iff.1 ((F.incl.map_perm ..).trans_le (h.le r t)), fun a => ((Map.isEmb_ofEmb _).mean _).symm.trans (h.mean a)⟩, e⟩

theorem meanOn_le_add [Ranked L] (y z : RankOneConstantFlag L) (Z) : y.meanOn Z ≤ z.meanOn Z + dist y z :=
  (integrates_meanOn y Z).le ((integrates_meanOn z Z).add (integrates_dist y z)) fun t => by
    linarith [rk_le_rk_add_excess (y t ⊓ Z) (z t ⊓ Z), excess_inf_right_le (y t) (z t) Z, excess_le_dist₂ (y t) (z t)]

theorem continuous_meanOn [Ranked L] (Z) : Continuous fun y : RankOneConstantFlag L => y.meanOn Z := (LipschitzWith.of_le_add fun y z => meanOn_le_add y z Z).continuous

section
variable [Tensor K] [Complete K] [Tensor L] [Complete L] (𝒰 : Ultrafilter ℕ) {y : ℕ → RankOneConstantFlag K} (h : ∀ n, (y n).LawSupportedIn (Icc 0 1))

variable (K) in
def flagLim : Lim ((FieldUltrapower 𝒰 K).Sub Unit) 𝒰 fun _ : ℕ => K.Sub Unit where
  Rel X a := ulim 𝒰 X = a
  top := ultralimit_top₂
  inf h k := by rw [ultralimit_inf, h, k]
  tendsto h := h ▸ tendsto_rk_ultralimit ..

omit [Complete K] in
include h in
theorem unifSq : UnifSq 𝒰 y := fun _ p => ⟨1, .of_forall fun n =>
  (MeasureTheory.integral_eq_zero_of_ae ((h n).mono fun x m => max_eq_right (sub_nonpos.2 (pow_le_one₀ m.1 m.2)))).trans_le p.le⟩

def ultralimitFlag : RankOneConstantFlag (FieldUltrapower 𝒰 K) := reg (fun t => ulim 𝒰 (y · t)) ((flagLim K 𝒰).tame (fun _ => rfl) (unifSq 𝒰 h))

omit [Complete L] in
theorem tendsto_meanOn (e : SitedFieldEmbedding K L) (Z : L.Sub Unit) :
    Tendsto (fun n => (img e.toEmb (y n)).meanOn Z) 𝒰 (𝓝 ((img (e.upow 𝒰).toEmb (ultralimitFlag 𝒰 h)).meanOn (udiag 𝒰 L Z))) := by
  simp only [← pair_ind]
  refine Lim.Tends.pair (Λ := flagLim L 𝒰) ⟨fun t => e.upow 𝒰 (ulim 𝒰 (y · t)), fun t => (SitedFieldEmbedding.uprod_ultralimit (fun _ => e) (y · t)).symm, fun s t l => ?_⟩
    ⟨ind (udiag 𝒰 L Z), fun t => ?_, fun _ _ l => ⟨GaussianFoundations.Flag.antitone _ l.le, GaussianFoundations.Flag.antitone _ l.le⟩⟩ (unifSq 𝒰 fun n => (h n).map _)
    (unifSq 𝒰 fun _ => Shadow.lawSupportedIn_ind Z)
  · exact (near_reg _ l).imp (e.upow 𝒰).mono (e.upow 𝒰).mono
  · exact (ulim_const_eq_ultrapowerDiagonal _).trans congr($(map_ind (.ofEmb (udiag 𝒰 L).toEmb) Z) t)

theorem lawSupportedIn_ultralimitFlag : (ultralimitFlag 𝒰 h).LawSupportedIn (Icc 0 1) := by
  have k n := lawSupportedIn_Icc_iff.1 (h n)
  refine lawSupportedIn_Icc_iff.2 ⟨top_unique (le_trans (by simp [k]) (le_reg _ 0)), fun t l => ?_⟩
  obtain ⟨s, l, l'⟩ := exists_between l
  exact bot_unique ((reg_le _ l').trans (by simp [fun n => (k n).2 s l]))

theorem Flags.limit {w : ℕ → α → RankOneConstantFlag K} (h : ∀ n, Flags P ⊤ (w n)) : Flags P ⊤ fun a => ultralimitFlag 𝒰 fun n => (h n).flagLawSupportedInUnitInterval a where
  mem _ _ := trivial
  «on» a := (near_reg _).isIn (On.closed _ Unit) fun t => on_ultralimit (.of_forall fun n => (h n).on a t)
  flagLawSupportedInUnitInterval _ := lawSupportedIn_ultralimitFlag ..
  le {g _ _} r t := le_of_tendsto_of_tendsto' (((perm g).continuous.tendsto _).comp (tendsto_reg _ t)) (tendsto_reg _ t) fun s =>
    (ultralimit_perm _ g).ge.trans (ultralimit_mono₄ (.of_forall fun n => (h n).le r s))
  mean a := tendsto_nhds_unique (((flagLim K 𝒰).tends_reg (fun _ => rfl) _).mean (unifSq 𝒰 fun n => (h n).flagLawSupportedInUnitInterval a)) (by simp [fun n => (h n).mean])

include h in
theorem exists_tendsto_flag (c : CauchySeq y) : ∃ u : RankOneConstantFlag K, u.LawSupportedIn (Icc 0 1) ∧ Tendsto y atTop (𝓝 u) := by
  let 𝒰 := hyperfilter ℕ
  have lim : Tendsto (fun m => img (udiag 𝒰 K).toEmb (y m)) atTop (𝓝 (ultralimitFlag 𝒰 h)) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
    obtain ⟨N, near⟩ := Metric.cauchySeq_iff.1 c ε p
    refine (eventually_ge_atTop N).mono fun m l => le_of_tendsto (Lim.Tends.dist (y := fun _ => y m) ⟨img (udiag 𝒰 K).toEmb (y m), fun _ => ulim_const_eq_ultrapowerDiagonal _,
      fun _ _ l => ⟨GaussianFoundations.Flag.antitone _ l.le, GaussianFoundations.Flag.antitone _ l.le⟩⟩ ((flagLim K 𝒰).tends_reg (fun _ => rfl) _) (unifSq 𝒰 fun _ => h m) (unifSq 𝒰 h)) ?_
    exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop N).mono fun n k => (near m l n k).le)
  obtain ⟨u, e⟩ := Shadow.exists_img (C := ultralimitFlag 𝒰 h) (udiag 𝒰 K).toEmb
    ((Existence.Flags.isClosed_in ((udiag 𝒰 K).isometry (ι := Unit)).isClosedEmbedding.isClosed_range).mem_of_tendsto lim (.of_forall fun _ _ => ⟨_, rfl⟩))
  exact ⟨u, by simpa only [← e, LawSupportedIn, (Map.isEmb_ofEmb _).law] using lawSupportedIn_ultralimitFlag 𝒰 h,
    by simpa only [Metric.tendsto_nhds, ← e, (Map.isEmb_ofEmb _).dist] using lim⟩

theorem exists_flags_of_near {F : Class K} (cl : F.Closed) {w : ℕ → α → RankOneConstantFlag K} {δ : ℕ → ℝ} (small : Tendsto δ atTop (𝓝 0)) (mem : ∀ n a t, F (w n a t))
    (scores : ∀ n a, (w n a).LawSupportedIn (Icc 0 1)) (low : ∀ n a, P.s a - δ n ≤ (w n a).mean)
    (up : ∀ m n {g a a'}, P.ExtendedInclusionRel g a a' → ∃ x, img (perm g) (w m a) ≤ x ∧ w n a' ≤ x ∧ x.mean ≤ P.s a' + δ m + δ n) :
    ∃ u, Flags P F u ∧ ∀ a, Tendsto (w · a) atTop (𝓝 (u a)) := by
  have near m n {g a a'} (r : P.ExtendedInclusionRel g a a') : dist (img (perm g) (w m a)) (w n a') + (w m a).mean ≤ P.s a' + (2 * δ m + 3 * δ n) := by
    obtain ⟨x, l, l', k⟩ := up m n r
    linarith [dist_triangle_right (img (perm g) (w m a)) (w n a') x, Flag.dist_of_le l, Flag.dist_of_le l', low n a', (Map.isEmb_ofEmb (perm g)).mean (w m a)]
  have self m n a : dist (w m a) (w n a) + (w m a).mean ≤ P.s a + (2 * δ m + 3 * δ n) :=
    (GaussianFoundations.Flag.ext fun _ => perm_one _ : img (perm 1) (w m a) = w m a) ▸ (Map.isEmb_ofEmb (perm 1)).mean (w m a) ▸ near m n (.inr ⟨rfl, fun _ _ => rfl⟩)
  have cauchy a : CauchySeq (w · a) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    exact squeeze_zero (g := fun n => 3 * (δ n.1 + δ n.2)) (fun _ => dist_nonneg) (fun n => by linarith [self n.1 n.2 a, low n.1 a])
      (by simpa using ((small.comp tendsto_fst).add (small.comp tendsto_snd)).const_mul 3)
  choose u s lim using fun a => exists_tendsto_flag (scores · a) (cauchy a)
  have mean a : Tendsto (fun n => (w n a).mean) atTop (𝓝 (u a).mean) := by simpa using! ((continuous_meanOn ⊤).tendsto _).comp (lim a)
  have high a : P.s a ≤ (u a).mean := by simpa using le_of_tendsto_of_tendsto' (small.const_sub _) (mean a) (low · a)
  have key {g a a'} (r : P.ExtendedInclusionRel g a a') : dist (img (perm g) (u a)) (u a') + (u a).mean ≤ P.s a' := by
    simpa using le_of_tendsto_of_tendsto' (((((Isometry.of_dist_eq (Map.isEmb_ofEmb (perm g)).dist).continuous.tendsto _).comp (lim a)).dist (lim a')).add
      (mean a)) (((small.const_mul 2).add (small.const_mul 3)).const_add _) fun n => near n n r
  have le {g a a'} (r : P.ExtendedInclusionRel g a a') : img (perm g) (u a) ≤ u a' := inf_eq_left.1 (dist_le_zero.1 (by
    linarith [Flag.dist_of_le (inf_le_left (a := img (perm g) (u a)) (b := u a')), dist_eq_inf (img (perm g) (u a)) (u a'), key r, high a',
      (Map.isEmb_ofEmb (perm g)).mean (u a)]))
  exact ⟨u, ⟨fun a => (Existence.Flags.isClosed_in (cl Unit)).mem_of_tendsto (lim a) (.of_forall (mem · a)),
    fun a t => ⟨_, le_rfl, P.countable a, fun g f => eq_of_le_of_rk_le (le (.inr ⟨rfl, f⟩) t) (by simp)⟩, s, fun r => le (.inl r),
    fun a => ((le_add_of_nonneg_left dist_nonneg).trans (key (g := 1) (.inr ⟨rfl, fun _ _ => rfl⟩))).antisymm (high a)⟩, lim⟩

end
end Maass.Remote.DivisorConstruction.Interpolate
