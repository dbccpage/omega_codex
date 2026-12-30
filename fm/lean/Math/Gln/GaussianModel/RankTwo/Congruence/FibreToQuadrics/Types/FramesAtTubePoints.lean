import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.HypothesesAlongPath
import Gln.GaussianModel.RankTwo.MainComponent.Frames.FarSurface

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Leaf Leaf.Column RankTwoForms.Congruence.Count Lin.Sub
open RankTwoForms.Lattices (G Form)
open RankTwoForms.Integers (Model)
open RankTwoForms.Congruence.Rows (tubes)

section
variable {τ : Scale} {E K : Lin} [Tensor E] [Tensor K] [ValuedField K] {𝒜 : Leaf.Line τ E} {𝓛 : Leaf 𝒜}

theorem isScalingEmbedding₂_id : IsScalingEmbedding (SitedFieldEmbedding.id K) 1 := .id

@[simp] theorem mod_id (h : IsScalingEmbedding (SitedFieldEmbedding.id K) 1) (M : K.Mod Unit) : h.mod M = M := by
  obtain ⟨_, -, ⟨b⟩⟩ := exists_basis M
  simpa [b.image] using h.mod_relImage b.rel

theorem le_share_of_typed {T : Setting K 𝓛} {X r n o η M} (x : T.Sized X r n) (h : T.Typed X r o η M) :
    r - η * r ≤ tubes T.𝒰 (T.S.point T.ρ) fun z => exc (span M) (T.V.tube X z) := by
  obtain ⟨_, m, m0, -, -, k, le⟩ := h.order
  have b : Bdd fun z => len (ball k) (M ⊔ ball (k + 1) ⊔ sub (T.V.tube X z)) := .of_le (fun _ => len_nonneg ..) fun _ => (Rows.len_sup_sub_mem (by within) _).2
  have key z : (sampledSystem₂ ⊤ (T.V.tube X)).rank z ≤ exc (span M) (T.V.tube X z) + len (ball k) (M ⊔ ball (k + 1) ⊔ sub (T.V.tube X z)) := by
    have := len_mono_right (ball k) (show M ⊔ ball (k + 1) ⊔ sub (T.V.tube X z) ≤ twist k (sub (span M ⊔ T.V.tube X z) ⊔ ball 1) by
      nth_grw 1 [le_sub_span M]; simp [sup_right_comm, add_comm])
    have e := mul_excMod (θ := 1) ⊤ (span M ⊔ T.V.tube X z)
    rw [len_twist_right k (ball k) (sub (span M ⊔ T.V.tube X z) ⊔ ball 1)] at this
    rw [excMod_swap _ ⊤, excMod_of_le le_top] at e
    simp [exc] at this e ⊢; linarith
  have := (tubes T.𝒰 (T.S.point T.ρ)).mono key
  rw [Weight.map_add, (hasRank_tube x).mean_eq, Weight.IsMean.mass_eq] at this
  change _ * tubes T.𝒰 (T.S.point T.ρ) (fun z => len (ball k) (M ⊔ ball (k + 1) ⊔ sub (T.V.tube X z))) ≤ _ at le
  nlinarith [(tubes T.𝒰 (T.S.point T.ρ)).nonneg (fun _ => len_nonneg ..) b]

def pointInto (x : Galois.Point E K) (F : SubField K) (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : E.Sub ι), F (x X)) : Galois.Point E F.lin :=
  (F.toLin.toPPoint.comp (x.toPPoint ⊤) fun _ _ X _ => m X).after (.id E) fun _ _ _ => trivial

theorem range_onMap {E E' : Lin} (σ : Hom E E') {ι : Type} [Finite ι] (g : E.Map Unit ι) : (σ.onMap g).range = σ g.range := by
  simp only [Lin.Map.range, Lin.Map.image, relImage_top, ← Hom.map_graph, σ.map_map]

theorem exists_range_eq [IsRich E] [Complete E] {ι : Type} [Finite ι] {Z : E.Sub ι} (h : rk Z ≤ 1) : ∃ g : E.Map Unit ι, g.range = Z := by
  have rich : (⊤ : SubField E).Rich := IsRich.out
  obtain ⟨C, -, -, -, r⟩ := rich.exists_between (N' := ⊥) (N := (⊤ : E.Sub Unit)) (t := 1 - rk Z) trivial trivial bot_le (by simpa) (by simp)
  exact (rich.exists_map (E := C) (F := Z) trivial trivial (by simp [r])).imp fun _ h => h.2.2

end

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {Φ : Far W} (old : SitedFieldEmbedding L Φ.K) {j : SitedFieldEmbedding S.const.lin Φ.K} (generic : (Φ.sample R j).IsGeneric Φ.gauss) (𝓕 : Heights.Complete.Frames Φ.surface)

abbrev Huge.of : Huge L S := { K := Φ.K, old, f := j, Q := Φ.sample R j, surface := Φ.surface, frames := 𝓕, generic }

namespace Pairs
variable {𝓜 : Model S Y Φ} {f : Form} {c : ℝ} {𝒦 : Kinds fun Λ => -c * f.f Λ} {y : ℕ → Heights.Complete.Frame Φ.K Φ.Pt × Φ.K.Mod Unit} (𝒵 : Pairs 𝓜 𝒦 y c)

abbrev frameSubsystems : BoundedBasesWithSubsystem (.of old generic 𝓕) 𝒦 y (1 - 3 * c ^ 2) where
  K := Φ.K
  emb := .id _
  scales := isScalingEmbedding₂_id
  basis := 𝒵.basis
  Z := 𝒵.lift
  range := 𝒵.range
  within := by simpa only [mod_id] using 𝒵.within
  values := by simp only [mod_id]; exact 𝒵.values
  near := by simpa only [mod_id] using 𝒵.near
  rk_le := 𝒵.rk_le.mono fun k h => by rwa [← ValuedField.red.rk_eq, 𝒵.red_lift, Emb.rk_eq]

variable {old generic 𝓕} {P : Arithmetic.Path W} {B : P.Chosen R (Canonical R)} (𝒜 : Along (.of old generic 𝓕) 𝒦 y B) (𝒱 : Visit 𝓜 P.toFar fun i => .real (𝒜.s i) * .exp (0, 𝒜.t) / .exp P.ξ)
  {M : ∀ i, Bool → (𝒱.K i).Mod Unit} {n₁ n₂ δ C : ℝ}

abbrev carried (eq : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), old X = Φ.limit.lim fun _ => X) (c0 : 0 < c) (unit : 𝒜.unit * (1 - 2 * c ^ 2) ≤ 1)
    (comm : ∀ i, M i true ≋ lat (𝒵.sub 𝒱 𝒜.k i true)) (lies : ∃ T : Set Site, T.Countable ∧ ∀ i, Lies T (M i true)) {κ s d}
    (far : (𝒱.leaves.primes n₁ n₂).IsFar (fun i => 𝒵.X (𝒜.k i)) 𝒜.rank κ M s d C δ) : (𝒵.frameSubsystems old generic 𝓕).Carried 𝒜 𝒱.tubes where
  field := 𝓜.field
  rich := 𝓜.rich_field
  old := pointInto (ValuedField.red.comp old.toPoint) _ fun _ _ X => show 𝓜.field (ValuedField.red (old X)) from eq X ▸ 𝓜.red_lim_const_mem_field X
  incl_old X := 𝓜.field.incl_toLin (show 𝓜.field (ValuedField.red (old X)) from eq X ▸ 𝓜.red_lim_const_mem_field X)
  sub k := 𝓜.up.codRestrict _ (fun _ _ => 𝓜.up_mem) (𝒵.Z k true)
  incl_sub k := (SitedFieldEmbedding.incl_codRestrict ..).trans (𝒵.red_lift k).symm
  place i := (𝓜.reduction (𝒱.x i)).point
  point_old i _ _ X := show (𝓜.reduction (𝒱.x i)).point (𝓜.field.incl (𝓜.field.toLin (ValuedField.red (old X)))) = _ by
    rw [eq, 𝓜.field.incl_toLin (𝓜.red_lim_const_mem_field X), (𝓜.reduction _).point_old]
  kernel i := (𝒱.T i).V.tube (𝒵.X (𝒜.k i))
  sites := 𝓜.line.sites ∪ ⋃ k, (𝒵.X k).sites
  countable := 𝓜.line.countable.union (Set.countable_iUnion fun k => (𝒵.X k).countable)
  on_kernel i z := On.inr (On.mono (Place.on_tube ..) (Set.subset_iUnion_of_subset (𝒜.k i) le_rfl))
  generic := generic
  valid := 𝒵.valid
  rank := (far.types 1 (by simp)).mono fun _ ⟨⟨_, _, _, x, _⟩, _, _, _⟩ => hasRank_tube x
  share {U} t _ _ p m apart off d := by
    filter_upwards [𝒜.tendsto_k.eventually 𝒵.has] with i ⟨has, _⟩ J j θ θ0
    rw [R.sites_eq] at off d
    have sub := Set.union_subset_union_right 𝓜.line.sites (Set.subset_iUnion (fun k => (𝒵.X k).sites) (𝒜.k i))
    obtain ⟨O, A, X, has, sites, e, e'⟩ := exists_product has p (m · * .of 1 (𝒜.s i) * nearTurn 𝒜.t) (fun a => (off a).mono_left (le_sup_of_le_left sub)) d .univ
    replace apart : Disjoint (𝓜.line.sites ∪ X.sites) U := by
      rw [sites, ← Set.union_assoc]; exact (apart.mono_left sub).union_left (Set.disjoint_iUnion₂_left.2 fun a _ => (off a).symm.mono_right le_sup_right)
    rw [𝒱.mirrored_eq]
    refine (Weight.congr _ fun z => ?_).trans_le ((excMod_le_gauss (T := 𝒱.T i) rfl has (𝒱.linked i) t apart j θ0).trans_eq
      (Weight.congr_ae _ ((𝒵.ae (𝒜.k i)).mono fun z h => by rw [e, h]; rfl)))
    simp [Place.tube, e', productKer, Maass.PPoint.through_apply]
  generates ε e := by
    filter_upwards [far.types (min 1 (ε / 2)) (by simpa), 𝒜.tendsto_k.eventually (𝒵.has.and 𝒵.degree), 𝒱.deep, 𝒱.prime,
      (P.tendsto_real.const_div_atTop 2).eventually_le_const (half_pos e)] with i ⟨⟨_, _, _, x, t, _⟩, _, _, _⟩ ⟨⟨has, rank⟩, da, db, o⟩ deep prime small
    obtain ⟨θ, θ0, loss⟩ := ((eventually_gt_atTop 0).and (Place.eventually_loss_le (𝒱.sheets i) (𝒱.linked i) (𝒱.T i).le deep.1 o.pos (mean_r has (𝒱.T i).le)
      ((𝓜.reduction _).algebraic has o.pos da db 1 one_pos) (𝒱.inside i) (𝒵.sub 𝒱 𝒜.k i true))).exists
    have share := le_share_of_typed x t
    rw [(comm i).span_eq, span_lat] at share
    rw [Weight.map_sub, rank, show (𝓜.reduction (𝒱.x i)).place.p = _ from prime, sub_le_comm] at loss
    refine ⟨θ, θ0, ?_⟩
    simp only [Maass.PPoint.toPoint_apply, SitedFieldEmbedding.incl_codRestrict, (𝓜.reduction _).point_up]
    refine le_trans ?_ ((sub_le_sub_right share _).trans loss)
    have := x.pos
    grw [min_le_right, mul_div_right_comm, small]; linarith
  onto := by
    filter_upwards [𝒜.tendsto_k.eventually 𝒵.rk_le, (𝒜.tendsto_unit.mul_const (1 - 3 * c ^ 2)).eventually_le_const (u := 1) (by nlinarith [mul_pos 𝒜.pos (pow_pos c0 2)])]
      with i le small
    obtain ⟨g, e⟩ := exists_range_eq (Z := (𝒵.Z (𝒜.k i) true).pow (Fin (𝒜.n i))) (by grw [rk_pow, le, Nat.card_fin]; linarith)
    refine ⟨(𝓜.up.codRestrict _ fun _ _ => 𝓜.up_mem).onMap g, (𝒱.T i).V.emb.onMap (𝓜.down.onMap g), ?_⟩
    simp only [← Hom.map_graph, range_onMap, e, Maass.PPoint.toPoint_apply, SitedFieldEmbedding.incl_codRestrict, (𝓜.reduction _).point_up]; simp
  lattice i := M i true
  lies := lies.imp fun _ h => ⟨h.1, .of_forall h.2⟩
  comm := .of_forall fun i => by simpa only [Maass.PPoint.toPoint_apply, SitedFieldEmbedding.incl_codRestrict, (𝓜.reduction _).point_up] using comm i

end Pairs
end RankTwoForms.Congruence
