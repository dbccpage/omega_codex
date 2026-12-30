import Gln.GaussianModel.RankTwo.Leaf.Heights.DirectImageRank
import Gln.GaussianModel.RankTwo.Leaf.Heights.GeneralConstants
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.Foundations.Galois.NormalBasis.Main

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset MeasureTheory
open Multiplicative (ofAdd toAdd)

theorem exists_exact_label {Ω : Lin} [Tensor Ω] [Complete Ω] {k N : SubField Ω} (ρ : PAction (Multiplicative Angle) N) (r : k.Rich) (l : k ≤ N)
    (o : N ≤ old k) (fix : ∀ {ι : Type} [Finite ι] (g) {X : Ω.Sub ι}, k X → ρ g X = X) (f : ∀ θ ≠ 0, ∃ X : Ω.Sub Unit, N X ∧ ρ (ofAdd θ) X ≠ X)
    {d : ℕ} (p : 0 < d) : ∃ Y : Ω.Sub Unit, N Y ∧ rk Y = 1 - 1 / d ∧ (range d).inf (fun i => ρ (ofAdd (arc d i).1) Y) = ⊥ ∧
      ∀ (I : Finset ℕ), I ⊆ range d → ∀ θ, exc (I.inf fun i => ρ (ofAdd (arc d i).1) Y) (ρ (ofAdd θ) Y) =
        volume.real {φ | Angle.index d (φ - θ) = 0 ∧ Angle.index d φ ∉ I} := by
  obtain ⟨u, n⟩ : ∃ u : Label N.lin Angle, ∀ θ V, MeasurableSet V → ρ.toAction (ofAdd θ) (u V) = u ((· + -θ) ⁻¹' V) := by
    let : MeasurableSpace (Multiplicative Angle) := (inferInstance : MeasurableSpace Angle)
    have : BorelSpace (Multiplicative Angle) := (inferInstance : BorelSpace Angle)
    have : T2Space (Multiplicative Angle) := (inferInstance : T2Space Angle)
    have : SecondCountableTopology (Multiplicative Angle) := (inferInstance : SecondCountableTopology Angle)
    refine ρ.toAction.exists_normal (fun g h => by_contra fun n => ?_) (.of_image N.incl (r.hasPackingsAndSwaps_of_le_of_le (fun _ _ X x => ?_) ?_))
    · obtain ⟨X, x, e⟩ := f g.toAdd n
      exact e (by simpa [x] using congr(N.incl $(h _ (N.toLin X))))
    · exact ⟨N.toLin X, (Action.fixed_apply _).2 fun g => N.incl.eq_iff.1 (by simp [l x, fix g x]), N.incl_toLin (l x)⟩
    · rintro _ _ _ ⟨X, -, rfl⟩; exact o (N.incl_mem X)
  have : u.law.IsAddLeftInvariant := (forall_measure_preimage_add_iff _).1 fun θ V m => by
    have := congr(rk $(n (-θ) V m))
    rw [Emb.rk_eq, u.rk_eq m, u.rk_eq (measurable_add_const _ m), measureReal_eq_measureReal_iff] at this
    simpa [add_comm] using this.symm
  have law : u.law = volume := by
    have e := Measure.isAddInvariant_eq_smul_of_compactSpace u.law volume
    generalize Measure.addHaarScalarFactor u.law volume = c at e
    simpa [show c = 1 by simpa using congr($e.symm Set.univ)] using e
  let V (θ : Angle) := ((· - θ) ⁻¹' Angle.tile d 0)ᶜ
  have m θ : MeasurableSet (V θ) := (measurable_sub_const θ Angle.measurableSet_tile).compl
  have m' (I : Finset ℕ) : MeasurableSet {φ | Angle.index d φ ∉ I} := Angle.measurable_index (t := {i | i ∉ I}) trivial
  have e θ : ρ (ofAdd θ) (N.incl (u (V 0))) = N.incl (u (V θ)) := by
    rw [← ρ.incl_toAction, n _ _ (m _)]; congr 2; ext; simp [V, sub_eq_add_neg]
  have meet (I : Finset ℕ) (l : I ⊆ range d) : I.inf (fun i => u (V (arc d i).1)) = u {φ | Angle.index d φ ∉ I} := by
    induction I using Finset.induction with
    | empty => simp
    | insert i s _ ih =>
      rw [insert_subset_iff, mem_range] at l
      rw [inf_insert, ih l.2, ← u.inter (m _) (m' _)]; congr 1; ext; simp only [V, arc, ← Angle.tile_eq l.1]; simp
  refine ⟨N.incl (u (V 0)), N.incl_mem _, ?_, ?_, fun I l θ => ?_⟩
  · rw [Emb.rk_eq, u.rk_eq (m _), law, ← Angle.volume_tile p, ← probReal_compl_eq_one_sub Angle.measurableSet_tile]; simp [V]
  · simp only [e, ← Hom.map_finsetInf, meet _ subset_rfl]; simp [Angle.index_lt p]
  · simp only [e, ← Hom.map_finsetInf, meet _ l, Emb.excess_hom_eq]
    rw [excess_eq_rank_sub_rank_inf₂, ← u.inter (m' _) (m _), u.rk_eq (m' _), u.rk_eq ((m' _).inter (m _)), law, ← measureReal_inter_add_sdiff (m θ), add_sub_cancel_left]
    congr 1; ext; simp [V, and_comm]

variable {τ : Scale} {F : Lin} [Tensor F] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓕 : Functions 𝒜}

def scales : Ultrafilter (ℕ × Pt) := @Ultrafilter.of _ (atTop.curry generic)
  ((frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial)))

theorem eventually_scales {p : ℕ × Pt → Prop} (h : ∀ᶠ k in atTop, ∀ᶠ z in generic, p (k, z)) : ∀ᶠ x in scales, p x := @Ultrafilter.of_le _ _ (_) _ h

theorem tendsto_scales : Tendsto (fun x : ℕ × Pt => (x.1 + 1 : ℝ)⁻¹) scales (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (f := Prod.fst) (x := scales.1)
    fun s h => eventually_scales (p := (·.1 ∈ s)) (Eventually.mono h fun _ h => .of_forall fun _ => h)

section
variable {X : ℕ × Pt → F.Sub ι} (h : ∀ k, 𝓕.Fn fun z => X (k, z))
include h

theorem hasLim_scales : HasLim X := by
  choose S c o using fun k => (h k).exists_on
  exact .of_on (Set.countable_iUnion c) fun x => On.mono (o x.1 x.2) (Set.subset_iUnion ..)

theorem tendsto_rank_scales : Tendsto (fun x : ℕ × Pt => rank fun z => X (x.1, z)) scales (𝓝 (rk (ulim scales X))) :=
  have := hasLim_scales h
  (tendsto_rk_ultralimit scales X).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (eventually_scales (.of_forall fun k => (h k).near (η := (k + 1 : ℝ)⁻¹) (by positivity))) tendsto_scales)

theorem rank_ultralimit_add (w) : rk (ulim scales fun x => X (x.1, x.2 + w)) = rk (ulim scales X) :=
  tendsto_nhds_unique (tendsto_rank_scales fun k => (h k).add w) ((tendsto_rank_scales h).congr fun x => ((h x.1).rank_add w).symm)

theorem near_scales {η} (p : 0 < η) : ∀ᶠ x : ℕ × Pt in scales, ∀ᶠ z in generic, |rk (X (x.1, z)) - rk (ulim scales X)| < η :=
  ((tendsto_rank_scales h).eventually (eventually_abs_sub_lt _ p).eventually_nhds).mono fun x => (h x.1).tendsto.eventually

end

theorem eventually_isLabel {T : ℕ → Pt → F.Sub Unit} {Y : Angle → (FieldUltrapower scales F).Sub Unit} {d : ℕ} {δ η : ℝ} {U} (fnT : ∀ k w, 𝓕.Fn fun z => T k (z + w))
    (pos : 0 < d) (q : 0 < η) (small : (d + 6) * η < δ) (near : ∀ θ, dist (ulim scales fun x => T x.1 (x.2 + (θ, 0))) (Y θ) ≤ η)
    (rankAtPoint : rk (Y 0) = 1 - 1 / d) (bot : (range d).inf (fun i => Y (arc d i).1) = ⊥)
    (between : ∀ I ⊆ range d, ∀ θ, exc (I.inf fun i => Y (arc d i).1) (Y θ) = volume.real {φ | Angle.index d (φ - θ) = 0 ∧ Angle.index d φ ∉ I})
    (u : U ∈ 𝓝 (0 : Angle)) (equi : ∀ k, ∀ᶠ z in generic, ∀ θ ∈ U, dist (T k (z + (θ, 0))) (T k z) ≤ η) :
    ∀ᶠ x : ℕ × Pt in scales, 𝓕.Size δ (T x.1) → IsLabel 𝓕 d δ (T x.1) := by
  have limT w : HasLim fun x : ℕ × Pt => T x.1 (x.2 + w) := hasLim_scales (fnT · w)
  have : 0 ≤ d * η := by positivity
  obtain ⟨net, cover⟩ := finite_cover_nhds (U := fun s => {t | t - s ∈ U}) fun s : Angle => (continuous_sub_right s).tendsto' s 0 (sub_self s) u
  have meet (I : Finset ℕ) (l : I ⊆ range d) :
      exc (I.inf fun i => ulim scales fun x => T x.1 (x.2 + arc d i)) (I.inf fun i => Y (arc d i).1) ≤ d * η := by
    refine (excess_finsetInf_le_sum₅ ..).trans ((sum_le_card_nsmul _ _ η fun (i : ℕ) m => ?_).trans ?_)
    · grw [inf_le m, excess_le_dist₂]; exact near (Angle.spot d i)
    · rw [nsmul_eq_mul]; gcongr; simpa using card_le_card l
  filter_upwards [near_scales (X := fun x => T x.1 (x.2 + (0, 0))) (fnT · _) q,
    (range d).powerset.eventually_all.2 fun I _ => near_scales (X := fun x => I.inf fun i => T x.1 (x.2 + arc d i)) (fun k => .finsetInf fun _ => fnT k _) q,
    (range d).powerset.eventually_all.2 fun I _ => net.eventually_all.2 fun s _ => near_scales
      (X := fun x => (I.inf fun i => T x.1 (x.2 + arc d i)) ⊓ T x.1 (x.2 + (s, 0))) (fun k => .inf (.finsetInf fun _ => fnT k _) (fnT k _)) q] with ⟨k, _⟩ h₁ h₂ h₃ size
  simp only [ultralimit_inf, ultralimit_finsetInf] at h₁ h₂ h₃
  refine ⟨pos, size, h₁.mono fun z h => ?_, (h₂ _ (mem_powerset_self _)).mono fun z h => ?_, ?_⟩
  · have := (abs_rk_sub_le ..).trans (near 0)
    simp only [Prod.mk_zero_zero, add_zero, abs_le, abs_lt] at this h ⊢
    constructor <;> linarith
  · have := meet _ subset_rfl
    rw [bot, excess_bot₂] at this
    linarith [lt_of_abs_lt h]
  · filter_upwards [(range d).powerset.eventually_all.2 h₂, (range d).powerset.eventually_all.2 fun I m => net.eventually_all.2 (h₃ I m),
      eventually_rotate (equi k)] with z a b c I i t
    obtain ⟨s, m, l⟩ := Set.mem_iUnion₂.1 (cover.ge (Set.mem_univ t))
    replace c : dist (T k (z + (s, 0))) (T k (z + (t, 0))) ≤ η := by simpa [add_assoc, dist_comm] using c (s, 0) rfl _ l
    have c' : dist (ulim scales fun x => T x.1 (x.2 + (t, 0))) (ulim scales fun x => T x.1 (x.2 + (s, 0))) ≤ η := le_of_tendsto (tendsto_dist_ultralimit ..)
      (eventually_scales (.of_forall fun k => (eventually_rotate (equi k)).mono fun z c => by simpa [add_assoc] using c (s, 0) rfl _ l))
    have := (excess_triangle₄ _ _ _).trans (add_le_add ((excess_triangle₄ _ _ _).trans (add_le_add (meet I i) (between I i t).le))
      ((excess_le_dist₂ ..).trans ((dist_triangle_left ..).trans (add_le_add (near t) c'))))
    refine (excess_triangle₄ ..).trans ((add_le_add le_rfl ((excess_le_dist₂ ..).trans c)).trans ?_)
    simp only [excess_eq_rank_sub_rank_inf₂] at this ⊢
    linarith [lt_of_abs_lt (a I (by simpa)), neg_lt_of_abs_lt (b I (by simpa) s m)]

instance : LabelClaim := ⟨fun {τ F _ _ _ 𝒜 𝓕} G d δ pos p => by
  classical
  choose S size cont moves using fun θ : {θ : Angle // θ ≠ 0} => G.tiny θ.2
  have fn θ k w : 𝓕.Fn fun z => S θ k (z + w) := (G.size (size θ k)).fn.add w
  let σ : SitedFieldEmbedding (FieldUltrapower (scales.map Prod.fst) F) (FieldUltrapower scales F) := FieldUltraproduct.reindex (fun _ => F) (f := Prod.fst) tendsto_map
  have hσ {ι : Type} [Finite ι] (C : ℕ → F.Sub ι) : σ (ulim _ C) = ulim scales fun x => C x.1 := FieldUltraproduct.reindex_ultralimit ..
  have const {ι : Type} [Finite ι] {X : (FieldUltrapower scales F).Sub ι} : σ.range X → ∃ C : ℕ → F.Sub ι, (ulim scales fun x => C x.1) = X := by
    rintro ⟨X, -, rfl⟩; obtain ⟨C, -, rfl⟩ := exists_ultralimit_eq X; exact ⟨C, (hσ C).symm⟩
  have {ι : Type} [Finite ι] (C : ℕ → F.Sub ι) : HasLim fun x : ℕ × Pt => C x.1 := .comp C _
  have lim θ w : HasLim fun x : ℕ × Pt => S θ x.1 (x.2 + w) := hasLim_scales (fn θ · w)
  let A (g : _ × Angle) := ulim scales fun x => S g.1 x.1 (x.2 + (g.2, 0))
  obtain ⟨ρ, fix, gen⟩ := (PAction.trivial (Multiplicative Angle) σ.range).exists_adjoin (A := A) (fun θ g => (g.1, θ.toAdd + g.2)) (by simp)
    (fun _ _ _ => by simp only [toAdd_mul, add_assoc]; rw [add_left_comm])
    (fun g => by
      refine Continuous.comp (g := fun θ => A (g.1, θ)) (Metric.continuous_iff.2 fun θ η q => ?_) (continuous_toAdd.add_const _)
      obtain ⟨r, q', h⟩ := cont g.1 _ (half_pos q)
      refine ⟨r, q', fun φ l => (le_of_tendsto (tendsto_dist_ultralimit ..) (eventually_scales (.of_forall fun k => ?_))).trans_lt (half_lt_self q)⟩
      exact (eventually_rotate (h k)).mono fun z h => by simpa [add_assoc] using h (θ, 0) rfl (φ - θ) (dist_eq_norm φ θ ▸ l.le))
    fun θ α _ π g K m => by
      obtain ⟨C, rfl⟩ := const m
      have := rank_ultralimit_add (𝓕 := 𝓕) (X := fun x => Lin.Sub.sigma (fun a => perm (π a) (S (g a).1 x.1 (x.2 + ((g a).2, 0)))) ⊓ C x.1)
        (fun k => .inf (.inter fun a => ((fn ..).perm _).comap _) (.const (C k))) (θ.toAdd, 0)
      simp only [add_assoc, Prod.mk_add_mk, add_zero] at this
      rw [ultralimit_inf, ultralimit_inf, ultralimit_sigma, ultralimit_sigma] at this
      simpa [A] using this
  obtain ⟨Y, y, rankAtPoint, bot, between⟩ := exists_exact_label ρ σ.rich_range (SubField.le_adjoin ..)
    (SubField.adjoin_le.2 ⟨σ.rich_range.swaps_iff_le_exchangeable.1 σ.rich_range.swaps, fun g => exchangeable_of_dist_turn_perm_lt fun π η q => by
      choose Θ _ h using fun k => (fn g.1 k (g.2, 0)).exists_swap π (half_pos q)
      obtain ⟨_, e⟩ := ultralimit_natural₂ scales (fun x => Θ x.1) (fun x => S g.1 x.1 (x.2 + (g.2, 0))) turn (by simp)
      refine ⟨_, σ.range_self (ulim _ Θ), lt_of_le_of_lt ?_ (half_lt_self q)⟩
      rw [hσ, ← e, ← ultralimit_perm]
      exact le_of_tendsto (tendsto_dist_ultralimit ..) (eventually_scales (.of_forall h))⟩) fix
    (fun θ n => ⟨A (⟨θ, n⟩, 0), SubField.adjoin_self _ A _, by
      obtain ⟨r, q, h⟩ := moves ⟨θ, n⟩
      rw [gen]
      exact dist_pos.1 (q.trans_le (ge_of_tendsto (tendsto_dist_ultralimit ..) (eventually_scales (.of_forall (by simpa [Prod.mk_zero_zero] using h)))))⟩) pos
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (d + 6 : ℝ)
  obtain ⟨n, π, g, R, r, near⟩ := SubField.exists_expr_pi y q
  obtain ⟨C, rfl⟩ := const r
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Pt → F.Sub Unit, T = fun k z => (C k).relImage (.pi fun a => perm (π a) (S (g a).1 k (z + ((g a).2, 0)))) := ⟨_, rfl⟩
  have sizeT (k : ℕ) : G.Size (Nat.card (Fin n) * (k + 1 : ℝ)⁻¹) (T k) :=
    hT ▸ G.map _ (G.inf_const (G.comap _ (G.inter fun a => G.comap _ (G.perm _ (G.rotate _ (size ..))))) _)
  have fnT k w : 𝓕.Fn fun z => T k (z + w) := (G.size (sizeT k)).fn.add w
  replace near θ : dist (ulim scales fun x => T x.1 (x.2 + (θ, 0))) (ρ (ofAdd θ) Y) ≤ η := by
    have a i : σ.range.adjoin A (perm (π i) (A (g i))) := by simp
    rw [dist_comm, ← (ρ (ofAdd θ)).dist_eq (Class.relImage _ (SubField.adjoin_const r) (Class.pi _ a)) y,
      PHom.map_relImage _ (SubField.adjoin_const r) (Class.pi _ a), PHom.map_pi _ a, fix _ r] at near
    simp only [(ρ _).map_perm _ (SubField.adjoin_self _ A _), gen] at near
    simpa [hT, A, add_assoc] using near.le
  obtain ⟨U, u, equi⟩ : ∃ U ∈ 𝓝 (0 : Angle), ∀ k, ∀ᶠ z in generic, ∀ θ ∈ U, dist (T k (z + (θ, 0))) (T k z) ≤ η := by
    obtain ⟨η', q, l⟩ := exists_pos_mul_lt q n
    choose r q h using fun a => cont (g a).1 η' q
    refine ⟨_, iInter_mem.2 fun a => Metric.closedBall_mem_nhds 0 (q a), fun k => (eventually_all.2 fun a => eventually_rotate (h a k)).mono fun z h θ m => ?_⟩
    rw [hT]; refine (dist_relImage ..).trans ?_
    simp only [dist_self, zero_add, dist_pi, Emb.dist_eq, add_right_comm z (θ, 0)]
    exact (sum_le_card_nsmul _ _ η' fun a _ => h a _ rfl θ (by simpa using Set.mem_iInter.1 m a)).trans (by simpa using l.le)
  obtain ⟨x, l, h⟩ := (((tendsto_scales.const_mul (Nat.card (Fin n) : ℝ)).eventually_le_const (u := δ) (by simpa)).and
    (eventually_isLabel fnT pos q small near (by rwa [ofAdd_zero, ρ.one_apply y]) bot between u equi)).exists
  exact ⟨_, G.mono (sizeT _) l, h (G.size (G.mono (sizeT _) l))⟩⟩

end RankTwoForms.Leaf
