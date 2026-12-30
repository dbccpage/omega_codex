import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Tests.Limit (Lim big Tends piMod)
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open scoped NNReal ENNReal

variable {G B S I : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Module ℝ G] {r a b N K : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {κ : Kind 𝒜} {h : G} {C η : ℝ} {U : Ultrafilter I} {ω : ℝ → ℝ}

section
variable {R : Bool → I → Type} [∀ k i, Ring (R k i)] [∀ k i, Algebra ℚ (R k i)] [∀ k i, BigLength (R k i)] {c : Bool → I → ℝ≥0} {M : ∀ k i, GrMod 𝒜 (Spaces (R k i))}
  {V : ∀ k i, GrMod 𝒜 (ModuleCat.{0} (R k i))}

set_option maxHeartbeats 800000 in
theorem Alike.exists_chi [HasStandard 𝔸] (alike : Alike (window κ h K) U c V) {σ : ∀ k i, Stability (𝔸.Mod (R k i))} {Q : ∀ k i, 𝔸.Mod (R k i)} {e e' : Bool → I → ℝ}
    (w : ∀ k i, IsWindow A h a b N C (σ k i)) (am : IsAmple A h) (pos : 0 ≤ η)
    (bounded : ∀ k, AreBounded U (c k) (M k)) (onto : ∀ i, IsOnto (V false i) κ h K)
    (cast : ∀ k i, Casts (V k i) ((rowModuleFunctor _ 𝒜).obj (M k i)) κ h K (e' k i)) (le' : ∀ k i, c k i * e' k i ≤ η) (near : ∀ k i, IsNear κ h K (M k i) (Q k i) (e k i))
    (le : ∀ k i, c k i * e k i ≤ η) (n : ∀ k i, (σ k i).Between (-(1 / 5)) (1 / 5) (Q k i)) (u : ∀ k, AreUnder κ h (c k) (Q k) ω) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ (T : Type) (_ : Ring T) (_ : Algebra ℚ T) (_ : BigLength T) (V : GrMod 𝒜 (Spaces T)), ∀ k, ∃ E : 𝔸.Mod T,
      IsNear κ h K V E (3 * η) ∧ κ.Under h ω E ∧ ∀ a, Tendsto (fun i => c k i * (Q k i).obj.chi a) U (𝓝 (E.obj.chi a)) := by
  choose X tends using fun k => exists_tends (U := U) (c := c k) fun i => (Q k i).obj
  let F (k) : Mat_ (Degrees 𝒜 (window κ h K)) ⥤ Tests.Limit.Fam (R k) := .pi' fun i => Mat_.lift (diagram _ (V k i))
  have _ (k : Bool) : (F k).Additive := ⟨funext fun i => (Mat_.lift (diagram _ (V k i))).map_add⟩
  have j (k) : Mat_.embedding _ ⋙ F k ≅ diagram _ (piMod (V k)) :=
    have e (i) := Mat_.embeddingLiftIso (diagram (window κ h K) (V k i))
    NatIso.ofComponents (fun a => Pi.isoMk fun i => (e i).app a) fun f => funext fun i => (e i).hom.naturality f
  obtain ⟨T, _, _, _, Φ, _, _, all, iso, nat⟩ := Tests.Limit.exists_lims (U := U) (c := c) F (fun a : window κ h K => (Mat_.embedding _).obj ⟨a⟩) (fun {X Y} f =>
    let ⟨x, fin, t⟩ := alike.same (X.X · |>.g) (Y.X · |>.g) (fun i j => Subtype.val (f i j)) fun i j => Subtype.prop (f i j)
    ⟨x, fin, fun k => (t k).congr fun i => congrArg _ (erank_matrix ..).symm⟩) fun k =>
    (isLimit (w k) am (tends k) (near k · |>.has) (fun i => (n k i).mono) (u k) lim).and <| (eventually_coh (tends k) 0).and <| ((u k).measures am 0).and <|
      (Diagonal.PartialClassEmbedding.eventually_sees (piMod (V k)).obj).and <| (eventually_measures (bounded k)).and (eventually_nearCommonModule (bounded k) ((u k).bounded am 0) (near k · |>.roof) (le k))
  choose card len limit rows mQ sees mM roof using all
  refine ⟨T, ‹_›, ‹_›, ‹_›, (mM false).mod, fun k => ?_⟩
  obtain ⟨fin, l⟩ := limit k
  have casts (k) := casts_limit (mM k) (fun a m => ⟨sees k a, alike.bounded k a m⟩) (cast k) (le' k)
  have inv (k n m) := (roof k (mM k) (mQ k)).choose_spec.choose_spec.choose_spec n m |>.1.2.1
  have : Casts ((piMod (V false)).map (Φ false)) ((family (M k)).map (Φ k)) κ h K η := by
    cases k
    · exact casts false
    have μ : (Mat_.embedding _ ⋙ F true) ⋙ Φ true ≅ (Mat_.embedding _ ⋙ F false) ⋙ Φ false := NatIso.ofComponents (fun a => iso a.g) fun {a b} f => nat a.g b.g _
    exact (casts false).of_iso (casts true) (diagramMap _ (Φ false) ≪≫ Functor.isoWhiskerRight (j false).symm (Φ false) ≪≫ μ.symm ≪≫
      Functor.isoWhiskerRight (j true) (Φ true) ≪≫ (diagramMap _ (Φ true)).symm)
  exact ⟨_, ⟨l.has, (((casts false).nearCommonModule_of_casts this (onto_limit ⟨T, Φ false, card false, len false⟩ onto) (mM false · |>.finite) (mM k · |>.finite) fun n m => ⟨inv false n m, inv k n m⟩).trans
    ((roof k (mM k) (mQ k)).iso (rows k fin (mQ k)).some.symm)).mono (by linarith),
    fun n m => le_of_tendsto' (l.irreg _) fun i => by grw [(near k i).irreg n m, le]; linarith⟩, fun θ m => l.gauge (u k θ m), l.chi⟩

end

set_option maxHeartbeats 800000 in
theorem Alike.exists_pair [HasStandard 𝔸] {R : Bool → Type} [∀ k, Ring (R k)] [∀ k, Algebra ℚ (R k)] [∀ k, BigLength (R k)] {c : ℝ≥0} {V : ∀ k, GrMod 𝒜 (ModuleCat.{0} (R k))}
    {M : ∀ k, GrMod 𝒜 (Spaces (R k))} {Q : ∀ k, 𝔸.Mod (R k)} (alike : Alike (R := fun k _ => R k) (window κ h (reach r)) (pure ()) (fun _ _ => c) fun k _ => V k) (am : IsAmple A h)
    (moves : Rate.Moves 𝒜 .univ) (kills : κ.kill = ∅) (units : κ.unit = ∅) (η0 : 0 ≤ η) (cast : ∀ k, Casts (V k) ((rowModuleFunctor _ 𝒜).obj (M k)) κ h (reach r) η) (near : ∀ k, IsNear κ h (reach r) (M k) (Q k) η) :
    letI γ θ := (4 * reach r) ^ 2 * ∑ k, κ.gauge h θ (Q k)
    ∃ (T : Type) (_ : Ring T) (_ : Algebra ℚ T) (_ : BigLength T) (V : GrMod 𝒜 (Spaces T)), ∀ k, ∃ (E : 𝔸.Mod T) (X Z : 𝔸.Mod (R k)),
      E.obj.chi = (c : ℝ) • ((Q k).obj.chi - X.obj.chi - Z.obj.chi) ∧ size h X + size h Z ≤ 2 * reach r ^ 2 * η ∧
      IsNear κ h (reach r) V E (3 * ((1 + 4 * cost r (reach r) * reach r ^ 2) * (c * η))) ∧ κ.Under h (c * γ ·) E ∧ ∀ F ∈ [X, Z], κ.Has h F ∧ κ.Under h γ F := by
  obtain ⟨a, b, K, C, one, le, big, win⟩ := (exists_reach r).choose_spec.1
  rw [← reach_def] at le big
  have := cost_twist_constant_pos r (reach r); have big : C ≤ reach r := by linarith
  choose σ w using fun k => win ⟨⟨A, ⟨R k⟩⟩, moves, h, am, κ⟩
  choose E X Z n narrow add light all using fun k => (near k).narrow (w k) ⟨fun _ m => (kills.le m).elim, fun _ m => (units.le m).elim⟩ le
  have under {k F} (o : F ∈ [E k, X k, Z k]) : κ.Under h (fun θ => (4 * reach r) ^ 2 * ∑ k, κ.gauge h θ (Q k)) F := fun θ m => ((all k F o).2 θ m).trans
    (mul_le_mul (by gcongr) (single_le_sum (f := (κ.gauge h θ <| Q ·)) (fun _ _ => Kind.gauge_nonneg m.1) (mem_univ k)) (Kind.gauge_nonneg m.1) (by positivity))
  obtain ⟨T, _, _, _, V, key⟩ := alike.exists_chi (M := fun k _ => M k) (η := (1 + 4 * cost r (reach r) * reach r ^ 2) * (c * η)) (ω := fun θ => c * ((4 * reach r) ^ 2 * ∑ k, κ.gauge h θ (Q k)))
    (fun k _ => w k) am (by positivity) (fun k a => ⟨c * len ((M k).obj a), .of_forall fun _ => le_rfl⟩) (fun _ _ _ y m => (units.le m).elim) (fun k _ => cast k)
    (fun _ _ => le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))) (fun k _ => n k) (fun _ _ => by rw [mul_left_comm]; gcongr) (fun k _ => narrow k)
    (fun k θ m _ => mul_le_mul_of_nonneg_left (under (.head _) θ m) c.2) (by
      simpa only [zero_mul, add_zero, sum_const_zero, mul_zero] using! ((tendsto_finsetSum univ fun k _ =>
        (near k).has.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h (Q k)))).const_mul ((4 * reach r : ℝ) ^ 2)).const_mul (c : ℝ))
  refine ⟨T, ‹_›, ‹_›, ‹_›, V, fun k => ?_⟩
  obtain ⟨F, x, y, t⟩ := key k
  refine ⟨F, X k, Z k, funext fun g => ?_, (light k).trans (by gcongr), x, y, fun F m => ⟨(all k F (.tail _ m)).1, under (.tail _ m)⟩⟩
  rw [← tendsto_const_nhds_iff.1 (t g)]
  exact congrArg ((c : ℝ) * ·) (by simp only [Pi.sub_apply]; linarith only [add k (t := (·.obj.chi g)) fun _ _ _ e _ _ _ => chi_additive _ _ g e])

end FormsAsCovers.Summit.Generic
