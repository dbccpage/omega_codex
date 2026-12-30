import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Tests.Limit (Lim big Tends piMod)
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open scoped NNReal ENNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Module ℝ G] {r a b N K : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  {A : Rich 𝔸} {κ : Kind 𝒜} {h : G} {C η δ ε : ℝ}

section
variable {R : Type} [Ring R] [BigLength R] {Z V M : GrMod 𝒜 (ModuleCat.{0} R)}

theorem Casts.self (fin : ∀ {a}, a ∈ window κ h K → elen (V.obj a) ≠ ∞) (pos : 0 ≤ η) : Casts V V κ h K η :=
  ⟨fin, ⟨fun _ => 𝟙 _, by simp⟩, fun _ _ => by simpa [error, imageLength_of_epi, two_mul]⟩

theorem Casts.comp (x : Casts Z V κ h K η) (fin : ∀ a, elen (M.obj a) ≠ ∞) (y : Casts V M κ h K δ) : Casts Z M κ h K (η + δ) := by
  obtain ⟨⟨f, u⟩, g, v⟩ := And.intro x.near y.near
  refine ⟨x.finite, f.comp g, fun n m => le_trans ?_ (add_le_add (u n m) (v n m))⟩
  have key {X Y W : ModuleCat.{0} R} (f : X ⟶ Y) (g : Y ⟶ W) (y : elen Y ≠ ∞) (w : elen W ≠ ∞) : error (f ≫ g) ≤ error f + error g := by
    have : erank g + erank f ≤ erank (f ≫ g) + elen Y := by
      simp only [erank_gauge, elen_eq_top_bot, ModuleCat.hom_comp, LinearMap.range_comp]
      grw [(Grand.ParametrisedFamilies.gauge R).triangle g.hom.range (f.hom.range.map g.hom), ← Submodule.map_top g.hom, (Grand.ParametrisedFamilies.gauge R).map_le,
        ← (Grand.ParametrisedFamilies.gauge R).add_of_le (le_top (a := f.hom.range)) bot_le]; exact le_of_eq (by ring)
    have := ENNReal.toReal_le_add this (ne_top_of_le_ne_top w (imageLength_le_tgt _)) y
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top w (imageLength_le_tgt _)) (ne_top_of_le_ne_top y (imageLength_le_tgt _))] at this
    unfold error; linarith
  exact key _ _ (y.finite (rung m).2) (fin _)

end

section
variable {I : Type} {U : Ultrafilter I} {ω : ℝ → ℝ} {t : Test 𝔸}

theorem casts_map_piMod {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {c : I → ℝ≥0} {L : Lim R U c} {V : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} {M : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))}
    {e : I → ℝ} (m : ∀ a ∈ window κ h K, Sees L ((piMod M).obj a))
    (v : ∀ a ∈ window κ h K, Sees L ((piMod V).obj a)) (k : ∀ i, Casts (V i) (M i) κ h K (e i)) (le : ∀ i, c i * (e i : ℝ) ≤ η) :
    Casts ((piMod V).map L.Φ) ((piMod M).map L.Φ) κ h K η := by
  choose f near using fun i => (k i).near
  refine ⟨(v _ · |>.finite), ⟨fun a => L.Φ.map (X := (piMod V).obj a) (Y := (piMod M).obj a) (f · |>.app a), fun a b _ m =>
    (L.Φ.map_comp ..).symm.trans (.trans (congrArg _ (funext fun i => (f i).comm a b m)) (L.Φ.map_comp ..))⟩, fun n o => ?_⟩
  have len {X} (s : Sees L X) : Tendsto (fun i => c i * (elen (X i)).toReal) U (𝓝 (elen (L.Φ.obj X)).toReal) := by simpa [imageLength_of_epi] using s.tendsto (𝟙 _)
  exact le_of_tendsto' (((len (v _ (rung o).2)).add (len (m _ (rung o).2))).sub (((m _ (rung o).2).tendsto (X := (piMod V).obj (n • h)) (f · |>.app (rung o))).const_mul 2)) fun i =>
    le_of_eq_of_le (by rw [error, mul_sub, mul_add, mul_left_comm]; rfl) ((mul_le_mul_of_nonneg_left (near i n o) (c i).2).trans (le i))

variable {R : Bool → I → Type} [∀ k i, Ring (R k i)] [∀ k i, Algebra ℚ (R k i)] [∀ k i, BigLength (R k i)] {c : Bool → I → ℝ≥0} {M : ∀ k i, GrMod 𝒜 (Spaces (R k i))}
  {V : ∀ k i, GrMod 𝒜 (ModuleCat.{0} (R k i))}

set_option maxHeartbeats 1200000 in
theorem Alike.exists_third [HasStandard 𝔸] (alike : Alike (window κ h K) U c V) {σ : ∀ k i, Stability (𝔸.Mod (R k i))} {Q : ∀ k i, 𝔸.Mod (R k i)} {e e' : Bool → I → ℝ}
    (p : IsNatural A κ h t) (w : ∀ k i, IsWindow A h a b N C (σ k i)) (am : IsAmple A h) (one : 1 ≤ C) (small : κ.Small A ((80 * C)⁻¹ • h)) (pos : 0 ≤ η)
    (bounded : ∀ k, AreBounded U (c k) (M k)) {Z : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R false i))} (onto : ∀ i, IsOnto (Z i) κ h K)
    (short : ∀ a ∈ window κ h K, ∃ m : ℝ≥0, ∀ᶠ i in U, c false i * elen ((Z i).obj a) ≤ m)
    (third : ∀ i, Casts (Z i) (V false i) κ h K (e' false i) ∧ Casts (Z i) ((rowModuleFunctor _ 𝒜).obj (M false i)) κ h K (e' false i))
    (cast : ∀ i, Casts (V true i) ((rowModuleFunctor _ 𝒜).obj (M true i)) κ h K (e' true i)) (le' : ∀ k i, c k i * e' k i ≤ η / 2) (near : ∀ k i, IsNear κ h K (M k i) (Q k i) (e k i))
    (le : ∀ k i, c k i * e k i ≤ η) (n : ∀ k i, (σ k i).Between (-(1 / 5)) (1 / 5) (Q k i)) (u : ∀ k, AreUnder κ h (c k) (Q k) ω) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ (T : Type) (_ : Ring T) (_ : Algebra ℚ T) (_ : BigLength T) (V : GrMod 𝒜 (Spaces T)), ∀ k, ∃ E : 𝔸.Mod T,
      IsNear κ h K V E (3 * η) ∧ κ.Under h ω E ∧ Tendsto (fun i => c k i * t (Q k i)) U (𝓝 (t E)) := by
  choose X tends using fun k => exists_tends (U := U) (c := c k) fun i => (Q k i).obj
  let F (k) : Mat_ (Degrees 𝒜 (window κ h K)) ⥤ Tests.Limit.Fam (R k) := .pi' fun i => Mat_.lift (diagram _ (V k i))
  have _ (k : Bool) : (F k).Additive := ⟨funext fun i => (Mat_.lift (diagram _ (V k i))).map_add⟩
  have j (k) : Mat_.embedding _ ⋙ F k ≅ diagram _ (piMod (V k)) :=
    have e (i) := Mat_.embeddingLiftIso (diagram (window κ h K) (V k i))
    NatIso.ofComponents (fun a => Pi.isoMk fun i => (e i).app a) fun f => funext fun i => (e i).hom.naturality f
  obtain ⟨T, _, _, _, Φ, _, _, all, iso, nat⟩ := Tests.Limit.exists_lims (U := U) (c := c) F (fun a : window κ h K => (Mat_.embedding _).obj ⟨a⟩) (fun {X Y} f =>
    let ⟨x, fin, t⟩ := alike.same (X.X · |>.g) (Y.X · |>.g) (fun i j => Subtype.val (f i j)) fun i j => Subtype.prop (f i j)
    ⟨x, fin, fun k => (t k).congr fun i => congrArg _ (erank_matrix ..).symm⟩) fun k =>
    (p.tendsto (w k) am one small (tends k) (near k · |>.has) (n k) (u k) lim).and <| (eventually_coh (tends k) 0).and <| ((u k).measures am 0).and <|
      ((Diagonal.PartialClassEmbedding.eventually_sees (piMod (V k)).obj).and
        (Diagonal.PartialClassEmbedding.eventually_sees (piMod (Bool.rec (motive := fun k => ∀ i, GrMod 𝒜 (ModuleCat.{0} (R k i))) Z (V true) k)).obj)).and <| (eventually_measures (bounded k)).and (eventually_nearCommonModule (bounded k) ((u k).bounded am 0) (near k · |>.roof) (le k))
  choose card len limit rows mQ sees mM roof using all
  refine ⟨T, ‹_›, ‹_›, ‹_›, (mM false).mod, fun k => ?_⟩
  obtain ⟨fin, l, t⟩ := limit k
  have sV (k a) (m : a ∈ window κ h K) : Sees ⟨T, Φ k, card k, len k⟩ ((piMod (V k)).obj a) := ⟨(sees k).1 a, alike.bounded k a m⟩
  have sZ (a) (m : a ∈ window κ h K) : Sees ⟨T, Φ false, card false, len false⟩ ((piMod Z).obj a) := ⟨(sees false).2 a, short a m⟩
  have casts := casts_limit (η := η) (mM false) sZ (third · |>.2) fun i => (le' false i).trans (half_le_self pos)
  have inv (k n m) := (roof k (mM k) (mQ k)).choose_spec.choose_spec.choose_spec n m |>.1.2.1
  have : Casts ((piMod Z).map (Φ false)) ((family (M k)).map (Φ k)) κ h K η := by
    cases k
    · exact casts
    have μ : (Mat_.embedding _ ⋙ F true) ⋙ Φ true ≅ (Mat_.embedding _ ⋙ F false) ⋙ Φ false := NatIso.ofComponents (fun a => iso a.g) fun {a b} f => nat a.g b.g _
    refine add_halves η ▸ (casts_map_piMod (sV false) sZ (third · |>.1) (le' false)).comp (mM true · |>.finite) ?_
    exact (Casts.self (η := η / 2) (sV false _ · |>.finite) (by positivity)).of_iso (casts_limit (mM true) (sV true) cast (le' true)) (diagramMap _ (Φ false) ≪≫ Functor.isoWhiskerRight (j false).symm (Φ false) ≪≫ μ.symm ≪≫
      Functor.isoWhiskerRight (j true) (Φ true) ≪≫ (diagramMap _ (Φ true)).symm)
  exact ⟨_, ⟨l.has, ((casts.nearCommonModule_of_casts this (onto_limit ⟨T, Φ false, card false, len false⟩ onto) (mM false · |>.finite) (mM k · |>.finite) fun n m => ⟨inv false n m, inv k n m⟩).trans
    ((roof k (mM k) (mQ k)).iso (rows k fin (mQ k)).some.symm)).mono (by linarith),
    fun n m => le_of_tendsto' (l.irreg _) fun i => by grw [(near k i).irreg n m, le]; linarith⟩, fun θ m => l.gauge (u k θ m), t⟩

end

namespace Scale
variable {ι : Type} (D : Scale ι A) {ω : ι → ℝ → ℝ}

set_option maxHeartbeats 800000 in
theorem agree_third [HasStandard 𝔸] (m : IsModulus D.𝒰 ω) (pos : 0 < ε) (η0 : 0 ≤ η) : ∀ᶠ i in D.𝒰, ∀ {I : Type} {U : Ultrafilter I} {R : Bool → I → Type} [∀ k q, Ring (R k q)]
    [∀ k q, Algebra ℚ (R k q)] [∀ k q, BigLength (R k q)] {c} {M : ∀ k q, GrMod 𝒜 (Spaces (R k q))} {Q : ∀ k q, 𝔸.Mod (R k q)} {e : Bool → I → ℝ} {V}
    {Z : ∀ q, GrMod 𝒜 (ModuleCat.{0} (R false q))},
    Alike (window (D.κ i) (D.h i) (reach r)) U c V → (∀ k, AreBounded U (c k) (M k)) → (∀ q, IsOnto (Z q) (D.κ i) (D.h i) (reach r)) →
    (∀ a ∈ window (D.κ i) (D.h i) (reach r), ∃ m : ℝ≥0, ∀ᶠ q in U, c false q * elen ((Z q).obj a) ≤ m) →
    (∀ q, Casts (Z q) (V false q) (D.κ i) (D.h i) (reach r) (e false q) ∧ Casts (Z q) ((Frame.rowModuleFunctor _ 𝒜).obj (M false q)) (D.κ i) (D.h i) (reach r) (e false q)) →
    (∀ q, Casts (V true q) ((Frame.rowModuleFunctor _ 𝒜).obj (M true q)) (D.κ i) (D.h i) (reach r) (e true q)) →
    (∀ k q, IsNear (D.κ i) (D.h i) (reach r) (M k q) (Q k q) (e k q) ∧ c k q * e k q ≤ η) → (∀ k, AreUnder (D.κ i) (D.h i) (c k) (Q k) (ω i)) →
    Tendsto (ω i) (𝓝[>] 0) (𝓝 0) → ∀ᶠ q in U, |c true q * D.t (Q true q) - c false q * D.t (Q false q)| ≤ slack r * η + ε := by
  obtain ⟨a, b, K, C, one, le, big, win⟩ := (exists_reach r).choose_spec.1
  rw [← reach_def] at le big
  have := cost_twist_constant_pos r (reach r)
  replace m := m.smul (x := (4 * C) ^ 2) (by positivity)
  have p : 0 < ε / 7 := by positivity
  filter_upwards [D.unique (η := 3 * ((1 + 4 * cost r (reach r) * C ^ 2) * η)) m p, D.norm m p] with i unique norm I U R _ _ _ c M Q e V Z alike bounded onto short third cast near u lim
  choose σ w using fun k q => win (D.stage (R k q) i)
  have small {x : ℝ} (p : 0 < x) (l : x ≤ 80 * C) := (D.small i).mono (D.ample i).nef (inv_anti₀ p (l.trans big))
  choose E X Y n narrow add light all using fun k q => (near k q).1.narrow (w k q) (small (by positivity) (by linarith)) le
  have under {k q F} (o : F ∈ [E k q, X k q, Y k q]) (θ) (m : θ ∈ Set.Icc 0 1) : c k q * (D.κ i).gauge (D.h i) θ F ≤ ((4 * C) ^ 2 • ω i) θ := by
    grw [(all k q F o).2 θ m, mul_left_comm, u k θ m q]; rfl
  obtain ⟨T, _, _, _, V, k⟩ := alike.exists_third (η := (1 + 4 * cost r (reach r) * C ^ 2) * η) (D.natural i) w (D.ample i) one (small (by positivity) le_rfl)
    (by positivity) bounded onto short third cast (fun k q => (near k q).2.trans (by grw [← one, ← cost_one_le_constant r (reach r)]; linarith)) n
    (fun k q => by grw [mul_left_comm, (near k q).2]) narrow (fun k θ m q => under (.head _) θ m) (by simpa using! lim.const_mul ((4 * C) ^ 2))
  choose F x y t using k
  have l := abs_le.1 (unique T V F fun k => ⟨x k, y k⟩)
  filter_upwards [eventually_all.2 fun k => Metric.tendsto_nhds.1 (t k) _ p] with q close
  have key (k) : |c k q * D.t (Q k q) - D.t (F k)| ≤ 2 * C ^ 2 * η + 3 * (ε / 7) := by
    have x := norm (all k q (X k q) (by simp)).1 (under (.tail _ (.head _))); have y := norm (all k q (Y k q) (by simp)).1 (under (.tail _ (.tail _ (.head _))))
    have z : c k q * (size (D.h i) (X k q) + size (D.h i) (Y k q)) ≤ 2 * C ^ 2 * η := by grw [light, mul_left_comm, (near k q).2]
    have v := abs_lt.1 (close k)
    nth_rw 1 [← NNReal.abs_eq] at x y
    rw [← abs_mul, abs_le] at x y
    rw [add k q (t := (D.t ·)) fun _ _ _ => (D.natural i).add, abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2, v.1, v.2]
  have : 18 * reach r ^ 2 * (1 + 4 * cost r (reach r) * C ^ 2) + 4 * C ^ 2 ≤ slack r := by rw [slack]; gcongr <;> linarith
  have x := abs_le.1 (key true); have y := abs_le.1 (key false)
  grw [← this, abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2, l.1, l.2]

end FormsAsCovers.Summit.Generic.Scale
