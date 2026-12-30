import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.LayersAtPlace
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.HeightsLiouville

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub ValuedField Topology RankTwoForms.Integers MeasureTheory Planes
open Filter (Tendsto atTop cofinite)
open scoped ENNReal NNReal

theorem exists_fatou {P α J : Type} [Countable P] [Countable J] [MeasurableSpace α] (μ : P → Measure α) (b : J → ℕ → P → α → ℝ≥0∞) (C : J → ℝ)
    (m : ∀ j n p, Measurable (b j n p)) (h : ∀ j n, ∑' p, ∫⁻ v, b j n p v ∂μ p ≤ .ofReal (C j)) :
    ∃ (c : J → ℝ≥0) (Φ : P → α → ℝ≥0∞), (∀ j, c j ≠ 0) ∧ (∀ p, Measurable (Φ p)) ∧ ∑' p, ∫⁻ v, Φ p v ∂μ p ≠ ∞ ∧ ∀ p v,
      ∃ (𝒰 : Ultrafilter ℕ) (t : J → ℝ≥0∞), (𝒰 : Filter ℕ) ≤ atTop ∧ (∀ j, Tendsto (b j · p v) 𝒰 (𝓝 (t j))) ∧ ∑' j, c j * t j ≤ Φ p v := by
  obtain ⟨c, pos, sum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero (fun j => .ofReal (C j)) (by simp)
  let F n p v := ∑' j, c j * b j n p v
  have k n p : Measurable (F n p) := by unfold F; fun_prop
  refine ⟨c, fun p v => atTop.liminf (F · p v), fun j => (pos j).ne', fun p => .liminf (k · p), ne_top_of_le_ne_top sum.ne_top ?_, fun p v => ?_⟩
  · let _ : MeasurableSpace P := ⊤
    refine (ENNReal.tsum_le_tsum fun p => lintegral_liminf_le (k · p)).trans ?_
    rw [← lintegral_count]
    refine (lintegral_liminf_le fun _ => measurable_from_top).trans (Filter.liminf_le_of_frequently_le' (.of_forall fun n => ?_))
    simp only [lintegral_count, F, lintegral_tsum fun j => ((m j n _).const_mul _).aemeasurable, lintegral_const_mul _ (m ..)]
    rw [ENNReal.tsum_comm]; gcongr with j
    rw [ENNReal.tsum_mul_left, mul_comm]; gcongr; exact h j n
  · obtain ⟨𝒰, le, lim⟩ := mapClusterPt_iff_ultrafilter.1 (MapClusterPt.liminf (u := (F · p v)) (f := atTop))
    choose t _ l using fun j => isCompact_univ.ultrafilter_le_nhds (𝒰.map (b j · p v)) (by simp)
    exact ⟨𝒰, t, le, l, ENNReal.summable.tsum_le_of_sum_le fun s => le_of_tendsto_of_tendsto'
      (tendsto_finsetSum s fun j _ => ENNReal.Tendsto.const_mul (m := (b j · p v)) (l j) (.inr ENNReal.coe_ne_top)) lim fun _ => ENNReal.sum_le_tsum s⟩

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [Tensor Ω] (W : AllFields τ L) (ρ : LayerReading L Ω)
  {E J O : Type} [Countable E] [Countable J] [Countable O] {e : E → Type} {s t : J → Type} {o : O → Type} [∀ a, Finite (e a)] [∀ j, Finite (s j)]
  [∀ j, Finite (t j)] [∀ a, Finite (o a)] (Y : ∀ a, Ω.Sub (e a)) (G : ∀ j, Ω.Sub (s j ⊕ t j)) (P : J → Set (PrimePlace L))
  (X : ∀ a, L.Sub (o a)) (X' : ∀ a, Ω.Sub (o a)) (A : Class Ω)
  (stable : ∀ {ι : Type} [Finite ι] {B : Ω.Sub ι} {g : Equiv.Perm Site}, (∀ s ∈ ρ.sites, g s = s) → A B → A (perm g B))
  (compl : ∀ {ι : Type} [Finite ι] {B : Ω.Sub ι}, A B ∧ ρ.Bounded B → ∃ C, (A C ∧ ρ.Bounded C) ∧ IsCompl B C)
  (hY : ∀ a, (∃ S : Finset Site, On S (Y a)) ∧ Y a ∈ closure {B | A B ∧ ρ.Bounded B}) (hG : ∀ j, (∃ S : Finset Site, On S (G j)) ∧ ρ.Integral W (P j) (G j))
  (hX : ∀ a, SubField.gen Y (X' a) ∧ (A (X' a) ∧ ρ.Bounded (X' a)) ∧ ρ.ActsAsBaseSubspace (X' a) (X a))

def OverPlace {F : SubField Ω} {I} (x : PrimePlace L) (y : IntegralPoint F G I) : Prop := ∃ w : Galois.Point L y.K,
  (∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (Z), ∀ θ > 0, test θ f (w Z) = testAt (power W x.1 1) x.2 θ f Z) ∧ ∀ a, y.emb (X' a) = w (X a)

include stable compl hY hG hX

set_option maxHeartbeats 400000 in
theorem exists_points : ∃ (R : _) (B : _) (k : Skeleton R (.gen Y) B) (c : k.Index → ℝ≥0) (Φ : RayPrime → L.Place → ℝ≥0∞), (∀ j, c j ≠ 0) ∧ (∀ p, Measurable (Φ p)) ∧
    ∑' p, ∫⁻ v, Φ p v ∂placesOver W.primes p ≠ ∞ ∧ ∀ p, ∀ᵐ v ∂placesOver W.primes p, ∀ C ≠ ∞, Φ p v < C →
      ∃ y : IntegralPoint (.gen Y) G {j | (p, v) ∈ P j}, OverPlace W G X X' (p, v) y ∧ ∀ j, c j * k.loss y.emb.toPPoint j ≤ C := by
  have finite {ι : Type} [Finite ι] {Z : Ω.Sub ι} (h : ∃ S : Finset Site, On S Z) (o : On ρ.sitesᶜ Z) : ∀ᶠ S in Site.large, ∃ U ⊆ S \ ρ.sites, U.Finite ∧ On U Z :=
    let ⟨U, u⟩ := h; (Site.eventually_subset U.countable_toSet).mono fun _ l => ⟨_, by grind, U.finite_toSet.inter_of_left _, On.inter u o⟩
  obtain ⟨S, cS, oY, oG, oX⟩ := Site.exists_large ((eventually_countable_forall.2 fun a =>
    finite (hY a).1 (closure_minimal (fun _ h => h.2.1) (On.closed _ _) (hY a).2)).and ((eventually_countable_forall.2 fun j => finite (hG j).1 (hG j).2.1).and
      (eventually_countable_forall.2 fun a => (eventually_on (X a)).and (eventually_on (X' a)))))
  obtain ⟨T, spare, d⟩ : ∃ T, Spare ρ T ∧ Disjoint (ρ.sites ∪ T) (S \ ρ.sites) :=
    let ⟨u, i, _⟩ := Site.exists_new ℕ (ρ.countable.union cS); ⟨_, ⟨Set.countable_range u, Set.infinite_range_of_injective i, by grind⟩, by grind⟩
  have cR := ρ.countable.union spare.countable
  let B : Class Ω := On (ρ.sites ∪ T)ᶜ ⊓ (A ⊓ bounded ρ)
  have le : B ≤ read ρ T := fun _ _ _ ⟨o, _, _, Z, _, r, _⟩ => ⟨o, Z, r⟩
  have copy {ι : Type} [Finite ι] {C : Ω.Sub ι} {g : Equiv.Perm Site} (f : ∀ s ∈ ρ.sites, g s = s) (b : A C ∧ ρ.Bounded C) := b.imp (stable f) (bounded_perm f)
  have move {ι : Type} [Finite ι] {Z C : Ω.Sub ι} (o : On (ρ.sites ∪ T)ᶜ Z) (b : A C ∧ ρ.Bounded C) : ∃ g, perm g Z = Z ∧ B (perm g C) := by
    obtain ⟨U, l, u, o⟩ := On.exists_countable o
    obtain ⟨g, f, k⟩ := exists_freshPerm (ρ.countable.union u) (eventually_on_off _ spare.countable C)
    replace b := copy (fun t m => f t (.inl m)) b
    have := spare.disjoint
    exact ⟨g, On.fixed o fun t m => f t (.inr m), On.mono (On.inter k b.2.1) (by grind), b⟩
  replace compl {ι : Type} [Finite ι] {Z : Ω.Sub ι} (z : B Z) : ∃ C, B C ∧ IsCompl Z C := by
    obtain ⟨C, b, i⟩ := compl z.2
    obtain ⟨g, e, b⟩ := move z.1 b
    exact ⟨_, b, .of_eq (by simpa [e] using congr(perm g $i.inf_eq_bot)) (by simpa [e] using congr(perm g $i.sup_eq_top))⟩
  obtain ⟨k, sub, old⟩ := exists_skeleton (B := B) cR (cS.mono Set.sdiff_subset) d compl (fun f b => ⟨(spare.actions.perm_mem f (le b)).1, copy (fun t m => f t (.inl m)) b.2⟩)
    (fun a => Class.closure_iff.2 fun ε p => by
      obtain ⟨C, b, near⟩ := Metric.mem_closure_iff.1 (hY a).2 ε p
      obtain ⟨U, l, -, o⟩ := oY a
      obtain ⟨g, e, b⟩ := move (On.compl o (d.mono_right l)) b
      exact ⟨_, b, by rwa [← e, Emb.dist_eq]⟩) oY
  have oX' a : On (S \ ρ.sites) (X' a) := On.inter (oX a).2 (hX a).2.1.2.1
  obtain ⟨π, hπ, ker⟩ : ∃ π : ∀ a, Ω.Map (o a) (o a), (∀ a, B.HasMap (π a) ∧ (1 - π a).comp (1 - π a) = 1 - π a) ∧ ∀ a, (π a).ker = X' a := by
    have x a : B (X' a) := ⟨On.compl (oX' a) d, (hX a).2.1⟩
    choose C b i using fun a => compl (x a)
    exact ⟨fun a => projAlong (i a).symm, fun a => ⟨hasMap_projAlong _ (b a) (x a), by ext1; simp [-map_sub]⟩, by simp⟩
  have readG j : read ρ T (G j) := let ⟨_, l, _, o⟩ := oG j; ⟨On.compl o (d.mono_right l), (hG j).2.2.2.imp fun _ => And.left⟩
  obtain ⟨a, ha, graph⟩ : ∃ a : ∀ j, Ω.Map (s j) (t j), (∀ j, (read ρ T).HasMap (a j) ∧ ∃ U ⊆ k.S, U.Finite ∧ On U (a j).graph) ∧
      ∀ j, (G j).map .fst = ⊤ → (a j).graph = G j := by
    simp only [← forall_and]; refine (Classical.skolem (p := fun j (a : Ω.Map (s j) (t j)) => ((read ρ T).HasMap a ∧ ∃ U ⊆ k.S, U.Finite ∧ On U a.graph) ∧
      ((G j).map .fst = ⊤ → a.graph = G j))).1 fun j => ?_
    by_cases h : (G j).map .fst = ⊤
    · obtain ⟨a, e⟩ := exists_graph_of_rk h (hG j).2.2.1.le
      exact ⟨a, by rw [Class.HasMap, e]; exact ⟨readG j, (oG j).imp fun _ h => ⟨h.1.trans sub, h.2⟩⟩, fun _ => e⟩
    · exact ⟨0, ⟨.zero, ∅, by simp, by simp, Class.HasMap.zero⟩, fun e => (h e).elim⟩
  let op := Sum.elim k.oper fun a => BundledOperator.mk (π a)
  have mem : ∀ j, B (op j).a.graph := Sum.rec (fun _ => (k.spec ..).1) fun a => (hπ a).1
  choose Z b C rel meas sum bound using fun j => exists_losses W (mem j).2.2 .fst
  choose ZG relG l lG gen int using fun j => (hG j).2.2.2
  obtain ⟨u, main, bound, rank, lG⟩ := exists_seq (l := ρ.l) <| (Filter.eventually_comap.1 <|
    (k.eventually_emb spare.actions le a ha π fun a => ⟨(hπ a).1, (hπ a).2, ker a ▸ old (hX a).1 (oX' a)⟩).and <|
    (eventually_countable_forall.2 fun j => spare.tendsto_test (mem j).1 (rel j) .fst).and <|
    (eventually_countable_forall.2 fun a => spare.lim_eq_of_actsAsBaseSubspace (On.compl (oX' a) d) (On.compl (On.inter (oX a).1 (hX a).2.2.1) d) (hX a).2.2).and <|
    eventually_countable_forall.2 fun j => (spare.tendsto_test (readG j).1 (relG j) .fst).and <| (spare.actions.rk_eq (Class.map _ (f := .fst) (readG j))).and <|
      spare.actions.le_comap (readG j) (Class.map _ (f := .fst) (readG j)) (map_le_iff.1 le_rfl)).and <|
    (eventually_countable_forall.2 fun j => eventually_seqs (bound j)).and <|
    (eventually_countable_forall.2 fun j => tendsto_seqs (ρ.tendsto_rank (ρ.map .fst (rel j)))).and <|
    eventually_countable_forall.2 fun j => tendsto_seqs (f := id) (lG j)
  obtain ⟨c, Φ, c0, mΦ, total, fatou⟩ := exists_fatou _ (fun j n => b j (u n)) C (fun _ _ => meas _ _) fun _ _ => sum _ _
  refine ⟨_, _, k, (c <| .inl ·), Φ, fun _ => c0 _, mΦ, total, fun p => ?_⟩
  have law := placeLaw_power W p (θ := 1)
  filter_upwards [law.ae_ord_pos, law.ae_of (ae_all_iff.2 int), ae_all_iff.2 fun j =>
    let ⟨_, h⟩ := Filter.eventually_atTop.1 (bound j)
    (ae_all_iff.2 fun n => ae_all_iff.2 fun l => h n l p).mono fun _ h => Filter.eventually_atTop.2 ⟨_, h⟩] with v pos int bound C top lt
  obtain ⟨𝒰, t, l𝒰, lim, small⟩ := fatou p v
  obtain ⟨w, rfl, eV, rfl, rfl⟩ := spare.exists_limiting u (V := Planes.power W p 1) (.power W p one_pos) pos l𝒰
  obtain ⟨main, tests, olds, obj598⟩ := main w rfl
  obtain ⟨V, σ, loss, fixed, special⟩ := main c C c0 top (lt_of_le_of_lt (le_trans (ENNReal.tsum_le_tsum fun j => mul_le_mul_right (iSup₂_le fun θ q => by
    have := ENNReal.tendsto_ofReal ((((rank j).mono_left l𝒰).sub (tests j θ q)).const_mul θ)
    rw [Lin.Map.graph_total, rk_top, eV] at this
    exact le_of_tendsto_of_tendsto this (lim j) (l𝒰 ((bound j).mono fun _ h => h θ))) _) small) lt)
  have integral j (m : (p, w.v) ∈ P j) : (a j).graph = G j ∧ poleLen (w.lim (rep ρ T (G j))) = 0 := by
    obtain ⟨t, r, l⟩ := obj598 j
    have z : poleLen (w.lim (rep ρ T (G j))) = 0 := le_zero_iff.1 (iSup₂_le fun θ q => by
      simp [tendsto_nhds_unique (eV ▸ t θ q) (((int j p m θ q).comp (lG j)).mono_left l𝒰)])
    refine ⟨graph j (eq_of_le_of_rk_le le_top (le_trans ?_ ((rk_mono (map_le_iff.2 l)).trans r.le))), z⟩
    exact rk_top.trans_le (rk_top.ge.trans (rk_mono (map_fst_of_poleLen (z.trans_ne ENNReal.zero_ne_top)).ge))
  obtain ⟨G', z, special⟩ := special {j | (p, w.v) ∈ P j} fun j m => (integral j m).1.symm ▸ (integral j m).2
  rw [funext fun j : {j | (p, w.v) ∈ P j} => (integral j j.2).1] at special
  refine ⟨⟨V.Ω, σ, G', z, special⟩, ⟨V.emb.toPoint.comp w.world, fun f Z θ q => (V.test_eq f _ q).trans (eV ▸ w.test_eq_testAt f Z q), fun a => ?_⟩, loss⟩
  have := fixed a
  rw [ker, show spare.actions.x w (X' a) = _ from olds a] at this
  exact this (w.world.on (On.compl (On.inter (oX a).1 (hX a).2.2.1) d))

theorem exists_valuations : ∃ V : Valuations W (.gen Y) G P, ∀ x h, OverPlace W G X X' x (V.point x h) := by
  obtain ⟨_, _, k, c, Φ, c0, meas, total, h⟩ := exists_points W ρ Y G P X X' A stable compl hY hG hX
  obtain ⟨η, η0, sum⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero RayPrime
  let good := {x : PrimePlace L | ∃ y : IntegralPoint (.gen Y) G {j | x ∈ P j}, OverPlace W G X X' x y ∧ ∀ j, c j * k.loss y.emb.toPPoint j ≤ Φ x.1 x.2 + η x.1}
  choose y base loss using fun x (m : x ∈ good) => m
  refine ⟨⟨good, fun p => ?_, y, fun {_ _ _ _ Z} f θ ε z p q => ?_⟩, base⟩
  · filter_upwards [h p, ae_lt_top (meas p) (ENNReal.ne_top_of_tsum_ne_top total p)] with v h l
    exact h _ (by finiteness) (ENNReal.lt_add_right l.ne (by simpa using (η0 p).ne'))
  obtain ⟨j, le⟩ := k.exists_index f z (half_pos q)
  have n : c j * ENNReal.ofReal (θ * (ε / 2)) ≠ 0 := mul_ne_zero (by simpa using c0 j) (by positivity)
  have lim := ENNReal.Tendsto.div_const ((ENNReal.tendsto_cofinite_zero_of_tsum_ne_top total).add (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top sum.ne_top)) (.inr n)
  rw [add_zero, ENNReal.zero_div] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun r => ?_
  have := (placeLaw_power W r (θ := 1)).isProbability
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div ((meas r).add_const (η r)).aemeasurable n (by finiteness)).trans (by simp [lintegral_add_right]))
  rintro v ⟨m, l⟩
  refine le_trans (mul_le_mul_right (le_trans ?_ (le _ θ p)) _) (loss _ m j)
  gcongr; change _ ≤ _ - test θ f ((y _ m).emb Z) - _; linarith

end RankTwoForms.Eigen
