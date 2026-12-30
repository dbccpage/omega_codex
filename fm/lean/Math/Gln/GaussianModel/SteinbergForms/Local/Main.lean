import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.GroundFieldCounts
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.AlgebraicDirectionLines
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.TwoLegs
import Gln.GaussianModel.SteinbergForms.Local.GoodPoints
import Gln.GaussianModel.SteinbergForms.Local.GenericDirectionRank
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.GenericPlaces.Main

noncomputable section

namespace SteinbergForms.Local
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Set Theta Sections Sheets Choice MeasureTheory
open scoped Topology MatrixGroups
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Shtuka Roots)

variable [Datum] [SteinbergRankThree.Datum] {k : Lin} [Tensor k]

theorem exists_countable_dense_tests (small : RankTwoForms.IsPart (⊤ : SubField k)) : ∃ 𝒯 : Set (Test k CM.Label Address), 𝒯.Countable ∧ Test.Dense 𝒯 :=
  have := Cyclic.countable D; Test.exists_dense _ _ fun _ c => by simpa using small.isSeparable_on c Unit

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] (C : TrueCover O) [C.Large] (S : O.Stretch) (𝒱 : Ultrafilter ℕ)

section
variable {C} {i : SitedFieldEmbedding k (LegField C.N)}

theorem sameTests_family_normOneGroup {c : Choice} {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] {I : Type} {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {j z}
    (h : HaveSameType (C.farLegs.emb.comp i) j C.tameFamily (c.family V (fun _ => 1) z)) (g : NormOneGroup D (Away {c.𝔭.place})) :
    HaveSameType (C.farLegs.emb.comp i) j C.tameFamily (c.family V (fun _ => g.1) z) := fun T => by
  obtain ⟨G, e⟩ := c.𝔭.removed.sl.surjective (g, 1)
  have a : c.away G.1 = g.1 := congr(($e).1.1)
  have b : c.mat G.1 = 1 := by rw [mat, MonoidHom.comp_apply, show c.𝔭.full.glAt G.1 = 1 from Units.ext congr((($e).2 ()).1), map_one]
  have f : c.family V (fun _ => g.1) z = fun l => c.family V (fun _ => 1) z (G.1 * l.1, l.2) := funext fun l => by
    simp only [Choice.family, Sections.family, label, map_mul, a, b, c.ratio_eq_one G.2, one_mul]
  rw [f, ← T.count_relabel j, ← h, count_generic, count_generic, ← genericCount_relabel C (g := G.1) (by simp [CM.det])]; rfl

theorem sameType_farValue [Complete k] [IsRich k] {Ω k₀ : Lin} [Tensor Ω] [Complete Ω] [Tensor k₀] {j : SitedFieldEmbedding k Ω} {x} (h : HaveSameType (C.farLegs.emb.comp i) j C.tameFamily x)
    {u : SitedFieldEmbedding k₀ k} {v : SitedFieldEmbedding k₀ (constants O.L).lin} (e : i.comp u = (Legs.const C.N).comp v) : (∃ d c, ∀ (p : Pattern k₀ Address) l, (p.map (j.comp u)).Regular (x l) d c) ∧
      SameType ((C.farLegs.emb.comp i).transfer j) (fun q : Pattern k₀ Address × CM.Label => C.farValue ((q.1.push Subtype.val).map v) q.2)
        fun q => (q.1.map (j.comp u)).value (x q.2) := by
  obtain ⟨d, c, r⟩ := C.regular_farFamily
  have f (p : Pattern k₀ Address) : (((p.push Subtype.val).map v).map (Legs.const C.N)).map C.farLegs.emb = ((p.map u).map (C.farLegs.emb.comp i)).push Subtype.val :=
    congr(((p.push Subtype.val).map $e.symm).map C.farLegs.emb)
  replace r (p : Pattern k₀ Address) (l) : ((p.map u).map (C.farLegs.emb.comp i)).Regular (C.tameFamily l) d c := (Pattern.regular_push ..).1 (f p ▸ r _ l)
  refine ⟨⟨d, c, fun p l => h.regular (r p l)⟩, ?_⟩
  simp only [← C.value_farFamily, f, Pattern.value_push]
  exact h.sameType (fun q : Pattern k₀ Address × CM.Label => q.1.map u) Prod.snd fun q => ⟨d, c, r ..⟩

end

theorem exists_good (small : RankTwoForms.IsPart (⊤ : SubField k)) (i : SitedFieldEmbedding k (LegField C.N)) {u : k.Sub Unit → O.L.Sub Unit} (first : ∀ X, C.N.field (u X) ∧ i X = (legs C.N).fst (u X)) :
    ∀ᶠ 𝔊 in generalGround S 𝒱, ∀ {c : Choice}, c.Under 𝔊 → ∀ {j : SitedFieldEmbedding k 𝔊.K}, (∀ X, j X = 𝔊.leg C.N (u X)) → ∀ {𝒰 : Ultrafilter ℕ}, (𝒰 : Filter ℕ) ≤ atTop →
      ∀ (V : ValuedPow 𝒰 1 𝔊.K), ∀ z ∈ offGraphs n, ∀ U ∈ Kummer.near z, ∃ y : ℕ → Shtuka Cl n, range y ⊆ U ∧ Tame (range y) ∧
        ∀ g : NormOneGroup D (Away {c.𝔭.place}), HaveSameType (C.farLegs.emb.comp i) ((V.diag one_pos).comp j) C.tameFamily (c.family V (fun _ => g.1) y) := by
  obtain ⟨𝒯, count, dense⟩ := exists_countable_dense_tests small
  filter_upwards [(eventually_countable_ball count).2 fun T _ => eventually_farCount k C S 𝒱 (Y := fun _ a => u (T.mark a)) continuous_const fun _ _ => (first _).1]
    with 𝔊 h c under j e 𝒰 free V z m U near
  refine ((c.tame _).exists_good c.continuous_label (continuous_tameFamily C i) count dense (j := j) (g := 1) (fun T t => ?_) free V m near).imp
    fun y => .imp_right (.imp_right sameTests_family_normOneGroup)
  have gen := count_generic T C i
  have far : Tendsto (fun B => modulus (c.adele B)) (deep n) atTop := by
    simpa only [modulus_adele] using! (tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, .of_forall fun B : GL (Fin n) ℚ_[ℓ] => norm_pos_iff.2 B.det_ne_zero⟩).inv_tendsto_nhdsGT_zero
  have graph (B α) : (c.tame _).graphRank ((T.map j).flat c.label) (fun b => 1 * (c.label (T.label b)).1) (fun b => (c.label (T.label b)).2.1)
      (fun b => (c.label (T.label b)).2.2.1.exp) B α = 1 - c.farCount T (c.adele B) α fun a => 𝔊.leg C.N (u (T.mark a)) := by
    simp only [farCount_adele, sub_sub_cancel, ← e, label, one_mul, Real.exp_log (c.ratio_pos _)]
    unfold graphRank farRank rank; rfl
  refine (c.tame _).continuation _ _ _ (fun _ => Real.exp_pos _) ?_ (fun s l => ?_) (sub_nonneg.2 (T.count_le_one ..))
  · filter_upwards [far.eventually (eventually_big T)] with B big α z
    exact (graph B α).trans_le (sub_le_sub_left (gen.trans_le (under.le_farCount T C (fun _ => (first _).1) (big _ rfl)
      (C.genericCount_le_count (T := T.toFar (i <| T.mark ·)) (fun _ => first _) (big _ rfl)) z)) 1)
  choose z pair using fun B => (C.W.artin CM.baseFieldEmbedding₂).surjective (CM.det (c.adele B)⁻¹)
  have : Tendsto z (deep n) (remote C.Z) := tendsto_comap_iff.2 (Real.tendsto_exp_comp_atTop.1 (far.congr fun B => modulus_of_pair (C.mem_pairs.2 (pair B))))
  filter_upwards [this.eventually (h T t under T id (B := (i <| T.mark ·)) (fun a => (first _).2 ▸ Tends.fst tendsto_id (first _).1) (1 - s) (by linarith))] with B h
  exact (h _ (C.mem_pairs.2 (pair B))).imp fun α => .imp_right fun l => (lt_sub_comm.1 l).trans_eq (graph B α).symm

variable [MeasurableSpace SL(n, ℚ_[ℓ])] [BorelSpace SL(n, ℚ_[ℓ])] (μ : Measure SL(n, ℚ_[ℓ])) [μ.IsHaarMeasure] (o : Fin n)

omit [Tensor k] in
theorem Choice.ae_farCount (c : Choice) {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] (T : Test k CM.Label Address) (Y : Fin T.m → K.Sub Unit) (r : ℝ) :
    ∀ᵐ s ∂μ, ∀ B, (∀ b, 1 ≤ modulus (c.adele B * (T.label b).1)) → (∃ α ≠ 0, c.farCount T (c.adele B) α Y < r) → c.farCount T (c.adele B) (s.1 · o) Y < r := by
  obtain ⟨u, d⟩ := TopologicalSpace.exists_dense_seq (Full D)ˣ
  have this (B) : ∀ᵐ s ∂μ, (∀ b, 1 ≤ modulus (c.adele B * (T.label b).1)) → (∃ α ≠ 0, c.farCount T (c.adele B) α Y < r) → c.farCount T (c.adele B) (s.1 · o) Y < r :=
    eventually_all.2 fun big => eventually_all.2 fun ⟨α, z, l⟩ => ((c.tame σ).ae_farRank _ _ _ big μ o z (sub_lt_comm.1 l)).mono fun _ => sub_lt_comm.1
  filter_upwards [ae_all_iff.2 fun i => this (c.mat (u i))] with s h B
  obtain ⟨i, m⟩ := d.mem_nhds (x := c.adele B) (eventually_all.2 fun b => (isOpen_integral.preimage
    (f := fun g => (B * c.mat (T.label b).1)⁻¹ * (c.mat g * c.mat (T.label b).1)) (by fun_prop)).mem_nhds (by simp [mul_assoc]))
  replace m (b) : (c.mat (c.adele B * (T.label b).1))⁻¹ * c.mat (c.adele (c.mat (u i)) * (T.label b).1) ∈ Local.integral n := by simpa only [map_mul, mat_adele] using! m b
  have e (b) : modulus (c.adele (c.mat (u i)) * (T.label b).1) = modulus (c.adele B * (T.label b).1) := by
    rw [← c.ratio_div, ← c.ratio_div, ← mul_inv_cancel_left (c.mat (c.adele B * (T.label b).1)) (c.mat (_ * _)), Units.val_mul, Matrix.det_mul, norm_mul, norm_det_integral (m b)]
    simp only [map_mul, ratio_adele, mul_one]
  simpa only [farCount, e, (c.tame σ).farRank_congr _ _ _ m, map_mul c.away, away_adele] using h i

variable {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z} (le : N.field ≤ C.N.field)

theorem ae_count_mixed (T : Test k CM.Label Address) (f : Fin T.m → C.Mixed N) : ∀ᶠ 𝔊 in generalGround S 𝒱, ∀ {c : Choice}, c.Under 𝔊 → ∀ᵐ s ∂μ,
    ∀ {𝒦} {P : Power 𝔊.K 𝒦} {F : Fibre P} (t : F.TwoLegs C le) {x}, c.OnLine o s.toGL 1 F x →
      (T.config x).count (fun a => t.emb (f a).value) = C.genericCount (T.toFar (f · |>.value)) := by
  filter_upwards [eventually_farCount k C S 𝒱 (continuous_pi fun a => (f a).continuous_eval le) fun z a => (f a).eval_mem le z] with 𝔊 h c under
  obtain ⟨z, pair⟩ := (C.W.artin CM.baseFieldEmbedding₂).surjective (CM.det (c.adele (stretch o ℓ))⁻¹)
  replace pair := C.mem_pairs.2 pair
  have pos : C.Z.pos z = Real.log ℓ := by rw [← Real.log_exp (C.Z.pos z), ← modulus_of_pair pair, modulus_adele, det_stretch o (NeZero.ne _)]; simp
  filter_upwards [ae_all_iff.2 fun q : ℚ × ℚ × ℕ => c.ae_farCount μ o (T.reorder (T.loweredOrder q.1)) (fun a => 𝔊.leg C.N ((f a).eval (z ^ q.2.2))) q.2.1] with s ae 𝒦 P F t x line
  replace pair (j : ℕ) : (z ^ j, (c.adele (s.toGL * stretch o (ℓ ^ j) * 1))⁻¹) ∈ C.pairs := by
    have : CM.det (c.adele s.toGL) = 1 := by
      rw [show c.adele s.toGL = (c.𝔭.full.sl ⟨(contra s.toGL).1, by simp [det_contra]⟩).1 from congrArg c.𝔭.full.gl (Units.ext rfl)]; simp [-Split.val_sl, CM.det]
    simpa [TrueCover.mem_pairs, stretch_pow, this] using pow_mem pair j
  obtain ⟨𝒥, idem⟩ := Closure.exists_idempotent
  have far := idem.remote (z := z) (pos ▸ Real.log_pos SteinbergRankThree.Bop.one_lt)
  choose Y X mem e near using fun a => t.exists_mixed idem pos (f a)
  replace near := Finset.sum_const_zero (M := ℝ) ▸ tendsto_finsetSum .univ fun a _ => near a
  have cont (U) : Tendsto (fun η => C.genericCount ((T.reorder (T.loweredOrder η)).toFar (f · |>.value))) (𝓝[U] 0) (𝓝 (C.genericCount (T.toFar (f · |>.value)))) :=
    (C.continuous_reorder (T.toFar (f · |>.value))).tendsto T.order |>.comp (T.tendsto_perturbedOrder U)
  simp only [e]
  refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_) <;> obtain ⟨r, a, l⟩ := exists_rat_btwn l <;> obtain ⟨r', gap, b⟩ := exists_between l
  · obtain ⟨δ, p, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((line.lt_graph T (f · |>.mat) Y mem b).and ((cont _).eventually_lt_const a))
    obtain ⟨η, m⟩ := exists_rat_btwn p.out
    obtain ⟨j, low, up, big, d⟩ := (((H m).1.filter_mono idem.free).and ((far.eventually (h under (T.reorder (T.loweredOrder η)) id (f · |>.tends le) r (H m).2)).and
      ((((c.tendsto_modulus o s.toGL 1).eventually (eventually_big T)).filter_mono idem.free).and (near.eventually_lt_const (sub_pos.2 gap))))).exists
    exact ((low _).trans (add_lt_add (ae (η, r, j) _ (big _ rfl) (up _ (pair j))) d)).ne (by ring)
  obtain ⟨η, up, l⟩ := ((line.graph_lt T (f · |>.mat) Y t.lines mem a).and ((cont _).eventually_const_lt b)).exists
  obtain ⟨j, up, low, d⟩ := ((up.filter_mono idem.free).and ((far.eventually
    (under.eventually_le (T.reorder (T.loweredOrder η)) C (fun z a => (f a).eval_mem le z) (f · |>.tends le) l)).and (near.eventually_lt_const (sub_pos.2 gap)))).exists
  exact ((low _ (pair j) _ (column_ne o s.toGL)).trans_lt (up _)).not_gt (lt_sub_iff_add_lt'.1 d)

theorem ae_good (small : RankTwoForms.IsPart (⊤ : SubField k)) (i : SitedFieldEmbedding k (LegField C.N)) (mem : ∀ X : k.Sub Unit, C.legField le (i X)) :
    ∀ᶠ 𝔊 in generalGround S 𝒱, ∀ {c : Choice}, c.Under 𝔊 → ∀ᵐ s ∂μ, ∀ {𝒦} {P : Power 𝔊.K 𝒦} {F : Fibre P} (t : F.TwoLegs C le), Off (range F.pt) Roots.up →
      ∀ {j : SitedFieldEmbedding k P.V.K}, (∀ X : k.Sub Unit, j X = t.emb (i X)) → ∀ g : NormOneGroup D (Away {c.𝔭.place}),
        HaveSameType (C.farLegs.emb.comp i) j C.tameFamily (c.family P.V (fun _ => g.1) fun m => s.1 • Shtuka.diag o (F.pt m)) := by
  obtain ⟨𝒯, count, dense⟩ := exists_countable_dense_tests small
  have := count.to_subtype
  choose f near using fun (q : ℕ) X => TrueCover.Mixed.exists_near (mem X) (Nat.one_div_pos_of_nat (n := q))
  filter_upwards [eventually_countable_forall.2 fun T : 𝒯 × ℕ => ae_count_mixed C S 𝒱 μ o le T.1.1 (f T.2 <| T.1.1.mark ·)] with 𝔊 h c under
  filter_upwards [ae_all_iff.2 (h · under)] with s h 𝒦 P F t off j e
  refine sameTests_family_normOneGroup ?_
  simp only [show ∀ y, s.1 • Shtuka.diag o y = linePt o s.toGL 1 y by simp [linePt]]
  have line := c.onLine_family o s.toGL 1 off
  have semi : Family.Semi (c.family P.V (fun _ => 1) fun m => linePt o s.toGL 1 (F.pt m)) :=
    (c.tame _).semi_family P.V (fun _ => 1) (tame_fibre o s.toGL 1 off) c.continuous_label
  generalize c.family P.V _ _ = x at line semi
  have eq (T) (m : T ∈ 𝒯) : T.count (C.farLegs.emb.comp i) C.tameFamily = T.count j x := by
    have lim {Ω : Lin} [Tensor Ω] (τ : PartialFieldEmb (C.legField le) Ω) : Tendsto (fun q a => τ (f q (T.mark a)).value) atTop (𝓝 fun a => τ (i (T.mark a))) :=
      tendsto_pi_nhds.2 fun a => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun q => by rw [τ.dist_eq ((f ..).value_mem le) (mem _), dist_comm]; exact (near q _).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    simp only [SteinbergForms.Theta.Test.count, e]
    exact tendsto_nhds_unique ((((T.config C.tameFamily).continuous_count.tendsto _).comp (lim (C.farLegs.emb.toPartialFieldEmb _))).congr
      fun q => (count_tameFamily T C _).trans (h (⟨T, m⟩, q) t line).symm) (((T.config x).continuous_count.tendsto _).comp (lim t.emb))
  refine dense.haveSameType_of_count_le semi (continuous_tameFamily C i) (fun T m η p => (eq T m).trans_le (le_of_forall_pos_le_add fun ε q => ?_)) (eq · · |>.ge)
  simpa only [T.count_param, lower_zero] using (semi.count_le j T p q).self_of_nhds

end SteinbergForms.Local
