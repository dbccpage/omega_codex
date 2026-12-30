import Gln.GaussianModel.Foundations.Motives.GaloisCurves.PlaceLimits
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Periods
import Gln.GaussianModel.Foundations.Motives.Crossings.Strips

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Places Rules MeasureTheory Filter Topology Set TopologicalSpace
open Integers (placesOver log_prime_pos prime_pos)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z : Flow} {D' : PrimeDivisors L' Nat.Primes} (M : FullCurve D' Z)

theorem isSeparable_of_le {α β γ : Type*} [PseudoMetricSpace β] [PseudoMetricSpace γ] [SecondCountableTopology γ] {f : α → β} (g : α → γ)
    (h : ∀ a b, dist (f a) (f b) ≤ dist (g a) (g b)) : IsSeparable (range f) :=
  letI := PseudoMetricSpace.induced g inferInstance
  have : SecondCountableTopology α := secondCountableTopology_induced _ _ g
  isSeparable_range (LipschitzWith.mk_one h).continuous

theorem isSeparable_K (w : ℕ) : IsSeparable (range fun ψ : {ψ : Z → ℝ // IsOpenProfile ψ ∧ mass ψ < w} => M.K w ψ) := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  refine isSeparable_of_le (fun ψ => ψ.2.1.profile.integrable.toL1) fun φ ψ => (M.dist_K_le φ.2.1 ψ.2.1 φ.2.2 ψ.2.2).trans ?_
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
  exact div_le_self (integral_nonneg fun _ => abs_nonneg _) (Nat.one_le_cast.2 (Nat.cast_pos.1 ((mass_nonneg φ.2.1.profile).trans_lt φ.2.2)))

omit [Sheaves L] [Places L] in
theorem isSeparable_chain {T : ℝ → L.Sub Unit} (a : Antitone T) : IsSeparable (range T) := isSeparable_of_le (rk ∘ T) fun s t => by
  obtain l | l := le_total s t
  · rw [dist_comm, dist_of_le (a l)]; exact le_abs_self _
  · rw [dist_of_le (a l), dist_comm]; exact le_abs_self _

theorem comass_le_of_finite {ψ : Z → ℝ} (o : IsOpenProfile ψ) {c : ℝ} (h : ∀ φ, IsOpenProfile φ → M.energy φ ≠ ⊤ → φ ≤ ψ → comass φ ≤ c) : comass ψ ≤ c := by
  refine le_of_forall_sub_le fun ε e => ?_
  obtain ⟨φ, w, -, l⟩ := o.exists_within e
  choose χ p c f m using fun n : ℕ => M.exists_smooth w.isOpen w.continuous (Nat.one_div_pos_of_nat (n := n))
  refine l.le.trans (le_of_tendsto' (x := atTop) ?_ fun n => h _ (p n) (f n) fun z => (m n z).2.trans (w.le o z))
  refine tendsto_integral_of_dominated_convergence _ (fun n => (Z.continuous_exp.mul (c n)).aestronglyMeasurable)
    ((Z.continuous_exp.mul w.continuous).integrable_of_hasCompactSupport w.isOpen.compact.mul_left) (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (Z.exp_pos z).le ((p n).nonneg z))]; exact mul_le_mul_of_nonneg_left (m n z).2 (Z.exp_pos z).le
  · exact .const_mul _ (tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (φ z)) tendsto_const_nhds
      (fun n => (m n z).1) fun n => (m n z).2)

theorem measure_eq_of_le {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ S, IsClosed S → μ S ≤ ν S) : μ = ν :=
  Measure.eq_of_le_of_isProbabilityMeasure <| Measure.le_iff.2 fun S m => by
    rw [m.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ S)]
    exact iSup₂_le fun T l => iSup_le fun c => (h T c).trans (measure_mono l)

variable {M} {s : Span L' L} {D : PrimeDivisors L Nat.Primes} {S : Set (s.P.Sub Unit)} {K : ℕ → (Z → ℝ) → s.P.Sub Unit}

theorem Approaches.crosses {p v} {l : Ultrafilter L'.Place} (a : Approaches s D' D p S l v) (mem : ∀ w ψ, K w ψ ∈ S)
    (up : ∀ {w : ℕ} {ψ}, IsOpenProfile ψ → mass ψ < w → s.i (K w ψ) = M.K w ψ) (g : ∀ᶠ x in l, Crosses D' M.K p x (M.frob (p, x)) ∧ Separates M.K p x) :
    Separates (fun w ψ => s.j (K w ψ)) p v ∧ ∃ θ, Tendsto (fun x => M.frob (p, x)) l (𝓝 θ) ∧ Z.pos θ = Real.log p ∧ Crosses D (fun w ψ => s.j (K w ψ)) p v θ := by
  obtain ⟨θ, pos, (t : Tendsto (fun x => M.frob (p, x)) l _)⟩ := (Z.isCompact_preimage_pos (isCompact_singleton (x := Real.log p))).ultrafilter_le_nhds'
    (l.map fun x => M.frob (p, x)) (Ultrafilter.mem_map.2 (univ_mem' fun x => M.pos_frob (p, x)))
  refine ⟨fun w ξ φ ψ o o' m d i => a.sup (mem ..) (mem ..) (g.mono fun x h => ?_), θ, t, pos, fun w ψ α o o' m h h0 k => ?_⟩
  · rw [up o ((mass_mono o.profile (o.sup o').profile le_sup_left).trans_lt m), up o' ((mass_mono o'.profile (o.sup o').profile le_sup_right).trans_lt m)]
    exact h.2 w ξ φ ψ o o' m d i
  have m' : mass α < w := (mass_mono o'.profile (o.shift θ).profile fun z => (le_or_gt (α z) 0).elim (·.trans (o.nonneg _)) fun q =>
    (le_add_of_nonneg_right (div_pos h0 (Z.exp_pos z)).le).trans (k z q)).trans_lt (by simpa)
  have e u := up (w := w) (o.shift u) (by simpa)
  refine a.redLE (F := fun x => K w (Z.shift (θ * (M.frob (p, x))⁻¹) ψ)) (mem ..) (mem ..) (s.i.isometry.tendsto_nhds_iff.2 ?_)
    (div_pos (mul_pos h0 (log_prime_pos p)) (prime_pos p)) (g.mono fun x g => ?_)
  · simpa [Function.comp_def, e, up o m] using ((M.uniformContinuous_K o m).continuous.tendsto _).comp (t.inv.const_mul θ)
  · rw [e, up o' m']; exact g.1 w _ α (o.shift _) o' (by simpa) h h0 (by simpa [Flow.shift, mul_assoc] using k)

variable (M D)

open Classical in
theorem exists_copy : ∃ S : Set (L'.Sub Unit), IsSeparable S ∧ (∀ {w : ℕ} {ψ}, IsOpenProfile ψ → mass ψ < w → M.K w ψ ∈ S) ∧
    ∀ s : Span L' L, (∀ Y ∈ S, s.i (s.inv Y) = Y) → (∀ p, ∃ U, s.i.div U = D'.div p ∧ s.j.div U = D.div p) →
    ∀ θ : Integers.PrimePlace L → Z, Measurable θ → (∀ x, Z.pos (θ x) = Real.log x.1) →
    (∀ p, ∀ᵐ v ∂placesOver D p, IsPeriod (fun w ψ => s.j (s.inv (M.K w ψ))) v (θ (p, v))) → ∃ C : FullCurve D Z,
      C.good = M.good ∧ C.frob = θ ∧ C.energy = M.energy ∧ ∀ w ψ, C.K w ψ = s.j (if IsOpenProfile ψ ∧ mass ψ < w then s.inv (M.K w ψ) else ⊤) := by
  choose! T anti const rank chain using M.chain_all
  let A := (⋃ w : ℕ, range fun ψ : {ψ : Z → ℝ // IsOpenProfile ψ ∧ mass ψ < w} => M.K w ψ) ∪ ⋃ p ∈ M.good, ⋃ w > 0, range (T p w)
  have sep : IsSeparable A := .union (.iUnion (isSeparable_K M)) (.iUnion fun p => .iUnion fun g => .iUnion fun w => .iUnion fun n => isSeparable_chain (anti p g w n))
  have memK {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : M.K w ψ ∈ A := .inl (mem_iUnion.2 ⟨w, ⟨ψ, o, m⟩, rfl⟩)
  have memT {p w} (g : p ∈ M.good) (n : 0 < w) a : T p w a ∈ A := .inr (mem_biUnion g (mem_biUnion n ⟨a, rfl⟩))
  refine ⟨A, sep, memK, fun s dom div θ meas pos per => ?_⟩
  let K (w : ℕ) ψ := if IsOpenProfile ψ ∧ mass ψ < w then s.inv (M.K w ψ) else ⊤
  let S : Set (s.P.Sub Unit) := {⊤} ∪ (s.i ·) ⁻¹' A
  replace sep : IsSeparable S := (countable_singleton _).isSeparable.union (s.i.isometry.isEmbedding.isSeparable_preimage sep)
  have eq {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : K w ψ = s.inv (M.K w ψ) := ite_eq_left ⟨o, m⟩
  have up {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : s.i (K w ψ) = M.K w ψ := eq o m ▸ dom _ (memK o m)
  have mem (w : ℕ) ψ : K w ψ ∈ S := if h : IsOpenProfile ψ ∧ mass ψ < w then .inr (by rw [mem_preimage, up h.1 h.2]; exact memK h.1 h.2) else .inl (ite_eq_right h)
  have mem' {p w} (g : p ∈ M.good) (n : 0 < w) a : s.inv (T p w a) ∈ S := .inr (by rw [mem_preimage, dom _ (memT g n a)]; exact memT g n a)
  obtain ⟨sites, count, on⟩ := exists_on_of_separable sep
  have rk_K {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : rk (s.j (K w ψ)) = 1 - mass ψ / w := by simpa [← up o m] using M.rk_K o m
  have bdl {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : Bdl (K w ψ) ↔ M.energy ψ ≠ ⊤ := by rw [← M.bdl_K o m, ← up o m, Ext.bdl_iff]
  have good {p} (g : p ∈ M.good) := (M.crossing_all p g).and (M.apart_all p g)
  have key p : ∀ᵐ v ∂placesOver D p, ∀ l : Ultrafilter L'.Place, (∀ᶠ x in l, Crosses D' M.K p x (M.frob (p, x)) ∧ Separates M.K p x) → Approaches s D' D p S l v →
      Separates (fun w ψ => s.j (K w ψ)) p v ∧ Tendsto (fun x => M.frob (p, x)) l (𝓝 (θ (p, v))) ∧ Crosses D (fun w ψ => s.j (K w ψ)) p v (θ (p, v)) := by
    filter_upwards [per p] with v h l g a
    obtain ⟨b, u, t, e, c⟩ := a.crosses mem up g
    obtain rfl := b.eq_frob (u := θ (p, v)) rk_K c (by rw [pos, e]) fun w ψ o m => by simpa only [eq o m, eq (w := w) (o.shift _) (by simpa)] using h w ψ o m
    exact ⟨b, t, c⟩
  have law {p} (g : p ∈ M.good) : ProbabilityTheory.IdentDistrib (fun x => M.frob (p, x)) (fun v => θ (p, v)) (placesOver D' p) (placesOver D p) := by
    have m : Measurable fun x => M.frob (p, x) := M.measurable_frob.comp measurable_prodMk_left
    have m' : Measurable fun v => θ (p, v) := meas.comp measurable_prodMk_left
    refine ⟨m.aemeasurable, m'.aemeasurable, measure_eq_of_le fun B c => ?_⟩
    obtain ⟨E, -, l, h⟩ := exists_approaches sep (div p) ((fun x => M.frob (p, x)) ⁻¹' B ∩ {x | Crosses D' M.K p x (M.frob (p, x)) ∧ Separates M.K p x})
    rw [Measure.map_apply m c.measurableSet, Measure.map_apply m' c.measurableSet]
    refine ((measure_inter_conull (good g)).ge.trans l).trans (measure_mono_ae ((key p).mono fun v k e => ?_))
    obtain ⟨l, i, a⟩ := h v e
    exact c.mem_of_tendsto (k l (inter_mem_iff.1 i).2 a).2.1 (inter_mem_iff.1 i).1
  have all {p} (g : p ∈ M.good) := (ae_approaches sep (div p) (good g)).and (key p)
  have K_sup {w : ℕ} {φ ψ} (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass (φ ⊔ ψ) < w) : s.j (K w (φ ⊔ ψ)) = s.j (K w φ) ⊓ s.j (K w ψ) := by
    rw [← Hom.map_inf, s.j.eq_iff, ← s.i.eq_iff, Hom.map_inf, up (o.sup o') m, up o ((mass_mono o.profile (o.sup o').profile le_sup_left).trans_lt m),
      up o' ((mass_mono o'.profile (o.sup o').profile le_sup_right).trans_lt m), M.K_sup o o' m]
  refine (fun chain_all => ⟨{ M with
    K_sup, chain_all
    frob := θ, measurable_frob := meas, pos_frob := pos, sites, countable := count, K w ψ := s.j (K w ψ), rk_K
    on_K w ψ := s.j.on_iff.2 (on _ (mem w ψ))
    bdl_K o m := s.j.bdl_iff.trans (bdl o m)
    ht_K o m e := by rw [← M.ht_K o m e, ← up o m, s.i.ht_eq ((bdl o m).2 e), s.j.ht_eq ((bdl o m).2 e)]
    slopes_K {w ψ X} o m b l := ?slopes
    crossing_all p g := (all g).mono fun v ⟨⟨l, a, b⟩, h⟩ => (h l a b).2.2
    crossing p g := (all g).mono fun v ⟨⟨l, a, b⟩, h⟩ w ψ α o o' _ => (h l a b).2.2 w ψ α o o'
    apart_all p g := (all g).mono fun v ⟨⟨l, a, b⟩, h⟩ => (h l a b).1
    apart p g := (all g).mono fun v ⟨⟨l, a, b⟩, h⟩ w => FullCurveStrips.apart (K := fun ψ => s.j (K w ψ)) rk_K K_sup ((h l a b).1 w)
    conj_frob p g u := ((law g).comp (u := (u * · * u⁻¹)) (by fun_prop)).map_eq.symm.trans ((M.conj_frob p g u).trans (law g).map_eq)
    equidistributed f c k := ?equi
    chain p g w n := (chain_all p g w n).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun _ => FullCurveStrips.vanishes⟩
    one_class p g := (M.one_class p g).imp fun u => (law g).ae_snd ?conj }, rfl, rfl, rfl, fun _ _ => rfl⟩) fun p g w n => ?chain
  case slopes =>
    obtain z | z := (rk_nonneg X).eq_or_lt
    · simpa [← z] using Degrees.ht_nonneg b
    refine (le_div_iff₀ z).1 (comass_le_of_finite M o fun φ o' e k => (le_div_iff₀ z).2 ?_)
    have m' := (mass_mono o'.profile o.profile k).trans_lt m
    simpa [neg_add_eq_sub] using s.keeps (D := 0) (w := comass φ) (m := 0) Bdl.bot ((bdl o' m').2 e) bot_le
      (fun Y y _ l => by simpa [s.i.ht_eq y] using M.slopes_K o' m' (s.i.bdl_iff.2 y) (up o' m' ▸ s.i.mono l)) X b (by simp)
      (l.trans (s.j.mono (s.i.le_iff.1 (by rw [up o m, up o' m']; exact M.K_anti o' o m k))))
  case equi =>
    obtain ⟨b, low⟩ := (k.image Z.continuous_pos).bddBelow
    obtain ⟨B, bad⟩ := (M.eventually_good.image fun p : Nat.Primes => Real.log p).bddAbove
    refine (M.equidistributed f c k).congr' ((eventually_gt_atTop (B - b)).mono fun t l => tsum_congr fun p => congrArg _ ?_)
    by_cases g : p ∈ M.good
    · exact ((law g).comp (u := fun z => f (Z.real (-t) * z)) (by fun_prop)).integral_eq
    have z {u} (e : Z.pos u = Real.log p) : f (Z.real (-t) * u) = 0 := image_eq_zero_of_notMem_tsupport fun m => by
      have := low ⟨_, m, rfl⟩; simp [e] at this; linarith [bad ⟨p, g, rfl⟩]
    simp [z (pos (p, _)), z (M.pos_frob (p, _))]
  case chain =>
    have e a := dom _ (memT g n a)
    refine ⟨fun a => s.j (s.inv (T p w a)), fun a b l => s.j.mono (s.i.le_iff.1 (by rw [e, e]; exact anti p g w n l)),
      fun a => ⟨s.j.neutral_iff.2 (s.i.neutral_iff.1 (by rw [e]; exact (const p g w n a).1)), s.j.on_iff.2 (on _ (mem' g n a))⟩,
      fun a m => by rw [← rank p g w n a m, s.j.rk_eq, ← s.i.rk_eq, e], ?_⟩
    filter_upwards [ae_approaches sep (div p) (chain p g w n)] with v ⟨l, H, A⟩ a h ξ α o m h0 k i
    exact A.redLE (mem' g n a) (mem ..) tendsto_const_nhds (mul_pos (sub_pos.2 i.1) (Real.exp_pos _)) (H.mono fun x H => by rw [e, up o m]; exact H a h ξ α o m h0 k i)
  case conj =>
    obtain ⟨C, c, e⟩ := isSigmaCompact_range (f := fun z : Z => z * u * z⁻¹) (by fun_prop)
    simpa [e, range] using MeasurableSet.iUnion fun n => (c n).measurableSet

end GaussianFoundations.Motives.GaloisCurveConstruction
