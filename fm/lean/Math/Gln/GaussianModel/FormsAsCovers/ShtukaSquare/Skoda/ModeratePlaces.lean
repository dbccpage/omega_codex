import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.FractionField
import Gln.GaussianModel.AllRanks.ModeratePlaces.BigUnits

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Place Grand.Volume Grand.Toric Filter Topology MeasureTheory
open GaussianFoundations.Laurent (Op Products UltraPower)
open QuaternionForms (Pt Entire pole v)
open _root_.Grand.Count (Scaling Stable)
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {I : Type} [Countable I] {𝒰 : Ultrafilter I}

open QuaternionForms GaussianFoundations.Laurent in
theorem pole_le_of_powers {L L' : Type} [CField L] [CField L'] {μ : Measure (Pt (Entire L'))} (fin : ∀ a, ∀ᵐ y ∂μ, a ∈ (special y).finite) {a : L} {l : ENNReal}
    (ψ : L →ₒ L') (const : ∀ c ∈ consts L, ψ c ∈ consts L')
    (h : ∀ (γ : Const L) (n : ℕ) c, IsPow (a - γ) n c → ∫⁻ y, trimPole (1 / 4) (special y (ψ c)) ∂μ ≤ l * n) : ∫⁻ y, pole (special y (ψ a)) ∂μ ≤ l * 2 := by
  obtain ⟨r, γ, e⟩ := Grand.Place.exists_resolvent a
  replace e : ψ (a - γ) * Entire.map ψ const r = 1 := map_mul_eq_one ψ e
  generalize Entire.map ψ const r = r at e
  have m (n : ℕ) := (lawMeasurable_special (standardTensorPower default n (ψ (a - γ)))).trimPole (1 / 4)
  refine le_trans (b := (∫⁻ y, liminf (fun n : ℕ => trimPole (1 / 4) (special y (standardTensorPower default n (ψ (a - γ)))) * (n : ENNReal)⁻¹) atTop ∂μ) * 2) ?_ ?_
  swap
  · gcongr
    exact (lintegral_liminf_le fun n => (m n).mul_const _).trans <| liminf_le_of_frequently_le' <| .of_forall fun n =>
      (lintegral_mul_const _ (m n)).trans_le (ENNReal.div_le_of_le_mul (by
        rw [← show ψ (standardTensorPower default n (a - γ)) = standardTensorPower default n (ψ (a - γ)) from map_tensorPower default ψ.toNHom]; exact h γ n _ (isPow_tensorPower ..)))
  refine (lintegral_mono_ae ?_).trans (lintegral_mul_const' _ _ (by simp)).le
  filter_upwards [ae_all_iff.2 fun n => fin (standardTensorPower default n (ψ (a - γ))), fin (ψ (a - γ))] with y f f'
  have eq : pole (special y (ψ a)) ≤ len (y r) := by
    have i := Special.Place.map_eq_one (special y) f' (Special.coe_entire_mem _ r) e
    have c := const _ γ.mem
    grw [← sub_add_cancel a γ, map_add, (special y).map_add f' (CSubring.const_mem _ c), pole_eq_poleAt, poleAt_add_le,
      (poleAt_eq_zero (s := 0) (a := special y (ψ γ))).2 (special_const (.mk _ c)), add_zero, ← pole_eq_poleAt, ← Valued.LengthLaw.len_inverse (.of_mul_eq_one _ i),
      Special.Place.inverse_eq i, special_coe]
  refine ENNReal.le_of_forall_nnreal_lt fun s l => (ENNReal.div_le_iff (by simp) (by simp)).1 (le_liminf_of_le (h := ?_))
  have t := tendsto_rks_isPow_zero (fun n => (isPow_tensorPower default n r).map ((𝒪.incl _).comp y.hom)) (s := s) (by simp)
    (by rw [ell_eq_len (by simp)]; exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 (l.trans_le eq))
  filter_upwards [t.eventually_le_const (u := 1 / 4) (by simp), eventually_ne_atTop 0] with n l o
  have i := Special.Place.map_eq_one (special y) (f n) (Special.coe_entire_mem _ (standardTensorPower default n r))
    (by rw [← (entire L').incl_apply, map_tensorPower, ← map_mul, CSubring.incl_apply, e, map_one])
  have k := le_rks_add_rks_inverse i (neg_add_cancel (n * s : ℝ)).ge
  simp only [special_coe, NHom.comp_apply, 𝒪.incl_apply] at k l
  refine (ENNReal.le_div_iff_mul_le (.inl (by simpa)) (by simp)).2 (le_trans ?_ (le_trimPole (t := n * s) (by positivity) _))
  grw [← show 2⁻¹ ≤ rks (-(n * s)) (special y (standardTensorPower default n (ψ (a - γ)))) - 1 / 4 by linarith]
  simp [ENNReal.ofReal_mul', ENNReal.ofReal_inv_of_pos, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

def IsModerate {F : SubField Ω} {β X : Type} {h : β → Height k F} [m : MeasurableSpace X] (μ : Measure X) (place : X → ValuedPoint (bounded h 𝒰)) : Prop :=
  ∃ S : ModeratePlaces h 𝒰, (⟨S.Index, S.space, S.μ, S.place⟩ : Σ (X : Type) (_ : MeasurableSpace X), Measure X × (X → ValuedPoint (bounded h 𝒰))) = ⟨X, m, μ, place⟩

omit [Complete Ω] in
theorem IsModerate.elim {F : SubField Ω} {β X : Type} {h : β → Height k F} [MeasurableSpace X] {μ : Measure X} {place : X → ValuedPoint (bounded h 𝒰)}
    (m : IsModerate μ place) (P : ∀ {X : Type} [MeasurableSpace X], Measure X → (X → ValuedPoint (bounded h 𝒰)) → Prop) (all : ∀ S : ModeratePlaces h 𝒰, P S.μ S.place) :
    P μ place := by
  obtain ⟨S, e⟩ := m
  exact (congrArg (fun s : Σ (X : Type) (_ : MeasurableSpace X), Measure X × (X → ValuedPoint (bounded h 𝒰)) => @P s.1 s.2.1 s.2.2.1 s.2.2.2) e).mp (all S)

open Lin.Sub GaussianFoundations.Laurent in
theorem exists_moderate {F : SubField Ω} {β L : Type} [QuaternionForms.CField L] {h : β → Height k F} (O : Operators (k.upow 𝒰) (bounded h 𝒰)) (le : k ≤ F) (r : k.HasPackings)
    (sw : k.Swaps F) (ψ : O.L →ₒ L) (const : ∀ c ∈ QuaternionForms.consts O.L, ψ c ∈ QuaternionForms.consts L) (μ : Measure (Pt (Entire L) × Bar)) [IsProbabilityMeasure μ]
    (fin : ∀ a, ∀ᵐ y ∂μ.fst, a ∈ (special y).finite)
    (near : ∀ ε > 0, ∃ δ > 0, ∃ M > 0, ∀ a, ∀ s > 0, USize h 𝒰 (O.map a).graph s δ → ∃ b, ‖ψ a - b‖ ≤ ε ∧ height μ.fst b ≤ .ofReal (M * s)) :
    ∃ x : ∀ y : Pt (Entire L), PPoint (bounded h 𝒰) (Laurent.lin y.Field), IsModerate μ (fun y => ⟨_, x y.1⟩) ∧
      ∀ y a, (ValuedPoint.mk _ (x y)).val (O.map a) = special y (ψ a) := by
  choose! δ δ0 M M0 near using near
  have pull {p : Pt (Entire L) → Prop} (h : ∀ᵐ y ∂μ.fst, p y) : ∀ᵐ y ∂μ, p y.1 := ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨x, val, sup⟩ := O.exists_points fun y => (special y).comp ψ fun c m => QuaternionForms.CSubring.const_mem _ (const c m)
  simp only [QuaternionForms.Special.comp_apply] at val
  have cases (f) : (∃ a, O.map a = f) ∨ ∀ y, (ValuedPoint.mk _ (x y)).val f = 0 :=
    (em (bounded h 𝒰 f.graph)).imp O.exists_map fun n _ => ValuedPoint.val_of_not fun f => n f.1
  have mod {ε} (p : 0 < ε) {a s} (u : USize h 𝒰 (O.map a).graph s (δ ε)) : ∫⁻ y, trimPole ε (special y (ψ a)) ∂μ.fst ≤ .ofReal (M ε * s) := by
    have c : Continuous fun s => ENNReal.ofReal (M ε * s) := ENNReal.continuous_ofReal.comp (by fun_prop)
    refine ge_of_tendsto (x := 𝓝[>] max s 0) ((c.tendsto' _ _ (by simp [ENNReal.ofReal_mul (M0 ε p).le])).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (l : max s 0 < t)
    obtain ⟨b, d, l⟩ := near ε p a t (by order) (u.mono (by order) le_rfl)
    exact (lintegral_trimPole_le fin d).trans l
  have M4 := M0 (1 / 4) (by simp)
  have mean (f s) (u : USize h 𝒰 (Lin.Map.graph f) s 0) : ∫⁻ y, pole ((ValuedPoint.mk _ (x y)).val f) ∂μ.fst ≤ .ofReal (2 * M (1 / 4) * s) := by
    obtain ⟨a, rfl⟩ := O.exists_map u.bounded
    simp only [(val _ a).2]
    refine (pole_le_of_powers fin (l := .ofReal (M (1 / 4) * s)) ψ const fun γ n c p => ?_).trans (by rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, mul_comm]; simp)
    refine (mod (s := s * n) (by simp) (USize.mono (δ := 0) ?_ le_rfl (δ0 _ (by simp)).le)).trans (by rw [← mul_assoc, ENNReal.ofReal_mul' (by simp)]; simp)
    induction p with
    | zero => simpa using USize.const le (O.const.1 (one_mem _))
    | succ g _ _ w =>
      rw [map_mul, Lin.Map.mul_eq_comp, Lin.Map.graph_comp, O.graph_smul, map_sub]
      exact (w.relComp ((u.sub (.const le (O.const.1 γ.mem))).perm g)).mono (by simp [mul_add]) (by simp)
  refine ⟨x, ⟨⟨_, μ, fun y => ⟨_, x y.1⟩, le, r, sw, fun y f m => ?_, fun m n => ?_, fun f s => ?_, fun {ε} p => ⟨_, δ0 ε p, _, M0 ε p, fun f s u => ?_⟩,
    ⟨2 * M (1 / 4), by positivity, fun f s u => ?_⟩⟩, rfl⟩, fun y a => (val y a).2⟩
  · obtain ⟨a, rfl⟩ := O.exists_map (le_bounded le m)
    rw [(val y.1 a).1, (val y.1 a).2]
    exact ⟨QuaternionForms.CSubring.const_mem _ (O.const.2 m), special_const (.mk _ (const a (O.const.2 m)))⟩
  · obtain ⟨A, e⟩ := sup m n
    exact (pull (ae_all_iff.2 fun i => ae_all_iff.2 fun j => fin (ψ (A i j)))).mono fun y h => e y.1 (by simpa using h)
  · obtain ⟨a, rfl⟩ | e := cases f
    · simpa only [(val _ a).2, Function.comp_def] using (lawMeasurable_special (ψ a) s).comp measurable_fst
    · simp [e]
  · obtain ⟨a, rfl⟩ | e := cases f
    · simpa only [(val _ a).2, Measure.fst, lintegral_map ((lawMeasurable_special (ψ a)).trimPole ε) measurable_fst] using mod p u
    · simp [e, trimPole, ENNReal.ofReal_of_nonpos, p.le]
  · obtain ⟨a, rfl⟩ := O.exists_map u.bounded
    simpa only [(val _ a).2, Measure.fst, lintegral_map (lawMeasurable_special (ψ a)).pole measurable_fst] using mean _ s u

def IsTight {F : SubField Ω} {β : Type} (h : β → Height k F) (𝒰 : Ultrafilter I) (c : I → Op Ω) : Prop := bounded h 𝒰 (ulim 𝒰 fun i => (c i).graph)

variable [Products Ω] [Exact k] {E : Type} [AddCommGroup E] [Module ℚ E] {φ : Scaling k} {H : Count.Sizes k} [Unbounded (𝒰 : Filter I)] {u : E → I → InvertibleMatrixClass Ω} {d : ℕ}
  {Q : Val E → ℝ} {ε : ℝ} (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d)

local notation "K" => Op k.lin

theorem exists_sections (q : IsPolytope Q) (z : 0 ≤ Q) (pos : 0 < vol (U.numbers 𝓢) Q) (p : 0 < ε) : ∃ δ > 0, ∃ M > 0, ∀ (g : I → Op Ω), ∀ s > 0,
    USize (listed H) 𝒰 (ulim 𝒰 fun i => (g i).graph) s δ → ∃ (t : ℚ) (b σ : I → Op Ω), 0 < t ∧ t ≤ M * s ∧ IsUnit σ ∧ (∀ᶠ i in 𝒰, ‖g i * σ i - b i‖ ≤ ε) ∧
      ∀ c ∈ [b, σ], IsTight (listed H) 𝒰 c ∧ (U.monos 𝓢).Below (single c) (t • points Q) := by
  obtain ⟨δ, d0, frac⟩ := exists_fraction U 𝓢 q z pos p
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt d0 (4 * H.card)
  refine ⟨η, η0, 2 / η, by positivity, fun g s s0 w => ?_⟩
  obtain ⟨a, lo, hi⟩ := exists_mem_Ico_zpow (x := 2 / η * s) (by positivity) one_lt_two
  have a0 := zpow_pos (two_pos (α := ℝ)) a
  replace hi : s ≤ 2 ^ a * η := by rw [zpow_add_one₀ two_ne_zero, div_mul_eq_mul_div, div_lt_iff₀ η0] at hi; linarith
  obtain ⟨X, V, bd, rep, o, below, h⟩ := frac a g <| by
    filter_upwards [eventually_all.2 fun h => w.eventually (fun _ => trivial) h (lt_min s0 η0)] with n w
    refine (Finset.sum_le_card_nsmul _ _ (s + min s η + 2 ^ a * (η + min s η)) fun h m =>
      (show listed H (H.equivFin ⟨h, m⟩) = h by simp [listed]) ▸ (w _).tiltHt_le a0.le).trans ?_
    nth_grw 1 [nsmul_eq_mul, min_le_left]
    grw [min_le_right, hi, ← small]; linarith
  have ex (n : I) : ∃ σ b, σ ∈ sp K (V n) ∧ b ∈ sp K (V n) ∧ IsUnit σ ∧ ((∃ σ ∈ sp K (V n), IsUnit σ ∧ ∃ b ∈ sp K (V n), ‖g n * σ - b‖ ≤ ε) → ‖g n * σ - b‖ ≤ ε) := by
    by_cases h : ∃ σ ∈ sp K (V n), IsUnit σ ∧ ∃ b ∈ sp K (V n), ‖g n * σ - b‖ ≤ ε
    · exact let ⟨σ, m, u, b, i, l⟩ := h; ⟨σ, b, m, i, u, fun _ => l⟩
    · exact ⟨1, 0, Submodule.subset_span (Finset.one_subset.1 (o n)), zero_mem _, isUnit_one, (absurd · h)⟩
  choose σ b mσ mb unit near using ex
  exact ⟨2 ^ a, b, σ, by positivity, by simpa, Pi.isUnit_iff.2 unit, h.mono near,
    List.forall_iff_forall_mem.1 ⟨⟨bounded_of_mem bd rep o mb, below.of_mem mb⟩, bounded_of_mem bd rep o mσ, below.of_mem mσ⟩⟩

variable {U 𝓢} in
omit [Countable I] in
theorem below_power {b c : I → Op Ω} {l : ℕ} (q : IsPolytope Q) (h : (U.monos 𝓢).Below (single b) (points Q)) (p : IsPower b l c) :
    (U.monos 𝓢).Below (single c) (points (l • Q)) :=
  p.induction (P := fun l c => (U.monos 𝓢).Below (single c) (points (l • Q))) (.of_mono (U.monos 𝓢).one (by simp)) fun l c g k a => by
    rw [map_mul, succ_nsmul, points_add (q.nsmul l) q]; exact k.mul (copy_single g b ▸ h.copy g) a

open GaussianFoundations.Laurent in
theorem exists_marginal {L K' F : Type} [QuaternionForms.CField L] [OpField K'] [OpField F] [Variety.Consts K' F] (J : L →ₒ UltraPower F 𝒰)
    (consts : ∀ x : I → K', ∃ s ∈ QuaternionForms.consts L, UltraPower.mk 𝒰 (Place.coeff F x) = J s) (q : IsPolytope Q) (z : 0 ≤ Q) (pos : 0 < vol (U.numbers 𝓢) Q) (ι : Op Ω →ₒ F)
    (const : ∀ a, k a.graph → ∃ c, Variety.emb K' F c = ι a) {μ : Measure (Pt (Entire L) × Bar)} [IsProbabilityMeasure μ] (fin : ∀ a, ∀ᵐ y ∂μ.fst, a ∈ (special y).finite)
    {C : ℝ} (C0 : 0 < C) (sec : ∀ {y} {t : ℚ}, 0 < t → (U.monos 𝓢).Below (single y) (t • points Q) →
      ∃ s, UltraPower.mk 𝒰 (ι ∘ y) = J s ∧ height μ.fst s ≤ .ofReal (C * t) ∧ (IsUnit s → height μ.fst (Ring.inverse s) ≤ .ofReal (C * t))) :
    ∃ x : ∀ y : Pt (Entire L) × Bar, PPoint (bounded (listed H) 𝒰) (Laurent.lin y.1.Field), IsModerate μ (fun y => ⟨_, x y⟩) ∧ ∀ c, IsTight (listed H) 𝒰 c →
      ∃ s, UltraPower.mk 𝒰 (ι ∘ c) = J s ∧ ∀ y, (ValuedPoint.mk _ (x y)).val (ultralimitMap 𝒰 fun i => mapOf (c i)) = special y.1 s := by
  have r := Exact.rich k
  have sw : k.Swaps ⊤ := fun g R c f _ _ X _ ε p =>
    let ⟨_, m, u, l, e⟩ := Exact.exchanges (k := k) {⟨X⟩} (by simp) (by simp) g R c f
    ⟨_, m, Op.lies_iff.1 l, Op.isPacking_graph.2 u, (dist_eq_zero.2 (e _ rfl)).trans_lt p⟩
  obtain ⟨O⟩ := nonempty_operators (B := bounded (listed H) 𝒰) r sw (le_bounded le_top) bounded_le
  obtain ⟨j, same⟩ := exists_inPower («K» := K) O r fun _ => (const_iff k).1
  obtain ⟨χ, hχ⟩ : ∃ χ : O.L →ₒ UltraPower F 𝒰, ∀ {c a}, UltraPower.mk 𝒰 c = j.hom a → χ a = UltraPower.mk 𝒰 (ι ∘ c) :=
    ⟨(UltraPower.map 𝒰 ι).comp j.hom, fun e => (congrArg (UltraPower.map 𝒰 ι) e.symm).trans (UltraPower.map_mk ..)⟩
  have near (ε) (p : 0 < ε) : ∃ δ > 0, ∃ M > 0, ∀ a, ∀ s > 0, USize (listed H) 𝒰 (O.map a).graph s δ → ∃ b, ‖χ a - J b‖ ≤ ε ∧ height μ.fst b ≤ .ofReal (M * s) := by
    obtain ⟨δ, δ0, M, M0, h⟩ := exists_sections U 𝓢 q z pos p
    refine ⟨δ, δ0, 2 * C * M, by positivity, fun a s s0 w => ?_⟩
    obtain ⟨g, e⟩ := UltraPower.mk_surjective 𝒰 (j.hom a)
    obtain ⟨t, b, σ, t0, l, u, near, h⟩ := h g s s0 (same.1 e ▸ w)
    obtain ⟨σ', eσ, sσ⟩ := sec t0 (h σ (by simp)).2
    obtain ⟨b', eb, sb⟩ := sec t0 (h b (by simp)).2
    replace u : IsUnit (J σ') := eσ ▸ (Pi.isUnit_iff.2 fun i => (u.apply i).map ι).map _
    refine ⟨b' * Ring.inverse σ', ?_, ?_⟩
    · rw [map_mul, QuaternionForms.SubAux.map_inverse, ← rank_mul_unit u, sub_mul, Ring.inverse_mul_cancel_right _ _ u, hχ e, ← eσ, ← eb, ← map_mul, ← map_sub]
      exact le_of_tendsto (UltraPower.tendsto_rank ..) (near.mono fun i l => by rwa [← ι.rank_map, map_sub, map_mul] at l)
    · grw [height_mul_le, sb.1, sσ.2 ((QuaternionForms.SubAux.isUnit_map _).1 u), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have (a : O.L) : ∃ s, J s = χ a := J.isometry.isClosedEmbedding.isClosed_range.closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨δ, δ0, M, -, h⟩ := near _ (half_pos p)
    obtain ⟨s, w⟩ := O.mem a _ δ0
    obtain ⟨b, l, -⟩ := h a (max s 1) (by simp) (w.mono (by simp) le_rfl)
    exact ⟨_, ⟨b, rfl⟩, by rw [dist_eq_norm]; linarith⟩
  choose ψ hψ using this
  have inj := J.injective
  obtain ⟨x, mod, val⟩ := exists_moderate O le_top r.packings sw (L := L)
    ⟨.mk' ⟨⟨ψ, inj (by simp [hψ])⟩, fun _ _ => inj (by simp [hψ])⟩ fun _ _ => inj (by simp [hψ]), fun g a => show ψ _ = g • ψ a from inj (by simp [hψ]),
      fun a => show ‖ψ a‖ = _ by rw [← J.rank_map, hψ, χ.rank_map]⟩
    (fun a m => show ψ a ∈ _ by
      obtain ⟨x, e⟩ := j.const m
      choose y f using fun i => const _ ((const_iff k).2 ⟨x i, rfl⟩)
      obtain ⟨s, m, e'⟩ := consts y
      rwa [show ψ a = s from inj (by rw [hψ, hχ e, ← e']; exact congrArg _ (funext f).symm)]) μ fin
    (by simpa only [← hψ, ← map_sub, OpHom.rank_map] using! near)
  refine ⟨(x ·.1), mod, fun c m => ?_⟩
  obtain ⟨a, e⟩ := O.exists_map (f := ultralimitMap 𝒰 fun n => mapOf (c n)) (by rw [← ultralimit_graph]; simpa only [graph_mapOf, IsTight] using m)
  exact ⟨ψ a, ((hψ a).trans (hχ (same.2 (by rw [e, ← ultralimit_graph]; simp only [graph_mapOf])))).symm, fun y => by rw [← e, val]; rfl⟩

variable {U 𝓢} in
theorem Functions.exists_sec {𝓦 : Polar (counter 𝓢) d} (Φ : Functions 𝓦) (q : IsPolytope Q) (z : 0 ≤ Q) (above : ∀ s, (U.monos 𝓢).Above (𝓦.W s) (points (s • Q))) {y}
    {t : ℚ} (p : 0 < t) (m : (U.monos 𝓢).Below (single y) (t • points Q)) : ∃ s, UltraPower.mk 𝒰 y = Φ.j.hom s ∧ 𝓦.Sec Φ.j t s := by
  have l := points_smul p Q ▸ m
  have w := (l.mono (points_mono fun G => by simpa using mul_le_mul_of_nonneg_right (Nat.le_ceil (t : ℝ)) (z G))).sub (above ⌈(t : ℝ)⌉₊)
  have n : (t.num.toNat : ℝ) = t.den * t := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 p.le)]; exact_mod_cast t.den_mul_eq_num.symm
  exact (Φ.mem ⟨_, w⟩).imp fun s e => ⟨e, _, t.den, t.num.toNat, _, e, w, t.den_pos, n.le,
    fun c h => ((below_power (q.ratCast_smul p.le) l h).mono (points_mono fun G => by simp [n, mul_assoc])).sub (above _)⟩

theorem Dominates.follows {𝓦 : Polar (counter 𝓢) d} {𝔞 : Filtration 𝓦.toGraded} {b : I → Op Ω} (dom : Dominates (listed H) 𝒰 𝔞.sec b) (q : IsPolytope Q) (z : 0 ≤ Q)
    (pos : 0 < vol (U.numbers 𝓢) Q) (above : ∀ s, (U.monos 𝓢).Above (𝓦.W s) (points (s • Q))) (tight : IsTight (listed H) 𝒰 b)
    (deg : (counter 𝓢).Sub (single b) (𝓦.W 1)) (unit : ∃ σ ∈ 𝔞.sec 1 0, IsUnit σ) (inv : IsUnit b) : Follows 𝓦 𝔞.sec b := by
  obtain ⟨Φ⟩ : Nonempty (Functions 𝓦) := inferInstance
  refine Functions.Dominates.follows (Φ := Φ) (fun μ _ mod low => ?_) deg unit inv
  obtain ⟨x, mod, val⟩ := exists_marginal U 𝓢 Φ.j.hom Φ.const q z pos (.id _) (fun _ => (const_iff k).1) mod.finite (C := 10) (by simp)
    fun p m => (Φ.exists_sec q z above p m).imp fun _ h => ⟨h.1, mod _ _ h.2⟩
  replace val (y c) (m : IsTight (listed H) 𝒰 c) : (ValuedPoint.mk _ (x y)).val (ultralimitMap 𝒰 fun i => mapOf (c i)) = Φ.value y c :=
    let ⟨_, e, h⟩ := val c m; (h y).trans (Functions.value_eq e y).symm
  refine (mod.elim (fun {X} _ μ p => ∀ w : X → ℝ, Measurable w → (∀ j t, ∀ s ∈ 𝔞.sec j t, ∀ᵐ x ∂μ, (j * w x - 5 * t : ℝ) ≤ v ((p x).val (ultralimitMap 𝒰 fun i => mapOf (s i)))) →
    ∀ᵐ x ∂μ, w x ≤ QuaternionForms.mean ((p x).val (ultralimitMap 𝒰 fun i => mapOf (b i)))) dom (·.2) (measurable_subtype_coe.comp measurable_snd)
    fun j t c m => (low j t c m).mono fun y l => ?_).mono fun y l => ?_
  · by_cases h : IsTight (listed H) 𝒰 c
    · exact l.trans_eq (congrArg v (val y c h).symm)
    · rw [ValuedPoint.val_of_not fun f => h (by simpa only [← ultralimit_graph, graph_mapOf, IsTight] using f.1), QuaternionForms.v_zero]; exact le_top
  · exact l.trans_eq (congrArg QuaternionForms.mean (val y b tight))

end FormsAsCovers.Blur.Skoda
