import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.MotivicExtension
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Envelope
import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs

noncomputable section
namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Integers Filter Topology RayClassTheory MeasureTheory Automorphic Automorphic.Tower
open GaussianFoundations.Ideles (DegOne)
open GaussianFoundations.Motives.Conductors (slice slice_univ)
open GaussianFoundations.SlidingFunctions.Consequences (Lift)
open Maass.Legs hiding Splits

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Y Z : Flow}
  {K : Cover Θ Y} {𝒢 : Lift Y} {F : Type} [Field F] [NumberField F] {div : Place F → L.Div}

theorem ind_top {d} {f : Y → ℂ} (c : IsChar d f) (z) : ind (fun g : (⊤ : Subgroup Y) => f g) z = f z := by
  have : Unique (Y ⧸ (⊤ : Subgroup Y)) := @Unique.mk' _ _ QuotientGroup.subsingleton_quotient_top
  simpa [ind, finsum_unique] using c.map_conj z _⁻¹

theorem exists_lGroup_of_top {n} (W : LGroup (⊤ : Subgroup Y) n) :
    ∃ V : LGroup Y n, (∀ g, V.pos g = W.pos ⟨g, trivial⟩) ∧ ∀ f, V.terms f = W.terms (f ·) := by
  have m : MeasurableEmbedding ((↑) : (⊤ : Subgroup Y) → Y) := .subtype_coe .univ
  have c {d} {f : Y → ℂ} (h : IsChar d f) : IsChar d fun g : (⊤ : Subgroup Y) => f g := h.comp (Subgroup.subtype _) continuous_subtype_val
  exact ⟨{
    pos g := W.pos ⟨g, trivial⟩
    pos_mul g h := W.pos_mul ⟨g, trivial⟩ ⟨h, trivial⟩
    continuous_pos := W.continuous_pos.comp (continuous_id.subtype_mk _)
    μ ξ := (W.μ ξ).map (↑)
    mass ξ := (m.map_apply ..).trans_le (W.mass ξ)
    scale f := W.scale (f ·)
    poles f := W.poles (f ·)
    completed h := by simpa only [m.integral_map] using W.completed (c h)
    pole h k := (W.pole (c h) k).comp Subgroup.topEquiv.symm.toMonoidHom (continuous_id.subtype_mk _)
    maximum := W.maximum.imp fun C h ι _ d f r k => by simpa only [m.integral_map] using! h ι d _ r fun i => c (k i) },
    fun _ => rfl, fun _ => funext fun _ => m.integral_map _⟩

namespace Carries
variable (c : Carries K 𝒢)
include c

theorem ae_slice (R : Realisation K L') {d} {f : Y → ℂ} (h : IsChar d f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j > 0, ∀ᵐ z ∂slice R.curve.κTotal p j, f z = f (𝒢.frob p ^ j) := by
  obtain ⟨ρ, k, u, e⟩ := id h
  let σ : Y →ₜ* Matrix.unitaryGroup (Fin d) ℂ := ⟨ρ.codRestrict _ u, k.subtype_mk _⟩
  obtain ⟨V, n, small⟩ : Galois.NoSmallSubgroups (Matrix.unitaryGroup (Fin d) ℂ) := Motives.Local.noSmall_unitary
  obtain ⟨Z, π, lie, ker⟩ := exists_lie_hom ((map_continuous σ).tendsto' 1 1 (map_one _) n)
  have le := (Subgroup.map_eq_bot_iff _).1 (small ((π : Y →* Z).ker.map σ.1) (Set.image_subset_iff.2 ker))
  obtain ⟨Fr, conj, ae⟩ := exists_frobenius R π lie
  filter_upwards [ae, exists_of_likely (K.exists_period.and (conj.and (c.isConj π lie)))] with p ae ⟨_, ⟨u, per, pos⟩, a, b⟩ j l
  filter_upwards [ae j l] with z k
  obtain ⟨g, k⟩ := (show Function.Surjective π from π.surjective').exists.1 (isConj_iff.1 ((((b u per pos).trans (a u per pos).symm).pow j).trans k))
  rw [← h.map_conj (_ ^ j) g, ← e, ← e]
  have : π z = π (g * 𝒢.frob p ^ j * g⁻¹) := by simpa using k.symm
  exact congrArg (·.1.trace) (σ.1.eq_iff.2 (le ((π : Y →* Z).eq_iff.1 this)))

variable {M : Cover Θ (.prod Motives.GalQ)} (true : Motives.TrueFrobenius M) (le : M.field ≤ K.field)
include true le

omit c in
theorem exists_terms (R : Realisation K L') {G : Subgroup Y} (o : IsOpen (G : Set Y)) : ∃ W : LGroup G G.index, (∀ z, W.pos z = Y.pos z) ∧
    ∀ {p j : ℕ}, p.Prime → 0 < j → (ae (slice R.curve.κTotal p j)).NeBot ∧
      ∀ {d f a}, IsChar d f → (∀ᵐ z ∂slice R.curve.κTotal p j, ind f z = a) → W.terms f (Real.log (p ^ j : ℕ)) = a := by
  have := Zeros.riemann Main.riemann
  have A := Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)
  obtain ⟨_, r⟩ := Motives.GaloisCurveConstruction.exists_restricts K M le
  obtain ⟨S, H⟩ := (Motives.GaloisCurveConstruction.matches_of_true R true r).setting R.curve.crosses_total
  obtain ⟨W, posW, terms⟩ := exists_lGroup H.crosses H.gives H.integral G o
  refine ⟨W, posW, fun hp pos => ?_⟩
  have mass := slice_univ A.solved.choose_spec.full hp pos
  refine ⟨ae_neBot.2 (Measure.measure_univ_ne_zero.1 (by simp [mass, hp.log_pos])), fun c e =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hp.log_pos.ne') ?_⟩
  rw [terms c hp pos, integral_congr_ae e, integral_const, Measure.real, mass, ENNReal.toReal_ofReal hp.log_pos.le]; rfl

theorem exists_motivic : ∃ W : Motivic Y, W.frob = 𝒢.frob ∧ ∀ g, W.pos g = Y.pos g := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out K
  obtain ⟨W, posW, terms⟩ := (Subgroup.index_top (G := Y)).trans (Module.finrank_self ℚ).symm ▸ exists_terms true le R (G := ⊤) isOpen_univ
  obtain ⟨V, posV, e⟩ := exists_lGroup_of_top W
  have pos g : V.pos g = Y.pos g := (posV g).trans (posW _)
  have eq {d f} (h : IsChar d f) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, V.terms f (Real.log (p ^ j : ℕ)) = f (𝒢.frob p ^ j) := by
    filter_upwards [Integers.eventually_prime (c.ae_slice R h)] with p ae hp j l
    exact e f ▸ (terms hp l).2 (h.comp (Subgroup.subtype _) continuous_subtype_val) ((ae hp j l).mono fun z => (ind_top h z).trans)
  exact ⟨⟨⟨V, fun v => 𝒢.frob (pnorm v), fun v => (pos _).trans (c.pos _ (place_rat v).1), fun {_ f} h => (eq h).mono fun p k hp j l =>
    (congrArg _ (k hp j l)).trans (localSum_of_rat (fun p k => f (𝒢.frob p ^ k)) hp l).symm, exists_hecke_rat 𝒢 c.pos⟩,
      𝒢.frob, fun _ => rfl, fun h => (pos _).trans (c.pos _ h), eq, c.systems⟩, rfl, pos⟩

theorem exists_weil {G : Subgroup Y} (o : IsOpen (G : Set Y)) (index : G.index = Module.finrank ℚ F) (f : Factors Θ.primes div)
    (sees : ∀ n ≠ 0, Sees div K G n) : ∃ V : Weil F G, (∀ g, V.pos g = Y.pos g) ∧ Full.Above 𝒢.frob G V.Fr ∧
      ∀ {H : Type} [Group H] [TopologicalSpace H] (ρ : G →ₜ* H), Galois.NoSmallSubgroups H → ∀ᶠ x in likely Θ.primes,
        ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → ∃ u : G, IsConj (ρ (V.Fr 𝔭)) (ρ u) ∧ u.1 ∈ K.act.periods x.2 ∧ Y.pos u = Real.log (pnorm 𝔭) := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out K
  obtain ⟨W, posW, terms⟩ := index ▸ exists_terms true le R o
  obtain ⟨Fr, pos, h⟩ := exists_elements o index f true le R (sees 1 one_ne_zero)
  have key {d φ} (k : IsChar d φ) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, W.terms φ (Real.log (p ^ j : ℕ)) = ind φ (𝒢.frob p ^ j) ∧
      Real.log p * ind φ (𝒢.frob p ^ j) = localSum (fun v k => φ (Fr v ^ k)) (p ^ j) := by
    obtain ⟨ρ, cont, u, e⟩ := id k
    obtain rfl := funext e
    filter_upwards [Integers.eventually_prime (h ⟨ρ.codRestrict _ u, cont.subtype_mk _⟩ Motives.Local.noSmall_unitary).2,
      Integers.eventually_prime (c.ae_slice R (isChar_induced o k))] with p h ae hp j pos
    obtain ⟨_, terms⟩ := terms hp pos
    obtain ⟨z, a, b⟩ := ((ae hp j pos).and (h hp (·.1.trace) k.map_conj j pos)).exists
    refine ⟨terms k (ae hp j pos), .trans ?_ (localSum_eq (p := ⟨p, hp⟩) (fun v k => (ρ (Fr v ^ k)).trace) pos).symm⟩
    exact congrArg (Real.log p * · : ℂ → ℂ) (a.symm.trans b)
  refine ⟨⟨W, Fr, fun 𝔭 => (posW _).trans (pos 𝔭), fun k => (key k).mono fun p h hp j l => (congrArg _ (h hp j l).1).trans (h hp j l).2, fun ψ => ?_⟩, posW,
    ⟨o, index, fun k => index ▸ isChar_induced o k, fun k => (key k).mono fun p h hp j l => (h hp j l).2⟩, fun ρ lie => (h ρ lie).1⟩
  obtain ⟨n, ne, k⟩ := exists_level ψ
  obtain ⟨B, q, a, lie, ker, val⟩ := sees n ne
  obtain ⟨χ, c, e⟩ := k B q ker
  refine ⟨_, c.comp a.1 a.2, eventually_primesAbove.1 ?_⟩
  filter_upwards [f.exists_selects ((h a lie).1.and val), eventually_primesAbove.2 e] with p h e 𝔭 m
  obtain ⟨v, -, s, h, val⟩ := h 𝔭 m ∅ (by simp)
  obtain ⟨u, k, per, p⟩ := h 𝔭 s
  exact (c.eq_of_isConj k).trans ((congrArg χ (val 𝔭 s u per p).2).trans (e 𝔭 m))

end Carries

theorem HasMotives.nonempty_envelope (motives : HasMotives Θ) {N : Cover Θ Z} (P : RayClassTheory.Part div N) (fields : HasNumberFields Θ)
    (codes : ∀ n ≠ 0, Nonempty (IdeleCode div n)) : Nonempty (Envelope P) := by
  have ⟨M, frob⟩ := fields
  obtain ⟨⟨Y, K⟩, ⟨𝒢, c⟩, above, le, sees⟩ := (Eventually.and motives <| (eventually_le_covers N).and <| (eventually_le_covers M).and <|
    eventually_countable_forall.2 fun n : {n : ℕ // n ≠ 0} => eventually_sees fields P (codes n n.2).some).exists
  obtain ⟨f, r⟩ := exists_restricts K N above
  obtain ⟨W, e, posW⟩ := c.exists_motivic frob le
  obtain ⟨V, pos, above, h⟩ := c.exists_weil frob le (G := P.S.comap f.1) (P.isOpen.preimage f.2)
    ((P.S.index_comap_of_surjective r.surjective).trans P.index) P.factors fun n ne => sees ⟨n, ne⟩ f r
  obtain ⟨U, u, small⟩ := P.lie
  replace h := h (Tower.restrict f P.S) ⟨_, continuous_subtype_val.tendsto (1 : P.S) u, fun T sub =>
    (T.map_eq_bot_iff_of_injective P.S.subtype_injective).1 (small _ (Set.image_subset_iff.2 sub))⟩
  refine ⟨Y, W, _, V, Tower.restrict f P.S, e ▸ above, f.1.subgroupComap_surjective _ r.surjective, posW, pos, fun g => r.pos_eq g, eventually_degOne.1 ?_⟩
  filter_upwards [P.factors.exists_selects (h.and (P.period.and (period_unique N P.lie)))] with p h 𝔭 m
  obtain ⟨v, -, s, h, h', unique⟩ := h 𝔭 (mem_primesAbove_of_eq m) ∅ (by simp)
  obtain ⟨u, k, per, p⟩ := h 𝔭 s
  obtain ⟨u', k', per'⟩ := h' 𝔭 s
  obtain rfl : Tower.restrict f P.S u = u' := Subtype.ext <| unique _ (r.periods per) _ per' <|
    (r.pos_eq _).trans <| p.trans ((pos_of_isConj (P.S.subtype.map_isConj k')).trans (P.pos_Fr 𝔭)).symm
  exact k.trans k'.symm

instance hasEnvelopes : HasEnvelopes := ⟨fun P fields codes => by
  obtain ⟨L', _, _, _, φ, _, keeps, motives⟩ := exists_hasMotives fields
  obtain ⟨_, same⟩ := Maass.Congruence.Covers.exists_sameCover ‹_› φ keeps
  obtain ⟨E⟩ := motives.nonempty_envelope (P.map same) (hasNumberFields_map keeps fields) fun n ne => (codes n ne).map (·.map φ)
  exact ⟨E.Y, E.W, E.H, E.V, E.q, E.above, E.surjective, E.pos_W, E.pos_V, E.pos_q, E.isConj⟩⟩

end SteinbergRankThree.Full
