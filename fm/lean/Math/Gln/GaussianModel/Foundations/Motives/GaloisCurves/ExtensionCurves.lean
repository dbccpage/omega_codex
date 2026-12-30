import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Main
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory NumberField
open Rules (IsOpenProfile)
variable {L : Lin} [World L] {Z Z' Z'' : Flow} {Θ : Integers.Theta L} {M : Cover Θ Z} {N : Cover Θ Z'} {P : Cover Θ Z''} {q : Onto Z Z'}

theorem Restricts.le (r : Restricts M N q) : N.field ≤ M.field := fun _ _ _ m => (r.mem.1 m).1

theorem Restricts.trans {a b} (r : Restricts M N q) (s : Restricts N P a) (e : ∀ z, a (q z) = (b : Onto Z Z'') z) : Restricts M P b where
  mem := ⟨fun m => ⟨r.le (s.le m), fun u h => by rw [← r.act (s.le m), ← s.act m, e, h, P.act.one_apply m]⟩, fun ⟨m, h⟩ =>
    have n := r.mem.2 ⟨m, fun u k => h u (by rw [← e, k, map_one])⟩
    s.mem.2 ⟨n, q.surjective.forall.2 fun u k => (r.act n u).trans (h u (e u ▸ k))⟩⟩
  act m u := by rw [← e, s.act m, r.act (s.le m)]

theorem exists_sup [HasCopies L] (N : Cover Θ Z') (P : Cover Θ Z'') (h : Z'.Lie) (k : Z''.Lie) : ∃ (Z : Flow) (M : Cover Θ Z) (a b : _), Z.Lie ∧
    Restricts M N a ∧ Restricts M P b ∧ (∀ z, a z = 1 → b z = 1 → z = 1) ∧ M.field = N.field ⊔ P.field := by
  obtain ⟨Y, Ω, le⟩ := exists_compositum (Z := Bool.rec Z' Z'') (Bool.rec N P)
  obtain ⟨a, x⟩ := exists_restricts Ω N (le false); obtain ⟨b, y⟩ := exists_restricts Ω P (le true)
  obtain ⟨Z, q, lie, ker⟩ := a.exists_compositum b h k
  obtain ⟨M, r⟩ := exists_quotient Ω q
  have down {Z'} {N : Cover Θ Z'} {a} (x : Restricts Ω N a) (h : ∀ u, q u = 1 → a u = 1) : ∃ c, Restricts M N c ∧ ∀ u, c (q u) = a u :=
    (exists_restricts M N fun _ _ _ m => r.mem.2 ⟨x.le m, fun u e => (x.mem.1 m).2 u (h u e)⟩).imp fun c s =>
      ⟨s, fun u => eq_of_act N (by simp) fun _ _ X m => by rw [s.act m, r.act (s.le m), x.act m]⟩
  obtain ⟨c, x, e⟩ := down x fun u h => ((ker u).1 h).1; obtain ⟨d, y, f⟩ := down y fun u h => ((ker u).1 h).2
  have inj : ∀ z, c z = 1 → d z = 1 → z = 1 := q.surjective.forall.2 fun u h k => (ker u).2 ⟨e u ▸ h, f u ▸ k⟩
  refine ⟨Z, M, c, d, lie, x, y, inj, le_antisymm ?_ (sup_le x.le y.le)⟩
  intro ι _ X m
  refine M.facts.intermediate (N.le.trans le_sup_left) (sup_le x.le y.le) m fun g fix => ?_
  have one {Z'} {Q : Cover Θ Z'} {c} (x : Restricts M Q c) (l : Q.field ≤ N.field ⊔ P.field) : c g = 1 :=
    Q.faithful _ ((c.pos_hom _).trans g.2) fun _ _ X m => (x.act m _).trans (fix _ _ (l m))
  exact (Subtype.ext (inj _ (one x le_sup_left) (one y le_sup_right)) : g = 1) ▸ M.act.one_apply m

variable [Sheaves L] [Places L] {F : Frobenii Θ.primes}

theorem Restricts.frob_eq (r : Restricts M N q) {c : Curve Θ.primes Z} {c' : Curve Θ.primes Z'} (b : c.BelongsTo M) (b' : c'.BelongsTo N) (p)
    (g : p ∈ c.good ∩ c'.good) : ∀ᵐ v ∂placesOver Θ.primes p, q (c.frob (p, v)) = c'.frob (p, v) := by
  filter_upwards [b.periods p g.1, b'.periods p g.2] with v e e'
  obtain ⟨n, h⟩ := Subgroup.mem_zpowers_iff.1 (e'.subset (r.period (e.superset (Subgroup.mem_zpowers _))))
  obtain rfl : n = 1 := by simpa [c.pos_frob, c'.pos_frob, (log_prime_pos p).ne'] using congrArg Z'.pos h
  simpa using h.symm

theorem exists_ofField (T : Tower F M.act) : ∃ C, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E], ∃ (Y : Flow) (q : Onto Z Y) (lie e : _),
    (T.curve q lie).OfField F ∅ C E e ∧ ∀ z (g : Y.ker), q z = g → e g = GalQ.res E (T.galois z) := by
  refine T.energy_strip.imp fun C hC E _ _ => ?_
  obtain ⟨Y, q, c, lie, (e : ∀ z, c (q z) = GalQ.res E (T.galois z)), inj, real, good⟩ :=
    T.exists_finite_curve ⟨GalQ.res E, InfiniteGalois.restrictNormalHom_continuous E⟩
  have phase z : c (Y.phase z) = c z := by rw [Y.phase_apply, map_mul, ← real, e, T.galois_real, map_one, one_mul]
  let j : Y.ker ≃* Gal(E/ℚ) := .ofBijective (c.toMonoidHom.comp Y.ker.subtype) ⟨fun x y h => Subtype.ext (inj x y (x.2.trans y.2.symm) h),
    (GalQ.res_surjective E).forall.2 fun σ => let ⟨z, a, b⟩ := T.exists_galois_eq σ 0; ⟨⟨q z, (q.pos_hom z).trans a⟩, b ▸ e z⟩⟩
  refine ⟨Y, q, lie, j, ⟨fun p _ n => good p (T.pos_inertia p) fun σ m => (GalQ.res_eq_one E).2 ((inertia_le_iff_not_dvd E p.2).2 n m),
    fun p _ _ => (T.galois_frob p).mono fun v g x => ?_, fun ξ g h pos ι m => ?_⟩, fun z g h => (congrArg c h).symm.trans (e z)⟩
  · rw [show j ((T.curve q lie).colour (p, v)) = GalQ.res E (F (p, v)) from (phase _).trans (by rw [T.frob_curve, e, g])]
    exact AlgEquiv.restrictNormalHom_apply ..
  obtain ⟨σ, s⟩ := GalQ.res_surjective E (c g)
  have k z : Y.phase z = g ↔ c z = c g := ⟨fun h => by rw [← h, phase], fun h => inj _ _ ((Y.pos_phase z).trans g.2.symm) ((phase z).trans h)⟩
  have := Finite.of_equiv _ j.symm.1
  have o : IsOpenProfile (stripOf h ξ ι g) := FullCurveStrips.isOpen_strip pos.le
  have x : stripOf h ξ ι g ∘ q = constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ σ⁻¹ * T.galois z ∈ E.fixingSubgroup} := by
    classical
    ext z; simp only [stripOf, constIndicatorProfile, Function.comp, indicator, mem_ofPred, k, q.pos_hom, e, ← GalQ.res_eq_one, map_mul, map_inv, s, inv_mul_eq_one, eq_comm (a := c g)]
  rw [T.energy_curve q lie o, ← q.comass_comp o.lsc.measurable, x]
  exact hC E σ ξ h pos ι m

theorem exists_code (T : Tower F M.act) (q : Onto Z Z') {Y : L.Sub Unit} (n : M.field Y) (fix : ∀ u, q u = 1 → M.act u Y = Y) :
    ∃ x, IsCode Θ.primes (q ∘ T.frob) x ∧ ∀ z, x (q z) = M.act z Y := by
  obtain ⟨x, e⟩ : ∃ x : Z' → L.Sub Unit, ∀ z, x (q z) = M.act z Y := ⟨fun z => M.act (Function.surjInv q.surjective z) Y, fun z => by
    dsimp only
    rw [← inv_mul_cancel_right (Function.surjInv ..) z, M.act.mul_apply _ _ n, fix (_ * _) (by simp [Function.surjInv_eq q.surjective])]⟩
  have c := T.isCode n
  refine ⟨x, ⟨Metric.uniformContinuous_iff.2 fun ε p => ?_, fun ε p => (c.cheap ε p).imp fun A k => q.surjective.forall.2 fun z => by simpa [e] using k z,
    fun ε p => (c.crosses ε p).imp fun h k => ⟨k.1, q.surjective.forall.2 fun z => by simpa only [Function.comp, ← map_inv, ← map_mul, e, q.exp_hom] using k.2 z⟩⟩, e⟩
  have cx : Continuous x := q.isOpenQuotientMap.isQuotientMap.continuous_iff.2 (by simpa only [Function.comp_def, e] using M.act.continuous n)
  refine (Metric.continuous_iff.1 cx 1 ε p).imp fun r k => ⟨k.1, q.surjective.forall₂.2 fun a b d => ?_⟩
  have := k.2 (q (a * b⁻¹)) (by rwa [← dist_mul_right _ _ (q b), ← map_mul, inv_mul_cancel_right, one_mul])
  rw [← map_one q.hom, e, e, ← (M.act b).dist_eq (M.act.mem _ n) (M.act.mem _ n), ← M.act.mul_apply _ _ n, ← M.act.mul_apply _ _ n] at this
  simpa [e] using this

theorem Energies.allCurves [HasCopies L] {E} (H : Energies Θ F E)
    (recurs : ∀ {A}, Recurrent Θ.primes A → ∃ (Z : Flow) (M : Cover Θ Z), HasTower F M ∧ LiesAlong M.act A) : Nonempty (AllCurves Θ F) := by
  choose c b energy good using @H.curve
  have self {Z} (N : Cover Θ Z) : Restricts N N (.ofHom (.id _)) := ⟨by simp +contextual, fun _ _ => rfl⟩
  have unram {Z} {N : Cover Θ Z} {c : Curve Θ.primes Z} (b : c.BelongsTo N) {p} (g : p ∈ c.good) :
      ∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1 := (b.periods p g).mono fun v e u m z => by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (e.subset m)
    rw [Z.pos_zpow, c.pos_frob, mul_eq_zero_iff_right (log_prime_pos p).ne', Int.cast_eq_zero] at z; simp [z]
  have covers {Z Z'} {M : Cover Θ Z} {N : Cover Θ Z'} {q} (h h') (r : Restricts M N q) : (c M h).Covers (c N h').toCurve q :=
    ⟨r.frob_eq (b ..) (b ..), fun o => by rw [energy, energy, H.pull h' r o]⟩
  have both {Z Z₁ Z₂} {M : Cover Θ Z} {N₁ : Cover Θ Z₁} {N₂ : Cover Θ Z₂} {q₁ q₂} (h h₁ h₂) (x : Restricts M N₁ q₁) (y : Restricts M N₂ q₂)
      (i : ∀ z, q₁ z = 1 → q₂ z = 1 → z = 1) : (c N₁ h₁).good ∩ (c N₂ h₂).good ⊆ (c M h).good := fun p g => good _ _ _ <| by
    filter_upwards [unram (b ..) g.1, unram (b ..) g.2] with v s t u m z using i u (s _ (x.period m) (by simpa)) (t _ (y.period m) (by simpa))
  obtain ⟨Z, M, T, tower⟩ := H.tower
  obtain ⟨C, fields⟩ := exists_ofField T
  have of {Y} {N : Cover Θ Y} {q} (r : Restricts M N q) {h} {E : IntermediateField ℚ Qbar} [NumberField E] [IsGalois ℚ E] {e}
      (o : (T.curve q h).OfField F ∅ C E e) : (c N h).OfField F ∅ C E e := by
    have g p m n := good N h p (unram (tower h r).1 (o.good p m n))
    have := Finite.of_equiv _ e.symm.1
    refine ⟨g, fun p m n => ?_, fun ξ g t pos => by rw [energy]; exact fun ι => (tower h r).2 _ (FullCurveStrips.isOpen_strip (ξ := ξ) (ι := ι) (g := g) pos.le) ▸ o.energy ξ g t pos ι⟩
    filter_upwards [o.frob p m n, (self N).frob_eq (b N h) (tower h r).1 p ⟨g p m n, o.good p m n⟩] with v k (x : (c N h).frob _ = _)
    simpa only [Curve.colour, x] using k
  refine ⟨c, b, fun N h p => ⟨unram (b ..), good N h p⟩,
    fun h h' l => (exists_restricts _ _ l).imp fun q r => ⟨fun _ _ _ => ⟨r.mem, r.act⟩, covers h h' r⟩, fun N₁ N₂ h₁ h₂ => ?_, ?_,
    fun ⟨_, h, _⟩ => h, ⟨C, fun E _ _ => ?_⟩, ?_, fun {A} h => ?_⟩
  · obtain ⟨Z, M, _, _, h, x, y, i, e⟩ := exists_sup N₁ N₂ h₁ h₂
    exact ⟨Z, M, h, e, both h h₁ h₂ x y i⟩
  · obtain ⟨Z₀, a, ker⟩ : ∃ (Z₀ : Flow) (a : Onto Z Z₀), ∀ u, a u = 1 ↔ Z.pos u = 0 ∧ T.galois u = 1 :=
      ⟨_, .ofHom (Z.toQuotient (Z.ker ⊓ T.galois.1.ker) (Z.isCompact_ker.isClosed.inter (isClosed_singleton.preimage T.galois.2)) inf_le_left),
        fun _ => Flow.toQuotient_eq_one⟩
    obtain ⟨σ, eq⟩ := a.exists_factor T.galois fun u h => ((ker u).1 h).2
    obtain ⟨M₀, r₀⟩ := exists_quotient M a
    let j : Z₀.ker ≃* GalQ := .ofBijective (σ.1.comp Z₀.ker.subtype) ⟨(injective_iff_map_eq_one _).2 (Subtype.forall.2 (a.surjective.forall.2 fun u m h =>
      Subtype.ext ((ker u).2 ⟨a.pos_hom u ▸ m, eq u ▸ h⟩))), fun g => let ⟨z, x, y⟩ := T.exists_galois_eq g 0; ⟨⟨a z, (a.pos_hom z).trans x⟩, y ▸ eq z⟩⟩
    have cj : Continuous j.1 := σ.2.comp continuous_subtype_val
    refine ⟨C, Z₀, M₀, ⟨j, cj, cj.continuous_symm_of_equiv_compact_to_t2⟩, fun E _ _ => ?_⟩
    obtain ⟨Y, q, h, e, o, res⟩ := fields E
    obtain ⟨d, comp⟩ := a.exists_comp q fun u h => have ⟨x, y⟩ := (ker u).1 h
      congrArg Subtype.val (e.map_eq_one_iff.1 ((res u ⟨q u, (q.pos_hom u).trans x⟩ rfl).trans (by rw [y, map_one])))
    obtain ⟨N, r⟩ := exists_quotient M₀ d
    refine ⟨Y, N, h, d, e, fun _ _ _ => ⟨r.mem, r.act⟩, of (r₀.trans r comp) o, Subtype.forall.2 (a.surjective.forall.2 fun u m g k x => ?_)⟩
    rw [res u g (comp u ▸ k), ← eq]; exact AlgEquiv.restrictNormalHom_apply ..
  · obtain ⟨Y, q, h, e, o, -⟩ := fields E
    obtain ⟨N, r⟩ := exists_quotient M q
    exact ⟨Y, _, ⟨N, h, rfl⟩, e, of r o⟩
  · rintro Z₁ Z₂ _ _ ⟨N₁, h₁, rfl⟩ ⟨N₂, h₂, rfl⟩
    obtain ⟨Z, M, _, _, h, x, y, i, -⟩ := exists_sup N₁ N₂ h₁ h₂
    exact ⟨Z, _, ⟨M, h, rfl⟩, _, _, covers _ _ x, covers _ _ y, i, both h h₁ h₂ x y i⟩
  obtain ⟨Z, M, ⟨T, k⟩, m, line⟩ := recurs h
  refine ⟨Z, T.frob, _, T.measurable_frob, T.pos_frob, T.equidistributed, T.isCode m, line, fun ε e => ?_, fun Y q h => ?_⟩
  · obtain ⟨Y, q, X, h, n, d, fix⟩ := T.exists_lie m e
    obtain ⟨x, code, e⟩ := exists_code T q n fix
    exact ⟨Y, q, x, h, code, fun z => by rw [e, PartialRankEmbedding.dist_eq _ m n]; exact d.le⟩
  obtain ⟨N, x, -⟩ := k Y q h
  refine ⟨_, ⟨N, h, rfl⟩, fun ε e => most_iff.2 (most_le_likely (likely_of_ae (((c N h).eventually_good.and (T.curve q h).eventually_good).mono fun p g => ?_)))⟩
  filter_upwards [(self N).frob_eq (b N h) x p g] with v (x : (c N h).frob _ = _) using by simp [x, T.frob_curve, e.le]

end GaussianFoundations.Motives.GaloisCurveConstruction
