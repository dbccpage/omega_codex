import Gln.GaussianModel.Foundations.Statement.FullGaloisGroup
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Group
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.LargeExtension

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology MeasureTheory Matrix Systems Function
open Zeros (toKer)
open Integers (placesOver Cover)
open Motives (Onto Frobenii)
open Motives.GaloisCurveConstruction (Restricts)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {F : Frobenii Θ.primes} {Z Z₀ Z₁ : Flow} {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : ℚ_[ℓ] →+* ℂ} {K : Type} [Group K] [TopologicalSpace K]

theorem forall_of_places [IsTopologicalGroup K] [CompactSpace K] (T : Tower Θ.primes Z) (f : Z →ₜ* K) {C : Set K} (c : IsClosed C)
    (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, f (T.θ (p, v)) ∈ C) (z) : f z ∈ C := c.closure_subset <| mem_closure_iff_nhds.2 fun V n => by
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (1, f z) _ (one_mul _) n)
  obtain ⟨j, i, ω, m, near⟩ := (((mapClusterPt_one_atTop_pow (f (Z.real 1))).frequently a).and_eventually
    (tendsto_natCast_atTop_atTop.eventually (exists_near T (P := fun ω => f (T.θ ω) ∈ C) h (f.continuous.tendsto z b)))).exists
  exact ⟨_, by simpa [← map_pow, ← Z.real_nat_mul, Z.real_neg] using sub (Set.mk_mem_prod i near), m⟩

def colour (T : Frobenius Θ.primes Z) : Z →ₜ* T.above ⊥ := ⟨Z.phase.codRestrict _ fun z => ⟨Z.pos_phase z, mem_rational _⟩, Z.continuous_phase.subtype_mk _⟩

theorem colour_coe {T : Frobenius Θ.primes Z} (g : T.above ⊥) : colour T g = g := Subtype.ext (congrArg Subtype.val (Zeros.toKer_coe Z ⟨g, g.2.1⟩) :)

open scoped ComplexOrder in
theorem eq_one_of_trace {n} {A : unitaryGroup (Fin n) ℂ} (h : A.1.trace = n) : A = 1 :=
  Subtype.ext <| sub_eq_zero.1 <| trace_conjTranspose_mul_self_eq_zero_iff.1 <| by simp [mul_sub, sub_mul, show A.1ᴴ * A.1 = 1 from A.2.1, h]

variable (G : Ground Θ F) {E : Extension Θ F Z} {E₀ : Extension Θ F Z₀} {E₁ : Extension Θ F Z₁} {r : Onto Z₁ Z} {r₀ : Onto Z₁ Z₀}
include G

theorem restrict_θ [T1Space K] (h : Restricts E₁.toCover E.toCover r) (f : Z →ₜ* K) (lie : Galois.NoSmallSubgroups K) :
    ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, f (r (E₁.θ (p, v))) = f (E.θ (p, v)) := by
  have := G.large
  obtain ⟨Z', q, f', lie, e, -⟩ := Onto.exists_lie f lie
  obtain ⟨N, b, res⟩ := G.belongsTo E q lie
  filter_upwards [eventually_period G E b] with p k
  filter_upwards [k, E₁.period p] with v k m
  rw [← e, ← e, k _ (Restricts.period ⟨(res _ _).1, (res _ _).2⟩ (h.period m)) (by simp [E₁.pos_θ])]

theorem restrict_galois (h : Restricts E₁.toCover E.toCover r) (z) : E.galois (r z) = E₁.galois z := by_contra fun ne => by
  obtain ⟨k, _, _, sub⟩ := Motives.GalQ.exists_field (compl_singleton_mem_nhds (Ne.symm (mt inv_mul_eq_one.1 ne)))
  have : k.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois k).2 ‹_›
  have := QuotientGroup.discreteTopology k.fixingSubgroup_isOpen
  let f : GalQ →ₜ* GalQ ⧸ k.fixingSubgroup := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  refine sub (QuotientGroup.eq.1 (forall_of_places (G.tower E₁) (((f.comp E.galois).comp r.hom).prod (f.comp E₁.galois)) isClosed_diagonal ?_ z)) rfl
  filter_upwards [restrict_θ G h (f.comp E.galois) Motives.Local.noSmall_discrete] with p k
  filter_upwards [k, E.galois_θ p, E₁.galois_θ p] with v k a b using k.trans (congrArg f (a.trans b.symm))

variable [Calculus] [Weights] {S : System ⊥ ℓ} {U : Motive S ι}

theorem restrict_trace (h : Restricts E₁.toCover E.toCover r) (h₀ : Restricts E₁.toCover E₀.toCover r₀) {w w₀ π π₀} (a : E.Realises U w π)
    (b : E₀.Realises U w₀ π₀) (z) : (π (colour _ (r z))).1.trace = (π₀ (colour _ (r₀ z))).1.trace := by
  obtain rfl := (PureSystem.hasWeight_iff.1 a.weight).unique (PureSystem.hasWeight_iff.1 b.weight) U.isMotive.isIrr
  have : CompactSpace (unitaryGroup (Fin U.d) ℂ) := isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset
    isClosed_unitary fun _ m i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary m i j)
  refine forall_of_places (G.tower E₁) (((π.comp (colour _)).comp r.hom).prod ((π₀.comp (colour _)).comp r₀.hom))
    (C := {A | A.1.1.trace = A.2.1.trace}) (isClosed_eq (by fun_prop) (by fun_prop)) ?_ z
  have val {Z} {E : Extension Θ F Z} {r π} (h : Restricts E₁.toCover E.toCover r) (a : E.Realises U w π) : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver Θ.primes p,
      (π (colour _ (r (E₁.θ (p, v))))).1.trace = ((U.ρ ⟨F (p, v), mem_rational _⟩).charpoly.roots.map (· / ((((p : ℝ) ^ 1) ^ ((w : ℝ) / 2) : ℝ) : ℂ))).sum := by
    filter_upwards [restrict_θ G h (π.comp (colour _)) Motives.Local.noSmall_unitary, a.roots] with p k a
    filter_upwards [k, a, E.galois_θ p] with v (k : π (colour _ _) = π (colour _ _)) a e
    rw [k, trace_eq_sum_roots_charpoly, a 1 _ ⟨F (p, v), mem_rational _⟩ (by rw [pow_one]; rfl) (by rw [pow_one, e])]
  filter_upwards [val h a, val h₀ b] with p a b
  filter_upwards [a, b] with v a b using a.trans b.symm

variable (E₀) in
theorem hasFieldsOfMotives [P : HasPackets (G.tower E₀)] : HasFieldsOfMotives Θ F := fun ℓ _ ι => by
  have := G.large
  let 𝒢 := lift (G.tower E₀)
  obtain ⟨Z', Q, ker⟩ : ∃ (Z' : Flow) (Q : Z₀.Hom Z'), ∀ z, Q z = 1 ↔ Z₀.pos z = 0 ∧ toKer Z₀ z ∈ 𝒢.null ι :=
    ⟨_, Z₀.toQuotient (Z₀.ker ⊓ (𝒢.null ι).comap (toKer Z₀)) (Z₀.isCompact_ker.isClosed.inter (𝒢.isClosed_null.preimage (Zeros.continuous_toKer Z₀))) inf_le_left,
      fun _ => Flow.toQuotient_eq_one⟩
  let q₀ : Onto Z₀ Z' := ⟨Q.1, Q.surjective, Q.pos_map⟩
  obtain ⟨N, res⟩ := Motives.GaloisCurveConstruction.exists_quotient E₀.toCover q₀
  obtain ⟨f, val⟩ : ∃ f : Z₀.ker →ₜ* Z'.ker, ∀ g, f g = Q g :=
    ⟨⟨.mk' (fun g => ⟨Q g, by simp⟩) (by simp), ((map_continuous Q).comp continuous_subtype_val).subtype_mk (by simp)⟩, fun _ => rfl⟩
  have up {z} {g : Z'.ker} (e : Q z = g) : f (toKer Z₀ z) = g := Subtype.ext (by simp [val, Zeros.coe_toKer, Z₀.phase_apply, ← Q.pos_map z, e])
  obtain ⟨𝒢', one, galois, frob, real⟩ := 𝒢.exists_oneGroup (ι := ι) f (fun g => (Q.surjective g).elim fun _ e => ⟨_, up e⟩) (by simp [Subtype.ext_iff, val, ker])
  refine ⟨Z', N, 𝒢', one, fun {Y} q lie => ?_, fun {Z} E all => ?_⟩
  · let s : Onto Z₀ Y := ⟨q.hom.comp Q.1, q.surjective.comp Q.surjective, fun z => (q.pos_hom _).trans (Q.pos_map z)⟩
    obtain ⟨M, b, m⟩ := G.belongsTo E₀ s lie
    filter_upwards [eventually_period G E₀ b, eventually_isConj G E₀ s lie] with p a c
    filter_upwards [a, c, E₀.period p] with v a c i
    refine ⟨⟨_, res.period i, (Q.pos_map _).trans (E₀.pos_θ _)⟩, fun u i e => ?_⟩
    obtain ⟨u, j, rfl⟩ := res.lift i
    rw [frob, val, lift_frob, ← (G.tower E₀).pos_cls, ← Q.map_real, ← map_mul, Zeros.coe_toKer, Z₀.real_mul_phase]
    exact (a _ (Restricts.period ⟨(m _ _).1, (m _ _).2⟩ j) ((q.pos_hom _).trans e) ▸ c.symm :)
  obtain ⟨Z₁, E₁, le⟩ := G.exists_extension (fun n => n.casesOn Z fun _ => Z₀) fun n => n.casesOn E.toCover fun _ => E₀.toCover
  obtain ⟨r, h⟩ := Motives.GaloisCurveConstruction.exists_restricts E₁.toCover E.toCover (le 0)
  obtain ⟨r₀, h₀⟩ := Motives.GaloisCurveConstruction.exists_restricts E₁.toCover E₀.toCover (le 1)
  have trace {S : System ⊥ ℓ} {U : Motive S ι} {w π} (a : E.Realises U w π) (z) : 𝒢.real ⊤ U.char (toKer Z₀ (r₀ z)) = (π (colour _ (r z))).1.trace := by
    obtain ⟨w₀, π₀, b⟩ := P.theorems.one U
    obtain ⟨ρ, m, -, e⟩ := matches_of_realises b
    rw [restrict_trace G h h₀ a b, ← IntermediateField.fixingSubgroup_bot, m.real_eq, char_of_mem (matrices ρ) (mem_rational _), matrices_apply, e]; rfl
  have key {S : System ⊥ ℓ} {U : Motive S ι} {w π} (a : E.Realises U w π) (z) : toKer Z₀ (r₀ z) ∈ kernel (𝒢.real ⊤ U.char) ↔ π (colour _ (r z)) = 1 := by
    refine ⟨fun k => eq_one_of_trace (by simpa [trace a] using (k 1).trans (by simpa using trace a 1)), fun e g => ?_⟩
    obtain ⟨x, k⟩ := r₀.surjective g
    rw [← Zeros.toKer_coe Z₀ g, ← k, ← map_mul, ← map_mul, trace a, trace a]; simp [e]
  have common (z) : Q (r₀ z) = 1 ↔ r z ∈ commonKernel E.toFrobenius ι := by
    rw [ker, r₀.pos_hom, ← r.pos_hom, 𝒢.mem_null]
    refine ⟨fun ⟨p, k⟩ => ⟨⟨r z, p, mem_rational _⟩, rfl, fun S U w π a => (congrArg π (colour_coe _)).symm.trans ((key a z).1 (k _ (by simpa using U.isMotive)))⟩,
      fun ⟨g, e, k⟩ => ⟨e ▸ g.2.1, fun u ⟨f, s, m⟩ => ?_⟩⟩
    obtain ⟨S, rfl⟩ := s.exists_rational
    obtain ⟨U, rfl⟩ := (Links.mem_pieces (S := S) (ι := ι) (u := u)).1 (by simpa using m)
    obtain ⟨w, π, a⟩ := all S U
    rw [key a, ← e, colour_coe, k S U w π a]
  obtain ⟨q, e⟩ := r.exists_comp ⟨Q.1.comp r₀.hom, Q.surjective.comp r₀.surjective, fun z => (Q.pos_map _).trans (r₀.pos_hom z)⟩
    fun z e => (common z).2 ⟨1, e.symm, by simp⟩
  replace e (z) : q (r z) = Q (r₀ z) := e z
  refine ⟨q, fun _ _ X => ?_, r.surjective.forall.2 fun z => e z ▸ common z, r.surjective.forall.2 fun z g k => ?_, fun a m g g' k => ?_⟩
  · have through {Z Y} {M : Cover Θ Z} {r} (h : Restricts E₁.toCover M r) (q : Onto Z Y) :
        (M.field X ∧ ∀ u, q u = 1 → M.act u X = X) ↔ E₁.field X ∧ ∀ u, q (r u) = 1 → E₁.act u X = X :=
      ⟨fun ⟨m, k⟩ => ⟨(h.mem.1 m).1, fun u e => h.act m u ▸ k _ e⟩, fun ⟨m, k⟩ =>
        have m := h.mem.2 ⟨m, fun u e => k u (by simp [e])⟩; ⟨m, r.surjective.forall.2 fun u e => (h.act m u).trans (k u e)⟩⟩
    have iff := (res.mem.trans (through h₀ q₀)).trans (by simpa only [e] using! (through h q).symm : _ ↔ E.field X ∧ ∀ u, q u = 1 → E.act u X = X)
    exact ⟨iff, fun m => r.surjective.forall.2 fun u => by rw [e, h.act (iff.1 m).1, ← h₀.act (res.mem.1 m).1]; exact res.act m _⟩
  · rw [← up ((e z).symm.trans k), galois, restrict_galois G h, ← restrict_galois G h₀]; exact Packets.galois_phase (G.tower E₀) _
  · obtain ⟨z, i⟩ := r.surjective g
    have : 𝒢'.IsDense := ⟨one.dense⟩
    rw [← matrices_apply, ← char_coe, ← m.real_eq, ← up (g := g') ((e z).symm.trans (i ▸ k)), real _ _ (Motive.isMotive _), ← colour_coe g, ← i, ← trace a]
    simp only [IntermediateField.fixingSubgroup_bot]

omit G [Calculus] [Weights] in
theorem HasFieldsOfMotives.oneGroup (h : HasFieldsOfMotives Θ F) : OneGroup := fun ℓ _ ι =>
  let ⟨_, _, 𝒢, h⟩ := h ℓ ι; ⟨_, _, _, 𝒢, inferInstance, inferInstance, h.group⟩

end GaussianFoundations.SlidingFunctions.Consequences
