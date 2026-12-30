import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.InducedCharacters
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.PureSystems

noncomputable section
namespace SteinbergRankThree.Full
open Filter GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems Automorphic.Tower
open Automorphic (ind)
open GaussianFoundations.Motives (inertia)
open Weights.Statement (Place)

theorem cycles_of_mem {G ι : Type} [Group G] {H : Subgroup G} {θ : G} {g : ι → G} {f : ι → ℕ} (pos : ∀ i, 0 < f i)
    (per : ∀ i (j : ℕ), (g i)⁻¹ * θ ^ j * g i ∈ H ↔ f i ∣ j) (sep : ∀ i i' (j : ℕ), (g i)⁻¹ * θ ^ j * g i' ∈ H → i = i')
    (all : ∀ y, ∃ i, ∃ j : ℕ, y⁻¹ * θ ^ j * g i ∈ H) : Cycles H (.id G) θ (fun i => (g i)⁻¹ * θ * g i) f := by
  have eq {u x y : G} : y⁻¹ * u * x ∈ H ↔ u • (x : G ⧸ H) = y := by rw [eq_comm, mul_assoc]; exact QuotientGroup.eq.symm
  simp only [eq] at per sep all
  refine ⟨g, fun _ => rfl, fun x y e => ?_, QuotientGroup.mk_surjective.forall.2 fun y => ?_⟩
  · wlog l : x.2.1 ≤ y.2.1 generalizing x y
    · exact (this y x e.symm (le_of_not_ge l)).symm
    obtain ⟨⟨i, a, p⟩, ⟨i', b, q⟩⟩ := x, y
    obtain ⟨c, rfl : b = a + c⟩ := Nat.exists_eq_add_of_le l
    simp only [pow_add, mul_smul, smul_left_cancel_iff] at e
    obtain rfl := sep _ _ _ e.symm
    obtain rfl := Nat.eq_zero_of_dvd_of_lt ((per ..).1 e.symm) (by omega)
    rfl
  obtain ⟨i, j, e⟩ := all y
  rw [← Nat.mod_add_div j (f i), pow_add, mul_smul, (per ..).2 (dvd_mul_right ..)] at e
  exact ⟨⟨i, _, j.mod_lt (pos i)⟩, e⟩

variable {Y : Flow} (𝒢 : Consequences.Lift Y)

theorem exists_frobenii (k : IntermediateField ℚ Qbar) [NumberField k] (p : ℕ) (q : p.Prime) (l : inertia p ≤ k.fixingSubgroup) :
    ∃ Fr : Place k → 𝒢.above k, (∀ 𝔭, primeOf 𝔭 = p → IsConj (𝒢.frob p ^ degOf 𝔭) (Fr 𝔭) ∧ ∃ σ, IsFrobAt 𝔭 σ ∧ σ.1⁻¹ * 𝒢.galois (Fr 𝔭) ∈ inertia p) ∧
      ∀ φ : 𝒢.above k → ℂ, (∀ w s, φ (s * w * s⁻¹) = φ w) → ∀ j : ℕ,
        ind φ (𝒢.frob p ^ j) = ∑ 𝔭 ∈ idealsOver k p, if degOf 𝔭 ∣ j then degOf 𝔭 * φ (Fr 𝔭 ^ (j / degOf 𝔭)) else 0 := by
  obtain ⟨τ, f, i⟩ := 𝒢.isFrobenius q
  obtain ⟨P, range, sel, eq⟩ := Ideals.exists_selects (k := k) q f l
  choose! g e using fun 𝔭 h => 𝒢.surjective.exists.1 ((range 𝔭).1 h)
  have mod (x y : Y) (j : ℕ) : ((𝒢.galois x)⁻¹ * τ ^ j * 𝒢.galois y)⁻¹ * 𝒢.galois (x⁻¹ * 𝒢.frob p ^ j * y) ∈ inertia p :=
    QuotientGroup.eq.1 (by simp [QuotientGroup.eq.2 i])
  have mem (x y : Y) (j : ℕ) : x⁻¹ * 𝒢.frob p ^ j * y ∈ 𝒢.above k ↔ (𝒢.galois x)⁻¹ * τ ^ j * 𝒢.galois y ∈ k.fixingSubgroup := by
    rw [← k.fixingSubgroup.mul_mem_cancel_right (l (mod x y j)), mul_inv_cancel_left]; rfl
  have pow {G : Type} [Group G] (a b : G) (j : ℕ) : (a⁻¹ * b * a) ^ j = a⁻¹ * b ^ j * a := by simpa using conj_pow (a := a⁻¹) (b := b) (i := j)
  have per 𝔭 (h : primeOf 𝔭 = p) (j : ℕ) : (g 𝔭)⁻¹ * 𝒢.frob p ^ j * g 𝔭 ∈ 𝒢.above k ↔ degOf 𝔭 ∣ j := by rw [mem, ← pow, (sel _).pow_mem, e _ h]
  choose! Fr val using fun 𝔭 h => (⟨⟨_, (per 𝔭 h _).2 dvd_rfl⟩, rfl⟩ : ∃ w : 𝒢.above k, w = (g 𝔭)⁻¹ * 𝒢.frob p ^ degOf 𝔭 * g 𝔭)
  refine ⟨Fr, fun 𝔭 h => ⟨isConj_iff.2 ⟨(g 𝔭)⁻¹, by simp [val _ h]⟩, _, cast (congrArg (IsFrobAt · _) (e _ h)) (sel (𝒢.galois (g 𝔭))).isFrobAt, ?_⟩, fun φ cl j => ?_⟩
  · simpa only [e _ h, val _ h, pow] using mod _ _ _
  have h (𝔭 : idealsOver k p) : primeOf 𝔭.1 = p := Ideals.mem_idealsOver.1 𝔭.2
  rw [← Finset.sum_coe_sort]
  refine (cycles_of_mem (ι := idealsOver k p) (g := fun 𝔭 => g 𝔭.1) (f := fun 𝔭 => degOf 𝔭.1) (fun _ => Ideals.degOf_pos _) (fun 𝔭 => per _ (h 𝔭))
    (fun 𝔭 𝔮 j m => Subtype.ext ?_) fun y => ?_).ind_eq Function.surjective_id (fun _ => Ideals.degOf_pos _) (w := fun 𝔭 : idealsOver k p => Fr 𝔭)
    (fun 𝔭 => by rw [val _ (h 𝔭), pow]) (by rintro w u (rfl : w.1 = u); exact ⟨w.2, rfl⟩) cl (.refl _)
  · rw [← e _ (h 𝔭), ← e _ (h 𝔮)]; exact (eq ..).2 ⟨j, (mem ..).1 m⟩
  have r := (range _).2 ⟨𝒢.galois y, rfl⟩
  exact ⟨⟨_, Ideals.mem_idealsOver.2 r⟩, ((eq ..).1 (e _ r).symm).imp fun _ => (mem ..).2⟩

theorem Copy.localSum_eq {K : Type} [Field K] [NumberField K] (c : Copy K) (g : Place c.k → ℕ → ℂ) {p j : ℕ} (q : p.Prime) (pos : 0 < j) :
    Automorphic.localSum (fun v => g (c.place v)) (p ^ j) =
      Real.log p * ∑ 𝔭 ∈ idealsOver c.k p, if degOf 𝔭 ∣ j then degOf 𝔭 * g 𝔭 (j / degOf 𝔭) else 0 := by
  have norm v : Ideles.pnorm v = primeOf (c.place v) ^ degOf (c.place v) := (c.normOf_eq v).symm.trans (Ideals.normOf_eq _)
  have deg v : degree v = degOf (c.place v) := (congrArg _ (norm v)).trans (ArithmeticFunction.cardFactors_apply_prime_pow (Ideals.prime_primeOf _))
  refine (Automorphic.Tower.localSum_eq (p := ⟨p, q⟩) _ pos).trans (congrArg _ (Finset.sum_equiv c.place (fun v => ?_) fun v _ => by rw [deg]))
  rw [Ideals.mem_idealsOver]
  exact ⟨fun m => (congrArg Nat.minFac ((c.normOf_eq v).trans (pnorm_eq_pow m))).trans (q.pow_minFac (degree_pos v).ne'),
    fun e => Maass.Legs.mem_primesAbove_of_pow (f := degOf (c.place v)) (by rw [norm, e])⟩

theorem hasSystems (h : ∀ {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k 2} {ι} (U : Motive S ι),
    ∃ π : 𝒢.above k →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ, 𝒢.Matches U.ρ π) : HasSystems 𝒢.frob := fun K _ _ => by
  obtain ⟨c⟩ := nonempty_copy K
  choose! Fr frob sum using exists_frobenii 𝒢 c.k
  have o : IsOpen (𝒢.above c.k : Set Y) := c.k.fixingSubgroup_isOpen.preimage 𝒢.galois.2
  have index : (𝒢.above c.k).index = Module.finrank ℚ K :=
    (Subgroup.index_comap_of_surjective _ 𝒢.surjective).trans (c.k.finrank_eq_fixingSubgroup_index.symm.trans c.finrank_eq)
  have large := inertia_le_of_isOpen c.k.fixingSubgroup_isOpen
  refine ⟨_, fun v => Fr (primeOf (c.place v)) (c.place v), ⟨o, index, fun f => index ▸ isChar_induced o f, fun {_ φ} f => large.mono fun p l q j pos => ?_⟩,
    fun {d α} ⟨unit, M, _, _, Q, ρ, e, w, sys, roots⟩ => ?_⟩
  · rw [sum p q (l q) _ f.map_conj, c.localSum_eq (fun 𝔭 n => φ (Fr (primeOf 𝔭) 𝔭 ^ n)) q pos]
    exact congrArg _ (Finset.sum_congr rfl fun 𝔭 m => by rw [Ideals.mem_idealsOver.1 m])
  obtain ⟨ι, x, char, rfl, mot, eig⟩ := exists_motives c sys e
  have key (s : Multiset (GalQ → ℂ)) (mot : ∀ u ∈ s, IsMotive ι c.k.fixingSubgroup u) : ∃ φ, Automorphic.IsChar (s.map dim).sum φ ∧
      ∀ᶠ 𝔭 in cofinite, ∀ j : ℕ, φ (Fr (primeOf 𝔭) 𝔭 ^ j) = ((s.bind (eigen · (frobAt 𝔭).1)).map fun z : ℂ => (z / ‖z‖) ^ j).sum := by
    induction s using Multiset.induction with
    | empty => exact ⟨_, Automorphic.isChar_const 0, by simp⟩
    | cons u s ih =>
      obtain ⟨m, mot⟩ := Multiset.forall_mem_cons.1 mot
      obtain ⟨φ, f, val⟩ := ih mot
      have good := m.eventually_good
      obtain ⟨_, sys, m⟩ := m
      obtain ⟨S, rfl⟩ := sys.exists_system rfl
      obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
      obtain ⟨π, h⟩ := h U
      refine ⟨_, ((Automorphic.isChar_trace ((Submonoid.subtype _).comp π.1) (continuous_subtype_val.comp π.2) fun g => (π g).2).add f).of_eq
        (by simp) fun _ => rfl, ?_⟩
      filter_upwards [val, tendsto_primeOf.eventually (h.and (good.and large))] with 𝔭 val ⟨h, good, l⟩ j
      have q : (primeOf 𝔭).Prime := @Ideals.prime_primeOf c.k c.numberField _ 𝔭
      obtain ⟨conj, σ, fr, i⟩ := frob _ q (l q) 𝔭 rfl
      rw [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ← val, ← eigen_congr fun j => ((good q).apply_pow i j).trans
        ((good q).frobAt_pow U.isMotive.isChar.mem_classes fr (Ideals.isFrobAt_frobAt 𝔭) j)]
      refine congrArg (· + _) (?_ : (π _).1.trace = _)
      rw [map_pow, SubmonoidClass.coe_pow, Motives.Induction.trace_pow]
      erw [h q _ _ conj, eigen_char U.ρ ⟨_, (Fr ..).2⟩]
      exact congrArg _ (Multiset.map_map ..)
  obtain ⟨φ, f, val⟩ := key _ mot
  refine ⟨φ, f.of_eq (char.map_eq dim fun x y a b => Nat.cast_injective (R := ℂ) (by simp [(a.add b).cast_dim, a.cast_dim, b.cast_dim])).symm fun _ => rfl, ?_⟩
  filter_upwards [c.place.injective.tendsto_cofinite.eventually val, eig, roots, unit] with v val eig roots unit j
  rw [val, ← char.eigen_eq_bind (frobAt _).2, eig _ (Ideals.isFrobAt_frobAt _), roots, Multiset.map_map]
  have : Weights.Statement.ResidueFieldSize v ≠ 0 := (Ideles.one_lt_pnorm v).ne_bot
  exact congrArg _ (Multiset.map_congr rfl fun z m => by simp [unit z m, abs_of_nonneg, this])

end SteinbergRankThree.Full
