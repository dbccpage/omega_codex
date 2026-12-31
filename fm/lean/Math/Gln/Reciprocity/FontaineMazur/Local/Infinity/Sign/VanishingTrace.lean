import Gln.Reciprocity.FontaineMazur.Local.Infinity.Sign.Involution
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Sign.RealDigitHalves
import Gln.Reciprocity.FontaineMazur.Local.Infinity.DirectSum
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.ComplexConjugation

noncomputable section

open MeasureTheory Set Real Filter FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open FontaineMazurTheory.Local.Lattice (levels RealDigits)
open FontaineMazurTheory.Local.Groups (conjugations)
open scoped Matrix

namespace FontaineMazurTheory.Local.Infinity.Sign

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {v : T.Place}

section

variable {ι : Type} [Fintype ι] {U : K → Matrix ι ι ℂ}

variable (T U) in
structure IsUnitary : Prop where
  one : ∀ i j, (i = j → U 1 i j = 1) ∧ (i ≠ j → U 1 i j = 0)
  star : ∀ a, (U a)ᴴ = U a⁻¹
  mul : ∀ {a b}, T.gal a = 1 ∨ T.gal b = 1 ∨ T.gal (a * b) = 1 → U (a * b) = U a * U b

variable (v) in
def coset : Set (Pt K) := {φ ∈ localSet (T.kernel v) | T.gal φ.sheet ≠ 1}

theorem inv_mem_coset {φ} (m : φ ∈ coset v) : φ⁻¹ ∈ coset v := ⟨(T.isLocalKernel v).inv_mem m.1, by simpa using m.2⟩

theorem gal_mul_eq_one (real : T.IsRealPlace v) {φ ψ} (m : φ ∈ coset v) (m' : ψ ∈ coset v) : T.gal (φ.sheet * ψ.sheet) = 1 := by
  obtain ⟨j, -, -, -, two⟩ := real.exists_conj
  rw [map_mul, (two ψ m'.1).resolve_left m'.2, ← (two _ (inv_mem_coset m).1).resolve_left (inv_mem_coset m).2]
  simp

theorem IsUnitary.exists_swaps [DecidableEq ι] (h : IsUnitary T U) (real : T.IsRealPlace v) (tr : ∀ φ ∈ coset v, (U φ.sheet).trace = 0)
    (β : ℝ) {Φ} (sub : Φ ⊆ coset v) : ∃ p p', Swaps (fun g => (exp (β * g.u) : ℂ) • U g.sheet) Φ p p' := by
  have mul {φ ψ} (m : φ ∈ coset v) (m' : ψ ∈ coset v) : U (φ * ψ).sheet = U φ.sheet * U ψ.sheet :=
    h.mul (.inr (.inr (gal_mul_eq_one real m m')))
  obtain ⟨S, anti, sq⟩ := exists_involution (O := (U ·.sheet) '' coset v) (forall_mem_image.2 fun φ m => ⟨_, inv_mem_coset m, (h.star _).symm⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
      have one := gal_mul_eq_one real ha hb
      exact ⟨a * b * c, ⟨(T.isLocalKernel v).mul_mem ((T.isLocalKernel v).mul_mem ha.1 hb.1) hc.1,
        fun e => hc.2 (by rwa [show (a * b * c).sheet = a.sheet * b.sheet * c.sheet from rfl, map_mul, one, one_mul] at e)⟩,
        (h.mul (.inl one)).trans (congrArg (· * _) (mul ha hb))⟩)
    (forall_mem_image.2 tr)
  replace anti {φ} (m : φ ∈ coset v) : S * U φ.sheet = -(U φ.sheet * S) := anti _ ⟨φ, m, rfl⟩
  refine ⟨(2⁻¹ : ℂ) • (1 + S), (2⁻¹ : ℂ) • (1 - S), by module, ?_, fun φ m ψ m' => ?_, fun φ m => ?_, fun φ m => ?_⟩
  · rw [smul_mul_smul_comm, add_mul, mul_sub S, sq]; simp
  · refine (((Commute.one_left _).add_left (?_ : S * _ = _ * S)).smul_left _).smul_right _
    rw [mul (inv_mem_coset (sub m)) (sub m'), ← mul_assoc, anti (inv_mem_coset (sub m)), neg_mul, mul_assoc, anti (sub m'), mul_neg, neg_neg, mul_assoc]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm, sub_mul, anti (sub m), sub_neg_eq_add, mul_add, one_mul, mul_one]
  · have : U 1 = 1 := Matrix.ext fun i j => by rw [Matrix.one_apply]; split_ifs with e; exacts [(h.one i j).1 e, (h.one i j).2 e]
    rw [smul_mul_smul_comm, ← mul (inv_mem_coset (sub m)) (sub m), ← Complex.ofReal_mul, ← exp_add]
    simp [this]

end

theorem conjugation_ne_one [IsAlgClosed Ω] {c} (h : c ∈ conjugations Ω) : c ≠ 1 := by
  rintro rfl; exact Groups.mul_notMem_conjugations h h (by rwa [one_mul])

theorem exists_source [IsAlgClosed Ω] (real : T.IsRealPlace v) :
    ∃ Φ ⊆ coset v, ∃ c ∈ conjugations Ω, 0 < T.kernel v Φ ∧ ∀ φ ∈ Φ, φ.u ∈ Icc 1 3 ∧ T.gal φ.sheet = c := by
  obtain ⟨j, mem, u, conj, two⟩ := real.exists_conj
  obtain ⟨φ, mem', u', one⟩ := real.exists_u_eq 2
  let O : Set (Pt K) := {φ | φ.u ∈ Ioo 1 3 ∧ T.gal φ.sheet ≠ 1}
  have isOpen : IsOpen O := (isOpen_Ioo.preimage TowerGroup.continuous_u).inter
    (isOpen_ne.preimage (T.continuous_gal.comp TowerGroup.continuous_sheet))
  have inO : j * φ ∈ O := ⟨by norm_num [u, u'], by simpa [one] using conjugation_ne_one conj⟩
  refine ⟨O ∩ (T.kernel v).support, fun ψ m => ⟨.inr m.2, m.1.2⟩, _, conj, ?_,
    fun ψ m => ⟨Ioo_subset_Icc_self m.1.1, (two ψ (.inr m.2)).resolve_left m.1.2⟩⟩
  rw [measure_inter_conull Measure.measure_compl_support]
  exact (Measure.mem_support_iff_forall _).1 (((T.isLocalKernel v).mul_mem mem mem').resolve_left fun e => inO.2 (by rw [e]; simp))
    O (isOpen.mem_nhds inO)

variable [Registers G] {M : ℕ → ℕ} [∀ k, NeZero (M k)] {F F' : Family T M ⊤} {β e s s' : ℝ} {t t' : K → ℂ}

variable (F β e t s) in
structure IsSigned : Prop where
  exact : IsExact F
  unitary : ∃ U : K → Matrix F.ι F.ι ℂ, IsUnitary T U ∧ (∀ g, F.ρ g = (exp (β * g.u) : ℂ) • U g.sheet) ∧
    ∀ a, T.gal a ≠ 1 → (U a).trace = t a
  card_le : ∀ c ∈ conjugations Ω, ∀ (ε : ℤˣ) k,
    2 * log (Nat.card (range fun a => a + ε.val • F.act c k a)) ≤ (Nat.card F.ι + ε.val * s) * (k * e)

variable [levels.Moderate fun k => ZMod (M k)]

theorem IsSigned.sum (h : IsSigned F β e s t) (h' : IsSigned F' β e s' t') : IsSigned (F.sum F') β e (s + s') (t + t') where
  exact E z adic real := by
    have ⟨a, b⟩ : E.map F.adic (E.fst z) = 0 ∧ E.map F'.adic (E.snd z) = 0 := by simpa using adic
    exact E.prod_ext ((h.exact E _ a fun i => by simpa using real (.inl i)).trans (map_zero _).symm)
      ((h'.exact E _ b fun i => by simpa using real (.inr i)).trans (map_zero _).symm)
  unitary := by
    obtain ⟨U, u, eq, tr⟩ := h.unitary
    obtain ⟨U', u', eq', tr'⟩ := h'.unitary
    refine ⟨fun a => .fromBlocks (U a) 0 0 (U' a), ⟨?_, by simp [Matrix.fromBlocks_conjTranspose, u.star, u'.star],
      fun c => by simp [Matrix.fromBlocks_multiply, u.mul c, u'.mul c]⟩, by simp [Matrix.fromBlocks_smul, eq, eq'],
      fun a ne => by simp [← tr a ne, ← tr' a ne, Matrix.trace]⟩
    rintro (i | i) (j | j)
    exacts [by simpa using u.one i j, by simp, by simp, by simpa using u'.one i j]
  card_le c hc ε k := by
    change 2 * log (Nat.card (range (Prod.map (fun a => a + ε.val • F.act c k a) fun a => a + ε.val • F'.act c k a))) ≤
      (Nat.card (F.ι ⊕ F'.ι) + _) * _
    grw [range_prodMap, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod, log_natCast_mul_le, Nat.card_sum, Nat.cast_add]
    linarith [h.card_le c hc ε k, h'.card_le c hc ε k]

variable (F) in
@[reducible] def twist (ε : Gal(Ω/ℚ) → ℤˣ) (one : ε 1 = 1) : Family T M ⊤ :=
  have norm γ : ‖((ε γ).val : ℂ)‖ = 1 := by rcases Int.units_eq_one_or (ε γ) with e | e <;> simp [e]
  { F with
    ρ g := ((ε (T.gal g.sheet)).val : ℂ) • F.ρ g
    bound R i j := by simpa only [Matrix.smul_apply, norm_smul, norm, one_mul] using F.bound R i j
    act γ k := (ε γ).val • F.act γ k
    act_one k := by simp [one, F.act_one]
    flat {x g C} far far' mem le β _ E z m := by
      obtain ⟨z', m', adic, real⟩ := F.flat far far' mem le E z m
      let n k := (ε (T.gal (g k).sheet)).val
      have two k : n k = 1 ∨ n k = -1 := Int.isUnit_iff.1 (Units.isUnit _)
      refine ⟨E.map (fun k => n k • .id _) z', E.map_mem_group _ ((F.sharp far).1.self.short.arrow fun k => ?_) m', ?_, fun i => ?_⟩
      · rcases two k with e | e <;> simp [e, G.points.shearDist_neg fun a : F.V k => a]
      · rw [E.map_comm (f' := F.adic) (g' := fun k => n k • .id _) (by simp), adic]
        exact E.map_map _ (fun _ _ => rfl) _
      refine .trans ?_ (times_comb E _ (a := fun k => n k) (c := fun k => F.ρ (g k) i) (isMild_of_le fun k => (norm _).le)
        (F.isMild mem (fun k => le_of_abs_le (le k)) i))
      rw [E.map_comm (f' := F.coord i) (g' := fun k => n k • .id _) (by simp), real, ← E.almostHomMap_hom_eq_map, times]
      congr 2; funext k w
      rcases two k with e | e
      · simp [e, mulDigits]
      · simpa [e, mulDigits] using (Lattice.realDigits_sub 0 w).symm }

variable [IsAlgClosed Ω]

theorem IsSigned.exists_neg (h : IsSigned F β e s t) : ∃ F' : Family T M ⊤, IsSigned F' β e (-s) (-t) := by
  classical
  obtain ⟨U, u, eq, tr⟩ := h.unitary
  let ε (γ : Gal(Ω/ℚ)) : ℤˣ := if γ = 1 then 1 else -1
  refine ⟨twist F ε (if_pos rfl), h.exact, ⟨fun a => ((ε (T.gal a)).val : ℂ) • U a,
    ⟨by simpa [ε] using u.one, by simp [ε, u.star], fun {a b} c => ?_⟩, fun g => (congrArg _ (eq g)).trans (smul_comm ..),
    fun a ne => by simp [ε, ne, tr]⟩, fun c hc η k => by simpa [ε, conjugation_ne_one hc] using h.card_le c hc (-η) k⟩
  rw [smul_mul_smul_comm, u.mul c, ← Int.cast_mul, ← Units.val_mul]
  congr 3
  rw [map_mul, mul_eq_one_iff_eq_inv] at c
  rcases c with c | c | c <;> simp +contextual [ε, c]

theorem IsSigned.exists_add_zsmul (h : IsSigned F β e s t) (h' : IsSigned F' β e s' t') (n : ℤ) :
    ∃ F : Family T M ⊤, IsSigned F β e (s + n • s') (t + n • t') := by
  obtain ⟨_, neg⟩ := h'.exists_neg
  induction n with
  | zero => exact ⟨F, by simpa⟩
  | succ n ih => exact ⟨_, by simpa only [add_smul, one_smul, add_assoc] using ih.choose_spec.sum h'⟩
  | pred n ih => exact ⟨_, by simpa only [sub_eq_add_neg, add_smul, neg_one_smul, add_assoc] using ih.choose_spec.sum neg⟩

theorem IsSigned.eq_zero [BoundedPrimes fun k => ZMod (M k)] (h : IsSigned F β e s t) (conductor : T.LogConductor) (pos : 0 < e)
    (full : levels.Small fun k => |2 * log (M k) - k * e|) (places : ∃ᵐ v, T.IsRealPlace v ∧ ∀ φ ∈ coset v, t φ.sheet = 0) : s = 0 := by
  classical
  obtain ⟨U, u, eq, tr⟩ := h.unitary
  obtain ⟨n, ne⟩ : ∃ n : ℕ, ∃ᵐ v, ∃ Φ c p p', c ∈ conjugations Ω ∧ (∀ φ ∈ Φ, φ.u ∈ Icc 1 3 ∧ T.gal φ.sheet = c) ∧ Swaps F.ρ Φ p p' ∧
      .ofReal (1 / (n + 1)) ≤ T.kernel v Φ ∧ ∀ i j, ‖p i j‖ ≤ n ∧ ‖p' i j‖ ≤ n := by
    refine not_forall.1 fun k => ?_
    obtain ⟨v, ⟨real, zero⟩, none⟩ := (places.and_eventually (ae_all_iff.2 k)).exists
    obtain ⟨Φ, sub, c, hc, mass, range⟩ := exists_source real
    obtain ⟨p, p', sw⟩ := u.exists_swaps real (fun φ m => (tr _ m.2).trans (zero φ m)) β sub
    have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
    obtain ⟨n, hn⟩ := (((ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).eventually_le_const (ENNReal.ofReal_zero.trans_lt mass)).and
      (eventually_all.2 fun i => eventually_all.2 fun j => (large ‖p i j‖).and (large ‖p' i j‖))).exists
    exact none n ⟨Φ, c, p, p', hc, range, funext eq ▸ sw, hn⟩
  obtain ⟨l, δ₀, far, deep, choice⟩ := exists_places F.regular conductor (frequently_ae_iff.1 ne) (fun (_ : Unit) _ => 0) F.start
    (fun _ => 3) (m := 1 / (n + 1)) (by positivity)
  replace far : F.IsFar fun k => .central (l k) := far
  have crude := (F.sharp far).1
  obtain ⟨δ, v, mem, inj, obeys⟩ := choice ((injects_sum crude crude).2 ⟨F.injects_adic far deep, F.injects_coords far deep⟩) (crude.sum crude)
  rw [injects_sum crude crude] at inj
  simp only [add_zero, neg_zero, exp_zero, mul_one] at obeys
  choose Φ c p p' hc range sw mass le using mem
  have small (ε : ℤˣ) : levels.Small fun k => -(ε.val * s) * (k * e) := small_of_elements (P := fun _ => G.points) (atDepth G δ) fun E => by
    have low := le_two_mul_rank h.exact (obeys ()) far inj.1 inj.2
      (fun k => nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.2 (by positivity)).trans_le (mass k)).ne') mass range sw
      (fun i j => isMild_of_le fun k => (le k i j).1) (fun i j => isMild_of_le fun k => (le k i j).2) ε E
    have := F.moderate_lattice.finite
    have high := E.value_mono fun k => h.card_le _ (hc k) ε k
    have ent : (E.entropy fun k => RealDigits (M k)) = E.value fun k => k * e := E.value_eq full fun k => by
      rw [Nat.card_prod, Nat.card_zmod, ← sq, Nat.cast_pow, log_pow, Nat.cast_two]
    rw [E.value_const_mul, E.value_const_mul, map_ofNat, map_add, map_natCast] at high
    rw [E.rank_map, ent] at low
    rw [E.value_const_mul, map_neg]
    linarith [low.trans high]
  have nonneg (ε : ℤˣ) : 0 ≤ ε.val * s := not_lt.1 fun lt => by
    have c := mul_pos (neg_pos.2 lt) pos
    obtain ⟨k, le, k0⟩ := ((small ε _ (half_pos c)).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ))).exists
    linarith [mul_pos c k0]
  exact le_antisymm (by simpa using nonneg (-1)) (by simpa using nonneg 1)

end FontaineMazurTheory.Local.Infinity.Sign
