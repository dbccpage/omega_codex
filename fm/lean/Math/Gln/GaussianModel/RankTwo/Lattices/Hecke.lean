import Gln.GaussianModel.RankTwo.Lattices.Defs
import Gln.GaussianModel.RankTwo.Lattices.LevelCovers
import Gln.GaussianModel.RankTwo.Lattices.PrimeDilation

noncomputable section
namespace RankTwoForms.Lattices
open Function Filter Topology MeasureTheory Set
open scoped MatrixGroups ENNReal
variable {p : RayPrime} {N : Ideal FldInt} {E : Type*} {Λ Λ' : Lat}

class OffLevel (N : Ideal FldInt) : Prop where
  isUnit : IsUnit (Ideal.Quotient.mk N auxMu)
instance (J : ℕ) : OffLevel (p.asIdeal ^ J) := ⟨Ideal.Quotient.isUnit_mk_pow_of_notMem _ p.mu_notMem⟩
instance : OffLevel p.asIdeal := pow_one p.asIdeal ▸ inferInstance

def keeps (N : Ideal FldInt) : Subgroup IntMat where
  carrier := {γ | ∃ n : ℕ, auxMu ^ n * γ 0 1 ∈ N}
  one_mem' := by simp
  mul_mem' {a b} := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n + 1, by
    obtain ⟨t, e⟩ := a.carry_dvd b
    convert N.add_mem (N.mul_mem_left (t * auxMu ^ m * a 0 0) k) (N.mul_mem_left (t * auxMu ^ n * b 1 1) h) using 1
    linear_combination auxMu ^ (m + n) * (t * a.mul_entry b 0 1 + (a * b) 0 1 * e)⟩
  inv_mem' := by simp
theorem mem_keeps [h : OffLevel N] {γ} : γ ∈ keeps N ↔ γ 0 1 ∈ N := by
  change (∃ _, _) ↔ _; simp [← Ideal.Quotient.eq_zero_iff_mem, (h.1.pow _).mul_right_eq_zero]
theorem gamma_le_keeps : gamma N ≤ keeps N := fun _ m => ⟨0, by simp [mem_gamma.1 m]⟩
instance [NeZero N] : (keeps N).FiniteIndex := Subgroup.finiteIndex_of_le gamma_le_keeps

theorem keeps_eq_iff [h : OffLevel N] {γ δ : IntMat} : (γ : _ ⧸ keeps N) = δ ↔ γ 1 1 * δ 0 1 - γ 0 1 * δ 1 1 ∈ N := by
  rw [QuotientGroup.eq, mem_keeps, ← Ideal.Quotient.eq_zero_iff_mem, ← (isUnit_of_dvd_unit (map_dvd _ (γ⁻¹.carry_dvd δ)) h.1).mul_right_eq_zero,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem, IntMat.mul_entry]
  simp [sub_eq_add_neg]
theorem keeps_gen_eq_iff {γ δ : IntMat} :
    (γ : _ ⧸ keeps p.asIdeal) = δ ↔ p.residue (γ 1 1) * p.residue (δ 0 1) = p.residue (γ 0 1) * p.residue (δ 1 1) := by
  simp [keeps_eq_iff, p.mem_ideal, sub_eq_zero]
theorem keeps_pow_eq_iff {J} {γ δ : IntMat} : (γ : _ ⧸ keeps (p.asIdeal ^ J)) = δ ↔
    p.residuePow J (γ 1 1) * p.residuePow J (δ 0 1) = p.residuePow J (γ 0 1) * p.residuePow J (δ 1 1) := by
  simp [keeps_eq_iff, p.mem_ideal_pow, sub_eq_zero]

theorem represents_turn (p : RayPrime) : Represents (keeps p.asIdeal) (turn (p := p)) := by
  constructor
  · rintro (_ | a) (_ | b) <;> simp [keeps_gen_eq_iff, turn]
    simp [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Fin.ext_iff, eq_comm]
  · refine QuotientGroup.mk_surjective.forall.2 fun γ => ?_
    by_cases z : p.residue (γ 1 1) = 0
    · exact ⟨none, by simp [keeps_gen_eq_iff, turn, z]⟩
    · exact ⟨some ⟨(p.residue (γ 0 1) / p.residue (γ 1 1)).val, ZMod.val_lt _⟩, by simp [keeps_gen_eq_iff, turn, z]⟩

theorem conj_heckeMatrix_mem_iff {r γ} : (hop r)⁻¹ * γ * hop r ∈ Γ ↔ Carries ((dil r)⁻¹ * γ * dil r) r.cls r.cls := by simp [hop, Carries, mul_assoc]

theorem conj_mem_iff (p : RayPrime) {γ} : (hop p.leg)⁻¹ * ofInt γ * hop p.leg ∈ Γ ↔ γ ∈ keeps p.asIdeal := by
  let K := Γ.comap ((MulAut.conj (hop p.leg)).symm.toMonoidHom.comp ofInt)
  have l : keeps p.asIdeal ≤ K := fun _ m => conj_heckeMatrix_mem_iff.2 (PrimeDilation.conj_mem (mem_keeps.1 m))
  have u {n} (m : .upper n ∈ K) : n ∈ p.asIdeal :=
    PrimeDilation.mem_of_carries (conj_heckeMatrix_mem_iff.1 m) 0 1 (by rw [conj_dil, ← p.val_leg]; simp [-RayPrime.val_leg, mul_left_comm p.leg.val])
  refine ⟨fun m : γ ∈ K => ?_, (l ·)⟩
  obtain ⟨i, e⟩ := (represents_turn p).2 γ
  replace e := QuotientGroup.eq.1 e
  replace m := K.inv_mem_iff.1 ((K.mul_mem_cancel_right m).1 (l e))
  obtain _ | b := i
  · have : IntMat.fricke * .upper 1 = .slide (-1) * .fricke := ofInt_injective (by simp [fricke_mul_upper])
    refine absurd (u ((K.mul_mem_cancel_left (x := .fricke) m).1 (this ▸ K.mul_mem (l (by simp [mem_keeps])) m))) p.ideal.isPrime.one_notMem
  · exact (Subgroup.mul_mem_cancel_left _ (inv_mem (mem_keeps.2 (by simpa [turn] using u m)))).1 e

theorem conj_mem_Γm (p : RayPrime) (N) [NeZero N] : ∃ M, NeZero M ∧ ∀ γ ∈ Γm M, (hop p.leg)⁻¹ * γ * hop p.leg ∈ Γm N := by
  obtain ⟨u, D, n, e, a⟩ := PrimeDilation.exists_integral p
  generalize hop p.leg = h at *
  choose A a using a
  refine ⟨.span {auxMu * D} * N, ⟨mul_ne_zero (by simpa) (NeZero.ne N)⟩, ?_⟩
  rintro _ ⟨γ, m, rfl⟩
  simp only [SetLike.mem_coe, mem_gamma, Ideal.mem_span_singleton_mul, eq_sub_iff_add_eq] at m
  obtain ⟨v, ⟨x, x', hx⟩, ⟨y, y', hy⟩, ⟨z, z', hz⟩, w, w', hw⟩ := m
  have k i j : ∃ t ∈ N, (h⁻¹ * ofInt γ * h) i j = (1 : G) i j + toAdele (auxMu * t) := by
    refine ⟨((Matrix.of A).adjugate * !![x, y; auxMu * z, w] * Matrix.of A) i j, ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem] at x' y' z' w' ⊢; simp [Matrix.mul_apply, x', y', z', w']
    have d := det_eq h
    simp only [mul_entry, inv_entries, ofInt_apply, IntMat.leg, v, γ.corner_eq, ← hx, ← hy, ← hz, ← hw, Matrix.mul_apply, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [a, ← e] <;> first | linear_combination d | ring
  choose t m k using k
  obtain ⟨δ, d⟩ : ∃ δ : SL(2, FldInt), δ.1 = !![1 + auxMu * t 0 0, auxMu * t 0 1; auxMu * t 1 0, 1 + auxMu * t 1 1] :=
    ⟨⟨_, toAdele_injective (by have := det_eq (h⁻¹ * ofInt γ * h); simp only [k] at this; simpa using this)⟩, rfl⟩
  have l : auxMu ∣ δ 1 0 := by simp [d]
  have : (IntMat.of δ l).low = t 1 0 := by simp [IntMat.low_eq, d]
  exact ⟨.of δ l, mem_gamma.2 (by simp [this, d, N.mul_mem_left, m]), by apply ext_entries <;> rw [k] <;> simp [d]⟩

theorem mul_dil_eq_iff (p : RayPrime) (g : G) (γ δ) :
    ((g * ofInt γ * hop p.leg : G) : Lat) = (g * ofInt δ * hop p.leg : G) ↔ (γ : _ ⧸ keeps p.asIdeal) = δ := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← conj_mem_iff p]; simp [mul_assoc]

@[fun_prop] theorem measurable_neighbour₃ (p i) : Measurable (neighbourLattice₂ p · i) := by unfold neighbourLattice₂; fun_prop
@[fun_prop] theorem measurable_hecke [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] {φ : Lat → E} (m : Measurable φ) (p) :
    Measurable (hecke p φ) := by unfold hecke; fun_prop

def edges (p : RayPrime) : Measure (Lat × Lat) := ∑ i, volume.map fun Λ => (Λ, neighbourLattice₂ p Λ i)

section
variable (p)

theorem exists_perm_neighbour₂ (g : G) : ∃ σ : Option (Fin p) ≃ Option (Fin p), ∀ i, neighbourLattice₂ p g (σ i) = (g * ofInt (turn i) * hop p.leg : G) :=
  ((represents_turn p).exists_perm (coord g)).imp fun σ e i => ((mul_dil_eq_iff p ..).2 (e i)).trans (by simp [← mul_assoc])

theorem neighbour_injective₂ (Λ) : Injective (neighbourLattice₂ p Λ) := fun _ _ e => (represents_turn p).1 ((mul_dil_eq_iff p ..).1 e)

theorem mem_range_neighbour₂ : Λ' ∈ range (neighbourLattice₂ p Λ) ↔ ∃ g : G, g = Λ ∧ (g * hop p.leg : G) = Λ' := by
  refine ⟨fun ⟨i, e⟩ => ⟨_, by simp, e⟩, ?_⟩
  rintro ⟨g, rfl, rfl⟩
  exact ((represents_turn p).2 (coord g)).imp fun i e => ((mul_dil_eq_iff p ..).2 e).trans (by simp)

theorem mk_sheet_eq (g a b : G) (e e') : ((g * a * sheetMatrix e : G) : Lat) = (g * b * sheetMatrix e' : G) ↔ Carries (a⁻¹ * b) e' e := by
  simp only [QuotientGroup.eq, Carries, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem exists_turn_sheet (e) : ∃ γ, ∀ g : G, ((g * sheetMatrix e * ofInt γ * hop p.leg : G) : Lat) = (g * dil p.leg * sheetMatrix (e + p.cls) : G) :=
  (PrimeDilation.exists_turn p e).imp fun γ h g => by simpa [hop, mul_assoc] using h.mk_eq (g * dil p.leg)

theorem sheet_mem_range_neighbour (g : G) (e) : ((g * dil p.leg * sheetMatrix (e + p.cls) : G) : Lat) ∈ range (neighbourLattice₂ p (g * sheetMatrix e : G)) :=
  let ⟨_, h⟩ := exists_turn_sheet p e; (mem_range_neighbour₂ p).2 ⟨_, by simp, h g⟩

theorem mul_dil_slide (g : G) (r x) : g * dil r * slide x = g * slide (r⁻¹.val * x) * dil r := by
  rw [mul_assoc g (slide _), slide_mul_dil]; simp [← mul_assoc]
theorem mk_fricke_heckeMatrix (g : G) (r) : ((g * fricke * hop r : G) : Lat) = (g * hop r⁻¹ : G) := by
  convert (carries_fricke r.cls).mk_eq (g * dil r⁻¹) using 2
  · rw [mul_assoc g (dil _), dil_mul_fricke]; simp [hop, dil_inv, mul_assoc]
  · exact (mul_assoc ..).symm

theorem mul_dil_twice : ∃ γ, ∀ g : G, ((g * hop p.leg * ofInt γ * hop p.leg : G) : Lat) = g := by
  obtain ⟨γ, h⟩ := exists_turn_sheet p (-p.cls)
  obtain ⟨δ, e⟩ := mk_eq_mk.1 (mk_fricke_heckeMatrix 1 p.leg⁻¹).symm
  simp only [one_mul, inv_inv] at e
  refine ⟨δ * γ, fun g => ?_⟩
  rw [map_mul, ← mul_assoc, mul_assoc g, e, hop, ← mk_mul_ofInt g .fricke]
  simpa [mul_assoc, -mk_mul_ofInt, Leg.cls] using h (g * fricke * dil p.leg⁻¹) |>.trans (by simp [dil_inv] : _ = ((g * fricke : G) : Lat))

theorem mem_range_neighbour_symm (h : Λ' ∈ range (neighbourLattice₂ p Λ)) : Λ ∈ range (neighbourLattice₂ p Λ') := by
  obtain ⟨g, rfl, rfl⟩ := (mem_range_neighbour₂ p).1 h
  obtain ⟨γ, e⟩ := mul_dil_twice p
  exact (mem_range_neighbour₂ p).2 ⟨_, by simp, e g⟩

theorem hecke_mk [AddCommMonoid E] (φ : Lat → E) (g : G) : hecke p φ g = ∑ i : Option (Fin p), φ (g * ofInt (turn i) * hop p.leg : G) := by
  obtain ⟨σ, e⟩ := exists_perm_neighbour₂ p g
  rw [hecke, ← σ.sum_comp]; simp only [e]

theorem hecke_smul [AddCommMonoid E] (φ : Lat → E) (g : G) (Λ) : hecke p φ (g • Λ) = hecke p (φ <| g • ·) Λ := by
  induction Λ using QuotientGroup.induction_on; simp [hecke_mk p, mul_assoc]

theorem hecke_upper [AddCommMonoid E] (φ : Lat → E) (g : G) :
    hecke p φ g = φ (g * hop p.leg⁻¹ : G) + ∑ b ∈ .range p, φ (g * upper (b : Adele) * hop p.leg : G) := by
  simp [hecke_mk p, turn, mk_fricke_heckeMatrix, Finset.sum_range]

theorem hecke_sheet [AddCommMonoid E] (φ : Lat → E) (g : G) {e} {t : FldInt} (m : (t : Fld) ∈ auxPow e) (n : t ∉ p.asIdeal) :
    hecke p φ (g * sheetMatrix e : G) = φ (g * dil p.leg * sheetMatrix (e + p.cls) : G) +
      ∑ b ∈ .range p, φ (g * slide (b * toAdele t) * (dil p.leg)⁻¹ * sheetMatrix (e - p.cls) : G) := by
  let f (i : Option (Fin p)) : G := i.elim (dil p.leg) fun b => slide (b.1 * toAdele t) * (dil p.leg)⁻¹
  let s (i : Option (Fin p)) := i.elim (e + p.cls) fun _ => e - p.cls
  have a i : ((g * f i * sheetMatrix (s i) : G) : Lat) ∈ range (neighbourLattice₂ p (g * sheetMatrix e : G)) := by
    obtain _ | b := i
    · apply sheet_mem_range_neighbour
    rw [← (carries_slide (a := b.1 * t) (e := e) (Submodule.smul_mem _ (b.1 : FldInt) m)).mk_eq]
    exact mem_range_neighbour_symm p (by simpa [f, s, mul_assoc] using sheet_mem_range_neighbour p (g * f b) (s b))
  choose σ h using a
  have inj : Injective σ := fun i j k => by
    have c {i j} (k : σ i = σ j) : Carries ((f i)⁻¹ * f j) (s j) (s i) := (mk_sheet_eq g ..).1 (by rw [← h, ← h, k])
    obtain ⟨x, y, o, v, -, d⟩ := exists_dil p.leg
    rw [p.val_leg] at v
    have z b : σ none ≠ σ (some b) := fun k => by
      simpa [p.mem_ideal] using PrimeDilation.mem_of_carries (p := p) (c k) 0 0 (t := 1) (by simp only [f, Option.elim, mul_entry, inv_entries, d, v]; simp; grind only)
    obtain _ | a := i <;> obtain _ | b := j
    exacts [rfl, (z _ k).elim, (z _ k.symm).elim, by
      have := PrimeDilation.mem_of_carries (p := p) (c k.symm) 1 0 (t := auxMu * t * (a.1 - b.1))
        (by simp only [f, Option.elim, mul_entry, inv_entries, d, v]; simp; grind only)
      rw [p.mem_ideal] at n this
      simpa [n, PrimeDilation.residue_mu, sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Fin.ext_iff] using this]
  rw [hecke, ← inj.bijective_of_finite.sum_comp]; simp [h, f, s, Finset.sum_range, mul_assoc]

theorem hecke_lower_sheet (e) : ∃ θ : ℕ → Adele, ∀ {E : Type} [AddCommMonoid E] (φ : Lat → E) (g : G), hecke p φ (g * dil p.leg * sheetMatrix (e + p.cls) : G) =
    φ (g * dil p.leg * dil p.leg * sheetMatrix (e + p.cls + p.cls) : G) + ∑ b ∈ .range p, φ (g * slide (θ b) * sheetMatrix e : G) := by
  obtain ⟨m, h⟩ := PrimeDilation.exists_in 1 (e + p.cls)
  refine ⟨fun b => p.leg⁻¹.val * (b * toAdele (auxMu ^ m)), fun φ g => ?_⟩
  rw [hecke_sheet p φ _ (t := auxMu ^ m) (by simpa using PrimeDilation.in_zero.1 h) (mt (p.ideal.isPrime.mem_of_pow_mem m) p.mu_notMem)]
  simp only [mul_dil_slide, mul_inv_cancel_right, add_sub_cancel_right]

private theorem val_mul_nu (x : Adele) (k : ℕ) : (p.leg ^ k)⁻¹.val * x * toAdele (p.nu ^ k) = x * p.inv ^ k := by
  rw [← inv_pow, show (p.leg⁻¹ ^ k).val = p.leg⁻¹.val ^ k from map_pow (MonoidHom.mk ⟨_, Leg.val_one⟩ Leg.val_mul) .., RayPrime.inv, map_pow]; ring

theorem hecke_lower_pow [AddCommMonoid E] (φ : Lat → E) (g : G) (k : ℕ) : hecke p φ (g * hop (p.leg ^ (k + 1)) : G) =
    φ (g * hop (p.leg ^ (k + 2)) : G) + ∑ b ∈ .range p, φ (g * slide (b * p.inv ^ (k + 1)) * hop (p.leg ^ k) : G) := by
  rw [hop, ← mul_assoc, hecke_sheet p φ _ (PrimeDilation.nu_pow_mem p _) p.nu_pow_notMem]
  simp only [mul_dil_slide, val_mul_nu, hop, pow_succ p.leg (k + 1), ← mul_assoc]
  simp [pow_succ p.leg, dil_mul, mul_assoc, add_assoc, RayPrime.cls, Leg.cls]

theorem hecke_lower [AddCommMonoid E] (φ : Lat → E) (g : G) :
    hecke p φ (g * hop p.leg : G) = φ (g * hop (p.leg * p.leg) : G) + ∑ b ∈ .range p, φ (g * slide (b * p.inv) : G) := by
  simpa [sq] using hecke_lower_pow p φ g 0

theorem mk_slide_heckeMatrix_pow (g : G) (a : FldInt) (k : ℕ) : ((g * slide (a * p.inv ^ k) * hop (p.leg ^ k) : G) : Lat) = (g * hop (p.leg ^ k) : G) := by
  simpa only [hop, mul_dil_slide, map_mul, val_mul_nu, ← mul_assoc] using
    (carries_slide (a := a * p.nu ^ k) (Submodule.smul_mem _ a (PrimeDilation.nu_pow_mem p k))).mk_eq (g * dil (p.leg ^ k))
theorem mk_slide_heckeMatrix (g : G) (b : ℕ) : ((g * slide (b * p.inv) * hop p.leg : G) : Lat) = (g * hop p.leg : G) := by simpa using mk_slide_heckeMatrix_pow p g b 1

theorem edges_swap : (edges p).map Prod.swap = edges p := by
  have r := represents_turn p
  have := Finite.of_surjective _ r.2
  have := (keeps p.asIdeal).finiteIndex_of_finite_quotient
  set K := (keeps p.asIdeal).map ofInt
  have a : ∀ γ ∈ K, 1⁻¹ * γ * 1 ∈ Γ := by rintro _ ⟨γ, -, rfl⟩; simp
  have b : ∀ γ ∈ K, (hop p.leg)⁻¹ * γ * hop p.leg ∈ Γ := by rintro _ ⟨γ, m, rfl⟩; exact (conj_mem_iff p).2 m
  obtain ⟨w, back⟩ := mul_dil_twice p
  have c : ∀ γ ∈ K, (hop p.leg * ofInt w)⁻¹ * γ * (hop p.leg * ofInt w) ∈ K := fun γ m => by
    obtain ⟨δ, e⟩ := range_ofInt.ge (b γ m)
    have k := QuotientGroup.eq.1 (back 1)
    exact ⟨w⁻¹ * δ * w, (conj_mem_iff p).1 (by simpa [e, mul_assoc] using Γ.mul_mem (Γ.mul_mem k (a γ m)) (Γ.inv_mem k)), by simp [e, mul_assoc]⟩
  let F (x : G ⧸ K) := (shift Γ 1 x, shift Γ (hop p.leg) x)
  have m : Measurable F := (preserving_shift a).1.prodMk (preserving_shift b).1
  have e : edges p = (Fintype.card (Option (Fin p)) : ℝ≥0∞) • volume.map F := by
    rw [← Measure.map_smul _ m.aemeasurable, ← r.sum_map, Measure.map_finset_sum m.aemeasurable]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_map m (by fun_prop)]; simp [comp_def, F, shift_mk a, shift_mk b, neighbourLattice₂]
  have s : Prod.swap ∘ F = F ∘ shift K (hop p.leg * ofInt w) := funext (QuotientGroup.mk_surjective.forall.2 fun g => by
    simp [F, shift_mk a, shift_mk b, shift_mk c, ← mul_assoc, back])
  rw [e, Measure.map_smul _ (by fun_prop), Measure.map_map measurable_swap m, s, ← Measure.map_map m (preserving_shift c).1, (preserving_shift c).2]

theorem lintegral_neighbour_comm₂ {F : Lat → Lat → ℝ≥0∞} (m : Measurable (uncurry F)) : ∫⁻ Λ, ∑ i, F (neighbourLattice₂ p Λ i) Λ = ∫⁻ Λ, ∑ i, F Λ (neighbourLattice₂ p Λ i) := by
  have a {F} (m : Measurable F) : ∫⁻ z, F z ∂edges p = ∫⁻ Λ, ∑ i, F (Λ, neighbourLattice₂ p Λ i) := by
    rw [lintegral_finsetSum _ fun _ _ => by fun_prop, edges, lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ => lintegral_map m (by fun_prop)
  have := a m
  rwa [← edges_swap p, lintegral_map m measurable_swap, a (by fun_prop)] at this

theorem integral_neighbour_comm₂ [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Lat → Lat → E} (i : Integrable (uncurry F) (edges p)) :
    ∫ Λ, ∑ i, F (neighbourLattice₂ p Λ i) Λ = ∫ Λ, ∑ i, F Λ (neighbourLattice₂ p Λ i) := by
  have a {F : _ → E} (i : Integrable F (edges p)) : ∫ z, F z ∂edges p = ∫ Λ, ∑ i, F (Λ, neighbourLattice₂ p Λ i) := by
    have j := integrable_finsetSum_measure.1 i
    rw [integral_finsetSum _ fun i m => by exact (j i m).comp_measurable (by fun_prop), edges, integral_finsetSum_measure j]
    exact Finset.sum_congr rfl fun i m => integral_map (by fun_prop) (j i m).1
  have s : MeasurePreserving (MeasurableEquiv.prodComm (α := Lat) (β := Lat)) (edges p) (edges p) := ⟨measurable_swap, edges_swap p⟩
  exact (a (s.integrable_comp_of_integrable i)).symm.trans ((s.integral_comp' _).trans (a i))

theorem sum_map_neighbour₂ : ∑ i, volume.map (neighbourLattice₂ p · i) = (p + 1 : ℝ≥0∞) • volume := by
  have := congrArg (Measure.map Prod.fst) (edges_swap p)
  rw [Measure.map_map measurable_fst measurable_swap, edges, Measure.map_finset_sum (by fun_prop), Measure.map_finset_sum (by fun_prop)] at this
  have m i : Measurable fun Λ => (Λ, neighbourLattice₂ p Λ i) := by fun_prop
  simp only [comp_def, Prod.fst_swap, Measure.map_map measurable_fst (m _), Measure.map_map measurable_snd (m _)] at this
  rw [this]; simp [← Nat.cast_smul_eq_nsmul ℝ≥0∞]

theorem map_neighbour_le₂ (i) : volume.map (neighbourLattice₂ p · i) ≤ (p + 1 : ℝ≥0∞) • volume :=
  sum_map_neighbour₂ p ▸ Finset.single_le_sum (f := fun i => volume.map (neighbourLattice₂ p · i)) (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)
theorem quasiMeasurePreserving_neighbour₂ (i) : Measure.QuasiMeasurePreserving (neighbourLattice₂ p · i) := ⟨by fun_prop, Measure.absolutelyContinuous_of_le_smul (map_neighbour_le₂ p i)⟩
theorem memLp_neighbour₂ [NormedAddCommGroup E] {φ : Lat → E} {q} (h : MemLp φ q) (i) : MemLp (fun Λ => φ (neighbourLattice₂ p Λ i)) q :=
  (h.of_measure_le_smul (by simp) (map_neighbour_le₂ p i)).comp_of_map (by fun_prop)
theorem memLp_hecke [NormedAddCommGroup E] {φ : Lat → E} {q} (h : MemLp φ q) : MemLp (hecke p φ) q := memLp_finsetSum _ fun i _ => memLp_neighbour₂ p h i

theorem lintegral_hecke {φ : Lat → ℝ≥0∞} (m : Measurable φ) : ∫⁻ Λ, hecke p φ Λ = (p + 1) * ∫⁻ Λ, φ Λ :=
  (lintegral_neighbour_comm₂ p (F := fun Λ _ => φ Λ) (by fun_prop)).trans (by simp [lintegral_const_mul _ m])

theorem integral_hecke [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Lat → E} (i : Integrable φ) : ∫ Λ, hecke p φ Λ = (p + 1 : ℝ) • ∫ Λ, φ Λ := by
  have j := integrable_finsetSum_measure.1 (sum_map_neighbour₂ p ▸ i.smul_measure (c := p + 1) (by simp))
  rw [show (p + 1 : ℝ) = (p + 1 : ℝ≥0∞).toReal by norm_cast, ← integral_smul_measure, ← sum_map_neighbour₂ p, integral_finsetSum_measure j]
  exact (integral_finsetSum _ fun i m => by exact (j i m).comp_measurable (by fun_prop)).trans
    (Finset.sum_congr rfl fun i m => (integral_map (by fun_prop) (j i m).1).symm)

theorem integral_hecke_mul {φ ψ : Lat → ℝ} (a : MemLp φ 2) (b : MemLp ψ 2) : ∫ Λ, hecke p φ Λ * ψ Λ = ∫ Λ, φ Λ * hecke p ψ Λ := by
  simp only [hecke, Finset.sum_mul, Finset.mul_sum]
  refine integral_neighbour_comm₂ p (F := fun Λ Λ' => φ Λ * ψ Λ') (integrable_finsetSum_measure.2 fun i _ => ?_)
  have m : Measurable fun Λ => (Λ, neighbourLattice₂ p Λ i) := by fun_prop
  refine (integrable_map_measure (.mul ?_ ?_) m.aemeasurable).2 (a.integrable_mul (memLp_neighbour₂ p b i))
  · exact a.aestronglyMeasurable.comp_measurePreserving ⟨measurable_fst, (Measure.map_map measurable_fst m).trans Measure.map_id⟩
  · exact b.aestronglyMeasurable.comp_quasiMeasurePreserving ⟨measurable_snd, Measure.map_map measurable_snd m ▸ (quasiMeasurePreserving_neighbour₂ p i).2⟩
end

namespace Lipschitz
variable {C D : ℝ} {φ : Lat → ℝ} (h : Lipschitz C φ)
include h
theorem nonneg : 0 ≤ C := (abs_nonneg _).trans (h.abs_le (1 : G))
theorem mono (l : C ≤ D) : Lipschitz D φ := ⟨fun Λ => (h.abs_le Λ).trans l, fun g Λ => (h.sub_le g Λ).trans (mul_le_mul_of_nonneg_right l (move_nonneg g))⟩
theorem continuous : Continuous φ := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.2 (continuous_iff_continuousAt.2 fun g =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun k => C * move (k * g⁻¹)) (fun _ => norm_nonneg _)
    (fun k => by simpa using h.sub_le (k * g⁻¹) g) (((continuous_move.comp (continuous_mul_const g⁻¹)).const_mul C).tendsto' g 0 (by simp))))
theorem memLp (q) : MemLp φ q := .of_bound h.continuous.aestronglyMeasurable C (.of_forall h.abs_le)
theorem integrable : Integrable φ := memLp_one_iff_integrable.1 (h.memLp 1)
theorem smul (g : G) : Lipschitz (C * size g ^ 2) (φ <| g • ·) :=
  ⟨fun Λ => (h.abs_le _).trans (le_mul_of_one_le_right h.nonneg (by nlinarith [two_le_size g])), fun k Λ => by
    have := (h.sub_le (g * k * g⁻¹) (g • Λ)).trans (mul_le_mul_of_nonneg_left (move_conj_le g k) h.nonneg)
    simpa [mul_smul, mul_assoc] using this⟩
end Lipschitz

@[fun_prop] theorem Form.continuous (F : Form) : Continuous F.f := F.lipschitz.choose_spec.continuous

theorem Form.column (F : Form) : ∃ C, ∀ (p : RayPrime) (g : G),
    |(∑ b ∈ .range p, √p.1 * F.f (g * slide (b * p.inv) : G)) / p - F.a p * F.f (g * hop p.leg : G)| ≤ C / √p.1 := by
  refine F.lipschitz.imp fun C h p g => ?_
  have z : 0 < √p.1 := by simpa using p.2.pos
  have := hecke_lower p F.f g
  rw [F.eigen p, ← sub_eq_iff_eq_add'] at this
  grw [← h.abs_le (g * hop (p.leg * p.leg) : G), ← Finset.mul_sum, ← this, mul_div_right_comm, Real.sqrt_div_self, ← abs_neg]
  conv_rhs => rw [← abs_of_pos z, ← abs_div]
  exact (congrArg abs (by field_simp; ring)).le

end RankTwoForms.Lattices
