import Gln.GaussianModel.RankTwo.Heights.Exponents.LatticePowers
import Gln.GaussianModel.RankTwo.Heights.Exponents.Lengths
import Gln.GaussianModel.RankTwo.Heights.Exponents.FlatFrames
import Gln.GaussianModel.RankTwo.Heights.Sections.CongruenceSolutions

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {C H c : ℝ} {u : MainLog} {μ μ' ζ η : ℝ}

namespace NeutralLattice

theorem exists_congruent (h : 𝓛.Sections C) (σ : NeutralLattice 𝓛) {J ν} (size : 𝓛.HasSize 1 H σ.sys) (cost : 𝓛.BothSizesLeCost (18 * H * ν) J) (oJ : On σ.T J) (le : J ≤ σ.N)
    (corank : exc σ.N J ≤ 2 * ν) (share : exc (Fun.const E J) σ.A ≤ 2 * ζ * σ.rank) (p : 0 < c) (l : c ≤ H) (n : 0 < ν) (z0 : 0 < ζ) (z1 : ζ ≤ 1) :
    ∃ T Z Γ, Disjoint σ.T T ∧ 𝓛.Scalar T (2 * C * (20 * C * H / ζ ^ 2) ^ 2 / c) Z ∧ 𝓛.neutral Γ ∧ Γ ≤ σ.Γ ∧ On (σ.T ∪ T) Γ ∧ 𝓛.Likely (ζ + ζ) fun u =>
      (𝓛.Q.w fun z => len (lat (𝓛.emb u Γ)) (twist c (lat (𝓛.emb u σ.N)) ⊔ sub (σ.B u z ⊔ 𝓛.emb u Z))) ≤ σ.rank * (1 - rk Z) * (7 * ζ * c) ∧
      len (lat (𝓛.emb u σ.Γ)) (lat (𝓛.emb u Γ) ⊔ (twist c (lat (𝓛.emb u σ.Γ)) ⊔ sub (𝓛.emb u Z))) ≤
        (1 - rk Z) * (len (lat (𝓛.emb u σ.Γ)) (twist c (lat (𝓛.emb u σ.N)) ⊔ sub (𝓛.emb u J)) + 2 * ζ * c * ν) := by
  have one := h.one_le; have := σ.pos; have := p.trans_le l; have ⟨oN, oX, oA, _⟩ := σ.on_sites
  obtain ⟨T, Z, P, d, z, nP, oP, power⟩ := exists_power h σ.countable p (ε := min ζ (ζ * c * min σ.rank ν)) (by positivity)
  have := z.pos; have oZ := z.on_sites
  have big : (H + C * c) / ζ ≤ 20 * C * H / ζ ^ 2 := by gcongr ?_ / ?_ <;> nlinarith
  have cv : c ≤ _ := le_trans (by nlinarith) ((le_div_self (by positivity) z0 z1).trans big)
  have cost' : 𝓛.BothSizesLeCost ((1 - rk Z) * ν * ζ ^ 2 * (20 * C * H / ζ ^ 2)) (J ⊔ σ.N ⊓ Z) := fun i => by
    have := (cost i).mul_pow (T := σ.T) (z.costs i) σ.source (Class.top _) (by simpa) (by simp) oN (by sites) (by simp) (by sites)
    simp only [pow_unit, Lax.map_top, inf_top_eq, Emb.rk_eq, ← excess_of_ge₂ le, ← Hom.map_inf, ← Hom.map_sup] at this
    refine this.mono ?_
    grw [corank, l, show 18 * H * ν ≤ C * (18 * H * ν) from le_mul_of_one_le_left (by positivity) one]
    exacts [le_of_eq (by simp; field_simp; ring), by simpa using z.rk_lt.le]
  generalize 20 * C * H / ζ ^ 2 = v at *
  have := p.trans_le cv
  obtain ⟨T', Z', Γ, R, d', z', nΓ, nR, oΓ, -, sub', eq, obeys, -, fills⟩ := h.solve (U := σ.T ∪ T) (ε := ζ * σ.rank * (1 - rk Z)) σ.neutral
    (Class.inf _ σ.source nP) cost' (by sites) (by sites) (by sites) le_rfl (σ.countable.union z.countable) p cv le_rfl (by positivity) (by positivity)
  have := z'.pos; have oZ' := z'.on_sites
  have r : R ≤ σ.N := (le_sup_left.trans eq.ge).trans (sup_le (sub'.trans σ.le) inf_le_left)
  have small : exc (Fun.const E R) (σ.A ⊔ Fun.const E (Z ⊔ Z')) ≤ (1 - rk Z') * (6 * ζ * σ.rank * (1 - rk Z)) := by
    have m {X} (o : On σ.T X) : exc (Fun.const E X) (σ.A ⊔ Fun.const E Z) = exc (Fun.const E X) σ.A * (1 - rk Z) := by
      simpa [excess_of_ge₂ (le_top (a := Fun.const E Z))] using excess_mul_of_indep (N := Fun.const E X) (A := σ.A) (M := ⊤) (B := Fun.const E Z)
    have s := size.mul (z.hasSize 1)
    rw [sys, Maass.sys_mul (S := σ.T) (by sites) oA (by simp) (by sites), inf_top_eq, Sizes.hasSize_sys, m oN] at s
    have a : exc (Fun.const E (J ⊔ σ.N ⊓ Z)) (Fun.const E σ.N ⊓ (σ.A ⊔ Fun.const E Z)) ≤ 2 * ζ * σ.rank * (1 - rk Z) := by
      grw [← share, ← m oJ, excess_inf_le₂, excess_eq_zero₂.2 (Lax.mono _ (sup_le le inf_le_left)), Hom.map_sup, excess_sup_le₂,
        excess_eq_zero₂.2 (le_sup_of_le_right ((Fun.const E).mono (inf_le_right (a := σ.N) (b := Z))))]; simp
    have b : (H + C * c) / v ≤ ζ := (div_le_comm₀ z0 ‹0 < v›).1 big
    refine le_trans (excess_mono₃ le_rfl (by simp only [pow_unit, Hom.map_sup]; order)) ((obeys (by sites) s.2.2.2).trans ?_)
    grw [a, mul_div_right_comm, σ.excess_const_eq_rank, b]; linarith
  refine ⟨T ∪ T', Z ⊔ Z', Γ, by sites, (z.sup z' (by sites)).mono ?_, nΓ, sub', by sites, ((power.of_le (min_le_left ..)).and
    ((fills c le_rfl).likely (t := (1 - rk Z') * (1 - rk Z) * (ζ * c * ν)) (fun _ => len_nonneg ..) (by positivity) (by linarith)
      (Heights.bdd_len (fun _ => inf_le_of_left_le (lat_le_ball _)) fun _ => le_sup_right))).mono fun u ⟨⟨a, b⟩, f⟩ => ?_⟩
  · have : c ≤ v * v / c := by rw [le_div_iff₀ p]; gcongr
    linear_combination C * this
  grw [min_le_right, min_le_left] at a; grw [min_le_right, min_le_right] at b
  rw [z.rk_sup z' (by sites)]
  constructor
  · rw [← mean_excess_of_values (.const R) ((σ.values u).sup (.const _))] at small
    simp only [Hom.map_sup (𝓛.emb u).toHom] at small ⊢
    have k (x) := len_solution_le (Γ := 𝓛.emb u Γ) (B := σ.B u x) (P := 𝓛.emb u P) (Z := 𝓛.emb u Z) (Z' := 𝓛.emb u Z') (N := 𝓛.emb u σ.N) d d' (by sites) (by sites)
      (by sites) (by sites) p.le (Lax.mono _ r) (by
        rw [← Hom.map_inf, ← 𝓛.lat_sup_neutral nR (Class.inf _ σ.source nP), ← Hom.map_sup, ← eq]; simp)
    grw [𝓛.Q.w.mono k (.of_le (fun _ => len_nonneg ..) k), Weight.map_add, Weight.const_mul, small, Weight.const, Weight.IsMean.mass_eq, Emb.rk_eq, a]; linarith
  · simp only [Legs.embeddedLattice, pow_unit, Hom.map_sup (𝓛.emb u).toHom, Hom.map_inf (𝓛.emb u).toHom] at f ⊢
    grw [len_solutions_le (P := 𝓛.emb u P) (N := 𝓛.emb u σ.N) (J := 𝓛.emb u J) d d' (by sites) (by sites) (by sites) (by sites) (by sites) (by sites) p.le
      (Lax.mono _ sub') (σ.emb_le u) (Lax.mono _ le), Emb.rk_eq, Emb.rk_eq, f, b]; linarith

@[simps] def fullSubsystemLattice (σ : NeutralLattice 𝓛) (r : rk σ.Γ = σ.rank) : NeutralLattice 𝓛 := ⟨σ.T, σ.Γ, σ.Γ, ⊥, fun _ _ => ⊥, σ.rank, σ.countable, σ.neutral, σ.neutral, le_rfl,
  by simp [σ.on_sites.2.1], Class.bot _, fun _ => .bot, σ.pos, by simp [r]⟩

section
variable (σ : NeutralLattice 𝓛) {T : Set Site} {Z Γ : E.Sub Unit} (z : 𝓛.Scalar T H Z) (d : Disjoint σ.T T) (n : 𝓛.neutral Γ) (l : Γ ≤ σ.N)

def extend : NeutralLattice 𝓛 :=
  (σ.mul (scalar z.countable (Class.top _) (Class.top _) z.on_sites z.rk_lt) d).withSub (exists_on Γ).choose_spec.1 n (le_inf l le_top)
    (On.inr (exists_on Γ).choose_spec.2)

@[simp] theorem extend_N : (σ.extend z d n l).N = σ.N := inf_top_eq _
@[simp] theorem extend_Γ : (σ.extend z d n l).Γ = Γ := rfl
@[simp] theorem extend_rank : (σ.extend z d n l).rank = σ.rank * (1 - rk Z) := rfl
@[simp] theorem extend_B : (σ.extend z d n l).B = fun u x => σ.B u x ⊔ 𝓛.emb u Z := rfl

theorem sys_extend : (σ.extend z d n l).sys = σ.sys * Maass.sys (Fun.const E ⊤) (Fun.const E Z) :=
  sys_mul (τ := scalar z.countable (Class.top _) (Class.top _) z.on_sites z.rk_lt) d

end

structure Opposes (τ σ : NeutralLattice 𝓛) (u : MainLog) (c η ζ : ℝ) : Prop where
  sound {m : 𝓛.Q.P → ℝ} : (∀ z, m z ∈ Set.Icc 0 c) →
    (𝓛.Q.w fun z => gap (τ.law u z) (m z)) ≤ ζ * c + 𝓛.Q.w fun z => m z - gap (σ.law u z) c + gap (σ.law u z) (c - m z)
  complete : c - η * c ≤ (𝓛.Q.w fun z => gap (τ.law u z) c) + 𝓛.Q.w fun z => gap (σ.law u z) c

theorem exists_relations (ρ : NeutralLattice 𝓛) (flat : Flat 𝓛 c ζ μ ρ.sys) (size : ∀ i, 𝓛.HasSize i H ρ.sys) (p : 0 < c) (m : 0 < μ) (l : ζ < 1) :
    ∃ J ≤ ρ.N, On ρ.T J ∧ 𝓛.BothSizesLeCost (18 * H * (μ * ρ.rank)) J ∧ exc ρ.N J ≤ (1 + ζ) * (μ * ρ.rank) ∧ exc (Fun.const E J) ρ.A ≤ 2 * ζ * ρ.rank := by
  have pos := ρ.pos
  have full := flat.balanced.full (by rwa [sys, Sys.rank_sys, excess_const_eq_rank]) p m l; have upper := flat.upper
  rw [sys, Sys.hull_sys, excess_const_eq_rank] at full upper; rw [le_div_iff₀ pos] at full; rw [div_le_iff₀ pos] at upper
  obtain ⟨Λ, ⟨lo, hi⟩, J, le, min, oJ, cost⟩ := Sizes.exists_minimiser (Λ := 2 * μ) ρ.source (fun i => (Sizes.hasSize_sys.1 (size i)).2.2.2) (by positivity)
  replace full := full.trans (rawHull_le m.le min.mem)
  replace upper := min.eq.ge.trans ((unnormalisedHull_mono min.nonneg (by linarith) le_rfl le_rfl).trans upper)
  have := exc_nonneg (Fun.const E J) ρ.A
  grw [← lo] at upper; rw [Emb.excess_hom_eq] at full upper
  exact ⟨J, le, oJ _ ρ.on_sites.1 ρ.on_sites.2.2.1, fun i => (cost i).mono (by rw [excess_const_eq_rank]; linarith),
    by linarith [mul_nonneg m.le (exc_nonneg (Fun.const E J) ρ.A)], le_of_mul_le_mul_left (by linarith) m⟩

section
variable {π ρ : NeutralLattice 𝓛} {T : Set Site} {Z Γ J : E.Sub Unit} (z : 𝓛.Scalar T H Z) (d : Disjoint π.T T) (n : 𝓛.neutral Γ) (l : Γ ≤ π.N)
  (source : π.N = ρ.Γ) (rank : π.rank = ρ.rank)
include source rank

theorem len_extend (u x t) : len (lat (𝓛.emb u Γ)) (twist t (lat (𝓛.emb u ρ.Γ)) ⊔ sub (π.B u x ⊔ 𝓛.emb u Z)) =
    ρ.rank * (1 - rk Z) * gap ((π.extend z d n l).law u x) t := by simpa [source, rank] using (π.extend z d n l).len_eq u x t

theorem extend_sound (d' : Disjoint ρ.T T) (kernel : ∀ z, π.B u z ≤ ρ.B u z) {m : 𝓛.Q.P → ℝ} (k : ∀ z, m z ∈ Set.Icc 0 c)
    (sound : (𝓛.Q.w fun z => len (lat (𝓛.emb u Γ)) (twist c (lat (𝓛.emb u ρ.N)) ⊔ sub (ρ.B u z ⊔ 𝓛.emb u Z))) ≤ ρ.rank * (1 - rk Z) * ζ) :
    (𝓛.Q.w fun x => gap ((π.extend z d n l).law u x) (m x)) ≤ ζ + 𝓛.Q.w fun z => m z - gap (ρ.law u z) c + gap (ρ.law u z) (c - m z) := by
  have bm := Bdd.of_mem k
  have a (x) := len_quotient_le (c := c) ((𝓛.emb u).mono (l.trans_eq source)) (ρ.emb_le u) (sup_le_sup_right (kernel x) (𝓛.emb u Z)) (k x).1
  have e (x t) : len (lat (𝓛.emb u ρ.Γ)) (twist t (lat (𝓛.emb u ρ.N)) ⊔ sub (ρ.B u x ⊔ 𝓛.emb u Z)) = ρ.rank * (1 - rk Z) * gap (ρ.law u x) t := by
    have ⟨_, _, _, o⟩ := ρ.on_sites; have := o u x; have := z.on_sites; have := lat_mono (ρ.emb_le u)
    rw [Hom.map_sup, ← sup_assoc, len_scalar, len_eq, Emb.rk_eq]; ring
  have r (x) : exc (𝓛.emb u ρ.Γ) (π.B u x ⊔ 𝓛.emb u Z) = ρ.rank * (1 - rk Z) := by simpa [source, rank] using (π.extend z d n l).rank_eq u x
  simp only [len_extend z d n l source rank, e, r] at a
  have b : Bdd fun x => len (lat (𝓛.emb u Γ)) (twist c (lat (𝓛.emb u ρ.N)) ⊔ sub (ρ.B u x ⊔ 𝓛.emb u Z)) :=
    ValuedField.bdd_len _ _ ⟨c, fun _ => le_sup_of_le_left (by simpa using (l.trans_eq source).trans ρ.le)⟩
  replace a := 𝓛.Q.w.mono a (.mul (.const _) (bdd_gap _ u bm)) (b.add (by clear * - bm; fun_prop))
  simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.mul_const] at a ⊢
  exact le_of_mul_le_mul_left (by linear_combination a + sound) (mul_pos ρ.pos z.pos)

theorem extend_complete (p : 0 < c) (m : 0 ≤ μ) (m' : 0 ≤ μ') (upper : exc ρ.N J ≤ (1 + ζ) * (μ' * ρ.rank)) (share : exc (Fun.const E J) ρ.A ≤ 2 * ζ * ρ.rank)
    (b : (1 - ζ) * (μ' * ρ.rank) ≤ 𝓛.Q.w.hullAt c μ' (lat (𝓛.emb u ρ.N)) (ρ.B u))
    (b' : (1 - ζ) * (μ * (π.extend z d n l).rank) ≤ 𝓛.Q.w.hullAt c μ (lat (𝓛.emb u (π.extend z d n l).N)) ((π.extend z d n l).B u))
    (complete : len (lat (𝓛.emb u ρ.Γ)) (lat (𝓛.emb u Γ) ⊔ (twist c (lat (𝓛.emb u ρ.Γ)) ⊔ sub (𝓛.emb u Z))) ≤
      (1 - rk Z) * (len (lat (𝓛.emb u ρ.Γ)) (twist c (lat (𝓛.emb u ρ.N)) ⊔ sub (𝓛.emb u J)) + 2 * ζ * c * (μ' * ρ.rank))) :
    (1 - ζ) * μ * c ≤ μ' * (6 * ζ * c + 𝓛.Q.w fun x => gap (ρ.law u x) c) + μ * 𝓛.Q.w fun x => gap ((π.extend z d n l).law u x) c := by
  have a := hullAt_le 𝓛.Q.w (ρ.B u) (ρ.emb_le u) (𝓛.emb u J) p m'
  have a' := hullAt_le 𝓛.Q.w (fun x => π.B u x ⊔ 𝓛.emb u Z) ((𝓛.emb u).mono (l.trans_eq source)) (𝓛.emb u Z) p m
  have t := len_eq_of_le_left (lat_mono (ρ.emb_le u)) (twist c (lat (𝓛.emb u ρ.N)) ⊔ sub (𝓛.emb u J))
  rw [len_target _ _ p.le, span_lat, Emb.excess_hom_eq] at t
  simp only [len_eq, Weight.const_mul, Weight.share, mean_excess_of_values (.const J) (ρ.values u)] at a
  simp only [len_extend z d n l source rank, Weight.const_mul, Weight.share, excess_eq_zero₂.2 le_sup_right, Weight.const, mul_zero, add_zero] at a'
  simp only [extend_N, extend_B, extend_rank, source, rank] at b'
  have q := z.pos
  exact le_of_mul_le_mul_left (by linear_combination c * b' + a' + complete + (1 - rk Z) * (a + c * b + t.ge + c * upper + c * μ' * share)) (mul_pos ρ.pos q)

end

theorem exists_opposes_of_flat (h : 𝓛.Sections C) (F σ : NeutralLattice 𝓛) (d : Disjoint F.T σ.T) (whole : F.Γ = F.N) (r : rk σ.Γ = σ.rank)
    (bal : Balanced 𝓛 c ζ μ F.sys) (flat : Flat 𝓛 c ζ μ' (F.sys * σ.sys)) (size : ∀ i, 𝓛.HasSize i H (F.sys * σ.sys)) (p : 0 < c) (l : c ≤ H) (m : 0 < μ)
    (m' : 0 < μ') (near : μ' ≤ (1 + η) * μ) (z0 : 0 < ζ) (z1 : ζ ≤ η) (e : η ≤ 1 / 3) : ∃ (τ : NeutralLattice 𝓛) (Z : _),
    Scalar 𝓛 (2 * C * (20 * C * H / ζ ^ 2) ^ 2 / c) Z ∧ τ.sys = F.sys * Z ∧ 𝓛.Likely (4 * ζ) fun u => τ.Opposes σ u c (10 * η) (7 * ζ) := by
  rw [← sys_mul d] at flat size
  have same (u z) : σ.law u z = (F.mul σ d).law u z := by rw [law_mul, law_self whole, Measure.dirac_zero_conv]
  obtain ⟨π, sites, source, rank, kernel, eq⟩ : ∃ π : NeutralLattice 𝓛, π.T = (F.mul σ d).T ∧ π.N = (F.mul σ d).Γ ∧ π.rank = (F.mul σ d).rank ∧
      (∀ u z, π.B u z ≤ (F.mul σ d).B u z) ∧ π.sys = F.sys * Maass.sys (Fun.const E σ.Γ) ⊥ :=
    ⟨F.mul (σ.fullSubsystemLattice r) d, rfl, congr($whole.symm ⊓ σ.Γ), rfl, fun _ _ => sup_le_sup_left bot_le _, sys_mul (τ := σ.fullSubsystemLattice r) d⟩
  generalize F.mul σ d = ρ at *
  have ν := mul_pos m' ρ.pos
  obtain ⟨J, le, oJ, cost, corank, share⟩ := ρ.exists_relations flat size p m' (by linarith)
  obtain ⟨T, Z, Γ, d', z, n, sub', -, likely⟩ := exists_congruent h ρ (size 1) cost oJ le (corank.trans (by gcongr; linarith)) share p l ν z0 (by linarith)
  have scalar := (Scalar.const σ.neutral (r ▸ σ.pos)).mul (.of z)
  have e' := π.sys_extend z (sites ▸ d') n (source ▸ sub')
  rw [eq, mul_assoc F.sys] at e'
  refine ⟨_, _, scalar.mono (zero_add _).le, e', (((likely.and flat.balanced.hullAt).and
    (Balanced.hullAt (e' ▸ bal.mul (scalar.2 0).isOver))).of_le (by linarith)).mono fun u ⟨⟨⟨sound, complete⟩, b⟩, b'⟩ => ⟨fun k => ?_, ?_⟩⟩ <;> simp only [same]
  · exact extend_sound z _ n _ source rank d' (kernel u) k sound
  have key := extend_complete z _ n _ source rank p m.le m'.le corank share b b' complete
  have ⟨g0, g⟩ : (𝓛.Q.w fun x => gap (ρ.law u x) c) ∈ Set.Icc 0 c := 𝓛.Q.w.mem_Icc fun _ => ⟨gap_nonneg, (gap_le ..).trans (by simp [p.le])⟩
  have := z0.trans_le z1
  grw [near, z1] at key
  exact le_of_mul_le_mul_left (by linear_combination key + μ * η * (g + 6 * c * e)) m

end NeutralLattice
end RankTwoForms.Heights.Exponents
