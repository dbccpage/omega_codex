import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.AnalyticSteps
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.GL2Laws
import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.TwoLaws
import Gln.Results.Clauses.EllipticCurves.SatoTate.FrobeniusClasses
import Gln.Results.Clauses.EllipticCurves.SatoTate.CompactSubgroupsSL2

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic Matrix Set Polynomial
open GeneralLinearForms.MainStatements₂ (AllFieldsComplements ComplexUnitaryGroup₂ unitaryMatrixEigenvalues CuspidalRep)
open GeneralLinearForms.MainStatements₂.Classical2 (two nm Kind)
open GeneralLinearForms.MainStatements₂.Sato2

namespace MainClauses.ArithmeticGeometry.Joint
open Law Law.Forms
open Elliptic.Rational (two_spec primes)

variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

structure Generic (π : CuspidalRep K) (x : RamanujanSelberg.Pl K → ℝ) : Prop where
  rank : π.n = 2
  finite : FiniteDet π.roots
  spread : Spread π.roots
  root : ∃ S : ℂ[X], ∀ᶠ v in cofinite, (2 * S.eval (π.roots v).prod) ^ 2 * (π.roots v).prod = 1 ∧ S.eval (π.roots v).prod * (π.roots v).sum = x v
  law : Follows x semicircle

open Classical in
theorem density_iff {P : RamanujanSelberg.Pl K → Prop} {c : ℝ} : Density P c ↔ HasDensity {v | P v} c := by
  rw [hasDensity_iff, Density, hasMean_iff]
  rfl

variable (M : AllFieldsComplements)
include M

theorem Generic.norm {π : CuspidalRep K} {x} (h : Generic π x) : ∀ᶠ v in cofinite, ‖(π.roots v).sum‖ = 2 * |x v| := by
  obtain ⟨S, hS⟩ := h.root
  filter_upwards [hS, roots_spec M π] with v ⟨a, b⟩ ⟨_, n⟩
  replace a := congrArg (‖·‖) a
  replace b := congrArg (‖·‖) b
  simp only [norm_mul, norm_pow, n, mul_one, norm_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat] at a b
  rw [← b, ← mul_assoc, (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 a, one_mul]

theorem Generic.not_dihedral {π : CuspidalRep K} {x} (h : Generic π x) : ¬Dihedral π := fun d => dihedral_lacunary M π d (by
  obtain ⟨-, -, -, ⟨atom, -⟩, -⟩ := st_measure
  have := h.law.density 0 0
  rw [Icc_self, Measure.real, measure_singleton, ENNReal.toReal_zero] at this
  exact (density_iff (c := 0)).2 (this.congr ((h.norm M).mono fun v e => Iff.trans (by rw [e]; simp) (norm_eq_zero (a := (π.roots v).sum)))))

theorem exists_group (π : J → CuspidalRep K) (rank : ∀ i, (π i).n = 2) (fin : ∀ i, FiniteDet (π i).roots) : ∃ Γ, LawIn (fun _ => 2) (fun i => (π i).roots) Γ ∧
    ((∀ i, Moment (π i).roots 4 2 ∧ Spread (π i).roots) → Pairwise (fun i j => Apart (π i).roots (π j).roots) →
      (∀ s : UnitaryGroupProduct₃ fun _ : J => 2, (∀ i, (s i).val.det = 1) → s ∈ Γ) ∧ Haar (fun _ => 2) fun i => (π i).roots) := by
  obtain ⟨t, Γ, ht, law⟩ := (M.free.sato.rankTwo K).law J π rank
  rw [show (fun i => twist (π i).roots (t i)) = fun i => (π i).roots from funext fun i => by rw [ht i (fin i), Joint.twist_zero]] at law
  exact ⟨Γ, law⟩

theorem core (full : St_full) {π : J → CuspidalRep K} {x : J → RamanujanSelberg.Pl K → ℝ} (h : ∀ i, Generic (π i) (x i)) {a : J → RamanujanSelberg.Pl K → ℂ} {c : RamanujanSelberg.Pl K → ℂ}
    (ha : ∀ i, ∀ᶠ v in cofinite, c v ≠ 0 ∧ a i v = c v * ((π i).roots v).sum) :
    (∀ i j, Twisted (a i) (a j) ↔ ∀ᶠ v in cofinite, ‖a i v‖ = ‖a j v‖) ∧ ((Pairwise fun i j => ¬Twisted (a i) (a j)) ↔ Independent x semicircle) ∧
    ((Pairwise fun i j => ¬Twisted (a i) (a j)) → ∀ α : J → RamanujanSelberg.Pl K → Multiset ℂ, (∀ i, ∀ᶠ v in cofinite, (π i).roots v = α i v) → ∀ D : Set (J → ℂ), IsClosed D → D.Nonempty →
      (∀ v, (fun i => (α i v).prod) ∈ D) → (∀ d ∈ D, (∀ i, d i ≠ 0) → ∃ᶠ v in cofinite, ∀ i, (α i v).prod = d i) → IsJointSatoTateGroup₂ α {U | (fun i => (U i).val.det) ∈ D}) := by
  have R := M.free.sato.rankTwo K
  have apart (i j) (no : ¬Twisted (a i) (a j)) : Apart (π i).roots (π j).roots := R.apart _ _ (h i).rank (h j).rank ((h i).not_dihedral M) fun ⟨η, tw⟩ => no ⟨η, tw.1, by
    filter_upwards [of_isTwist M tw, ha i, ha j] with v ⟨z, _, e, s, _⟩ p q
    rw [p.2, q.2, e, s, Multiset.sum_singleton, mul_left_comm]⟩
  have same (i j) : ∀ᶠ v in cofinite, (‖a i v‖ = ‖a j v‖ ↔ ‖((π i).roots v).sum‖ = ‖((π j).roots v).sum‖) := by
    filter_upwards [ha i, ha j] with v p q
    rw [p.2, q.2, norm_mul, norm_mul, mul_right_inj' (norm_ne_zero_iff.2 p.1)]
  have iff (i j) : Twisted (a i) (a j) ↔ ∀ᶠ v in cofinite, ‖a i v‖ = ‖a j v‖ := by
    refine ⟨fun ⟨η, one, e⟩ => ?_, fun e => by_contra fun no => apart i j no ((e.and (same i j)).mono fun v m n => n (m.2.1 m.1))⟩
    filter_upwards [e, character M one] with v e ⟨z, n, r⟩
    rw [e, r, Multiset.sum_singleton, norm_mul, n, one_mul]
  obtain ⟨Γ, law, crit⟩ := exists_group M π (fun i => (h i).rank) fun i => (h i).finite
  replace crit (no : Pairwise fun i j => ¬Twisted (a i) (a j)) := crit (fun i => ⟨R.fourth _ (h i).rank ((h i).not_dihedral M), (h i).spread⟩) (no.mono apart)
  refine ⟨iff, ⟨fun no => ?_, fun ind => ind.apart.mono fun i j no tw => no ?_⟩, fun no α e D cl ne mem occ => ?_⟩
  · choose S hS using fun i => (h i).root
    exact independent_of law (crit no).2 S (eventually_all.2 hS) fun i => (h i).law.mean
  · filter_upwards [(iff i j).1 tw, same i j, (h i).norm M, (h j).norm M] with v e s p q
    linarith [s.1 e]
  · replace law := (lawIn_congr (eventually_all.2 e)).1 law
    exact ⟨⟨Γ, law⟩, fun Γ' law' => Set.ext (group_eq law' (full K J α α Γ' Γ law' law (.of_forall fun _ _ => rfl) (crit no).1) cl ne (.of_forall mem) occ)⟩

theorem generic_curve (R : GeneralLinearForms.MainStatements₂.Result) (W : WeierstrassCurve K) [W.IsElliptic] (law : Follows (normalisedTrace W) semicircle) :
    ∃ π : CuspidalRep K, Generic π (normalisedTrace W) ∧ ∀ᶠ v in cofinite, π.roots v = eigenvalues W v := by
  obtain ⟨⟨-, -⟩, ⟨_, _, -⟩, ⟨-, s₂, -⟩, -, -, u, -⟩ := st_measure
  have c := M.free.elliptic.counts K W
  obtain ⟨P, form, rank, inf, type⟩ := (M.fields K).elliptic.powers W 1
  obtain ⟨π, rfl⟩ : ∃ π, P = {π} := by
    refine Multiset.card_eq_one.1 ?_
    rcases c.type with t | t | t
    · exact (type _ _ t).1.2 fun m p _ d => by omega
    · have cont : Continuous fun t : ℝ => (Chebyshev.U ℂ (2 : ℕ)).eval (t : ℂ) := (Polynomial.continuous _).comp Complex.continuous_ofReal
      have := tendsto_nhds_unique (law.mean _ cont) ((Three.weakly R M t st_measure.1.1 s₂ fun n => (u n).2.1).1 _ cont)
      rw [(u 2).1, (u 2).2.1] at this
      norm_num at this
    · exact (type _ _ t).1.2 fun m p _ d => by omega
  have root : ∀ᶠ v in cofinite, π.roots v = eigenvalues W v := by
    filter_upwards [form.roots, Three.trace_eq c] with v r e
    replace r : π.roots v = {Complex.exp (GeneralLinearForms.MainStatements₂.Elliptic.angle W v * Complex.I), Complex.exp (-GeneralLinearForms.MainStatements₂.Elliptic.angle W v * Complex.I)} := by
      refine ((Multiset.singleton_bind π _).symm.trans r).trans ?_
      rw [Multiset.pair_comm]
      norm_num [GeneralLinearForms.MainStatements₂.Elliptic.symSys, Multiset.range_succ]
    rw [← two_sum_prod (a := π.roots v) (r ▸ rfl), r, eigenvalues, ← e, Complex.ofReal_cos, Complex.two_cos]
    simp [← Complex.exp_add]
  have val : ∀ᶠ v in cofinite, (π.roots v).sum = 2 * normalisedTrace W v ∧ (π.roots v).prod = 1 := root.mono fun v e => e ▸ ⟨(two_spec _ _).1, (two_spec _ _).2.1⟩
  obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
  replace inf (k : ℕ) (lt : k < 2) : ((1 : ℕ) : ℂ) / 2 - k ∈ π.exponents τ := by
    rw [(Multiset.singleton_bind π _).symm.trans (inf τ)]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_range.2 lt)
  refine ⟨π, ⟨(Multiset.sum_singleton _).symm.trans rank, ⟨1, one_pos, val.mono fun v m => by rw [m.2, one_pow]⟩, ((M.fields K).sato.spread π).2
    ⟨τ, _, inf 0 two_pos, _, inf 1 one_lt_two, by norm_num⟩,
    ⟨C (1 / 2), val.mono fun v m => ?_⟩, law⟩, root⟩
  rw [m.1, m.2, eval_C]
  constructor <;> ring

theorem curves (R : GeneralLinearForms.MainStatements₂.Result) (single : Law.Curves) (full : St_full) : Joint.Curves := by
  intro K _ _ J _ W _ no a
  choose π gen root using fun i => generic_curve M R (W i) ((single K (W i)).1 (no i)).follows
  have := infinite_primes K
  obtain ⟨p, q, r⟩ := core M full gen (a := a) (c := fun v => (√(Ideal.absNorm v.asIdeal : ℝ) : ℝ)) fun i => (root i).mono fun v e => by
    have ne := Complex.ofReal_ne_zero.2 (sqrt_pos v).ne'
    refine ⟨ne, ?_⟩
    rw [e, eigenvalues, (two_spec _ _).1, normalisedTrace]
    simp only [a, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    field_simp
  refine ⟨fun i j => (p i j).trans (by simp only [a, Complex.norm_intCast, ← Int.cast_abs, Int.cast_inj]), q, fun h => ?_⟩
  simpa only [mem_singleton_iff, funext_iff] using r h _ root {fun _ => 1} isClosed_singleton (singleton_nonempty _) (fun v => funext fun i => (two_spec _ _).2.1)
    fun d m _ => .of_forall fun v i => m ▸ (two_spec _ _).2.1

theorem exists_cusp {κ : Kind} {N : ℕ} {χ : DirichletCharacter ℂ N} {f b e η} (h : GeneralLinearForms.MainStatements₂.Classical2.Normal κ χ f b e η) (ne : κ.s ≠ 0) : ∃ ρ : CuspidalRep ℚ, ρ.n = 2 ∧ FiniteDet ρ.roots ∧
    Spread ρ.roots ∧ ∀ᶠ v in cofinite, ρ.roots v = two (b (nm v)) (χ (nm v)) ∧ (ρ.roots v).sum = b (nm v) ∧ (ρ.roots v).prod = χ (nm v) ∧ ¬nm v ∣ N := by
  have : NeZero N := ⟨h.pos.ne'⟩
  obtain ⟨ρ, att, -⟩ := M.free.classical.correspondence.forth κ N χ f b e η h
  have root : ∀ᶠ v in cofinite, ρ.roots v = two (b (nm v)) (χ (nm v)) ∧ (ρ.roots v).sum = b (nm v) ∧ (ρ.roots v).prod = χ (nm v) ∧ ¬nm v ∣ N :=
    (eventually_not_dvd h.pos).mono fun v no => by
      rw [(att.finite v).1, roots_eq (prime_placeNorm₂ v) no]
      exact ⟨rfl, (two_spec _ _).1, (two_spec _ _).2.1, no⟩
  refine ⟨ρ, att.vector.1, ⟨N.totient, Nat.totient_pos.2 h.pos, root.mono fun v m => ?_⟩, ((M.fields ℚ).sato.spread ρ).2
    ⟨Rat.castHom ℂ, κ.s, by simp [att.exponents], -κ.s, by simp [att.exponents], fun e => ne (by linear_combination e / 2)⟩, root⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_prime_iff_not_dvd (prime_placeNorm₂ v)).2 m.2.2.2
  rw [m.2.2.1, ← hu, ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one]

theorem newforms (full : St_full) : Joint.Newforms := by
  intro J _ κ N χ f b e η h a
  choose π rank fin spread root using fun i => exists_cusp M (h i).1 (h i).2.1
  have gen (s : J → ℂ → ℂ) (hs : ∀ i c, s i c ^ 2 = c) (i) : Generic (π i) fun v => (eigenvalue (χ i) (b i) (s i) v).re := by
    obtain ⟨spec, S, hS⟩ := eigenvalue_spec M.free.classical.newforms (h i).1 (hs i)
    refine ⟨rank i, fin i, spread i, ⟨S, (root i).mono fun v m => ?_⟩, (((laws M (h i).1 (h i).2.1).1 (h i).2.2).1.signed _ (hs i)).2⟩
    have s0 : s i (χ i (nm v)) ≠ 0 := fun z => chi_ne (prime_placeNorm₂ v) m.2.2.2 (by rw [← hs i (χ i _), z, zero_pow two_ne_zero])
    rw [m.2.1, m.2.2.1, hS, show ((eigenvalue (χ i) (b i) (s i) v).re : ℂ) = eigenvalue (χ i) (b i) (s i) v from Complex.ext rfl (spec v).1.symm, eigenvalue]
    refine ⟨?_, (div_eq_inv_mul _ _).symm⟩
    field_simp
    exact (hs i _).symm
  have all (s hs) := core M full (gen s hs) (a := a) (c := fun _ => 1) fun i => (root i).mono fun v m => ⟨one_ne_zero, by rw [m.2.1, one_mul]⟩
  obtain ⟨p, -, r⟩ := all _ fun _ c => Complex.cpow_nat_inv_pow c two_ne_zero
  refine ⟨p, fun s hs => (all s hs).2.1, fun no => ?_⟩
  have nz (i) : NeZero (N i) := ⟨(h i).1.pos.ne'⟩
  have := r no _ (fun i => (root i).mono fun _ => And.left) (range fun (m : ℕ) i => χ i m)
    ((Finite.pi' fun i => finite_range (χ i)).subset (range_subset_iff.2 fun m i => ⟨_, rfl⟩)).isClosed (range_nonempty _)
    (fun v => ⟨nm v, funext fun i => (two_spec _ _).2.1.symm⟩) ?_
  · simpa only [mem_range, funext_iff, eq_comm] using this
  rintro _ ⟨m, rfl⟩ ne ev
  have : NeZero (∏ i, N i) := ⟨Finset.prod_ne_zero_iff.2 fun i _ => (nz i).ne⟩
  have u : IsUnit (m : ZMod (∏ i, N i)) := (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.prod_right fun i _ =>
    (ZMod.isUnit_iff_coprime _ _).1 (by_contra fun n => ne i ((χ i).map_nonunit n)))
  simp only [(two_spec _ _).2.1] at ev
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((primes (.refl ℚ) (P := fun p => ¬∀ i, χ i p = χ i m)).1 ev)
  obtain ⟨p, lt, hp, e⟩ := Nat.forall_exists_prime_gt_and_eq_mod u n
  exact hn p lt.le hp fun i => congrArg (χ i) ((ZMod.natCast_eq_natCast_iff _ _ _).2 (((ZMod.natCast_eq_natCast_iff _ _ _).1 e).of_dvd (Finset.dvd_prod_of_mem N (Finset.mem_univ i))))

theorem dihedralNewforms : DihedralNewforms := by
  intro κ N χ f b e η h ne dih α
  obtain ⟨-, ⟨-, -, _⟩, -, ⟨-, -, half, -⟩, -⟩ := st_measure
  obtain ⟨ρ, rank, fin, spread, root⟩ := exists_cusp M h ne
  have H := (laws M h ne).2 dih
  have iff {Γ} : LawIn (fun _ => 2) (fun _ : Unit => ρ.roots) Γ ↔ LawIn _ α Γ := lawIn_congr (root.mono fun v m _ => m.1)
  have lac : Lacunary ρ.roots := fun d => by
    have := H.density 0 0
    rw [Icc_self, map_measureReal_apply continuous_abs.measurable (measurableSet_singleton 0), show abs ⁻¹' {(0 : ℝ)} = {0} by ext; simp, half] at this
    linarith [tendsto_nhds_unique this (((Joint.density_iff (c := 0)).1 d).congr (root.mono fun v m => by simp [m.2.1]))]
  refine ⟨(exists_group M (fun _ : Unit => ρ) (fun _ => rank) fun _ => fin).imp fun Γ l => iff.1 l.1, fun Γ law => ⟨?_, fun one => ?_⟩⟩
  · exact (M.free.sato.groups ℚ Unit _ _ Γ () (iff.2 law) (Joint.twist_zero ρ.roots ▸ (M.fields ℚ).sato.square ρ 0)).named.prime Nat.prime_two lac spread
  obtain ⟨_, g, eigen, law⟩ := iff.2 law
  let p : Γ →* GL (Fin 2) ℂ := (entry Γ ()).toHomUnits
  have hp : Continuous p := Units.continuous_iff.2 ⟨continuous_entry Γ (), (continuous_entry Γ ()).comp continuous_inv⟩
  have c : IsCompact (p.range : Set (GL (Fin 2) ℂ)) := isCompact_range hp
  have := isCompact_iff_compactSpace.1 c
  have : CompactSpace p.range := this
  obtain ⟨det, map⟩ := haar c (Indep.isEquidistributed (Indep.equidistributed_map law ⟨p.rangeRestrict, hp.subtype_mk _⟩ p.rangeRestrict_surjective))
    (((lawIn_val eigen).and root).mono fun v m => ⟨congrArg (·.re / 2) ((m.1 ()).1.trans m.2.2.1), ((m.1 ()).2.trans m.2.2.2.1).trans (by
      rw [one, MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd (prime_placeNorm₂ v)).2 m.2.2.2.2)])⟩) (H.trivial one).2.mean
  let _ := borel p.range
  have : BorelSpace p.range := ⟨rfl⟩
  obtain ⟨ν, _, _⟩ := Indep.exists_haar p.range
  refine ((st_group st_measure _ c det ν _ (map ν)).2.2 rfl).imp fun y hy x => Iff.trans ⟨fun ⟨y, m, e⟩ => ⟨⟨y, m⟩, Units.ext e⟩, ?_⟩ (hy x)
  rintro ⟨y, rfl⟩
  exact ⟨y, y.2, rfl⟩

end MainClauses.ArithmeticGeometry.Joint
