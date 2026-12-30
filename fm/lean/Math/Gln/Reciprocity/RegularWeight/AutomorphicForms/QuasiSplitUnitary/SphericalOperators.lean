import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.LatticeFiltration
import Gln.Functoriality.SmallRank.PadicGroups.FintzenShin.ParahoricBruhatDecomposition
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.IrreducibleMatrix
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalOperatorsAllLevels
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem cmp_loc (w : Pl E) (x : GL (Fin N) (Fv E w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin N) (Fv E w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : GLa E N} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin N) (Fv E w) => x.val a b) (h w))
theorem comm_of {w : Pl E} {y : GLa E N} (hy : localComponentGL w y = 1) (h : GL (Fin N) (Fv E w)) : Commute y (localToAdelicGL w h) := by
  refine gl_ext fun u => ?_
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e; rw [hy, one_mul, mul_one]
  · rw [cmp_loc_ne e, one_mul, mul_one]
theorem loc_comm {w u : Pl E} (h : u ≠ w) (a : GL (Fin N) (Fv E w)) (b : GL (Fin N) (Fv E u)) :
    Commute (localToAdelicGL w a) (localToAdelicGL u b) := comm_of (cmp_loc_ne h a) b
theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {g : GLa E N} : g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]
theorem loc_mem {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {w : Pl E} {x : GL (Fin N) (Fv E w)} (h : x ∈ J w) :
    localToAdelicGL w x ∈ prodGL J := mem_prod.2 fun u => by
  by_cases e : u = w
  · subst e; rwa [cmp_loc]
  · rw [cmp_loc_ne e]; exact one_mem _
theorem fac {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (w : Pl E) : ∀ x ∈ prodGL J, ∃ k, localToAdelicGL w k ∈ prodGL J ∧
    ∀ h, Commute (x * (localToAdelicGL w k)⁻¹) (localToAdelicGL w h) := fun x hx =>
  ⟨localComponentGL w x, loc_mem (mem_prod.1 hx w), fun h => comm_of (by rw [map_mul, map_inv, cmp_loc, mul_inv_cancel]) h⟩
theorem ideal_hecke {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) {t} (h : t ∈ L.ideal) : t ∈ L.hecke :=
  fun x _ => L.ideal.mul_mem_left x h
theorem comm_congr {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) {h h' d d' : MonoidAlgebra S 𝒢} (m : h ∈ L.hecke)
    (m' : h' ∈ L.hecke) (c : h * h' - h' * h ∈ L.ideal) (e : h - d ∈ L.ideal) (e' : h' - d' ∈ L.ideal) :
    d * d' - d' * d ∈ L.ideal := by
  have key : d * d' - d' * d = (h * h' - h' * h) - h * (h' - d') - (h - d) * h' + (h - d) * (h' - d') + h' * (h - d) +
      (h' - d') * h - (h' - d') * (h - d) := by noncomm_ring
  rw [key]
  exact sub_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem c (L.ideal.mul_mem_left _ e')) (m' _ e))
    (L.ideal.mul_mem_left _ e')) (L.ideal.mul_mem_left _ e)) (m _ e')) (L.ideal.mul_mem_left _ e)
theorem level_eq {S 𝒢 : Type} [CommRing S] [Group 𝒢] (R : Level S 𝒢) (K : Subgroup 𝒢) (hK : R.K = K) (hχ : ∀ k, R.χ k = 1) :
    R = Level.triv S K := by
  obtain ⟨K', χ⟩ := R
  obtain rfl : K' = K := hK
  show _ = Level.mk _ 1
  congr 1
  exact MonoidHom.ext hχ
theorem dbl_map {G H : Type} [Group G] [Group H] (j : H →* G) (K : Subgroup H) (δ : H)
    (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    dbl ℂ j K δ = MonoidAlgebra.mapDomain j (dbl ℂ (MonoidHom.id H) K δ) := by
  rw [dbl, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  have := map_sum (MonoidAlgebra.mapDomainRingHom ℂ j) (fun h : H ⧸ K => MonoidAlgebra.single ((MonoidHom.id H) h.out) (1 : ℂ)) hf.toFinset
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun h _ => ?_
  show _ = MonoidAlgebra.mapDomain j _
  simp [MonoidAlgebra.mapDomain_single]
theorem orb_fin (v : Pl E) (δ : GL (Fin N) (Fv E v)) (hd : ∀ i j, i ≠ j → δ.val i j = 0) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (δ : GL (Fin N) (Fv E v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))).Finite := by
  have hl : ArithmeticGroupCohomology.IsLocLev (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ArithmeticGroupCohomology.IsDom (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) δ := ⟨hd, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, -⟩ := ArithmeticGroupCohomology.locComm E v N ℂ _ _ hl δ δ dm dm
  obtain ⟨X, hX⟩ := ArithmeticGroupCohomology.LevelIdealQuotient.reps_ex _ δ f1
  exact ArithmeticGroupCohomology.LevelIdealQuotient.orbit_fin (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) hX
theorem place (L : Level ℂ (GLa E N)) (v : Pl E)
    (hf : ∀ x ∈ L.K, ∃ k, localToAdelicGL v k ∈ L.K ∧ ∀ h, Commute (x * (localToAdelicGL v k)⁻¹) (localToAdelicGL v h))
    (hres : L.res (localToAdelicGL v) = Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (δ δ' : GL (Fin N) (Fv E v))
    (hd : ∀ i j, i ≠ j → δ.val i j = 0) (hd' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ L.hecke ∧
    dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ * dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ' -
      dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ' * dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ L.ideal := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob ℂ _ _ L (localToAdelicGL v) hf
  rw [hres] at g1 g2
  set Lk : Level ℂ (GL (Fin N) (Fv E v)) := Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) with hLk
  have hl : ArithmeticGroupCohomology.IsLocLev Lk (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ∀ t : GL (Fin N) (Fv E v), (∀ i j, i ≠ j → t.val i j = 0) → ArithmeticGroupCohomology.IsDom Lk t := fun t ht =>
    ⟨ht, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, m1, c1, -, -, k1⟩ := ArithmeticGroupCohomology.locComm E v N ℂ Lk _ hl δ δ' (dm _ hd) (dm _ hd')
  obtain ⟨f2, m2, -, -, -, k2⟩ := ArithmeticGroupCohomology.locComm E v N ℂ Lk _ hl δ' δ (dm _ hd') (dm _ hd)
  have e1 := k1 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have e2 := k2 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have o1 := orb_fin (N := N) v δ hd
  have o2 := orb_fin (N := N) v δ' hd'
  rw [dbl_map _ _ _ o1, dbl_map _ _ _ o2]
  have md : dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ Lk.hecke := by
    have := sub_mem m1 (ideal_hecke Lk e1)
    rwa [sub_sub_cancel] at this
  refine ⟨g2 _ md, ?_⟩
  have c := comm_congr Lk m1 m2 c1 e1 e2
  have : MonoidAlgebra.mapDomainRingHom ℂ (localToAdelicGL v) _ ∈ L.ideal := g1 _ c
  rw [map_sub, map_mul, map_mul] at this
  exact this
theorem mapDomain_mul_comm₂ {S 𝒢 H H' : Type} [CommRing S] [Group 𝒢] [Group H] [Group H'] (j : H →* 𝒢) (j' : H' →* 𝒢)
    (hc : ∀ h h', Commute (j h) (j' h')) (t : MonoidAlgebra S H) (t' : MonoidAlgebra S H') :
    MonoidAlgebra.mapDomain j t * MonoidAlgebra.mapDomain j' t' = MonoidAlgebra.mapDomain j' t' * MonoidAlgebra.mapDomain j t := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
  | single h c =>
    induction t' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
    | single h' c' =>
      simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, (hc h h').eq, mul_comm c]
theorem res_triv (L : Level ℂ (GLa E N)) {v : Pl E} {J J' : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (hK : L.K = prodGL J)
    (hJ : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (hJ' : J' v = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (hχ : ∀ x : L.K, x.1 ∈ prodGL J' → L.χ x = 1) :
    L.res (localToAdelicGL v) = Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) := by
  have hk : ∀ x, localToAdelicGL v x ∈ L.K ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := fun x => by
    rw [hK]
    constructor
    · intro h
      have := mem_prod.1 h v
      rwa [cmp_loc, hJ] at this
    · intro h
      exact loc_mem (hJ ▸ h)
  refine level_eq _ _ (Subgroup.ext hk) fun k => ?_
  have h1 : k.1 ∈ J' v := hJ'.symm ▸ (hk k.1).1 k.2
  have := hχ ((localToAdelicGL v).subgroupComap L.K k) (loc_mem h1)
  show (L.χ ((localToAdelicGL v).subgroupComap L.K k)) = 1
  exact this
theorem tk_apply_eq_zero_of_ne₂ (v : Pl E) (k : ℕ) : ∀ i j, i ≠ j → (UnitaryTraceFormula.tk v N k).val i j = 0 := fun i j h => by
  show Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ h
theorem sph_act (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) (h : IsProductLevelGL L S) : ∃ a : L.Act (TS S N), IsSph a := by
  obtain ⟨J, hJ, hK, hJS⟩ := h.prod
  obtain ⟨J', hJ', hS', hχ⟩ := h.ker
  have pl : ∀ v ∉ S, ∀ k k', _ := fun v hv k k' => place (N := N) L v (fun x hx => by
    rw [hK] at hx ⊢
    exact fac v x hx) (res_triv L hK (hJS v hv) (hS' v hv) hχ) (UnitaryTraceFormula.tk v N k) (UnitaryTraceFormula.tk v N k') (tk_apply_eq_zero_of_ne₂ v k) (tk_apply_eq_zero_of_ne₂ v k')
  let o : {v : Pl E // v ∉ S} × Fin N → MonoidAlgebra ℂ (GLa E N) := fun p =>
    dbl ℂ (localToAdelicGL p.1.1) (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin N)) (UnitaryTraceFormula.tk p.1.1 N (p.2.val + 1))
  have mem : ∀ p, o p ∈ L.hecke := fun p => (pl p.1.1 p.1.2 _ (p.2.val + 1)).1
  have comm : ∀ p p', o p * o p' - o p' * o p ∈ L.ideal := fun p p' => by
    obtain ⟨⟨v, hv⟩, i⟩ := p
    obtain ⟨⟨v', hv'⟩, i'⟩ := p'
    by_cases e : v = v'
    · subst e
      exact (pl v hv (i.val + 1) (i'.val + 1)).2
    · show dbl ℂ (localToAdelicGL v) _ _ * dbl ℂ (localToAdelicGL v') _ _ - dbl ℂ (localToAdelicGL v') _ _ * dbl ℂ (localToAdelicGL v) _ _ ∈ L.ideal
      rw [dbl_map _ _ _ (orb_fin v _ (tk_apply_eq_zero_of_ne₂ v _)), dbl_map _ _ _ (orb_fin v' _ (tk_apply_eq_zero_of_ne₂ v' _)),
        mapDomain_mul_comm₂ _ _ (fun a b => loc_comm (Ne.symm e) a b), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk ℂ (GLa E N) _ L).1 o mem comm
  refine ⟨a, fun p => ?_⟩
  show a.op (MvPolynomial.X p) - o p ∈ L.ideal
  rw [ha p, sub_self]
  exact zero_mem _
theorem exists_Km_le_of_isOpen (w : Pl E) {J : Subgroup (GL (Fin N) (Fv E w))} (ho : IsOpen (J : Set (GL (Fin N) (Fv E w))))
    (hJ : J ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) : ∃ m, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ J := by
  letI : MeasurableSpace (GL (Fin N) (Fv E w)) := borel _
  haveI : SimpleTraceFormula.LG (GL (Fin N) (Fv E w)) := SimpleTraceFormula.gl_borel
  have hc : IsCompact (J : Set (GL (Fin N) (Fv E w))) :=
    SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (J.isClosed_of_isOpen ho) hJ
  obtain ⟨j, hj⟩ := (UnitaryTraceFormula.os0 E w N).2.2.2.2.2.2.1 _ (SimpleTraceFormula.SmoothConvolutionOperator.doubleCoset_locConstCompact ho hc)
  refine ⟨j, fun g hg => ?_⟩
  have := (hj g hg 1).1
  by_contra c
  simp [SimpleTraceFormula.SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator, c] at this
theorem sph_lev (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) (h : IsProductLevelGL L S) : ∃ m : Pl E → ℕ, (∀ v ∉ S, m v = 0) ∧
    IsProductLevelGL (principalLevel₂ N m) S ∧ ∃ h : (principalLevel₂ N m).K ≤ L.K, ∀ u : (principalLevel₂ N m).K, L.χ ⟨u, h u.2⟩ = 1 := by
  obtain ⟨J, hJ, hK, hJS⟩ := h.prod
  obtain ⟨J', hJ', hS', hχ⟩ := h.ker
  have ex : ∀ w, ∃ m, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ J w ⊓ J' w := fun w =>
    exists_Km_le_of_isOpen w ((hJ.1 w).1.inter (hJ'.1 w).1) (inf_le_left.trans (hJ.1 w).2)
  choose m0 hm0 using ex
  let m : Pl E → ℕ := fun w => if w ∈ S then m0 w else 0
  have hz : ∀ v ∉ S, m v = 0 := fun v hv => if_neg hv
  have k0 : ∀ w, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 0 = SymplecticTransfer.IntegralGLSubgroup w (Fin N) := fun w => (UnitaryTraceFormula.os0 E w N).2.2.2.2.1
  have hkm : ∀ w, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) ≤ J w ⊓ J' w := fun w => by
    by_cases hw : w ∈ S
    · simp only [m, if_pos hw]; exact hm0 w
    · rw [hz w hw, k0, hJS w hw, hS' w hw, inf_idem]
  have lev : IsLev fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) := ⟨fun w => ⟨((UnitaryTraceFormula.os0 E w N).2.2.2.2.2.1 (m w)).1,
    fun g hg => (((UnitaryTraceFormula.os0 E w N).2.2.2.2.2.1 (m w)).2.2.1 g |>.1 hg).1⟩, S.finite_toSet.subset fun w hw => by
      by_contra c
      exact hw (by show UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = _; rw [hz w c]; exact k0 w)⟩
  have off : ∀ w ∉ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = SymplecticTransfer.IntegralGLSubgroup w (Fin N) := fun w hw => by rw [hz w hw]; exact k0 w
  refine ⟨m, hz, ⟨⟨_, lev, rfl, off⟩, ⟨_, lev, off, fun x _ => rfl⟩⟩,
    fun g hg => hK ▸ mem_prod.2 fun w => (hkm w (mem_prod.1 hg w)).1,
    fun u => hχ _ (mem_prod.2 fun w => (hkm w (mem_prod.1 u.2 w)).2)⟩
end SphericalOperatorsAllLevels
end AutomorphicCohomology
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.RadicalIwahoriInclusion
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicCohomology.InterleavedLatticeChain
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}

theorem ceil_ex (d z : ℤ) (hd : 0 < d) : ∃ q, d * (q - 1) < z ∧ z ≤ d * q := by
  have e : d * (z / d) + z % d = z := Int.mul_ediv_add_emod z d
  have h0 := Int.emod_nonneg z hd.ne'
  have h1 := Int.emod_lt_of_pos z hd
  generalize z / d = Q at e
  generalize z % d = R at e h0 h1
  by_cases hz : R = 0
  · subst hz; exact ⟨Q, by nlinarith, by nlinarith⟩
  · have hR : 0 < R := by omega
    exact ⟨Q + 1, by nlinarith, by nlinarith⟩

theorem cancel2 (hn : 0 < n) {a b : ℤ} (h : 2 * (n : ℤ) * a < 2 * n * b) : a < b :=
  lt_of_mul_lt_mul_left h (by positivity)

theorem pos_lt (a : Fin (2 * n)) : pos n a < 2 * n := by
  have := a.isLt; unfold pos; split <;> omega
theorem pos_inj {a b : Fin (2 * n)} (h : pos n a = pos n b) : a = b := by
  unfold pos at h; apply Fin.ext; split_ifs at h <;> omega

theorem exp_le_one_of {m : ℤ} (h : 0 ≤ m) : WithZero.exp (-m) ≤ 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem InP.mul (hn : 0 < n) {r s : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x)
    (hy : InP w n s y) : InP w n (r + s) (x * y) := by
  intro a b m hm
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun c _ => ?_
  obtain ⟨q1, h1, h1'⟩ := ceil_ex (2 * (n : ℤ)) (r + pos n a - pos n c) (by omega)
  obtain ⟨q2, h2, h2'⟩ := ceil_ex (2 * (n : ℤ)) (s + pos n c - pos n b) (by omega)
  rw [map_mul]
  refine (mul_le_mul' (hx a c q1 h1) (hy c b q2 h2)).trans ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  have : 2 * (n : ℤ) * (m - 1) < 2 * n * (q1 + q2) := by nlinarith
  have := cancel2 hn this
  omega

theorem InP.add {r : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) (hy : InP w n r y) :
    InP w n r (x + y) := fun a b m hm => Valuation.map_add_le _ (hx a b m hm) (hy a b m hm)
theorem InP.neg {r : ℤ} {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) : InP w n r (-x) :=
  fun a b m hm => by rw [Matrix.neg_apply, Valuation.map_neg]; exact hx a b m hm
theorem InP.sub {r : ℤ} {x y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) (hy : InP w n r y) :
    InP w n r (x - y) := by rw [sub_eq_add_neg]; exact InP.add hx (InP.neg hy)
theorem InP.mono {r s : ℤ} {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x) (h : s ≤ r) :
    InP w n s x := fun a b m hm => hx a b m (by omega)
theorem inP_zero (r : ℤ) : InP w n r (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) :=
  fun a b m _ => by simp
theorem InP.smul {r : ℤ} {c : Fv F w} (hc : Valued.v c ≤ 1) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)}
    (hx : InP w n r x) : InP w n r (c • x) := fun a b m hm => by
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' hc).trans (hx a b m hm)
theorem InP.le_one {r : ℤ} (hr : 0 ≤ r) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x)
    (a b : Fin (2 * n)) : Valued.v (x a b) ≤ 1 := by
  have := pos_lt a; have := pos_lt b
  simpa using hx a b 0 (by push_cast; linarith)
theorem InP.lt_one {r : ℤ} (hr : 2 * (n : ℤ) ≤ r) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : InP w n r x)
    (a b : Fin (2 * n)) : Valued.v (x a b) < 1 := by
  have := pos_lt a; have := pos_lt b
  refine lt_of_le_of_lt (hx a b 1 (by push_cast; linarith)) ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega


variable (w n) in
abbrev IwI : Subgroup (GLv (Fin (2 * n)) w) := TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (pos n)

theorem inP_zero_of_mem_IwI (hn : 0 < n) {g : GLv (Fin (2 * n)) w} (h : g ∈ IwI w n) : InP w n 0 g.val := by
  intro a b m hm
  have := pos_lt a; have := pos_lt b
  by_cases e : pos n b < pos n a
  · have hlt := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 h).2 a b e
    have : m - 1 < 1 := cancel2 hn (by linarith)
    exact (ArithmeticGroupCohomology.FintzenShinCharacter.lt_one_le hlt).trans (WithZero.exp_le_exp.2 (by omega))
  · have : m - 1 < 0 := cancel2 hn (by linarith)
    exact (((TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 h).1 a b).1).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)

theorem mem_IwI_of_inP_sub_one {r : ℤ} (hr : 2 * (n : ℤ) ≤ r) {g : GLv (Fin (2 * n)) w} (h : InP w n r (g.val - 1)) : g ∈ IwI w n := by
  have hlt : ∀ i j, Valued.v ((g.val - 1) i j) < 1 := InP.lt_one hr h
  have e : g.val = 1 + (g.val - 1) := by abel
  have hle : ∀ i j, Valued.v (g.val i j) ≤ 1 := fun i j => by
    rw [e, Matrix.add_apply]
    refine Valuation.map_add_le _ ?_ (hlt i j).le
    by_cases e' : i = j
    · subst e'; simp
    · simp [Matrix.one_apply_ne e']
  refine ⟨⟨hle, fun i j hb => ?_⟩, ?_⟩
  · have hne : i ≠ j := fun e' => by rw [e'] at hb; exact lt_irrefl _ hb
    have := hlt i j
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at this
  · rw [e]; exact ArithmeticGroupCohomology.FintzenShinCharacter.det_one_add hlt

theorem mem_Jc_iff_inP_sub_one (hn : 0 < n) {r : ℤ} (hr : 2 * (n : ℤ) ≤ r) {g : GLv (Fin (2 * n)) w} :
    g ∈ PrincipalUnitFiltration w n r ↔ InP w n r (g.val - 1) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => simpa using inP_zero (w := w) (n := n) r
  | mul a b _ _ ha hb =>
    have e : (a * b).val - 1 = (a.val - 1) + (b.val - 1) + (a.val - 1) * (b.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [e]
    exact InP.add (InP.add ha hb) (InP.mono (InP.mul hn ha hb) (by omega))
  | inv a _ ha =>
    have hi : InP w n 0 (a⁻¹).val := inP_zero_of_mem_IwI hn (inv_mem (mem_IwI_of_inP_sub_one hr ha))
    have e : (a⁻¹).val - 1 = -((a.val - 1) * (a⁻¹).val) := by
      rw [sub_mul, one_mul, ← Units.val_mul, mul_inv_cancel]; simp
    rw [e]
    exact InP.mono (InP.neg (InP.mul hn ha hi)) (by omega)

end AutomorphicCohomology.RadicalIwahoriInclusion

end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CuspidalTypeRadical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.RadicalIwahoriInclusion AutomorphicCohomology.CuspidalTypeStatements
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}

theorem v_le_iff (x : Fv F w) (m : ℤ) : Valued.v x ≤ WithZero.exp (-m) ↔ ‖x‖ ≤ SymplecticTransfer.qv w ^ (-m) := by
  by_cases hx : x = 0
  · subst hx; simp [zpow_nonneg (SymplecticTransfer.residueCard_pos₃ (v := w)).le]
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = WithZero.exp k := by
      have : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      exact ⟨WithZero.log (Valued.v x), (WithZero.exp_log this).symm⟩
    rw [hk, SymplecticTransfer.norm_of_val (v := w) hk, WithZero.exp_le_exp, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ (v := w))]

theorem v_le_one {c : Fv F w} (hc : ‖c‖ ≤ 1) : Valued.v c ≤ 1 := by
  have := (v_le_iff c 0).2 (by simpa using hc)
  simpa using this

theorem exists_Dd_eq_and_norm_pow_le {p k r₀ : ℕ} (hp : p.Prime) :
    ∃ K : ℕ, UniformizerDepth w p k r₀ = r₀ + 1 + K ∧ ‖(SymplecticTransfer.unif w : Fv F w)‖ ^ K ≤ ‖(p : Fv F w)‖ ^ k := by
  have p0 : (p : Fv F w) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hex : ∃ K : ℕ, ‖(SymplecticTransfer.unif w : Fv F w)‖ ^ K ≤ ‖(p : Fv F w)‖ ^ k := by
    rw [SymplecticTransfer.norm_unif (v := w)]
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 p0) k) (SymplecticTransfer.inv_residueCard_lt_one₂ (v := w))
    exact ⟨K, hK.le⟩
  exact ⟨_, rfl, Classical.epsilon_spec hex⟩

theorem valued_inv_pow_le_exp {p k K : ℕ} (hK : ‖(SymplecticTransfer.unif w : Fv F w)‖ ^ K ≤ ‖(p : Fv F w)‖ ^ k) :
    Valued.v (((p : Fv F w) ^ k)⁻¹) ≤ WithZero.exp (K : ℤ) := by
  have h := (v_le_iff (((p : Fv F w) ^ k)⁻¹) (-(K : ℤ))).2 ?_
  · simpa using h
  rw [neg_neg, zpow_natCast, norm_inv, norm_pow]
  rw [SymplecticTransfer.norm_unif (v := w)] at hK
  have q0 : 0 < (SymplecticTransfer.qv w)⁻¹ ^ K := pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ (v := w))) K
  calc (‖(p : Fv F w)‖ ^ k)⁻¹ ≤ ((SymplecticTransfer.qv w)⁻¹ ^ K)⁻¹ := inv_anti₀ q0 hK
    _ = SymplecticTransfer.qv w ^ K := by rw [inv_pow, inv_inv]

theorem InP.smul_exp {s K : ℤ} {c : Fv F w} (hc : Valued.v c ≤ WithZero.exp K)
    {y : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hy : InP w n s y) : InP w n (s - 2 * n * K) (c • y) :=
  fun a b m hm => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul]
    refine (mul_le_mul' hc (hy a b (m + K) (by nlinarith))).trans ?_
    rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega

theorem mem_Xc_iff {r : ℤ} {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} :
    x ∈ UpperBlockRadicalPower w n r ↔ InP w n r x ∧ URs w n x := by
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure h⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨inP_zero r, fun a b _ => rfl⟩
  | add a b _ _ ha hb =>
    exact ⟨InP.add ha.1 hb.1, fun i j h => by rw [Matrix.add_apply, ha.2 i j h, hb.2 i j h, add_zero]⟩
  | neg a _ ha => exact ⟨InP.neg ha.1, fun i j h => by rw [Matrix.neg_apply, ha.2 i j h, neg_zero]⟩

theorem mul_self_eq_zero_of_URs {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : URs w n x) : x * x = 0 := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : c.val < n
  · rw [hx a c (fun h => by omega), zero_mul]
  · rw [hx c b (fun h => by omega), mul_zero]

theorem URs_mul_left {A x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hA : IsSiegelBlockDiagonal w n A) (hx : URs w n x) :
    URs w n (A * x) := fun a b hab => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c.val < n ∧ n ≤ b.val
  · have ha : ¬ a.val < n := fun ha => hab ⟨ha, hc.2⟩
    rw [hA a c (fun e => ha (e.2 hc.1)), zero_mul]
  · rw [hx c b hc, mul_zero]

theorem URs_mul_right {A x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hA : IsSiegelBlockDiagonal w n A) (hx : URs w n x) :
    URs w n (x * A) := fun a b hab => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : a.val < n ∧ n ≤ c.val
  · have hb : b.val < n := by by_contra hb; exact hab ⟨hc.1, by omega⟩
    rw [hA c b (fun e => by have := e.2 hb; omega), mul_zero]
  · rw [hx a c hc, zero_mul]


theorem SLev_inv_of_SLev {m : GLv (Fin (2 * n)) w} (h : IsSiegelBlockDiagonal w n m.val) : IsSiegelBlockDiagonal w n (m⁻¹).val := by
  let _ : Invertible m.val := Units.invertible m
  have h1 : Matrix.BlockTriangular m.val (fun i : Fin (2 * n) => if i.val < n then 0 else 1) := by
    intro i j hij
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [hi, hj] at hij
    exact h i j (fun e => hi (e.2 hj))
  have h2 : Matrix.BlockTriangular m.val (fun i : Fin (2 * n) => if i.val < n then 1 else 0) := by
    intro i j hij
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [hi, hj] at hij
    exact h i j (fun e => hj (e.1 hi))
  have i1 := Matrix.blockTriangular_inv_of_blockTriangular h1
  have i2 := Matrix.blockTriangular_inv_of_blockTriangular h2
  rw [Matrix.coe_units_inv]
  intro i j hij
  by_cases hi : i.val < n
  · have hj : ¬ j.val < n := fun hj => hij ⟨fun _ => hj, fun _ => hi⟩
    exact @i2 i j (by simp [hi, hj])
  · have hj : j.val < n := by by_contra hj; exact hij ⟨fun e => absurd e hi, fun e => absurd e hj⟩
    exact @i1 i j (by simp [hi, hj])

theorem unit_of {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hx : URs w n x) :
    ∃ g : GLv (Fin (2 * n)) w, g.val = 1 + x :=
  ⟨⟨1 + x, 1 - x, by rw [show (1 + x) * (1 - x) = 1 - x * x by noncomm_ring, mul_self_eq_zero_of_URs hx, sub_zero],
    by rw [show (1 - x) * (1 + x) = 1 - x * x by noncomm_ring, mul_self_eq_zero_of_URs hx, sub_zero]⟩, rfl⟩

theorem triv_of (hn : 0 < n) {p k K : ℕ} (hp : p.Prime) {r : ℤ} (hr : 2 * (n : ℤ) ≤ r)
    (hK : Valued.v (((p : Fv F w) ^ k)⁻¹) ≤ WithZero.exp (K : ℤ)) (hrK : 2 * (n : ℤ) * K ≤ r)
    {m : GLv (Fin (2 * n)) w} (hm : m ∈ PrincipalUnitFiltration w n r) (hM : IsSiegelBlockDiagonal w n m.val) {x : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)}
    (hx : InP w n r x ∧ URs w n x) :
    ∃ x', (InP w n r x' ∧ URs w n x') ∧ m.val * x * (m⁻¹).val - x = p ^ k • x' := by
  have p0 : (p : Fv F w) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hmm : m.val * (m⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hy : m.val * x * (m⁻¹).val - x = ((m.val - 1) * x - x * (m.val - 1)) * (m⁻¹).val := by
    simp only [sub_mul, mul_sub, Matrix.mul_assoc, mul_one, one_mul, hmm]
    abel
  have hmI : InP w n r (m.val - 1) := (mem_Jc_iff_inP_sub_one hn hr).1 hm
  have hmi : InP w n 0 (m⁻¹).val := inP_zero_of_mem_IwI hn (inv_mem (mem_IwI_of_inP_sub_one hr hmI))
  have hy2 : InP w n (r + r) (m.val * x * (m⁻¹).val - x) := by
    rw [hy]
    exact InP.mono (InP.mul hn (InP.sub (InP.mul hn hmI hx.1) (InP.mul hn hx.1 hmI)) hmi) (by omega)
  have hyU : URs w n (m.val * x * (m⁻¹).val - x) := fun a b hab => by
    rw [Matrix.sub_apply, URs_mul_right (SLev_inv_of_SLev hM) (URs_mul_left hM hx.2) a b hab, hx.2 a b hab, sub_zero]
  refine ⟨((p : Fv F w) ^ k)⁻¹ • (m.val * x * (m⁻¹).val - x), ⟨InP.mono (InP.smul_exp hK hy2) (by omega),
    fun a b hab => by rw [Matrix.smul_apply, hyU a b hab, smul_zero]⟩, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (Fv F w), smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero _ p0), one_smul]

theorem fsRad : FsRad := by
  intro F _ _ w n p k r₀ hp hpw hn
  obtain ⟨K, hD, hK⟩ := exists_Dd_eq_and_norm_pow_le (w := w) (k := k) (r₀ := r₀) hp
  have n0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have r0 : (0 : ℤ) ≤ r₀ := Int.natCast_nonneg r₀
  have K0 : (0 : ℤ) ≤ K := Int.natCast_nonneg K
  have hr : 2 * (n : ℤ) ≤ rr w n p k r₀ := by
    unfold rr; rw [hD]; push_cast; nlinarith [mul_nonneg n0 r0, mul_nonneg n0 K0]
  have hrK : 2 * (n : ℤ) * K ≤ rr w n p k r₀ := by
    unfold rr; rw [hD]; push_cast; nlinarith [mul_nonneg n0 r0, mul_nonneg n0 K0]
  have hX : ∀ x, x ∈ UpperBlockRadicalPower w n (rr w n p k r₀) ↔ InP w n (rr w n p k r₀) x ∧ URs w n x := fun x => mem_Xc_iff
  refine ⟨hX, fun x hx => unit_of ((hX x).1 hx).2, fun c hc x hx => ?_, fun m hm hM x hx => ?_⟩
  · rw [hX] at hx ⊢
    exact ⟨InP.smul (v_le_one hc) hx.1, fun a b hab => by rw [Matrix.smul_apply, hx.2 a b hab, smul_zero]⟩
  · obtain ⟨x', h1, h2⟩ := triv_of hn hp hr (valued_inv_pow_le_exp hK) hrK hm hM ((hX x).1 hx)
    exact ⟨x', (hX x').2 h1, h2⟩

end AutomorphicCohomology.CuspidalTypeRadical
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IwahoriRadicalMembership
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.InterleavedPositionInequalities
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}

theorem val_unif : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (-1 : ℤ) := by
  have h0 : (SymplecticTransfer.unif w).val ≠ 0 := (SymplecticTransfer.unif w).ne_zero
  have e : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (WithZero.log (Valued.v (SymplecticTransfer.unif w).val)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm
  have n1 := SymplecticTransfer.norm_of_val w e
  have n2 := SymplecticTransfer.norm_unif_zpow w (1 : ℤ)
  rw [zpow_one] at n2
  rw [n2] at n1
  have h1 : WithZero.log (Valued.v (SymplecticTransfer.unif w).val) = -1 :=
    (_root_.zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' n1).symm
  rw [e, h1]

theorem val_inv_pow (k : ℕ) : Valued.v (((SymplecticTransfer.unif w : Fv F w))⁻¹ ^ k) = WithZero.exp (k : ℤ) := by
  rw [map_pow, map_inv₀, val_unif, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul]; simp

abbrev InterleavedIwahori (w : Pl F) (n : ℕ) : Subgroup (GL (Fin (2 * n)) (Fv F w)) := TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (pos n)

theorem valuation_le_one_of_mem_interleavedIwahori {g : GL (Fin (2 * n)) (Fv F w)} (h : g ∈ InterleavedIwahori w n) (i j : Fin (2 * n)) : Valued.v (g.val i j) ≤ 1 :=
  ((TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 h).1 i j).1
theorem valuation_lt_one_of_mem_interleavedIwahori {g : GL (Fin (2 * n)) (Fv F w)} (h : g ∈ InterleavedIwahori w n) {i j : Fin (2 * n)} (e : pos n j < pos n i) :
    Valued.v (g.val i j) < 1 :=
  (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 h).2 i j e

theorem lt_one_le {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact WithZero.exp_le_exp.2 (by omega)

theorem valuation_le_exp_of_mem_interleavedIwahori {g : GL (Fin (2 * n)) (Fv F w)} (h : g ∈ InterleavedIwahori w n) (i j : Fin (2 * n)) :
    Valued.v (g.val i j) ≤ WithZero.exp (-(if pos n j < pos n i then 1 else 0 : ℤ)) := by
  split_ifs with e
  · exact lt_one_le (valuation_lt_one_of_mem_interleavedIwahori h e)
  · simpa using valuation_le_one_of_mem_interleavedIwahori h i j

theorem valuation_diag_eq_one_of_mem_interleavedIwahori {g : GL (Fin (2 * n)) (Fv F w)} (h : g ∈ InterleavedIwahori w n) (a : Fin (2 * n)) : Valued.v (g.val a a) = 1 := by
  have hi : g⁻¹ ∈ InterleavedIwahori w n := inv_mem h
  have h1 : ((g⁻¹).val * g.val) a a = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; simp
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
  have h2 : Valued.v (∑ k ∈ Finset.univ.erase a, (g⁻¹).val a k * g.val k a) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
    have hne : k ≠ a := (Finset.mem_erase.1 hk).1
    rw [map_mul]
    rcases lt_or_gt_of_ne (fun e => hne (pos_inj e) : pos n k ≠ pos n a) with e | e
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_le_one_of_mem_interleavedIwahori h _ _)) (valuation_lt_one_of_mem_interleavedIwahori hi e)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one_of_mem_interleavedIwahori hi _ _)) (valuation_lt_one_of_mem_interleavedIwahori h e)
  by_contra hne
  have h3 : Valued.v (g.val a a) < 1 := lt_of_le_of_ne (valuation_le_one_of_mem_interleavedIwahori h a a) hne
  have h4 : Valued.v ((g⁻¹).val a a * g.val a a) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one_of_mem_interleavedIwahori hi _ _)) h3
  have := Valuation.map_add_lt _ h4 h2
  rw [h1, map_one] at this
  exact lt_irrefl _ this

theorem single_mid {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R] (M N : Matrix ι ι R) (a b : ι)
    (t : R) (p q : ι) : (M * Matrix.single a b t * N) p q = M p a * t * N b q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk.symm]
    · simp
  · intro k _ hk
    have : (M * Matrix.single a b t) p k = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ => by simp [hk.symm]
    rw [this, zero_mul]
  · simp

def conjugatedElementaryCoefficient (D : ℕ) (L : GL (Fin (2 * n)) (Fv F w)) (α : Fin (2 * n)) : Fv F w :=
  ∑ a : Fin (2 * n), (SymplecticTransfer.unif w : Fv F w)⁻¹ ^ (D + if a.val + 1 = 2 * n then 1 else 0) *
    ((L⁻¹).val a α * L.val (nxt n α) (nxt n a))

theorem phi_X (D : ℕ) (L : GL (Fin (2 * n)) (Fv F w)) (α : Fin (2 * n)) (t : Fv F w) :
    phi w n D ((L⁻¹).val * Matrix.single α (nxt n α) t * L.val) = t * conjugatedElementaryCoefficient D L α := by
  unfold phi conjugatedElementaryCoefficient
  simp only [single_mid]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem val_C {L : GL (Fin (2 * n)) (Fv F w)} (hL : L ∈ InterleavedIwahori w n) (D : ℕ) (α : Fin (2 * n)) :
    Valued.v (conjugatedElementaryCoefficient D L α) = WithZero.exp (((D + if α.val + 1 = 2 * n then 1 else 0 : ℕ)) : ℤ) := by
  have hi : L⁻¹ ∈ InterleavedIwahori w n := inv_mem hL
  unfold conjugatedElementaryCoefficient
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
  have hα : Valued.v ((SymplecticTransfer.unif w : Fv F w)⁻¹ ^ (D + if α.val + 1 = 2 * n then 1 else 0) *
      ((L⁻¹).val α α * L.val (nxt n α) (nxt n α))) =
      WithZero.exp (((D + if α.val + 1 = 2 * n then 1 else 0 : ℕ)) : ℤ) := by
    rw [map_mul, map_mul, val_inv_pow, valuation_diag_eq_one_of_mem_interleavedIwahori hi, valuation_diag_eq_one_of_mem_interleavedIwahori hL, mul_one, mul_one]
  have hr : Valued.v (∑ a ∈ Finset.univ.erase α, (SymplecticTransfer.unif w : Fv F w)⁻¹ ^ (D + if a.val + 1 = 2 * n then 1 else 0) *
      ((L⁻¹).val a α * L.val (nxt n α) (nxt n a))) <
      WithZero.exp (((D + if α.val + 1 = 2 * n then 1 else 0 : ℕ)) : ℤ) := by
    refine Valuation.map_sum_lt _ WithZero.exp_ne_zero fun a ha => ?_
    have hne := (Finset.mem_erase.1 ha).1
    rw [map_mul, map_mul, val_inv_pow]
    calc _ ≤ WithZero.exp (((D + if a.val + 1 = 2 * n then 1 else 0 : ℕ)) : ℤ) *
          (WithZero.exp (-(if pos n α < pos n a then 1 else 0 : ℤ)) *
          WithZero.exp (-(if pos n (nxt n a) < pos n (nxt n α) then 1 else 0 : ℤ))) :=
          mul_le_mul' le_rfl (mul_le_mul' (valuation_le_exp_of_mem_interleavedIwahori hi a α) (valuation_le_exp_of_mem_interleavedIwahori hL _ _))
      _ < _ := by
          rw [← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_lt_exp]
          have := key_C a α hne
          push_cast at this ⊢
          omega
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [hα]; exact hr), hα]

theorem ex_t {L : GL (Fin (2 * n)) (Fv F w)} (hL : L ∈ InterleavedIwahori w n) (D : ℕ) (α : Fin (2 * n)) :
    ∃ t : Fv F w, Valued.v t = WithZero.exp (-(((D + if α.val + 1 = 2 * n then 1 else 0 : ℕ)) : ℤ)) ∧
      t * conjugatedElementaryCoefficient D L α = 1 := by
  have hC := val_C hL D α
  have h0 : conjugatedElementaryCoefficient D L α ≠ 0 := fun e => by
    rw [e, map_zero] at hC; exact WithZero.exp_ne_zero hC.symm
  exact ⟨(conjugatedElementaryCoefficient D L α)⁻¹, by rw [map_inv₀, hC, ← WithZero.exp_neg], inv_mul_cancel₀ h0⟩

theorem inP_conj_single {L : GL (Fin (2 * n)) (Fv F w)} (hL : L ∈ InterleavedIwahori w n) (D : ℕ) (α : Fin (2 * n)) {t : Fv F w}
    (ht : Valued.v t = WithZero.exp (-(((D + if α.val + 1 = 2 * n then 1 else 0 : ℕ)) : ℤ))) :
    InP w n (2 * (n : ℤ) * (D : ℤ) + 1) ((L⁻¹).val * Matrix.single α (nxt n α) t * L.val) := by
  have hi : L⁻¹ ∈ InterleavedIwahori w n := inv_mem hL
  intro a b m hm
  rw [single_mid, map_mul, map_mul, ht]
  calc _ ≤ WithZero.exp (-(if pos n α < pos n a then 1 else 0 : ℤ)) *
        WithZero.exp (-(((D + if α.val + 1 = 2 * n then 1 else 0 : ℕ)) : ℤ)) *
        WithZero.exp (-(if pos n b < pos n (nxt n α) then 1 else 0 : ℤ)) :=
        mul_le_mul' (mul_le_mul' (valuation_le_exp_of_mem_interleavedIwahori hi a α) le_rfl) (valuation_le_exp_of_mem_interleavedIwahori hL _ _)
    _ ≤ _ := by
        rw [← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp]
        have := key_P a b α m D (by linarith)
        push_cast at this ⊢
        omega

end AutomorphicCohomology.IwahoriRadicalMembership
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CuspidalTypeUnipotent
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.InterleavedPositionInequalities AutomorphicCohomology.IwahoriRadicalMembership

theorem mono_inv {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] {g : GL ι K} {π : Equiv.Perm ι}
    (h : ∀ i j, i ≠ π j → g.val i j = 0) {k a : ι} (hk : k ≠ π.symm a) : (g⁻¹).val k a = 0 := by
  set j := π.symm a with hj
  have ha : π j = a := by simp [hj]
  have hdet : g.val.det ≠ 0 := fun e => by
    have := congrArg det g.mul_inv
    rw [det_mul, e, zero_mul, det_one] at this; exact zero_ne_one this
  have hne : g.val a j ≠ 0 := fun e => hdet (det_eq_zero_of_column_eq_zero j fun i => by
    by_cases hi : i = a
    · rw [hi]; exact e
    · exact h i j (by rw [ha]; exact hi))
  have h1 : ((g⁻¹).val * g.val) k j = 0 := by
    rw [← Units.val_mul, inv_mul_cancel]; simp [Matrix.one_apply_ne hk]
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at h1
  · exact (mul_eq_zero.1 h1).resolve_right hne
  · intro i _ hi; rw [h i j (by rw [ha]; exact hi), mul_zero]
  · simp

def squareZeroUnipotent {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (Y : Matrix ι ι K) (h : Y * Y = 0) : GL ι K :=
  ⟨1 + Y, 1 - Y, by rw [show (1 + Y) * (1 - Y) = 1 - Y * Y by noncomm_ring, h, sub_zero],
    by rw [show (1 - Y) * (1 + Y) = 1 - Y * Y by noncomm_ring, h, sub_zero]⟩

theorem conj_single {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] {M : GL ι K} {π : Equiv.Perm ι}
    (hπ : ∀ i j, i ≠ π j → M.val i j = 0) (a b : ι) (t : K) :
    (M⁻¹).val * Matrix.single a b t * M.val =
      Matrix.single (π.symm a) (π.symm b) ((M⁻¹).val (π.symm a) a * t * M.val b (π.symm b)) := by
  ext p q
  rw [single_mid, Matrix.single_apply]
  by_cases hp : p = π.symm a
  · by_cases hq : q = π.symm b
    · subst hp hq; simp
    · rw [hπ b q (fun e => hq (by rw [e]; simp)), mul_zero, if_neg (fun e => hq e.2.symm)]
  · rw [mono_inv hπ hp, zero_mul, zero_mul, if_neg (fun e => hp e.1.symm)]

theorem cusp {F : Type} [Field F] [NumberField F] (w : Pl F) (n p k r₀ : ℕ) (hp : p.Prime)
    (hpw : ‖(p : Fv F w)‖ < 1) (hn : 0 < n) (ψ : Multiplicative (ZMod (p ^ k)) →* ℂˣ) (hψ : ψ ≠ 1)
    (z : GLv (Fin (2 * n)) w) (c : Fin (2 * n)) (hc : ∃ b, c < b) :
    ∃ u ∈ PrincipalUnitFiltration w n (rr w n p k r₀), z⁻¹ * u * z ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin (2 * n) => if a ≤ c then (1 : ℤ) else 0) (Fv F w) ∧
      ψ (Multiplicative.ofAdd (typeCharacterExponent w n p k (UniformizerDepth w p k r₀) u)) ≠ 1 := by
  have hs := AutomorphicCohomology.ResidueRetraction.isAdditiveRetraction_retraction w p k hp hpw
  obtain ⟨b, hb⟩ := hc
  obtain ⟨L, hL, U, hU, π, hπ⟩ := ArithmeticGroupCohomology.FintzenShinCharacter.elim (w := (Valued.v : Valuation (Fv F w) _)) (pos n) z
  have hL' : L ∈ InterleavedIwahori w n := hL
  obtain ⟨α, hα1, hα2⟩ := cyc (n := n) (fun a => π.symm a ≤ c) ⟨π c, by simp⟩ ⟨π b, by simpa using hb⟩
  have hα2' : c < π.symm (nxt n α) := not_le.1 hα2
  obtain ⟨t, ht, htC⟩ := ex_t hL' (UniformizerDepth w p k r₀) α
  have hYY : Matrix.single α (nxt n α) t * Matrix.single α (nxt n α) t = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (next_ne_self hn α) _
  set G0 := squareZeroUnipotent _ hYY with hG0
  set u := L⁻¹ * G0 * L with hu
  have huv : u.val - 1 = (L⁻¹).val * Matrix.single α (nxt n α) t * L.val := by
    rw [hu, Units.val_mul, Units.val_mul]
    show (L⁻¹).val * (1 + Matrix.single α (nxt n α) t) * L.val - 1 = _
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    abel
  refine ⟨u, Subgroup.subset_closure ?_, ?_, ?_⟩
  · show InP w n (rr w n p k r₀) (u.val - 1)
    rw [huv]
    exact inP_conj_single hL' (UniformizerDepth w p k r₀) α ht
  · set M := L * z * U with hM
    have hz : z = L⁻¹ * M * U⁻¹ := by rw [hM]; group
    set G := M⁻¹ * G0 * M with hG
    have hGv : G.val = 1 + Matrix.single (π.symm α) (π.symm (nxt n α))
        ((M⁻¹).val (π.symm α) α * t * M.val (nxt n α) (π.symm (nxt n α))) := by
      rw [← conj_single hπ, hG, Units.val_mul, Units.val_mul]
      show (M⁻¹).val * (1 + Matrix.single α (nxt n α) t) * M.val = _
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have e : z⁻¹ * u * z = U * G * U⁻¹ := by rw [hz, hu, hG]; group
    rw [e]
    exact UnitaryTraceFormula.IrreducibleMatrixFiniteField.rad_mem U G (fun i j h => hU.1 i j h) (fun i j h => hU.2 i j h) hα1 hα2' _ hGv
  · have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    show ψ (Multiplicative.ofAdd (sF w p k (phi w n (UniformizerDepth w p k r₀) (u.val - 1)))) ≠ 1
    rw [huv, phi_X, htC, hs.2.2]
    exact UnitaryTraceFormula.IrreducibleMatrixFiniteField.psi_one ψ hψ

end AutomorphicCohomology.CuspidalTypeUnipotent
end
end
section
namespace AutomorphicCohomology

theorem fsCusp_holds : CuspidalTypeStatements.FsCusp :=
  fun _ _ _ w n p k r₀ hp hpw hn ψ hψ z c hc => CuspidalTypeUnipotent.cusp w n p k r₀ hp hpw hn ψ hψ z c hc

end AutomorphicCohomology

end
