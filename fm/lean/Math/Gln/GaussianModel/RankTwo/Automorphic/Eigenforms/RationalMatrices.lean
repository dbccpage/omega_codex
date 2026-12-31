import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.FrickeSign
import Gln.GaussianModel.RankTwo.Lattices.IntegralMatrices

noncomputable section
namespace Automorphic.Forms
open NumberField RankTwoForms RankTwoForms.Lattices RankTwoForms.Statement nonZeroDivisors
open GaussianFoundations.Ideles hiding Adele
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open FractionalIdeal (count)
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_le_one_iff

def toMixed : Arch →+* mixedSpace Fld where
  toFun x := (fun w => (x w).re, fun w => x w)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := Prod.ext (funext fun w => by simp [x.im_eq_zero w.2]) rfl

theorem continuous_toMixed : Continuous toMixed := .prodMk (by fun_prop) (by fun_prop)

theorem toMixed_toArch (a) : toMixed (toArch a) = mixedEmbedding Fld a :=
  Prod.ext (funext fun w => rfl) rfl

open Classical in
theorem toMixed_surjective : Function.Surjective toMixed := fun x =>
  ⟨.of (fun v => if h : v.IsReal then x.1 ⟨v, h⟩ else x.2 ⟨v, InfinitePlace.not_isReal_iff_isComplex.1 h⟩) (by simp +contextual),
    Prod.ext (funext fun w => congrArg Complex.re (dite_eq_left w.2)) (funext fun w => dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.2 w.2))⟩

def infinite : G →* GL (Fin 2) (mixedSpace Fld) := Matrix.SpecialLinearGroup.toGL.comp (Matrix.SpecialLinearGroup.map (toMixed.comp (.fst _ _)))

theorem infinite_apply (g i j) : (infinite g).1 i j = toMixed (g i j).1 := rfl

def rootUnit : Leg →* (mixedSpace Fld)ˣ := MonoidHom.toHomUnits ⟨⟨fun s => toMixed s.root.1, by simp⟩, by simp [Leg.root_mul]⟩

theorem coe_rootUnit (s) : (rootUnit s).1 = toMixed s.root.1 := rfl

theorem continuous_rootUnit : Continuous rootUnit :=
  have c := continuous_toMixed.comp Leg.continuous_root.fst
  Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩

abbrev Plain (v : Place Fld) : Prop := ∀ i, datum.aux i ≠ v

variable {f : Eigenform Fld} {ε : Option (Fin datum.k) → Circle} {φ : GA Fld → ℂ} {v : Place Fld} {g h : G} {A B : GL (Fin 2) Fld} {u w : Circle}

theorem mu_mem_aux (i) : auxMu ∈ (datum.aux i).asIdeal := by
  rw [← Ideal.dvd_span_singleton, auxMu, datum.span_mu]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem Plain.exists_int (o : Plain v) (x : AuxInt) :
    ∃ a : FldInt, toModN a = (auxAdele x).2 ∧ ‖algebraMap Fld (v.adicCompletion Fld) x‖ = ‖algebraMap Fld (v.adicCompletion Fld) a‖ := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj auxMu x
  refine ⟨a, ?_, ?_⟩
  · have := congrArg (fun x => (auxAdele x).2) e
    simp only [map_mul, map_pow, auxAdele_int] at this
    exact this.symm.trans (by simp [toAdele])
  · rw [← show (x : Fld) * (auxMu : Fld) ^ n = a from congrArg Subtype.val e, map_mul, map_pow, norm_mul, norm_pow,
      (norm_product (μ := auxMu) datum.aux_injective datum.span_mu auxMu_ne_zero).2 v o, one_pow, mul_one]

variable (f ε) in
def Lifts (h : G) (A : GL (Fin 2) Fld) (u : Circle) : Prop := ∃ (s : Leg) (c : _ → ℤ) (B : Matrix (Fin 2) (Fin 2) AuxInt),
  (∀ i j, A.1 i j = B i j ∧ auxAdele (B i j) = s.root * h i j) ∧ (∀ i, Shift (c i) (loc (datum.aux i) A)) ∧
    f.ω (archIdele (rootUnit s)) * ∏ i, ε i ^ c i = u

namespace Lifts

theorem mul : Lifts f ε g A u → Lifts f ε h B w → Lifts f ε (g * h) (A * B) (u * w) := by
  rintro ⟨s, c, C, a, b, rfl⟩ ⟨t, d, D, x, y, rfl⟩
  refine ⟨s * t, c + d, C * D, fun i j => ⟨by simp [Matrix.mul_apply, a, x], ?_⟩, fun i => by rw [map_mul]; exact (b i).mul (y i), ?_⟩
  · simp [Matrix.mul_apply, a, x, Leg.root_mul]; ring
  · simp only [map_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]; exact mul_mul_mul_comm ..

theorem apply (l : Lifts f ε h A u) (O : AtkinLehnerOldform f datum.aux ε .univ φ) (d : f.level ∣ datum.N) (m : ∀ i j, (h i j).2 = ((1 : G) i j).2) {k : GA Fld}
    (a : map arch k = 1) (z : ∀ v, ¬Plain v ∨ v.asIdeal ∣ f.level → map (ev v) k = 1) (K : ∀ v, Plain v → (map (ev v) k)⁻¹ * loc v A ∈ localLevel v ⊤) (g) :
    φ (archGL (infinite (g * h))⁻¹) = u * φ (archGL (infinite g)⁻¹ * k) := by
  obtain ⟨s, c, B, e, b, rfl⟩ := l
  have : map (mixedEmbedding Fld) A = infinite h * diagonalGL (rootUnit s) (rootUnit s) := Units.ext <| Matrix.ext fun i j => by
    have := congrArg (fun x : RankTwoForms.Adele => toMixed x.1) (e i j).2
    simp only [auxAdele_fst, toMixed_toArch, ← (e i j).1] at this
    refine this.trans ?_
    fin_cases j <;> simp [Matrix.mul_apply, infinite_apply, coe_rootUnit, mul_comm]
  rw [Circle.coe_mul, mul_assoc, ← O.rational (A := A) a (fun i => by rw [z _ (.inl (· i rfl)), inv_one, one_mul]; exact b i) fun v o => ?_,
    ← O.central, ← archGL_diagonal, ← map_mul, this, map_mul infinite]
  · congr 2; group
  by_cases n : v.asIdeal ∣ f.level; swap
  · rw [localLevel_eq_top (absAt_eq_one n)]; exact K v o
  refine mem_localLevel_of (K v o) fun i j => ?_
  obtain ⟨x, p, q⟩ := Plain.exists_int o ((B - 1) i j)
  refine le_of_eq_of_le (.trans (congrArg _ ?_) q) (norm_le_absAt (Ideal.le_of_dvd d (Ideal.Quotient.eq_zero_iff_mem.1 (p.trans (?_ : _ = (0 : ModN))))))
  · rw [z v (.inr n), inv_one, one_mul, loc]; generalize algebraMap Fld (v.adicCompletion Fld) = t
    by_cases n : i = j <;> simp [n, e]
  · by_cases n : i = j <;> simp [n, e, m]

end Lifts

theorem norm_det_mapGL {R : Type} [CommRing R] [Algebra R Fld] (γ : Matrix.SpecialLinearGroup (Fin 2) R) : ‖(loc v (γ.mapGL Fld)).1.det‖ = 1 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.map_det]; simp

theorem lifts_ofSL {γ} (m : γ ∈ Γ₀) : Lifts f ε (ofSL γ) (Matrix.SpecialLinearGroup.mapGL Fld γ) 1 := by
  refine ⟨1, 0, γ.1.map (algebraMap _ _), fun i j => ⟨rfl, by simp⟩, fun i => ⟨fun a b => ?_, ?_⟩, by simp⟩
  · fin_cases a <;> fin_cases b <;> try (refine (norm_int_le _ _).trans ?_; simp; done)
    refine (GaussianFoundations.Ideles.norm_lt_one_iff.1 ((norm_int_lt_iff _ (γ 1 0)).2 (Ideal.mem_of_dvd _ m ?_))).trans (by simp)
    exact mu_mem_aux i
  · exact (norm_det_mapGL γ).trans (by simp)

def mirror : GL (Fin 2) Fld := .mkOfDetNeZero !![0, -1; (auxMu : Fld), 0] (by simp)

theorem mirror_mem (o : Plain v) : loc v mirror ∈ localLevel v ⊤ := by
  have := (norm_product (μ := auxMu) datum.aux_injective datum.span_mu auxMu_ne_zero).2 v o
  rw [loc]; generalize algebraMap Fld (v.adicCompletion Fld) = t at this
  apply mem_localLevel_of_det <;> simp [mirror, this, Matrix.det_fin_two]

theorem lifts_fricke (e : f.ω (archIdele (rootUnit .mu)) * ∏ i, ε i = 1) : Lifts f ε fricke mirror 1 := by
  refine ⟨.mu, 1, !![0, -1; algebraMap _ _ auxMu, 0], by simp [mirror], fun i => ?_, by simpa using e⟩
  have := (norm_product (μ := auxMu) datum.aux_injective datum.span_mu auxMu_ne_zero).1 i
  rw [loc]; generalize algebraMap Fld ((datum.aux i).adicCompletion Fld) = t at this
  simp [Shift, Lowers, mirror, this, Matrix.det_fin_two]

theorem exists_lifts (e : f.ω (archIdele (rootUnit .mu)) * ∏ i, ε i = 1) (m : h ∈ Γ) : ∃ A, Lifts f ε h A 1 ∧ ∀ v, Plain v → loc v A ∈ localLevel v ⊤ := by
  obtain ⟨γ, m, k⟩ := mem_Γ.1 m
  have l : Lifts f ε _ _ _ := lifts_ofSL m
  have a (v : Place Fld) : loc v (Matrix.SpecialLinearGroup.mapGL Fld γ) ∈ localLevel v ⊤ :=
    mem_localLevel_of_det (fun i j => norm_int_le v (γ i j)) (norm_det_mapGL γ)
  obtain rfl | rfl := k
  exacts [⟨_, l, fun v _ => a v⟩, ⟨_, mul_one (1 : Circle) ▸ l.mul (lifts_fricke e), fun v o => map_mul (loc v) .. ▸ mul_mem (a v) (mirror_mem o)⟩]

theorem count_auxPow (c : Cls) (i) : count Fld (datum.aux i) (auxPow c) = i.elim 0 c := by
  simpa [auxPow] using count_powers datum.aux_injective (Option.elim · 0 c) i

theorem auxPow_ne (c) : auxPow c ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 (datum.aux _).ne_bot)

open Classical in
theorem norm_gen (p : RayPrime) (v : Place Fld) :
    ‖algebraMap Fld (v.adicCompletion Fld) p.gen‖ = (pnorm v : ℝ) ^ (-((if p.ideal = v then 1 else 0) + count Fld v (auxPow p.cls))) := by
  rw [norm_int_eq_count fun z => p.leg.isUnit_root.ne_zero (by simpa [z] using p.leg.val_mul_inv), ← FractionalIdeal.count_maximal Fld,
    ← FractionalIdeal.count_mul _ _ (FractionalIdeal.coeIdeal_ne_zero.2 p.ideal.ne_bot) (auxPow_ne _), p.span_gen_eq]
  simp [auxPow, coe_prod_ideal, p.cls_apply, FractionalIdeal.coeIdeal_pow]

theorem plain (p : RayPrime) : Plain p.ideal := fun i e => p.mu_notMem (by rw [RayPrime.asIdeal, ← e]; exact mu_mem_aux i)

variable (f ε) in
def phase : AddChar LogLeg Circle where
  toFun x := f.ω (archIdele (rootUnit (.exp x))) * ∏ i, ε (some i) ^ x.2.2 i
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := by simp only [Leg.exp_add, map_mul, Prod.snd_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]; exact mul_mul_mul_comm ..

theorem continuous_phase : Continuous (phase f ε) :=
  have : Continuous (archIdele (K := Fld)) := .units_map _ (continuous_withArch continuous_id continuous_const)
  (f.ω.2.comp (this.comp continuous_rootUnit)).mul ((continuous_of_discreteTopology (f := fun c : Cls => ∏ i, ε (some i) ^ c i)).comp continuous_snd.snd)

theorem exists_lifts_diagonalGL_mul (p : RayPrime) {P : Fldˣ} (e : P.1 = p.gen) :
    ∃ A, Lifts f ε (hop p.leg) (diagonalGL P 1 * A) (phase f ε p.leg.log) ∧ ∀ v, Plain v → loc v A ∈ localLevel v ⊤ := by
  obtain ⟨A, a, d⟩ : ∃ A : GL (Fin 2) Fld, (∀ i j, A.1 i j = omegaMat p.cls i j) ∧ ∀ v, ‖(loc v A).1.det‖ = 1 :=
    ⟨Matrix.SpecialLinearGroup.mapGL Fld (omegaMat p.cls), fun _ _ => rfl, fun _ => norm_det_mapGL _⟩
  refine ⟨A, ⟨p.leg, (Option.elim · 0 p.cls), !![algebraMap _ _ p.gen, 0; 0, 1] * (omegaMat p.cls).1, ?_, fun i => ?_, by simp [phase]⟩,
    fun v o => mem_localLevel_of_det (fun i j => ?_) (d v)⟩
  · simp [Matrix.mul_apply, a, e, hop, sheetMatrix, coe_dil, ← mul_assoc, -Matrix.cons_mul]
  · have n := norm_gen p (datum.aux i)
    have l j k := a j k ▸ norm_le_count (v := datum.aux i) (omegaMat_mem p.cls j k)
    rw [← e, ite_eq_right (plain p i).symm, count_auxPow, zero_add] at n
    rw [map_mul, Shift, Units.val_mul, Matrix.det_mul, norm_mul, d, loc]
    generalize algebraMap Fld ((datum.aux i).adicCompletion Fld) = t at n l
    refine ⟨fun j k => ?_, by simp [n]⟩
    trans (pnorm (datum.aux i) : ℝ) ^ ![-i.elim 0 p.cls, 0] j * ‖t (A.1 j k)‖
    · fin_cases j <;> simp [Matrix.mul_apply, n, -Matrix.cons_mul]
    grw [l, ← zpow_add₀ (pnorm_pos _).ne']
    classical
    refine zpow_le_zpow_right₀ (one_lt_pnorm' _).le ?_
    fin_cases j <;> fin_cases k <;> cases i <;> simp [sheetEntryIdeal, count_auxPow, FractionalIdeal.count_mul, auxPow_ne, (datum.aux _).ne_bot,
      FractionalIdeal.count_maximal, datum.aux_injective.eq_iff] <;> omega
  · obtain ⟨x, -, e⟩ := o.exists_int (omegaMat p.cls i j)
    exact (a i j ▸ e).trans_le (norm_int_le v x)

end Automorphic.Forms
