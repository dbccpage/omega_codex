import Gln.GaussianModel.SteinbergForms.Legs.Congruences.SectionRatios
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.HomomorphismDivision

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Torus
open scoped Pointwise

variable {V W ι : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] {A : Torus V ι} {B : Torus W ι} {Λ : Submodule ℤ V}
  {Λ' : Submodule ℤ W} {P : QPlace} {H H' : Matrix ι ι ℂ}

theorem translate_add [Λ.IsLattice ℚ] (h : A.Ample Λ H) {b c} (mb : b ∈ Λ) (mc : c ∈ Λ) (F) : A.translate H b (A.translate H c F) = A.translate H (b + c) F := funext fun a => by
  obtain ⟨k, e⟩ := h.even c mc b mb
  rw [Torus.translate_apply, Torus.translate_apply, Torus.translate_apply, smul_smul, add_assoc]
  refine congrArg (· • _) (toC.injective ?_)
  rw [map_mul, toComplex_phase (h.rational.rat ..), toComplex_phase (h.rational.rat ..), toComplex_phase (h.rational.rat ..), ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int,
    show A.form H c (a + b) = A.form H c a + A.form H c b by simp [form, herm], show A.form H (b + c) a = A.form H b a + A.form H c a by simp [form, herm, Matrix.mulVec_add], e]
  exact ⟨k, by push_cast; ring⟩

theorem cls_scalar (q : ℚ) : (Hom.scalar A q).cls H = (q : ℂ) ^ 2 • H := by
  classical simp [Hom.cls, Matrix.smul_one_eq_diagonal, Pi.star_def, ← Matrix.smul_eq_diagonal_mul, ← Matrix.smul_eq_mul_diagonal, smul_smul, sq]

theorem log_double (X : Abelian.Model A Λ P) (F a) : ((X.law.mul 2).map P.ring.subtype).pull (X.log.pull (F (2 • a))) = X.log.pull ((Hom.scalar A 2).pull F a) := by
  classical
  rw [Hom.pull_apply, ← Germ.comp_pull, ← Germ.comp_pull]
  refine congrArg₂ (Germ.pull · <| F ·) (Germ.ext fun i => ?_) (by simp [two_smul])
  rw [Law.mul, two_zsmul, Law.Pt.germ_add, Law.sum, Germ.map_comp, Germ.comp_apply, Germ.comp_pull, X.log_add]
  simp [← Germ.comp_pull, Germ.ofMatrix_apply, Matrix.one_apply, two_smul, add_smul, Finset.sum_add_distrib, apply_ite X.log.pull]

variable [A.Algebraic] [Λ.IsLattice ℚ]

local notation "Two" => AddMonoidHom.ker (nsmulAddMonoidHom (α := tame Λ (QPlace.p P)) 2)

theorem exists_trace [Fintype Two] (X : Abelian.Model A Λ P) (odd : Nat.Coprime 2 P.p) (h : A.Ample Λ H) : ∃ u : tame Λ P.p → MvPowerSeries ι P.ring, (∀ a, IsUnit (u a)) ∧
    ∀ f ∈ X.Θ (4 • H), ∃ g ∈ X.Θ H, ∀ a, (X.law.mul 2).pull (g (2 • a)) = ∑ b : Two, u (a + b) * f (a + b) := by
  let L : Submodule ℤ V := Λ.comap (2 • LinearMap.id)
  have le : Λ ≤ L := fun a m => nsmul_mem m 2
  have : L.IsLattice ℚ := .of_le_of_isLattice_of_fg _ le (Submodule.fg_of_fg_map_injective (2 • LinearMap.id : V →ₗ[ℤ] V) (fun a b e => by rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply] at e; linear_combination (norm := module) (2⁻¹ : ℚ) • e)
    (.of_le (Submodule.IsLattice.fg (A := ℚ)) (Submodule.map_comap_le _ Λ)))
  have h4 := h.nsmul (k := 4) (by simp)
  have c4 : (Hom.scalar A 2).cls H = 4 • H := by rw [cls_scalar]; push_cast; module
  have two (a) : (Hom.scalar A 2).map a = 2 • a := by simp [two_smul]
  have hL : A.Ample L (4 • H) := ⟨h4.posDef, fun a x b y => by rw [← c4, Hom.form_cls, two, two]; exact h.divisible _ x _ y⟩
  have inj : Function.Injective (map (σ := ι) P.ring.subtype) := fun _ _ e => ext fun d => Subtype.ext congr(coeff d $e)
  let τ (a : V) := ((X.law.mul 2).map P.ring.subtype).pull (X.triv H (2 • a))
  have rel {H f F} (r : X.Rel H f F) {a} {t : tame Λ P.p} (e : Λ.mkQ a = t) : (f t).map P.ring.subtype = X.triv H a * X.log.pull (F a) := by
    obtain ⟨_, t⟩ := t; subst e; exact r a t
  have dbl {f F} (r : X.Rel H f F) {a} {t : tame Λ P.p} (e : Λ.mkQ a = t) :
      ((X.law.mul 2).pull (f (2 • t))).map P.ring.subtype = τ a * X.log.pull ((Hom.scalar A 2).pull F a) := by
    rw [Germ.map_pull, rel r (a := 2 • a) (t := 2 • t) (congrArg (2 • ·) e), map_mul, log_double]
  have U (t : tame Λ P.p) : ∃ u : MvPowerSeries ι P.ring, IsUnit u ∧ ∀ a b (s : tame Λ P.p), Λ.mkQ a = s → b ∈ L → Λ.mkQ (a + b) = t →
      u.map P.ring.subtype * X.triv (4 • H) (a + b) = phase (A.form (4 • H) b a) • τ a := by
    obtain ⟨f, m, un⟩ := X.exists_unit h {2 • t}
    replace un := (un _ (Finset.mem_singleton_self _)).map (X.law.mul 2).pull
    obtain ⟨F, m, r⟩ := X.exists_generic h f m
    have D : (Hom.scalar A 2).pull F ∈ A.Θ L (4 • H) := c4 ▸ Hom.pull_mem_Θ _ (fun a m => two a ▸ m) m
    have K {a} {t : tame Λ P.p} (e : Λ.mkQ a = t) : ∃ u : P.ringˣ, constantCoeff ((Hom.scalar A 2).pull F a) = (u * constantCoeff (f (2 • t)) : P.ring) := by
      obtain ⟨u, k⟩ := X.triv_unit H (2 • a)
      have : (constantCoeff (f (2 • t))).1 = u.1 * constantCoeff ((Hom.scalar A 2).pull F a) := by simpa [τ, k] using congr(constantCoeff $(dbl r e))
      exact ⟨u⁻¹, by rw [Subring.coe_mul, this, ← mul_assoc, ← Subring.coe_mul]; simp⟩
    obtain ⟨d, -, rd⟩ := X.exists_rel h4 (Θ_mono le D) fun a t => let ⟨_, e⟩ := K (t := ⟨_, t⟩) rfl; e ▸ Subtype.prop _
    have ud : IsUnit (d t) := by
      obtain ⟨a, e⟩ := Λ.mkQ_surjective t
      obtain ⟨u, k⟩ := K e
      obtain ⟨w, l⟩ := X.triv_unit (4 • H) a
      rw [isUnit_iff_constantCoeff, show constantCoeff (d t) = w * (u * constantCoeff (f (2 • t))) from Subtype.ext (by
        simpa only [map_mul, Germ.constantCoeff_pull, k, l] using! congr(constantCoeff $(rel rd e)))]
      simpa using un.map constantCoeff
    obtain ⟨u, e⟩ := ud.dvd (a := (X.law.mul 2).pull (f (2 • t)))
    refine ⟨u, isUnit_of_mul_isUnit_right (e ▸ un), fun a b s ea mb eb => (isUnit_of_mul_isUnit_right (rel rd eb ▸ ud.map (map P.ring.subtype))).mul_right_cancel ?_⟩
    rw [show 2 • t = 2 • s from Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, ← ea, ← eb, map_add, nsmul_add, add_eq_left]; exact (Submodule.Quotient.mk_eq_zero _).2 mb)] at e
    have := dbl r ea
    rw [e, map_mul, rel rd eb, ← congrFun (translate_eq hL.rational D mb) a, Torus.translate_apply, map_smul] at this
    simp only [smul_eq_C_mul] at this ⊢
    linear_combination this
  choose u un eu using U
  refine ⟨u, un, fun f m => ?_⟩
  obtain ⟨F, m, r⟩ := X.exists_generic h4 f m
  choose β eβ using fun b : Two => Λ.mkQ_surjective b.1.1
  have mβ (b) : β b ∈ L := (Submodule.Quotient.mk_eq_zero Λ (x := 2 • β b)).1 ((congrArg (2 • ·) (eβ b)).trans (congrArg Subtype.val b.2))
  obtain ⟨S, eS⟩ : ∃ S, S = ∑ b, A.translate (4 • H) (β b) F := ⟨_, rfl⟩
  have mS : S ∈ A.Θ L (4 • H) := eS ▸ mem_Θ_of_translate hL.rational (sum_mem fun b _ => translate_mem_Θ hL.rational m fun a k =>
      let ⟨k, e⟩ := hL.even _ (mβ b) a (le k); ⟨2 * k, by simpa using e⟩) fun c k => by
    have z : 2 • Λ.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero _).2 k
    rw [map_sum]
    refine Fintype.sum_equiv (.addLeft (⟨⟨Λ.mkQ c, 2, odd, z⟩, Subtype.ext z⟩ : Two)) _ _ fun b => ?_
    generalize e : Equiv.addLeft _ b = b'
    have d : c + β b - β b' ∈ Λ := (Submodule.Quotient.eq _).1 (show Λ.mkQ _ = Λ.mkQ _ by rw [map_add, eβ, eβ, ← e]; rfl)
    rw [translate_add hL k (mβ b), ← add_sub_cancel (β b') (c + β b), ← translate_add hL (mβ _) (le d), translate_eq hL.rational m d]
  have back : (Hom.scalar A 2).pull ((Hom.scalar A 2⁻¹).pull S) = S := funext fun a => by
    classical
    rw [Hom.pull_apply, Hom.pull_apply, ← Germ.comp_pull, Germ.ofMatrix_comp]; simp
  have key {a} {t : tame Λ P.p} (e : Λ.mkQ a = t) : (∑ b : Two, u (t + b) * f (t + b)).map P.ring.subtype = τ a * X.log.pull (S a) := by
    simp only [eS, Finset.sum_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have k : Λ.mkQ (a + β b) = (t + b : tame Λ P.p) := congr($e + $(eβ b))
    rw [map_mul, rel r k, ← mul_assoc, eu _ a _ t e (mβ b) k, Torus.translate_apply, map_smul, smul_mul_assoc, mul_smul_comm]
  obtain ⟨g, mg, rg⟩ := X.exists_rel h (F := (Hom.scalar A 2⁻¹).pull S) (by
      convert (Hom.scalar A 2⁻¹).pull_mem_Θ (Λ := Λ) (fun a m => show 2 • (2⁻¹ : ℚ) • a ∈ Λ by convert m; module) mS
      rw [cls_scalar]; push_cast; module) fun a ⟨k, c, z⟩ => by
    obtain ⟨a, rfl⟩ : ∃ b, 2 • b = a := ⟨(2⁻¹ : ℚ) • a, by module⟩
    obtain ⟨w, l⟩ := X.triv_unit H (2 • a)
    have := congr(w⁻¹.1.1 * constantCoeff $(key (t := ⟨Λ.mkQ a, 2 * k, odd.mul_left c, (mul_nsmul ..).trans z⟩) rfl))
    rw [← back, map_mul, Hom.pull_apply, two] at this
    simp only [τ, Germ.constantCoeff_pull, l, ← mul_assoc, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one, one_mul] at this
    exact this ▸ mul_mem (Subtype.prop _) (Subtype.prop _)
  refine ⟨g, mg, fun t => inj ?_⟩
  obtain ⟨a, e⟩ := Λ.mkQ_surjective t
  rw [key e, dbl rg e, back]

theorem mem_mapSys_res {T : Type} {S : Submodule P.ring (T → MvPowerSeries ι P.ring)} {f} (h : f ∈ mapSys P.res S) : ∃ g ∈ S, mapJets P.res g = f := by
  induction h using Submodule.span_induction with
  | mem _ m => exact m
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add _ _ _ _ a b => obtain ⟨⟨_, c, rfl⟩, _, d, rfl⟩ := And.intro a b; exact ⟨_, add_mem c d, map_add ..⟩
  | smul r _ _ a =>
    obtain ⟨_, a, rfl⟩ := a
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    exact ⟨_, S.smul_mem r a, mapJets_smul ..⟩

theorem below_of_double (X : Abelian.Model A Λ P) (odd : Nat.Coprime 2 P.p) (h : A.Ample Λ H) {S} (o : Below 1 S) {l k : ℕ} (l0 : 0 < l)
    (b : Below (pullSys (2 • ·) (X.fibre.law.mul 2) S) (X.fibre.Θ (l • H))) (le : l + 2 ^ Module.finrank ℚ V ≤ 4 * k) : Below S (X.fibre.Θ (k • H)) := by
  classical
  have card : Nat.card Two = _ := Tame.card_ker odd
  have : Finite Two := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  have := Fintype.ofFinite Two
  have pos := (Module.finrank ℚ V).two_pow_pos
  obtain ⟨u, un, tr⟩ := exists_trace X odd (h.nsmul (k := k) (by omega))
  refine .of_forall fun a => ?_
  obtain ⟨a, rfl⟩ := Tame.divisible two_pos a
  obtain ⟨m, um, hm⟩ := b {a}
  obtain ⟨z, ez⟩ := exists_pole (α := Two) X.fibre h ⟨(a + ·), fun _ _ e => by simpa using e⟩
  obtain ⟨_, -, -, v, -⟩ := X.exists_basis h
  obtain ⟨w, mw, ew⟩ := (z.tower v).exists_values (Pi.single 0 1)
  obtain ⟨w, mw', rfl⟩ := (z.tower v).up mw (b := 4 * k - l) (by rw [Fintype.card_eq_nat_card]; omega)
  have T (f : S) : ∃ g ∈ X.fibre.Θ (k • H), ∀ a, (X.fibre.law.mul 2).pull (g (2 • a)) =
      (∑ b : Two, (u (a + b)).map P.res * m (a + b) * w (a + b)) * (X.fibre.law.mul 2).pull (f.1 (2 • a)) := by
    have := X.fibre.mul_mem (h.nsmul l0) (h.nsmul (k := 4 * k - l) (by omega)) (hm _ ⟨f, f.2, rfl⟩) (g := w) (by rwa [← grade_eq (by omega)])
    rw [← add_smul, Nat.add_sub_of_le (by omega), mul_smul] at this
    obtain ⟨F, mF, eF⟩ := mem_mapSys_res this
    obtain ⟨g, mg, e⟩ := tr F mF
    refine ⟨_, mem_mapSys _ mg, fun a => ?_⟩
    have := congr(map P.res $(e a))
    rw [Germ.map_pull, ← Law.map_mul, map_sum] at this
    rw [Finset.sum_mul]
    refine this.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_mul, ← mapJets_apply _ F, eF]
    simp only [Pi.mul_apply, AlgHom.toLinearMap_apply, pullJets_apply, nsmul_add, show 2 • b.1 = 0 from b.2, add_zero]; ring
  choose g mg e using T
  obtain ⟨r, hr⟩ := o.exists_ratio (c := g) fun f f' => funext fun a => by
    obtain ⟨a, rfl⟩ := Tame.divisible two_pos a
    refine Function.LeftInverse.injective (g := (X.fibre.law.mul 2).inv.pull) (f := (X.fibre.law.mul 2).pull)
      (fun f => by rw [← Germ.comp_pull, Germ.comp_inv (z := X.fibre.law.mul 2) (X.fibre.law.isUnit_mul_nat odd), Germ.id_pull]) ?_
    simp only [Pi.mul_apply, map_mul, e]; ring
  obtain ⟨f, mf, uf⟩ := Below.one_iff.1 o {2 • a}
  refine ⟨r, ?_, fun f m => hr ⟨f, m⟩ ▸ mg _⟩
  have W (b : Two) : constantCoeff (w (a + b)) = 0 ↔ b ≠ 0 := by
    simpa [Pole.ratio_apply, show z.site b = a + b from ez ▸ rfl, ((z.isUnit b).map constantCoeff).ne_zero, Pi.single_apply] using congr($(ew b) = 0)
  have := congr(constantCoeff $(e ⟨f, mf⟩ a))
  rw [map_mul, map_sum, Fintype.sum_eq_single 0 fun b n => by simp [(W b).2 n]] at this
  refine isUnit_iff_constantCoeff.2 (Ne.isUnit fun k => ?_)
  simp only [Germ.constantCoeff_pull, hr, Pi.mul_apply, map_mul, k, zero_mul] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (((un _).map (map P.res)).map constantCoeff).ne_zero ((um _ (by simp)).map constantCoeff).ne_zero) fun k => (W 0).1 k rfl)
    ((uf _ (by simp)).map constantCoeff).ne_zero this.symm

theorem below_of_states {X : Abelian.Model A Λ P} {Y : Scheme B Λ' P.p P.Res} (φ : X.fibre.Hom Y) (odd : Nat.Coprime 2 P.p) (h : A.Ample Λ H) (h' : B.Ample Λ' H')
    {l : ℕ} (l0 : 0 < l) (s : ∀ d : X.fibre.State, d (φ.sys H') ≤ d (X.fibre.Θ (l • H))) : Below (φ.sys H') (X.fibre.Θ ((l + 2 + 2 ^ Module.finrank ℚ V) • H)) := by
  have mono {V} [AddCommGroup V] [Module ℚ V] {A : Torus V ι} {Λ H} (X : Scheme A Λ P.p P.Res) (h : A.Ample Λ H) {a b : ℕ} (p : 0 < a) (l : a ≤ b) :
      Below (X.Θ (a • H)) (X.Θ (b • H)) := by
    obtain ⟨_ | c, rfl⟩ := exists_add_of_le l
    exacts [.refl _, X.below_of_sub (h.nsmul p) (by rw [add_smul, add_sub_cancel_left]; exact h.nsmul c.succ_pos)]
  obtain ⟨m, b⟩ : ∃ m : ℕ, Below (φ.sys (4 ^ m • H')) (X.fibre.Θ ((4 ^ m * (l + 2) + 2 ^ Module.finrank ℚ V) • H)) := by
    obtain ⟨k, k0, b⟩ := φ.exists_below (h.nsmul l0) h' s X.fibre.regular_one l0
    rw [one_mul, smul_smul, mul_right_comm] at b
    have K0 := Nat.mul_pos k0 l0
    generalize k * l = K at b K0
    obtain ⟨c, c0, gen⟩ := Y.exists_le_pow (h'.nsmul K0)
    obtain ⟨e, e0, be⟩ := ((Filter.eventually_gt_atTop 0).and ((φ.regular_sys ((h'.nsmul K0).nsmul c0)).eventually h)).exists
    obtain ⟨m, big⟩ := pow_unbounded_of_one_lt (e + K * (l + 1)) (show 1 < 4 by simp)
    obtain ⟨n, lo, hi⟩ : ∃ n, K * n ≤ 4 ^ m ∧ 4 ^ m < K * (n + 1) := ⟨_, Nat.mul_div_le .., Nat.lt_mul_div_succ _ K0⟩
    have a := h.nsmul (Nat.mul_pos K0 l.succ_pos)
    refine ⟨m, (((mono Y h' (by positivity) (b := (c + (n + 1)) * K) (by nlinarith)).trans (.of_le (mul_smul _ K H' ▸ gen (n + 1)))).pull _ _).trans ?_⟩
    rw [pullSys_mul, pullSys_pow]
    refine ((be.mul ((b.pow _).trans (.of_le (X.fibre.pow_le a n.succ_pos)))).trans (.of_le (X.fibre.mul_le (h.nsmul e0) (a.nsmul n.succ_pos)))).trans ?_
    rw [smul_smul, ← add_smul]
    exact mono _ h (by omega) (le_add_right (by simp only [Nat.succ_eq_add_one]; nlinarith))
  induction m with
  | zero => simpa using b
  | succ m ih =>
    obtain ⟨u, i, le, -⟩ := Y.pull_mul (h'.nsmul (k := 4 ^ m) (by positivity)) 2 two_pos
    refine ih (below_of_double X odd h (φ.regular_sys (h'.nsmul (by positivity))).1 (by positivity) (.trans ?_ b) (by rw [pow_succ]; nlinarith [(Module.finrank ℚ V).two_pow_pos]))
    have := (Below.of_smul_le i le).pull φ.addr φ.germ
    rw [pullSys_pullSys] at this ⊢
    convert this using 2
    · exact funext fun _ => map_nsmul ..
    · rw [Law.mul_comp]; simpa [Law.mul, Law.IsHom.pt] using congrArg Law.Pt.germ (map_zsmul φ.isHom.pt 2 ⟨.id⟩)
    · rw [smul_smul, pow_succ']; rfl

end SteinbergForms.Legs.Congr
