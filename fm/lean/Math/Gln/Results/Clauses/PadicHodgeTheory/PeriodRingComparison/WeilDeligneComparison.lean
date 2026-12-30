import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.PeriodFrame
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.DeRham

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix Filter Topology NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Ring

namespace WeilDeligneComparison₃

open Same WordsLocal ReciprocityAllWeights.LocalGlobalCompatibility

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => AtEll.PeriodRing ℓ

omit [NumberField F] in
theorem mem_iff {g : PadicHodge.Γ ℓ} : g ∈ (CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e) ↔ ∀ x : F, g (e x) = e x :=
  forall_congr' fun x => show PadicHodge.res e g x = x ↔ _ by rw [← PadicHodge.res_spec, e.injective.eq_iff]

omit [NumberField F] in
variable (F e) in
theorem fixing_eq : (completion F e).fixingSubgroup = (CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e) :=
  le_antisymm (fun _ m => mem_iff.2 fun x => m ⟨e x, IntermediateField.subset_adjoin _ _ ⟨x, x.2, rfl⟩⟩)
    ((IntermediateField.le_iff_le _ _).1 (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨x, hx, rfl⟩ g; exact mem_iff.1 g.2 ⟨x, hx⟩)))

omit [NumberField F] in
theorem mem_fixing {g : PadicHodge.Γ ℓ} : g ∈ (completion F e).fixingSubgroup ↔ Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F := by
  rw [fixing_eq, ← res_eq]; rfl

theorem val_eq {g : PadicHodge.Γ ℓ} (m : g ∈ (completion F e).fixingSubgroup) : (localRep R e g).val = matrixOf R (Periods.restrict e g) := by
  rw [← res_eq]; exact localRep_val (by rw [res_eq]; exact mem_fixing.1 m)

theorem invariant_iff {d : Fin r → 𝔹} : (∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F → weilAction (fun g => matrixOf R (Periods.restrict e g)) 0 g d = d) ↔
    d ∈ GaussRingInvariants (completion F e) (localRep R e) := by
  rw [mem_DGauss]
  refine forall_congr' fun g => (imp_congr_left (mem_fixing (F := F) (e := e) (g := g)).symm).trans (imp_congr_right fun m => ?_)
  rw [val_eq m]
  exact weilAction_iff (M := fun g => matrixOf R (Periods.restrict e g))

variable (w : St_words ℓ)
include w

theorem isRep (cont : Continuous R) (e) : IsRep (completion F e) (localRep R e) := (w.rep ..).1 (fixing_eq F e ▸ isRepL cont e)

section

variable {K : PadicHodge.PadicCoeffField ℓ} {ρ ρ' : PadicHodge.Γ ℓ → GL (Fin r) (PadicAlgCl ℓ)}

theorem deR_congr (h : ∀ g ∈ K.fixingSubgroup, ρ' g = ρ g) (k : PadicHodge.DeR K.fixingSubgroup ρ) : PadicHodge.DeR K.fixingSubgroup ρ' := by
  obtain ⟨rep, W, hW⟩ := (w.adm r K ρ).2.2.1 k
  exact (w.adm r K ρ').2.2.2 ⟨⟨rep.finite, fun a ha b hb => by rw [h a ha, h b hb, h _ (mul_mem ha hb), rep.mul a ha b hb],
    rep.continuous.congr fun g m => congrArg Units.val (h g m)⟩, W, fun g m => by rw [h g m]; exact hW g m⟩

theorem to_mem {α} (hα : IsToFontaine (ℓ := ℓ) α) {d} (m : d ∈ GaussRingInvariants K ρ) : (fun a => α (d a)) ∈ FontaineDst K ρ :=
  mem_D.2 fun g k => (mem_DGauss.1 m g k).map α.toLinearMap fun x => w.inducedMapEq _ (PadicHodge.σS g) ▸ hα.act g x

theorem from_mem {β} (hβ : IsFromFontaine (ℓ := ℓ) β) {d} (m : d ∈ FontaineDst K ρ) : (fun a => β (d a)) ∈ GaussRingInvariants K ρ :=
  mem_DGauss.2 fun g k => (mem_D.1 m g k).map β.toLinearMap fun x => w.inducedMapEq _ (PadicHodge.σS g) ▸ hβ.act g x

end

theorem semistable_iff (A : Admissibility (completion F e) (localRep R e)) :
    ReciprocityAllWeights.LocalGlobalCompatibility.IsSemistable R e ↔ IsSemistable (completion F e) (localRep R e) := by
  obtain ⟨α, hα⟩ := exists_toFontaine ℓ
  obtain ⟨β, hβ⟩ := exists_fromFontaine ℓ
  rw [A.semistable.1]
  exact ⟨span_top α.toRingHom fun d m => to_mem w hα (invariant_iff.1 m), span_top β.toRingHom fun d m => invariant_iff.2 (from_mem w hβ m)⟩

theorem crystalline_iff (A : Admissibility (completion F e) (localRep R e)) :
    ReciprocityAllWeights.LocalGlobalCompatibility.IsCrystalline R e ↔ IsCrystalline (completion F e) (localRep R e) := by
  obtain ⟨α, hα⟩ := exists_toFontaine ℓ
  obtain ⟨β, hβ⟩ := exists_fromFontaine ℓ
  obtain ⟨π, back⟩ : ∃ π : PadicHodge.Bst ℓ →ₐ[ℤ_[ℓ]] PadicHodge.Bcris ℓ, ∀ x, π (crisToSt ℓ x) = x :=
    ⟨Polynomial.eval₂AlgHom (.id _ _) 0 fun _ => Commute.all _ _, fun _ => Polynomial.eval₂_C _ _⟩
  have back' (x) : PadicHodge.coeffTensorMap 𝕜 π (PadicHodge.coeffTensorMap 𝕜 (crisToSt ℓ) x) = x := by
    induction x with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rw [baseChangeMap_tmul_eq, baseChangeMap_tmul_eq, back]
  rw [A.crystalline.1]
  refine ⟨span_top ((PadicHodge.coeffTensorMap 𝕜 π).comp α).toRingHom fun d m => ?_, span_top (β.comp (PadicHodge.coeffTensorMap 𝕜 (crisToSt ℓ))).toRingHom fun d m => ?_⟩
  · obtain ⟨c, mem, eq⟩ := A.cris_eq.2.ge ⟨to_mem w hα (invariant_iff.1 m.2), funext fun a => (hα.der (d a)).trans <| by
      rw [show der ℓ (d a) = 0 from congrFun m.1 a, map_zero, smul_zero]; rfl⟩
    rw [onPeriods_apply] at eq
    exact (funext fun a => (back' (c a)).symm.trans (congrArg (PadicHodge.coeffTensorMap 𝕜 π) (congrFun eq a)) : c = _) ▸ mem
  · have both := A.cris_eq.2.le ⟨d, m, rfl⟩
    rw [onPeriods_apply] at both
    refine ⟨funext fun a => (hβ.der (PadicHodge.coeffTensorMap 𝕜 (crisToSt ℓ) (d a))).trans ?_, invariant_iff.2 (from_mem w hβ both.1)⟩
    rw [show PadicHodge.BstMonodromy.baseChange 𝕜 (PadicHodge.coeffTensorMap 𝕜 (crisToSt ℓ) (d a)) = 0 from congrFun both.2 a, map_zero, smul_zero]; rfl

theorem deRham_iff (cont : Continuous R) (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) :
    FontaineMazurTheory.IsDeRham (R.comp i.autCongr.symm.toMonoidHom) ↔ ∀ e, PadicHodge.DeR (completion F e).fixingSubgroup (localRep R e) := by
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  refine (deRhamAgrees F ℓ r _ (cont.comp (FontaineMazurTheory.Character.Euler.continuous_autCongr i.symm))).2.trans ⟨fun h e => ?_, fun h e H L k => ?_⟩
  · refine h (e.comp i.symm.toRingEquiv.toRingHom) _ _ ⟨fun g => ?_, fun g s k => localRep_eq (res_eq_local fun y => ?_)⟩
    · rw [fixing_eq, mem_iff]
      simp
    · simpa using k (i y)
  · obtain rfl : (completion F (e.comp i.toRingEquiv.toRingHom)).fixingSubgroup = H := Subgroup.ext fun g => by
      rw [fixing_eq, mem_iff, k.1]
      exact forall_congr' fun x => by rw [← i.commutes]; rfl
    refine deR_congr w (fun g m => ?_) (h _)
    obtain ⟨s, hs⟩ := (mem_localGroup (F := F) (e := e.comp i.toRingEquiv.toRingHom)).1 ((fixing_eq F _).le m)
    refine (k.2 g (i.autCongr s) fun x => ?_).trans ((congrArg R (i.autCongr.symm_apply_apply s)).trans (localRep_eq hs.symm).symm)
    have := PadicHodge.res_spec (e.comp i.toRingEquiv.toRingHom) g (i.symm x)
    rw [← hs] at this
    exact this.trans (congrArg (fun y => g (e y)) (i.apply_symm_apply x))

variable {j} (S : PeriodRingInvariantsAgree (ℓ := ℓ) j)
  (A : ∀ (n : ℕ) (K : PadicHodge.PadicCoeffField ℓ) (ρ : PadicHodge.Γ ℓ → GL (Fin n) (PadicAlgCl ℓ)), IsRep K ρ → Admissibility K ρ) (cont : Continuous R)
  {v : HeightOneSpectrum (𝓞 F)} {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} (hV : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V)
include S A cont hV

set_option maxHeartbeats 400000 in
theorem exists_hasMatrices {c : 𝕜} (ne : c ≠ 0) :
    ∃ e : CharactersWithLocalConditions.Qb →+* 𝕜, (∀ z : CharactersWithLocalConditions.Zb, z ∈ (WeilDeligneTheory.ptV F v).P ↔ ‖e z‖ < 1) ∧ ∃ Z Z', HasMatrices R V e c Z ∧ Z * Z' = 1 := by
  have := (WeilDeligneTheory.ptV F v).max
  obtain ⟨e, Y, periods⟩ := Above.exists_isPeriodsOf hV
  obtain ⟨I, f, Φ, G⟩ := exists_generates_top this periods.mem_iff
  have hY : HasMatrices R V e 1 Y := ⟨periods.smooth.mono fun _ h => h.2, (one_smul ..).trans periods.der_eq, periods.weil_eq⟩
  obtain ⟨frame⟩ := WordsLocal.nonempty_frame w S A G periods.free (isRep w cont e) (fun _ => val_eq) hY.1
  obtain ⟨ε, mem, val, B, inv⟩ := Descent.exists_right_inverse frame hY.1 periods.free
  obtain ⟨η, mem', val', scalar⟩ := exists_idempotent (ℓ := ℓ) (s := {g | act g ε = ε}) mem
  have const := fixed_le (s := {g | act g ε = ε}) mem mem'
  refine ⟨e, periods.mem_iff, exists_glue (constants ℓ) (fun _ _ => HasMatrices.add) (fun _ m _ => HasMatrices.smul periods.mem_iff m)
    (η := fun a => weil a 1 η) (fun a => (mem_constants.1 const).mono fun g k => ?_) (fun a => ?_)
    (fun J h => Descent.eq_top G const val' fun a => weil_one (ℓ := ℓ) a ▸ h a) fun a => ?_⟩
  · rw [act_weil, inv_one, one_mul, mul_one, k]
  · rw [← map_mul, scalar η mem', val', one_smul]
  obtain ⟨X, scale, comm⟩ := exists_scale V (mul_ne_zero ne (pow_ne_zero a (NeZero.ne (ℓ : 𝕜))))
  refine ⟨_, up X⁻¹.val * (η • B).map (weil a 1), hY.frob a scale comm, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (up X.val), ← up_mul, Units.mul_inv, up_one, Matrix.one_mul, ← map_mul_alg, Matrix.mul_smul, inv, smul_smul,
    mul_comm, scalar ε fun _ => id, val, one_smul, map_smul_alg, Matrix.map_one _ (map_zero _) (map_one _)]

set_option maxHeartbeats 400000 in
theorem isWeilDeligneAt_of_ind (along : PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P) : IsFontaineWeilDeligneAt R e V := by
  obtain ⟨α, hα⟩ := exists_toFontaine ℓ
  obtain ⟨e₀, along₀, Z, Z', h, inv⟩ := exists_hasMatrices w S A cont hV (neg_ne_zero.2 (NeZero.ne (ℓ : 𝕜)))
  refine IsFontaineWeilDeligneAt.move ?_ (WeilDeligneTheory.ptV F v).max along₀ along
  have rep := isRep w cont e₀
  have := rep.finite
  obtain ⟨L, le, fin, fixes⟩ := exists_field (completion F e₀) h.1
  have mul (X Y : Matrix (Fin r) (Fin r) 𝔹) : (X * Y).map α = X.map α * Y.map α := Matrix.map_mul (f := α.toRingHom)
  have scalars (X : Matrix (Fin r) (Fin r) 𝕜) : (up X).map α = X.map (algebraMap _ _) := Matrix.ext fun _ _ => α.commutes _
  have action (g) (mem : g ∈ (completion F e₀).fixingSubgroup) :
      (localRep R e₀ g).val.map (algebraMap _ _) * (Z.map α).map (PadicHodge.coeffTensorMap 𝕜 (PadicHodge.σS g)) =
        (up (matrixOf R (Periods.restrict e₀ g)) * Z.map (act g)).map α := by
    rw [val_eq mem, mul, scalars, ← w.inducedMapEq]
    exact congrArg _ (Matrix.ext fun _ _ => (hα.act ..).symm)
  have iterate (a : ℕ) (x) : (PadicHodge.coeffTensorMap 𝕜 PadicHodge.φS)^[a] (α x) = α ((frob ℓ ^ a) x) := by
    induction a generalizing x with
    | zero => rfl
    | succ a ih => rw [Function.iterate_succ_apply, pow_succ, AlgHom.mul_apply, ← ih, hα.frob, w.inducedMapEq]
  have iterate' (a : ℕ) (X : Matrix (Fin r) (Fin r) 𝔹) : (X.map α).map (PadicHodge.coeffTensorMap 𝕜 PadicHodge.φS)^[a] = (X.map ⇑(frob ℓ ^ a)).map α :=
    Matrix.ext fun _ _ => iterate ..
  obtain ⟨W, hW⟩ : ∃ W : GL (Fin r) (FontaineRing ℓ), W.val = Z.map α :=
    ⟨GeneralLinearGroup.map α.toRingHom ⟨Z, Z', inv, mul_eq_one_comm.1 inv⟩, rfl⟩
  refine (congrArg (PadicHodge.IsWeilDeligneRepOf · _ _ _) (fixing_eq F e₀)).mp ((w.wd r (completion F e₀) (localRep R e₀)
    (fun g => WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (PadicHodge.res e₀ g)) V.N).2 ?_)
  refine ⟨rep, L, W, le, fin, fun g m => ?_, ?_, fun g m a b deg => ?_⟩ <;> rw [hW]
  · rw [action g (IntermediateField.fixingSubgroup_antitone le m), fixes g m]
  · rw [← scalars, ← mul, ← h.2]
    exact Matrix.ext fun _ _ => (hα.der _).trans (map_smul α ..).symm
  · rw [action g m, iterate', iterate', h.deg along₀ (mem_fixing.1 m) ((w.deg g a b).2 deg), mul, scalars, ← res_eq]

end WeilDeligneComparison₃

open WeilDeligneComparison₃ ReciprocityAllWeights.LocalGlobalCompatibility in
theorem fontaineDefinitionsAgree_of_comparison (B : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Base ℓ) (T : PeriodRingsComparison) (Fn : Functors) : FontaineDefinitionsAgree := fun F _ ℓ _ r R cont => by
  have w := (B ℓ).words
  have rep := isRep w cont
  obtain ⟨-, _, _, j, _, _, -, -, -, S⟩ := T ℓ
  refine ⟨fun i => (deRham_iff w cont i).trans (forall_congr' fun e => (Fn ℓ r _ _ (rep e)).1.deRham.2.symm), fun e => ?_⟩
  obtain ⟨A, -, WD, fil, -⟩ := Fn ℓ r _ _ (rep e)
  refine ⟨fixing_eq F e, rep e, fun g s k => localRep_eq (res_eq_local k), crystalline_iff w A, semistable_iff w A, fun dR h => ?_,
    fun v along V => ?_⟩
  · obtain ⟨h', card, -, count, iff⟩ := (fil dR).weights 1
    rw [hasWeights_iff cont, localGroup, ← fixing_eq, iff]
    refine ⟨fun k => k.2 ▸ count, fun k => ?_⟩
    obtain rfl : h = h' := Multiset.ext.2 fun i => (k i).symm.trans (count i)
    exact ⟨card, rfl⟩
  · rw [WD.agrees, fixing_eq]
    exact ⟨fun hV => isWeilDeligneAt_of_ind w S (fun n K ρ k => (Fn ℓ n K ρ k).1) cont hV along,
      IsFontaineWeilDeligneAt.isFontaine (exists_fromFontaine ℓ).choose_spec along⟩

end MainClauses.ArithmeticGeometry.Ring
