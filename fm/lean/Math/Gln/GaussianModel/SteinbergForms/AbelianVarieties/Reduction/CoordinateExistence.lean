import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Trivialisations

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open MvPowerSeries Module Torus Filter
open scoped Classical

variable {P : QPlace} {V ι σ : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H H' : Matrix ι ι ℂ} {Λ : Submodule ℤ V}

section
variable {u v : MvPowerSeries σ Qbar}

theorem over_iff : OverNumberField u ↔ ∀ᶠ s : Finset Qbar in atTop, u ∈ series σ (Subfield.closure (s : Set Qbar)).toSubring :=
  ⟨fun ⟨s, h⟩ => eventually_atTop.2 ⟨s, fun _ l => mem_series.2 fun d => Subfield.closure_mono l (h d)⟩, fun h => h.exists.imp fun _ => mem_series.1⟩

variable (σ) in
def numberSeries : Subalgebra Qbar (MvPowerSeries σ Qbar) where
  carrier := {u | OverNumberField u}
  mul_mem' a b := over_iff.2 (((over_iff.1 a).and (over_iff.1 b)).mono fun _ h => mul_mem h.1 h.2)
  add_mem' a b := over_iff.2 (((over_iff.1 a).and (over_iff.1 b)).mono fun _ h => add_mem h.1 h.2)
  algebraMap_mem' c := ⟨{c}, fun d => by rw [MvPowerSeries.algebraMap_apply, coeff_C]; split_ifs; exacts [Subfield.subset_closure (by simp), zero_mem _]⟩

theorem over_of_mul (a : u * v ∈ numberSeries σ) (b : v ∈ numberSeries σ) (n : constantCoeff v ≠ 0) : u ∈ numberSeries σ :=
  over_iff.2 (((over_iff.1 a).and (over_iff.1 b)).mono fun _ h => mem_series_of_mul h.1 h.2 n (Subfield.inv_mem _ (mem_series.1 h.2 0)))

omit [Fintype ι] in
theorem exists_germ {R : Subring Qbar} {x : Germ σ ι Qbar} (h : ∀ i, x i ∈ series σ R) : ∃ y : Germ σ ι R, y.map R.subtype = x := by
  choose y e using h
  exact ⟨⟨y, fun i => Subtype.ext (congr(constantCoeff $(e i)).trans (x.const i))⟩, Germ.ext e⟩

theorem over_pull {x : Germ σ ι Qbar} (h : ∀ i, x i ∈ numberSeries σ) {u} (a : u ∈ numberSeries ι) : x.pull u ∈ numberSeries σ := over_iff.2 <| by
  filter_upwards [over_iff.1 a, eventually_all.2 fun i => over_iff.1 (h i)]
  rintro s ⟨u, rfl⟩ h
  obtain ⟨y, rfl⟩ := exists_germ h
  exact ⟨_, y.map_pull _ u⟩

theorem over_inv {x : Germ ι ι Qbar} (h : ∀ i, x i ∈ numberSeries ι) (u : IsUnit (jacobian x)) (i) : x.inv i ∈ numberSeries ι := over_iff.2 <| by
  filter_upwards [eventually_all.2 fun i => over_iff.1 (h i)] with s h
  obtain ⟨y, rfl⟩ := exists_germ h
  refine ⟨y.inv i, congr($(Germ.map_inv (z := y) ?_ (Subring.subtype _)) i)⟩
  rw [Matrix.isUnit_iff_isUnit_det] at u ⊢
  rw [Germ.jacobian_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at u
  exact .of_mul_eq_one ⟨_, Subfield.inv_mem _ (jacobian y).det.2⟩ (Subtype.ext (mul_inv_cancel₀ u.ne_zero))

theorem over_of_comp {x : Germ ι ι Qbar} (h : ∀ i, x i ∈ numberSeries ι) (u : IsUnit (jacobian x)) {y : Germ σ ι Qbar} (a : ∀ i, x.comp y i ∈ numberSeries σ) (i) : y i ∈ numberSeries σ := by
  rw [← y.id_comp, ← Germ.inv_comp u, Germ.comp_assoc]; exact over_pull a (over_inv h u i)

end

variable [A.Algebraic] [Λ.IsLattice ℚ] {q : ℕ}

theorem Fixed.exists_log (h : Fixed P A Λ) (G : Good A q P.cx) (ne : q ≠ P.p) : ∃ log : Germ ι ι Qbar, IsUnit (jacobian log) ∧ (∀ i, log i ∈ numberSeries ι) ∧
    Coord A Λ P.cx (log.map toC) ∧ ∀ σ, P.Inertia σ → ∀ H, A.Ample Λ H → ∀ F ∈ rat P A H Λ, ∀ a, Λ.mkQ a ∈ tame Λ P.p → (log.pull (F a)).map σ = log.pull (F a) := by
  obtain ⟨H, am, pow⟩ : ∃ H, A.Ample Λ H ∧ ∀ n > 0, integralSections A (n • H) Λ P.cx ≤ integralSections A H Λ P.cx ^ n :=
    let ⟨H, am⟩ := A.exists_ample Λ; let ⟨c, p, h⟩ := G.exists_pow am; ⟨_, am.nsmul p, h c le_rfl⟩
  obtain ⟨E⟩ := h.unram.frame am
  obtain ⟨S, mS, unit⟩ := h.unram.exists_unit am {0} (by simp)
  obtain ⟨s, ms, js⟩ := exists_hasJet mS.1
  replace ms := mem_integralSections_of_jet_mem_rat am ms js mS
  obtain ⟨a, m, one, J, log, coord, eq⟩ := G.exists_coord am ((Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    mem_integralSections_of_jet_mem_rat am (E.f i).2 (E.jet i) (E.mem i))).antisymm E.integralSections_le_span) pow ms (((G.nrm_le_one (.of am ms.1)).2 ms.2).antisymm
      (le_trans (by rw [js.val_eq, P.complexValuation_toC_eq_one_iff.2 (unit 0 (by simp))]) (G.le_nrm (.of am ms.1) 0)))
  have s0 : constantCoeff (S a) ≠ 0 := fun z => by simp [js.val_eq, z] at one
  have inv {K : Type} [Field K] (φ : MvPowerSeries ι Qbar →+* MvPowerSeries ι K) : φ (S a)⁻¹ = (φ (S a))⁻¹ :=
    have e : φ (S a)⁻¹ * φ (S a) = 1 := by rw [← map_mul, MvPowerSeries.inv_mul_cancel _ s0, map_one]
    (MvPowerSeries.eq_inv_iff_mul_eq_one ((IsUnit.of_mul_eq_one_right _ e).map constantCoeff).ne_zero).2 e
  let t : Germ ι ι Qbar := ⟨fun i => (E.F (J i)).1 a * (S a)⁻¹ - C (constantCoeff ((E.F (J i)).1 a) / constantCoeff (S a)), by simp [div_eq_mul_inv]⟩
  have comp : (t.map toC).comp log = .id := Germ.ext fun i => by
    have := eq i
    rw [← (E.jet _).isJet, ← js.isJet, js.val_eq, (E.jet _).val_eq, ← inv, ← map_mul] at this
    simp only [t, Germ.comp_apply, Germ.map_apply, Germ.coe_mk, map_sub, this]; simp
  have u : IsUnit (jacobian t) := (Matrix.isUnit_iff_isUnit_det _).2 <| Ne.isUnit fun z => by
    simpa [show ((jacobian t).map toC).det = _ from (toC.map_det _).symm, z] using congr((jacobian $comp).det)
  refine ⟨t.inv, Germ.isUnit_inv u, over_inv (fun i => sub_mem (mul_mem (overNumberField am (E.F _).2 a) (over_of_mul (v := S a)
    (by rw [MvPowerSeries.inv_mul_cancel _ s0]; exact one_mem _) (overNumberField am mS.1 a) s0)) ((numberSeries ι).algebraMap_mem _)) u, ?_, fun σ i => ?_⟩
  · rwa [← (t.inv.map toC).comp_id, ← comp, ← Germ.comp_assoc, ← Germ.map_comp, Germ.inv_comp u, Germ.map_proj, Germ.id_comp]
  obtain ⟨z, hz⟩ := h σ i
  have fix {H F a} (am : A.Ample Λ H) (m : F ∈ rat P A H Λ) (t : Λ.mkQ a ∈ tame Λ P.p) : (F a).map σ = z.pull (F a) := by
    obtain ⟨G, j, e⟩ := hz H am F m.1
    rw [e a t, eq_of_tame P m.1 j fun a t => by simpa [(P.mem_ring.1 (m.2 a t)).2 σ i] using congr(constantCoeff $(e a t))]
  have ta := tame_of_pow G.prime ne m
  have e : t.comp z = t.map σ := Germ.ext fun j => by
    simp only [t, Germ.comp_apply, Germ.map_apply, Germ.coe_mk, map_sub, map_mul, inv, fix am mS ta, fix am (E.mem _) ta, Germ.pull_C, map_C, map_div₀,
      (P.mem_ring.1 (mS.2 a ta)).2 σ i, (P.mem_ring.1 ((E.mem _).2 a ta)).2 σ i]
    exact congrArg (_ * · - _) (inv z.pull.toRingHom)
  intro H am F m a ta
  rw [Germ.map_pull, fix am m ta, ← Germ.comp_pull, Germ.comp_cancel u (x := z.comp _) (y := t.inv)
    (by rw [← Germ.comp_assoc, e, ← Germ.map_comp, Germ.comp_inv u, Germ.map_proj])]

omit [A.Algebraic] in
variable (A Λ) in
theorem fg_classes : (Submodule.span ℤ {H | A.Ample Λ H}).FG := by
  obtain ⟨n, b, e, -⟩ := A.exists_basis Λ
  let φ : Matrix ι ι ℂ →ₗ[ℤ] Fin n × Fin n → ℝ := (AddMonoidHom.mk' (fun H (i : Fin n × Fin n) => A.form H (b i.1) (b i.2)) fun _ _ => by ext; simp).toIntLinearMap
  refine Submodule.fg_of_fg_map_injective φ (fun H H' h => herm_ext fun x y => ?_) ((Submodule.fg_range ((Algebra.linearMap ℤ ℝ).compLeft (Fin n × Fin n))).of_le
    ((Submodule.map_span_le ..).2 fun H am => ?_))
  · exact congr($(LinearMap.BilinForm.ext_basis (B := imForm H) (F₂ := imForm H') (A.realBasis b) fun i j => by simpa using! congrFun h (i, j)) x y)
  choose k hk using fun i : Fin n × Fin n => am.2.int (e.ge (Submodule.subset_span ⟨i.1, rfl⟩)) (e.ge (Submodule.subset_span ⟨i.2, rfl⟩))
  exact ⟨k, funext fun i => (hk i).symm⟩

theorem Unram.exists_mul (U : Unram P A Λ) {x : V} (t : Λ.mkQ x ∈ tame Λ P.p) {R : Type} [CommRing R] (J : (V → MvPowerSeries ι Qbar) →+* R)
    (unit : ∀ H, A.Ample Λ H → ∀ F ∈ rat P A H Λ, P.v (constantCoeff (F x)) = 1 → IsUnit (J F)) : ∃ τ : Matrix ι ι ℂ → R,
    (∀ H H', A.Ample Λ H → A.Ample Λ H' → τ (H + H') = τ H * τ H') ∧ ∀ H, A.Ample Λ H → ∃ K, A.Ample Λ K ∧ ∃ F ∈ rat P A K Λ, ∃ G ∈ rat P A (H + K) Λ,
      P.v (constantCoeff (F x)) = 1 ∧ P.v (constantCoeff (G x)) = 1 ∧ τ H * J G = J F := by
  let Q (H) (F : V → MvPowerSeries ι Qbar) := A.Ample Λ H ∧ F ∈ rat P A H Λ ∧ P.v (constantCoeff (F x)) = 1
  have mul {H F K G} (a : Q H F) (b : Q K G) : Q (H + K) (F * G) := ⟨a.1.add b.1, mul_mem_rat a.2.1 b.2.1, by simp [a.2.2, b.2.2]⟩
  have ex {H} (am : A.Ample Λ H) : ∃ F, Q H F := (U.exists_unit am {x} (by simpa using t)).imp fun F h => ⟨am, by simpa using h⟩
  let S : AddSubgroup (Matrix ι ι ℂ × Additive Rˣ) :=
    { carrier := {z | ∃ K F G, Q K F ∧ Q (z.1 + K) G ∧ z.2.toMul * J G = J F}
      zero_mem' := let ⟨H, am⟩ := A.exists_ample Λ; let ⟨F, h⟩ := ex am; ⟨H, F, F, h, by simpa⟩
      neg_mem' := fun ⟨K, F, G, a, b, e⟩ => ⟨_, G, F, b, by simpa, by simp [← e]⟩
      add_mem' := fun ⟨K, F, G, a, b, e⟩ ⟨K', F', G', c, d, k⟩ => ⟨_, _, G * G', mul a c, by rw [Prod.fst_add, add_add_add_comm]; exact mul b d,
        by simp [← e, ← k, mul_mul_mul_comm]⟩ }
  let N := Submodule.span ℤ {H | A.Ample Λ H}
  have : Module.Finite ℤ N := Module.Finite.iff_fg.2 (fg_classes A Λ)
  have : IsAddTorsionFree (Matrix ι ι ℂ) := .of_module_rat _
  let b := Free.chooseBasis ℤ N
  let S' : Submodule ℤ (Matrix ι ι ℂ × Additive Rˣ) := ⟨S.toAddSubmonoid, fun c _ m => zsmul_mem (K := S) m c⟩
  have le : N ≤ S'.map (LinearMap.fst ℤ (Matrix ι ι ℂ) (Additive Rˣ)) := Submodule.span_le.2 fun H am => by
    obtain ⟨F, h⟩ := ex am
    exact ⟨(H, Additive.ofMul (unit H am F h.2.1 h.2.2).unit⁻¹), ⟨H, F, _, h, mul h h, by simp [← mul_assoc]⟩, rfl⟩
  choose z mem fst using fun i => le (b i).2
  let τ := b.constr ℤ fun i => (z i).2
  have all (H : N) : (H.1, τ H) ∈ S := Submodule.span_le (p := S'.comap (N.subtype.prod τ)).2
    (by rintro _ ⟨i, rfl⟩; exact Set.mem_of_eq_of_mem (x := N.subtype.prod τ (b i)) (Prod.ext (fst i).symm (b.constr_basis ℤ (fun i => (z i).2) i)) (mem i)) (b.mem_span H)
  refine ⟨fun H => if h : H ∈ N then (τ ⟨H, h⟩).toMul else 1, fun H H' a a' => ?_, fun H am => ?_⟩
  · have i : H ∈ N := Submodule.subset_span a
    have j : H' ∈ N := Submodule.subset_span a'
    simpa only [i, j, add_mem i j, ↓reduceDIte] using! congr($(map_add τ ⟨H, i⟩ ⟨H', j⟩).toMul.1)
  have i : H ∈ N := Submodule.subset_span am
  obtain ⟨K, F, G, a, c, e⟩ := all ⟨H, i⟩
  exact ⟨K, a.1, F, a.2.1, G, c.2.1, a.2.2, c.2.2, by simpa [i] using e⟩

omit [A.Algebraic] in
theorem exists_phase (am : A.Ample Λ H) {a b : V} (e : Λ.mkQ a = Λ.mkQ b) : ∃ c : Qbar, P.v c = 1 ∧ ∀ F ∈ A.Θ Λ H, F b = c • F a := by
  obtain ⟨r, h⟩ := am.rational.2 (a - b) b
  refine ⟨phase (A.form H (a - b) b), P.complexValuation_toC_eq_one_iff.1 (valuation_root _ (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * r.den, by positivity, ?_⟩)), fun F m => ?_⟩
  · rw [toC_phase_eq_cis_of_rat ⟨r, h⟩, h, cis_rat_pow_two_mul_den]
  · exact (congrFun (translate_eq am.rational m ((Submodule.Quotient.eq Λ).1 e)) b).symm.trans (by rw [Torus.translate_apply, add_sub_cancel])

theorem Fixed.exists_triv (h : Fixed P A Λ) : ∃ X : Triv P A Λ, X.Smooth := by
  obtain ⟨q, p, ne⟩ := exists_prime_ne P
  have Gd := good P A p ne
  obtain ⟨log, unit, field, coord, fix⟩ := h.exists_log Gd ne
  have cx {H f F} (j : A.HasJet H f F) (a) : (log.map toC).pull (A.jet H f a) = (log.pull (F a)).map toC := by rw [Germ.map_pull, j.isJet]
  have nz {x} (e : P.v x = 1) : x ≠ 0 := fun z => by simp [z] at e
  have ratio {H F G a} (am : A.Ample Λ H) (i : F ∈ rat P A H Λ) (j : G ∈ rat P A H Λ) (t : Λ.mkQ a ∈ tame Λ P.p) (one : P.v (constantCoeff (G a)) = 1) :
      ∃ u ∈ series ι P.ring, log.pull (F a) = log.pull (G a) * u := by
    have U : IsUnit (log.pull (G a)) := isUnit_iff_constantCoeff.2 (by simpa using nz one)
    obtain ⟨u, e⟩ := U.dvd (a := log.pull (F a))
    obtain ⟨f, mf, jf⟩ := exists_hasJet i.1
    obtain ⟨g, mg, jg⟩ := exists_hasJet j.1
    obtain ⟨w, k⟩ := coord.exists_series (a := a) am (mem_integralSections_of_jet_mem_rat am mf jf i) (mem_integralSections_of_jet_mem_rat am mg jg j) (by rwa [jg.val_eq, P.complexValuation_toC_eq_one_iff])
    rw [cx jf, cx jg, e, map_mul, mul_comm, (U.map _).mul_left_inj] at k
    refine ⟨u, mem_series.2 fun d => P.mem_ring.2 ⟨P.mem_complexValuationSubring_iff.1 (by rw [← coeff_map, k]; exact (coeff d w).2), fun σ s => ?_⟩, e⟩
    have := fix σ s H am F i a t
    rw [e, map_mul, fix σ s H am G j a t, U.mul_right_inj] at this
    exact congr(coeff d $this)
  have ex (x : V ⧸ Λ) : ∃ τ : Matrix ι ι ℂ → V → MvPowerSeries ι Qbar, (∀ H H', A.Ample Λ H → A.Ample Λ H' → τ (H + H') = τ H * τ H') ∧
      (∀ H a, τ H a ∈ numberSeries ι ∧ ∃ u : P.ringˣ, constantCoeff (τ H a) = u.1.1) ∧ ∀ H, A.Ample Λ H → ∀ F ∈ rat P A H Λ, x ∈ tame Λ P.p →
        ∃ f : MvPowerSeries ι P.ring, ∀ a, Λ.mkQ a = x → f.map P.ring.subtype = τ H a * log.pull (F a) := by
    by_cases t : x ∈ tame Λ P.p
    swap; · exact ⟨1, by simp, fun _ _ => ⟨one_mem _, 1, by simp⟩, by simp [t]⟩
    obtain ⟨x, rfl⟩ := Λ.mkQ_surjective x
    have move {H F a} (am : A.Ample Λ H) (m : F ∈ rat P A H Λ) (e : Λ.mkQ a = Λ.mkQ x) : P.v (constantCoeff (F a)) = P.v (constantCoeff (F x)) := by
      obtain ⟨c, u, k⟩ := exists_phase (P := P) am e
      simp [k F m.1, u]
    obtain ⟨τ, add, spec⟩ := h.unram.exists_mul t (pullJets (fun a : {a // Λ.mkQ a = Λ.mkQ x} => a.1) log).toRingHom
      fun H am F m one => Pi.isUnit_iff.2 fun a => isUnit_iff_constantCoeff.2 (Ne.isUnit ((log.constantCoeff_pull _).trans_ne (nz ((move am m a.2).trans one))))
    refine ⟨fun H a => if h : A.Ample Λ H ∧ Λ.mkQ a = Λ.mkQ x then τ H ⟨a, h.2⟩ else 1, fun H H' i j => funext fun a => ?_, fun H a => ?_, fun H am F m _ => ?_⟩
    · by_cases e : Λ.mkQ a = Λ.mkQ x <;> simp [-Submodule.mkQ_apply, e, i, j, i.add j, add]
    · dsimp only
      split_ifs with c
      swap; · exact ⟨one_mem _, 1, by simp⟩
      obtain ⟨K, ak, F, i, G, j, uF, uG, e⟩ := spec H c.1
      replace e : τ H ⟨a, c.2⟩ * log.pull (G a) = log.pull (F a) := congrFun e ⟨a, c.2⟩
      rw [← move ak i c.2] at uF
      rw [← move (c.1.add ak) j c.2] at uG
      obtain ⟨f, hf⟩ := (P.isUnit_iff (x := ⟨_, i.2 a (c.2 ▸ t)⟩)).2 uF
      obtain ⟨g, hg⟩ := (P.isUnit_iff (x := ⟨_, j.2 a (c.2 ▸ t)⟩)).2 uG
      refine ⟨over_of_mul (e ▸ over_pull field (overNumberField ak i.1 a)) (over_pull field (overNumberField (c.1.add ak) j.1 a)) (by simpa using nz uG),
        f * g⁻¹, mul_right_cancel₀ (nz uG) ?_⟩
      have k := congr($(inv_mul_cancel_right f g).1.1)
      rw [Units.val_mul, hg, hf] at k
      exact .trans (by simpa using congr(constantCoeff $e)) k.symm
    obtain ⟨K, ak, F', i, G, j, -, uG, e⟩ := spec H am
    obtain ⟨_, ⟨f, rfl⟩, k⟩ := ratio (am.add ak) (mul_mem_rat m i) j t uG
    refine ⟨f, fun a c => ?_⟩
    replace e : τ H ⟨a, c⟩ * log.pull (G a) = log.pull (F' a) := congrFun e ⟨a, c⟩
    obtain ⟨z, u, per⟩ := exists_phase (P := P) (am.add ak) c
    rw [per _ (mul_mem_rat m i).1, per _ j.1, map_smul, map_smul, smul_mul_assoc, smul_right_inj (nz u), Pi.mul_apply, map_mul, ← e] at k
    refine mul_left_cancel₀ (a := log.pull (G a)) (ne_zero_of_map (f := constantCoeff) (by simpa using nz ((move (am.add ak) j c).trans uG))) ?_
    simp only [am, c, and_self, ↓reduceDIte, ← k]; ring
  choose τ add good rel using ex
  let X : Triv P A Λ := ⟨log, unit, field, fun H a => τ (Λ.mkQ a) H a, fun i j => funext fun a => congrFun (add _ _ _ i j) a, fun H a => (good _ H a).1,
    fun H a => (good _ H a).2, h.unram, fun am F m => ⟨fun x => (rel x _ am F m x.2).choose, fun a t => (rel _ _ am F m t).choose_spec a rfl⟩⟩
  have same : X.log = log := rfl
  clear_value X
  subst same
  refine ⟨X, fun {H} am x i => ?_, fun {H} am => (Gd.zero_estimate coord am).imp fun c zero k pos x f ⟨F, m, r⟩ dp y u => ?_⟩
  · obtain ⟨a, t, rfl⟩ := exists_rep x
    obtain ⟨E⟩ := h.unram.frame am
    obtain ⟨f, m, z, lin⟩ := Gd.exists_linear coord am a i
    obtain ⟨u, hu⟩ := X.triv_unit H a
    have sum (d) : ∑ l, val A H f (E.a l) * toC (coeff d (X.triv H a * X.log.pull ((E.F l).1 a))) =
        coeff d ((X.triv H a).map toC * (X.log.map toC).pull (A.jet H f a)) := by
      rw [show A.jet H f a = ∑ l, val A H f (E.a l) • A.jet H (E.f l) a from HasTaylor.taylor_eq (by
        nth_rw 1 [eq_sum E.repr' m.1]
        simpa only [map_sum, map_smul] using! HasTaylor.sum _ fun l => (hasTaylor_jet (A := A) (H := H) (E.f l).2.1 a).smul (val A H f (E.a l)))]
      simp only [map_sum, Finset.mul_sum, map_smul, mul_smul_comm, cx (E.jet _), ← map_mul, coeff_map, smul_eq_mul]
    obtain ⟨F, j, e⟩ := E.exists_rat (fun j : Option ι => coeff (j.elim 0 (.single · 1)) ∘ₗ .mulLeft Qbar (X.triv H a) ∘ₗ X.log.pull.toLinearMap ∘ₗ .proj a)
      (fun F m j => let ⟨f, r⟩ := X.exists_rel am F m; mem_series.1 ⟨_, r a t⟩ _) (fun j => if j = some i then u else 0) m fun j => .trans (by
        cases j <;> simp +contextual [coeff_single_mul, constantCoeff_jet m.1.1, z, lin, hu, apply_ite]) (sum (j.elim 0 (.single · 1))).symm
    obtain ⟨g, r⟩ := X.exists_rel am F j
    replace e (j : Option ι) : coeff (j.elim 0 (.single · 1)) (g ⟨_, t⟩) = if j = some i then u.1 else 0 := Subtype.ext (congr(coeff _ $(r a t)).trans (e j))
    exact ⟨u⁻¹.1 • g, Submodule.smul_mem _ _ ⟨F, j, r⟩, by simpa using e none, fun j => (congrArg (u⁻¹.1 * ·) (e (some j))).trans (by simp [eq_comm])⟩
  obtain ⟨a, s, rfl⟩ := exists_rep x
  obtain ⟨b, t, rfl⟩ := exists_rep y
  have ak := am.nsmul pos
  obtain ⟨g, G, n, rg, ug⟩ := X.exists_one ak ⟨_, s⟩
  obtain ⟨w, e⟩ := ug.exists_left_inv
  obtain ⟨f', mf, jf⟩ := exists_hasJet m.1
  obtain ⟨g', mg, jg⟩ := exists_hasJet n.1
  replace mf := mem_integralSections_of_jet_mem_rat ak mf jf m
  let φ : P.ring →+* P.cx := toC.restrict _ _ fun x m => P.mem_complexValuationSubring_iff.2 (P.v_le ⟨x, m⟩)
  refine zero k pos a f' mf (((Gd.nrm_le_one (.of ak mf.1)).2 mf.2).antisymm (le_trans (by rw [jf.val_eq, P.complexValuation_toC_eq_one_iff.2 (r.isUnit.1 u)]) (Gd.le_nrm (.of ak mf.1) b)))
    g' (mem_integralSections_of_jet_mem_rat ak mg jg n) ((f ⟨_, s⟩ * w).map φ) ?_ (mem_deep.2 fun d l => ?_)
  · rw [cx jf, cx jg, show X.log.pull (F a) = (f ⟨_, s⟩ * w).map P.ring.subtype * X.log.pull (G a) from mul_left_cancel₀ (X.triv_ne (k • H) a)
      (by rw [← r a s, mul_left_comm, ← rg a s, ← map_mul, mul_assoc, e, mul_one]), map_mul]; rfl
  have := mem_deep.1 (Ideal.mul_mem_right (w.map P.res) _ dp) d l
  rw [← map_mul] at this
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((P.cx.valuation_lt_one_iff _).2 (P.complexValuation_toC_lt_one_iff.2 (P.res_eq_zero.1 this)))

end SteinbergForms.Abelian.Reduction
