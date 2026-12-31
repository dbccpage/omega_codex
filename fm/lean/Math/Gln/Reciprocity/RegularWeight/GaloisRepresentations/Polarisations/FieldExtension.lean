import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace ExtensionStableClasses

theorem galAnti {F L : Fld} (h : F ≤ L) : Gal L ≤ Gal F := by
  intro g hg
  unfold DworkFamily.St.Gal at hg ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (h hx)

theorem galPAnti {F L : Fld} (h : F ≤ L) : GalP L ≤ GalP F :=
  sup_le_sup_right (galAnti h) _

theorem repInv {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p n} (hρ : IsRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) :
    ρ g⁻¹ = (ρ g)⁻¹ := by
  have h1 : ρ 1 = 1 := by
    have := hρ.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    simp only [mul_one] at this
    exact mul_eq_left.mp this.symm
  have := hρ.1 g hg g⁻¹ (Subgroup.inv_mem _ hg)
  rw [mul_inv_cancel, h1] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem clsPolUp : clsPol.Up := by
  intro p n _ ι μ F L ρ hF hL hFL h c hc
  obtain ⟨X, hX, hg⟩ := h c hc
  exact ⟨X, hX, fun g hg' => hg g (galAnti hFL hg')⟩

theorem clsAllUp : clsAll.Up := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial

theorem clsExtUp : clsExt.Up := by
  intro p n _ ι μ F L ρ hF hL hFL h
  exact ⟨h.1, fun a ha b hb => h.2 a (galPAnti hFL ha) b (galPAnti hFL hb)⟩

theorem clsSymUp : clsSym.Up := by
  intro p n _ ι μ F L ρ hF hL hFL h
  refine ⟨h.1, fun c hc P hP hp => ?_⟩
  obtain ⟨L', hFL', hfin, X, hX⟩ := h.2 c hc P hP hp
  obtain ⟨_, _⟩ := hL
  refine ⟨L' ⊔ L, le_sup_right, inferInstance, X, fun g hg => hX g ⟨hg.1, galAnti le_sup_left hg.2⟩⟩

theorem traceTw {n : ℕ} {R : Type*} [Field R] (A M Y : Matrix (Fin n) (Fin n) R) (s : R) (hA : IsUnit A.det) (hM : IsUnit M.det)
    (h : Aᵀ * M * Y = s • M) : Y.trace = s * (A⁻¹).trace := by
  have hAM : IsUnit (Aᵀ * M).det := by rw [Matrix.det_mul, Matrix.det_transpose]; exact hA.mul hM
  have hY : Y = (Aᵀ * M)⁻¹ * (s • M) := by
    rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAM, Matrix.one_mul]
  rw [hY, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM, Matrix.mul_one, ← Matrix.transpose_nonsing_inv, Matrix.trace_transpose,
    smul_eq_mul]

theorem clsPolPol : clsPol.Pol True := by
  intro p n _ ι μ F ρ hF hρ h _
  refine ⟨((n - 1 : ℕ) : ℤ), fun _ => 1, ⟨fun _ _ _ _ => (mul_one 1).symm, ?_, fun _ _ _ _ => rfl⟩, ?_⟩
  · obtain ⟨_, _⟩ := hF
    exact ⟨F, inferInstance, le_rfl, fun _ _ => rfl⟩
  · intro c hc g hg
    obtain ⟨X, hX, hXg⟩ := h c hc
    have e := hXg g hg
    have hA : IsUnit (ρ g).val.det := (Matrix.isUnit_iff_isUnit_det _).mp (ρ g).isUnit
    have hM : IsUnit X.val.det := (Matrix.isUnit_iff_isUnit_det _).mp X.isUnit
    unfold trc
    rw [traceTw _ _ _ _ hA hM e, repInv hρ hg, Matrix.coe_units_inv]
    simp [zpow_neg, zpow_natCast, inv_pow]

end ExtensionStableClasses
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace ExtensionStableClasses

theorem finNice {k : Fld} (h : Nice k) : IsFiniteOverRat k := by
  obtain ⟨_, _⟩ := h; infer_instance

theorem finSup (B : Basic) {k K : Fld} (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) : IsFiniteOverRat (k ⊔ K) :=
  (B.gal.1 k K).2.2.1 hk hK

theorem niceSup (B : Basic) {k K : Fld} (hk : Nice k) (hK : Nice K) : Nice (k ⊔ K) := by
  have hf := finSup B (finNice hk) (finNice hK)
  refine (B.cm.2.2.2.2 _ hf).1.2 fun c c' hc hc' => ?_
  rw [(B.gal.1 k K).2.1]
  exact ⟨(B.cm.2.2.2.2 _ (finNice hk)).1.1 hk c c' hc hc', (B.cm.2.2.2.2 _ (finNice hK)).1.1 hK c c' hc hc'⟩

theorem repUp (B : Basic) {p n : ℕ} [Fact p.Prime] {k K : Fld} {ρ : Rep p n} (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) (hkK : k ≤ K)
    (hρ : IsRep k ρ) : IsRep K ρ :=
  ((B.ops p n k ρ hk hρ).2.2.2.2.2 K hK hkK).1

theorem irrDown (B : Basic) {p n : ℕ} [Fact p.Prime] {k K : Fld} {ρ : Rep p n} (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) (hkK : k ≤ K)
    (hρ : IsRep k ρ) (h : Irr K ρ) : Irr k ρ :=
  ((B.ops p n k ρ hk hρ).2.2.2.2.2 K hK hkK).2.1 h

end ExtensionStableClasses
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace ExtensionStableClasses

structure Hyp (W : World) (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (b : Prop) (k K L : Fld) (n : ℕ) (μ : HTw p) (ρ : Rep p n) : Prop where
  G : W.GaloisRepOfForms b
  hk : Nice k
  hK : Nice K
  hL : Nice L
  kK : k ≤ K
  kL : k ≤ L
  st : Stable (Gal k) K
  dis : L ⊓ K = k
  rep : IsRep k ρ
  unr : IsUnramifiedAlmostEverywhere k ρ
  irr : Irr (L ⊔ K) ρ
  mu : ∀ j, (μ j).Nodup
  pol : PolIf b k ι ρ

variable {W : World} {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {b : Prop} {k K L : Fld} {n : ℕ} {μ : HTw p} {ρ : Rep p n}

theorem algWt {E : Fld} {A : W.I E} {w : ℤ} (h : WtI ι A w μ) : Alg A w := by
  intro j z hz
  have e := h (ι.symm.toRingHom.comp j)
  have hj : ι.toRingHom.comp (ι.symm.toRingHom.comp j) = j := by ext x; simp
  rw [hj] at e
  rw [e] at hz
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨m, rfl⟩

theorem regWt {E : Fld} {A : W.I E} {w : ℤ} (h : WtI ι A w μ) (hμ : ∀ j, (μ j).Nodup) : Reg A := by
  intro j
  have e := h (ι.symm.toRingHom.comp j)
  have hj : ι.toRingHom.comp (ι.symm.toRingHom.comp j) = j := by ext x; simp
  rw [hj] at e
  rw [e]
  refine (hμ _).map fun a c hac => ?_
  have : ((a : ℤ) : ℂ) = (c : ℂ) := by linear_combination -hac
  exact_mod_cast this

theorem Hyp.nM (B : Basic) (h : Hyp W p ι b k K L n μ ρ) : Nice (L ⊔ K) := niceSup B h.hL h.hK
theorem Hyp.isRep_extension (B : Basic) (h : Hyp W p ι b k K L n μ ρ) {E : Fld} (hE : IsFiniteOverRat E) (hkE : k ≤ E) : IsRep E ρ :=
  repUp B (finNice h.hk) hE hkE h.rep
theorem Hyp.unramifiedAE_extension (B : Basic) (h : Hyp W p ι b k K L n μ ρ) {E : Fld} (hE : IsFiniteOverRat E) (hkE : k ≤ E) : IsUnramifiedAlmostEverywhere E ρ :=
  ((B.ops p n k ρ (finNice h.hk) h.rep).2.2.2.2.2 E hE hkE).2.2.2.1 h.unr
theorem Hyp.base_field_le_sup (h : Hyp W p ι b k K L n μ ρ) : k ≤ L ⊔ K := h.kK.trans le_sup_right

theorem algBC (Lw : W.Laws) {E E' : Fld} (hE : Nice E) (hE' : Nice E') (hl : E ≤ E') {A : W.I E} {A' : W.I E'} {w : ℤ}
    (hb : IsBC A A') (ha : Alg A w) : Alg A' w := by
  intro j z hz
  rw [Lw.baseChangeInput E E' hE hE' hl A A' hb j] at hz
  exact ha j z hz

theorem tempered_of_algebraic₂ (Kc : W.Calc) {E : Fld} (hE : Nice E) {A : W.I E} {w : ℤ} (ha : Alg A w) : IsTemperedAlmostEverywhere₂ A :=
  (((Kc.a E hE).1 A).2.2.2.2.2.1 w ha).1

theorem rankOne {E : Fld} (π : W.C E) : rank ({π} : W.I E) = W.rk π := by simp [rank]

theorem npos (Lw : W.Laws) (Kc : W.Calc) {E : Fld} (hE : Nice E) (hρ : IsRep E ρ) (hu : IsUnramifiedAlmostEverywhere E ρ) {π : W.C E} {w : ℤ}
    (hm : FrobeniusSatakeMatch ι {π} w ρ) : 0 < n := by
  have := ((Kc.m E hE p ι n {π} w ρ hρ hu).2 hm).1
  rw [rankOne] at this
  exact this ▸ (Lw.bas E hE π).1

theorem isBaseChange_iff_matches (Kc : W.Calc) {E E' : Fld} (hE : Nice E) (hE' : Nice E') (hl : E ≤ E') (hρ : IsRep E ρ) (hu : IsUnramifiedAlmostEverywhere E ρ)
    {A : W.I E} {A' : W.I E'} {w : ℤ} (hm : FrobeniusSatakeMatch ι A w ρ) : IsBC A A' ↔ FrobeniusSatakeMatch ι A' w ρ :=
  ((Kc.m E hE p ι n A w ρ hρ hu).2 hm).2.2.2.1 E' A' hE' hl

end ExtensionStableClasses
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace ExtensionStableClasses

variable {W : World} {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {b : Prop} {k K L : Fld} {n : ℕ} {μ : HTw p} {ρ : Rep p n}

theorem sgnUp (B : Basic) {E : Fld} {η : AbsGaloisRat → ℂˣ} (hs : IsConstantSignCharacter k η) (hkE : k ≤ E) (hE : IsFiniteOverRat E) : IsConstantSignCharacter E η := by
  obtain ⟨h1, ⟨N, hN, hkN, hN1⟩, h3⟩ := hs
  refine ⟨fun a ha c hc => h1 a (galPAnti hkE ha) c (galPAnti hkE hc), ⟨N ⊔ E, finSup B hN hE, le_sup_right,
    fun g hg => hN1 g (galAnti le_sup_left hg)⟩, h3⟩

theorem polTrUp {E : Fld} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (ht : PolTr k ι w η ρ) (hkE : k ≤ E) : PolTr E ι w η ρ :=
  fun c hc g hg => ht c hc g (galAnti hkE hg)

theorem sameW (B : Basic) (Lw : W.Laws) (Kc : W.Calc) (h : Hyp W p ι b k K L n μ ρ) (π : W.C K) (π' : W.C L) (w w' : ℤ)
    (hm : FrobeniusSatakeMatch ι {π} w ρ) (hw : WtI ι {π} w μ) (hm' : FrobeniusSatakeMatch ι {π'} w' ρ) (hw' : WtI ι {π'} w' μ) : w' = w := by
  have hKf := finNice h.hK
  have hLf := finNice h.hL
  have hMf := finSup B hLf hKf
  have hMn := h.nM B
  have hρK := h.isRep_extension B hKf h.kK
  have huK := h.unramifiedAE_extension B hKf h.kK
  have hρL := h.isRep_extension B hLf h.kL
  have huL := h.unramifiedAE_extension B hLf h.kL
  have hρM := h.isRep_extension B hMf h.base_field_le_sup
  have huM := h.unramifiedAE_extension B hMf h.base_field_le_sup
  obtain ⟨A1, h1⟩ := Lw.bc K (L ⊔ K) h.hK hMn le_sup_right {π}
  obtain ⟨A2, h2⟩ := Lw.bc L (L ⊔ K) h.hL hMn le_sup_left {π'}
  have m1 := (isBaseChange_iff_matches Kc h.hK hMn le_sup_right hρK huK hm).1 h1
  have m2 := (isBaseChange_iff_matches Kc h.hL hMn le_sup_left hρL huL hm').1 h2
  have t1 := tempered_of_algebraic₂ Kc hMn (algBC Lw h.hK hMn le_sup_right h1 (algWt hw))
  have t2 := tempered_of_algebraic₂ Kc hMn (algBC Lw h.hL hMn le_sup_left h2 (algWt hw'))
  exact ((((Kc.m _ hMn p ι n A1 w ρ hρM huM).2 m1).2.2.1 A2 w' m2).2 (npos Lw Kc h.hK hρK huK hm) t1 t2).symm

theorem exists_cuspidal_baseChange_compositum (B : Basic) (Lw : W.Laws) (Kc : W.Calc) (cu : W.Cusp) (h : Hyp W p ι b k K L n μ ρ) (π : W.C K) (w : ℤ)
    (hm : FrobeniusSatakeMatch ι {π} w ρ) (hw : WtI ι {π} w μ) : ∃ π'' : W.C (L ⊔ K), IsBC (W := W) {π} {π''} ∧ FrobeniusSatakeMatch ι {π''} w ρ := by
  have hKf := finNice h.hK
  have hLf := finNice h.hL
  have hMf := finSup B hLf hKf
  have hMn := h.nM B
  have hρK := h.isRep_extension B hKf h.kK
  have huK := h.unramifiedAE_extension B hKf h.kK
  have hρM := h.isRep_extension B hMf h.base_field_le_sup
  have huM := h.unramifiedAE_extension B hMf h.base_field_le_sup
  obtain ⟨A1, h1⟩ := Lw.bc K (L ⊔ K) h.hK hMn le_sup_right {π}
  have m1 := (isBaseChange_iff_matches Kc h.hK hMn le_sup_right hρK huK hm).1 h1
  have a1 := algBC Lw h.hK hMn le_sup_right h1 (algWt hw)
  have t1 := tempered_of_algebraic₂ Kc hMn a1
  have n0 := npos Lw Kc h.hK hρK huK hm
  have r1 : Reg A1 := by
    intro j
    rw [Lw.baseChangeInput K (L ⊔ K) h.hK hMn le_sup_right {π} A1 h1 j]
    exact regWt hw h.mu j
  have p1 : IsPolarisedIf b A1 := by
    intro hb
    obtain ⟨w0, η, hs, ht⟩ := h.pol hb
    exact ⟨η, sgnUp B hs h.base_field_le_sup hMf, (((Kc.m _ hMn p ι n A1 w ρ hρM huM).2 m1).2.2.2.2.2.2.2.2.2 w0 η
      (sgnUp B hs h.base_field_le_sup hMf) n0 t1 (polTrUp ht h.base_field_le_sup)).2⟩
  obtain ⟨π'', rfl⟩ := (cu p ι b h.G (L ⊔ K) A1 w hMn a1 r1 p1).2 n ρ n0 hρM huM h.irr m1
  exact ⟨π'', h1, m1⟩

theorem innerProduct_baseChange_eq_one (B : Basic) (Lw : W.Laws) (Kc : W.Calc) (h : Hyp W p ι b k K L n μ ρ) (π : W.C K) (π' : W.C L)
    (π'' : W.C (L ⊔ K)) (w : ℤ) (hm' : FrobeniusSatakeMatch ι {π'} w ρ) (h1 : IsBC (W := W) {π} {π''}) (h2 : FrobeniusSatakeMatch ι {π''} w ρ)
    (P P' : W.I k) (hP : IsAutomorphicInduction {π} P) (hP' : IsAutomorphicInduction {π'} P') : ip P P' = 1 := by
  have hKf := finNice h.hK
  have hLf := finNice h.hL
  have hMn := h.nM B
  have hρL := h.isRep_extension B hLf h.kL
  have huL := h.unramifiedAE_extension B hLf h.kL
  obtain ⟨PL, hPL⟩ := Lw.bc k L h.hk h.hL h.kL P
  have e1 := Lw.px2 k L h.hk h.hL h.kL P P' PL {π'} hPL hP'
  have hdis := (B.gal.2.2.2 k K L hKf hLf h.kK h.kL h.st).1 h.dis
  have hai := (Kc.k k K h.hk h.hK h.kK {π} P hP).1 L {π''} PL h.hL h.kL hdis h1 hPL
  have hb' := (isBaseChange_iff_matches Kc h.hL hMn le_sup_left hρL huL hm').2 h2
  have e2 := Lw.px2 L (L ⊔ K) h.hL hMn le_sup_left {π'} PL {π''} {π''} hb' hai
  have e3 := (((Kc.a L h.hL).1 {π'}).2.2.2.2.2.2.2.1 PL).1
  have e4 : ip ({π''} : W.I (L ⊔ K)) {π''} = 1 := by simp [ip]
  rw [← e1, ← e3, ← e2, e4]


end ExtensionStableClasses
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace ExtensionStableClasses
variable {W : World} {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {b : Prop} {k K L : Fld} {n : ℕ} {μ : HTw p} {ρ : Rep p n}

theorem almostEvery_and {q1 q2 : Ideal Zb → Prop} (h1 : AEv q1) (h2 : AEv q2) : AEv fun P => q1 P ∧ q2 P := by
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  exact ⟨B1 ∪ B2, fun P hP hO => ⟨hB1 P hP fun q hq => hO q (Finset.mem_union_left _ hq),
    hB2 P hP fun q hq => hO q (Finset.mem_union_right _ hq)⟩⟩

theorem bcAdd {E E' : Fld} {A B : W.I E} {A' B' : W.I E'} (h1 : IsBC A A') (h2 : IsBC B B') : IsBC (A + B) (A' + B') := by
  obtain ⟨S, hS⟩ := almostEvery_and h1 h2
  refine ⟨S, fun P hP hO => ?_⟩
  obtain ⟨e1, e2⟩ := hS P hP hO
  simp only [satI, Multiset.add_bind] at e1 e2 ⊢
  rw [e1, e2, Multiset.map_add]

theorem isBaseChange_unique (Lw : W.Laws) {E E' : Fld} (hE : Nice E) (hE' : Nice E') (hl : E ≤ E') {A : W.I E} {X Y : W.I E'}
    (h1 : IsBC A X) (h2 : IsBC A Y) : X = Y := by
  refine Lw.smo E' hE' X Y ?_
  obtain ⟨S, hS⟩ := almostEvery_and h1 h2
  exact ⟨S, fun P hP hO => (hS P hP hO).1.trans (hS P hP hO).2.symm⟩

theorem trConj (hρ : IsRep k ρ) {x g : AbsGaloisRat} (hx : x ∈ Gal k) (hg : g ∈ Gal k) : trc (conjugateRep x ρ) g = trc ρ g := by
  have e : conjugateRep x ρ g = (ρ x)⁻¹ * ρ g * ρ x := by
    unfold conjugateRep
    rw [hρ.1 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hg) _ hx, hρ.1 _ (Subgroup.inv_mem _ hx) _ hg, repInv hρ hx]
  unfold trc
  rw [e, Units.val_mul, Units.val_mul, Matrix.trace_units_conj']

theorem innerProduct_replicate_singleton {E : Fld} (π : W.C E) (j : ℕ) : ip (Multiset.replicate j π) ({π} : W.I E) = j := by
  simp [ip, Multiset.map_replicate, Multiset.sum_replicate]

theorem innerProduct_singleton_eq_count {E : Fld} (s : W.C E) (P : W.I E) : ip ({s} : W.I E) P = P.count s := by
  simp [ip]

theorem bcS (B : Basic) (Lw : W.Laws) (Kc : W.Calc) (h : Hyp W p ι b k K L n μ ρ) (π : W.C K) (w : ℤ)
    (hm : FrobeniusSatakeMatch ι {π} w ρ) (P : W.I k) (hP : IsAutomorphicInduction {π} P) (s : W.C k) (hs : P.count s = 1) : IsBC (W := W) {s} {π} := by
  have hKf := finNice h.hK
  have hρK := h.isRep_extension B hKf h.kK
  have huK := h.unramifiedAE_extension B hKf h.kK
  have G := (B.gal.1 k K).2.2.2 hKf h.kK
  obtain ⟨r, x, hx⟩ := G.2.1
  have mv : ∀ i, Moves (x i) K K := fun i => (G.2.2.1.1 h.st) (x i) (hx.1 i)
  have hD : ∀ i, IsGaloisConjugate₂ (W := W) (x i) {π} {π} := by
    intro i
    obtain ⟨D, hD, -⟩ := ((Kc.a K h.hK).1 {π}).2.2.2.2.2.2.2.2 K (x i) h.hK (mv i)
    have cm := (B.ops p n K ρ hKf hρK).2.2.2.1 (x i) K (mv i)
    have M := (Kc.m K h.hK p ι n {π} w ρ hρK huK).2 hm
    have m1 : FrobeniusSatakeMatch ι D w (conjugateRep (x i) ρ) := (M.2.2.2.2.2.2.2.1 K (x i) D h.hK (mv i)).1 hD
    have m2 : FrobeniusSatakeMatch ι {π} w (conjugateRep (x i) ρ) := (M.2.1 n (conjugateRep (x i) ρ) cm.1 (cm.2.2.2.2 huK)).2
      fun g hg => trConj h.rep (hx.1 i) (galAnti h.kK hg)
    have M' := (Kc.m K h.hK p ι n {π} w (conjugateRep (x i) ρ) cm.1 (cm.2.2.2.2 huK)).2 m2
    have e := (M'.2.2.1 D w m1).1 rfl
    rw [← e] at hD
    exact hD
  obtain ⟨BP, hBP⟩ := Lw.bc k K h.hk h.hK h.kK P
  have e := (Kc.k k K h.hk h.hK h.kK {π} P hP).2 (Fin r) x (fun _ => {π}) BP h.st hx hD hBP
  have e' : BP = Multiset.replicate r π := by
    rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Multiset.nsmul_singleton]
  have hsP : s ∈ P := Multiset.count_pos.1 (by omega)
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hsP
  obtain ⟨S', hS'⟩ := Lw.bc k K h.hk h.hK h.kK {s}
  obtain ⟨R', hR'⟩ := Lw.bc k K h.hk h.hK h.kK R
  have hsum : IsBC (s ::ₘ R) (S' + R') := by rw [← Multiset.singleton_add]; exact bcAdd hS' hR'
  have e2 := isBaseChange_unique Lw h.hk h.hK h.kK hBP hsum
  have hrep : S' = Multiset.replicate S'.card π := Multiset.eq_replicate_of_mem fun t ht => by
    have : t ∈ BP := by rw [e2]; exact Multiset.mem_add.2 (Or.inl ht)
    rw [e'] at this
    exact Multiset.eq_of_mem_replicate this
  have e3 := Lw.px2 k K h.hk h.hK h.kK {s} (s ::ₘ R) S' {π} hS' hP
  rw [innerProduct_singleton_eq_count, hs, hrep, innerProduct_replicate_singleton] at e3
  have hS1 : S' = {π} := by rw [hrep, e3, Multiset.replicate_one]
  rw [hS1] at hS'
  exact hS'

end ExtensionStableClasses
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereUntwisting
open St World

theorem ae_mono {q q' : Ideal Zb → Prop} (h : AEv q) (hq : ∀ P, P.IsMaximal → q P → q' P) : AEv q' := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP hO => hq P hP (hB P hP hO)⟩

theorem ae_and {q q' : Ideal Zb → Prop} (h : AEv q) (h' : AEv q') : AEv fun P => q P ∧ q' P := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := h'
  exact ⟨B ∪ B', fun P hP hO => ⟨hB P hP fun p hp => hO p (Finset.mem_union_left _ hp),
    hB' P hP fun p hp => hO p (Finset.mem_union_right _ hp)⟩⟩

theorem ae_all {q : Ideal Zb → Prop} (h : ∀ P, P.IsMaximal → q P) : AEv q := ⟨∅, fun P hP _ => h P hP⟩

theorem ae_off (p : ℕ) : AEv fun P => p.Prime → (p : Zb) ∉ P :=
  ⟨{p}, fun P _ hO hp => hO p (Finset.mem_singleton_self p) hp⟩

theorem nice_fin {k : Fld} (h : Nice k) : IsFiniteOverRat k := by
  obtain ⟨i, _⟩ := h
  exact i.to_finiteDimensional

theorem mulM_zero (t : Multiset ℂ) : mulM 0 t = 0 := by simp [mulM]
theorem mulM_cons (a : ℂ) (s t : Multiset ℂ) : mulM (a ::ₘ s) t = t.map (a * ·) + mulM s t := by simp [mulM]
theorem mulM_add (s s' t : Multiset ℂ) : mulM (s + s') t = mulM s t + mulM s' t := by simp [mulM, Multiset.add_bind]

theorem mulM_comm (s t : Multiset ℂ) : mulM s t = mulM t s := by
  unfold mulM
  rw [Multiset.bind_map_comm]
  simp only [mul_comm]

theorem mulM_map (a : ℂ) (s t : Multiset ℂ) : mulM (s.map (a * ·)) t = (mulM s t).map (a * ·) := by
  simp [mulM, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, mul_assoc]

theorem mulM_assoc (s t r : Multiset ℂ) : mulM (mulM s t) r = mulM s (mulM t r) := by
  induction s using Multiset.induction_on with
  | empty => simp [mulM_zero]
  | cons a s ih => rw [mulM_cons, mulM_cons, mulM_add, ih, mulM_map]

theorem mulM_inv (s t : Multiset ℂ) : (mulM s t).map (·⁻¹) = mulM (s.map (·⁻¹)) (t.map (·⁻¹)) := by
  simp [mulM, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, mul_comm]

theorem multiset_map_inv_inv (s : Multiset ℂ) : (s.map (·⁻¹)).map (·⁻¹) = s := by
  simp [Multiset.map_map]

theorem mulM_single (a : ℂ) (t : Multiset ℂ) : mulM {a} t = t.map (a * ·) := by simp [mulM]

theorem mulM_swap (a b c d : Multiset ℂ) : mulM (mulM a b) (mulM c d) = mulM (mulM a d) (mulM c b) := by
  rw [mulM_assoc, mulM_assoc, mulM_comm c d, mulM_comm c b, ← mulM_assoc b d c, ← mulM_assoc d b c, mulM_comm b d]

theorem nodup_left {s t : Multiset ℂ} (h : (pairwiseSums s t).Nodup) (ht : t ≠ 0) : s.Nodup := by
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ht
  have h1 : s.map (· + b) ≤ pairwiseSums s t := by
    clear h
    unfold pairwiseSums
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.cons_bind, ← Multiset.singleton_add]
      exact add_le_add (Multiset.singleton_le.2 (Multiset.mem_map_of_mem (a + ·) hb)) ih
  exact Multiset.Nodup.of_map _ (Multiset.nodup_of_le h1 h)

variable {W : World} {k : Fld}

theorem satake_singleton_eq (π : W.C k) (P : Ideal Zb) : satI {π} P = W.sat π P := by simp [satI]
theorem infinityType_singleton_eq_inf (π : W.C k) (j : Qb →+* ℂ) : isobaricInfinityType {π} j = W.inf π j := by simp [isobaricInfinityType]
theorem rank_one (π : W.C k) : rank {π} = W.rk π := by simp [rank]
theorem satake_isobaric_add (A B : W.I k) (P : Ideal Zb) : satI (A + B) P = satI A P + satI B P := by simp [satI, Multiset.add_bind]
theorem innerProduct_singleton_left (π : W.C k) (A : W.I k) : ip {π} A = A.count π := by simp [ip]
theorem innerProduct_singleton_self (π : W.C k) : ip {π} {π} = 1 := by simp [ip]

theorem isSatakeDual_symm {A B : W.I k} (h : IsSatakeDual A B) : IsSatakeDual B A :=
  ae_mono h fun P _ hP => by rw [hP, multiset_map_inv_inv]

theorem isTensor_symm {A B T : W.I k} (h : IsSatakeTensor₂ A B T) : IsSatakeTensor₂ B A T :=
  ae_mono h fun P _ hP => by rw [hP, mulM_comm]

theorem isTensor_unique (L : W.Laws) (hk : Nice k) {A B T T' : W.I k} (h : IsSatakeTensor₂ A B T) (h' : IsSatakeTensor₂ A B T') : T = T' :=
  L.smo k hk T T' (ae_mono (ae_and h h') fun P _ hP => by rw [hP.1, hP.2])

theorem ip_isTen_eq_of_isSatakeDual (L : W.Laws) (hk : Nice k) {A B T A' B' T' D D' U U' : W.I k} (h : IsSatakeTensor₂ A B T) (h' : IsSatakeTensor₂ A' B' T')
    (d : IsSatakeDual B D) (d' : IsSatakeDual B' D') (u : IsSatakeTensor₂ A D' U) (u' : IsSatakeTensor₂ A' D U') : ip T T' = ip U U' := by
  refine L.px1 k hk T T' U U' (ae_mono (ae_and (ae_and (ae_and h h') (ae_and d d')) (ae_and u u')) ?_)
  rintro P _ ⟨⟨⟨h, h'⟩, d, d'⟩, u, u'⟩
  rw [h, h', u, u', d, d', mulM_inv, mulM_inv, multiset_map_inv_inv, mulM_swap]

theorem alg_mem {A : W.I k} {w : ℤ} (h : Alg A w) {π : W.C k} (hπ : π ∈ A) : Alg {π} w := fun j z hz =>
  h j z (by rw [infinityType_singleton_eq_inf] at hz; exact Multiset.mem_bind.2 ⟨π, hπ, hz⟩)

theorem alg_add_of_isTen (L : W.Laws) (hk : Nice k) {A B T : W.I k} {w w' : ℤ} (h : IsSatakeTensor₂ A B T) (hA : Alg A w) (hB : Alg B w') :
    Alg T (w + w') := fun j z hz => by
  rw [L.tensorInfinityType₂ k hk A B T h j] at hz
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨m, rfl⟩ := hA j x hx
  obtain ⟨m', rfl⟩ := hB j y hy
  exact ⟨m + m', by push_cast; ring⟩

theorem exists_cuspidal_isSatakeDual (L : W.Laws) (hk : Nice k) (π : W.C k) : ∃ π' : W.C k, W.rk π' = W.rk π ∧ IsSatakeDual (W := W) {π} {π'} ∧
    ∀ w, Alg {π} w → Alg {π'} (-w) := by
  obtain ⟨π', h1, h2, h3⟩ := L.du k hk π
  refine ⟨π', h1, ae_mono (L.bas k hk π).2.1 fun P hP hs => ?_, fun w hw j z hz => ?_⟩
  · rw [satake_singleton_eq, satake_singleton_eq]; exact (h2 P hP).2 hs
  · rw [infinityType_singleton_eq_inf, h3] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨m, rfl⟩ := hw j y (by rwa [infinityType_singleton_eq_inf])
    exact ⟨-m, by push_cast; ring⟩

theorem card_mul_le {A : W.I k} {n : ℕ} (h : ∀ t ∈ A, n ≤ W.rk t) : A.card * n ≤ rank A := by
  have := Multiset.card_nsmul_le_sum (s := A.map W.rk) (a := n) (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    exact h t ht)
  simpa [rank] using this

theorem rk_le {A : W.I k} {t : W.C k} (h : t ∈ A) : W.rk t ≤ rank A :=
  Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ h)

theorem ip_eq_one_of_unique_common {A B : W.I k} {o : W.C k} (hA : A.count o = 1) (hB : B.count o = 1) (h : ∀ t ∈ A, t ∈ B → t = o) :
    ip A B = 1 := by
  have ho : o ∈ A := Multiset.count_pos.1 (by omega)
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem ho
  have h0 : o ∉ A' := by
    rw [Multiset.count_cons_self] at hA
    exact Multiset.count_eq_zero.1 (by omega)
  have : (A'.map fun a => B.count a).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    refine Multiset.count_eq_zero.2 fun hb => h0 ?_
    rwa [h t (Multiset.mem_cons_of_mem ht) hb] at ht
  simp only [ip, Multiset.map_cons, Multiset.sum_cons, hB, this]

theorem triv (B : Basic) (L : W.Laws) (hk : Nice k) : ∃ o : W.C k, ∀ A : W.I k, IsSatakeTensor₂ {o} A A := by
  obtain ⟨o, -, -, h⟩ := L.fin k hk (fun _ => 1) k (nice_fin hk) le_rfl (by simp) (by simp)
  refine ⟨o, fun A => ae_all fun P hP => ?_⟩
  obtain ⟨f, hf⟩ := ((B.frob k (nice_fin hk)).1 P hP).2.2.2.1
  rw [satake_singleton_eq, (h P hP (by simp)).2 f hf, mulM_single]
  simp

theorem count_triv (K : W.Calc) (hk : Nice k) {o π π' : W.C k} {T : W.I k} (ho : ∀ A : W.I k, IsSatakeTensor₂ {o} A A)
    (d : IsSatakeDual (W := W) {π} {π'}) (h : IsSatakeTensor₂ {π} {π'} T) : T.count o = 1 := by
  have := ((K.a k hk).2.1 {π} {π'} T {o} h).2.2 {π} {π} (isSatakeDual_symm d) (ho _)
  rw [innerProduct_singleton_self, ((K.a k hk).1 T).2.2.2.2.2.2.2.1 {o} |>.1, innerProduct_singleton_left] at this
  exact this

end RegularReciprocity.AlmostEverywhereUntwisting
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereUntwisting
open St World

variable {W : World} {k : Fld} {p n m : ℕ} [Fact p.Prime]

theorem sgn_one {η : AbsGaloisRat → ℂˣ} (h : IsConstantSignCharacter k η) : η 1 = 1 := by
  obtain ⟨N, -, -, hN⟩ := h.2.1
  exact hN 1 (one_mem _)

theorem gal_le (k : Fld) : Gal k ≤ GalP k := le_sup_left

theorem sgn_inv {η : AbsGaloisRat → ℂˣ} (h : IsConstantSignCharacter k η) {g : AbsGaloisRat} (hg : g ∈ GalP k) : η g⁻¹ = (η g)⁻¹ := by
  have := h.1 g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, sgn_one h] at this
  exact (inv_eq_of_mul_eq_one_right this.symm).symm

theorem sgn_mul (B : Basic) {η η' : AbsGaloisRat → ℂˣ} (h : IsConstantSignCharacter k η) (h' : IsConstantSignCharacter k η') : IsConstantSignCharacter k (η * η') := by
  obtain ⟨N, hN, hk, h1⟩ := h.2.1
  obtain ⟨N', hN', hk', h1'⟩ := h'.2.1
  refine ⟨fun a ha b hb => ?_, ⟨N ⊔ N', (B.gal.1 N N').2.2.1 hN hN', le_sup_of_le_left hk, fun g hg => ?_⟩, fun c c' hc hc' => ?_⟩
  · simp only [Pi.mul_apply, h.1 a ha b hb, h'.1 a ha b hb]
    exact mul_mul_mul_comm _ _ _ _
  · rw [(B.gal.1 N N').2.1] at hg
    simp [h1 g hg.1, h1' g hg.2]
  · simp only [Pi.mul_apply, h.2.2 c c' hc hc', h'.2.2 c c' hc hc']

theorem cc_inv (B : Basic) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1

theorem cc_moves (B : Basic) (hk : Nice k) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : Moves c k k :=
  (((B.cm.2.2.2.2 k (nice_fin hk)).2.2.2 hk).2 c hc).1

theorem cc_mem (B : Basic) (hk : Nice k) {c g : AbsGaloisRat} (hc : IsComplexConjugationElement c) (hg : g ∈ Gal k) : c * g * c ∈ Gal k := by
  have := (cc_moves B hk hc g).1 hg
  rwa [cc_inv B hc] at this

theorem eps_mul (B : Basic) (a b : AbsGaloisRat) : eps p (a * b) = eps p a * eps p b := ((B.ab.2 p).2.2.2.1 a b).1
theorem eps_ne (B : Basic) (a : AbsGaloisRat) : eps p a ≠ 0 := ((B.ab.2 p).2.2.2.1 a a).2
theorem eps_inv (B : Basic) (a : AbsGaloisRat) : eps p a⁻¹ = (eps p a)⁻¹ := by
  have h1 : eps p (1 : AbsGaloisRat) = 1 := by
    have := eps_mul (p := p) B 1 1
    rw [mul_one] at this
    exact (mul_eq_left₀ (eps_ne B 1)).1 this.symm
  have := eps_mul (p := p) B a a⁻¹
  rw [mul_inv_cancel, h1] at this
  exact (inv_eq_of_mul_eq_one_right this.symm).symm

theorem polTr_mul (B : Basic) (hk : Nice k) {ι : Ql p ≃+* ℂ} {w w' : ℤ} {η η' : AbsGaloisRat → ℂˣ} {ρ : Rep p n} {σ : Rep p m} {l : ℕ}
    {τ : Rep p l} (h : PolTr k ι w η ρ) (h' : PolTr k ι w' η' σ) (ht : ∀ g ∈ Gal k, trc τ g = trc ρ g * trc σ g) :
    PolTr k ι (w + w') (η * η') τ := fun c hc g hg => by
  rw [ht _ (cc_mem B hk hc hg), ht _ (inv_mem hg), h c hc g hg, h' c hc g hg, neg_add, zpow_add₀ (eps_ne B g)]
  simp only [Pi.mul_apply, Units.val_mul, map_mul]
  ring

theorem polTr_dual (B : Basic) (hk : Nice k) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} {ρ τ : Rep p n} (hη : IsConstantSignCharacter k η)
    (h : PolTr k ι w η ρ) (ht : ∀ g ∈ Gal k, trc τ g = trc ρ g⁻¹) : PolTr k ι (-w) η⁻¹ τ := fun c hc g hg => by
  have : (c * g * c)⁻¹ = c * g⁻¹ * c := by rw [mul_inv_rev, mul_inv_rev, cc_inv B hc, mul_assoc]
  rw [ht _ (cc_mem B hk hc hg), ht _ (inv_mem hg), this, h c hc _ (inv_mem hg), eps_inv B, sgn_inv hη (gal_le k hg)]
  simp

theorem sgn_cont (B : Basic) (ι : Ql p ≃+* ℂ) {η : AbsGaloisRat → ℂˣ} (h : IsConstantSignCharacter k η) :
    ContinuousOn (fun g => ι.symm (η g)) (Gal k) := by
  obtain ⟨N, hN, hk, h1⟩ := h.2.1
  intro g hg
  have ho : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (Gal N : Set AbsGaloisRat)) := (B.gal.2.1 N hN).1.preimage (continuous_const.mul continuous_id)
  have hm : (fun x => g⁻¹ * x) ⁻¹' (Gal N : Set AbsGaloisRat) ∈ nhds g := ho.mem_nhds (by simp)
  refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := ι.symm (η g))).congr ?_)
  filter_upwards [hm] with x hx
  have hx' : g⁻¹ * x ∈ Gal N := hx
  have := h.1 g (gal_le k hg) (g⁻¹ * x) (gal_le k (((B.gal.1 k N).1.2 hk) hx'))
  rw [mul_inv_cancel_left, h1 _ hx', mul_one] at this
  rw [this]

theorem continuousOn_trace_rep {ρ : Rep p n} (h : IsRep k ρ) : ContinuousOn (trc ρ) (Gal k) :=
  (continuous_id.matrix_trace).comp_continuousOn h.2

theorem rep_inv {ρ : Rep p n} (h : IsRep k ρ) {g : AbsGaloisRat} (hg : g ∈ Gal k) : ρ g = (ρ g⁻¹)⁻¹ := by
  have h1 : ρ 1 = 1 := by
    have := h.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have := h.1 g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem trace_frobenius_zpow_of_matches (B : Basic) (K : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n} (h : FrobeniusSatakeMatch ι A w ρ) :
    AEv fun P => ∀ f, IsFrob k P f → ∀ N : ℤ, ι ((ρ f⁻¹) ^ N).val.trace =
      ((satI A P).map fun z => ((Real.sqrt (qN k P) : ℂ) ^ w * z) ^ N).sum := by
  refine ae_mono (ae_and h ((K.a k hk).1 A).1) fun P hP ⟨h1, h2⟩ f hf N => ?_
  have hq := ((B.frob k (nice_fin hk)).1 P hP)
  have hq0 : (Real.sqrt (qN k P) : ℂ) ≠ 0 := by
    have : 0 < qN k P := by rw [hq.2.1]; exact pow_pos (by omega) _
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast this)).ne'
  have := (B.ms.2.2 p n ι (ρ f⁻¹) ((satI A P).map fun z => (Real.sqrt (qN k P) : ℂ) ^ w * z) (by
    intro h0
    obtain ⟨z, hz, h0⟩ := Multiset.mem_map.1 h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact zpow_ne_zero _ hq0 h
    · exact h2.2.2 (h ▸ hz))).2 (by rw [h1 f hf, Multiset.map_map]; rfl)
  rw [this.2 N, Multiset.map_map]
  rfl

theorem polTr_of (B : Basic) (K : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n} {η : AbsGaloisRat → ℂˣ}
    (hr : IsRep k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (hη : IsConstantSignCharacter k η) (hp : IsConjugateSelfDualTwist A η) : PolTr k ι w η ρ := by
  intro c hc
  have hF := B.frob k (nice_fin hk)
  refine B.dense p k (fun g => trc ρ (c * g * c)) (fun g => eps p g ^ (-w) * ι.symm (η g) * trc ρ g⁻¹) (nice_fin hk) ?_ ?_ ?_
  · exact (continuousOn_trace_rep hr).comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      fun g hg => cc_mem B hk hc hg
  · refine (ContinuousOn.mul ?_ (sgn_cont B ι hη)).mul ((continuousOn_trace_rep hr).comp continuous_inv.continuousOn fun g hg => inv_mem hg)
    exact (B.ab.2 p).2.2.2.2.1.continuousOn.zpow₀ _ fun a _ => Or.inl (eps_ne B a)
  · have h1 := trace_frobenius_zpow_of_matches B K hk h
    refine ae_mono (ae_and (ae_and h1 (hF.2.2 _ h1).2) (ae_and (hp c hc) (ae_off p))) ?_
    rintro P hP ⟨⟨h1, h2⟩, h3, h4⟩ f hf
    have hq := hF.1 P hP
    have hm := hq.2.2.2.2.2.1 c k (cc_moves B hk hc)
    have e2 := h2 c _ (hm.2.2.2.1 f hf) 1
    have e1 := h1 f hf (-1)
    have e3 := (hq.2.2.2.2.2.2 p (h4 Fact.out)).1 f hf
    have : (c * f * c⁻¹)⁻¹ = c * f⁻¹ * c := by rw [mul_inv_rev, mul_inv_rev, inv_inv, cc_inv B hc, mul_assoc]
    rw [this, zpow_one, h3 f hf, hm.2.1, Multiset.map_map] at e2
    rw [zpow_neg_one, ← rep_inv hr hf.1] at e1
    apply ι.injective
    have hq0 : (Real.sqrt (qN k P) : ℂ) ≠ 0 := by
      have : 0 < qN k P := by rw [hq.2.1]; exact pow_pos (by omega) _
      exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast this)).ne'
    have hs : (qN k P : ℂ) = (Real.sqrt (qN k P) : ℂ) * (Real.sqrt (qN k P) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg (qN k P))).symm
    simp only [trc, inv_inv, map_mul, RingEquiv.apply_symm_apply, map_zpow₀, eps_inv B, e3, map_inv₀, map_natCast]
    rw [e1, e2, ← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    generalize (Real.sqrt (qN k P) : ℂ) = r at hq0 hs
    have := zpow_ne_zero w hq0
    simp only [Function.comp, zpow_one, zpow_neg_one, inv_zpow', neg_neg, hs, mul_zpow, mul_inv]
    field_simp

end RegularReciprocity.AlmostEverywhereUntwisting
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereUntwisting
open St World

variable {W : World} {k : Fld} {p n m : ℕ} [Fact p.Prime]

def Star (c : AbsGaloisRat) (η : AbsGaloisRat → ℂˣ) (A T : W.I k) : Prop := AEv fun P => ∀ f, IsFrob k P f →
  satI T (c • P) = (satI A P).map fun z => (η f⁻¹ : ℂ) * z⁻¹

theorem star_ex (B : Basic) (L : W.Laws) (K : W.Calc) (hk : Nice k) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter k η)
    (A : W.I k) : ∃ T, Star c η A T := by
  obtain ⟨N, hN, hkN, h1⟩ := hη.2.1
  obtain ⟨χ, -, hi, hχ⟩ := L.fin k hk η N hN hkN (fun a ha b hb => hη.1 a (gal_le k ha) b (gal_le k hb)) h1
  obtain ⟨D, hD, -⟩ := ((K.a k hk).1 A).2.2.2.2.1
  have ha : Alg (W := W) {χ} 0 := fun j z hz => by
    rw [infinityType_singleton_eq_inf, hi, Multiset.mem_singleton] at hz
    exact ⟨0, by simp [hz]⟩
  obtain ⟨X, hX⟩ := L.ten k hk {χ} D (((K.a k hk).1 {χ}).2.2.2.2.2.1 0 ha).1
  obtain ⟨T, hT, -⟩ := ((K.a k hk).1 X).2.2.2.2.2.2.2.2 k c hk (cc_moves B hk hc)
  refine ⟨T, ae_mono (ae_and (ae_and hD hX) (ae_and hT (B.frob N hN).2.1)) ?_⟩
  rintro P hP ⟨⟨h2, h3⟩, h4, h5⟩ f hf
  rw [h4, h3, h2, satake_singleton_eq, (hχ P hP fun g hg => h1 g (h5.1 hg.1)).2 f hf, mulM_single, Multiset.map_map]
  rfl

theorem star_uniq (B : Basic) (L : W.Laws) (hk : Nice k) {c : AbsGaloisRat} {η : AbsGaloisRat → ℂˣ} {A T T' : W.I k} (h : Star c η A T)
    (h' : Star c η A T') : T = T' := by
  have hF := B.frob k (nice_fin hk)
  have h1 : AEv fun P => satI T (c • P) = satI T' (c • P) := ae_mono (ae_and h h') fun P hP h => by
    obtain ⟨f, hf⟩ := (hF.1 P hP).2.2.2.1
    rw [h.1 f hf, h.2 f hf]
  refine L.smo k hk T T' (ae_mono (hF.2.2 _ h1).2 fun P _ h => ?_)
  have := h c⁻¹
  rwa [smul_inv_smul] at this

theorem star_add {c : AbsGaloisRat} {η : AbsGaloisRat → ℂˣ} {A T A' T' : W.I k} (h : Star c η A T) (h' : Star c η A' T') :
    Star c η (A + A') (T + T') :=
  ae_mono (ae_and h h') fun P _ h f hf => by rw [satake_isobaric_add, satake_isobaric_add, h.1 f hf, h.2 f hf, Multiset.map_add]

theorem star_ne (B : Basic) (L : W.Laws) (hk : Nice k) {c : AbsGaloisRat} {η : AbsGaloisRat → ℂˣ} {s : W.C k} {T : W.I k} (h : Star c η {s} T) :
    T ≠ 0 := by
  rintro rfl
  have hF := B.frob k (nice_fin hk)
  have hb := L.bas k hk s
  obtain ⟨P, hP, h1, h2⟩ := (hF.2.2 _ (ae_and h hb.2.1)).1
  obtain ⟨f, hf⟩ := (hF.1 P hP).2.2.2.1
  have := congrArg Multiset.card (h1 f hf)
  rw [Multiset.card_map, satake_singleton_eq, (hb.2.2.1 P hP h2).1] at this
  simp [satI] at this
  omega

theorem polarised_of_unique_common_member (B : Basic) (L : W.Laws) (K : W.Calc) (hk : Nice k) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter k η) {S S' : W.I k} {s : W.C k}
    (h : IsConjugateSelfDualTwist S η) (h' : IsConjugateSelfDualTwist S' η) (h1 : S.count s = 1) (h1' : S'.count s = 1) (hu : ∀ t ∈ S, t ∈ S' → t = s) :
    IsConjugateSelfDualTwist (W := W) {s} η := by
  intro c hc
  obtain ⟨T, hT⟩ := star_ex B L K hk hc hη ({s} : W.I k)
  have key : ∀ S : W.I k, IsConjugateSelfDualTwist S η → S.count s = 1 → T ≤ S := by
    intro S h h1
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.1 (by omega) : s ∈ S)
    obtain ⟨T', hT'⟩ := star_ex B L K hk hc hη R
    have := star_add hT hT'
    rw [Multiset.singleton_add] at this
    rw [star_uniq B L hk (h c hc) this]
    exact Multiset.le_add_right _ _
  have e1 := key S h h1
  have e2 := key S' h' h1'
  have e3 : ∀ t ∈ T, t = s := fun t ht => hu t (Multiset.mem_of_le e1 ht) (Multiset.mem_of_le e2 ht)
  have e4 : T = Multiset.replicate T.card s := Multiset.eq_replicate.2 ⟨rfl, e3⟩
  have e5 := Multiset.count_le_of_le s e1
  have e6 := Multiset.card_pos.2 (star_ne B L hk hT)
  rw [h1, e4, Multiset.count_replicate_self] at e5
  have e7 : T.card = 1 := by omega
  rw [e7, Multiset.replicate_one] at e4
  rw [e4] at hT
  exact hT

theorem tempered_of_algebraic (K : W.Calc) (hk : Nice k) {A : W.I k} {w : ℤ} (h : Alg A w) : IsTemperedAlmostEverywhere₂ A := (((K.a k hk).1 A).2.2.2.2.2.1 w h).1

theorem polIf_of (B : Basic) (K : W.Calc) (hk : Nice k) {b : Prop} {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n}
    (hr : IsRep k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (hp : IsPolarisedIf b A) : PolIf b k ι ρ := fun hb => by
  obtain ⟨η, hη, hp⟩ := hp hb
  exact ⟨w, η, hη, polTr_of B K hk hr h hη hp⟩

theorem polIf_mul (B : Basic) (hk : Nice k) {b : Prop} {ι : Ql p ≃+* ℂ} {ρ : Rep p n} {σ : Rep p m} {l : ℕ}
    {τ : Rep p l} (h : PolIf b k ι ρ) (h' : PolIf b k ι σ) (ht : ∀ g ∈ Gal k, trc τ g = trc ρ g * trc σ g) :
    PolIf b k ι τ := fun hb => by
  obtain ⟨w, η, hη, h⟩ := h hb
  obtain ⟨w', η', hη', h'⟩ := h' hb
  exact ⟨w + w', η * η', sgn_mul B hη hη', polTr_mul B hk h h' ht⟩

theorem polarised_of_polarised_trace (K : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w w' : ℤ} {ρ : Rep p n} {η : AbsGaloisRat → ℂˣ}
    (hr : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (hn : 0 < n) (ht : IsTemperedAlmostEverywhere₂ A) (hη : IsConstantSignCharacter k η) (hp : PolTr k ι w' η ρ) :
    IsConjugateSelfDualTwist A η :=
  (((K.m k hk p ι n A w ρ hr hu).2 h).2.2.2.2.2.2.2.2.2 w' η hη hn ht hp).2

theorem exists_tensor_rep_matches (B : Basic) (K : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A A' : W.I k} {w w' : ℤ} {ρ : Rep p n} {σ : Rep p m}
    (hr : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (hr' : IsRep k σ) (hu' : IsUnramifiedAlmostEverywhere k σ) (h' : FrobeniusSatakeMatch ι A' w' σ) :
    ∃ τ : Rep p (n * m), IsTens (Gal k) ρ σ τ ∧ IsRep k τ ∧ IsUnramifiedAlmostEverywhere k τ ∧ (∀ g ∈ Gal k, trc τ g = trc ρ g * trc σ g) ∧
      ∀ T, IsSatakeTensor₂ A A' T ↔ FrobeniusSatakeMatch ι T (w + w') τ := by
  obtain ⟨⟨τ, hτ⟩, h2⟩ := (B.ops p n k ρ (nice_fin hk) hr).1 m σ hr'
  obtain ⟨h3, h4, h5⟩ := h2 τ hτ
  exact ⟨τ, hτ, h3, h5 hu hu', h4, fun T =>
    ((K.m k hk p ι n A w ρ hr hu).2 h).2.2.2.2.1 m A' T w' σ τ hr' hu' h' hτ⟩

theorem innerProduct_tensor_self_eq_one (B : Basic) (L : W.Laws) (K : W.Calc) (c : W.Cusp) (hk : Nice k) {b : Prop} (hG : W.GaloisRepOfForms b) {ι : Ql p ≃+* ℂ}
    {A A' T : W.I k} {w w' : ℤ} {ρ : Rep p n} {σ : Rep p m}
    (hr : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (hr' : IsRep k σ) (hu' : IsUnramifiedAlmostEverywhere k σ) (h' : FrobeniusSatakeMatch ι A' w' σ)
    (ha : Alg A w) (ha' : Alg A' w') (hp : PolIf b k ι ρ) (hp' : PolIf b k ι σ) (hn : 0 < n) (hm : 0 < m)
    (hi : ∀ τ, IsTens (Gal k) ρ σ τ → Irr k τ) (hd : ∀ e, (pairwiseSums (isobaricInfinityType A e) (isobaricInfinityType A' e)).Nodup) (hT : IsSatakeTensor₂ A A' T) :
    ip T T = 1 := by
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := exists_tensor_rep_matches B K hk hr hu h hr' hu' h'
  have h6 := (h5 T).1 hT
  have h7 := alg_add_of_isTen L hk hT ha ha'
  have h8 : IsPolarisedIf b T := fun hb => by
    obtain ⟨w'', η, hη, h9⟩ := polIf_mul B hk hp hp' h4 hb
    exact ⟨η, hη, polarised_of_polarised_trace K hk h2 h3 h6 (Nat.mul_pos hn hm) (tempered_of_algebraic K hk h7) hη h9⟩
  obtain ⟨π, rfl⟩ := (c p ι b hG k T (w + w') hk h7 (fun e => by rw [L.tensorInfinityType₂ k hk A A' T hT e]; exact hd e) h8).2
    (n * m) τ (Nat.mul_pos hn hm) h2 h3 (hi τ h1) h6
  exact innerProduct_singleton_self π

theorem matches_iff_trace_eq (K : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n} {σ : Rep p m}
    (hr : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (hr' : IsRep k σ) (hu' : IsUnramifiedAlmostEverywhere k σ) :
    FrobeniusSatakeMatch ι A w σ ↔ ∀ g ∈ Gal k, trc σ g = trc ρ g := ((K.m k hk p ι n A w ρ hr hu).2 h).2.1 m σ hr' hu'

theorem isobaric_rank_eq_of_matches (K : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n}
    (hr : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (h : FrobeniusSatakeMatch ι A w ρ) : rank A = n := ((K.m k hk p ι n A w ρ hr hu).2 h).1

theorem eq_of_matches₂ (K : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A A' : W.I k} {w : ℤ} {ρ : Rep p n}
    (hr : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (h' : FrobeniusSatakeMatch ι A' w ρ) : A = A' :=
  (((K.m k hk p ι n A w ρ hr hu).2 h).2.2.1 A' w h').1 rfl

theorem rank_of_isTensor (K : W.Calc) (hk : Nice k) {A A' T : W.I k} (h : IsSatakeTensor₂ A A' T) : rank T = rank A * rank A' :=
  ((K.a k hk).2.1 A A' T A h).1

theorem innerProduct_tensor_adjoint (K : W.Calc) (hk : Nice k) {A D T A' D' T' : W.I k} (h : IsSatakeTensor₂ A D T) (d : IsSatakeDual D D') (h' : IsSatakeTensor₂ A' D' T') :
    ip T A' = ip A T' := ((K.a k hk).2.1 A D T A' h).2.2 D' T' d h'

theorem innerProduct_comm (K : W.Calc) (hk : Nice k) (A A' : W.I k) : ip A A' = ip A' A := (((K.a k hk).1 A).2.2.2.2.2.2.2.1 A').1

theorem exists_unique_common_of_ip_eq_one (K : W.Calc) (hk : Nice k) {A A' : W.I k} (h : ip A A' = 1) :
    ∃ s, A.count s = 1 ∧ A'.count s = 1 ∧ ∀ t ∈ A, t ∈ A' → t = s := (((K.a k hk).1 A).2.2.2.2.2.2.2.1 A').2 h

theorem polarised_tensor_dual (B : Basic) (L : W.Laws) (K : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {α β δ S : W.I k} {w w' u : ℤ} {η η' : AbsGaloisRat → ℂˣ}
    {ρ : Rep p n} {A : Rep p m} {R : Rep p (n * m)} (hn : 0 < n) (hm : 0 < m) (hη : IsConstantSignCharacter k η) (hη' : IsConstantSignCharacter k η')
    (hp : PolTr k ι w' η ρ) (hA : IsRep k A) (hAu : IsUnramifiedAlmostEverywhere k A) (hR : IsRep k R) (hRu : IsUnramifiedAlmostEverywhere k R)
    (ht : ∀ g ∈ Gal k, trc R g = trc ρ g * trc A g) (hα : FrobeniusSatakeMatch ι α u A) (hβ : FrobeniusSatakeMatch ι β w R) (hp' : IsConjugateSelfDualTwist α η')
    (hδ : IsSatakeDual α δ) (hS : IsSatakeTensor₂ β δ S) (hT : IsTemperedAlmostEverywhere₂ S) : IsConjugateSelfDualTwist S η := by
  obtain ⟨⟨D, hD⟩, h2⟩ := (B.ops p m k A (nice_fin hk) hA).2.1
  obtain ⟨h3, h4, -, h5⟩ := h2 D hD
  have h6 := (((K.m k hk p ι m α u A hA hAu).2 hα).2.2.2.2.2.2.1 δ D hD).1 hδ
  obtain ⟨τ, -, g2, g3, g4, g5⟩ := exists_tensor_rep_matches B K hk hR hRu hβ h3 (h5 hAu) h6
  have e1 := polTr_of B K hk hA hα hη' hp'
  have e2 := polTr_mul B hk (polTr_mul B hk hp e1 ht) (polTr_dual B hk hη' e1 h4) g4
  rw [mul_inv_cancel_right] at e2
  exact polarised_of_polarised_trace K hk g2 g3 ((g5 S).1 hS) (Nat.mul_pos (Nat.mul_pos hn hm) hm) hT hη e2

end RegularReciprocity.AlmostEverywhereUntwisting
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace ExtensionStableClasses
variable {W : World} {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {b : Prop} {k K L : Fld} {n : ℕ} {μ : HTw p} {ρ : Rep p n}

theorem polarised_automorphicInduction (B : Basic) (Lw : W.Laws) (Kc : W.Calc) (h : Hyp W p ι b k K L n μ ρ) {E : Fld} (hE : Nice E) (hkE : k ≤ E)
    (π : W.C E) (w : ℤ) (hm : FrobeniusSatakeMatch ι {π} w ρ) (hw : WtI ι {π} w μ) (P : W.I k) (hP : IsAutomorphicInduction {π} P) {w0 : ℤ} {η : AbsGaloisRat → ℂˣ}
    (hη : IsConstantSignCharacter k η) (hpt : PolTr k ι w0 η ρ) : IsConjugateSelfDualTwist P η := by
  have hkf := finNice h.hk
  have hEf := finNice hE
  have hρE := h.isRep_extension B hEf hkE
  have huE := h.unramifiedAE_extension B hEf hkE
  have G := (B.gal.1 k E).2.2.2 hEf hkE
  obtain ⟨d, x, hx⟩ := G.2.1
  obtain ⟨r, hr, hind⟩ := ((B.ind p n k E (Fin d) x ρ hEf hkE hρE).1 hx)
  have I2 := (B.ind p n k E (Fin d) x ρ hEf hkE hρE).2 (Fintype.card (Fin d) * n) r hr hind
  have M := (Kc.m E hE p ι n {π} w ρ hρE huE).2 hm
  have mr : FrobeniusSatakeMatch ι P w r := (M.2.2.2.2.2.2.2.2.1 k (Fin d) x (Fintype.card (Fin d) * n) r P h.hk hkE hr hind).1 hP
  have hur : IsUnramifiedAlmostEverywhere k r := I2.2.2.2.1.1 huE
  have alg : Alg P w := by
    intro j z hz
    rw [Lw.inductionInfinityType₂ k E h.hk hE hkE {π} P hP (Fin d) x hx j] at hz
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hz
    exact algWt hw _ z hi
  have tr : ∀ g ∈ Gal k, trc r g = ∑ i, if (x i)⁻¹ * g * x i ∈ Gal E then trc ρ g else 0 := by
    intro g hg
    rw [I2.2.1 g hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact trConj h.rep (hx.1 i) hg
    · rfl
  have ptr : PolTr k ι w0 η r := by
    intro c hc g hg
    have hcc : c * c = 1 := (B.cm.2.1 c hc).1
    have cinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
    have hcc' : ∀ z, c * (c * z) = z := fun z => by rw [← mul_assoc, hcc, one_mul]
    have mvk : Moves c k k := (((B.cm.2.2.2.2 k hkf).2.2.2 h.hk).2 c hc).1
    have mvE : Moves c E E := (((B.cm.2.2.2.2 E hEf).2.2.2 hE).2 c hc).1
    have conjc : ∀ {H : Fld}, Moves c H H → ∀ y, c * y * c ∈ Gal H ↔ y ∈ Gal H := fun hmv y => by
      rw [hmv, cinv, show c * (c * y * c) * c = y by simp only [mul_assoc, hcc', hcc, mul_one]]
    have cg : c * g * c ∈ Gal k := (conjc mvk g).2 hg
    have cx : ∀ i, c * x i * c ∈ Gal k := fun i => (conjc mvk _).2 (hx.1 i)
    choose σ hσ hσu using fun i => hx.2 _ (cx i)
    have key : ∀ i, (x (σ i))⁻¹ * (c * g * c) * x (σ i) ∈ Gal E ↔ (x i)⁻¹ * g * x i ∈ Gal E := by
      intro i
      obtain ⟨e, he', hxs⟩ : ∃ e ∈ Gal E, x (σ i) = c * x i * c * e⁻¹ := ⟨_, hσ i, by group⟩
      have ee : (x (σ i))⁻¹ * (c * g * c) * x (σ i) = e * (c * ((x i)⁻¹ * g * x i) * c) * e⁻¹ := by
        rw [hxs]; simp only [mul_inv_rev, inv_inv, cinv, mul_assoc, hcc']
      rw [ee, ← conjc mvE ((x i)⁻¹ * g * x i)]
      constructor
      · intro hm2
        have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ he') hm2) he'
        rwa [show e⁻¹ * (e * (c * ((x i)⁻¹ * g * x i) * c) * e⁻¹) * e = c * ((x i)⁻¹ * g * x i) * c by group] at this
      · intro hm2
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ he' hm2) (Subgroup.inv_mem _ he')
    have inj : Function.Injective σ := by
      intro i i' hii
      have a := hσ i
      rw [hii] at a
      have m := Subgroup.mul_mem _ (Subgroup.inv_mem _ a) (hσ i')
      have e1 : ((x (σ i'))⁻¹ * (c * x i * c))⁻¹ * ((x (σ i'))⁻¹ * (c * x i' * c)) = c * ((x i)⁻¹ * x i') * c := by
        simp only [mul_inv_rev, inv_inv, cinv, mul_assoc, mul_inv_cancel_left, hcc']
      rw [e1, conjc mvE] at m
      exact (hx.2 _ (hx.1 i')).unique m (by simp)
    have bij : Function.Bijective σ := Finite.injective_iff_bijective.1 inj
    rw [tr _ cg, tr _ (Subgroup.inv_mem _ hg), ← Function.Bijective.sum_comp bij, hpt c hc g hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have k1 : (x i)⁻¹ * g⁻¹ * x i ∈ Gal E ↔ (x i)⁻¹ * g * x i ∈ Gal E := by
      constructor <;> intro hq <;> simpa [mul_assoc] using Subgroup.inv_mem _ hq
    by_cases hq : (x i)⁻¹ * g * x i ∈ Gal E
    · rw [if_pos ((key i).2 hq), if_pos (k1.2 hq)]
    · rw [if_neg (fun hh => hq ((key i).1 hh)), if_neg (fun hh => hq (k1.1 hh)), mul_zero]
  have hn0 := npos Lw Kc hE hρE huE hm
  exact (((Kc.m k h.hk p ι (Fintype.card (Fin d) * n) P w r hr hur).2 mr).2.2.2.2.2.2.2.2.2 w0 η hη
    (Nat.mul_pos (Fintype.card_pos_iff.2 (by obtain ⟨i, -, -⟩ := hx.2 1 (Subgroup.one_mem _); exact ⟨i⟩)) hn0)
    (tempered_of_algebraic₂ Kc h.hk alg) ptr).2

theorem polMem (B : Basic) (Lw : W.Laws) (Kc : W.Calc) (hk : Nice k) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter k η) {P P' : W.I k}
    (hP : IsConjugateSelfDualTwist P η) (hP' : IsConjugateSelfDualTwist P' η) (s : W.C k) (hs : P.count s = 1) (hs' : P'.count s = 1)
    (hu : ∀ t ∈ P, t ∈ P' → t = s) : IsConjugateSelfDualTwist (W := W) {s} η :=
  AlmostEverywhereUntwisting.polarised_of_unique_common_member B Lw Kc hk hη hP hP' hs hs' hu

theorem polarised_common_member_induction (B : Basic) (Lw : W.Laws) (Kc : W.Calc) (h : Hyp W p ι b k K L n μ ρ) (π : W.C K) (π' : W.C L) (w : ℤ)
    (hm : FrobeniusSatakeMatch ι {π} w ρ) (hw : WtI ι {π} w μ) (hm' : FrobeniusSatakeMatch ι {π'} w ρ) (hw' : WtI ι {π'} w μ)
    (P P' : W.I k) (hP : IsAutomorphicInduction {π} P) (hP' : IsAutomorphicInduction {π'} P') (s : W.C k) (hs : P.count s = 1) (hs' : P'.count s = 1)
    (hu : ∀ t ∈ P, t ∈ P' → t = s) : IsPolarisedIf (W := W) b {s} := by
  intro hb
  obtain ⟨w0, η, hη, hpt⟩ := h.pol hb
  exact ⟨η, hη, polMem B Lw Kc h.hk hη (polarised_automorphicInduction B Lw Kc h h.hK h.kK π w hm hw P hP hη hpt)
    (polarised_automorphicInduction B Lw Kc h h.hL h.kL π' w hm' hw' P' hP' hη hpt) s hs hs' hu⟩

theorem coreS (B : Basic) (Lw : W.Laws) (Kc : W.Calc) (cu : W.Cusp) (h : Hyp W p ι b k K L n μ ρ) (π : W.C K) (w : ℤ)
    (hm : FrobeniusSatakeMatch ι {π} w ρ) (hw : WtI ι {π} w μ) (hA : W.Aut L ι μ ρ) :
    ∃ s : W.C k, IsBC (W := W) {s} {π} ∧ IsPolarisedIf (W := W) b {s} := by
  obtain ⟨π', w', hm', hw'⟩ := hA
  obtain rfl := sameW B Lw Kc h π π' w w' hm hw hm' hw'
  obtain ⟨π'', h1, h2⟩ := exists_cuspidal_baseChange_compositum B Lw Kc cu h π w' hm hw
  obtain ⟨P, hP⟩ := Lw.ai k K h.hk h.hK h.kK {π}
  obtain ⟨P', hP'⟩ := Lw.ai k L h.hk h.hL h.kL {π'}
  have h3 := innerProduct_baseChange_eq_one B Lw Kc h π π' π'' w' hm' h1 h2 P P' hP hP'
  obtain ⟨s, hs, hs', hu⟩ := (((Kc.a k h.hk).1 P).2.2.2.2.2.2.2.1 P').2 h3
  exact ⟨s, bcS B Lw Kc h π w' hm P hP s hs, polarised_common_member_induction B Lw Kc h π π' w' hm hw hm' hw' P P' hP hP' s hs hs' hu⟩

theorem twoStepOf (B : Basic) (Lw : W.Laws) (Kc : W.Calc) (cu : W.Cusp) (pn : W.Pin) : W.TwoStep := by
  intro p _ ι b hG k K L n μ ρ hk hK hL hkK hkL hst hdis hρ hu hirr hμ polarization_condition hAK hAL
  have h : Hyp W p ι b k K L n μ ρ := ⟨hG, hk, hK, hL, hkK, hkL, hst, hdis, hρ, hu, hirr, hμ, polarization_condition⟩
  obtain ⟨π, w, hm, hw⟩ := hAK
  obtain ⟨s, hbc, hps⟩ := coreS B Lw Kc cu h π w hm hw hAL
  have hKf := finNice hK
  have hM := finSup B (finNice hL) hKf
  have hirrK : Irr K ρ := irrDown B hKf hM le_sup_right (repUp B (finNice hk) hKf hkK hρ) hirr
  exact pn p ι b hG k K n μ ρ s π w hk hK hkK hst hρ hu hirrK hμ hm hw hbc hps

end ExtensionStableClasses
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace ExtensionStableClasses

variable {W : World}

theorem chainLe {E L0 : Fld} (h : GalChain E L0) : E ≤ L0 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hr ih => exact ih.trans hr.1

theorem geometric_deRham_of_regular {p n : ℕ} [Fact p.Prime] {kd : Kind} {F : Fld} {μ : HTw p} {ρ : Rep p n} (h : RegGeom kd F μ ρ) :
    Geo .dR F μ ρ :=
  ⟨h.rep, h.unr, fun P hP hp => ⟨trivial, (h.loc P hP hp).2⟩, fun j => (h.reg j).2⟩

theorem regUp (H : Hodge) {p n : ℕ} [Fact p.Prime] {kd : Kind} {F E : Fld} {μ : HTw p} {ρ : Rep p n} (hE : IsFiniteOverRat E)
    (hFE : F ≤ E) (h : RegGeom kd F μ ρ) : RegGeom kd E μ ρ := by
  rw [regGeom_iff] at h ⊢
  exact ⟨H.res p n kd F E μ ρ hE hFE h.1, h.2⟩

theorem irrOfInf {p n : ℕ} [Fact p.Prime] {E : Fld} {ρ : Rep p n} (h : IrrInf E ρ) : Irr E ρ :=
  fun V hV => h V fun g hg _ v hv => hV g hg v hv

theorem finLe (B : Basic) {E L0 : Fld} (h : IsFiniteOverRat L0) (hE : E ≤ L0) : IsFiniteOverRat E :=
  ((B.gal.1 E L0).2.2.2 h hE).1

theorem niceCMid (B : Basic) {F E L0 : Fld} (hF : IsCMNumberField₂ F) (hL : IsCMNumberField₂ L0) (hFE : F ≤ E) (hEL : E ≤ L0) : IsCMNumberField₂ E := by
  have hLf : IsFiniteOverRat L0 := by obtain ⟨_, _⟩ := hL; infer_instance
  have hFf : IsFiniteOverRat F := by obtain ⟨_, _⟩ := hF; infer_instance
  have hEf := finLe B hLf hEL
  have cL := (B.cm.2.2.2.2 L0 hLf).2.2.1.1 hL
  have cF := (B.cm.2.2.2.2 F hFf).2.2.1.1 hF
  refine (B.cm.2.2.2.2 E hEf).2.2.1.2 ⟨(B.cm.2.2.2.2 E hEf).1.2 fun c c' hc hc' => ?_, fun c hc hcE => ?_⟩
  · exact galAnti hEL ((B.cm.2.2.2.2 L0 hLf).1.1 cL.1 c c' hc hc')
  · exact cF.2 c hc (galAnti hFE hcE)

theorem frattini_irreducible_cyclotomic_of_image_eq {p n : ℕ} [Fact p.Prime] {F L0 : Fld} {ρ : Rep p n} (h : IrrInf F ρ)
    (hf : ∀ g ∈ Gal F, ∃ h ∈ Gal L0, ρ h = ρ g ∧ eps p h = eps p g) (hFL : F ≤ L0) : IrrInf L0 ρ := by
  intro V hV
  refine h V fun g hg he v hv => ?_
  obtain ⟨h', hh', e1, e2⟩ := hf g hg
  rw [← e1]
  exact hV h' hh' (e2.trans he) v hv

theorem irrInfDown (B : Basic) {p n : ℕ} [Fact p.Prime] {E E' : Fld} {ρ : Rep p n} (hE : IsFiniteOverRat E) (hE' : IsFiniteOverRat E') (h : E ≤ E')
    (hρ : IsRep E ρ) (hi : IrrInf E' ρ) : IrrInf E ρ :=
  ((B.ops p n E ρ hE hρ).2.2.2.2.2 E' hE' h).2.2.1 hi

theorem disjStep (B : Basic) {E E' L' M : Fld} (hE' : IsFiniteOverRat E') (hL' : IsFiniteOverRat L') (hM : IsFiniteOverRat M) (hEE' : E ≤ E') (hE'M : E' ≤ M)
    (hEL : E ≤ L') (hst : Stable (Gal E) M) (hd : L' ⊓ M = E) : (L' ⊔ E') ⊓ M = E' := by
  have c1 := (B.gal.2.2.2 E M L' hM hL' (hEE'.trans hE'M) hEL hst).1 hd
  have hst' : Stable (Gal E') M := fun s hs x hx => hst s (galAnti hEE' hs) x hx
  refine (B.gal.2.2.2 E' M (L' ⊔ E') hM (finSup B hL' hE') hE'M le_sup_right hst').2 fun g hg => ?_
  obtain ⟨h, hh, hm⟩ := c1 g (galAnti hEE' hg)
  refine ⟨h, ?_, hm⟩
  rw [(B.gal.1 L' E').2.1]
  refine ⟨hh, ?_⟩
  have : h = g * (h⁻¹ * g)⁻¹ := by group
  rw [this]
  exact Subgroup.mul_mem _ hg (Subgroup.inv_mem _ (galAnti hE'M hm))

theorem descStep (B : Basic) (H : Hodge) (Lw : W.Laws) (t : W.TwoStep) {kd : Kind} {b : Prop} {𝒞 : Cls} (hG : W.GaloisRepOfForms b)
    (hU : 𝒞.Up) (hP : 𝒞.Pol b) (hPA : W.PotentialAutomorphyAvoiding kd 𝒞) {p n : ℕ} [Fact p.Prime] {F : Fld} {ι : Ql p ≃+* ℂ} {μ : HTw p}
    {ρ : Rep p n} (hF : IsCMNumberField₂ F) (hz : ∀ z : Qb, z ^ (2 * p) = 1 → z ∈ F) (hn : 2 ≤ n) (hrg : RegGeom kd F μ ρ)
    (hc : 𝒞 p n ι μ F ρ) {E E' L0 : Fld} (hL0 : IsCMNumberField₂ L0) (hi0 : IrrInf L0 ρ) (hFE : F ≤ E) (hEE' : E ≤ E') (hE'L : E' ≤ L0)
    (hst : Stable (Gal E) E') (hA : W.Aut E' ι μ ρ) : W.Aut E ι μ ρ := by
  have hL0f : IsFiniteOverRat L0 := by obtain ⟨_, _⟩ := hL0; infer_instance
  have hFf : IsFiniteOverRat F := by obtain ⟨_, _⟩ := hF; infer_instance
  have hE'f := finLe B hL0f hE'L
  have hEf := finLe B hE'f hEE'
  have hEc := niceCMid B hF hL0 hFE (hEE'.trans hE'L)
  have hE'c := niceCMid B hF hL0 (hFE.trans hEE') hE'L
  have hEn : Nice E := ((B.cm.2.2.2.2 E hEf).2.2.1.1 hEc).1
  have hE'n : Nice E' := ((B.cm.2.2.2.2 E' hE'f).2.2.1.1 hE'c).1
  have hFn : Nice F := ((B.cm.2.2.2.2 F hFf).2.2.1.1 hF).1
  have hrgE := regUp H hEf hFE hrg
  have hrgE' := regUp H hE'f (hFE.trans hEE') hrg
  have hiE' := irrInfDown B hE'f hL0f hE'L hrgE'.rep hi0
  have hiE := irrInfDown B hEf hL0f (hEE'.trans hE'L) hrgE.rep hi0
  obtain ⟨Fav', hfa', hE'fa, hsfa', hfr'⟩ := B.frattiniAvoid p n E' hE'f ρ hrgE'.rep
  obtain ⟨M, hMf, hFM, hsM⟩ := ((B.gal.1 E Fav').2.2.2 hfa' (hEE'.trans hE'fa)).2.2.2
  have hcE := hU p n ι μ F E ρ hFn hEn hFE hc
  obtain ⟨L', hL'c, hch', hd', π, w, hm, hw, -⟩ :=
    hPA p n E ι μ ρ M hEc (fun z hz' => hFE (hz z hz')) hn hrgE hiE hcE hMf ((hEE'.trans hE'fa).trans hFM) hsM
  have hL'f : IsFiniteOverRat L' := by obtain ⟨_, _⟩ := hL'c; infer_instance
  have hL'n : Nice L' := ((B.cm.2.2.2.2 L' hL'f).2.2.1.1 hL'c).1
  have hEL' := chainLe hch'
  have hE'M := hE'fa.trans hFM
  have hdj := disjStep B hE'f hL'f hMf hEE' hE'M hEL' hsM hd'
  have hdj' : (L' ⊔ E') ⊓ Fav' = E' :=
    le_antisymm ((inf_le_inf_left _ hFM).trans hdj.le) (le_inf le_sup_right hE'fa)
  have hsupf := finSup B hL'f hE'f
  have hiS : IrrInf (L' ⊔ E') ρ := frattini_irreducible_cyclotomic_of_image_eq hiE' (hfr' (L' ⊔ E') hsupf le_sup_right hdj') le_sup_right
  have hd2 : L' ⊓ E' = E := le_antisymm ((inf_le_inf_left L' hE'M).trans hd'.le) (le_inf hEL' hEE')
  exact t p ι b hG E E' L' n μ ρ hEn hE'n hL'n hEE' hEL' hst hd2 hrgE.rep hrgE.unr (irrOfInf hiS)
    (fun j => (hrgE.reg j).1) (hP p n ι μ E ρ hEc hrgE.rep hcE) hA ⟨π, w, hm, hw⟩

theorem descOf (B : Basic) (H : Hodge) (Lw : W.Laws) (t : W.TwoStep) : W.Desc := by
  intro kd b 𝒞 hG hU hP hPA p n _ F ι μ ρ hF hz hn hrg hi hc
  obtain ⟨_, _⟩ := id hF
  have hFf : IsFiniteOverRat F := inferInstance
  have hFn : Nice F := (B.cm.2.2.2.2 F hFf).2.2.1.1 hF |>.1
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    exact Lw.char F hFn p ι μ ρ (geometric_deRham_of_regular hrg)
  obtain ⟨Fav, hfa, hFfa, hsfa, hfr⟩ := B.frattiniAvoid p n F hFf ρ hrg.rep
  obtain ⟨L0, hL0, hch, hd, π, w, hm, hw, -⟩ := hPA p n F ι μ ρ Fav hF hz h2 hrg hi hc hfa hFfa hsfa
  have hL0f : IsFiniteOverRat L0 := by obtain ⟨_, _⟩ := hL0; infer_instance
  have hi0 : IrrInf L0 ρ := frattini_irreducible_cyclotomic_of_image_eq hi (hfr L0 hL0f (chainLe hch) hd) (chainLe hch)
  have key : ∀ E, GalChain E L0 → F ≤ E → W.Aut E ι μ ρ := by
    intro E hE
    induction hE using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => ⟨π, w, hm, hw⟩
    | head hr hrest ih =>
      intro hFE
      exact descStep B H Lw t hG hU hP hPA hF hz h2 hrg hc hL0 hi0 hFE hr.1 (chainLe hrest) hr.2 (ih (hFE.trans hr.1))
  exact key F hch le_rfl

end ExtensionStableClasses
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St

theorem World.twoStep (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (c : W.Cusp) (pn : W.Pin) :
    W.TwoStep :=
  ExtensionStableClasses.twoStepOf B L K c pn

theorem World.desc (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (t : W.TwoStep) : W.Desc :=
  ExtensionStableClasses.descOf B H L t

theorem clsUp (B : Basic) : World.ClsUp :=
  ⟨ExtensionStableClasses.clsPolUp, ExtensionStableClasses.clsPolPol, ExtensionStableClasses.clsAllUp, ExtensionStableClasses.clsExtUp, ExtensionStableClasses.clsSymUp⟩

end RegularReciprocity

end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereUntwisting
open St World

theorem pigeon {C : Type} {N c M : ℕ} (S : Multiset C) (s : Fin (N + 1) → C) (hs : ∀ j, j ≠ 0 → s j ∈ S) (hc : S.card ≤ c)
    (hN : c * M < N) : ∃ t ∈ S, ∃ J : Finset (Fin (N + 1)), M < J.card ∧ ∀ j ∈ J, j ≠ 0 ∧ s j = t := by
  have h1 : S.toFinset.card * M < (Finset.univ.erase (0 : Fin (N + 1))).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le S).trans hc)) hN
  obtain ⟨t, ht, h⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := s)
    (fun j hj => Multiset.mem_toFinset.2 (hs j (Finset.ne_of_mem_erase hj))) h1
  exact ⟨t, Multiset.mem_toFinset.1 ht, _, h, fun j hj =>
    ⟨Finset.ne_of_mem_erase (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩⟩

theorem pigeon' {C I : Type} (E : Multiset C) (F : I → Multiset C) (o : C) (J : Finset I) (hJ : E.card < J.card)
    (hd : ∀ i j, i ≠ j → ∀ t ∈ F i, t ∈ F j → t = o) : ∃ j ∈ J, ∀ t ∈ E, t ∈ F j → t = o := by
  by_contra h
  push Not at h
  have : Nonempty C := ⟨o⟩
  choose! t h1 h2 h3 using h
  have := Finset.card_le_card_of_injOn (s := J) (t := E.toFinset) t
    (fun j hj => by simpa using h1 j hj) (fun i hi j hj hij => by
      by_contra hne
      exact h3 i hi (hd i j hne _ (h2 i hi) (hij ▸ h2 j hj)))
  have := Multiset.toFinset_card_le E
  omega

variable {W : World} {k : Fld}

theorem count_main (B : Basic) (L : W.Laws) (K : W.Calc) (hk : Nice k) {n N : ℕ} {a : Fin (N + 1) → ℕ}
    {α β δ : Fin (N + 1) → W.C k} {S : Fin (N + 1) → W.I k} {w : ℤ} {u : Fin (N + 1) → ℤ} (hn : 0 < n)
    (hN : (a 0) ^ 2 * (n * (a 0) ^ 2) ^ 2 < N) (ha : ∀ j, W.rk (α j) = a j) (hb : ∀ j, W.rk (β j) = n * a j)
    (hd : ∀ j, W.rk (δ j) = a j) (hα : ∀ j, Alg {α j} (u j)) (hδ : ∀ j, IsSatakeDual (W := W) {α j} {δ j})
    (hS : ∀ j, IsSatakeTensor₂ {β j} {δ j} (S j)) (hS0 : Alg (S 0) w) (h1 : ∀ j, j ≠ 0 → ip (S 0) (S j) = 1)
    (h2 : ∀ i j, i ≠ j → ∀ V, IsSatakeTensor₂ {α i} {α j} V → ip V V = 1) :
    ∃ s j, (S 0).count s = 1 ∧ (S j).count s = 1 ∧ (∀ t ∈ S 0, t ∈ S j → t = s) ∧ IsSatakeTensor₂ (W := W) {s} {α j} {β j} := by
  have apos : ∀ j, 0 < a j := fun j => ha j ▸ (L.bas k hk _).1
  have tα : ∀ j, IsTemperedAlmostEverywhere₂ (W := W) {α j} := fun j => tempered_of_algebraic K hk (hα j)
  have tenα : ∀ (t : W.C k) j, ∃ T, IsSatakeTensor₂ {t} {α j} T ∧ ip T {β j} = (S j).count t := fun t j => by
    obtain ⟨T, hT⟩ := L.ten k hk {α j} {t} (tα j)
    exact ⟨T, isTensor_symm hT, by rw [innerProduct_tensor_adjoint K hk (isTensor_symm hT) (hδ j) (hS j), innerProduct_singleton_left]⟩
  have r0 : rank (S 0) = n * a 0 ^ 2 := by rw [rank_of_isTensor K hk (hS 0), rank_one, rank_one, hb, hd]; ring
  have big : ∀ t ∈ S 0, n ≤ W.rk t := fun t ht => by
    obtain ⟨T, hT, h⟩ := tenα t 0
    rw [innerProduct_comm K hk, innerProduct_singleton_left] at h
    have : β 0 ∈ T := Multiset.count_pos.1 (h ▸ Multiset.count_pos.2 ht)
    have := rk_le this
    rw [rank_of_isTensor K hk hT, rank_one, rank_one, hb, ha] at this
    exact Nat.le_of_mul_le_mul_right this (apos 0)
  have c0 : (S 0).card ≤ a 0 ^ 2 := by
    have := card_mul_le big
    rw [r0, mul_comm n] at this
    exact Nat.le_of_mul_le_mul_right this hn
  have h3 : ∀ j, j ≠ 0 → ∃ s, (S 0).count s = 1 ∧ (S j).count s = 1 ∧ ∀ t ∈ S 0, t ∈ S j → t = s :=
    fun j hj => exists_unique_common_of_ip_eq_one K hk (h1 j hj)
  have : Nonempty (W.C k) := ⟨α 0⟩
  choose! sj e1 e2 e3 using h3
  obtain ⟨s, hs, J, hJ, hsJ⟩ := pigeon (S 0) sj (fun j hj => Multiset.count_pos.1 (by rw [e1 j hj]; omega)) c0 hN
  obtain ⟨s', r', d', -⟩ := exists_cuspidal_isSatakeDual L hk s
  obtain ⟨E, hE⟩ := L.ten k hk {s} {s'} (tempered_of_algebraic K hk (alg_mem hS0 hs))
  have cE : E.card ≤ (n * a 0 ^ 2) ^ 2 := by
    have := card_mul_le (A := E) (n := 1) fun t _ => (L.bas k hk t).1
    rw [rank_of_isTensor K hk hE, rank_one, rank_one, r', mul_one, ← sq] at this
    exact this.trans (Nat.pow_le_pow_left (r0 ▸ rk_le hs) 2)
  obtain ⟨o, ho⟩ := triv B L hk
  choose F hF using fun j => L.ten k hk {α j} {δ j} (tα j)
  have oF : ∀ j, (F j).count o = 1 := fun j => count_triv K hk ho (hδ j) (hF j)
  obtain ⟨j, hj, hjE⟩ := pigeon' E F o J (lt_of_le_of_lt cE hJ) fun i j hij t hi hj => by
    obtain ⟨V, hV⟩ := L.ten k hk {α i} {α j} (tα i)
    have := ip_isTen_eq_of_isSatakeDual L hk (hF i) (hF j) (isSatakeDual_symm (hδ i)) (isSatakeDual_symm (hδ j)) hV (isTensor_symm hV)
    rw [h2 i j hij V hV] at this
    obtain ⟨x, -, -, hx⟩ := exists_unique_common_of_ip_eq_one K hk this
    rw [hx t hi hj, hx o (Multiset.count_pos.1 (by rw [oF]; omega)) (Multiset.count_pos.1 (by rw [oF]; omega))]
  obtain ⟨hj0, rfl⟩ := hsJ j hj
  obtain ⟨T, hT, hTβ⟩ := tenα (sj j) j
  have e4 := ip_isTen_eq_of_isSatakeDual L hk hE (hF j) (isSatakeDual_symm d') (isSatakeDual_symm (hδ j)) hT (isTensor_symm hT)
  rw [ip_eq_one_of_unique_common (count_triv K hk ho d' hE) (oF j) hjE] at e4
  rw [e2 j hj0, innerProduct_comm K hk, innerProduct_singleton_left] at hTβ
  have hβT : β j ∈ T := Multiset.count_pos.1 (by omega)
  obtain ⟨π, rfl⟩ := ((K.a k hk).1 T).2.2.1 (by rintro rfl; simp at hβT) e4.symm
  rw [← Multiset.mem_singleton.1 hβT] at hT
  exact ⟨sj j, j, e1 j hj0, e2 j hj0, e3 j hj0, hT⟩

end RegularReciprocity.AlmostEverywhereUntwisting
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St AlmostEverywhereUntwisting

theorem World.unTen (W : World) (B : Basic) (L : W.Laws) (K : W.Calc) (c : W.Cusp) : W.Untensoring := by
  intro p _ ι b hG k n N a ρ A R α β w u hk hn hN hρ hρu hρp H H1 H2
  choose hA hAu hAs hR hα aα pα hβ aβ rβ using H
  have hF := nice_fin hk
  have oR := fun j => ((B.ops p n k ρ hF hρ).1 _ (A j) (hA j)).2 (R j) (hR j)
  have rR := fun j => (oR j).1
  have tR := fun j => (oR j).2.1
  have uR := fun j => (oR j).2.2 hρu (hAu j)
  have ha : ∀ j, W.rk (α j) = a j := fun j => by rw [← rank_one, isobaric_rank_eq_of_matches K hk (hA j) (hAu j) (hα j)]
  have hb : ∀ j, W.rk (β j) = n * a j := fun j => by rw [← rank_one, isobaric_rank_eq_of_matches K hk (rR j) (uR j) (hβ j)]
  have apos : ∀ j, 0 < a j := fun j => ha j ▸ (L.bas k hk _).1
  have pA := fun j => polIf_of B K hk (hA j) (hα j) (pα j)
  choose δ hd hδ aδ using fun j => exists_cuspidal_isSatakeDual L hk (α j)
  choose S hS using fun j => L.ten k hk {β j} {δ j} (tempered_of_algebraic K hk (aβ j))
  have aS : ∀ j, World.Alg (S j) w := fun j => by
    have := alg_add_of_isTen L hk (hS j) (aβ j) (aδ j _ (aα j))
    rwa [add_neg_cancel_right] at this
  have h1 : ∀ j, j ≠ 0 → World.ip (S 0) (S j) = 1 := fun j hj => by
    obtain ⟨U, hU⟩ := L.ten k hk {β 0} {α j} (tempered_of_algebraic K hk (aβ 0))
    obtain ⟨τ, -, g2, g3, g4, g5⟩ := exists_tensor_rep_matches B K hk (rR 0) (uR 0) (hβ 0) (hA j) (hAu j) (hα j)
    obtain ⟨τ', -, g2', g3', g4', g5'⟩ := exists_tensor_rep_matches B K hk (rR j) (uR j) (hβ j) (hA 0) (hAu 0) (hα 0)
    have hU' : World.IsSatakeTensor₂ {β j} {α 0} U := by
      rw [g5', add_right_comm]
      refine (matches_iff_trace_eq K hk g2 g3 ((g5 U).1 hU) g2' g3').2 fun g hg => ?_
      rw [g4 g hg, g4' g hg, tR 0 g hg, tR j g hg, mul_right_comm]
    rw [ip_isTen_eq_of_isSatakeDual L hk (hS 0) (hS j) (isSatakeDual_symm (hδ 0)) (isSatakeDual_symm (hδ j)) hU hU']
    exact innerProduct_tensor_self_eq_one B L K c hk hG (rR 0) (uR 0) (hβ 0) (hA j) (hAu j) (hα j) (aβ 0) (aα j)
      (polIf_mul B hk hρp (pA 0) (tR 0)) (pA j) (Nat.mul_pos hn (apos 0)) (apos j) (H1 j hj).1
      (fun e => by rw [infinityType_singleton_eq_inf, infinityType_singleton_eq_inf]; exact (H1 j hj).2 e) hU
  obtain ⟨s, j, e1, e2, e3, hT⟩ := count_main B L K hk hn hN ha hb (fun j => (hd j).trans (ha j)) aα hδ hS (aS 0) h1
    fun i j hij V hV => innerProduct_tensor_self_eq_one B L K c hk hG (hA i) (hAu i) (hα i) (hA j) (hAu j) (hα j) (aα i) (aα j) (pA i) (pA j)
      (apos i) (apos j) (H2 i j hij).1 (fun e => by rw [infinityType_singleton_eq_inf, infinityType_singleton_eq_inf]; exact (H2 i j hij).2 e) hV
  have rs : W.rk s = n := by
    have := rank_of_isTensor K hk hT
    rw [rank_one, rank_one, rank_one, ha, hb] at this
    exact (Nat.eq_of_mul_eq_mul_right (apos j) this).symm
  have as : World.Alg {s} w := alg_mem (aS 0) (Multiset.count_pos.1 (by omega))
  have gs : World.Reg (W := W) {s} := fun e => by
    have := rβ j e
    rw [L.tensorInfinityType₂ k hk _ _ _ hT e] at this
    refine nodup_left this fun h0 => ?_
    have h := ((K.a k hk).1 {α j}).2.1 e
    rw [h0, rank_one, ha] at h
    exact (apos j).ne (by simpa using h)
  have ps : World.IsPolarisedIf (W := W) b {s} := fun hb => by
    obtain ⟨w', η, hη, hp⟩ := hρp hb
    have : ∀ i, World.IsConjugateSelfDualTwist (S i) η := fun i => by
      obtain ⟨η', hη', hp'⟩ := pα i hb
      exact polarised_tensor_dual B L K hk hn (apos i) hη hη' hp (hA i) (hAu i) (rR i) (uR i) (tR i) (hα i) (hβ i) hp' (hδ i) (hS i)
        (tempered_of_algebraic K hk (aS i))
    exact ⟨η, hη, polarised_of_unique_common_member B L K hk hη (this 0) (this j) e1 e2 e3⟩
  obtain ⟨r, r1, -, r2, r3⟩ := hG k hk p ι s w n rs as gs ps
  obtain ⟨τ, -, g2, g3, g4, g5⟩ := exists_tensor_rep_matches B K hk r1 r2 r3 (hA j) (hAu j) (hα j)
  have e4 := (matches_iff_trace_eq K hk (rR j) (uR j) (hβ j) g2 g3).1 ((g5 _).1 hT)
  have e5 := (B.tw p n k ρ r hF hρ r1).2 _ (A j) (apos j) (hA j) (hAs j) fun g hg => by
    rw [← tR j g hg, ← e4 g hg, g4 g hg]
  have ms : World.FrobeniusSatakeMatch ι {s} w ρ := (matches_iff_trace_eq K hk r1 r2 r3 hρ hρu).2 e5
  refine ⟨s, ms, as, gs, ps, fun i => ?_⟩
  have hi := (((K.m k hk p ι n {s} w ρ hρ hρu).2 ms).2.2.2.2.1 _ {α i} {β i} (u i) (A i) (R i) (hA i) (hAu i) (hα i) (hR i)).2 (hβ i)
  refine ⟨hi, fun e => ?_⟩
  have := L.tensorInfinityType₂ k hk _ _ _ hi e
  rw [infinityType_singleton_eq_inf, infinityType_singleton_eq_inf, infinityType_singleton_eq_inf] at this
  exact this.symm

end RegularReciprocity
end

end
