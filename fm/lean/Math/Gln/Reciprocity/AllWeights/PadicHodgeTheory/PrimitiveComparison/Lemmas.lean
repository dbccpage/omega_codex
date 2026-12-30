import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.MaximalRings
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.LinearAlgebra
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Main

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Abelian PadicHodge PerfectRingCohomology TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Max

section

variable {C : Type 1} [Category.{0} C] {R S : Type} [CommRing R] [CommRing S]

def quo (F : C ⥤ ModuleCat.{0} S) (x : S) : F ⟶ F ⋙ qf (Ideal.span {x}) where
  app c := ModuleCat.ofHom (Ideal.span {x} • ⊤ : Submodule S (F.obj c)).mkQ
  naturality _ _ _ := rfl

theorem quo_eq_zero (F : C ⥤ ModuleCat.{0} S) (x : S) (c : C) (y : F.obj c) : (quo F x).app c y = 0 ↔ ∃ z, x • z = y :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_smul_top x y)

theorem shortExact_smul_quotient (F : C ⥤ ModuleCat.{0} S) (x : S) (reg : ∀ c (y : F.obj c), x • y = 0 → y = 0) : FunctorShortExact (x • 𝟙 F) (quo F x) where
  inj c := (injective_iff_map_eq_zero ((x • 𝟙 F : F ⟶ F).app c).hom).2 (reg c)
  ex c y := quo_eq_zero F x c y
  surj _ := Submodule.mkQ_surjective _

theorem div_of_rel (σ : R →+* S) (E : C ⥤ ModuleCat.{0} R) (F : C ⥤ ModuleCat.{0} S) (x : S)
    (reg : ∀ c (y : F.obj c), x • y = 0 → y = 0) (r : ∀ c, E.obj c → F.obj c → Prop) (tot : ∀ c a, ∃ m, r c a m)
    (add : ∀ c a m a' m', r c a m → r c a' m' → r c (a + a') (m + m')) (smul : ∀ c (s : R) a m, r c a m → r c (s • a) (σ s • m))
    (nat : ∀ {c c'} (u : c ⟶ c') a m, r c a m → r c' (E.map u a) (F.map u m)) (zero : ∀ c m, r c 0 m → ∃ z, x • z = m)
    {P L : Fab C} (u : L ⟶ (ab R).obj E) (w : L ⟶ (ab S).obj F) (e : ∀ c l, r c (u.app c l).down (w.app c l).down)
    {i : ℕ} (y : Ext.{2} P L i) (b : R) (hb : b • (show FunctorExtGroup P E i from y.comp (Ext.mk₀ u) (add_zero i)) = 0) :
    ∃ z : FunctorExtGroup P F i, σ b • (show FunctorExtGroup P F i from y.comp (Ext.mk₀ w) (add_zero i)) = x • z := by
  choose t ht using tot
  have key : ∀ c a m, r c a m → (quo F x).app c (t c a) = (quo F x).app c m := fun c a m h => by
    have h1 := add c _ _ _ _ (ht c a) (smul c (-1) a m h)
    rw [map_neg, map_one, neg_one_smul, neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] at h1
    rw [← sub_eq_zero, ← map_sub]
    exact (quo_eq_zero F x c _).2 (zero c _ h1)
  let v : ∀ c, E.obj c →ₛₗ[σ] (F ⋙ qf (Ideal.span {x})).obj c := fun c =>
    { toFun a := (quo F x).app c (t c a)
      map_add' a a' := (key c _ _ (add c _ _ _ _ (ht c a) (ht c a'))).trans (map_add _ _ _)
      map_smul' s a := (key c _ _ (smul c s _ _ (ht c a))).trans (map_smul ((quo F x).app c).hom _ _) }
  have hv : ∀ {c c'} (g : c ⟶ c') a, v c' (E.map g a) = (F ⋙ qf (Ideal.span {x})).map g (v c a) :=
    fun g a => key _ _ _ (nat g _ _ (ht _ a))
  have sq : u ≫ semiMk v hv = w ≫ (ab S).map (quo F x) := by
    ext c l
    exact congrArg ULift.up (key c _ _ (e c l))
  have h1 : FunctorExtGroup.semilinearMap₂ (P := P) (q := i) _ (semiMk_semi v hv) (y.comp (Ext.mk₀ u) (add_zero i)) =
      FunctorExtGroup.map (P := P) (quo F x) (y.comp (Ext.mk₀ w) (add_zero i)) :=
    (post_post y _ _).trans ((congrArg (fun g => y.comp (Ext.mk₀ g) (add_zero i)) sq).trans (post_post y _ _).symm)
  have h2 := congrArg (FunctorExtGroup.semilinearMap₂ (P := P) (q := i) _ (semiMk_semi v hv)) hb
  rw [map_zero, LinearMap.map_smulₛₗ] at h2
  obtain ⟨z, hz⟩ := (FunctorExtGroup.ex₂ (shortExact_smul_quotient F x reg) P i (σ b • (show FunctorExtGroup P F i from y.comp (Ext.mk₀ w) (add_zero i)))).1
    ((map_smul _ _ _).trans ((congrArg (σ b • ·) h1.symm).trans h2))
  exact ⟨z, hz.symm⟩

end

variable {p : ℕ} [Fact p.Prime]

theorem base (ι : ℤ_[p] →+* PadicComplexIntegers₃ p) (h : ∀ a, (ι a : ℂ_[p]) = (algebraMap ℤ_[p] (Qp p) a : Qp p)) (fix : ∀ g, g ∈ Fix ι) : Base ι where
  dom := inferInstance
  dvr := ⟨inferInstance, inferInstance⟩
  inj a b e := algebraMap_padicInt_padicAlgCl_injective ((algebraMap (Qp p) ℂ_[p]).injective
    ((h a).symm.trans ((congrArg Subtype.val e).trans (h b))))
  loc := padicInt_isUnit_of_isUnit_map Fact.out ι
  fin := finite_padicInt_quotient_span_p
  alg a := ⟨_, h a⟩
  op := by
    rw [Set.eq_univ_of_forall (s := (Fix ι : Set (Γ p))) fix]
    exact isOpen_univ

def wq (B : Pf p) (n : ℕ) : WittVector p B.T →+* B.AmaxModPow n := (B.mq n).toRingHom.comp (algebraMap _ B.M)

theorem wq_eq_mq_algebraMap (B : Pf p) (n : ℕ) (t : WittVector p B.T) : wq B n t = B.mq n (algebraMap _ B.M t) := rfl

theorem wq_map_mul_eq_smul (B : Pf p) (n : ℕ) (s : Ainf p) (t : WittVector p B.T) :
    wq B n (WittVector.map B.s s * t) = algebraMap (Ainf p) (AmaxRing p) s • wq B n t := by
  have h : algebraMap (AmaxRing p) B.M (algebraMap (Ainf p) (AmaxRing p) s) = algebraMap _ B.M (WittVector.map B.s s) := Q.amaxMap_algebraMap B.perfectStructureMap s
  rw [wq_eq_mq_algebraMap, wq_eq_mq_algebraMap, ← map_smul, Algebra.smul_def, h, map_mul]

theorem wq_map_naturality {B B' : Pf p} (u : B ⟶ B') (n : ℕ) (t : WittVector p B.T) :
    wq B' n (WittVector.map u.f t) = Pf.Mqm u n (wq B n t) := by
  rw [wq_eq_mq_algebraMap, wq_eq_mq_algebraMap, Pf.amaxQuotientMap_mk, Q.amaxMap_algebraMap]

theorem exists_pow_smul_eq_wq_of_mem_ker_pow_sup (c : PerfectTestObject p) (k n : ℕ) (x : AmaxRing p) (hx : (p : AmaxRing p) * x = algebraMap (Ainf p) (AmaxRing p) (xi p)) (t : WittVector p c.T)
    (h : t ∈ RingHom.ker c.θ ^ k ⊔ Ideal.span {(p : WittVector p c.T) ^ n}) : ∃ z, x ^ k • z = wq c.toPf n t := by
  rw [c.ker, Ideal.span_singleton_pow, ← Ideal.span_insert, Ideal.mem_span_pair] at h
  obtain ⟨a, b, rfl⟩ := h
  have h0 : wq c.toPf n (b * (p : WittVector p c.T) ^ n) = 0 := by
    rw [wq_eq_mq_algebraMap, G.amaxModPow_mk_eq_zero_iff, map_mul, map_pow, map_natCast]
    exact dvd_mul_left _ _
  refine ⟨(p : AmaxRing p) ^ k • wq c.toPf n a, ?_⟩
  rw [map_add, h0, add_zero, mul_comm a, ← map_pow, wq_map_mul_eq_smul, map_pow, ← hx, smul_smul, mul_pow, mul_comm]

theorem exists_lift (c : PerfectTestObject p) (n : ℕ) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) {S : Type} [CommRing S]
    (π : WittVector p c.T →+* S) : ∃ t, π t = c.lc π (fun a : ZMod (p ^ n) => (a.val : S)) φ ∧ wq c.toPf n t = Q.uc c n φ := by
  have h : ∀ {S : Type} [CommRing S] (π : WittVector p c.T →+* S) q, c.Near π q
      (π (c.lc (RingHom.id _) (fun a : ZMod (p ^ n) => (a.val : WittVector p c.T)) φ)) ((φ q).val : S) := fun π q => by
    obtain ⟨e, h1, h2, h3⟩ := PerfectTestObject.lc_spec (RingHom.id _) (fun a : ZMod (p ^ n) => (a.val : WittVector p c.T)) φ q
    refine ⟨e, h1, h2, ?_⟩
    have := congrArg π h3
    rwa [RingHom.id_apply, map_mul, map_mul, map_natCast] at this
  refine ⟨_, (PerfectTestObject.lc_eq (h π)).symm, ?_⟩
  rw [wq_eq_mq_algebraMap, Q.uc_eq_mq_lcM_tl, Q.locallyConstantToAmax_eq]
  refine congrArg _ (PerfectTestObject.lc_eq fun q => ?_).symm
  rw [show Q.tl c φ q = ((φ q).val : ℤ) from rfl, map_natCast]
  exact h _ q

theorem mem_of_div {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : AlgebraicGeometry.Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {d : ℕ}
    (hι : Base ι) (sp : UnitarySimilitudeShimura.SP d f) (i : ℕ) : ∃ e : ℕ, ∀ (n c : ℕ) (y : Q.LL (pt ι f) i n),
      (∀ j : ℕ, (p : ℤ_[p]) ^ j • y = 0 → n ≤ j + c) → ∀ (b : Ainf p) (x : AmaxRing p) (z : Q.MM (pt ι f) i n),
      algebraMap (Ainf p) (AmaxRing p) b • (Q.uD (pt ι f)).U i n y = x • z →
      algebraMap (Ainf p) (AmaxRing p) (mu1 p ^ e * ((p : Ainf p) ^ c * b)) ∈ Ideal.span {x, (p : AmaxRing p) ^ n} := by
  obtain ⟨e, he⟩ := Q.iso_of (Q.uD (pt ι f)) (Q.primitiveComparisonModP_holds p ι f d hι sp (almostFiniteness_holds p) _ (Q.U1_holds_uD _)) i
  refine ⟨e * 2, fun n c y h b x z hz => ?_⟩
  obtain ⟨a, ha, iso⟩ := he n
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, pow_mul]
  rw [← ha] at hz
  letI := Q.algebraPadicIntAmax (p := p)
  exact mem_of_isoUp (Q.zModPow_cohomology_p_pow_smul _ i n) a iso.1 iso.2 y h _ x z hz

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Max
