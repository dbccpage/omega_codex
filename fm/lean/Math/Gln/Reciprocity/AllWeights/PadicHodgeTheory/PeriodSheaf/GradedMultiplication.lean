import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CompletedStructureSheaf
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.Defs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.WittVectorElements

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Graded

variable {p : ℕ} [Fact p.Prime]

theorem fil_zero (k n : ℕ) (c : PerfectTestObject p) : (fil p k n 0).W c = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := WittIdealKerThetaPowSupPPow c k n) x
  exact Ideal.mem_map_of_mem (AA.mk c k n) (by rw [pow_zero, Ideal.one_eq_top]; trivial)

theorem fil_le (k n j : ℕ) (c : PerfectTestObject p) : (fil p k n (j + 1)).W c ≤ (fil p k n j).W c :=
  fun _ hx => Ideal.map_mono (f := AA.mk c k n) (Ideal.pow_le_pow_right j.le_succ) hx

theorem fil_last (k n : ℕ) (c : PerfectTestObject p) : (fil p k n k).W c = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective (AA.mk c k n) Ideal.Quotient.mk_surjective).1 hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left hy)

theorem σ_mu_pow (g : Γ p) (n j : ℕ) : ∃ a b : Ainf p,
    (AinfSetting p).c g j * mu p ^ j - σA g (mu p) ^ j = xi p ^ (j + 1) * a + (p : Ainf p) ^ n * b := by
  obtain ⟨a, b, h⟩ := σ_mu g n
  obtain ⟨v, -, -, hv, -⟩ := exists_v (p := p)
  rw [Setting.c, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  generalize σA g (mu p) = s at h
  rw [hv] at h ⊢
  exact pow_cong h j

theorem sq_map {X : Site p} {K : Coef X} (U V : K.Sub) {c c' : X.C} (u : c ⟶ c') (x : U.W c) (y : U.W c') (e : K.F.map u x.1 = y.1) :
    (Coef.sq U V).F.map u (Submodule.Quotient.mk (p := (V.W c).submoduleOf (U.W c)) x) =
      Submodule.Quotient.mk (p := (V.W c').submoduleOf (U.W c')) y :=
  congrArg (Submodule.Quotient.mk (p := (V.W c').submoduleOf (U.W c'))) (Subtype.ext e)

theorem sq_a {X : Site p} {K : Coef X} (U V : K.Sub) (g : Γ p) (c : X.C) (x : U.W ((X.tw g).obj c)) (y : U.W c)
    (e : K.a g c x.1 = y.1) :
    (Coef.sq U V).a g c (Submodule.Quotient.mk (p := (V.W ((X.tw g).obj c)).submoduleOf (U.W _)) x) =
      Submodule.Quotient.mk (p := (V.W c).submoduleOf (U.W c)) y :=
  congrArg (Submodule.Quotient.mk (p := (V.W c).submoduleOf (U.W c))) (Subtype.ext e)

theorem exists_hom {X : Site p} (K K' : Coef X) (j : ℤ) (e : ℕ) (f : ∀ c, K.F.obj c →ₗ[Ainf p] K'.F.obj c)
    (h₁ : ∀ c c' (u : c ⟶ c') x, f c' (K.F.map u x) = K'.F.map u (f c x))
    (h₂ : ∀ g c x, f c ((AinfSetting p).c g j • K.a g c x) = K'.a g c (f ((X.tw g).obj c) x)) (h₃ : ∀ c, DeRhamComparison.IsoUp p e (f c)) :
    ∃ m : (K.twist j).Hom K', ∀ c, DeRhamComparison.IsoUp p e (m.u.app c).hom :=
  ⟨⟨⟨fun c => ModuleCat.ofHom (f c), fun c c' u => ModuleCat.hom_ext (LinearMap.ext (h₁ c c' u))⟩, h₂⟩, h₃⟩

variable (c : PerfectTestObject p) (k n j : ℕ)

theorem mem_wittIdealKerThetaPowSupPPow (x : WittVector p c.T) :
    x ∈ WittIdealKerThetaPowSupPPow c k n ↔ ∃ a b, x = WittVector.map c.s (xi p) ^ k * a + (p : WittVector p c.T) ^ n * b := by
  rw [WittIdealKerThetaPowSupPPow, c.ker, Ideal.span_singleton_pow, ← Ideal.span_insert, Ideal.mem_span_pair]
  exact exists₂_congr fun a b => by rw [eq_comm, mul_comm a, mul_comm b]

def pr : WittVector p c.T →+* TestRingModPrimePow c n := (TestRingModPrimePow.mk c n).comp c.θ

theorem wittProj_surjective : Function.Surjective (pr c n) := Ideal.Quotient.mk_surjective.comp c.surj

theorem wittProj_eq_zero_iff (x : WittVector p c.T) : pr c n x = 0 ↔
    ∃ a b, x = WittVector.map c.s (xi p) * a + (p : WittVector p c.T) ^ n * b := by
  refine Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_span_singleton.trans ⟨?_, ?_⟩)
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := c.surj b
    have : x - (p : WittVector p c.T) ^ n * b ∈ RingHom.ker c.θ := by
      rw [RingHom.mem_ker, map_sub, hb, map_mul, map_pow, map_natCast, sub_self]
    rw [c.ker, Ideal.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, b, sub_eq_iff_eq_add.1 ha⟩
  · rintro ⟨a, b, rfl⟩
    have : c.θ (WittVector.map c.s (xi p)) = 0 := by
      rw [← RingHom.mem_ker, c.ker]; exact Ideal.mem_span_singleton_self _
    rw [map_add, map_mul, this, zero_mul, zero_add, map_mul, map_pow, map_natCast]
    exact dvd_mul_right _ _

theorem smul_wittProj (r : Ainf p) (y : WittVector p c.T) : r • pr c n y = pr c n (WittVector.map c.s r * y) := by
  rw [map_mul, Algebra.smul_def]
  exact congrArg (fun a => TestRingModPrimePow.mk c n a * pr c n y) (RingHom.congr_fun c.ho r)

abbrev Q : Type := (fil p k n j).W c ⧸ ((fil p k n (j + 1)).W c).submoduleOf ((fil p k n j).W c)

def gr (y : WittVector p c.T) (hy : y ∈ RingHom.ker c.θ ^ j) : Q c k n j :=
  Submodule.Quotient.mk ⟨AA.mk c k n y, mem_kerThetaPowFiltration.2 ⟨y, hy, rfl⟩⟩

theorem gr_surj (x : Q c k n j) : ∃ y hy, gr c k n j y hy = x := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, hy, rfl⟩ := mem_kerThetaPowFiltration.1 hx
  exact ⟨y, hy, rfl⟩

theorem gr_smul (r : Ainf p) (y) (hy) :
    r • gr c k n j y hy = gr c k n j (WittVector.map c.s r * y) (Ideal.mul_mem_left _ _ hy) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (map_mul (AA.mk c k n) _ _).symm)

theorem gr_add (y y') (hy hy') : gr c k n j y hy + gr c k n j y' hy' = gr c k n j (y + y') (add_mem hy hy') :=
  congrArg Submodule.Quotient.mk (Subtype.ext (map_add (AA.mk c k n) _ _).symm)

theorem gr_map {c c' : PerfectTestObject p} (a : c ⟶ c') (y) (hy) : (Coef.sq (fil p k n j) (fil p k n (j + 1))).F.map a (gr c k n j y hy) =
    gr c' k n j (WittVector.map a.f.f y) (ker_pow_le a j hy) :=
  sq_map (fil p k n j) (fil p k n (j + 1)) a _ _ (AA.map_mk a k n y)

theorem gr_tw (g : Γ p) (y : WittVector p c.T) (hy hy') :
    (Coef.sq (fil p k n j) (fil p k n (j + 1))).a g c (gr (c.tw g) k n j y hy) = gr c k n j y hy' :=
  sq_a (fil p k n j) (fil p k n (j + 1)) g c _ _ (AA.tw_mk g c k n y)

theorem twist_wittProj (g : Γ p) (y : WittVector p c.T) : TestRingModPrimePow.tw g c n (pr (c.tw g) n y) = pr c n y := rfl

theorem mu_mem (y : WittVector p c.T) : WittVector.map c.s (mu p) ^ j * y ∈ RingHom.ker c.θ ^ j := by
  obtain ⟨v, -, -, hv, -⟩ := exists_v_pow c j
  exact (mem_pow c j _).2 (Dvd.dvd.mul_right ⟨v, hv⟩ _)

variable {k j} (h : j < k)
include h

theorem gr_eq (y y') (hy hy') : gr c k n j y hy = gr c k n j y' hy' ↔
    ∃ a b, y - y' = WittVector.map c.s (xi p) ^ (j + 1) * a + (p : WittVector p c.T) ^ n * b := by
  refine (Submodule.Quotient.eq _).trans (Iff.trans ?_ (mem_wittIdealKerThetaPowSupPPow c (j + 1) n _))
  refine (Ideal.mem_quotient_iff_mem_sup (I := WittIdealKerThetaPowSupPPow c k n) (J := RingHom.ker c.θ ^ (j + 1)) (x := y - y')).trans ?_
  rw [WittIdealKerThetaPowSupPPow, ← sup_assoc, (sup_eq_left (a := RingHom.ker c.θ ^ (j + 1))).2 (Ideal.pow_le_pow_right h), WittIdealKerThetaPowSupPPow]

theorem gr_congr {y y'} (e : pr c n y = pr c n y') : gr c k n j _ (mu_mem c j y) = gr c k n j _ (mu_mem c j y') := by
  obtain ⟨a, b, hab⟩ := (wittProj_eq_zero_iff c n (y - y')).1 (by rw [map_sub, e, sub_self])
  obtain ⟨v, -, -, hv, -⟩ := exists_v_pow c j
  refine (gr_eq c n h _ _ _ _).2 ⟨v * a, WittVector.map c.s (mu p) ^ j * b, ?_⟩
  linear_combination WittVector.map c.s (mu p) ^ j * hab + WittVector.map c.s (xi p) * a * hv

def lin : TestRingModPrimePow c n →ₗ[Ainf p] Q c k n j where
  toFun x := gr c k n j _ (mu_mem c j (wittProj_surjective c n x).choose)
  map_add' x y := by
    rw [gr_add]
    refine (gr_congr c n h (y' := (wittProj_surjective c n x).choose + (wittProj_surjective c n y).choose) ?_).trans (by simp only [mul_add])
    rw [map_add, (wittProj_surjective c n _).choose_spec, (wittProj_surjective c n _).choose_spec, (wittProj_surjective c n _).choose_spec]
  map_smul' r x := by
    rw [RingHom.id_apply, gr_smul]
    refine (gr_congr c n h (y' := WittVector.map c.s r * (wittProj_surjective c n x).choose) ?_).trans (by simp only [mul_left_comm])
    rw [← smul_wittProj, (wittProj_surjective c n _).choose_spec, (wittProj_surjective c n _).choose_spec]

theorem gradedMul_wittProj (y) : lin c n h (pr c n y) = gr c k n j _ (mu_mem c j y) := gr_congr c n h (wittProj_surjective c n _).choose_spec

theorem lin_iso (hc : ∀ x, (p : WittVector p c.T) ^ n ∣ WittVector.map c.s (xi p) ^ j * x → (p : WittVector p c.T) ^ n ∣ x) :
    DeRhamComparison.IsoUp p j (lin c n h) := by
  obtain ⟨v, w, z, hv, hp⟩ := exists_v_pow c j
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := wittProj_surjective c n x
    obtain ⟨a, b, e⟩ := (gr_eq c n h _ 0 _ (zero_mem _)).1 ((gradedMul_wittProj c n h y).symm.trans hx)
    obtain ⟨d, hd⟩ := hc (v * y - WittVector.map c.s (xi p) * a) ⟨b, by linear_combination e - y * hv⟩
    rw [smul_wittProj, wittProj_eq_zero_iff, map_pow, map_natCast]
    exact ⟨w * a + z * y, w * d, by linear_combination y * hp + w * hd⟩
  · obtain ⟨y, hy, rfl⟩ := gr_surj c k n j x
    obtain ⟨y, rfl⟩ := (mem_pow c j y).1 hy
    refine ⟨pr c n (w * y), ?_⟩
    rw [gradedMul_wittProj, gr_smul, gr_eq c n h, map_pow, map_natCast]
    exact ⟨-z * y, 0, by linear_combination w * y * hv - WittVector.map c.s (xi p) ^ j * y * hp⟩

theorem lin_nat {c c' : PerfectTestObject p} (a : c ⟶ c') (x : TestRingModPrimePow c n) :
    lin c' n h (TestRingModPrimePow.map a n x) = (Coef.sq (fil p k n j) (fil p k n (j + 1))).F.map a (lin c n h x) := by
  obtain ⟨y, rfl⟩ := wittProj_surjective c n x
  have e : TestRingModPrimePow.map a n (pr c n y) = pr c' n (WittVector.map a.f.f y) := congrArg (TestRingModPrimePow.mk c' n) (RingHom.congr_fun a.hθ y)
  have e' : WittVector.map a.f.f (WittVector.map c.s (mu p)) = WittVector.map c'.s (mu p) :=
    WittVector.ext fun _ => RingHom.congr_fun a.f.hs _
  rw [e, gradedMul_wittProj, gradedMul_wittProj]
  refine Eq.trans ?_ (gr_map k n j a _ _).symm
  simp only [map_mul, map_pow, e']

theorem lin_tw (g : Γ p) (x : TestRingModPrimePow (c.tw g) n) : lin c n h ((AinfSetting p).c g j • TestRingModPrimePow.tw g c n x) =
    (Coef.sq (fil p k n j) (fil p k n (j + 1))).a g c (lin (c.tw g) n h x) := by
  obtain ⟨y, rfl⟩ : ∃ y : WittVector p c.T, pr (c.tw g) n y = x := wittProj_surjective (c.tw g) n x
  have e : WittVector.map (c.tw g).s (mu p) = WittVector.map c.s (σA g (mu p)) := by
    change WittVector.map (c.s.comp (opaqueCopy (σF g))) _ = _
    rw [opaqueCopy_eq]
    exact WittVector.ext fun _ => rfl
  obtain ⟨a, b, hab⟩ := σ_mu_pow g n j
  have e' := congrArg (WittVector.map c.s) hab
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at e'
  rw [twist_wittProj, smul_wittProj, gradedMul_wittProj, gradedMul_wittProj]
  refine Eq.trans ?_ (gr_tw c k n j g _ _ (mu_mem (c.tw g) j y)).symm
  refine (gr_eq c n h _ _ _ _).2 ⟨WittVector.map c.s a * y, WittVector.map c.s b * y, ?_⟩
  rw [e]
  linear_combination y * e'

theorem exists_graded
    (hc : ∀ (c : PerfectTestObject p) x, (p : WittVector p c.T) ^ n ∣ WittVector.map c.s (xi p) ^ j * x → (p : WittVector p c.T) ^ n ∣ x) :
    ∃ m : ((cO p n).twist j).Hom (Coef.sq (fil p k n j) (fil p k n (j + 1))), ∀ c, DeRhamComparison.IsoUp p j (m.u.app c).hom :=
  exists_hom _ _ _ _ (fun c => lin c n h) (fun _ _ a => lin_nat n h a) (fun g c => lin_tw c n h g) fun c => lin_iso c n h (hc c)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Graded
