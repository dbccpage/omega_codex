import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits Abelian HomologicalComplex Function

namespace MainClauses.ArithmeticGeometry.Mixed.BoundedAcyclicComplexes

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

def nh {K L : CochainComplex C ℤ} {k : ℤ} (φ : K.X (k + 1) ⟶ L.X k) : K ⟶ L where
  f i := (if h : k = i then K.d i (k + 1) ≫ φ ≫ eqToHom (by rw [h]) else 0) +
    (if h : i = k + 1 then eqToHom (by rw [h]) ≫ φ ≫ L.d k i else 0)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    by_cases h : k = i
    · subst h
      simp
    by_cases h' : i = k + 1
    · subst h'
      have : k ≠ k + 1 + 1 := by omega
      simp [this]
    by_cases h'' : k = i + 1
    · subst h''
      simp [h']
    · simp [h, h', h'', Ne.symm h]

section

variable {K L M : CochainComplex C ℤ} {k : ℤ} (φ : K.X (k + 1) ⟶ L.X k)

lemma nullHomotopic_f_self : (nh φ).f k = K.d k (k + 1) ≫ φ := by simp [nh]

lemma nullHomotopic_f_succ : (nh φ).f (k + 1) = φ ≫ L.d k (k + 1) := by simp [nh]

lemma nullHomotopic_f_of_ne (i : ℤ) (h : i ≠ k) (h' : i ≠ k + 1) : (nh φ).f i = 0 := by simp [nh, h', Ne.symm h]

lemma nullHomotopic_comp (g : L ⟶ M) : nh φ ≫ g = nh (φ ≫ g.f k) := by
  ext i
  by_cases h : i = k
  · subst h
    simp [nullHomotopic_f_self]
  by_cases h' : i = k + 1
  · subst h'
    simp [nullHomotopic_f_succ]
  simp [nullHomotopic_f_of_ne _ i h h']

lemma comp_nullHomotopic (g : M ⟶ K) : g ≫ nh φ = nh (g.f (k + 1) ≫ φ) := by
  ext i
  by_cases h : i = k
  · subst h
    simp [nullHomotopic_f_self]
  by_cases h' : i = k + 1
  · subst h'
    simp [nullHomotopic_f_succ]
  simp [nullHomotopic_f_of_ne _ i h h']

end

def IsDisc (k : ℤ) (K : CochainComplex C ℤ) : Prop := (∀ i, i ≠ k → i ≠ k + 1 → IsZero (K.X i)) ∧ IsIso (K.d k (k + 1))

lemma IsDisc.acyclic {k : ℤ} {K : CochainComplex C ℤ} (h : IsDisc k K) : K.Acyclic := by
  intro i
  have := h.2
  by_cases h₀ : i = k
  · subst h₀
    rw [exactAt_iff' K (i - 1) i (i + 1) (by simp) (by simp),
      ShortComplex.exact_iff_mono _ ((h.1 (i - 1) (by omega) (by omega)).eq_of_src _ _)]
    exact inferInstanceAs (Mono (K.d i (i + 1)))
  by_cases h₁ : i = k + 1
  · subst h₁
    rw [exactAt_iff' K k (k + 1) (k + 1 + 1) (by simp) (by simp),
      ShortComplex.exact_iff_epi _ ((h.1 (k + 1 + 1) (by omega) (by omega)).eq_of_tgt _ _)]
    exact inferInstanceAs (Epi (K.d k (k + 1)))
  exact ExactAt.of_isZero (h.1 i h₀ h₁)

lemma IsDisc.isIso_nullHomotopic_of_isDisc {k : ℤ} {K L : CochainComplex C ℤ} (h : IsDisc k K) (h' : IsDisc k L) (φ : K.X (k + 1) ⟶ L.X k) [IsIso φ] :
    IsIso (nh φ) := by
  have := h.2
  have := h'.2
  have : ∀ i, IsIso ((nh φ).f i) := fun i => by
    by_cases h₀ : i = k
    · subst h₀
      rw [nullHomotopic_f_self]
      infer_instance
    by_cases h₁ : i = k + 1
    · subst h₁
      rw [nullHomotopic_f_succ]
      infer_instance
    exact (h.1 i h₀ h₁).isIso (h'.1 i h₀ h₁) _
  exact Hom.isIso_of_components _

variable (C) in
def dc (k : ℤ) : CochainComplex (C ⥤ C) ℤ := double (𝟙 (𝟭 C)) (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl)

variable (C) in
def disc (k : ℤ) : C ⥤ CochainComplex C ℤ := (dc C k).asFunctor

def i₀ (k : ℤ) : disc C k ⋙ eval C _ k ≅ 𝟭 C := doubleXIso₀ (𝟙 (𝟭 C)) (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl)

def i₁ (k : ℤ) : disc C k ⋙ eval C _ (k + 1) ≅ 𝟭 C :=
  doubleXIso₁ (𝟙 (𝟭 C)) (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl) (by omega)

lemma i₂ (k i : ℤ) (h : i ≠ k) (h' : i ≠ k + 1) : IsZero (disc C k ⋙ eval C _ i) :=
  isZero_double_X (𝟙 (𝟭 C)) (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl) i h h'

lemma isDisc (k : ℤ) (X : C) : IsDisc k ((disc C k).obj X) := by
  refine ⟨fun i h h' => (i₂ k i h h').obj X, ?_⟩
  have : IsIso ((dc C k).d k (k + 1)) := by
    rw [dc, double_d _ _ (by omega)]
    infer_instance
  exact inferInstanceAs (IsIso (((dc C k).d k (k + 1)).app X))

instance instPreservesFiniteLimitsCochainComplexIntDisc (k : ℤ) : PreservesFiniteLimits (disc C k) := ⟨fun J _ _ => preservesLimitsOfShape_of_eval _ fun i => by
  by_cases h₀ : i = k
  · subst h₀
    exact preservesLimitsOfShape_of_natIso (i₀ i).symm
  by_cases h₁ : i = k + 1
  · subst h₁
    exact preservesLimitsOfShape_of_natIso (i₁ k).symm
  exact Functor.preservesLimitsOfShape_of_isZero _ (i₂ k i h₀ h₁) _⟩

instance instPreservesFiniteColimitsCochainComplexIntDisc (k : ℤ) : PreservesFiniteColimits (disc C k) := ⟨fun J _ _ => preservesColimitsOfShape_of_eval _ fun i => by
  by_cases h₀ : i = k
  · subst h₀
    exact preservesColimitsOfShape_of_natIso (i₀ i).symm
  by_cases h₁ : i = k + 1
  · subst h₁
    exact preservesColimitsOfShape_of_natIso (i₁ k).symm
  exact Functor.preservesColimitsOfShape_of_isZero _ (i₂ k i h₀ h₁) _⟩

instance instAdditiveCochainComplexIntDisc (k : ℤ) : (disc C k).Additive := Functor.additive_of_preserves_binary_products _

def j₀ (k : ℤ) (X : C) : ((disc C k).obj X).X k ≅ X := (i₀ k).app X

def j₁ (k : ℤ) (X : C) : ((disc C k).obj X).X (k + 1) ≅ X := (i₁ k).app X

lemma j₀_nat (k : ℤ) {X Y : C} (f : X ⟶ Y) : f ≫ (j₀ k Y).inv = (j₀ k X).inv ≫ ((disc C k).map f).f k := (i₀ k).inv.naturality f

lemma j₁_nat (k : ℤ) {X Y : C} (f : X ⟶ Y) : ((disc C k).map f).f (k + 1) ≫ (j₁ k Y).hom = (j₁ k X).hom ≫ f := (i₁ k).hom.naturality f

def counit (k : ℤ) : eval C (.up ℤ) k ⋙ disc C k ⟶ 𝟭 _ where
  app K := nh (K := (disc C k).obj (K.X k)) (L := K) (j₁ k _).hom
  naturality _ _ f := (comp_nullHomotopic _ _).trans ((congrArg nh (j₁_nat k (f.f k))).trans (nullHomotopic_comp _ _).symm)

def unit (k : ℤ) : 𝟭 _ ⟶ eval C (.up ℤ) (k + 1) ⋙ disc C k where
  app K := nh (K := K) (L := (disc C k).obj (K.X (k + 1))) (j₀ k _).inv
  naturality _ _ f := (comp_nullHomotopic _ _).trans ((congrArg nh (j₀_nat k (f.f (k + 1)))).trans (nullHomotopic_comp _ _).symm)

def Supp (a b : ℤ) (K : CochainComplex C ℤ) : Prop := ∀ i, i < a ∨ b < i → IsZero (K.X i)

lemma cokernel_shortComplex_shortExact {X Y : C} (f : X ⟶ Y) [Mono f] : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
  { exact := ShortComplex.exact_cokernel f }

lemma Supp.cokernel {a b : ℤ} {K L : CochainComplex C ℤ} (h : Supp a b L) (f : K ⟶ L) : Supp a b (cokernel f) := fun i hi =>
  haveI : Epi ((cokernel.π f).f i) := inferInstanceAs (Epi ((eval C _ i).map (cokernel.π f)))
  IsZero.of_epi ((cokernel.π f).f i) (h i hi)

lemma devissage (P : CochainComplex C ℤ → Prop) (a b : ℤ) (h0 : ∀ K, IsZero K → P K)
    (hd : ∀ k K, a ≤ k → k < b → IsDisc k K → P K) (he : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (n : ℕ) : ∀ (c : ℤ) (K : CochainComplex C ℤ), a ≤ c → c + n = b → Supp c b K → K.Acyclic → P K := by
  have hm : ∀ (c : ℤ) (K : CochainComplex C ℤ), Supp c b K → K.Acyclic → Mono (K.d c (c + 1)) := fun c K hs ha =>
    ((exactAt_iff' K (c - 1) c (c + 1) (by simp) (by simp)).1 (ha c)).mono_g ((hs (c - 1) (by omega)).eq_of_src _ _)
  induction n with
  | zero =>
    intro c K _ hc hs ha
    apply h0
    rw [IsZero.iff_id_eq_zero]
    ext i
    by_cases h : i = c
    · subst h
      have := hm i K hs ha
      exact (IsZero.of_mono (K.d i (i + 1)) (hs _ (by omega))).eq_of_src _ _
    · exact (hs i (by omega)).eq_of_src _ _
  | succ n ih =>
    intro c K hac hc hs ha
    have := hm c K hs ha
    have hD := isDisc c (K.X c)
    have := hD.2
    let f : (disc C c).obj (K.X c) ⟶ K := nh (j₁ c _).hom
    have hf : IsIso (f.f c) := by
      rw [nullHomotopic_f_self]
      infer_instance
    have : Mono f := mono_of_mono_f _ fun i => by
      by_cases h₀ : i = c
      · subst h₀
        infer_instance
      by_cases h₁ : i = c + 1
      · subst h₁
        rw [nullHomotopic_f_succ]
        infer_instance
      exact (hD.1 i h₀ h₁).mono _
    have hq : QuasiIso f := ⟨fun i => (quasiIsoAt_iff_exactAt f i (hD.acyclic i)).2 (ha i)⟩
    refine he _ (cokernel_shortComplex_shortExact f) (hd c _ hac (by omega) hD) (ih (c + 1) _ (by omega) (by omega) (fun i hi => ?_) ((cokernel_shortComplex_shortExact f).acyclic_X₃ hq))
    by_cases h : i = c
    · subst h
      have : Epi ((cokernel.π f).f i) := inferInstanceAs (Epi ((eval C _ i).map (cokernel.π f)))
      refine IsZero.of_epi_eq_zero ((cokernel.π f).f i) ?_
      rw [← cancel_epi (f.f i), ← comp_f, cokernel.condition]
      simp
    · exact hs.cokernel f i (by omega)

def sc (k : ℤ) (X : C) : ShortComplex (CochainComplex C ℤ) where
  X₁ := (single C _ (k + 1)).obj X
  X₂ := (disc C k).obj X
  X₃ := (single C _ k).obj X
  f := nh ((singleObjXSelf (.up ℤ) _ X).hom ≫ (j₀ k X).inv)
  g := nh ((j₁ k X).hom ≫ (singleObjXSelf (.up ℤ) _ X).inv)
  zero := from_single_hom_ext ((isZero_single_obj_X (.up ℤ) _ _ _ (by omega)).eq_of_tgt _ _)

def scMap (k : ℤ) {X Y : C} (f : X ⟶ Y) : sc k X ⟶ sc k Y where
  τ₁ := (single C _ (k + 1)).map f
  τ₂ := (disc C k).map f
  τ₃ := (single C _ k).map f
  comm₁₂ := (comp_nullHomotopic _ _).trans ((congrArg nh (by simp [single_map_f_self, j₀_nat k f])).trans (nullHomotopic_comp _ _).symm)
  comm₂₃ := (comp_nullHomotopic _ _).trans ((congrArg nh (by simp [single_map_f_self, reassoc_of% (j₁_nat k f)])).trans (nullHomotopic_comp _ _).symm)

lemma sc_exact (k : ℤ) (X : C) : (sc k X).ShortExact := by
  have hD := isDisc k X
  have := hD.2
  refine shortExact_of_degreewise_shortExact _ fun i => ?_
  by_cases h₀ : i = k
  · subst h₀
    have z : IsZero ((sc i X).map (eval C _ i)).X₁ := isZero_single_obj_X (.up ℤ) _ _ _ (by omega)
    have : IsIso ((sc i X).map (eval C _ i)).g := by
      change IsIso ((nh ((j₁ i X).hom ≫ (singleObjXSelf (.up ℤ) _ X).inv)).f i)
      rw [nullHomotopic_f_self]
      infer_instance
    exact { exact := (ShortComplex.exact_iff_mono _ (z.eq_of_src _ _)).2 inferInstance, mono_f := z.mono _ }
  have z : IsZero ((sc k X).map (eval C _ i)).X₃ := isZero_single_obj_X (.up ℤ) _ _ _ h₀
  have : IsIso ((sc k X).map (eval C _ i)).f := by
    by_cases h₁ : i = k + 1
    · subst h₁
      change IsIso ((nh ((singleObjXSelf (.up ℤ) _ X).hom ≫ (j₀ k X).inv)).f (k + 1))
      rw [nullHomotopic_f_succ]
      infer_instance
    · exact IsZero.isIso (isZero_single_obj_X (.up ℤ) _ _ _ h₁) (hD.1 i h₀ h₁) _
  exact { exact := (ShortComplex.exact_iff_epi _ (z.eq_of_tgt _ _)).2 inferInstance, epi_g := z.epi _ }

end MainClauses.ArithmeticGeometry.Mixed.BoundedAcyclicComplexes
