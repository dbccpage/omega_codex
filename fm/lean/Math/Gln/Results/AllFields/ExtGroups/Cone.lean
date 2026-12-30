import Gln.Results.AllFields.WeightFiltration.Defs

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Abelian Opposite Function HomologicalComplex

namespace MainClauses.ArithmeticGeometry.Mixed

namespace BoundedComplexCone

section

variable {C : Type 1} [Category.{1} C] [Abelian C]

def dl (K : CochainComplex C ℤ) (i j : ℤ) : K.X i ⟶ K.X j := if h : i = j then eqToHom (congrArg K.X h) else 0

@[simp] theorem degreeDelta_self (K : CochainComplex C ℤ) (i : ℤ) : dl K i i = 𝟙 _ := by simp [dl]

theorem degreeDelta_of_ne (K : CochainComplex C ℤ) {i j : ℤ} (h : i ≠ j) : dl K i j = 0 := dite_eq_right h

theorem delta_comp_differential (K : CochainComplex C ℤ) {i j : ℤ} (h : i = j) (k : ℤ) : dl K i j ≫ K.d j k = K.d i k := by subst h; simp

theorem d_comp_degreeDelta (K : CochainComplex C ℤ) {i j : ℤ} (h : i = j) (k : ℤ) : K.d k i ≫ dl K i j = K.d k j := by subst h; simp

theorem degreeDelta_comp_degreeDelta (K : CochainComplex C ℤ) {i j : ℤ} (h : i = j) (k : ℤ) : dl K i j ≫ dl K j k = dl K i k := by subst h; simp

theorem d_ne (K : CochainComplex C ℤ) {i j : ℤ} (h : i + 1 ≠ j) : K.d i j = 0 := K.shape i j h

def disc (q : ℤ) (Y : C) : CochainComplex C ℤ where
  X _ := Y
  d i j := if i = q ∧ j = q + 1 then 𝟙 Y else 0
  shape i j h := ite_eq_right fun h' => h (by simp [h'.1, h'.2])
  d_comp_d' i j k _ _ := by
    by_cases h : i = q ∧ j = q + 1
    · rw [ite_eq_right (show ¬ (j = q ∧ k = q + 1) by omega), comp_zero]
    · rw [ite_eq_right h, zero_comp]

variable (C) in
def discF (q : ℤ) : C ⥤ CochainComplex C ℤ where
  obj := disc q
  map {X Y} f :=
    { f := fun _ => f
      comm' := fun i j _ => by
        change f ≫ (if i = q ∧ j = q + 1 then 𝟙 Y else 0) = (if i = q ∧ j = q + 1 then 𝟙 X else 0) ≫ f
        split_ifs <;> simp }
  map_id _ := rfl
  map_comp _ _ := rfl

instance instAdditiveCochainComplexIntDiscF (q : ℤ) : (discF C q).Additive := ⟨fun {_ _ _ _} => rfl⟩

instance instPreservesFiniteLimitsCochainComplexIntDiscF (q : ℤ) : PreservesFiniteLimits (discF C q) :=
  ⟨fun J _ _ => preservesLimitsOfShape_of_eval _ fun _ => inferInstanceAs (PreservesLimitsOfShape J (𝟭 C))⟩

instance instPreservesFiniteColimitsCochainComplexIntDiscF (q : ℤ) : PreservesFiniteColimits (discF C q) :=
  ⟨fun J _ _ => preservesColimitsOfShape_of_eval _ fun _ => inferInstanceAs (PreservesColimitsOfShape J (𝟭 C))⟩

def discCounit (q : ℤ) (K : CochainComplex C ℤ) : disc q (K.X q) ⟶ K where
  f i := (dl K q i + K.d q i : K.X q ⟶ K.X i)
  comm' i j h := by
    have h : i + 1 = j := h
    change (dl K q i + K.d q i) ≫ K.d i j = (if i = q ∧ j = q + 1 then 𝟙 (K.X q) else 0) ≫ (dl K q j + K.d q j)
    by_cases e : q = i
    · subst e
      rw [ite_eq_left (by omega), degreeDelta_of_ne K (i := q) (j := j) (by omega)]
      simp
    · rw [ite_eq_right (by omega), degreeDelta_of_ne K e]
      simp

variable (C) in
def discCounitNatTrans (q : ℤ) : eval C (.up ℤ) q ⋙ discF C q ⟶ 𝟭 _ where
  app := discCounit q
  naturality K L f := by
    ext i
    change f.f q ≫ (dl L q i + L.d q i) = (dl K q i + K.d q i) ≫ f.f i
    by_cases e : q = i
    · subst e
      simp
    · simp [degreeDelta_of_ne _ e]

def cone (K : CochainComplex C ℤ) : CochainComplex C ℤ where
  X i := K.X i ⊞ K.X (i - 1)
  d i j := biprod.fst ≫ dl K i (j - 1) ≫ biprod.inr
  shape i j h := by
    have h : ¬ i + 1 = j := h
    rw [degreeDelta_of_ne K (by omega)]
    simp
  d_comp_d' i j k _ _ := by simp

def down (K : CochainComplex C ℤ) : CochainComplex C ℤ where
  X i := K.X (i - 1)
  d i j := -K.d (i - 1) (j - 1)
  shape i j h := by
    have h : ¬ i + 1 = j := h
    rw [d_ne K (by omega), neg_zero]
  d_comp_d' i j k _ _ := by simp

def eps (K : CochainComplex C ℤ) : cone K ⟶ K where
  f i := (biprod.desc (𝟙 _) (K.d (i - 1) i) : K.X i ⊞ K.X (i - 1) ⟶ K.X i)
  comm' i j h := by
    have h : i + 1 = j := h
    change biprod.desc (𝟙 _) (K.d (i - 1) i) ≫ K.d i j =
      (biprod.fst ≫ dl K i (j - 1) ≫ biprod.inr) ≫ biprod.desc (𝟙 _) (K.d (j - 1) j)
    ext <;> simp [delta_comp_differential K (show i = j - 1 by omega)]

def iota (K : CochainComplex C ℤ) : down K ⟶ cone K where
  f i := (biprod.lift (-K.d (i - 1) i) (𝟙 _) : K.X (i - 1) ⟶ K.X i ⊞ K.X (i - 1))
  comm' i j h := by
    have h : i + 1 = j := h
    change biprod.lift (-K.d (i - 1) i) (𝟙 _) ≫ biprod.fst ≫ dl K i (j - 1) ≫ biprod.inr =
      (-K.d (i - 1) (j - 1)) ≫ biprod.lift (-K.d (j - 1) j) (𝟙 _)
    ext <;> simp [d_comp_degreeDelta K (show i = j - 1 by omega)]

def coneShortComplex (K : CochainComplex C ℤ) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (iota K) (eps K) (by
    ext i
    change biprod.lift (-K.d (i - 1) i) (𝟙 _) ≫ biprod.desc (𝟙 _) (K.d (i - 1) i) = 0
    simp)

theorem coneShortComplex_shortExact (K : CochainComplex C ℤ) : (coneShortComplex K).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun i => ShortComplex.Splitting.shortExact
    { r := (biprod.snd : K.X i ⊞ K.X (i - 1) ⟶ K.X (i - 1))
      s := (biprod.inl : K.X i ⟶ K.X i ⊞ K.X (i - 1))
      f_r := biprod.lift_snd _ _
      s_g := biprod.inl_desc _ _
      id := by
        have e : biprod.snd ≫ biprod.lift (-K.d (i - 1) i) (𝟙 _) + biprod.desc (𝟙 _) (K.d (i - 1) i) ≫ biprod.inl =
            𝟙 (K.X i ⊞ K.X (i - 1)) := by ext <;> simp
        exact e }

def proj (q : ℤ) (K : CochainComplex C ℤ) : cone K ⟶ disc q (K.X q) where
  f i := (biprod.desc (dl K i q) (dl K (i - 1) q) : K.X i ⊞ K.X (i - 1) ⟶ K.X q)
  comm' i j h := by
    have h : i + 1 = j := h
    change biprod.desc (dl K i q) (dl K (i - 1) q) ≫ (if i = q ∧ j = q + 1 then 𝟙 (K.X q) else 0) =
      (biprod.fst ≫ dl K i (j - 1) ≫ biprod.inr) ≫ biprod.desc (dl K j q) (dl K (j - 1) q)
    by_cases e : i = q
    · rw [ite_eq_left (by omega), degreeDelta_of_ne K (i := i - 1) (j := q) (by omega)]
      ext <;> simp [degreeDelta_comp_degreeDelta K (show i = j - 1 by omega)]
    · rw [ite_eq_right (by omega), degreeDelta_of_ne K (i := j - 1) (j := q) (by omega)]
      simp

theorem sum_degreeDelta_comp (K : CochainComplex C ℤ) (S : Finset ℤ) (hS : ∀ i, i ∉ S → IsZero (K.X i)) (i : ℤ) {Y : C} (f : ∀ q, K.X q ⟶ Y) :
    ∑ q : S, dl K i q ≫ f q = f i := by
  by_cases h : i ∈ S
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      rw [degreeDelta_of_ne K fun e => hb (Subtype.ext e.symm), zero_comp]
    · simp
  · exact (hS i h).eq_of_src _ _

theorem sum_proj (K : CochainComplex C ℤ) (S : Finset ℤ) (hS : ∀ i, i ∉ S → IsZero (K.X i)) :
    ∑ q : S, proj q K ≫ discCounit q K = eps K := by
  ext i
  refine ((eval C (.up ℤ) i).map_sum _ _).trans ?_
  change ∑ q : S, biprod.desc (dl K i q) (dl K (i - 1) q) ≫ (dl K q i + K.d q i) = biprod.desc (𝟙 _) (K.d (i - 1) i)
  ext
  · simp only [Preadditive.comp_sum, biprod.inl_desc_assoc, biprod.inl_desc]
    rw [sum_degreeDelta_comp K S hS i fun q => dl K q i + K.d q i, d_ne K (by omega)]
    simp
  · simp only [Preadditive.comp_sum, biprod.inr_desc_assoc, biprod.inr_desc]
    rw [sum_degreeDelta_comp K S hS (i - 1) fun q => dl K q i + K.d q i, degreeDelta_of_ne K (by omega)]
    simp

variable [IsGrothendieckAbelian.{0} C]

theorem eps_zero {K M : CochainComplex C ℤ} (S : Finset ℤ) (hS : ∀ i, i ∉ S → IsZero (K.X i)) {m : ℕ} (x : Ext.{0} K M m)
    (hx : ∀ q : S, (x.mapExactFunctor (eval C (.up ℤ) q) : Ext.{0} _ _ m) = 0) : (Ext.mk₀ (eps K)).comp x (zero_add m) = 0 := by
  rw [← sum_proj K S hS, Ext.mk₀_sum, Ext.sum_comp]
  refine Finset.sum_eq_zero fun q _ => ?_
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp x (discCounitNatTrans C q)
  rw [Ext.comp_mapExactFunctor, hx, Ext.mapExactFunctor_zero, Ext.id_mapExactFunctor] at h
  have h' : (Ext.mk₀ (discCounit q K)).comp x (zero_add m) = 0 := h.symm.trans (Ext.zero_comp _ _ _ _ _)
  rw [← Ext.mk₀_comp_mk₀_assoc, h', Ext.comp_zero]

variable {C₀ : Type 1} [Category.{1} C₀] [Abelian C₀] (p : C₀ ⥤ C) [p.Additive]

omit [IsGrothendieckAbelian.{0} C] in
theorem map_degreeDelta (K : CochainComplex C₀ ℤ) (i j : ℤ) : p.map (dl K i j) = dl ((p.mapHomologicalComplex _).obj K) i j := by
  by_cases e : i = j
  · subst e
    rw [degreeDelta_self, degreeDelta_self]
    exact p.map_id _
  · rw [degreeDelta_of_ne _ e, degreeDelta_of_ne _ e]
    exact p.map_zero _ _

def cmp (K : CochainComplex C₀ ℤ) : (p.mapHomologicalComplex _).obj (cone K) ⟶ cone ((p.mapHomologicalComplex _).obj K) where
  f i := (biprod.lift (p.map biprod.fst) (p.map biprod.snd) : p.obj (K.X i ⊞ K.X (i - 1)) ⟶ p.obj (K.X i) ⊞ p.obj (K.X (i - 1)))
  comm' i j _ := by
    have e : biprod.lift (p.map biprod.fst) (p.map biprod.snd) ≫ biprod.fst ≫ p.map (dl K i (j - 1)) ≫ biprod.inr =
        p.map ((biprod.fst : K.X i ⊞ K.X (i - 1) ⟶ _) ≫ dl K i (j - 1) ≫ (biprod.inr : _ ⟶ K.X j ⊞ K.X (j - 1))) ≫
          biprod.lift (p.map biprod.fst) (p.map biprod.snd) := by
      ext <;> simp [← p.map_comp, -Functor.map_comp]
    rw [map_degreeDelta] at e
    exact e

omit [IsGrothendieckAbelian.{0} C] in
theorem cmp_eps (K : CochainComplex C₀ ℤ) : cmp p K ≫ eps _ = (p.mapHomologicalComplex _).map (eps K) := by
  ext i
  change biprod.lift (p.map biprod.fst) (p.map biprod.snd) ≫ biprod.desc (𝟙 _) (p.map (K.d (i - 1) i)) =
    p.map (biprod.desc (𝟙 _) (K.d (i - 1) i))
  rw [biprod.lift_desc, biprod.desc_eq]
  simp

theorem eps_iff {K : CochainComplex C₀ ℤ} {M : CochainComplex C ℤ} (S : Finset ℤ) (hS : ∀ i, i ∉ S → IsZero (K.X i)) {m : ℕ}
    (x : Ext.{0} ((p.mapHomologicalComplex _).obj K) M m) :
    (∀ q : S, (x.mapExactFunctor (eval C (.up ℤ) q) : Ext.{0} _ _ m) = 0) ↔
      (Ext.mk₀ ((p.mapHomologicalComplex _).map (eps K))).comp x (zero_add m) = 0 := by
  refine ⟨fun h => ?_, fun h q => ?_⟩
  · rw [← cmp_eps, ← Ext.mk₀_comp_mk₀_assoc, eps_zero S (fun i hi => p.map_isZero (hS i hi)) x h, Ext.comp_zero]
  · have h' := congrArg (fun y => (Ext.mapExactFunctor (eval C (.up ℤ) q) y : Ext.{0} _ _ m)) h
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_zero] at h'
    obtain ⟨s, hs⟩ : ∃ s, s ≫ (eval C (.up ℤ) q).map ((p.mapHomologicalComplex _).map (eps K)) = 𝟙 _ :=
      ⟨p.map (biprod.inl : K.X q ⟶ K.X q ⊞ K.X (q - 1)),
        (p.map_comp _ _).symm.trans ((congrArg p.map (biprod.inl_desc _ _)).trans (p.map_id _))⟩
    rw [← Ext.mk₀_id_comp (Ext.mapExactFunctor _ x), ← hs, ← Ext.mk₀_comp_mk₀_assoc, h', Ext.comp_zero]

end

end BoundedComplexCone

end MainClauses.ArithmeticGeometry.Mixed
