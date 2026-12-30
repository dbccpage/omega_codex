import Gln.GaussianModel.SteinbergForms.Lifting.GradedModules
import Gln.GaussianModel.Ramanujan.LengthCategory.Product

noncomputable section

namespace SteinbergForms.Lifting.Degrees.Mod
open CategoryTheory Limits RamanujanBound

variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {C D I : Type*} [Category* C] [Category* D] [Category* I] {a b c : J} {s t : B}

section
variable [Preadditive C] [Preadditive D] {M P : A.Mod C} (N : A.Mod C)

def actHom (a b : J) : A.hom a b →+ (N.obj a ⟶ N.obj b) := .mk' (N.act a b ·) fun s t => N.act_add s.2 t.2

@[simp] theorem act_zero (a b) : N.act a b 0 = 0 := (N.actHom a b).map_zero

theorem act_neg (h : s ∈ A.hom a b) : N.act a b (-s) = -N.act a b s := (N.actHom a b).map_neg ⟨s, h⟩

theorem act_sub (h : s ∈ A.hom a b) (k : t ∈ A.hom a b) : N.act a b (s - t) = N.act a b s - N.act a b t := (N.actHom a b).map_sub ⟨s, h⟩ ⟨t, k⟩

theorem act_sum {ι : Type*} (S : Finset ι) {f : ι → B} (h : ∀ i, f i ∈ A.hom a b) : N.act a b (∑ i ∈ S, f i) = ∑ i ∈ S, N.act a b (f i) := by
  simpa only [actHom, AddMonoidHom.mk'_apply, Submodule.coe_sum] using map_sum (N.actHom a b) (fun i => ⟨f i, h i⟩) S

theorem act_zsmul (k : ℤ) (h : s ∈ A.hom a b) : N.act a b (k • s) = k • N.act a b s := (N.actHom a b).map_zsmul k ⟨s, h⟩

theorem act_smul [Linear ℚ C] (q : ℚ) (h : s ∈ A.hom a b) : N.act a b (q • s) = q • N.act a b s := map_rat_smul (N.actHom a b) q ⟨s, h⟩

theorem act_comm {b'} (e : Commute s t) (p : s ∈ A.hom a b) (q : t ∈ A.hom b c) (q' : t ∈ A.hom a b') (p' : s ∈ A.hom b' c) :
    N.act a b s ≫ N.act b c t = N.act a b' t ≫ N.act b' c s := by rw [← N.act_mul q p, ← N.act_mul p' q', e]

def annihilator (a b : J) : Submodule ℚ B where
  carrier := {s | s ∈ A.hom a b ∧ N.act a b s = 0}
  zero_mem' := by simp
  add_mem' p q := ⟨add_mem p.1 q.1, by rw [N.act_add p.1 q.1, p.2, q.2, add_zero]⟩
  smul_mem' q s p := ⟨Submodule.smul_mem _ q p.1, by rw [← smul_one_mul, N.act_mul (Submodule.smul_mem _ q (A.one_mem b)) p.1, p.2, zero_comp]⟩

variable {N}

variable (A C) in
@[reducible] def eval (a : J) : A.Mod C ⥤ C where
  obj N := N.obj a
  map u := u.app a

instance : (eval A C a).Additive := ⟨rfl⟩

@[simp] theorem sum_app {ι : Type*} (S : Finset ι) (u : ι → (M ⟶ N)) (a) : (∑ i ∈ S, u i).app a = ∑ i ∈ S, (u i).app a := (eval A C a).map_sum u S

@[simps] def isoMk (e : ∀ a, M.obj a ≅ N.obj a) (h : ∀ {a b s}, s ∈ A.hom a b → M.act a b s ≫ (e b).hom = (e a).hom ≫ N.act a b s) : M ≅ N where
  hom := ⟨fun a => (e a).hom, h⟩
  inv := ⟨fun a => (e a).inv, fun {_ b _} m => by simp [← cancel_mono (e b).hom, h m]⟩

theorem isIso_of_app (u : M ⟶ N) (h : ∀ a, IsIso (u.app a)) : IsIso u := (isoMk (fun a => asIso (u.app a)) u.comm).isIso_hom

theorem mono_of_app (u : M ⟶ N) (h : ∀ a, Mono (u.app a)) : Mono u := ⟨fun _ _ e => hom_ext fun a => (cancel_mono (u.app a)).1 congr(($e).app a)⟩

theorem epi_of_app (u : M ⟶ N) (h : ∀ a, Epi (u.app a)) : Epi u := ⟨fun _ _ e => hom_ext fun a => (cancel_epi (u.app a)).1 congr(($e).app a)⟩

instance (u : M ⟶ N) [IsIso u] : IsIso (u.app a) := (eval A C a).map_isIso u

variable (A) in
@[reducible] def mapFunctor (F : C ⥤ D) [F.Additive] : A.Mod C ⥤ A.Mod D where
  obj N := N.map F
  map u := ⟨fun a => F.map (u.app a), fun h => by simp only [← F.map_comp, u.comm h]⟩

instance (F : C ⥤ D) [F.Additive] : (mapFunctor A F).Additive where

abbrev mapNat (N : A.Mod C) {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) : N.map F ⟶ N.map G := ⟨fun _ => τ.app _, fun _ => τ.naturality _⟩

section
variable {R : Type*} [Semiring R] [Linear R C]

instance (priority := 100) : SMul R (M ⟶ N) := ⟨fun q u => ⟨fun a => q • u.app a, fun h => by simp [u.comm h]⟩⟩

@[simp] theorem smul_app (q : R) (u : M ⟶ N) (a) : (q • u).app a = q • u.app a := rfl

end

instance [Linear ℚ C] : Linear ℚ (A.Mod C) where
  homModule M N := Function.Injective.module ℚ (AddMonoidHom.mk' (fun u : M ⟶ N => u.app) fun _ _ => rfl) (fun _ _ => Hom.ext) fun _ _ => rfl

abbrev ofPartial (X : J → C) (f : ∀ a b s, s ∈ A.hom a b → (X a ⟶ X b)) (one : ∀ a, f a a 1 (A.one_mem a) = 𝟙 _)
    (add : ∀ {a b s t} (h k), f a b (s + t) (add_mem h k) = f a b s h + f a b t k)
    (mul : ∀ {a b c s t} (h k), f a c (s * t) (A.mul_mem h k) = f a b t k ≫ f b c s h) : A.Mod C where
  obj := X
  act a b s := open Classical in if h : s ∈ A.hom a b then f a b s h else 0
  act_one a := by simp [A.one_mem, one]
  act_add h k := by simp [h, k, add_mem h k, add]
  act_mul h k := by simp [h, k, A.mul_mem h k, mul h k]

variable {F : I ⥤ A.Mod C}

def isLimit {c : Cone F} (h : ∀ a, IsLimit ((eval A C a).mapCone c)) : IsLimit c where
  lift d := ⟨fun a => (h a).lift ((eval A C a).mapCone d), fun {a b s} m => (h b).hom_ext fun j => by
    have k (l : ∀ a, d.pt.obj a ⟶ c.pt.obj a) (p : c.pt ⟶ F.obj j) (q : d.pt ⟶ F.obj j) (w : ∀ a, l a ≫ p.app a = q.app a) :
      (d.pt.act a b s ≫ l b) ≫ p.app b = (l a ≫ c.pt.act a b s) ≫ p.app b := by rw [Category.assoc, Category.assoc, w, p.comm m, q.comm m, reassoc_of% w a]
    exact k (fun a => (h a).lift ((eval A C a).mapCone d)) (c.π.app j) (d.π.app j) fun a => (h a).fac ((eval A C a).mapCone d) j⟩
  fac d j := hom_ext fun a => (h a).fac ((eval A C a).mapCone d) j
  uniq d m w := hom_ext fun a => (h a).uniq ((eval A C a).mapCone d) (m.app a) fun j => congr(($(w j)).app a)

def isColimit {c : Cocone F} (h : ∀ a, IsColimit ((eval A C a).mapCocone c)) : IsColimit c where
  desc d := ⟨fun a => (h a).desc ((eval A C a).mapCocone d), fun {a b s} m => (h a).hom_ext fun j => by
    have k (l : ∀ a, c.pt.obj a ⟶ d.pt.obj a) (p : F.obj j ⟶ c.pt) (q : F.obj j ⟶ d.pt) (w : ∀ a, p.app a ≫ l a = q.app a) :
      p.app a ≫ c.pt.act a b s ≫ l b = p.app a ≫ l a ≫ d.pt.act a b s := by rw [← p.comm_assoc m, w, reassoc_of% w a, q.comm m]
    exact k (fun a => (h a).desc ((eval A C a).mapCocone d)) (c.ι.app j) (d.ι.app j) fun a => (h a).fac ((eval A C a).mapCocone d) j⟩
  fac d j := hom_ext fun a => (h a).fac ((eval A C a).mapCocone d) j
  uniq d m w := hom_ext fun a => (h a).uniq ((eval A C a).mapCocone d) (m.app a) fun j => congr(($(w j)).app a)

variable (F)

@[simps] def actNat (m : s ∈ A.hom a b) : F ⋙ eval A C a ⟶ F ⋙ eval A C b := ⟨fun j => (F.obj j).act a b s, fun _ _ f => ((F.map f).comm m).symm⟩

abbrev flipDiagram : A.Mod (I ⥤ C) := ofPartial (F ⋙ eval A C ·) (fun _ _ _ => actNat F) (fun _ => by ext; simp)
  (fun h k => by ext; simp [act_add _ h k]) fun h k => by ext; simp [act_mul _ h k]

instance [HasLimitsOfShape I C] : (lim : (I ⥤ C) ⥤ C).Additive := ⟨by intros; apply limit.hom_ext; simp⟩

instance [HasColimitsOfShape I C] : (colim : (I ⥤ C) ⥤ C).Additive := ⟨by intros; apply colimit.hom_ext; simp⟩

def limitCone [HasLimitsOfShape I C] : LimitCone F :=
  ⟨⟨(flipDiagram F).map lim, fun j => ⟨fun a => limit.π (F ⋙ eval A C a) j, fun m => by simp [m]⟩,
    fun _ _ f => hom_ext fun a => (limit.cone (F ⋙ eval A C a)).π.naturality f⟩, isLimit fun a => limit.isLimit (F ⋙ eval A C a)⟩

def colimitCocone [HasColimitsOfShape I C] : ColimitCocone F :=
  ⟨⟨(flipDiagram F).map colim, fun j => ⟨fun a => colimit.ι (F ⋙ eval A C a) j, fun m => by simp [m]⟩,
    fun _ _ f => hom_ext fun a => (colimit.cocone (F ⋙ eval A C a)).ι.naturality f⟩, isColimit fun a => colimit.isColimit (F ⋙ eval A C a)⟩

instance [HasLimitsOfShape I C] : HasLimitsOfShape I (A.Mod C) := ⟨fun F => .mk (limitCone F)⟩

instance [HasColimitsOfShape I C] : HasColimitsOfShape I (A.Mod C) := ⟨fun F => .mk (colimitCocone F)⟩

instance preservesLimits [HasLimitsOfShape I C] : PreservesLimitsOfShape I (eval A C a) :=
  ⟨fun {F} => preservesLimit_of_preserves_limit_cone (limitCone F).isLimit (limit.isLimit (F ⋙ eval A C a))⟩

instance preservesColimits [HasColimitsOfShape I C] : PreservesColimitsOfShape I (eval A C a) :=
  ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone (colimitCocone F).isColimit (colimit.isColimit (F ⋙ eval A C a))⟩

end

variable [Abelian C] [Abelian D] {M N P : A.Mod C} {u : M ⟶ N} {v : N ⟶ P}

instance : HasFiniteLimits (A.Mod C) := ⟨fun _ => inferInstance⟩

instance : HasFiniteColimits (A.Mod C) := ⟨fun _ => inferInstance⟩

instance : PreservesFiniteLimits (eval A C a) := ⟨fun _ _ _ => preservesLimits⟩

instance : PreservesFiniteColimits (eval A C a) := ⟨fun _ _ _ => preservesColimits⟩

instance : Abelian (A.Mod C) where
  toPreadditive := inferInstance
  __ := abelianOfFunctors (eval A C) isIso_of_app

instance [Mono u] : Mono (u.app a) := (eval A C a).map_mono u

instance [Epi u] : Epi (u.app a) := (eval A C a).map_epi u

theorem isZero_iff : IsZero N ↔ ∀ a, IsZero (N.obj a) := by simp [IsZero.iff_id_eq_zero, Mod.hom_ext_iff]

theorem exact_iff (S : ShortComplex (A.Mod C)) : S.Exact ↔ ∀ a, (S.map (eval A C a)).Exact := by
  simp only [ShortComplex.exact_iff_isZero_homology, isZero_iff]
  exact forall_congr' fun a => (S.mapHomologyIso (eval A C a)).isZero_iff.symm

theorem isShort_of {S : ShortComplex (A.Mod C)} (h : S.ShortExact) : IsShort S.f S.g := fun a => ⟨_, h.map_of_exact (eval A C a)⟩

theorem isShort_kernel (v : N ⟶ P) [Epi v] : IsShort (kernel.ι v) v := isShort_of (shortExact_kernel v)

theorem isShort_cokernel (u : M ⟶ N) [Mono u] : IsShort u (cokernel.π u) := isShort_of (shortExact_cokernel u)

namespace IsShort
variable (h : IsShort u v)
include h

theorem zero : u ≫ v = 0 := hom_ext fun a => (h a).1

theorem mono : Mono u := mono_of_app _ fun a => (h a).2.mono_f

theorem epi : Epi v := epi_of_app _ fun a => (h a).2.epi_g

theorem shortExact : (ShortComplex.mk u v h.zero).ShortExact := .mk' ((exact_iff _).2 fun a => (h a).2.exact) h.mono h.epi

theorem map (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsShort ((mapFunctor A F).map u) ((mapFunctor A F).map v) := fun a => ⟨_, (h a).2.map_of_exact F⟩

theorem len_eq [SemiLength C] (a) : len (N.obj a) = len (M.obj a) + len (P.obj a) := len_add _ (h a).2

end IsShort

theorem exact_mapFunctor (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    PreservesFiniteLimits (mapFunctor A F) ∧ PreservesFiniteColimits (mapFunctor A F) := by
  have := (mapFunctor A F).exact_tfae.out 1 4
  exact this.1 fun _ h => ((isShort_of h).map F).shortExact

instance (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] : PreservesFiniteLimits (mapFunctor A F) := (exact_mapFunctor F).1

instance (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] : PreservesFiniteColimits (mapFunctor A F) := (exact_mapFunctor F).2

theorem act_eq_zero_of_mono (u : M ⟶ N) [Mono u] (m : s ∈ A.hom a b) (h : N.act a b s = 0) : M.act a b s = 0 :=
  zero_of_comp_mono (u.app b) (by simp [u.comm m, h])

theorem act_eq_zero_of_epi (u : M ⟶ N) [Epi u] (m : s ∈ A.hom a b) (h : M.act a b s = 0) : N.act a b s = 0 :=
  zero_of_epi_comp (u.app a) (by simp [← u.comm m, h])

variable (N) {X : J → C}

theorem exists_sub (i : ∀ a, X a ⟶ N.obj a) [∀ a, Mono (i a)] (h : ∀ a b, ∀ s ∈ A.hom a b, ∃ f, f ≫ i b = i a ≫ N.act a b s) :
    ∃ act p q r, ∀ {a b s}, s ∈ A.hom a b → (⟨X, act, p, q, r⟩ : A.Mod C).act a b s ≫ i b = i a ≫ N.act a b s := by
  choose! f h using h
  exact ⟨f, fun a => by simp [← cancel_mono (i a), h, A.one_mem], fun {_ b _ _} p q => by simp [← cancel_mono (i b), h, p, q, add_mem p q, N.act_add],
    fun {_ _ c _ _} p q => by simp [← cancel_mono (i c), h, p, reassoc_of% h _ _ _ q, A.mul_mem p q, N.act_mul p q], h _ _ _⟩

abbrev quot (i : ∀ a, X a ⟶ N.obj a) (h : ∀ a b, ∀ s ∈ A.hom a b, i a ≫ N.act a b s ≫ cokernel.π (i b) = 0) : A.Mod C :=
  ofPartial (fun a => cokernel (i a)) (fun a b s m => cokernel.desc _ _ (h a b s m)) (fun _ => by ext; simp)
    (fun p q => by ext; simp [N.act_add p q]) fun p q => by ext; simp [N.act_mul p q]

abbrev toQuot (i : ∀ a, X a ⟶ N.obj a) (h) : N ⟶ N.quot i h := ⟨fun _ => cokernel.π _, fun m => by simp [m]⟩

instance (i : ∀ a, X a ⟶ N.obj a) (h) : Epi (N.toQuot i h) := epi_of_app _ fun _ => coequalizer.π_epi

variable {N} [SemiLength C]

theorem len_kernel (u : M ⟶ N) (a) : len ((kernel u).obj a) = len (M.obj a) - rank (u.app a) :=
  (len_congr (PreservesKernel.iso (eval A C a) u)).trans (RamanujanBound.len_kernel _)

theorem len_cokernel (u : M ⟶ N) (a) : len ((cokernel u).obj a) = len (N.obj a) - rank (u.app a) :=
  (len_congr (PreservesCokernel.iso (eval A C a) u)).trans (RamanujanBound.len_cokernel _)

end SteinbergForms.Lifting.Degrees.Mod
