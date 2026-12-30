import Gln.GaussianModel.QuaternionForms.Zeros.Product.Germ
import Gln.GaussianModel.QuaternionForms.Zeros.Defs
import Gln.GaussianModel.QuaternionForms.Spectral.Points.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function
open scoped NNReal

variable {J A A' B B' B'' B₁ R R' R'' R₁ ι ι' ι'' κ : Type} [NRing A] [NRing A'] [NRing B] [NRing B'] [NRing B''] [NRing B₁] [NRing R] [NRing R']
  [NRing R''] [NRing R₁] [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ]
  {Z : Variety B R ι} {Y : Variety B₁ R₁ κ} {P : Variety B' R' ι'} {Q : Variety B'' R'' ι''}

namespace Products

variable {φ : B →ᵣ B'} {ψ : B' →ᵣ B''} {l : ι ↪ ι'} {m : ι' ↪ ι''} {f : R →ᵣ R'} {h : R' →ᵣ R''}
  {x : Germ R (MvPowerSeries ι B)} {y : Germ R' (MvPowerSeries ι' B')} {w : Germ R'' (MvPowerSeries ι'' B'')}

def recast (φ : B →ᵣ B') (l : ι ↪ ι') : MvPowerSeries ι B →ᵣ MvPowerSeries ι' B' := (Series.renameHom l).comp φ.series

@[simp] theorem recast_apply (a) : recast φ l a = Series.rename l (φ.series a) := rfl
@[simp] theorem recast_id : recast (.id B) (.refl ι) = .id _ := by ext1; simp
@[simp] theorem recast_comp : (recast ψ m).comp (recast φ l) = recast (ψ.comp φ) (l.trans m) := by ext1; simp
@[simp] theorem recast_const : (recast φ l).comp (Series.constHom ι B) = (Series.constHom ι' B').comp φ := by ext1; simp

def Carries (x : Germ R (MvPowerSeries ι B)) (y : Germ R' (MvPowerSeries ι' B')) (φ : B →ᵣ B') (f : R →ᵣ R') (l : ι ↪ ι') : Prop :=
  ∃ g : 𝔖, y.comap f = g • x.map (recast φ l)

namespace Carries

theorem refl : Carries x x (.id B) (.id R) (.refl ι) := ⟨1, by simp⟩

theorem trans : Carries x y φ f l → Carries y w ψ h m → Carries x w (ψ.comp φ) (h.comp f) (l.trans m) :=
  fun ⟨g, e⟩ ⟨k, i⟩ => ⟨k * g, by simp [Germ.comap_comp, e, i, mul_smul]⟩

theorem apart (c : Carries x y φ f l) {α : A →ᵣ R} {β : A' →ᵣ R} (p : x.comap α ⫫ x.comap β) : y.comap (f.comp α) ⫫ y.comap (f.comp β) := by
  obtain ⟨g, e⟩ := c
  simp only [Germ.comap_comp, e, Germ.comap_copy, Germ.comap_map, smul_apart_smul]
  exact Germ.map_apart (Germ.map_apart p.symm).symm

theorem clears (c : Carries (germ Z.act) (germ P.act) φ f l) {a b} (p : Clears Z.act a b) : Clears P.act (f a) (f b) := c.elim fun _ => p.map

theorem compare : Carries x y φ f l → Carries x w (ψ.comp φ) (h.comp f) (l.trans m) →
    ∃ g : 𝔖, w.comap (h.comp f) = g • (y.comap f).map (recast ψ m) := fun ⟨g, e⟩ ⟨k, i⟩ => ⟨k * g⁻¹, by simp [e, i, mul_smul]⟩

end Carries

theorem Spans.carries [Finite J] {S : J → Type} [∀ j, NRing (S j)] {β : B →ᵣ R} {α : ∀ j, S j →ᵣ R} (s : Spans β α)
    (a : x.comap β = .of (Series.constHom ι B)) (b : y.comap (f.comp β) = .of ((Series.constHom ι' B').comp φ))
    (p : Pairwise fun i j => x.comap (α i) ⫫ x.comap (α j)) (q : Pairwise fun i j => y.comap (f.comp (α i)) ⫫ y.comap (f.comp (α j)))
    (e : ∀ j, ∃ g : 𝔖, y.comap (f.comp (α j)) = g • (x.comap (α j)).map (recast φ l)) : Carries x y φ f l := by
  obtain ⟨g, e⟩ := glue (fun i j n => Germ.map_apart (Germ.map_apart (p n).symm).symm) q e
  exact ⟨g, s.ext (by simp [← Germ.comap_comp, a, b]) fun j => by simp [← Germ.comap_comp, e]⟩

theorem carries_iff : Carries (germ Z.act) (germ P.act) φ f l ↔
    ∃ (g : 𝔖) (z : Frame), ∀ a, a ⫫ z → P.act (f a) = Series.rename l (φ.series ((g • Z.act) a)) :=
  exists_congr fun g => by rw [← Germ.map_copy]; exact germ_eq_frame

theorem carries (π : Z.Hom P) : Carries (germ Z.act) (germ P.act) π.base π.ring π.line := carries_iff.2 π.act_ring

variable (Z) in
@[simp] theorem germ_alg : (germ Z.act).comap Z.alg = .of (Series.constHom ι B) := germ_congr Z.act fun _ => Z.act_alg

theorem germ_base (e : ∀ c, f (Z.alg c) = P.alg (φ c)) : (germ P.act).comap (f.comp Z.alg) = .of ((Series.constHom ι' B').comp φ) := by
  rw [show f.comp Z.alg = P.alg.comp φ from NHom.ext e]; simp [Germ.comap_comp]

variable (Z) in
theorem clears_alg (c a) : Clears Z.act (Z.alg c) a := clears_of_germ (f := .id R) (by rw [germ_alg]; apart) c a

theorem hom_clears (π : Z.Hom P) {l n ξ} (o : l ∉ range π.line) (p : P.Param l n ξ) (a) : Clears P.act (π.ring a) ξ := fun g h q r s => by
  obtain ⟨b, e, t⟩ := π.ring.exists_preimage_apart (a := g • a) (z := (h • ξ, P.act)) (by simpa using ⟨q, r⟩)
  rw [← map_smul, ← e]
  refine π.apart (n := n) o ?_ (apart_prod.1 t).1 (apart_prod.1 t).2 s
  obtain ⟨c, ⟨⟨k, i⟩, len⟩, rfl⟩ := p
  refine ⟨h • c, ⟨⟨k * h⁻¹, by simpa [mul_smul] using i⟩, fun x => ?_⟩, map_smul ..⟩
  rw [← len]; exact x.len_smul h

theorem indep_iff {π : Z.Hom P} {σ : Y.Hom P} :
    π.Indep σ ↔ (∀ i j, π.line i ≠ σ.line j) ∧ (germ P.act).comap π.ring ⫫ (germ P.act).comap σ.ring := by
  refine ⟨fun ⟨l, ρ, τ, a, b, p⟩ => ⟨l, ?_⟩, fun ⟨l, h⟩ => ?_⟩
  · have : ρ.Unital := ⟨by simp [← a.one]⟩
    have : τ.Unital := ⟨by simp [← b.one]⟩
    rw [Germ.comap_germ, Germ.comap_germ, germ_eq.2 a, germ_eq.2 b]; apart
  · obtain ⟨ρ, _, e, p⟩ := Germ.exists_apart h
    obtain ⟨τ, _, k, q⟩ := Germ.exists_apart p.symm
    exact ⟨l, ρ, τ, germ_eq.1 e.symm, germ_eq.1 k.symm, q.symm⟩

variable (B R) in
structure Leg where
  (k A : Type)
  [field : OpField k]
  [ring : NRing A]
  line : Line k A
  const : k →ᵣ B
  incl : A →ᵣ R

attribute [instance] Leg.field Leg.ring

def leg (Z : Variety B R ι) (φ : B →ᵣ B') (f : R →ᵣ R') (i : ι) : Leg B' R' := ⟨_, _, Z.line i, φ.comp (Z.const i), f.comp (Z.incl i)⟩

def Leg.Param (L : Leg B R) (n : ℝ≥0) (ξ : R) : Prop := ∃ a, IsParam L.line.act L.line.depth n a ∧ L.incl a = ξ
def Leg.Fits (L : Leg B R) (x : Germ R (MvPowerSeries ι B)) (i : ι) : Prop := Carries (germ L.line.act) x L.const L.incl (.punit i)

theorem param_leg {i n ξ} : (leg Z φ f i).Param n ξ ↔ ∃ a, Z.Param i n a ∧ f a = ξ :=
  ⟨fun ⟨a, p, e⟩ => ⟨_, ⟨a, p, rfl⟩, e⟩, fun ⟨_, ⟨a, p, k⟩, e⟩ => ⟨a, p, (congrArg f k).trans e⟩⟩

variable (Z) in
theorem germ_lines : (∀ i, Carries (germ (Z.line i).act) (germ Z.act) (Z.const i) (Z.incl i) (.punit i)) ∧
    Pairwise fun i j => (germ Z.act).comap (Z.incl i) ⫫ (germ Z.act).comap (Z.incl j) := by
  obtain ⟨g, z, p, e⟩ := Z.act_incl
  have k (i) : (germ Z.act).comap (Z.incl i) = (germ (g i • (Z.line i).act)).map (recast (Z.const i) (.punit i)) := germ_congr z (e i)
  exact ⟨fun i => ⟨g i, (k i).trans (Germ.map_copy (x := germ _))⟩, fun i j n => by have := p n; simp only [k] at *; apart⟩

theorem Carries.fits (c : Carries (germ Z.act) y φ f l) (i) : (leg Z φ f i).Fits y (l i) := ((germ_lines Z).1 i).trans c

theorem Carries.legs (c : Carries (germ Z.act) y φ f l) {i j} (n : i ≠ j) : y.comap (leg Z φ f i).incl ⫫ y.comap (leg Z φ f j).incl :=
  c.apart ((germ_lines Z).2 n)

theorem legs_apart {φ₁ : B₁ →ᵣ B'} {f₁ : R₁ →ᵣ R'} (p : y.comap f ⫫ y.comap f₁) (i j) :
    y.comap (leg Z φ f i).incl ⫫ y.comap (leg Y φ₁ f₁ j).incl := by
  change y.comap (f.comp (Z.incl i)) ⫫ y.comap (f₁.comp (Y.incl j))
  simp only [Germ.comap_comp]
  exact Germ.comap_apart (Germ.comap_apart p.symm).symm

theorem act_legs (L : ι → Leg B R) (f : ∀ i, (L i).Fits x i) (p : Pairwise fun i j => x.comap (L i).incl ⫫ x.comap (L j).incl)
    {ρ : Act R (MvPowerSeries ι B)} [ρ.Unital] (e : germ ρ = x) :
    ∃ (g : ι → 𝔖) (z : Frame), (Pairwise fun i j => g i • (L i).line.act ⫫ g j • (L j).line.act) ∧
      ∀ i a, a ⫫ z → ρ ((L i).incl a) = Series.inVar i ((L i).const.series ((g i • (L i).line.act) a)) := by
  subst e
  choose g e using f
  obtain ⟨h, k, q⟩ := spread p fun i => g i • (L i).line.act
  simp only [← mul_smul] at q
  obtain ⟨z, l⟩ := exists_frame (ρ, fun i => (h i * g i) • (L i).line.act)
  refine ⟨_, z, q, fun i a r => ?_⟩
  have t := (k i).symm.trans (congrArg (h i • ·) (e i))
  rw [← mul_smul, ← Germ.map_copy] at t
  have t : (ρ.comp (L i).incl.toAct).Agrees ((recast (L i).const (.punit i)).toAct.comp ((h i * g i) • (L i).line.act)) := germ_eq.1 t
  obtain ⟨u, w⟩ := apart_prod.1 (l.of_frame r)
  have := w.symm.apart_apply_dependent i
  exact t.apply_hom u (by apart)

def mkVariety [HasConst B] {alg : B →ᵣ R} (s : alg.Serves) (ρ : Act R (MvPowerSeries ι B)) [ρ.Unital]
    (a : (germ ρ).comap alg = .of (Series.constHom ι B)) (L : ι → Leg B R) (f : ∀ i, (L i).Fits (germ ρ) i)
    (p : Pairwise fun i j => (germ ρ).comap (L i).incl ⫫ (germ ρ).comap (L j).incl) : Variety B R ι :=
  have t : (ρ.comp alg.toAct).Agrees (Series.constHom ι B).toAct := germ_eq.1 a
  { alg, hasConst_base := ‹_›, serves := s, act := ρ, act_alg := fun h => t.apply_hom h (by apart), k := fun i => (L i).k, A := fun i => (L i).A,
    line := fun i => (L i).line, const := fun i => (L i).const, incl := fun i => (L i).incl, act_incl := act_legs L f p rfl }

theorem exists_variety [HasConst B] {alg : B →ᵣ R} (s : alg.Serves) (a : x.comap alg = .of (Series.constHom ι B)) (L : ι → Leg B R)
    (f : ∀ i, (L i).Fits x i) (p : Pairwise fun i j => x.comap (L i).incl ⫫ x.comap (L j).incl) :
    ∃ Z : Variety B R ι, Z.alg = alg ∧ germ Z.act = x ∧ ∀ i, Z.Param i = (L i).Param := by
  induction x with | _ ρ
  exact ⟨mkVariety s ρ a L f p, rfl, rfl, fun _ => rfl⟩

@[simps base ring line] def mkHom (c : Carries (germ Z.act) (germ P.act) φ f l) (alg : ∀ c, f (Z.alg c) = P.alg (φ c))
    (param : ∀ i n ξ, P.Param (l i) n ξ ↔ ∃ a, Z.Param i n a ∧ f a = ξ) (apart : ∀ j ∉ range l, ∀ n ξ, P.Param j n ξ → ∀ a, Clears P.act (f a) ξ) :
    Z.Hom P :=
  ⟨φ, f, l, alg, param _ _ _, carries_iff.1 c, fun o p q r s => (apart _ o _ _ p _).apart (f.apart q) (f.apart r) s⟩

end Products

namespace Variety.Hom
open Products

variable (Z) in
@[simps base ring line] protected def id : Z.Hom Z where
  base := .id B
  ring := .id R
  line := .refl ι
  ring_alg _ := rfl
  param := by simp
  act_ring := carries_iff.1 .refl
  apart o := (o ⟨_, rfl⟩).elim

@[simps base ring line] def comp (σ : P.Hom Q) (π : Z.Hom P) : Z.Hom Q where
  base := σ.base.comp π.base
  ring := σ.ring.comp π.ring
  line := π.line.trans σ.line
  ring_alg := by simp [π.ring_alg, σ.ring_alg]
  param := by simp [σ.param, π.param]
  act_ring := carries_iff.1 ((carries π).trans (carries σ))
  apart {l n ξ a} o p q r s := by
    refine Clears.apart ?_ (NHom.apart _ q) (NHom.apart _ r) s
    by_cases m : l ∈ range σ.line
    · obtain ⟨j, rfl⟩ := m
      obtain ⟨b, t, rfl⟩ := σ.param.1 p
      exact (carries σ).clears (hom_clears π (fun ⟨i, e⟩ => o ⟨i, by simp [e]⟩) t a)
    · exact hom_clears σ m p _

variable {π : Z.Hom P} {σ : Y.Hom P}

@[symm] theorem Indep.symm (h : π.Indep σ) : σ.Indep π := indep_iff.2 ⟨fun i j => (h.line j i).symm, (indep_iff.1 h).2.symm⟩

theorem Indep.enlarge (h : π.Indep σ) (τ : P.Hom Q) : (τ.comp π).Indep (τ.comp σ) :=
  indep_iff.2 ⟨fun i j => τ.line.injective.ne (h.line i j), (carries τ).apart (indep_iff.1 h).2⟩

theorem Indep.restrict (h : π.Indep σ) (τ : Q.Hom Z) : (π.comp τ).Indep σ :=
  indep_iff.2 ⟨fun _ j => h.line _ j, by rw [comp_ring, Germ.comap_comp]; exact Germ.comap_apart (indep_iff.1 h).2⟩

end Variety.Hom
end QuaternionForms
