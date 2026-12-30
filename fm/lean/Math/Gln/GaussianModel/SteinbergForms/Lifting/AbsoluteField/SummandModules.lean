import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.TorsionModules
import Gln.GaussianModel.SteinbergForms.Lifting.Amalgam.RankRings

noncomputable section

namespace SteinbergForms.Lifting.Field
open CategoryTheory Limits RamanujanBound Degrees Finset

variable {B J R R' : Type} [Ring B] [Algebra ℚ B] [Ring R] [Ring R'] {A : Degrees B J} {C : Type} [SmallCategory C] [Abelian C] {Y Y' Y'' : C}

@[ext] structure Action (A : Degrees B J) (σ : J → Type) [∀ a, Fintype (σ a)] (R : Type) [Ring R] where
  act (a b : J) : σ a → σ b → B →+ R
  act_mul {a b c s t} : s ∈ A.hom b c → t ∈ A.hom a b → ∀ x z, ∑ y, act b c y z s * act a b x y t = act a c x z (s * t)

variable (R C) in
structure Coef where
  obj : C
  act : R →+* End obj

def Coef.hom (E : Coef R C) : R →+ (E.obj ⟶ E.obj) := E.act.toAddMonoidHom
@[reassoc] theorem Coef.hom_comp (E : Coef R C) (x y) : E.hom x ≫ E.hom y = E.hom (y * x) := (E.act.map_mul y x).symm
@[simp] theorem Coef.hom_one (E : Coef R C) : E.hom 1 = 𝟙 _ := E.act.map_one

abbrev Coef.of (Y : C) (f : R → (Y ⟶ Y)) (one : f 1 = 𝟙 _) (add : ∀ x y, f (x + y) = f x + f y) (mul : ∀ x y, f (x * y) = f y ≫ f x) : Coef R C :=
  ⟨Y, .mk' ⟨⟨f, one⟩, mul⟩ add⟩

@[simp] theorem Coef.hom_of (Y : C) (f : R → _) (a b c x) : (Coef.of Y f a b c).hom x = f x := rfl

abbrev Coef.comap (E : Coef R C) (f : R' →+* R) : Coef R' C := ⟨E.obj, E.act.comp f⟩
@[simp] theorem Coef.hom_comap (E : Coef R C) (f : R' →+* R) (x) : (E.comap f).hom x = E.hom (f x) := rfl

def Coef.rk [SemiLength C] (E : Coef R C) (x : R) : ℝ := rank (E.hom x)
@[simp] theorem Coef.rk_one [SemiLength C] (E : Coef R C) : E.rk 1 = len E.obj := by simp [rk]

attribute [local simp] Preadditive.sum_comp Preadditive.comp_sum
variable {σ : J → Type} [∀ a, Fintype (σ a)]

theorem Coef.sum_comp {α : Type} [Fintype α] (E : Coef R C) (x y : α → R) {z} (e : ∑ i, y i * x i = z) {X Y} (f : X ⟶ _) (g : _ ⟶ Y) :
    ∑ i, f ≫ E.hom (x i) ≫ E.hom (y i) ≫ g = f ≫ E.hom z ≫ g := by simp [← e, E.hom_comp_assoc]

namespace Action
variable (ρ τ : Action A σ R) (E E' E'' : Coef R C) {a b : J} {s : B}

def map (f : R →+* R') : Action A σ R' := ⟨fun a b x y => f.toAddMonoidHom.comp (ρ.act a b x y), fun h k => by simp [← ρ.act_mul h k]⟩
@[simp] theorem map_act (f : R →+* R') (x y) : (ρ.map f).act a b x y s = f (ρ.act a b x y s) := rfl

theorem mul_one (h : s ∈ A.hom a b) (x z) : ∑ y, ρ.act a b y z s * ρ.act a a x y 1 = ρ.act a b x z s := by simp [ρ.act_mul h (A.one_mem _)]

structure Presents (N : A.Mod C) where
  ι (a : J) : σ a → (N.obj a ⟶ E.obj)
  π (a : J) : σ a → (E.obj ⟶ N.obj a)
  total (a : J) : ∑ x, ι a x ≫ π a x = 𝟙 _
  entry {a b : J} {s : B} : s ∈ A.hom a b → ∀ x y, π a x ≫ N.act a b s ≫ ι b y = E.hom (ρ.act a b x y s)

theorem exists_mod : ∃ N, Nonempty (ρ.Presents E N) := by
  let M (a b s) := biproduct.matrix fun x y => E.hom (ρ.act a b x y s)
  have mul {a b c s t} (m : s ∈ A.hom b c) (n : t ∈ A.hom a b) : M a b t ≫ M b c s = M a c (s * t) := by
    ext; simp [M, biproduct.lift_desc, ← ρ.act_mul m n, E.hom_comp]
  choose X i p h k using fun a => IsIdempotentComplete.idempotents_split _ (M a a 1) (by simp [mul, A.one_mem])
  refine ⟨⟨X, fun a b s => i a ≫ M a b s ≫ p b, by simp [← k, h], fun {a b s t} _ _ => by simp [show M a b (s + t) = M a b s + M a b t by ext; simp [M]],
    fun m n => by simp [reassoc_of% k, reassoc_of% mul m (A.one_mem _), reassoc_of% mul m n]⟩,
    ⟨fun a x => i a ≫ biproduct.π _ x, fun a x => biproduct.ι (fun _ => E.obj) x ≫ p a, fun a => ?_, fun m x y => ?_⟩⟩
  · simpa [h, -biproduct.total] using i a ≫= biproduct.total =≫ p a
  simp [reassoc_of% k, reassoc_of% mul m (A.one_mem _), reassoc_of% mul (A.one_mem _) m]; simp [M]

def on : A.Mod C := (ρ.exists_mod E).choose
def frame : ρ.Presents E (ρ.on E) := (ρ.exists_mod E).choose_spec.some

namespace Presents
variable {ρ τ E E'} {N N' : A.Mod C} (p : ρ.Presents E N) (q : τ.Presents E' N')

theorem sum (a) (f : Y ⟶ _) (g : _ ⟶ Y') : ∑ x, f ≫ p.ι a x ≫ p.π a x ≫ g = f ≫ g := by simpa using f ≫= p.total a =≫ g
theorem ext {f g : Y ⟶ N.obj a} (h : ∀ x, f ≫ p.ι a x = g ≫ p.ι a x) : f = g := by
  rw [← Category.comp_id f, ← p.sum]; simp only [reassoc_of% h]; simp only [p.sum, Category.comp_id g]
theorem ext' {f g : N.obj a ⟶ Y} (h : ∀ x, p.π a x ≫ f = p.π a x ≫ g) : f = g := by
  rw [← Category.id_comp f, ← p.sum]; simp only [h, p.sum, Category.id_comp g]
@[reassoc] theorem π_ι (x y) : p.π a x ≫ p.ι a y = E.hom (ρ.act a a x y 1) := by simp [← p.entry (A.one_mem a)]

include p in
theorem ranks [SemiLength C] (m : A.Block) : N.ranks m =
    rank (biproduct.matrix fun (i : Σ i, σ (m.src i)) (j : Σ j, σ (m.tgt j)) => E.hom (ρ.act _ _ i.2 j.2 (m.entry i.1 j.1))) := by
  let u := biproduct.desc fun i : Σ i, σ (m.src i) => p.π _ i.2 ≫ biproduct.ι (N.obj <| m.src ·) i.1
  let v := biproduct.lift fun j : Σ j, σ (m.tgt j) => biproduct.π (N.obj <| m.tgt ·) j.1 ≫ p.ι _ j.2
  have : Epi u := ⟨fun f g e => biproduct.hom_ext' _ _ fun i => p.ext' fun x => by simpa [u] using biproduct.ι _ ⟨i, x⟩ ≫= e⟩
  have : Mono v := ⟨fun f g e => biproduct.hom_ext _ _ fun i => p.ext fun x => by simpa [v] using e =≫ biproduct.π _ ⟨i, x⟩⟩
  rw [Mod.ranks, ← rank_comp_mono _ v, ← rank_epi_comp u]
  congr 1; ext; simp [u, v, -biproduct.ι_matrix_assoc, p.entry (m.mem ..)]

include p in
theorem len_le [SemiLength C] (a) : len (N.obj a) ≤ Fintype.card (σ a) * len E.obj := by
  grw [← rank_id, ← p.total, rank_sum_le, rank_comp_le_mid]; simp

theorem exists_hom' (u : J → (E.obj ⟶ E'.obj)) (h : ∀ a b, ∀ s ∈ A.hom a b, ∀ x z,
    ∑ y, E.hom (ρ.act a a x y 1) ≫ u a ≫ E'.hom (τ.act a b y z s) = E.hom (ρ.act a b x z s) ≫ u b) : ∃ f : N ⟶ N', ∀ a x, f.app a ≫ q.ι a x = p.ι a x ≫ u a := by
  have k {a b s} (m : s ∈ A.hom a b) z : (∑ x, p.ι a x ≫ u a ≫ q.π a x) ≫ N'.act a b s ≫ q.ι b z = N.act a b s ≫ p.ι b z ≫ u b :=
    p.ext' fun x => by simp [q.entry m, p.π_ι_assoc, reassoc_of% p.entry m, h _ _ _ m]
  have e a := k (A.one_mem a)
  simp only [Mod.act_one, Category.id_comp] at e
  exact ⟨⟨fun a => ∑ x, p.ι a x ≫ u a ≫ q.π a x, fun m => q.ext fun z => by simp only [Category.assoc, k m, e]⟩, e⟩

theorem exists_hom (u : E.obj ⟶ E'.obj) (h : ∀ a b, ∀ s ∈ A.hom a b, ∀ x z,
    ∑ y, E.hom (ρ.act a a x y 1) ≫ u ≫ E'.hom (τ.act a b y z s) = E.hom (ρ.act a b x z s) ≫ u) : ∃ f : N ⟶ N', ∀ a x, f.app a ≫ q.ι a x = p.ι a x ≫ u :=
  p.exists_hom' q _ h

end Presents

theorem ranks_on [SemiLength C] (m : A.Block) : (ρ.on E).ranks m =
    rank (biproduct.matrix fun (i : Σ i, σ (m.src i)) (j : Σ j, σ (m.tgt j)) => E.hom (ρ.act _ _ i.2 j.2 (m.entry i.1 j.1))) := (ρ.frame E).ranks m

theorem len_le [SemiLength C] (a) : len ((ρ.on E).obj a) ≤ Fintype.card (σ a) * len E.obj := (ρ.frame E).len_le a

variable {E E' E''}

theorem ext_on {u : E.obj ⟶ E'.obj} {v : E'.obj ⟶ E''.obj} {w} (e : (ShortComplex.mk u v w).ShortExact) (h : ∀ x, u ≫ E'.hom x = E.hom x ≫ u)
    (k : ∀ x, v ≫ E''.hom x = E'.hom x ≫ v) : (ρ.on E).Ext (ρ.on E') (ρ.on E'') := by
  have : Mono u := e.mono_f
  have : Epi v := e.epi_g
  have P := ρ.frame E; have Q := ρ.frame E'; have T := ρ.frame E''
  obtain ⟨f, p⟩ := P.exists_hom Q u fun _ _ _ m x z => by rw [← ρ.mul_one m x z]; simp [h, E.hom_comp_assoc]
  obtain ⟨g, q⟩ := Q.exists_hom T v fun _ _ _ m x z => by rw [← ρ.mul_one m x z]; simp [k, E'.hom_comp_assoc]
  have r a x : Q.π a x ≫ g.app a = v ≫ T.π a x := T.ext (by simp [q, Q.π_ι_assoc, T.π_ι, k])
  refine ⟨f, g, fun a => ⟨T.ext (by simp [q, reassoc_of% p, w]), .mk' ?_
    ⟨fun _ _ (e : _ ≫ f.app a = _ ≫ f.app a) => P.ext fun x => (cancel_mono u).1 (by simp [← p, reassoc_of% e])⟩
    ⟨fun _ _ (e : g.app a ≫ _ = g.app a ≫ _) => T.ext' fun x => (cancel_epi v).1 (by simp [← reassoc_of% r, e])⟩⟩⟩
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun X t (z : t ≫ g.app a = 0) => ?_
  have l x : ∃ y, y ≫ u = t ≫ Q.ι a x := e.exact.lift' _ (by simp [← q, reassoc_of% z])
  choose y l using l
  exact ⟨X, 𝟙 _, inferInstance, ∑ x, y x ≫ P.π a x, Q.ext fun _ => by simp [p, P.π_ι_assoc, ← h, reassoc_of% l, ← Q.π_ι, Q.sum]⟩

def Maps (u : R) : Prop := ∀ a b, ∀ s ∈ A.hom a b, ∀ x z, ∑ y, τ.act a b y z s * u * ρ.act a a x y 1 = u * ρ.act a b x z s

variable {ρ τ} {u : R}

theorem Maps.of_commute (h : ∀ a b x y s, Commute (ρ.act a b x y s) u) : Maps ρ ρ u := fun a b s m x z => by
  simp only [(h ..).eq, mul_assoc, ← mul_sum, ρ.mul_one m]

variable (E) in
theorem Maps.exists_hom (h : Maps ρ τ u) : ∃ f : ρ.on E ⟶ τ.on E, ∀ a x, f.app a ≫ (τ.frame E).ι a x = (ρ.frame E).ι a x ≫ E.hom u :=
  Presents.exists_hom _ _ _ fun a b s m x z => by simp [E.hom_comp, ← h a b s m]

end Action

theorem Coef.exists_step [SemiLength C] (E : Coef R C) {π : R} (c : ∀ x, Commute π x) (ρ : Action A σ R) : ∃ P E' : Coef R C,
    (ρ.on P).Ext (ρ.on E) (ρ.on E') ∧ (∀ x, E'.rk x = E.rk (π * x)) ∧ ∀ x y, y * x = π → P.rk x = E.rk x - E.rk π := by
  obtain ⟨f, h⟩ : ∃ f : R → (kernel (E.hom π) ⟶ kernel (E.hom π)), ∀ x, f x ≫ kernel.ι _ = kernel.ι _ ≫ E.hom x :=
    ⟨fun x => kernel.map _ _ (E.hom x) (E.hom x) (by simp [E.hom_comp, (c x).eq]), by simp⟩
  obtain ⟨g, k⟩ : ∃ g : R → (Abelian.coimage (E.hom π) ⟶ Abelian.coimage (E.hom π)), ∀ x, cokernel.π _ ≫ g x = E.hom x ≫ cokernel.π _ :=
    ⟨fun x => cokernel.map _ _ _ _ (h x).symm, by simp⟩
  refine ⟨.of _ f (by ext; simp [h]) (fun _ _ => by ext; simp [h]) fun _ _ => by ext; simp [h, reassoc_of% h, E.hom_comp],
    .of _ g (by ext; simp [k]) (fun _ _ => by ext; simp [k]) fun _ _ => by ext; simp [k, reassoc_of% k, E.hom_comp_assoc],
    ρ.ext_on (shortExact_cokernel (kernel.ι (E.hom π))) (fun x => (h x).symm) k, fun x => ?_, fun x y e => ?_⟩
  · change rank (g x) = rank _
    rw [← rank_epi_comp (cokernel.π (kernel.ι (E.hom π))) (g x), k, ← rank_comp_mono (E.hom x ≫ cokernel.π (kernel.ι (E.hom π))) (Abelian.factorThruCoimage (E.hom π))]; simp only [Category.assoc, cokernel.π_desc, E.hom_comp]
  have := rank_comp_eq (E.hom x) (E.hom y)
  rw [E.hom_comp, e, ← h, rank_comp_mono] at this
  change rank (f x) = rank _ - rank _; linarith

end SteinbergForms.Lifting.Field
