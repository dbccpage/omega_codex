import Gln.GaussianModel.Ramanujan.Sheaf.Elements
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

noncomputable section

namespace RamanujanBound.LeafTransversalData

open CategoryTheory Filter Topology TensorProduct Variety

variable {k : Type} [Field k] {X Y : Variety k} (f : Variety.Map Y X) (U : Type) [AddCommGroup U] [Module k U] (δ : X.G)

structure Level (Q : ℕ) (D : Type) [SmallCategory D] [Abelian D] where
  N : Type
  [group : AddCommGroup N]
  [module : Module (FreydMitchellRing D) N]
  sheaf : X.G → Y.Sheaf D
  incl (g : X.G) (b : Y.G) : (FreydMitchellEmbedding D).obj ((sheaf g).obj b) →ₗ[FreydMitchellRing D] N
  injective (g : X.G) (b : Y.G) : Function.Injective (incl g b)
  std : Y.A → Module.End (FreydMitchellRing D) N
  root : X.A →+* Module.End (FreydMitchellRing D) N
  op : U →+ Module.End (FreydMitchellRing D) N
  incl_act {g : X.G} {b b' : Y.G} {y : Y.A} (w) : y ∈ Y.deg (b' - b) → incl g b' ((FreydMitchellEmbedding D).map ((sheaf g).act b b' y) w) = std y (incl g b w)
  root_pow (x : X.A) : root (x ^ Q) = std (f.ring x)
  op_smul (a : k) (u : U) : op (a • u) = root (algebraMap k X.A a) * op u
  std_root (y : Y.A) (x : X.A) : Commute (std y) (root x)
  std_op (y : Y.A) (u : U) : Commute (std y) (op u)
  root_op (x : X.A) (u : U) : Commute (root x) (op u)
  root_mem {a l : X.G} {x : X.A} (g b w) : x ∈ X.deg (Q • a + l) → ∃ w', incl (l + g) (f.deg a + b) w' = root x (incl g b w)
  op_mem (u : U) (g b w) : ∃ w', incl (δ + g) b w' = op u (incl g b w)

attribute [instance] Level.group Level.module

namespace Level

variable {f U δ} {Q : ℕ} {D : Type} [SmallCategory D] [Abelian D] (L L' : Level f U δ Q D) {g g' g'' : X.G} {b b' b'' : Y.G}
  {S T : Module.End (FreydMitchellRing D) L.N}

theorem std_mem {y : Y.A} (g w) (h : y ∈ Y.deg (b' - b)) : ∃ w', L.incl g b' w' = L.std y (L.incl g b w) := ⟨_, L.incl_act w h⟩

def word : X.A ⊗[k] U →+ Module.End (FreydMitchellRing D) L.N :=
  liftAddHom ((AddMonoidHom.mul.comp L.root.toAddMonoidHom).compl₂ L.op) fun a x u => by
    simp [L.op_smul, Algebra.smul_def, mul_comm _ x, mul_assoc]

@[simp] theorem word_tmul (x : X.A) (u : U) : L.word (x ⊗ₜ u) = L.root x * L.op u := rfl

def Gives (T : Module.End (FreydMitchellRing D) L.N) (u : (L.sheaf g).obj b ⟶ (L.sheaf g').obj b') : Prop :=
  ∀ w, L.incl g' b' ((FreydMitchellEmbedding D).map u w) = T (L.incl g b w)

def IsHom (φ : L.sheaf 0 ⟶ L'.sheaf 0) : Prop :=
  ∃ Φ : L.N →ₗ[FreydMitchellRing D] L'.N, (∀ b w, L'.incl 0 b ((FreydMitchellEmbedding D).map (φ.app b) w) = Φ (L.incl 0 b w)) ∧
    (∀ g b w, ∃ w', L'.incl g b w' = Φ (L.incl g b w)) ∧ (∀ x n, Φ (L.root x n) = L'.root x (Φ n)) ∧ ∀ u n, Φ (L.op u n) = L'.op u (Φ n)

variable {L L'}

theorem exists_map {W : D} (T : (FreydMitchellEmbedding D).obj W →ₗ[FreydMitchellRing D] L.N) (h : ∀ w, ∃ w', L.incl g b w' = T w) :
    ∃ u : W ⟶ _, ∀ w, L.incl g b ((FreydMitchellEmbedding D).map u w) = T w := by
  choose v h using h
  exact ⟨(FreydMitchellEmbedding D).preimage (ModuleCat.ofHom ⟨⟨v, fun _ _ => L.injective g b (by simp [h])⟩, fun _ _ => L.injective g b (by simp [h])⟩), fun w => by
    rw [Functor.map_preimage]; exact h w⟩

theorem hom_ext {W : D} {u v : W ⟶ (L.sheaf g).obj b} (h : ∀ w, L.incl g b ((FreydMitchellEmbedding D).map u w) = L.incl g b ((FreydMitchellEmbedding D).map v w)) : u = v :=
  (FreydMitchellEmbedding D).map_injective (by ext w; exact L.injective _ _ (h w))

variable {u u' : (L.sheaf g).obj b ⟶ (L.sheaf g').obj b'} {v : (L.sheaf g').obj b' ⟶ (L.sheaf g'').obj b''}

theorem Gives.comp (h : L.Gives S u) (h' : L.Gives T v) : L.Gives (T * S) (u ≫ v) := fun w => by simp [← h w, ← h' _]

theorem Gives.add (h : L.Gives S u) (h' : L.Gives T u') : L.Gives (S + T) (u + u') := fun w => by simp [← h w, ← h' w]

theorem Gives.unique (h : L.Gives T u) (h' : L.Gives T u') : u = u' := hom_ext fun w => (h w).trans (h' w).symm

end Level

structure Levels (p : ℕ) (D : ℕ → Type) [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)] where
  level (e : ℕ) : Level f U δ (p ^ e) (D e)
  bdd (g : X.G) (b : Y.G) : isBdd (hyperfilter ℕ) D fun e => ((level e).sheaf g).obj b
  iso (t : X.Form) (b : Y.G) (u : ∀ e, ((level e).sheaf 0).obj b ⟶ ((level e).sheaf t.deg).obj b) : t.val ∉ X.torsion X.A →
    (∀ e, (level e).Gives ((level e).root t.val) (u e)) → Tendsto (fun e => isoError (u e)) (hyperfilter ℕ) (𝓝 0)

namespace Levels

variable {f U δ} {p : ℕ} {D : ℕ → Type} [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)] (L L' : Levels f U δ p D)
  {g g' g'' : X.G} {b b' b'' : Y.G}

abbrev family (g : X.G) : Y.Sheaf (BddFamily (hyperfilter ℕ) D) where
  obj b := ⟨fun e => ((L.level e).sheaf g).obj b, L.bdd g b⟩
  act a b := .mk' (fun y => BddFamily.homMk fun e => ((L.level e).sheaf g).act a b y) fun _ _ => BddFamily.hom_ext fun _ => map_add ..
  act_of_ne h n := BddFamily.hom_ext fun _ => GrMod.act_of_ne _ h n
  act_one a := BddFamily.hom_ext fun _ => GrMod.act_one _ a
  act_mul c y h e := BddFamily.hom_ext fun _ => GrMod.act_mul _ c y h e

abbrev sheaf (g : X.G) : Y.Sheaf (Ultra (hyperfilter ℕ) D) := (L.family g).map (NullSerreQuotient.Q _)

abbrev lim (u : ∀ e, ((L.level e).sheaf g).obj b ⟶ ((L'.level e).sheaf g').obj b') : (L.sheaf g).obj b ⟶ (L'.sheaf g').obj b' :=
  (NullSerreQuotient.Q _).map (BddFamily.homMk (X := (L.family g).obj b) (Y := (L'.family g').obj b') u)

theorem lim_comp (L'' : Levels f U δ p D) (u : ∀ e, ((L.level e).sheaf g).obj b ⟶ ((L'.level e).sheaf g').obj b')
    (v : ∀ e, _ ⟶ ((L''.level e).sheaf g'').obj b'') : L.lim L' u ≫ L'.lim L'' v = L.lim L'' fun e => u e ≫ v e := ((NullSerreQuotient.Q _).map_comp ..).symm

@[simps] def map (φ : ∀ e, (L.level e).sheaf g ⟶ (L'.level e).sheaf g') : L.sheaf g ⟶ L'.sheaf g' where
  app b := L.lim L' fun e => (φ e).app b
  comm a b y := (L.lim_comp L L' ..).trans <| .trans (congrArg (L.lim L') (funext fun e => (φ e).comm a b y)) (L.lim_comp L' L' ..).symm

def Gives (T : ∀ e, Module.End (FreydMitchellRing (D e)) (L.level e).N) (m : (L.sheaf g).obj b ⟶ (L.sheaf g').obj b') : Prop :=
  ∃ u, (∀ e, (L.level e).Gives (T e) (u e)) ∧ L.lim L u = m

variable {L} {S T : ∀ e, Module.End (FreydMitchellRing (D e)) (L.level e).N} {m m' : (L.sheaf g).obj b ⟶ (L.sheaf g').obj b'}
  {n : (L.sheaf g').obj b' ⟶ (L.sheaf g'').obj b''}

theorem Gives.comp (h : L.Gives S m) (h' : L.Gives T n) : L.Gives (T * S) (m ≫ n) := by
  obtain ⟨⟨u, a, rfl⟩, v, c, rfl⟩ := h, h'
  exact ⟨_, fun e => (a e).comp (c e), (L.lim_comp ..).symm⟩

theorem Gives.add (h : L.Gives S m) (h' : L.Gives T m') : L.Gives (S + T) (m + m') := by
  obtain ⟨⟨u, a, rfl⟩, v, c, rfl⟩ := h, h'
  exact ⟨_, fun e => (a e).add (c e), .trans rfl (NullSerreQuotient.Q _).map_add⟩

theorem Gives.eventually (h : L.Gives S m) (h' : L.Gives T m') (E : ∀ᶠ e in atTop, S e = T e) : m = m' := by
  obtain ⟨⟨u, a, rfl⟩, v, c, rfl⟩ := h, h'
  refine Ultra.map_eq_iff.2 (tendsto_const_nhds.congr' ((E.filter_mono Nat.hyperfilter_le_atTop).mono fun e h => ?_))
  change 0 = rank (u e - v e)
  simp [(a e).unique (h ▸ c e)]

theorem Gives.unique (h : L.Gives S m) (h' : L.Gives T m') (E : ∀ e, S e = T e) : m = m' := h.eventually h' (.of_forall E)

theorem exists_gives (h : ∀ e w, ∃ w', (L.level e).incl g' b' w' = T e ((L.level e).incl g b w)) :
    ∃ m : (L.sheaf g).obj b ⟶ (L.sheaf g').obj b', L.Gives T m := by
  choose u h using fun e => Level.exists_map (T e ∘ₗ (L.level e).incl g b) (h e)
  exact ⟨_, u, h, rfl⟩

theorem exists_root {l : X.G} {t : X.A} (ht : t ∈ X.deg l) (h : l + g = g') (b : Y.G) :
    ∃ m : (L.sheaf g).obj b ⟶ (L.sheaf g').obj b, L.Gives (fun e => (L.level e).root t) m :=
  exists_gives fun e w => by
    have := (L.level e).root_mem (a := 0) (l := l) (x := t) g b w (by simpa)
    rwa [h, map_zero, zero_add] at this

variable (L)

def root (t : X.Form) (b : Y.G) : (L.sheaf 0).obj b ⟶ (L.sheaf t.deg).obj b := (exists_root t.mem (add_zero _) b).choose

theorem gives_root (t : X.Form) (b : Y.G) : L.Gives (fun e => (L.level e).root t.val) (L.root t b) := (exists_root t.mem (add_zero _) b).choose_spec

theorem isIso_root {t : X.Form} (ht : t.val ∉ X.torsion X.A) (b : Y.G) : IsIso (L.root t b) := by
  obtain ⟨u, h, e⟩ := L.gives_root t b
  exact e ▸ Ultra.isIso_iff.2 (L.iso t b u ht h)

end Levels

end RamanujanBound.LeafTransversalData
