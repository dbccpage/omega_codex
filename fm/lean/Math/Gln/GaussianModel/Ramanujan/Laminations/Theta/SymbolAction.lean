import Gln.GaussianModel.Ramanujan.Laminations.Theta.Sheaf
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Extension
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Levels

noncomputable section

namespace RamanujanBound.Theta

open CategoryTheory TensorProduct Variety GrMod Covering Patch

variable {k : Type} [Field k] {X Y : Variety k} {D : Type} [SmallCategory D] [Abelian D] {f : Variety.Map Y X} {Q : ℕ} {M M' : Y.Sheaf D}

scoped instance elementsSMul : SMul (FreydMitchellRing D) M.el := ⟨fun r => M.op (FreydMitchellEmbedding D) r⟩

theorem smul_el_eq_op (r : FreydMitchellRing D) (m : M.el) : r • m = M.op (FreydMitchellEmbedding D) r m := rfl

scoped instance elementsModule : Module (FreydMitchellRing D) M.el := by
  refine .ofMinimalAxioms (by simp [smul_el_eq_op]) (fun r s m => ?_) (fun r s m => ?_) fun m => ?_ <;> simp only [smul_el_eq_op] <;>
    induction m using mod_induction <;> simp_all [add_smul, mul_smul, add_add_add_comm]

variable (f Q) in
inductive IsSum (N : Y.Mod) : (X.A →+ N) → Prop
  | root {g b φ} : f.IsRoot Q N g b φ → IsSum N φ
  | add {φ ψ} : IsSum N φ → IsSum N ψ → IsSum N (φ + ψ)

theorem IsSum.comp {N N' : Y.Mod} {φ} (h : IsSum f Q N φ) (u : N →ₗ[Y.A] N') (l : Y.G) (hu : ∀ b, ∀ m ∈ N.deg b, u m ∈ N'.deg (l + b)) :
    IsSum f Q N' (u.toAddMonoidHom.comp φ) := by
  induction h with
  | @root g b _ r => exact .root (r.comp (b' := l + b) u fun d => add_assoc l b d ▸ hu _)
  | add _ _ a b => rw [AddMonoidHom.comp_add]; exact a.add b

theorem IsSum.map {N N' : Y.Mod} {φ} (h : IsSum f Q N φ) (u : N ⟶ N') : IsSum f Q N' (u.hom.toAddMonoidHom.comp φ) :=
  h.comp _ 0 fun _ _ m => by simpa using u.map_mem m

theorem IsSum.linear {N : Y.Mod} {φ} (h : IsSum f Q N φ) : f.RootLinear Q φ := by
  induction h with
  | root r => exact r.mul
  | add _ _ a b => exact fun y x => by simp [a y, b y]

variable (f Q M) in
def roots : Submodule (FreydMitchellRing D) (X.A →+ M.el) where
  carrier := {φ | IsSum f Q M.el φ}
  add_mem' := .add
  zero_mem' := .root (g := 0) (b := 0) ⟨by simp, by simp, by simp⟩
  smul_mem' r _ h := IsSum.map h (M.op (FreydMitchellEmbedding D) r)

theorem roots_ext {φ ψ : roots f Q M} (h : ∀ x, φ.1 x = ψ.1 x) : φ = ψ := Subtype.ext (AddMonoidHom.ext h)

def push (u : M ⟶ M') : roots f Q M →ₗ[FreydMitchellRing D] roots f Q M' where
  toFun φ := ⟨_, IsSum.map φ.2 u.el⟩
  map_add' _ _ := roots_ext fun _ => map_add u.el.hom ..
  map_smul' r _ := roots_ext fun _ => modMap_op _ r u _

@[simp] theorem push_apply (u : M ⟶ M') (φ : roots f Q M) (x) : (push u φ).1 x = u.el (φ.1 x) := rfl

def std (y : Y.A) : Module.End (FreydMitchellRing D) (roots f Q M) where
  toFun φ := ⟨y • φ.1, by
    induction y using Y.O.induction with
    | add _ _ a b => rw [add_smul]; exact add_mem a b
    | mem l y h => exact IsSum.comp φ.2 (.lsmul _ _ y) l fun _ _ => M.el.smul_mem h⟩
  map_add' _ _ := Subtype.ext (smul_add ..)
  map_smul' r _ := roots_ext fun _ => (map_smul (M.op (FreydMitchellEmbedding D) r).hom y _).symm

@[simp] theorem std_apply (y : Y.A) (φ : roots f Q M) (x) : (std y φ).1 x = y • φ.1 x := rfl

theorem IsSum.mulLeft {N : Y.Mod} {φ} (h : IsSum f Q N φ) (x : X.A) : IsSum f Q N (φ.comp (.mulLeft x)) := by
  induction x using X.O.induction with
  | add _ _ a b => convert a.add b using 1; ext; simp [add_mul]
  | mem l x m =>
    induction h with
    | @root g b _ r => exact .root (r.root (a := 0) (g' := l + g) (by simpa) rfl)
    | add _ _ a b => exact a.add b

def root : X.A →+* Module.End (FreydMitchellRing D) (roots f Q M) where
  toFun x := ⟨⟨fun φ => ⟨_, IsSum.mulLeft φ.2 x⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul]
  map_mul' x y := by ext; simp [mul_assoc, mul_left_comm x]

@[simp] theorem root_apply (y : X.A) (φ : roots f Q M) (x) : (root y φ).1 x = φ.1 (y * x) := rfl

variable {U R : Type} [AddCommGroup U] [Module k U] [AddCommGroup R] [Module k R] {δ : X.G}

variable (f Q M U δ) in
structure RootOps where
  op : U →+ Module.End (FreydMitchellRing D) (roots f Q M)
  op_smul (a : k) (u : U) : op (a • u) = root (algebraMap k X.A a) * op u
  std_op (y : Y.A) (u : U) : Commute (std y) (op u)
  root_op (x : X.A) (u : U) : Commute (root x) (op u)
  isRoot (u : U) {g b} {φ : roots f Q M} : f.IsRoot Q M.el g b φ → f.IsRoot Q M.el (δ + g) b (op u φ)

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ideal X.A} [X.Homog I] (O : RootOps f Q M U δ) (O' : RootOps f Q M' U δ)
  (F : ∀ g, X.RootFrames κ ι I Q g) (S : Y.SaturatedOn (Y.zeros (I.map f.ring)) M.el) (S' : Y.SaturatedOn (Y.zeros (I.map f.ring)) M'.el)

def incl (g b) : (FreydMitchellEmbedding D).obj (((F g).sheaf f M).obj b) →ₗ[FreydMitchellRing D] roots f Q M where
  toFun w := ⟨_, .root ((F g).isRoot_toRoot S (of_mem _ _ w))⟩
  map_add' _ _ := Subtype.ext (by simp only [map_add]; rfl)
  map_smul' r w := roots_ext fun x => .trans (by rw [op_of]) ((F g).toRoot_op S r _ x)

theorem incl_apply (g b w) : (incl F S g b w).1 = (F g).toRoot S (((F g).sheaf f M).of (FreydMitchellEmbedding D) b w) := rfl

theorem exists_incl {g b} {φ : roots f Q M} (h : f.IsRoot Q M.el g b φ) : ∃ w, incl F S g b w = φ :=
  ((F g).exists_of_isRoot S h).imp fun _ => Subtype.ext

theorem incl_map (u : M ⟶ M') (g b w) : incl F S' g b ((FreydMitchellEmbedding D).map ((((F g).system f).map u).app b) w) = push u (incl F S g b w) :=
  roots_ext fun x => by rw [push_apply, incl_apply, incl_apply, ← modMap_of, RootFrames.toRoot_map _ S]

abbrev RootOps.level : LeafTransversalData.Level f U δ Q D where
  N := roots f Q M
  sheaf g := (F g).sheaf f M
  incl := incl F S
  injective g b _ _ h := of_injective _ _ b ((F g).toRoot_injective S (congrArg Subtype.val h))
  std := std
  root := root
  op := O.op
  incl_act w h := Subtype.ext (by rw [incl_apply, of_act _ _ h, map_smul]; rfl)
  root_pow x := LinearMap.ext fun φ => roots_ext (IsSum.linear φ.2 x)
  op_smul := O.op_smul
  std_root _ _ := rfl
  std_op := O.std_op
  root_op := O.root_op
  root_mem g b w h := exists_incl F S (((F g).isRoot_toRoot S (of_mem _ _ w)).root (by simpa [← add_assoc]) rfl)
  op_mem u g b w := exists_incl F S (O.isRoot u ((F g).isRoot_toRoot S (of_mem _ _ w)))

theorem RootOps.isHom (u : M ⟶ M') (h : ∀ v φ, push u (O.op v φ) = O'.op v (push u φ)) :
    (O.level F S).IsHom (O'.level F S') (((F 0).system f).map u) :=
  ⟨push u, incl_map F S S' u 0, fun g b w => ⟨_, incl_map F S S' u g b w⟩, fun _ _ => rfl, h⟩

end

variable {Γ : Type} [Group Γ] {C : X.Covering Γ} {p n : ℕ}

variable (f D R C p n) in
structure RootChart where
  P : C.Patch
  M : Y.Sheaf D
  carries : P.Carries f M.el
  α : RootAction f M.el R p n
  comm (a : FreydMitchellRing D) (r : R) (m : M.el) : M.op (FreydMitchellEmbedding D) a (α.ρ r m) = α.ρ r (M.op (FreydMitchellEmbedding D) a m)

variable (σ : U →ₗ[k] C.Germs (X.A ⊗[k] R))

def RootChart.IsMap (c c' : RootChart D f R C p n) (u : c.M ⟶ c'.M) : Prop := ∃ (γ : Γ) (l : R →ₗ[k] R), c'.P.T ≤ γ • c.P.T ∧ c.P.J ≤ c'.P.J ∧
  (∀ r m, u.el (c.α.ρ r m) = c'.α.ρ (l r) (u.el m)) ∧ ∀ v, C.shift γ (σ v) = C.mapGerms (l.baseChange X.A) (σ v)

variable [Fact p.Prime] [CharP k p] [PerfectField k]

def RootOps.Obeys (O : RootOps f (p ^ n) M U δ) (c : RootChart D f R C p n) (j : M ⟶ c.M) : Prop :=
  ∀ u φ (z : X.A), j.el ((O.op u φ).1 z) = c.α.value c.P (push j φ).1 (z • σ u)

variable {σ} [X.Projective] [IsNoetherianRing Y.A] (hσ : ∀ u, σ u ∈ C.formal (X.const R) δ) {c c' : RootChart D f R C p n}
include hσ

theorem RootChart.IsMap.value {u} (h : c.IsMap σ c' u) (j : M ⟶ c.M) (φ : roots f (p ^ n) M) (z : X.A) (v) :
    u.el (c.α.value c.P (push j φ).1 (z • σ v)) = c'.α.value c'.P (push (j ≫ u) φ).1 (z • σ v) := by
  obtain ⟨γ, l, t, J, e, s⟩ := h
  rw [c.α.map_value (IsSum.linear (push j φ).2) c.carries c'.α c'.carries t J u.el.hom e ((has_of_mem (hσ v)).smul z) (by rw [map_smul, map_smul, s])]
  congr 1; ext; simp

theorem RootOps.Obeys.comp {O : RootOps f (p ^ n) M U δ} {j u} (o : O.Obeys σ c j) (h : c.IsMap σ c' u) : O.Obeys σ c' (j ≫ u) :=
  fun v φ z => by rw [← h.value hσ, ← o]; simp

section
variable {A : Type*} (c : A → RootChart D f R C p n) (j : ∀ i, M ⟶ (c i).M) (inj : ∀ m, (∀ i, (j i).el m = 0) → m = 0)
    (lift : ∀ b (m : ∀ i, (c i).M.el), (∀ i, m i ∈ (c i).M.el.deg b) → (∀ i i' u, (c i).IsMap σ (c i') u → j i ≫ u = j i' → u.el (m i) = m i') →
      ∃ x, ∀ i, (j i).el x = m i)
include inj lift

theorem exists_isRoot_value (u) {g b} (φ : roots f (p ^ n) M) (r : f.IsRoot (p ^ n) M.el g b φ) :
    ∃ ψ, f.IsRoot (p ^ n) M.el (δ + g) b ψ ∧ ∀ i z, (j i).el (ψ z) = (c i).α.value (c i).P (push (j i) φ).1 (z • σ u) := by
  have eq {m m'} (h : ∀ i, (j i).el m = (j i).el m') : m = m' := sub_eq_zero.1 (inj _ (by simp [h]))
  choose ψ R E using fun i => (c i).α.exists_root (c i).carries (φ := (push (j i) φ).1) (r.map (j i).el) (hσ u)
  have (z : X.A) : ∃ x, ∀ i, (j i).el x = ψ i z := by
    induction z using X.O.induction with
    | add _ _ a b => exact ⟨a.choose + b.choose, by simp [a.choose_spec, b.choose_spec]⟩
    | mem l z m =>
      by_cases! e : ∃ e, p ^ n • e - (δ + g) = l
      · obtain ⟨l, rfl⟩ := e
        exact lift _ _ (fun i => (R i).mem m) fun i i' v h e => by rw [E, E, h.value hσ, e]
      · exact ⟨0, fun i => by rw [(R i).zero m e, map_zero]⟩
  choose χ e using this
  exact ⟨.mk' χ fun _ _ => eq (by simp [e]), ⟨fun _ _ => eq fun i => by simp [e, (R i).mul],
    fun m => M.el.mem_iff_proj.2 (eq fun i => by rw [← Mod.proj_hom, AddMonoidHom.mk'_apply, e, Mod.proj_of_mem _ ((R i).mem m)]),
    fun m h => inj _ fun i => (e ..).trans ((R i).zero m h)⟩, fun i z => (e ..).trans (E i z)⟩

theorem exists_value (u) (φ : roots f (p ^ n) M) :
    ∃ ψ : roots f (p ^ n) M, ∀ i z, (j i).el (ψ.1 z) = (c i).α.value (c i).P (push (j i) φ).1 (z • σ u) := by
  obtain ⟨φ, h⟩ := φ
  induction h with
  | root r => obtain ⟨ψ, r, e⟩ := exists_isRoot_value hσ c j inj lift u ⟨_, .root r⟩ r; exact ⟨⟨ψ, .root r⟩, e⟩
  | add s t a b =>
    refine ⟨a.choose + b.choose, fun i z => (map_add ..).trans ?_⟩
    exact congr($(a.choose_spec i z) + $(b.choose_spec i z)).trans <|
      ((c i).α.add_value (s.map (j i).el).linear (c i).carries (t.map (j i).el).linear ((has_of_mem (hσ u)).smul z)).symm.trans <|
        congrArg ((c i).α.value _ · _) (AddMonoidHom.comp_add ..).symm

theorem exists_op (u) : ∃ op : Module.End (FreydMitchellRing D) (roots f (p ^ n) M),
    ∀ φ i z, (j i).el ((op φ).1 z) = (c i).α.value (c i).P (push (j i) φ).1 (z • σ u) := by
  have H (i) (z : X.A) : (c i).P.Has p n (z • σ u) := (has_of_mem (hσ u)).smul z
  have L (i) (φ : roots f (p ^ n) M) := IsSum.linear (push (j i) φ).2
  have ext {φ ψ : roots f (p ^ n) M} (h : ∀ i z, (j i).el (φ.1 z) = (j i).el (ψ.1 z)) : φ = ψ := roots_ext fun z => sub_eq_zero.1 (inj _ (by simp [h]))
  choose op e using exists_value hσ c j inj lift u
  refine ⟨⟨⟨op, fun φ ψ => ext fun i z => ?_⟩, fun r φ => ext fun i z => ?_⟩, e⟩
  · simp only [e, map_add, Submodule.coe_add, AddMonoidHom.add_apply, (c i).α.add_value (L i φ) (c i).carries (L i ψ) (H i z)]
  · change (j i).el ((op _).1 z) = (j i).el (M.op (FreydMitchellEmbedding D) r ((op φ).1 z))
    rw [modMap_op, e, e, (c i).α.comm_value (L i φ) (c i).carries _ ((c i).comm r) (H i z), map_smul]; rfl

theorem exists_rootOps : ∃ O : RootOps f (p ^ n) M U δ, ∀ i, O.Obeys σ (c i) (j i) := by
  have H (i u) (z : X.A) : (c i).P.Has p n (z • σ u) := (has_of_mem (hσ u)).smul z
  have L (i) (φ : roots f (p ^ n) M) := IsSum.linear (push (j i) φ).2
  have ext {φ ψ : roots f (p ^ n) M} (h : ∀ i z, (j i).el (φ.1 z) = (j i).el (ψ.1 z)) : φ = ψ := roots_ext fun z => sub_eq_zero.1 (inj _ (by simp [h]))
  choose op e using exists_op hσ c j inj lift
  refine ⟨⟨.mk' op fun u v => LinearMap.ext fun φ => ext fun i z => ?_, fun a u => LinearMap.ext fun φ => ext fun i z => ?_,
    fun y u => LinearMap.ext fun φ => ext fun i z => ?_, fun x u => LinearMap.ext fun φ => ext fun i z => ?_, fun u g b φ r => ?_⟩, fun i u φ => e u φ i⟩
  · change (j i).el ((op _ _).1 z) = (j i).el ((op u φ).1 z + (op v φ).1 z)
    rw [(j i).el.hom.map_add, e, e, e, ← (c i).α.value_add (L i φ) (c i).carries (H i u z) (H i v z), σ.map_add]
    exact congrArg _ (smul_add z (σ u) (σ v))
  · change (j i).el ((op _ _).1 z) = (j i).el ((op u φ).1 (_ * z))
    rw [e, e, mul_comm, mul_smul, algebraMap_smul, σ.map_smul]
  · change (j i).el (y • (op u φ).1 z) = (j i).el ((op u (std y φ)).1 z)
    rw [map_smul, e, e]
    exact ((c i).α.comm_value (L i φ) (c i).carries (.lsmul _ _ y) (by simp) (H i u z)).trans
      (congrArg ((c i).α.value _ · _) (AddMonoidHom.ext fun _ => ((j i).el.hom.map_smul ..).symm))
  · change (j i).el ((op u φ).1 (x * z)) = (j i).el ((op u (root x φ)).1 z)
    rw [e, e, mul_smul]; exact ((c i).α.value_mulLeft (L i φ) (c i).carries (H i u z) x).symm
  · obtain ⟨ψ, r, E⟩ := exists_isRoot_value hσ c j inj lift u φ r
    change f.IsRoot _ _ _ _ (op u φ).1
    rwa [show op u φ = ⟨ψ, .root r⟩ from ext fun i z => by rw [e, E]]

end

theorem RootOps.Obeys.word {O : RootOps f (p ^ n) M U δ} {j} (o : O.Obeys σ c j) {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ideal X.A} [X.Homog I]
    (F : ∀ g, X.RootFrames κ ι I (p ^ n) g) (S) (a : X.A ⊗[k] U) (φ : roots f (p ^ n) M) (z : X.A) :
    j.el (((O.level F S).word a φ : roots f (p ^ n) M).1 z) = c.α.value c.P (push j φ).1 (z • σ.liftBaseChange X.A a) := by
  have H (a) : c.P.Has p n (σ.liftBaseChange X.A a) := by
    induction a with
    | add _ _ a b => rw [map_add]; exact a.add b
    | tmul x u => exact (has_of_mem (hσ u)).smul x
  induction a with
  | add x y a b =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, AddMonoidHom.add_apply, a, b]
    rw [← c.α.value_add (IsSum.linear (push j φ).2) c.carries ((H x).smul z) ((H y).smul z)]; congr 1; exact (smul_add ..).symm
  | tmul x u => exact (o u φ (x * z)).trans (by rw [mul_comm, mul_smul]; rfl)

end RamanujanBound.Theta
