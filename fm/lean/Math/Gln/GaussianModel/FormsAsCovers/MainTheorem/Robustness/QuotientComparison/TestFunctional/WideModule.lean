import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.RankHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.RowExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Quotient

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link.Wide
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram RamanujanBound.Axes Filter Topology Summit.Model Matrix Finset Tests.Filtration
open scoped ENNReal
variable {P A K K₀ K' α β : Type} [Divisors P] [Ring A] [OpField K] [OpField K₀] [OpField K'] [Fintype α] [Fintype β] {d : ℕ} {F : Tests.Filtration (convex P) d A} {H : (convex P).Convex}
  {n : Deg H → ℕ} {a b c e u : Deg H} {s t : A} {G : Weak.Degrees H}

theorem rk_map (T : K →+* K') (M : Matrix α β K) : Mx.rk (M.map T) = Mx.rk M := Mx.rk_map (φ := T) (norm_hom T) M

theorem blockRank_eq {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {a : α → Deg H} {b : β → Deg H} {x} {k : α → ℕ} {l : β → ℕ} (f : ∀ i, M.obj (a i) →ₗ[Kᵐᵒᵖ] Fin (k i) → K)
    (g : ∀ j, M.obj (b j) →ₗ[Kᵐᵒᵖ] Fin (l j) → K) (inj : ∀ j, Function.Injective (g j)) (T : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) K) (onto : ∀ i w, ∃ v, ∀ j, T j i *ᵥ f i v = T j i *ᵥ w)
    (comm : ∀ j i v, g j (M.act (a i) (b j) (x j i) v) = T j i *ᵥ f i v) : blockRank M a b x = Mx.rk (Matrix.of fun (p : Σ j, Fin (l j)) (q : Σ i, Fin (k i)) => T p.1 q.1 p.2 q.2) := by
  let J : (∀ j, M.obj (b j)) →ₗ[Kᵐᵒᵖ] (Σ j, Fin (l j)) → K := .pi fun q => .proj q.2 ∘ₗ g _ ∘ₗ .proj q.1
  have key {v} {w : (Σ i, Fin (k i)) → K} (e : ∀ i j, T j i *ᵥ f i (v i) = T j i *ᵥ fun k => w ⟨i, k⟩) :
      J (block M a b x v) = Matrix.of (fun (p : Σ j, Fin (l j)) (q : Σ i, Fin (k i)) => T p.1 q.1 p.2 q.2) *ᵥ w := funext fun p => by
    refine .trans ?_ (Fintype.sum_sigma _).symm
    change g p.1 (block M a b x v p.1) p.2 = _
    simp only [block_apply, map_sum, comm, e, Finset.sum_apply]; rfl
  have eq : (block M a b x).range.map J = Mx.img (Matrix.of fun (p : Σ j, Fin (l j)) (q : Σ i, Fin (k i)) => T p.1 q.1 p.2 q.2) := le_antisymm
    (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨fun q => f q.1 (v q.1) q.2, (key fun _ _ => rfl).symm⟩)
    (by rintro _ ⟨w, rfl⟩; choose v e using fun i => onto i fun k => w ⟨i, k⟩; exact ⟨_, ⟨v, rfl⟩, key e⟩)
  rw [blockRank, ← Rk.map_eq (f := J) fun _ _ e => funext fun j => inj j (funext fun k => congrFun e ⟨j, k⟩), eq, Submodule.map_bot]; rfl

variable (F K n) in
structure Cone where
  act (a b : Deg H) : A → Matrix (Fin (n b)) (Fin (n a)) K
  add {a b : Deg H} {s t : A} : IsConvex a.1 → IsConvex b.1 → s ∈ F.sec ↑(b - a) → t ∈ F.sec ↑(b - a) → act a b (s + t) = act a b s + act a b t
  mul {a b c : Deg H} {s t : A} : IsConvex a.1 → IsConvex b.1 → IsConvex c.1 → s ∈ F.sec ↑(b - a) → t ∈ F.sec ↑(c - b) → act b c t * act a b s = act a c (t * s)

theorem mem_shift (m : s ∈ F.sec ↑(b - a)) (u) : s ∈ F.sec ↑(b + u - (a + u)) := by rwa [add_sub_add_right_eq_sub]

variable (F) in
def Cone.of (R : Weak.Rows K G n F.sec) (g : G u) : Cone K F (n <| · + u) :=
  ⟨fun a b => R.act (a + u) (b + u), fun _ _ m k => R.add (mem_shift m u) (mem_shift k u), fun _ q _ m k => R.mul (add_comm u _ ▸ G.add g q) (mem_shift m u) (mem_shift k u)⟩

namespace Cone
variable [F.IsWhole] (R : Cone K F n)
set_option linter.unusedSectionVars false

local instance {p : Prop} {V : Type} [AddCommGroup V] : AddCommGroup (p → V) := (Equiv.arrowCongr Equiv.plift.symm (.refl V)).addCommGroup

local instance {p : Prop} {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] : Module Kᵐᵒᵖ (p → V) :=
  letI : SMul Kᵐᵒᵖ (p → V) := ⟨fun r f h => r • f h⟩
  .ofMinimalAxioms (fun r f g => funext fun h => smul_add r (f h) (g h)) (fun r s f => funext fun h => add_smul r s (f h)) (fun r s f => funext fun h => mul_smul r s (f h))
    fun f => funext fun h => one_smul _ (f h)

def row (a : Deg H) : Submodule Kᵐᵒᵖ (∀ (b : Deg H) (s : A), IsConvex b.1 → s ∈ F.sec ↑(b - a) → Fin (n b) → K) where
  carrier := {f | (∀ b s t p m k, f b (s + t) p (add_mem m k) = f b s p m + f b t p k) ∧
    ∀ (b c : Deg H) s t p q m (k : t ∈ F.sec ↑(c - b)), R.act b c t *ᵥ f b s p m = f c (t * s) q (F.mul_mem_sub m k)}
  zero_mem' := ⟨fun _ _ _ _ _ _ => (add_zero _).symm, fun _ _ _ _ _ _ _ _ => mulVec_zero _⟩
  add_mem' x y := ⟨fun b s t p m k => (congrArg₂ (· + ·) (x.1 b s t p m k) (y.1 b s t p m k)).trans (add_add_add_comm ..),
    fun b c s t p q m k => (mulVec_add ..).trans (congrArg₂ (· + ·) (x.2 b c s t p q m k) (y.2 b c s t p q m k))⟩
  smul_mem' r _ x := ⟨fun b s t p m k => (congrArg (r • ·) (x.1 b s t p m k)).trans (smul_add ..),
    fun b c s t p q m k => ((Mx.lin (R.act b c t)).map_smul ..).trans (congrArg (r • ·) (x.2 b c s t p q m k))⟩

def Row (a : Deg H) : Type := R.row a

instance : AddCommGroup (R.Row a) := inferInstanceAs (AddCommGroup (R.row a))

instance : Module Kᵐᵒᵖ (R.Row a) := inferInstanceAs (Module Kᵐᵒᵖ (R.row a))

variable {R} in
theorem Row.congr (f : R.Row a) (e : s = t) {p m k} : f.1 b s p m = f.1 b t p k := by subst e; rfl

def step (m : s ∈ F.sec ↑(b - a)) : R.Row a →ₗ[Kᵐᵒᵖ] R.Row b :=
  ⟨⟨fun f => ⟨fun c t p k => f.1 c (t * s) p (F.mul_mem_sub m k), fun c t u p k l => (f.congr (add_mul ..)).trans <| f.2.1 c _ _ p (F.mul_mem_sub m k) (F.mul_mem_sub m l),
    fun c e t u p q k l => (f.2.2 c e _ u p q (F.mul_mem_sub m k) l).trans (f.congr (mul_assoc ..).symm)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem step_step (m : s ∈ F.sec ↑(b - a)) (k : t ∈ F.sec ↑(c - b)) (f) : R.step k (R.step m f) = R.step (F.mul_mem_sub m k) f :=
  Subtype.ext (funext₂ fun u _ => funext₂ fun _ _ => f.congr (b := u) (mul_assoc ..))

theorem step_add (m : s ∈ F.sec ↑(b - a)) (k : t ∈ F.sec ↑(b - a)) (f) : R.step (add_mem m k) f = R.step m f + R.step k f :=
  Subtype.ext (funext₂ fun e u => funext₂ fun p l => .trans (f.congr (mul_add u s t)) (f.2.1 e _ _ p (F.mul_mem_sub m l) (F.mul_mem_sub k l)))

abbrev module : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ) := .mk' (fun a => .of _ (R.Row a)) (fun _ _ _ m => ModuleCat.ofHom (R.step (value_mem m)))
  (fun _ _ _ _ p q => by ext f : 2; simpa only [map_add] using! R.step_add (value_mem p) (value_mem q) f)
  (fun a _ => by ext f : 2; exact Subtype.ext (funext₂ fun e u => funext₂ fun p l => Row.congr (R := R) f (by rw [_root_.map_one, mul_one])))
  fun _ _ _ _ _ p q _ => by ext f : 2; simpa only [_root_.map_mul] using! (R.step_step (value_mem p) (value_mem q) f).symm

theorem act_eq {x} (m : x ∈ F.deg H (b - a)) : R.module.act a b x = ModuleCat.ofHom (R.step (value_mem m)) := GrMod.mk'_act m

theorem mul_eq (m : s ∈ F.sec ↑(b - a)) : R.module.act a b (F.of (b - a) s) = ModuleCat.ofHom (R.step m) := (R.act_eq (of_mem ..)).trans (by simp only [value_of m])

def val (p : IsConvex a.1) : R.Row a →ₗ[Kᵐᵒᵖ] Fin (n a) → K := ⟨⟨fun f => f.1 a 1 p (F.one_mem_sub a), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem val_eq (q : IsConvex b.1) (m : s ∈ F.sec ↑(b - a)) (f) : R.val q (R.step m f) = f.1 b s q m := f.congr (one_mul s)

theorem val_step (p : IsConvex a.1) (q : IsConvex b.1) (m : s ∈ F.sec ↑(b - a)) (f) : R.val q (R.step m f) = R.act a b s *ᵥ R.val p f :=
  (R.val_eq q m f).trans (.trans (f.congr (mul_one s).symm) (f.2.2 a b 1 s p q _ m).symm)

theorem ext {f g : R.Row a} (h : ∀ {b : Deg H} {s}, IsConvex b.1 → ∀ m : s ∈ F.sec ↑(b - a), R.step m f = R.step m g) : f = g :=
  Subtype.ext (funext₂ fun _ _ => funext₂ fun q m => by rw [← val_eq, h q m, val_eq])

theorem val_injective (p : IsConvex a.1) : Function.Injective (R.val p) := fun _ _ e =>
  Subtype.ext (funext₂ fun _ _ => funext₂ fun q m => by rw [← val_eq, ← val_eq, R.val_step p, R.val_step p, e])

theorem range_val (p : IsConvex a.1) : (R.val p).range = Mx.img (R.act a a 1) := Submodule.ext fun _ =>
  ⟨fun ⟨f, e⟩ => ⟨_, (R.val_step p p (F.one_mem_sub a) f).symm.trans ((R.val_eq ..).trans e)⟩, fun ⟨v, e⟩ =>
    ⟨⟨fun b s _ _ => R.act a b s *ᵥ v, fun _ _ _ q m k => by simp only [R.add p q m k, add_mulVec], fun _ _ _ _ q r m k => by simp only [mulVec_mulVec, R.mul p q r m k]⟩, e⟩⟩

theorem reach_eq (p : IsConvex a.1) (q : IsConvex b.1) (m : s ∈ F.sec ↑(b - a)) : reach R.module a b s = Mx.rk (R.act a b s) := by
  rw [Model.reach, R.mul_eq m]
  refine congrArg ENNReal.toReal ((Rk.map_eq (R.val_injective q) (R.step m).range ⊥).symm.trans ?_)
  rw [← LinearMap.range_comp, show R.val q ∘ₗ R.step m = Mx.lin (R.act a b s) ∘ₗ R.val p from LinearMap.ext (R.val_step p q m), LinearMap.range_comp, range_val, ← Mx.img_mul,
    R.mul p p q (F.one_mem_sub a) m, mul_one, Submodule.map_bot]

theorem isLat (p : IsConvex a.1) : IsLat K (R.module.obj a) :=
  have : IsLat K (R.val p).range := .of_fg (R.range_val p ▸ Mx.fg_img _)
  .of_equiv (LinearEquiv.ofInjective _ (R.val_injective p))

theorem blockRank_of {a : α → Deg H} {b : β → Deg H} (p : ∀ i, IsConvex (a i).1) (q : ∀ j, IsConvex (b j).1) {s : β → α → A} (m : ∀ j i, s j i ∈ F.sec ↑(b j - a i)) :
    blockRank R.module a b (fun j i => F.of (b j - a i) (s j i)) = Mx.rk (Matrix.of fun (p : Σ j, Fin (n (b j))) (q : Σ i, Fin (n (a i))) => R.act _ _ (s p.1 q.1) p.2 q.2) :=
  blockRank_eq (M := R.module) (R.val <| p ·) (R.val <| q ·) (R.val_injective <| q ·) (fun j i => R.act (a i) (b j) (s j i))
    (fun i w => ((R.range_val (p i)).ge ⟨w, rfl⟩).imp fun v (e : R.val (p i) v = R.act _ _ 1 *ᵥ w) j =>
      (congrArg _ e).trans (by rw [mulVec_mulVec, R.mul (p i) (p i) (q j) (F.one_mem_sub _) (m j i), mul_one]))
    fun j i v => by rw [R.mul_eq (m j i)]; exact R.val_step (p i) (q j) (m j i) v

end Cone

set_option backward.isDefEq.respectTransparency false in
theorem blockRank_res {P' A' : Type} [Divisors P'] [Ring A'] {d'} {F' : Tests.Filtration (convex P') d' A'} {H'} [F.IsWhole] (f : F.Map F' H H') (M : GrMod (F'.deg H') (ModuleCat.{0} Kᵐᵒᵖ))
    {a : α → Deg H} {b : β → Deg H} {s : β → α → A} (m : ∀ j i, s j i ∈ F.sec ↑(b j - a i)) :
    blockRank (f.res M) a b (fun j i => F.of (b j - a i) (s j i)) = blockRank M (f.deg <| a ·) (f.deg <| b ·) fun j i => F'.of (f.deg (b j) - f.deg (a i)) (f.ring (s j i)) := by
  simp only [blockRank, block, f.res_act M (m _ _)]

theorem exists_block (a : α → Deg H) (b : β → Deg H) (x) : ∃ s : β → α → A, (∀ j i, s j i ∈ F.sec ↑(b j - a i)) ∧
    ∀ {K : Type} [OpField K] (M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)), blockRank M a b x = blockRank M a b fun j i => F.of (b j - a i) (s j i) := by
  choose s m e using fun j i => exists_part (F := F) (a i) (b j) (x j i)
  exact ⟨s, m, fun M => by simp only [blockRank, block, e]⟩

theorem widens {X : Summit.Model P d} {Y : X.Over} (R : Weak.Rows K G n Y.all.sec) (W : Weak.Rows _ G n Y.wide.sec) (φ : K →+* K₀) (g : G u)
    (seq : ∀ {a b : Deg H} {t : _ → Y.Ring}, (∀ q, t q ∈ Y.all.sec ↑(b - a)) → W.act a b (Y.seq t) = limitMatrix fun q => (R.act a b (t q)).map φ) :
    Widens (Cone.of Y.all R g).module (Cone.of Y.wide W g).module := by
  refine ⟨Cone.isLat _, fun {α β _ _ a b} x p q => ?_, fun {a b t} p q c m => ?_⟩
  · obtain ⟨s, m, e⟩ := exists_block a b x
    rw [e, e, blockRank_res _ _ m, Cone.blockRank_of _ p q m, ← rk_map (diag₃.comp φ)]
    refine ((Cone.of Y.wide W g).blockRank_of p q fun j i => Over.steady_mem (m j i)).trans (congrArg _ (Matrix.ext fun j i => ?_))
    exact congrFun₂ (seq fun _ => mem_shift (m j.1 i.1) u) j.2 i.2
  have mem : Y.seq t ∈ Y.wide.sec ↑(b - a) := (Over.NearSection₂.of_mem X.isBig_first m).mem X.isBig_first c
  rw [Cone.reach_eq _ p q mem]
  simp only [Cone.reach_eq _ p q (m _)]
  simp only [Cone.of, seq fun q => mem_shift (m q) u]
  exact (tendsto_limitMatrix _).congr fun _ => rk_map ..

theorem seq_flag (f : Weak.Flag K n) (φ : K →+* K₀) (T : _ → Matrix (Fin (n b)) (Fin (n a)) K) :
    (f.map (diag₃.comp φ)).act (limitMatrix fun q => (T q).map φ) = limitMatrix fun q => (f.act (T q)).map φ := by
  have map {K L : Type} [Ring K] [Ring L] (ψ : K →+* L) (E : Matrix (Fin (n b)) (Fin (n b)) K) (W B : Matrix (Fin (n a)) (Fin (n a)) K) (M : Matrix (Fin (n b)) (Fin (n a)) K) :
      ((1 - E) * M * (W * B)).map ψ = (1 - E.map ψ) * M.map ψ * (W.map ψ * B.map ψ) := by
    simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub ψ), Matrix.map_one _ ψ.map_zero ψ.map_one]
  let c : K →+* ℕ × ℕ × ℕ → K₀ := (Pi.constRingHom ..).comp φ
  refine (map mk₃ ((f.E b).map c) ((f.W a).map c) ((f.B a).map c) (.of fun i j q => φ (T q i j))).symm.trans (Matrix.ext fun i j => congrArg mk₃ (funext fun q => ?_))
  exact congrFun₂ ((map (Pi.evalRingHom _ q) ((f.E b).map c) ((f.W a).map c) ((f.B a).map c) (.of fun i j q => φ (T q i j))).trans (map φ (f.E b) (f.W a) (f.B a) (T q)).symm) i j

end FormsAsCovers.Summit.Robustness.Link.Wide
