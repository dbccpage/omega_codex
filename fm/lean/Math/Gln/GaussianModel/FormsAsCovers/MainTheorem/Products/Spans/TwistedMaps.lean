import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GradedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.BundleGenerators

namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound Finset
open Summit.Model (block block_apply)
variable {G B S R α β γ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {M N P : GrMod 𝒜 (ModuleCat.{0} R)} {a b c s t : G} {r m n : ℕ} {C : AddSubmonoid G} [Fintype α] [Fintype β]

structure Slide (M N : GrMod 𝒜 (ModuleCat.{0} R)) (s : G) where
  app (a b : G) : M.obj a →ₗ[R] N.obj b
  comm ⦃a b a' b' : G⦄ : a + s = a' → b + s = b' → ∀ x v, app b b' (M.act a b x v) = N.act a' b' x (app a a' v)

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem hom_act (f : M ⟶ N) (x v) : f.app b (M.act a b x v) = N.act a b x (f.app a v) := congr($(f.comm a b x) v)
theorem act_act {x} (m : x ∈ 𝒜 s) (e : a + s = b) (y v) : M.act b c y (M.act a b x v) = M.act a c (y * x) v :=
  congr($(M.act_comp (x := x) (by rwa [← e, add_sub_cancel_left]) c y) v)

namespace Slide
def ofHom (f : M ⟶ N) : Slide M N 0 := ⟨fun a b => (f.app a ≫ N.act a b 1).hom, fun a b a' b' h k x v => by
  rw [add_zero] at h k; subst h k; simpa using hom_act f x v⟩
@[simp] theorem ofHom_app (f : M ⟶ N) (a) : (ofHom f).app a a = (f.app a).hom := by simp [ofHom]
variable (u : Slide M N s)
def ker : GradedSubmodules M := ⟨fun a => (u.app a (a + s)).ker, fun a b x v (h : _ = _) => by simp [u.comm rfl rfl, h]⟩
def range : GradedSubmodules N := ⟨fun b => (u.app (b - s) b).range, fun _ _ x _ ⟨v, e⟩ => ⟨_, e ▸ u.comm (sub_add_cancel ..) (sub_add_cancel ..) x v⟩⟩
theorem ker_apply (h : a + s = b) : u.ker.1 a = (u.app a b).ker := h ▸ rfl
theorem range_apply (h : a + s = b) : u.range.1 b = (u.app a b).range := by obtain rfl := eq_sub_of_add_eq h; rfl
@[simps] def into (g : G) (h : t + g = s) : Slide M (N.twist g) t := ⟨fun a b => u.app a (b + g), fun _ _ _ _ p q => u.comm (by grind) (by grind)⟩
@[simps] def out (g : G) (h : g + s = t) : Slide (M.twist g) N t := ⟨fun a b => u.app (a + g) b, fun _ _ _ _ p q => u.comm (by grind) (by grind)⟩
end Slide

structure Coords (𝒜 : G → S) (C : AddSubmonoid G) (r : ℕ) where
  h : G
  x : Fin (r + 1) → Subring.center B
  pos : h ∈ C
  mem (i) : (x i).1 ∈ 𝒜 h

theorem aeval_mem {σ Γ : Type} [AddCommMonoid Γ] {w : σ → Γ} (d : Γ →+ G) {x : σ → Subring.center B} (h : ∀ i, (x i).1 ∈ 𝒜 (d (w i))) {f : MvPolynomial σ ℤ} {n}
    (k : f.IsWeightedHomogeneous w n) : (MvPolynomial.aeval x f).1 ∈ 𝒜 (d n) := by
  induction k using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | monomial e c eq =>
    subst eq
    induction e using Finsupp.induction with
    | zero => simpa using SetLike.intCast_mem_graded 𝒜 c
    | single_add i n e _ _ ih =>
      rw [MvPolynomial.monomial_single_add, map_mul, map_add, map_add]
      exact SetLike.mul_mem_graded (by simpa [Finsupp.weight_single] using SetLike.pow_mem_graded n (h i)) ih

namespace Coords
variable (z : Coords 𝒜 C r)

noncomputable abbrev eval (f : Pol r) : B := (MvPolynomial.aeval z.x f).1
theorem eval_mem {f : Pol r} (h : f.IsHomogeneous n) : z.eval f ∈ 𝒜 (n • z.h) := aeval_mem (multiplesHom G z.h) (by simpa using z.mem) h
theorem pow_mem (i n) : (z.x i).1 ^ n ∈ 𝒜 (n • z.h) := SetLike.pow_mem_graded n (z.mem i)

noncomputable def mat (M : GrMod 𝒜 (ModuleCat.{0} R)) (x : Matrix β α (Pol r)) (s : G) : Slide (power M α) (power M β) s :=
  ⟨fun a b => block M (fun _ => a) (fun _ => b) fun j i => z.eval (x j i), fun _ _ _ _ h k y v => funext fun j => by
    simpa using sum_congr rfl fun i _ => (Shifted.central M s (MvPolynomial.aeval z.x (x j i))).comm h k y (v i)⟩

omit [Fintype β] in
theorem mat_apply (x : Matrix β α (Pol r)) (v : α → M.obj a) (j) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) ((z.mat M x s).app a b) v j = ∑ i, M.act a b (z.eval (x j i)) (v i) := block_apply M (fun _ => a) (fun _ => b) ..
theorem mat_mat {x : Matrix β α (Pol r)} (h : Forms n x) (e : a + n • z.h = b) (y : Matrix γ β (Pol r)) (v) :
    (z.mat M y t).app b c ((z.mat M x s).app a b v) = (z.mat M (y * x) 0).app a c v := funext fun j => by
  simp only [mat_apply, map_sum, act_act (z.eval_mem (h _ _)) e]
  rw [sum_comm]; simp [eval, Matrix.mul_apply]
theorem mat_mat' {y : Matrix γ β (Pol r)} (h : Forms n y) (e : b + n • z.h = c) (x : Matrix β α (Pol r)) (v) :
    (z.mat M y t).app b c ((z.mat M x s).app a b v) = (z.mat M (y * x) 0).app a c v := funext fun j => by
  have k (i x v) : M.act b c (z.eval (y j i)) (M.act a b x v) = M.act a c (z.eval (y j i) * x) v :=
    congr($(M.act_comp' (y := z.eval (y j i)) (b := b) (c := c) (by rw [← e, add_sub_cancel_left]; exact z.eval_mem (h _ _)) _ _) v)
  simp only [mat_apply, map_sum, k]
  rw [sum_comm]; simp [eval, Matrix.mul_apply]
omit [Fintype β] in
theorem mat_add (x y : Matrix β α (Pol r)) (v) : (z.mat M (x + y) s).app a b v = (z.mat M x s).app a b v + (z.mat M y s).app a b v :=
  funext fun j => by simp [mat_apply, eval, sum_add_distrib]
omit [Fintype β] in
@[simp] theorem mat_zero (v) : (z.mat M (0 : Matrix β α _) s).app a b v = 0 := funext fun j => by simp [mat_apply, eval]; rfl
theorem mat_scalar [DecidableEq α] (i v) : (z.mat M ((.X i ^ n : Pol r) • 1 : Matrix α α _) s).app a b v = (power M α).act a b ((z.x i).1 ^ n) v := funext fun j => by
  rw [mat_apply, Fintype.sum_eq_single j fun k ne => by simp [eval, ne.symm]]; simp [eval]
omit [Fintype β] in
theorem hom_mat (f : M ⟶ N) (x : Matrix β α (Pol r)) (v : α → M.obj a) :
    (z.mat N x s).app a b (fun i => f.app a (v i)) = fun j => f.app b ((z.mat M x s).app a b v j) := funext fun j => by simp [mat_apply, hom_act]

abbrev kos (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) := block M (fun T : Finset (Fin (r + 1)) => a + #T • z.h) (a + #· • z.h) fun U T => (Koszul.coef z.x U T).1
def ExactAt (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : Prop := Function.Exact (z.kos M a) (z.kos M a)
def From (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : Prop := ∀ ⦃b⦄, b - a ∈ C → z.ExactAt M b

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem kos_apply (v U) : z.kos M a v U = ∑ i ∈ U, Koszul.sign i U • M.act _ (a + #U • z.h) (z.x i) (v (U.erase i)) := by
  simp only [block_apply, Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine sum_comm.trans (sum_congr rfl fun i _ => (Fintype.sum_eq_single (U.erase i) fun T n => by simp [n.symm]).trans ?_)
  rw [ite_eq_left rfl, AddSubgroupClass.coe_zsmul, map_zsmul]; rfl

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem up (h : s ∈ C) (n : ℕ) (e : t = s + n • z.h := by module) : t ∈ C := e ▸ add_mem h (nsmul_mem z.pos n)

variable {z}
omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem From.mono (h : z.From M a) (l : b - a ∈ C) : z.From M b := fun _ k => h (by simpa using add_mem k l)

omit [Fintype α] in
theorem ExactAt.power (h : z.ExactAt M a) : z.ExactAt (power M α) a := by
  have e (v U j) : z.kos (Products.power M α) a v U j = z.kos M a (v · j) U := by simp
  refine fun v => ⟨fun o => ?_, fun ⟨w, o⟩ => o ▸ funext₂ fun U j => by simp only [e]; exact congrFun (h.apply_apply_eq_zero _) U⟩
  choose w k using fun j => (h (v · j)).1 (funext fun U => (e ..).symm.trans congr($o U j))
  exact ⟨fun T j => w j T, funext₂ fun U j => (e ..).trans (congrFun (k j) U)⟩

theorem ExactAt.onto (e : z.ExactAt M a) (u : a + r • z.h = b) (v : b + z.h = c) (N : Submodule R (M.obj c)) (l : ∀ i w, M.act b c (z.x i) w ∈ N) (x) : x ∈ N := by
  obtain rfl : a + #(univ : Finset (Fin (r + 1))) • z.h = c := by rw [← v, ← u, card_fin]; module
  obtain ⟨w, e⟩ := (e (Pi.single univ x)).1 (funext fun U => (z.kos_apply ..).trans (sum_eq_zero fun i _ => by
    rw [Pi.single_eq_of_ne fun h : U.erase i = univ => notMem_erase i U (h ▸ mem_univ i)]; simp))
  replace e := congrFun e univ
  rw [Pi.single_eq_same, kos_apply] at e
  have k {b'} (e : b = b') (i w) : M.act b' _ (z.x i) w ∈ N := by subst e; exact l i w
  exact e ▸ sum_mem fun i _ => zsmul_mem (k (by simp [u]) ..) _

theorem ExactAt.injective (e : z.ExactAt M a) (u : a = b) {x : M.obj b} (o : ∀ i, M.act b (a + z.h) (z.x i) x = 0) : x = 0 := by
  obtain rfl : a + #(∅ : Finset (Fin (r + 1))) • z.h = b := by simpa
  have k {c} (e : a + z.h = c) (i) : M.act _ c (z.x i) x = 0 := e ▸ o i
  obtain ⟨w, e⟩ := (e (Pi.single ∅ x)).1 (funext fun U => (z.kos_apply ..).trans (sum_eq_zero fun i m => by
    have := card_erase_add_one m
    generalize U.erase i = T at *
    obtain rfl | ne := eq_or_ne T ∅
    · rw [Pi.single_eq_same, k (by simp [← this]), smul_zero]
    · rw [Pi.single_eq_of_ne ne]; simp))
  replace e := congrFun e ∅
  rwa [Pi.single_eq_same, kos_apply, sum_empty, eq_comm] at e

theorem From.onto (h : z.From M a) {D} (high : c - (a + (r + (r + 1) * D) • z.h) ∈ C) (N : Submodule R (M.obj c))
    (l : ∀ i b, b + D • z.h = c → ∀ w, M.act b c ((z.x i).1 ^ D) w ∈ N) (x) : x ∈ N := by
  suffices ∀ n (q : Fin (r + 1) → ℕ), ∑ j, q j ≤ n → ∀ c, c - (a + (r + n) • z.h) ∈ C → ∀ N : Submodule R (M.obj c),
    (∀ i b, b + q i • z.h = c → ∀ w, M.act b c ((z.x i).1 ^ q i) w ∈ N) → ∀ x, x ∈ N from this _ (fun _ => D) (by simp) c high N l x
  intro n; induction n with intro q le c high N l x
  | zero => have e : q 0 = 0 := sum_eq_zero_iff.1 (Nat.le_zero.1 le) 0 (mem_univ _); simpa [e] using l 0 c (by simp [e]) x
  | succ n ih =>
    by_cases! o : ∃ j, q j = 0; exact let ⟨j, e⟩ := o; by simpa [e] using l j c (by simp [e]) x
    refine (h (b := c - z.h - r • z.h) (z.up high n)).onto (sub_add_cancel ..) (sub_add_cancel ..) N (fun j => ?_) x
    refine ih (fun i => if i = j then q i - 1 else q i) (Nat.le_of_lt_succ ((sum_lt_sum (by grind) ⟨j, by grind⟩).trans_le le)) _ (z.up high 0)
      (N.comap (M.act _ c (z.x j)).hom) fun i b e w => ?_
    rw [Submodule.mem_comap, act_act (z.pow_mem ..) e]
    split_ifs at e ⊢ with k
    · subst k; rw [mul_pow_sub_one (o i)]; exact l i b (by rw [← Nat.sub_one_add_one (o i), succ_nsmul, ← add_assoc, e, sub_add_cancel]) w
    · rw [← Subring.mem_center_iff.1 (z.x j).2, ← act_act (z.mem j) rfl]; exact l i _ (by rw [add_right_comm, e, sub_add_cancel]) _

theorem From.injective (h : z.From M a) {D} (high : b - a ∈ C) {x : M.obj b} (o : ∀ i, M.act b (b + D • z.h) ((z.x i).1 ^ D) x = 0) : x = 0 := by
  suffices ∀ n (q : Fin (r + 1) → ℕ), ∑ j, q j ≤ n → ∀ b, b - a ∈ C → ∀ x : M.obj b, (∀ i c, b + q i • z.h = c → M.act b c ((z.x i).1 ^ q i) x = 0) → x = 0 from
    this _ (fun _ => D) le_rfl b high x fun i _ e => e ▸ o i
  intro n; induction n with intro q le b high x l
  | zero => have e : q 0 = 0 := sum_eq_zero_iff.1 (Nat.le_zero.1 le) 0 (mem_univ _); simpa [e] using l 0 b (by simp [e])
  | succ n ih =>
    by_cases! o : ∃ j, q j = 0; exact let ⟨j, e⟩ := o; by simpa [e] using l j b (by simp [e])
    refine (h high).injective rfl fun j => ?_
    refine ih (fun i => if i = j then q i - 1 else q i) (Nat.le_of_lt_succ ((sum_lt_sum (by grind) ⟨j, by grind⟩).trans_le le)) _ (z.up high 1) _ fun i c e => ?_
    rw [act_act (z.mem j) rfl]
    split_ifs at e ⊢ with k
    · subst k; rw [pow_sub_one_mul (o i)]; exact l i c (by rw [← e, add_assoc, ← succ_nsmul', Nat.sub_one_add_one (o i)])
    · rw [Subring.mem_center_iff.1 (z.x j).2, ← act_act (z.pow_mem ..) rfl, l i _ rfl, map_zero]

variable (z) in
theorem short (f : Slide M N s) (g : Slide N P t) (u : a + s = b) (v : b + t = c) (h : ∀ e ∈ C,
    Function.Injective (f.app (a + e) (b + e)) ∧ Function.Exact (f.app (a + e) (b + e)) (g.app (b + e) (c + e)) ∧ Function.Surjective (g.app (b + e) (c + e)))
    (k : z.ExactAt N b) : z.ExactAt M a ↔ z.ExactAt P c := by
  choose inj ex onto using fun T : Finset (Fin (r + 1)) => h _ (nsmul_mem z.pos #T)
  let F := LinearMap.piMap fun T : Finset (Fin (r + 1)) => f.app (a + #T • z.h) (b + #T • z.h)
  let H := LinearMap.piMap fun T : Finset (Fin (r + 1)) => g.app (b + #T • z.h) (c + #T • z.h)
  have hF (x) : F (z.kos M a x) = z.kos N b (F x) := funext fun U => by
    simp only [F, LinearMap.coe_piMap, Pi.map_apply, block_apply, map_sum]; exact sum_congr rfl fun _ _ => f.comm (by grind) (by grind) ..
  have hH (x) : H (z.kos N b x) = z.kos P c (H x) := funext fun U => by
    simp only [H, LinearMap.coe_piMap, Pi.map_apply, block_apply, map_sum]; exact sum_congr rfl fun _ _ => g.comm (by grind) (by grind) ..
  replace inj : Function.Injective F := .piMap inj
  replace onto : Function.Surjective H := .piMap onto
  replace ex : Function.Exact F H := fun y => funext_iff.trans <| (forall_congr' fun T => ex T (y T)).trans <| Classical.skolem.trans <| exists_congr fun _ => funext_iff.symm
  unfold ExactAt at *
  generalize z.kos M a = d, z.kos N b = d', z.kos P c = d'' at *
  clear_value F H
  refine ⟨fun e => onto.forall.2 fun y => ⟨fun o => ?_, fun ⟨w, o⟩ => ?_⟩, fun e x => ⟨fun o => ?_, fun ⟨w, o⟩ => inj (by simp [← o, hF, k.apply_apply_eq_zero])⟩⟩
  · obtain ⟨x, p⟩ := (ex _).1 ((hH y).trans o)
    obtain ⟨x, rfl⟩ := (e x).1 (inj (by simp [hF, p, k.apply_apply_eq_zero]))
    obtain ⟨w, q⟩ := (k (y - F x)).1 (by simp [← hF, p])
    exact ⟨H w, by simp [← hH, q, ex.apply_apply_eq_zero]⟩
  · obtain ⟨w, rfl⟩ := onto w; rw [← o]; simp [← hH, k.apply_apply_eq_zero]
  obtain ⟨y, p⟩ := (k (F x)).1 (by simp [← hF, o])
  obtain ⟨w, q⟩ := onto.exists.1 ((e (H y)).1 (by rw [← hH, p, ex.apply_apply_eq_zero]))
  obtain ⟨x, q⟩ := (ex (y - d' w)).1 (by simp [hH, q])
  exact ⟨x, inj (by simp [hF, q, p, k.apply_apply_eq_zero])⟩

theorem From.short (k : z.From N b) (f : Slide M N s) (g : Slide N P t) (u : a + s = b) (v : b + t = c) (h : ∀ a' b' c', a' + s = b' → b' + t = c' → b' - b ∈ C →
    Function.Injective (f.app a' b') ∧ Function.Exact (f.app a' b') (g.app b' c') ∧ Function.Surjective (g.app b' c')) : z.From M a ↔ z.From P c := by
  have key {e} (m : e ∈ C) := z.short f g (a := a + e) (b := b + e) (c := c + e) (by grind) (by grind)
    (fun _ n => h _ _ _ (by grind) (by grind) (z.up (add_mem m n) 0)) (k (by simpa))
  exact ⟨fun h _ m => by simpa using (key m).1 (h (by simpa)), fun h _ m => by simpa using (key m).2 (h (by simpa))⟩

theorem From.sub (k : z.From N b) (A : GradedSubmodules N) (g : Slide N P t) (h : ∀ b', b' - b ∈ C → A.1 b' = (g.app b' (b' + t)).ker ∧ Function.Surjective (g.app b' (b' + t))) :
    z.From (GradedSubmodules.mod A) b ↔ z.From P (b + t) := k.short (.ofHom (GradedSubmodules.incl A)) g (add_zero _) rfl fun a b c u v m => by
  rw [add_zero] at u; subst u v; rw [Slide.ofHom_app]
  exact ⟨Subtype.val_injective, LinearMap.exact_iff.2 ((h a m).1.symm.trans (Submodule.range_subtype _).symm), (h a m).2⟩

theorem From.quot (k : z.From N b) {A : GradedSubmodules N} (h : z.From (GradedSubmodules.mod A) b) : z.From (GradedSubmodules.quot A) b := by
  simpa using (k.sub A (.ofHom (GradedSubmodules.proj A)) fun a _ => by
    rw [add_zero, Slide.ofHom_app]; exact ⟨(Submodule.ker_mkQ _).symm, Submodule.mkQ_surjective _⟩).1 h

theorem From.twist (h : z.From M (a + s)) : z.From (M.twist s) a := fun b m =>
  (congrArg (fun a => letI d := block M a a fun U T => (Koszul.coef z.x U T).1; Function.Exact d d) (funext fun T => add_right_comm b s (#T • z.h))).mp (h (b := b + s) (by simpa))

end Coords
end FormsAsCovers.Summit.Products.Spans
