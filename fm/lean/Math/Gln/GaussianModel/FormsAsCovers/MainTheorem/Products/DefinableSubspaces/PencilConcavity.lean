import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SkodaMonomials

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Products.Lat Tests.Filtration
open Summit.Model.Over (mul IsRegular)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b f s δ : Deg H}
  {z : Fin 2 → Subring.center Y.Ring} {N A : GradedSubmodules M}

def times (f : Deg H) (x : Subring.center Y.Ring) : Shifted M f := .central M f (Y.all.cen f x)

theorem times_le (x) (N : GradedSubmodules M) : (times f x).map N ≤ N := fun _ _ ⟨_, m, e⟩ => e ▸ GradedSubmodules.act_mem N m ..

theorem map_times (u : Shifted M s) (x) (N : GradedSubmodules M) : u.map ((times f x).map N) ≤ (times f x).map (u.map N) := by
  rintro b _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  have e : b - s - f + s = b - f := by abel
  exact ⟨u.app _ _ v, (u.map_apply e N).ge ⟨v, m, rfl⟩, (u.comm e (sub_add_cancel ..) ..).symm⟩

def Flows (z : Fin 2 → Subring.center Y.Ring) (f a : Deg H) (N : GradedSubmodules M) : Prop :=
  ∀ ⦃b⦄, IsConvex (b - a).1 → N.1 b ≤ ((times f (z 0)).map N ⊔ (times f (z 1)).map N).1 b

theorem iSup_two_le {α : Type} [CompleteLattice α] (u : Fin 2 → α) : ⨆ j, u j ≤ u 0 ⊔ u 1 := iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩)

theorem flows_top (h : Divides Y z f δ) (reg : IsRegular M) (c : IsConvex f.1) : Flows z f (2 • f) (⊤ : GradedSubmodules M) := fun b k =>
  (h.spans reg (a := b - f) (conv k (by push_cast; module)) c (sub_add_cancel ..)).ge.trans ((iSup_two_le _).trans
    (sup_le_sup (Submodule.map_top _).ge (Submodule.map_top _).ge))

theorem flows_gen (h : Divides Y z f δ) (V : Submodule Y.Cᵐᵒᵖ (M.obj a)) : Flows z f (a + δ + f) (GradedSubmodules.gen V) := fun b k =>
  (h.gen (c := b - f) (conv k (by push_cast; module)) (sub_add_cancel ..)).trans (iSup_two_le _)

namespace Flows

theorem mono (h : Flows z f a N) (c : IsConvex (b - a).1) : Flows z f b N := fun _ k => h (conv (Divisors.add_mem c k) (by push_cast; module))

theorem bot : Flows z f a (⊥ : GradedSubmodules M) := fun _ _ => bot_le

theorem sup (h : Flows z f a N) (k : Flows z f a A) : Flows z f a (N ⊔ A) := fun b c => by
  rw [(Shifted.gc _).l_sup, (Shifted.gc _).l_sup, sup_sup_sup_comm]; exact sup_le_sup (h c) (k c)

theorem map (h : Flows z f a N) (u : Shifted M s) : Flows z f (a + s) (u.map N) := fun b c =>
  (Submodule.map_mono (h (b := b - s) (conv c (by push_cast; module)))).trans
    ((u.gc.l_sup.trans_le (sup_le_sup (map_times u (z 0) N) (map_times u (z 1) N))) b)

variable [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)]

theorem relLength_le_succ_mul_of_isConvex (h : Flows z f a N) {A : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)} (keep : ∀ j {a b}, a + f = b → A a ≤ (A b).comap ((times f (z j)).app a b))
    (c : IsConvex (b + f - a).1) (k : ℕ) (e : b + k • f = s) (u : IsConvex f.1) : xs (N.1 s) (A s) ≤ (k + 1) * xs (N.1 b) (A b) := by
  have step (T : GradedSubmodules M) j {s t} (e : s + f = t) : xs (((times f (z j)).map T).1 t) (A t) ≤ xs (T.1 s) (A s) := by
    rw [Shifted.map_apply _ e, relLength_map_left]; exact relLength_mono₂ le_rfl (keep j e)
  suffices _ ∧ ∃ T : GradedSubmodules M, N.1 s ≤ ((times f (z 0)).map N ⊔ T).1 s ∧ xs (T.1 s) (A s) ≤ xs (N.1 b) (A b) from this.1
  induction k generalizing s with
  | zero => obtain rfl : b = s := (by simpa using e); exact ⟨by simp, N, le_sup_right, le_rfl⟩
  | succ k ih =>
    obtain ⟨l, T, p, q⟩ := ih rfl
    have up : b + k • f + f = s := by rw [← e]; module
    have key : N.1 s ≤ ((times f (z 0)).map N ⊔ (times f (z 1)).map T).1 s := by
      refine (h (conv (Divisors.add_mem c ((convex P).Convex.nsmul_mem u k)) (by rw [← e]; push_cast; module))).trans (sup_le le_sup_left ?_)
      refine le_trans ?_ ((Shifted.gc _).l_sup.trans_le (sup_le_sup_right (times_le (f := f) (z 1) ((times f (z 0)).map N)) ((times f (z 1)).map T)) s)
      rw [Shifted.map_apply _ up, Shifted.map_apply _ up]; exact Submodule.map_mono p
    refine ⟨(relLength_mono₂ key le_rfl).trans ((relLength_sup_le₂ ..).trans ?_), _, key, (step _ _ up).trans q⟩
    push_cast; linarith [step N 0 up, step T 1 up]

theorem excess_le_mul_along_pencil (h : Flows z f a N) {A : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)} (keep : ∀ a b (x : Subring.center (Y.all.Alg H)), A a ≤ (A b).comap (M.act a b x).hom)
    (c : IsConvex (b + f - a).1) (k : ℕ) (e : b + k • f = s) (u : IsConvex f.1) : xs (N.1 s) (A s) ≤ (k + 1) * xs (N.1 b) (A b) :=
  h.relLength_le_succ_mul_of_isConvex (fun _ _ _ _ => keep _ _ _) c k e u

theorem concave (h : Flows z f a N) (div : Divides Y z f δ) (reg : IsRegular M) (c : IsConvex b.1) (e : b + f + f = s) (k : IsConvex (s - a).1) :
    xs (N.1 s) ⊥ + xs (N.1 b) ⊥ ≤ 2 * xs (N.1 (b + f)) ⊥ := by
  let x j : Shifted M f := times f (z j)
  let p : M.obj b →ₗ[Y.Cᵐᵒᵖ] Fin 2 → M.obj (b + f) := .pi ![(x 1).app _ _, -(x 0).app _ _]
  let q : (Fin 2 → M.obj (b + f)) →ₗ[Y.Cᵐᵒᵖ] M.obj s := (x 0).app (b + f) _ ∘ₗ .proj 0 + (x 1).app (b + f) _ ∘ₗ .proj 1
  let U := Submodule.pi .univ fun _ : Fin 2 => N.1 (b + f)
  have inj : p.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v l => (injective_iff_map_eq_zero _).1
    (Model.injective_of_noZero (b := b + f) (reg.ray c) (fun j => (add_sub_cancel_left b f).symm ▸ of_mem ..) div.noZero) v
    (funext (Fin.forall_fin_two.2 ⟨neg_eq_zero.1 (congrFun l 1), congrFun l 0⟩))
  have one : N.1 s ≤ U.map q := fun v m => by
    obtain ⟨_, i, _, j, rfl⟩ := Submodule.mem_sup.1 (h k m)
    obtain ⟨v, i', rfl⟩ := (Shifted.map_apply _ e _).le i
    obtain ⟨w, j', rfl⟩ := (Shifted.map_apply _ e _).le j
    exact ⟨![v, w], Fin.forall_fin_two.2 ⟨fun _ => i', fun _ => j'⟩, rfl⟩
  have two : (N.1 b).map p ≤ U := Submodule.map_le_iff_le_comap.2 fun v m =>
    Fin.forall_fin_two.2 ⟨fun _ => GradedSubmodules.act_mem N m .., fun _ => Submodule.neg_mem _ (GradedSubmodules.act_mem N m ..)⟩
  have three : (N.1 b).map p ≤ q.ker := Submodule.map_le_iff_le_comap.2 fun v _ =>
    (congrArg (_ + ·) (map_neg ((x 1).app (b + f) s) _)).trans (add_neg_eq_zero.2 ((x 0).comm rfl e ..))
  have l := (relLength_mono₂ one le_rfl).trans ((relLength_map_left q U ⊥).trans_le (relLength_mono₂ le_rfl three))
  rw [relLength_of_le₂ two, relLength_map_left, ← LinearMap.ker, inj, ← Submodule.pi_univ_bot (ι := Fin 2), relLength_pi₂, Fin.sum_univ_two] at l
  linarith

theorem mul_le (h : Flows z f a N) (div : Divides Y z f δ) (reg : IsRegular M) (c : IsConvex a.1) (u : IsConvex f.1) {j k : ℕ} (l : j ≤ k)
    (p : a + j • f = b) (q : a + k • f = s) : j * xs (N.1 s) ⊥ ≤ k * xs (N.1 b) ⊥ := by
  subst p q
  let v (k : ℕ) := xs (N.1 (a + k • f)) ⊥
  have two k : v (k + 2) + v k ≤ 2 * v (k + 1) := by
    have := h.concave div reg (b := a + k • f) (s := a + (k + 2) • f) (Divisors.add_mem c ((convex P).Convex.nsmul_mem u k)) (by module)
      (conv ((convex P).Convex.nsmul_mem u (k + 2)) (by push_cast; module))
    rwa [show a + k • f + f = a + (k + 1) • f by module] at this
  have one (k : ℕ) : k * v (k + 1) ≤ (k + 1) * v k := by
    induction k with
    | zero => simpa using relLength_nonneg ..
    | succ k ih => push_cast; nlinarith [two k, k.cast_nonneg (α := ℝ)]
  change j * v k ≤ k * v j
  obtain rfl | z := j.eq_zero_or_pos
  · exact le_of_eq_of_le (by simp) (mul_nonneg k.cast_nonneg (relLength_nonneg ..))
  induction k, l using Nat.le_induction with
  | base => rfl
  | succ k l ih =>
    have : (0 : ℝ) < k := mod_cast z.trans_le l
    refine le_of_mul_le_mul_left ?_ this
    push_cast; nlinarith [one k, j.cast_nonneg (α := ℝ)]

end Flows

end FormsAsCovers.Summit.Products.Bridges
