import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SkodaMonomials

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e e' g : Point} {E : Stage F} (m : Mult ι)

namespace Stage

theorem Sub.mem_pow {N : E.Sub} {n a v} : v ∈ (N.pow m n).1 a ↔ ∀ j, v j ∈ (N n).1 a := Set.mem_univ_pi

theorem Sub.pow_top : (⊤ : E.Sub).pow m = ⊤ := top_unique fun _ _ _ _ _ _ => trivial

theorem Sub.pow_bot : (⊥ : E.Sub).pow m = ⊥ := bot_unique fun _ _ _ h => funext fun j => h j trivial

theorem Sub.pow_sup (N A : E.Sub) : (N ⊔ A).pow m = N.pow m ⊔ A.pow m := le_antisymm (fun _ _ _ h => by
  choose x a y b e using fun j => Submodule.mem_sup.1 (h j trivial)
  exact Submodule.mem_sup.2 ⟨x, fun j _ => a j, y, fun j _ => b j, funext e⟩) ((pow_mono m).le_map_sup N A)

theorem Endo.pow_push (u : E.Endo e) (N) : (u.push N).pow m = (u.pow m).push (N.pow m) := le_antisymm (fun _ _ _ h => by
  choose x a e using fun j => h j trivial
  exact ⟨x, fun j _ => a j, funext e⟩) fun _ _ _ ⟨x, h, e⟩ j k => ⟨x j, h j k, congrFun e j⟩

theorem Scalar.matrix_comm (z) (u : E.Endo e') (N) : (u.pow m).push ((matrix m z e).push N) ≤ (matrix m z e).push ((u.pow m).push N) := fun n b => by
  obtain ⟨a, rfl⟩ : ∃ a, a + F.deg e n + u.shift n = b := ⟨b - u.shift n - F.deg e n, by abel⟩
  refine (Shifted.map_apply _ rfl _).trans_le (le_of_le_of_eq ?_ (Shifted.map_apply _ (add_right_comm ..) _).symm)
  rintro _ ⟨_, h, rfl⟩
  obtain ⟨v, h, rfl⟩ := (Shifted.map_apply _ rfl _).le h
  refine ⟨_, (Shifted.map_apply _ rfl _).ge ⟨v, ‹_›, rfl⟩, funext fun i => (Shifted.matrix_apply ..).trans ?_⟩
  exact ((congrArg ((u.u n).app _ _) (Shifted.matrix_apply ..)).trans ((map_sum ..).trans (Finset.sum_congr rfl fun j _ => (u.u n).comm rfl rfl ..))).symm

def innerMap {R V U α β : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U] (u : (α → V) →ₗ[R] α → U) : (α → β → V) →ₗ[R] α → β → U :=
  ⟨⟨fun v i j => u (v · j) i, fun _ _ => funext₂ fun i _ => congrFun (map_add u ..) i⟩, fun _ _ => funext₂ fun i _ => congrFun (map_smul u ..) i⟩

variable {m} (m' : Mult ι) (u : (E.pow m).Endo e) (N A : (E.pow m).Sub)

def Endo.inner : ((E.pow m').pow m).Endo e :=
  ⟨_, u.near, fun n => ⟨fun a b => innerMap ((u.u n).app a b), fun _ _ _ _ h k x v => funext₂ fun i j => congrFun ((u.u n).comm h k x (v · j)) i⟩⟩

variable {m' N} in
theorem Sub.mem_inner {n a v} : v ∈ (N.inner m' n).1 a ↔ ∀ j, (v · j) ∈ (N n).1 a := Submodule.mem_iInf _

theorem Sub.inner_top : (⊤ : (E.pow m).Sub).inner m' = ⊤ := top_unique fun _ _ _ _ => mem_inner.2 fun _ => trivial

theorem Sub.inner_bot : (⊥ : (E.pow m).Sub).inner m' = ⊥ := bot_unique fun _ _ _ h => funext₂ fun i j => congrFun (mem_inner.1 h j) i

theorem Sub.inner_sup : (N ⊔ A).inner m' = N.inner m' ⊔ A.inner m' := le_antisymm (fun _ _ _ h => by
  choose x a y b e using fun j => Submodule.mem_sup.1 (mem_inner.1 h j)
  exact Submodule.mem_sup.2 ⟨flip x, mem_inner.2 a, flip y, mem_inner.2 b, funext₂ fun i j => congrFun (e j) i⟩) ((inner_mono m m').le_map_sup N A)

theorem Sub.inner_inf : (N ⊓ A).inner m' = N.inner m' ⊓ A.inner m' :=
  le_antisymm ((inner_mono m m').map_inf_le N A) fun _ _ _ h => mem_inner.2 fun j => ⟨mem_inner.1 h.1 j, mem_inner.1 h.2 j⟩

theorem Endo.inner_push : (u.push N).inner m' = (u.inner m').push (N.inner m') := le_antisymm (fun _ _ _ h => by
  choose v a e using Sub.mem_inner.1 h
  exact ⟨flip v, Sub.mem_inner.2 a, funext₂ fun i j => congrFun (e j) i⟩) fun _ _ _ ⟨v, a, e⟩ => Sub.mem_inner.2 fun j => ⟨(v · j), Sub.mem_inner.1 a j, e ▸ rfl⟩

theorem Endo.inner_pull : (u.pull N).inner m' = (u.inner m').pull (N.inner m') :=
  funext fun _ => GradedSubmodules.ext fun _ => Submodule.ext fun _ => Sub.mem_inner.trans (Sub.mem_inner (N := N) (v := innerMap _ _)).symm

variable {m'} in
theorem Sits.inner {I J : (E.pow m).Part} (h : Sits g I J) : Sits g (I.inner m') (J.inner m') := by
  obtain ⟨C, c⟩ := m'.le
  refine le_of_le_of_eq (le_of_tendsto_of_tendsto' (b := large I ×ˢ large J) (tendsto_excess_large ((tendsto_image ..).comp tendsto_fst) ((tendsto_image ..).comp tendsto_snd) g)
    ((tendsto_excess_large tendsto_fst tendsto_snd g).const_mul C) fun x => le_of_tendsto_of_tendsto' (tendsto_excess₂ ..) ((tendsto_excess₂ ..).const_mul C) fun n => ?_) (by simp [h.eq])
  let f : (Fin (m'.q n) → (((E.pow m).M n).obj (F.deg g n))) →ₗ[(E.Y n).Cᵐᵒᵖ] (((E.pow m').pow m).M n).obj (F.deg g n) := ⟨⟨flip, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have k (N : (E.pow m).Sub) : ((N.inner m' n).1 _).comap f = .pi .univ fun _ => (N n).1 _ := Submodule.ext fun _ => Sub.mem_inner.trans Set.mem_univ_pi.symm
  have := congrArg ENNReal.toReal (Rk.comap_eq (f := f) (fun v => ⟨flip v, rfl⟩) ((x.1.inner m' n).1 _) ((x.2.inner m' n).1 _))
  rw [k, k, ← xs, relLength_pi₂, Fin.sum_const, nsmul_eq_mul] at this
  exact (div_le_iff₀ (Stage.pos _ n)).2 (this.ge.trans ((mul_le_mul_of_nonneg_right (c n) (relLength_nonneg ..)).trans_eq (by
    rw [term_eq]; field_simp [(E.pos n).ne', (m.pos n).ne'])))

theorem Part.gc_inner : GaloisConnection (Part.inner (E := E) (m := m) m') fun J => ⟨⟨Sub.inner m' ⁻¹' J, fun _ _ l => J.lower (Sub.inner_mono _ _ l)⟩,
  ⟨⊥, J.lower (Sub.inner_bot m').le J.bot_mem⟩, fun N a A b => ⟨N ⊔ A, J.lower (Sub.inner_sup ..).le (J.sup_mem a b), le_sup_left, le_sup_right⟩⟩ := fun _ _ => image_le _

namespace Images

variable {g₀ : Point}

def inner (U : (E.pow m).Images g) : ((E.pow m').pow m).Images g := ⟨fun k => (U.u k).inner m', U.slow, U.lt⟩

theorem inner_part (U : (E.pow m).Images g) : U.part.inner m' = (U.inner m').part := (Part.gc_inner m').l_iSup.trans <| iSup_congr fun k =>
  (image_principal ..).trans (by rw [Endo.inner_push, Sub.inner_top]; rfl)

variable (U : E.Images g₀) (l : g₀ ≤ g)
include l

theorem exists_add (k) : ∃ r : Point, r.Pos ∧ r + U.e k = g :=
  have p i := (U.lt k i).trans_le (l i); ⟨g - U.e k, fun i => tsub_pos_of_lt (p i), funext fun i => tsub_add_cancel_of_le (p i).le⟩

theorem isDef : E.plain.Def g U.part := .iSup fun k => by
  obtain ⟨r, q, rfl⟩ := U.exists_add l k
  rw [← Endo.map_principal, Order.Ideal.principal_top]; exact (Family.Def.top (𝒟 := E.plain) q).plain_map _ (U.slow k)

theorem sits_span (t) : Sits (g + t) U.part (span t U.part) := .iSup_le fun k => by
  obtain ⟨r, q, rfl⟩ := U.exists_add l k
  refine .mono ?_ le_rfl (span_mono _ (le_iSup _ k))
  rw [← Endo.map_principal, Order.Ideal.principal_top, ← Endo.map_span, add_right_comm]
  exact ((Family.Def.top (𝒟 := E.plain) (q.add t)).tame.excess_endo_map_le_of_isTame ((Family.Def.top (𝒟 := E.plain) q).tame.span q t) (q.add t) _).trans (sits_top q t)

end Images

end Stage

open Stage

namespace Family

structure IsBase (𝒟 : Family E) (B : E.Sub) : Prop where
  keeps {e : Point} {u : E.Endo e} : 𝒟.Op u → u.push B ≤ B
  plain {g : Point} : 𝒟.Has g → E.plain.Formula g B
  gen {g : Point} (e : Point) : 𝒟.Has g → Sits (g + e) (.principal B) (Stage.span e (.principal B))

variable {𝒟 : Family E} {B B' : E.Sub}

theorem IsBase.sup (h : 𝒟.IsBase B) (k : 𝒟.IsBase B') : 𝒟.IsBase (B ⊔ B') :=
  ⟨fun {_ u} o => u.gc_push.l_sup.trans_le (sup_le_sup (h.keeps o) (k.keeps o)), fun p => (h.plain p).sup (k.plain p),
    fun e p => by rw [principal_sup, Stage.span_sup]; exact (h.gen e p).sup (k.gen e p)⟩

theorem Has.exists_add (p : 𝒟.Has g) (l : e ≤ 𝒟.low) : ∃ g₀ : Point, g₀.Pos ∧ g₀ + e = g :=
  ⟨g - e, fun i => tsub_pos_of_lt ((l i).trans_lt (p i)), funext fun i => tsub_add_cancel_of_le ((l i).trans (p i).le)⟩

theorem isBase_image {κ : Type} [Fintype κ] (v : κ → E.Endo e) (z : e .slow = 0) (l : e ≤ 𝒟.low)
    (comm : ∀ {e'} {u : E.Endo e'} k, 𝒟.Op u → u.push ((v k).push ⊤) ≤ (v k).push ⊤) : 𝒟.IsBase (Finset.univ.sup fun k => (v k).push ⊤) := by
  refine Finset.sup_induction ⟨fun {_ u} _ => u.gc_push.l_bot.le, fun p => .base p.pos, fun _ _ => .of_le (by simp)⟩ (fun _ a _ => a.sup)
    fun k _ => ⟨comm k, fun p => ?_, fun t p => ?_⟩ <;> obtain ⟨g, q, rfl⟩ := p.exists_add l
  · simpa using Formula.push (𝒟 := E.plain) (u := v k) z trivial (.top q)
  · rw [← Endo.map_principal, Order.Ideal.principal_top, ← Endo.map_span, add_right_comm]
    exact ((Def.top (𝒟 := E.plain) (q.add t)).tame.excess_endo_map_le_of_isTame ((Def.top (𝒟 := E.plain) q).tame.span q t) (q.add t) _).trans (sits_top q t)

theorem IsBase.isFine (h : 𝒟.IsBase 𝒟.base) (scalar : ∀ {e} (z : E.Scalar e), 𝒟.Op z.endo) (plain : ∀ {g I}, 𝒟.Atom g I → E.plain.Def g I)
    (slow : ∀ t {g I}, 𝒟.Atom g I → 𝒟.Atom (g + Dir.slow.by t) I) : 𝒟.IsFine :=
  ⟨scalar, h.keeps, fun {g _} k => add_zero g ▸ k.imp 0 (fun p => ((h.plain p).add 0).isDef) bot_le (fun _ => trivial) fun p a => ((plain a).sup (h.plain p).isDef).add 0,
    fun t k => k.add _ (slow t), fun e p => (h.gen e p).eq⟩

end Family

namespace Rounding

theorem by_le {x : F.Axis} (K : Rounding x) : x.i.by K.e ≤ x.i.by K.ℓ := Pi.single_le_single.2 K.e_le

theorem keeps {x : F.Axis} (K : Rounding x) (u : E.Endo e) (l) : (u.pow _).push ((K.endo E l).push ⊤) ≤ (K.endo E l).push ⊤ :=
  (Scalar.matrix_comm _ _ u ⊤).trans ((K.endo E l).gc_push.monotone_l le_top)

theorem isFine {x : F.Axis} (K : Rounding x) (h : x.i ≠ .slow) (E) : (K.family E).IsFine :=
  (Family.isBase_image (𝒟 := K.family E) (K.endo E) (Pi.single_eq_of_ne' h _) K.by_le fun l ⟨v, e⟩ => e ▸ K.keeps v l).isFine
    (fun z => ⟨Scalar.endo (E := E) z, rfl⟩) False.elim fun _ => id

variable (K : Rounding F.first) (K' : Rounding F.second)

theorem pow_rel : (K'.rel E).pow m = Finset.univ.sup fun l => ((K'.endo E l).pow m).push ⊤ := by
  rw [rel, Finset.apply_sup_eq_sup_comp _ (Sub.pow_sup m) (Sub.pow_bot m)]
  exact Finset.sup_congr rfl fun l _ => (Endo.pow_push ..).trans (congrArg _ (Sub.pow_top m))

theorem inner_rel : (K.rel E).inner m = K.rel (E.pow m) := by
  rw [rel, Finset.apply_sup_eq_sup_comp _ (Sub.inner_sup m) (Sub.inner_bot m)]
  refine Finset.sup_congr rfl fun l _ => (Endo.inner_push ..).trans ?_
  rw [Sub.inner_top]
  refine funext fun n => GradedSubmodules.ext fun a => congrArg (Submodule.map · ⊤) (LinearMap.ext fun v => funext₂ fun i j => ?_)
  have k (E : Stage F) (b v) : ((K.endo E l).u n).app b a v i = _ := Shifted.matrix_apply (M := E.M n) (a := b) (b := a) _ v i
  exact (k E _ (v · j)).trans ((congrFun (k (E.pow m) _ v) j).trans (Finset.sum_apply ..)).symm

variable {K} in
theorem formula_inner {N} (h : (K.family E).Formula g N) : (K.family (E.pow m)).Formula g (N.inner m) := by
  have base : (K.family E).base.inner m = (K.family (E.pow m)).base := K.inner_rel m
  induction h with
  | top p => rw [Sub.inner_top]; exact .top p
  | base p => rw [base]; exact .base p
  | sup _ _ h k => rw [Sub.inner_sup]; exact h.sup k
  | inf _ _ h k => rw [Sub.inner_inf]; exact h.inf k
  | push z o _ h => obtain ⟨v, rfl⟩ := o; rw [Sub.inner_sup, base, Endo.inner_push]; exact h.push z ⟨v.pow m, rfl⟩
  | pull z o p _ h => obtain ⟨v, rfl⟩ := o; rw [Endo.inner_pull]; exact h.pull z ⟨v.pow m, rfl⟩ p
  | @solve _ _ _ _ _ s _ _ _ _ _ y _ _ h k =>
    rw [Sub.inner_sup, base]
    let t n : System _ _ ((K.on (E.pow m)).M n) := ⟨(s n).a, (s n).b, fun j i => ⟨fun a b => innerMap (((s n).u j i).app a b),
      fun _ _ _ _ h k x v => funext₂ fun l r => congrFun (((s n).u j i).comm h k x (v · r)) l⟩⟩
    convert Family.Formula.solve (𝒟 := K.family (E.pow m)) (s := t) ⟨y.left, y.right, y.zero, fun j i => (y.op j i).imp
        (fun z n => by simp only [t, z n]; rfl) fun ⟨e, _, ⟨v, q⟩, z⟩ => ⟨e, _, ⟨v.pow m, rfl⟩, fun n => by cases q; exact ⟨(z n).1, by simp only [t, ← (z n).2]; rfl⟩⟩⟩ h k using 2
    have sum {α : Type} [Fintype α] {n a} (v : α → (((E.pow m).pow K.toMult).M n).obj a) (r) : ((∑ i, v i) · r) = ∑ i, (v i · r) :=
      funext fun l => (congrFun (Finset.sum_apply l ..) r).trans ((Finset.sum_apply ..).trans (Finset.sum_apply l _ fun i => (v i · r)).symm)
    refine le_antisymm (fun n a v x => ?_) fun n a _ ⟨w, x, e⟩ => Sub.mem_inner.2 fun r =>
      ⟨fun i => (w i · r), ⟨fun i => Sub.mem_inner.1 (x.1 i) r, fun j => Set.mem_of_eq_of_mem (sum (fun i => ((t n).u j i).app _ _ (w i)) r).symm (Sub.mem_inner.1 (x.2 j) r)⟩, e ▸ rfl⟩
    choose w x e using Sub.mem_inner.1 x
    exact ⟨fun i l r => w r i l, ⟨fun i => Sub.mem_inner.2 (x · |>.1 i), fun j => Sub.mem_inner.2 fun r => Set.mem_of_eq_of_mem (sum _ r) ((x r).2 j)⟩,
      funext₂ fun l r => congrFun (e r) l⟩

variable {K} in
theorem def_inner {I} (h : (K.family E).Def g I) : (K.family (E.pow m)).Def g (I.inner m) :=
  .of_frequently ((tendsto_image (Sub.inner_mono _ m) I).frequently (h.frequently.mono fun _ k => (formula_inner m k).isDef))

variable {K K'} in
theorem def_atom {I} : (K.both K' E).Atom g I → (K.family (K'.on E)).Def g I := fun ⟨_, _, _, _, _, e, _, _, _, _, h⟩ => e ▸ def_inner _ h.isDef

namespace Covers

variable {K} {g₀ : Point} {U : (K.on E).Images g₀} {J : (K.on E).Part} (h : K.Covers E g U J)
include h

theorem inner : gap g (Part.inner m J) ((U.inner m).part ⊔ (K.family (E.pow m)).bot) = 0 := by
  have := gap_eq_zero.2 ((gap_eq_zero.1 h.near).imp (Sits.inner (m' := m)) Sits.inner)
  rwa [(Part.gc_inner (E := E) (m := K.toMult) m).l_sup, U.inner_part, show Part.inner m (K.family E).bot = (K.family (E.pow m)).bot from (image_principal ..).trans (congrArg _ (K.inner_rel m))] at this

theorem sits (e) : Sits (g + e) U.part ((K.family E).span e J) :=
  ((U.sits_span h.le e).trans (((gap_eq_zero.1 h.near).2.mono le_sup_left le_rfl).span e)).mono le_rfl le_sup_left

theorem span (z : e .slow = 0) : K.Covers E (g + e) U ((K.family E).span e J) := ⟨le_add_right h.le, h.isDef.span (K.isFine (by simp) E) z,
  gap_eq_zero.2 ⟨(((gap_eq_zero.1 h.near).1.span e).mono le_rfl (span_le ..)).sup_le (.of_le le_sup_right), (h.sits e).sup_le (.of_le le_sup_right)⟩⟩

theorem slow (t) : K.Covers E (g + Dir.slow.by t) U J := have fine := K.isFine (by simp) E; ⟨le_add_right h.le, h.isDef.add _,
  gap_eq_zero.2 ⟨((fine.plain h.isDef).sits_slow t).trans (((gap_eq_zero.1 h.near).1.span _).mono le_rfl (span_le ..)),
    ((h.sits _).mono le_rfl (sup_le (span_le ..) (h.isDef.bot_le fine))).sup_le (.of_le (h.isDef.bot_le fine))⟩⟩

theorem exists_add (e) : ∃ J, K.Covers E (g + e) U J := by
  have := (h.slow (e .slow)).span (e := Function.update e .slow 0) (by simp)
  rw [add_assoc, show Dir.slow.by (e .slow) + Function.update e .slow 0 = e from funext fun i => by cases i <;> simp] at this
  exact ⟨_, this⟩

end Covers

variable {K K'} in
theorem gap_atom {I} (h : (K.both K' E).Atom g I) : ∃ (κ : Type) (g₀ e : κ → Point) (u : ∀ k, (K.on E).Endo (e k)), (∀ k, (∀ i, Dir.two.by K'.ℓ i < g₀ k i) ∧ g₀ k + e k = g) ∧
    gap g I ((⨆ k, .principal (((u k).inner K'.toMult).push ⊤)) ⊔ .principal (K.rel _)) = 0 := by
  obtain ⟨J, _, g, δ, U, rfl, rfl, -, l, -, h⟩ := h
  choose r p e using U.exists_add le_rfl
  exact ⟨U.κ, (r · + δ), _, U.u, fun k => ⟨fun i => (l i).trans_lt (lt_add_of_pos_left _ (p k i)), by rw [add_right_comm, e]⟩, h.inner _⟩

variable {K K'} in
theorem def_of_both {I} (h : (K.both K' E).Def g I) : (K.family (K'.on E)).Def g I := by
  have key {g} (p : (K.both K' E).Has g) : (K.family (K'.on E)).Def g (K.both K' E).bot := by
    obtain ⟨g, -, rfl⟩ := p.exists_add (le_add_left K'.by_le)
    have q : (K.family (K'.on E)).Has g := fun i => lt_of_add_lt_add_right ((add_le_add le_rfl (K'.by_le i)).trans_lt (p i))
    refine Family.Formula.isDef (N := K.rel _ ⊔ (K'.rel E).pow _) ?_
    rw [pow_rel, sup_comm]
    exact Finset.sup_induction (p := fun N => (K.family (K'.on E)).Formula _ (N ⊔ K.rel _)) (by rw [bot_sup_eq]; exact .base (q.add _))
      (fun _ a _ b => by rw [sup_sup_distrib_right]; exact a.sup b) fun l _ => .push (by simp) ⟨_, rfl⟩ (.top q)
  exact add_zero g ▸ h.imp 0 (fun p => (key p).add 0) le_sup_left (fun ⟨_, e⟩ => ⟨_, e⟩) fun p a => ((def_atom a).sup (key p)).add 0

theorem atom_slow (t) {g I} : (K.both K' E).Atom g I → (K.both K' E).Atom (g + Dir.slow.by t) I := fun ⟨J, J₀, g₀, δ, U, a, e, p, l, k, h⟩ =>
  ⟨J, J₀, g₀, δ + Dir.slow.by t, U, a, e ▸ (add_assoc ..).symm, p.trans_le le_self_add, le_add_right l, k, h.slow t⟩

theorem isFine_both (E) : (K.both K' E).IsFine := by
  refine Family.IsBase.isFine (.sup (Family.isBase_image (𝒟 := K.both K' E) (K.endo (K'.on E)) (by simp) (le_add_right K.by_le) fun l ⟨v, e⟩ => e ▸ K.keeps (v.pow _) l) ?_)
    (fun z => ⟨Scalar.endo (E := E) z, rfl⟩) (fun a => (K.isFine (by simp) _).plain (def_atom a)) (K.atom_slow K')
  rw [pow_rel]
  refine Family.isBase_image _ (by simp) (le_add_left K'.by_le) fun l ⟨v, e⟩ => ?_
  rw [← e, ← Sub.pow_top, ← Endo.pow_push, ← Endo.pow_push]; exact Sub.pow_mono _ (K'.keeps v l)

end Rounding

end FormsAsCovers.Summit.Products.Lat
