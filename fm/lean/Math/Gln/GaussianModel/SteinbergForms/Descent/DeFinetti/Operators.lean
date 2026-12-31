import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.Subquotient
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.OperatorMatrices

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Filter Topology Equiv
open GaussianFoundations.Laurent (Op)

variable {K L N : Lin} {ι α : Type} [Finite ι] [Finite α] {R T : Set Site}

variable (ι) in
def diag : Op L →+* L.Map ι ι where
  toFun a := ⟨fun x i => a (x i), inter fun i => a.graph.comap (.prod (.pull fun _ => i) (.pull fun _ => i)), fun x y => by
    have := @Op.rel_graph L a; simp only [Lin.Sub.Rel] at this; simp [Lin.Sub.Rel, this, funext_iff]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem diag_apply (a : Op L) (x : ι → L.M) : diag ι a x = fun i => a (x i) := rfl

theorem turn_eq_image (a : Op L) (X : L.Sub ι) : turn a.graph X = (diag ι a).image X := by ext; simp [Op.mem_turn_graph]

def kept (a : Op L) : Class L where
  Mem X := ∀ x ∈ X, (fun i => a (x i)) ∈ X
  top := by simp
  inf p q x h := ⟨p x h.1, q x h.2⟩
  map {_ _ _ _ f _} p := by rintro _ ⟨x, h, rfl⟩; exact ⟨_, p x h, funext (f.app_natural (a : L.M →+ L.M) x)⟩
  comap {_ _ _ _ f _} p x h := by rw [Lin.Sub.mem_comap]; convert p _ h; exact f.app_natural (a : L.M →+ L.M) x _

theorem kept_iff {a : Op L} {X : L.Sub ι} : kept a X ↔ turn a.graph X ≤ X := by
  rw [turn_eq_image, Lin.Map.image_le_iff]; simp only [SetLike.le_def, Lin.Map.mem_preimage]; rfl

theorem mem_graph {a : Op L} {v} : v ∈ a.graph ↔ a (v (.inl ())) = v (.inr ()) := by
  rw [← Sum.elim_comp_inl_inr v]; exact Op.rel_graph

theorem kept_graph {a b : Op L} (c : Commute a b) : kept a b.graph := fun x h => by
  rw [mem_graph] at h ⊢; rw [← h]; exact DFunLike.congr_fun c.eq.symm _

namespace SubquotientOperators

variable (S : Subquot L α)

def mk : S.top →+ S.lin.M := .mk' (fun t => S.cls (fun _ => t) ()) fun _ _ => rfl

theorem cls_eq (t : ι → S.top) : S.cls t = fun i => mk S (t i) := rfl

theorem mk_surjective : Function.Surjective (mk S) := fun x => let ⟨t, e⟩ := S.cls_surjective fun _ : Unit => x; ⟨t (), congrFun e ()⟩

theorem mk_eq {s t} : mk S s = mk S t ↔ s.1 - t.1 ∈ S.bot := by
  rw [← sub_eq_zero, ← map_sub]
  simpa [-map_sub, funext_iff, cls_eq, Subquot.flat, Pi.sub_def] using S.cls_eq_zero (t := fun _ : Unit => s - t)

def stab : Subring (L.Map α α) where
  carrier := {f | (∀ x ∈ S.top, f x ∈ S.top) ∧ ∀ x ∈ S.bot, f x ∈ S.bot}
  mul_mem' := by simp_all
  one_mem' := by simp
  add_mem' := by simp_all [add_mem]
  zero_mem' := by simp
  neg_mem' := by simp

theorem exists_op (f : stab S) : ∃ a : Op S.lin, a.graph = S.induce (f.1.graph.comap (.pull (Sum.elim (.inl (), ·) (.inr (), ·)))) ∧
    ∀ t, a (mk S t) = mk S ⟨f.1 t, f.2.1 _ t.2⟩ := by
  set Γ := S.induce (ι := Unit ⊕ Unit) _
  have r (t y) : Γ.Rel (fun _ => mk S t) (fun _ => y) ↔ mk S ⟨f.1 t, f.2.1 _ t.2⟩ = y := by
    simp only [Γ, Lin.Sub.Rel, S.mem_induce, Lin.Sub.mem_comap, Lin.Map.mem_graph, cls_eq, Mat.pull_app]; constructor
    · rintro ⟨u, g : f.1 (u (.inl ())) = u (.inr ()), e⟩
      refine ((mk_eq S).2 ?_).trans (congrFun e (.inr ()))
      simpa [g] using f.2.2 _ ((mk_eq S).1 (congrFun e (.inl ())).symm)
    · rintro rfl; exact ⟨Sum.elim (fun _ => t) fun _ => ⟨f.1 t, f.2.1 _ t.2⟩, rfl, by ext (_ | _) <;> rfl⟩
  obtain ⟨a, e⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨top_unique fun x _ => by
    obtain ⟨t, e⟩ := mk_surjective S (x ())
    exact mem_map_fst.2 ⟨_, by simpa only [e] using (r t _).2 rfl⟩, le_bot_iff.1 fun y h => by
      have := (r 0 (y ())).1 (by simpa [Lin.Sub.Rel, Pi.zero_def] using h)
      exact Lin.Sub.mem_bot.2 (funext fun _ => this.symm.trans (by simpa using (mk_eq S (t := 0)).2 (by simp)))⟩
  exact ⟨a, e, fun t => Op.rel_graph.1 (e ▸ (r t _).2 rfl)⟩

def op : stab S →+* Op S.lin :=
  have e f t := (exists_op S f).choose_spec.2 t
  .mk' ⟨⟨fun f => (exists_op S f).choose, Op.ext ((mk_surjective S).forall.2 (e 1))⟩, fun f g => Op.ext ((mk_surjective S).forall.2 fun t => by
    simp only [Op.mul_apply, e]; rfl)⟩ fun f g => Op.ext ((mk_surjective S).forall.2 fun t => by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, Op.add_apply, e]; rfl)

variable (f : stab S)

@[simp] theorem op_mk (t) : op S f (mk S t) = mk S ⟨f.1 t, f.2.1 _ t.2⟩ := (exists_op S f).choose_spec.2 t

theorem graph_op : (op S f).graph = S.induce (f.1.graph.comap (.pull (Sum.elim (.inl (), ·) (.inr (), ·)))) := (exists_op S f).choose_spec.1

theorem graph_op_diag {a : Op L} (h) : (op S ⟨diag α a, h⟩).graph = S.lax a.graph := by
  rw [graph_op, S.lax_apply]; congr 1; ext; simp [Lin.Map.mem_graph, mem_graph, funext_iff]

theorem lift_turn (Y : S.lin.Sub ι) : S.lift (turn (op S f).graph Y) = (f.1.right ι).image (S.lift Y) ⊔ S.bot.right ι := by
  have l : (f.1.right ι).image (S.lift Y) ≤ S.top.right ι := Lin.Map.image_le_iff.2 fun x h => by
    simpa using fun i => f.2.1 _ (mem_right.1 (S.lift_le Y h) i)
  rw [← inf_eq_left.2 l, ← S.lift_induce]; congr 1; ext y
  simp only [Op.mem_turn_graph, S.mem_induce, Lin.Map.mem_image, S.mem_lift]; constructor
  · rintro ⟨x, h, rfl⟩; obtain ⟨t, rfl⟩ := S.cls_surjective x
    exact ⟨fun i => ⟨f.1 (t i), f.2.1 _ (t i).2⟩, ⟨_, ⟨t, h, rfl⟩, by simp [Subquot.flat]⟩, by simp [cls_eq]⟩
  · rintro ⟨u, ⟨_, ⟨t, h, rfl⟩, e⟩, rfl⟩
    refine ⟨_, h, funext fun i => (op_mk ..).trans (congrArg (mk S) (Subtype.ext (funext fun a => ?_)))⟩
    simpa [Subquot.flat] using congrFun e (i, a)

theorem excess_turn₃ [Ranked L] (Y Z : S.lin.Sub ι) : S.size * exc (turn (op S f).graph Y) Z = exc ((f.1.right ι).image (S.lift Y)) (S.lift Z) := by
  rw [← S.excess_subquotient_lift, lift_turn, exc, exc, sup_assoc, sup_eq_right.2 (S.le_lift Z)]

def cls (C : Class L) (t : C S.top) (b : C S.bot) : Class S.lin where
  Mem Y := C (S.lift Y)
  top {_ _} := by rw [S.lift_top]; in_class
  inf _ _ := by rw [S.lift_inf]; in_class
  map _ := by rw [S.lift_map]; in_class
  comap _ := by rw [S.lift_comap]; in_class

end SubquotientOperators

variable [Tensor K] [Sited L] {j : SitedFieldEmbedding K L}

structure Space (j : SitedFieldEmbedding K L) (R : Set Site) (S : Subquot L α) where
  N : Lin
  [sited : Sited N]
  [complete : Complete N]
  i : SitedFieldEmbedding K N
  flat : FlatExt i
  b : Emb S.lin N
  ψ : Lax L N
  const {ι : Type} [Finite ι] (X : K.Sub ι) : ψ (j X) = i X
  ψ_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : ψ (perm g X) = perm g (ψ X)
  off {ι : Type} [Finite ι] {X : L.Sub ι} : On Rᶜ X → b (S.lax X) = ψ X
  b_perm {ι : Type} [Finite ι] {g : Perm Site} (X : L.Sub (ι × α)) : (∀ s ∈ R, g s = s) → b (S.induce (perm g X)) = perm g (b (S.induce X))
  «on» {ι : Type} [Finite ι] {X : L.Sub (ι × α)} {T : Set Site} : On (R ∪ T) X → On T (b (S.induce X))

attribute [instance] Space.sited Space.complete

theorem nonempty_space [Complete K] [Complete L] (rich : Nullstellensatz.Rich K) (flat : FlatExt j) (c : R.Countable) (S : Subquot L α)
    (ob : On R S.bot) (ot : On R S.top) : Nonempty (Space j R S) := by
  obtain ⟨H, _, i, b, h⟩ := exists_hides L c
  have := DeFinettiTheory.complete_of_hides h c
  let Q : Subquot H α := ⟨b S.bot, b S.top, by simpa [lt_iff_le_not_ge] using S.lt⟩
  have hb : On ∅ Q.bot := h.on (On.inl ob)
  have ht : On ∅ Q.top := h.on (On.inl ot)
  let _ := subquotSited Q hb ht
  obtain ⟨k, f, e⟩ := FlatTheory.subquot Q hb ht rich (FlatTheory.hides flat c h)
  have mp {ι : Type} [Finite ι] (g) (X : H.Sub (ι × α)) : Q.induce (perm g X) = perm g (Q.induce X) :=
    Q.lift_inj.1 (.trans (by simp [Q.lift_induce, On.fixed hb, On.fixed ht]) (lift_induce_perm Q hb ht g _).symm)
  have l {ι : Type} [Finite ι] (Y : S.lin.Sub ι) : Q.lift (Q.induce (b (S.lift Y))) = b (S.lift Y) :=
    Q.lift_induce_of_le (by simpa [-Emb.le_iff, Q] using b.mono (S.le_lift Y)) (by simpa [-Emb.le_iff, Q] using b.mono (S.lift_le Y))
  have ind {ι : Type} [Finite ι] (X : L.Sub (ι × α)) : Q.induce (b (S.lift (S.induce X))) = Q.induce (b X) :=
    Q.lift_inj.1 (by rw [l, S.lift_induce, Q.lift_induce]; simp [Q])
  refine ⟨Q.lin, k, f, ⟨.mk' (fun Y => Q.induce (b (S.lift Y))) (fun _ _ => Q.lift_inj.1 ?_) (fun _ _ => Q.lift_inj.1 ?_) fun _ _ => Q.lift_inj.1 ?_, fun Y => ?_⟩,
    Q.lax.comp i.toLax, fun X => (e X).symm, fun g X => by simp [Q.lax_apply, ← mp], fun o => (ind _).trans (by simp [Q.lax_apply, h.off o]),
    fun X f => (ind _).trans (by rw [h.map_perm X f, mp, ← ind]; rfl), fun {_ _ X T} o => ?_⟩
  · rw [Q.lift_inf, l, l, l]; simp
  · rw [Q.lift_map, l, l]; simp [S.lift_map, Q]
  · rw [Q.lift_comap, l, l]; simp [S.lift_comap, Q]
  · change rk (Q.induce _) = _; rw [Q.rk_eq, l, S.rk_eq]; simp [Subquot.size, Q]
  change On T (Q.induce _); rw [ind]
  obtain ⟨U, s, u, e⟩ := h.on o
  exact ⟨U, s, u, fun g f => by rw [← mp, e g f]⟩

variable {I : Type} {𝒰 : Ultrafilter I} {E : I → Lin} [∀ i, Sited (E i)] [Sited N] (Λ : SitedUltraproduct 𝒰 E N)

theorem lim_turn {Γ : ∀ i, (E i).Sub (Unit ⊕ Unit)} {X : ∀ i, (E i).Sub ι} (g : Families.supported E Γ) (x : Families.supported E X) :
    Families.supported E (fun i => turn (Γ i) (X i)) ∧ Λ.lim (fun i => turn (Γ i) (X i)) = turn (Λ.lim Γ) (Λ.lim X) := by
  have e {L : Lin} (Γ) (X : L.Sub ι) : turn Γ X = (X.comap .fst ⊓ inter fun i => Γ.comap (.prod (.pull fun _ => i) (.pull fun _ => i))).map .snd := by
    ext; simp [mem_turn, mem_map_snd, -Lin.Sub.mem_map, Lin.Sub.Rel]
  simp only [e]; refine ⟨by in_families, ?_⟩
  rw [Λ.lim_map _ (by in_families), Λ.lim_inf (by in_families) (by in_families), Λ.lim_inter fun _ => by in_families]
  simp only [Λ.lim_comap _ x, Λ.lim_comap _ g]

variable (E) in
def supportedOps : Subring (∀ i, Op (E i)) where
  carrier := {x | Families.supported E fun i => (x i).graph}
  mul_mem' := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun i => Twigs.op_mul (On.inl (h i)) (On.inr (k i))⟩
  add_mem' := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun i => Twigs.op_add (On.inl (h i)) (On.inr (k i))⟩
  neg_mem' := fun ⟨_, c, h⟩ => ⟨_, c, fun i => Twigs.op_neg (h i)⟩
  one_mem' := ⟨∅, by simp⟩
  zero_mem' := ⟨∅, by simp⟩

theorem exists_limOp : ∃ f : supportedOps E →+* Op N, ∀ x, (f x).graph = Λ.lim fun i => (x.1 i).graph := by
  choose f e using fun x : supportedOps E => (Op.exists_graph (Γ := Λ.lim fun i => (x.1 i).graph)).2 (by rw [← Λ.lim_map _ x.2, ← Λ.lim_comap _ x.2]; simp)
  have s (x : supportedOps E) : Families.supported E fun i => (x.1 i).graph := x.2
  refine ⟨.mk' ⟨⟨f, Op.graph_inj.1 ?_⟩, fun x y => Op.graph_inj.1 ?_⟩ fun x y => Op.graph_inj.1 ?_, e⟩ <;>
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, Subring.coe_add, Subring.coe_mul, Subring.coe_one, Pi.add_apply, Pi.mul_apply, Pi.one_apply,
      Op.graph_add, Op.graph_mul, Op.graph_one] <;>
    simp (disch := in_families) only [relComp, relSymm, relProd, relOfMat, Λ.lim_map, Λ.lim_inf, Λ.lim_comap, Λ.lim_bot, Λ.lim_prod]

def limOp : supportedOps E →+* Op N := (exists_limOp Λ).choose

theorem graph_limOp (x) : (limOp Λ x).graph = Λ.lim fun i => (x.1 i).graph := (exists_limOp Λ).choose_spec x

theorem tendsto_limOp (x) : Tendsto (fun i => ‖x.1 i‖) 𝒰 (𝓝 ‖limOp Λ x‖) := by
  simpa only [← Op.rk_range, Op.range, graph_limOp, ← Λ.lim_map _ x.2] using Λ.tendsto_rk (Families.map _ (f := .snd) x.2)

end SteinbergForms.Descent
