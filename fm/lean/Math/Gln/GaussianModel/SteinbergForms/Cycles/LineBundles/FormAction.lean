import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StageForms

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op unit_fun_eq)

variable {G : DimGroup} {ι α I κ μ b : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Countable I] [Fintype κ] [Fintype μ] [Fintype b] {X : Stage G ι}
  {U W : Set Site} {R : X.Roots} {M T : X.Root} {π : I → Op X.Big} {c' : X.Big.Sub Unit} {z : X.Big.M}

set_option linter.unusedSectionVars false

scoped instance {K : Lin} : Module (Op K) K.M := 
  letI : SMul (Op K) K.M := ⟨(· ·)⟩; .ofMinimalAxioms (map_add ·) (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl

theorem op_smul {K : Lin} (f : Op K) (z : K.M) : f • z = f z := rfl

theorem Root.values_add (T : X.Root) {y z} (m : (fun _ => y) ∈ T.space) (n : (fun _ => z) ∈ T.space) : ∀ᶠ φ in T.values, φ (y + z) = φ y + φ z := by
  have h : ![y, z, y + z] ∈ T.space.pow _ := by simpa [Fin.forall_fin_succ, m, n] using! add_mem m n
  simpa [unit_fun_eq, sub_eq_zero] using (T.mem_Γ (A := .ker (.pull (fun _ : Unit => 2) - (.pull (fun _ => 0) + .pull fun _ => 1))) (by in_class) h).1
    (T.inf_le_Γ (by in_class) (by in_class) ⟨by simp [unit_fun_eq], h⟩)

variable (U T π c') in
structure Model where
  κ : Type
  [fintype : Fintype κ]
  (x θ σ : κ → Op X.Big)
  root : X.Root
  space : X.Big.Sub Unit
  const (q : κ) : (X.const.toClass ⊓ On Uᶜ) (θ q).graph ∧ (X.const.toClass ⊓ On Uᶜ) (σ q).graph
  σ_mem (z : X.Big.M) : (σ · z) ∈ (T.space ⊓ c').pow κ
  θ_mem {t : κ → X.Big.M} : t ∈ (T.space ⊓ c').pow κ → (fun _ => ∑ q, θ q (t q)) ∈ space
  θ_σ {z : X.Big.M} : (fun _ => z) ∈ space → ∑ q, θ q (σ q z) = z
  test (k : Option I) {t : κ → X.Big.M} : t ∈ (T.space ⊓ c').pow κ →
    ((fun _ => ∑ q, θ q (t q)) ∈ root.Γ (k.elim 1 π).ker ↔ ∀ᶠ φ in T.values, k.elim 1 π (∑ q, x q (φ (t q))) = 0)

attribute [instance] Model.fintype

namespace Model
variable (A B C : Model U T π c')

def sum (t : A.κ → X.Big.M) : Germ T.values X.Big.M := ↑fun φ : X.Big.M → X.Big.M => ∑ q, A.x q (φ (t q))

theorem sum_add {t s} (m : t ∈ (T.space ⊓ c').pow _) (n : s ∈ (T.space ⊓ c').pow _) : A.sum (t + s) = A.sum t + A.sum s :=
  Germ.coe_eq.2 ((eventually_all.2 fun q => T.values_add (mem_pow.1 m q).1 (mem_pow.1 n q).1).mono fun _ h => by simp [h, Finset.sum_add_distrib])

def val : X.Big.M →+ Germ T.values X.Big.M := .mk' (fun z => A.sum (A.σ · z)) fun y z => by simpa using! A.sum_add (A.σ_mem y) (A.σ_mem z)

theorem sum_eq_zero {t} (m : t ∈ (T.space ⊓ c').pow _) : A.sum t = 0 ↔ ∑ q, A.θ q (t q) = 0 := by
  have := A.test none m
  rw [Op.ker_eq_bot.2 Function.injective_id, Root.Γ_bot, Lin.Sub.mem_bot, unit_fun_eq] at this
  exact Germ.coe_eq.trans this.symm

theorem val_θ {t} (m : t ∈ (T.space ⊓ c').pow _) : A.val (∑ q, A.θ q (t q)) = A.sum t := by
  have n := sub_mem (A.σ_mem (∑ q, A.θ q (t q))) m
  have := A.sum_add n m
  rwa [sub_add_cancel, (A.sum_eq_zero n).2 (by simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib, A.θ_σ (A.θ_mem m), sub_self]), zero_add] at this

theorem val_eq_zero (m : (fun _ => z) ∈ A.space) : A.val z = 0 ↔ z = 0 := (A.sum_eq_zero (A.σ_mem z)).trans (by rw [A.θ_σ m])

theorem val_inj {y} (m : (fun _ => y) ∈ A.space) (n : (fun _ => z) ∈ A.space) (e : A.val y = A.val z) : y = z :=
  sub_eq_zero.1 ((A.val_eq_zero (z := y - z) (sub_mem m n)).1 (by rw [map_sub, e, sub_self]))

theorem mem_Γ (k) (m : (fun _ => z) ∈ A.space) : (fun _ => z) ∈ A.root.Γ (π k).ker ↔ π k • A.val z = 0 :=
  (A.θ_σ m ▸ A.test (some k) (A.σ_mem z) :).trans Germ.coe_eq.symm

def Acts (f g : Op X.Big) : Prop := ∀ z, (fun _ => g z) ∈ B.space ∧ B.val (g z) = f • A.val z

variable {A B C} {f f' g g' : Op X.Big}

theorem Acts.unique (h : A.Acts B f g) (k : A.Acts B f g') : g = g' :=
  Op.ext fun z => B.val_inj (h z).1 (k z).1 ((h z).2.trans (k z).2.symm)

theorem Acts.add (h : A.Acts B f g) (k : A.Acts B f' g') : A.Acts B (f + f') (g + g') := fun z => ⟨add_mem (h z).1 (k z).1, by simp [(h z).2, (k z).2, add_smul]⟩

theorem Acts.mul (k : B.Acts C f' g') (h : A.Acts B f g) : A.Acts C (f' * f) (g' * g) := fun z => ⟨(k _).1, by simp [(h z).2, (k _).2, mul_smul]⟩

theorem Acts.range_one (h : A.Acts A 1 g) : g.range = A.space := le_antisymm (fun _ m => have ⟨z, e⟩ := Op.mem_range.1 m; by simpa [e] using (h z).1)
  fun z m => Op.mem_range.2 ⟨z (), A.val_inj (h _).1 m ((h _).2.trans (one_smul ..))⟩

theorem Acts.const (h : A.Acts A 1 g) (k : X.const f.graph) (o : On U f.graph) (d : Disjoint T.sites U) (s : On Uᶜ A.space) (x : ∀ q, On Uᶜ (A.x q).graph) :
    A.Acts A f (f * g) := fun z => ⟨apply_mem (x := f) (On.indep_compl o s).symm (h z).1, by
  rw [← one_smul (Op X.Big) (A.val z), ← (h z).2]
  refine Germ.coe_eq.2 ((T.values_const k (On.compl o d) (t := (A.σ · (g z))) (mem_pow.2 fun q => (mem_pow.1 (A.σ_mem _) q).1)).mono fun φ e => ?_)
  simp only [Op.mul_apply, Function.comp, op_smul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Op.mul_apply (x := A.σ q), ← commute o (A.const q).2.2, Op.mul_apply, ← e, ← Op.mul_apply, ← commute o (x q)]; rfl⟩

theorem exists_acts {V} (v : V.Countable) (l : V ⊆ U) (o : ∀ q, On (V ∪ W ∪ T.sites)ᶜ (B.x q).graph) (o' : ∀ q, On (V ∪ W ∪ T.sites)ᶜ (f * A.x q).graph)
    (k : X.const c' ∧ On W c') (d : Disjoint V (W ∪ T.sites)) (d' : Disjoint W T.sites) (h : T.len (row (Sum.elim B.x (f * A.x ·))) ≤ T.len (row B.x)) :
    ∃ g, A.Acts B f g ∧ X.const g.graph ∧ On Vᶜ g.graph := by
  have e := T.exists_same (c := c') o o' (by sites) (by sites [k.2]) h
  obtain ⟨ρ, mρ, r⟩ := exists_choice_off (Θ := T.same B.x (f * A.x ·) ⊓ (T.space ⊓ c').pow _) X.rich_const v
    (Class.inf _ (T.const_Γ (by sites [Root.on_same o o'])) (Class.pow _ (Class.inf _ T.const_space k.1))) (by sites [T.on_Γ (Root.on_same o o'), T.on_space, k.2])
  obtain ⟨ρ, rfl, m⟩ := exists_mat mρ
  have le : X.const.toClass ⊓ On Uᶜ ≤ X.const.toClass ⊓ On Vᶜ := fun _ _ _ h => ⟨h.1, On.mono h.2 (by simpa)⟩
  refine ⟨∑ q, B.θ q * ∑ p, ρ q p * A.σ p, fun z => ?_, op_sum fun q => op_mul (le (B.const q).1) (op_sum fun p => op_mul (m q p) (le (A.const p).2))⟩
  obtain ⟨r, n⟩ := r _ (e.ge (A.σ_mem z))
  replace n : mat ρ (A.σ · z) ∈ (T.space ⊓ c').pow _ := mem_pow.2 fun q => mem_pow.1 n (.inl q)
  simp only [Op.sum_apply, Op.mul_apply]
  exact ⟨B.θ_mem n, (B.val_θ n).trans (Germ.coe_eq.2 (((T.rel_same (fun q => by sites [o q]) (fun q => by sites [o' q]) (mem_pow.2 fun q => (mem_pow.1 n q).1)
    (mem_pow.2 fun q => (mem_pow.1 (A.σ_mem z) q).1)).1 r).mono fun _ h => h.trans (map_sum f ..).symm))⟩

theorem matrixRank_eq {A : b → Model U T π c'} {B : μ → Model U T π c'} {f g : Matrix μ b (Op X.Big)} (h : ∀ i j, (A j).Acts (B i) (f i j) (g i j))
    (o : ∀ i j q, On (W ∪ T.sites)ᶜ (f i j * (A j).x q).graph) (k : On W c') (d : Disjoint W T.sites) :
    marking₂ g = rk c' * T.unit * T.len (.of fun i (q : Σ j, (A j).κ) => f i q.1 * (A q.1).x q.2) := by
  rw [← T.quotRank_pow_gamma_ker_eq_mul (f := .of fun i (q : Σ j, (A j).κ) => f i q.1 * (A q.1).x q.2) (fun _ _ => o ..) (by sites) (by sites), marking₂,
    show (mat g).range = (mat (.of fun i (q : Σ j, (A j).κ) => g i q.1 * (A q.1).θ q.2)).image ((T.space ⊓ c').pow _) from ?_, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  · congr 2
    refine Lin.Sub.ext fun t => and_congr_right fun m => ?_
    refine Iff.trans ?_ (T.mem_Γ (t := t) (Root.on_ker (f := .of fun i (q : Σ j, (A j).κ) => f i q.1 * (A q.1).x q.2) fun i q => On.mono (o i q.1 q.2) (by simp))
      (mem_pow.2 fun q => (mem_pow.1 m q).1)).symm
    have e (i) := (B i).val_eq_zero (z := ∑ j, g i j (∑ q, (A j).θ q (t ⟨j, q⟩))) (by rw [← Finset.sum_fn]; exact sum_mem fun j _ => (h i j _).1)
    simp only [map_sum (B _).val, (h _ _ _).2, fun j => (A j).val_θ (t := (t ⟨j, ·⟩)) (mem_pow.2 fun _ => mem_pow.1 m _)] at e
    have s (v : b → _ → X.Big.M) : ∑ j, (v j : Germ T.values X.Big.M) = ↑(∑ j, v j) := (map_sum (Germ.coeAddHom T.values) v _).symm
    simp only [sum, ← Germ.coe_smul, s] at e
    simpa [funext_iff, Fintype.sum_sigma, op_smul, EventuallyEq] using forall_congr' fun i => (e i).symm.trans Germ.coe_eq
  refine le_antisymm (Lin.Map.image_le_iff.2 fun z _ => ?_) (Lin.Map.image_le_iff.2 fun t _ => ?_) <;> rw [Lin.Map.mem_preimage, Lin.Map.mem_image]
  · refine ⟨fun q => (A q.1).σ q.2 (z q.1), mem_pow.2 fun q => mem_pow.1 (σ_mem ..) _, funext fun i => ?_⟩
    simp only [mat_apply, Fintype.sum_sigma, Matrix.of_apply, Op.mul_apply, ← map_sum]
    exact Finset.sum_congr rfl fun j _ => (B i).val_inj (h i j _).1 (h i j _).1 (by rw [(h i j _).2, (h i j _).2, val_θ _ (σ_mem ..)]; rfl)
  exact ⟨fun j => ∑ q, (A j).θ q (t ⟨j, q⟩), trivial, by simp [Fintype.sum_sigma]⟩

theorem eq_zero {s : X.Star ι} (m : ∀ q, A.x q ∈ s.gen.ops) (l : widthVolume G (T.width + s.width) ≤ T.len (row A.x)) (o : ∀ q, On (W ∪ T.sites)ᶜ (f * A.x q).graph)
    (k : On W c') (p : 0 < rk c') (d : Disjoint W T.sites) (h : ∀ z, f • A.val z = 0) : f = 0 := by
  have e := T.quotRank_pow_gamma_ker_eq_mul (f := row (f * A.x ·)) (c := c') (fun _ => o) (by sites) (by sites)
  have z : (T.space ⊓ c').pow _ ≤ T.null (f * A.x ·) := fun t n => (T.mem_null (fun q => by sites [o q]) (mem_pow.2 fun q => (mem_pow.1 n q).1)).2
    ((Germ.coe_eq.1 (show f • A.sum t = 0 from A.val_θ n ▸ h _)).mono fun _ h => by simpa [op_smul] using h)
  rw [excess_eq_zero₂.2 z, eq_comm, mul_eq_zero_iff_left (mul_pos p T.unit_pos).ne'] at e
  replace l := l.trans (s.len_le T (x := row A.x) (fun _ q => s.mem_forms (m q)) (row fun _ : Unit => f))
  rw [show T.len _ = 0 from .trans (congrArg _ (by ext1; simp [Matrix.mul_apply])) e, zero_add,
    le_mul_iff_one_le_right (show 0 < widthVolume G (T.width + s.width) from Finset.prod_pos fun j _ => G.vol_pos ((T.width_pos j).add (s.width_nonneg j))),
    marking₂, marking₂, mat_mul, Lin.Map.range.eq_1 (.comp ..),
    Lin.Map.image_comp, Lin.Map.rk_image _ (Lin.Map.image ..), excess_eq_rank_sub_rank_inf₂, _root_.sub_sub_cancel] at l
  grw [inf_le_right, ker_mat_unit, Op.rk_ker, le_sub_self_iff, ← matrixRank_unit_eq_norm] at l
  exact congr($((matrixRank_eq_zero_iff _).1 (l.antisymm (rk_nonneg _))) () ())

end Model

theorem Merges.exists_model {s : X.Star α} {x : κ → Op X.Big} {c} (h : Merges U W M T s x c c') (iso : R.HasIsos) (hπ : ∀ k, X.field (π k).graph ∧ On U (π k).graph) :
    ∃ A : Model U T π c', A.root = M ∧ A.space = M.space ⊓ c ∧ (∀ q, A.x q ∈ s.gen.ops) ∧ widthVolume G M.width ≤ T.len (row A.x) := by
  replace hπ (k : Option I) : X.field (k.elim 1 π).graph ∧ On U (k.elim 1 π).graph := k.rec (by simp) hπ
  obtain ⟨θ, k, o, i, t⟩ := h.exists_map iso hπ ⟨none, rfl⟩
  obtain ⟨σ, m, r⟩ := exists_choice_off (Θ := θ.graph ⊓ ((T.space ⊓ c').pow κ).comap .fst) X.rich_const h.countable.1
    (by have := T.const_space; have := h.const.2.1; in_class) (by sites [T.on_space, h.const.2.2, h.off.1])
  have n : (X.const.toClass ⊓ On Uᶜ) (M.space ⊓ c) := ⟨Class.inf _ M.const_space h.const.1.1, by sites [M.on_space, h.const.1.2, h.off.1]⟩
  obtain ⟨Z, cz, oz, j⟩ := X.rich_const.exists_isCompl_off (le_baseConstantPart n.1) h.countable.1 n.2
  replace r (z) (m : z ∈ M.space ⊓ c) : θ (σ z) = z ∧ σ z ∈ (T.space ⊓ c').pow κ := by
    simpa only [rel_inf, Lin.Map.rel_graph, rel_comap_fst] using r z (mem_map_snd.2 ((Lin.Map.mem_image.1 (i.ge m)).imp (by simp +contextual)))
  obtain ⟨τ, e, mτ⟩ := exists_mat (m.comp (hasMap_projAlong j n ⟨cz, oz⟩))
  obtain ⟨θ, rfl, mθ⟩ := exists_mat (P := X.const.toClass ⊓ On Uᶜ) ⟨k, o⟩
  replace e (z) : (τ · () z) = σ (projAlong j fun _ => z) := by simpa using congr($e fun _ => z)
  refine ⟨⟨κ, x, θ (), (τ · ()), M, M.space ⊓ c, fun q => ⟨mθ .., mτ ..⟩, fun z => e z ▸ (r _ (projAlong_mem ..)).2, fun m => i.le (Lin.Map.mem_image.2 ⟨_, m, rfl⟩),
    fun {z} m => congrFun (show mat θ (τ · () z) = fun _ => z by rw [e, (projAlong_eq_self j).2 m, (r _ m).1]) (), fun k _ m => (t k _ m).trans ?_⟩, rfl, rfl, h.mem, h.len⟩
  simp [T.mem_null (x := (k.elim 1 π * x ·)) (fun q => op_mul (by sites [(hπ k).2, h.off.1]) (On.compl (Star.on (h.mem q)) h.apart)) (mem_pow.2 fun q => (mem_pow.1 m q).1)]

end SteinbergForms.Twigs.Stage
