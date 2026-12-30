import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Base

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
open GaussianFoundations.Laurent (Op unit_fun_eq)
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] {α : Type*} {a b c κ κ' : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype κ] [Fintype κ'] {k F : SubField Ω} {X Y : Gen Ω}
  {N N' K K' B B' : Ω.Sub Unit} {n n' : ℕ} {U : Set Site} {x y : Op Ω}

set_option linter.unusedSectionVars false

structure IsChart (F : SubField Ω) (X : Gen Ω) (N K : Ω.Sub Unit) (n : ℕ) : Prop where
  on : On X.sites N ∧ On X.sites K
  field : ∀ e ∈ X.ops, F e.graph
  kills : ∀ e ∈ X.ops, K ≤ e.ker
  out : ∃ (c : Type) (_ : Fintype c) (e : c → Op Ω), Fintype.card c = n ∧ Set.range e = X.ops ∧ n * exc N K ≤ rk ((mat (row e)).image (N.pow c))

namespace IsChart

theorem one : IsChart F 1 ⊤ ⊥ 1 :=
  ⟨by simp, by simp [Op.graph_one], by simp, Unit, inferInstance, 1, rfl, by simp [Pi.one_def], by simp [-Lin.Map.mem_image, ← Lin.Map.range.eq_1]⟩

theorem mul (h : IsChart F X N K n) (h' : IsChart F Y N' K' n') (d : Disjoint X.sites Y.sites) : IsChart F (X * Y) (N ⊓ N') (K ⊔ K') (n * n') := by
  obtain ⟨⟨o, q⟩, f, z, c, _, e, rfl, r, l⟩ := h
  obtain ⟨⟨o', q'⟩, f', z', c', _, e', rfl, r', l'⟩ := h'
  refine ⟨by constructor <;> rw [Gen.sites_mul] <;> sites, fun _ ⟨_, _, x, _, y, e⟩ => e ▸ op_mul (f _ x) (f' _ y), ?_, c × c', inferInstance,
    fun p => e p.1 * e' p.2, Fintype.card_prod .., by ext; simp [Gen.mem_mul, d, ← r, ← r'], ?_⟩
  · rintro _ ⟨-, x, i, y, j, rfl⟩
    exact sup_le ((z x i).trans fun _ => by simp +contextual [(commute (X.on i) (On.compl (Y.on j) d)).eq]) ((z' y j).trans fun _ => by simp +contextual)
  have u (_ : Unit) (p) := X.on (r.le ⟨p, rfl⟩)
  have u' (_ : Unit) (p) := On.compl (Y.on (r'.le ⟨p, rfl⟩)) d
  have i := (hasMap_mat (f := row e) u).image (Class.pow _ o)
  have i' := (hasMap_mat (f := row e') u').image (Class.pow _ (On.compl o' d))
  have := exc_nonneg N' K'; have := rk_nonneg ((mat (row e)).image (N.pow c))
  grw [excess_inf_sup_of_on_compl₂ o q (On.compl o' d) (On.compl q' d), Nat.cast_mul, mul_mul_mul_comm, l, l', ← (On.indep_compl i i').rk_inf]
  refine rk_mono fun z m => ?_
  obtain ⟨t, m, h⟩ := exists_kron (f := row e) (g := row e') (pow_unit _).le (pow_unit _).le u u' o (On.compl o' d) i' (z := fun _ => z ()) (mem_pow.2 fun _ => m)
  exact Lin.Map.mem_image.2 ⟨t, m, funext fun _ => h default⟩

theorem prod {X : α → Gen Ω} {N K : α → Ω.Sub Unit} {n : α → ℕ} (h : ∀ a, IsChart F (X a) (N a) (K a) (n a)) (d : Pairwise fun a b => Disjoint (X a).sites (X b).sites) (s : Finset α) :
    IsChart F (∏ a ∈ s, X a) (s.inf N) (s.sup K) (∏ a ∈ s, n a) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons a s m k =>
    rw [prod_cons, prod_cons, inf_cons, sup_cons]
    exact (h a).mul k (by simpa [Gen.sites_prod] using fun b n => d (ne_of_mem_of_not_mem n m).symm)

theorem smul (h : IsChart F X N K n) (g : Equiv.Perm Site) : IsChart F (g • X) (perm g N) (perm g K) n := by
  obtain ⟨o, f, z, c, _, e, m, r, l⟩ := h
  refine ⟨by simpa, Set.forall_mem_image.2 (by simpa), Set.forall_mem_image.2 (by simpa), c, _, (g • e ·), m, by rw [Gen.ops_smul, ← r, ← Set.range_comp]; rfl, ?_⟩
  rwa [← (perm g).rk_eq, Hom.map_image, onMap_mat, Lax.map_pow, ← (perm g).excess_hom_eq] at l

theorem exists_index (h : IsChart F X N K n) : ∃ e : Fin n → Op Ω, Set.range e = X.ops ∧ ∀ z ∈ N.pow _, ∑ q, e q (z q) = 0 ↔ z ∈ K.pow _ := by
  obtain ⟨c, _, e, rfl, r, l⟩ := h.out
  have i : N.pow c ⊓ K.pow c = N.pow c ⊓ (mat (row e)).ker := eq_of_le_of_rk_le (inf_le_inf_left _ fun z m => by
    simpa [unit_fun_eq] using sum_eq_zero fun q _ => Op.mem_ker.1 (h.kills _ (r.le ⟨q, rfl⟩) (mem_pow.1 m q))) (by
      rw [← Nat.card_eq_fintype_card, ← excess_pow₄, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at l; linarith)
  let s := Fintype.equivFin c
  refine ⟨e ∘ s.symm, by simpa, fun z m => ?_⟩
  simpa [mem_pow.1 m, unit_fun_eq, ← s.sum_comp, s.surjective.forall] using congr(z ∘ s ∈ $i.symm)

end IsChart

theorem exists_isChart [Complete Ω] {W : Set Site} (r : F.Rich) (x : F N) (y : F K) (u : U.Countable) (w : W.Countable) (d : Disjoint U W) (o : On W N)
    (q : On W K) (l : n * exc N K ≤ 1) : ∃ X, IsChart F X N K n ∧ W ⊆ X.sites ∧ Disjoint U X.sites := by
  obtain ⟨C, c, oc, i⟩ := r.exists_isCompl_off (X := N ⊔ K) (le_baseConstantPart (Class.sup _ x y)) u (by sites)
  obtain ⟨B, b, ob, e⟩ := exists_rk_off (a := Unit) r u (t := n * exc N K) (by simp [mul_nonneg]) (by simpa)
  obtain ⟨f, z, rfl, h⟩ := exists_mat_eq (A := (K ⊔ C).pow (Fin n)) r u (by in_class) b (by sites) ob (by
    have := rk_sup_add_inf K C
    rw [(i.disjoint.mono_left le_sup_right).eq_bot, rk_bot, add_zero, eq_sub_of_add_eq' (rk_add_of_isCompl i)] at this
    simp [this, e, exc]; ring)
  obtain ⟨V, s, v, m⟩ := On.exists_countable_family fun q => (h () q).2
  refine ⟨⟨W ∪ V, .range (f ()), w.union v, fun ⟨q, e⟩ => e ▸ On.inr (m q)⟩, ⟨⟨On.inl o, On.inl q⟩, Set.forall_mem_range.2 fun q => (h () q).1,
    Set.forall_mem_range.2 fun q t m => ?_, Fin n, inferInstance, f (), by simp, rfl, e.ge.trans ?_⟩, by simp, by dsimp only; sites⟩
  · rw [Op.mem_ker, ← mat_single]
    exact congrFun (Lin.Map.mem_preimage.1 (z.ge (mem_pow.2 fun p => le_sup_left (a := K) (by by_cases k : p = q <;> simp [k, m])))) ()
  rw [Lin.Map.rk_image, Lin.Map.rk_image, show (mat (row (f ()))).ker = _ from z, z, exc, exc, ← pow_sup, ← sup_assoc, i.sup_eq_top]; simp

variable (k X B) in
def sec : AddSubgroup (Op Ω) := .closure (X.ops * {ξ | k ξ.graph ∧ ξ.range ≤ B})

@[gcongr] theorem sec_mono (l : B ≤ B') : sec k X B ≤ sec k X B' := by unfold sec; gcongr

theorem mem_sec {e : c → Op Ω} (r : Set.range e = X.ops) : x ∈ sec k X B ↔ ∃ ξ : c → Op Ω, (∀ q, k (ξ q).graph ∧ (ξ q).range ≤ B) ∧ ∑ q, e q * ξ q = x := by
  classical
  refine ⟨fun h => ?_, fun ⟨ξ, h, s⟩ => s ▸ sum_mem fun q _ => AddSubgroup.subset_closure (Set.mul_mem_mul (r.le ⟨q, rfl⟩) (h q))⟩
  have z : k (0 : Op Ω).graph := (ops _).zero_mem
  rw [sec, ← r] at h
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨_, ⟨q, rfl⟩, ξ, h, rfl⟩ := h
    exact ⟨fun p => if p = q then ξ else 0, fun p => by by_cases m : p = q <;> simp [m, z, h.1, h.2], by simp⟩
  | zero => exact ⟨0, by simp [z]⟩
  | add _ _ _ _ i j =>
    obtain ⟨⟨ξ, h, rfl⟩, η, k, rfl⟩ := And.intro i j
    exact ⟨ξ + η, fun q => ⟨(ops _).add_mem (h q).1 (k q).1, Op.range_add_le.trans (sup_le (h q).2 (k q).2)⟩, by simp [mul_add, sum_add_distrib]⟩
  | neg _ _ h =>
    obtain ⟨ξ, h, rfl⟩ := h
    exact ⟨(ξ · * -1), fun q => ⟨by simpa using op_neg (h q).1, Op.range_mul_le.trans (h q).2⟩, by simp⟩

theorem exists_of_mem_sec {e : c → Op Ω} (r : Set.range e = X.ops) (m : x ∈ sec k X B) (u : U.Countable) (d : Disjoint U X.sites) (o : On Uᶜ x.graph)
    (b : On Uᶜ B) : ∃ ξ : c → Op Ω, (∀ q, k (ξ q).graph ∧ (ξ q).range ≤ B ∧ On Uᶜ (ξ q).graph) ∧ ∑ q, e q * ξ q = x := by
  obtain ⟨ξ, h, s⟩ := (mem_sec r).1 m
  obtain ⟨g, f, i⟩ := exists_perm_off_family u (X := fun q : Option c => B.prod (q.elim x e).graph)
    (fun q => Class.prod _ b (q.rec o fun q => On.compl (X.on (r.le ⟨q, rfl⟩)) d)) fun q => (ξ q).graph
  have fix (q : Option c) : g • q.elim x e = q.elim x e := Op.graph_inj.1 (by simpa using congr($(f q).map .snd))
  have eq : perm g B = B := by simpa using congr($(f none).map .fst)
  exact ⟨(g • ξ ·), fun q => by rw [← eq]; simp [h q, i q],
    by simpa [smul_sum, show g • x = x from fix none, fun q => show g • e q = e q from fix (some q)] using congr(g • $s)⟩

theorem IsChart.mul_mem (h : IsChart F X N K n) (i : x ∈ sec k X B) (j : y ∈ sec k Y B') (d : Disjoint X.sites Y.sites) (o : On Y.sitesᶜ x.graph)
    (b : On Y.sitesᶜ B) (b' : On Y.sites B') : x * y ∈ sec k (X * Y) (B ⊓ B') := by
  obtain ⟨e, r, -⟩ := h.exists_index
  obtain ⟨ξ, h, rfl⟩ := exists_of_mem_sec r i Y.countable d.symm o b
  refine (AddSubgroup.closure_le ((sec ..).comap (.mulLeft _))).2 ?_ j
  rintro _ ⟨f, m, η, ⟨c, l⟩, rfl⟩
  refine (sum_mul ..).symm.subst (motive := (· ∈ sec ..)) (sum_mem fun q _ => AddSubgroup.subset_closure ⟨_, ⟨d, _, r.le ⟨q, rfl⟩, _, m, rfl⟩, ξ q * η,
    ⟨(ops _).mul_mem (h q).1 c, le_inf (Op.range_mul_le.trans (h q).2.1) fun z t => ?_⟩, (commute (Y.on m) (h q).2.2).mul_mul_mul_comm ..⟩)
  obtain ⟨t, s⟩ := Op.mem_range.1 t
  simpa [← Op.mul_apply, s] using apply_mem (On.indep_compl b' (h q).2.2) (l (Op.mem_range.2 ⟨t, rfl⟩))

theorem smul_mem_sec (g : Equiv.Perm Site) (h : x ∈ sec k X B) : g • x ∈ sec k (g • X) (perm g B) :=
  (AddSubgroup.closure_le ((sec ..).comap (DistribSMul.toAddMonoidHom _ g))).2 (by
    rintro _ ⟨e, m, ξ, h, rfl⟩; exact AddSubgroup.subset_closure ⟨_, ⟨e, m, rfl⟩, g • ξ, by simpa using h, by simp⟩) h

variable (k X B) in
def Spans (y : κ → Op Ω) : Prop := ∀ x ∈ sec k X B, x ∈ AddSubgroup.closure (Set.range y * {ξ | k ξ.graph})

theorem spans_iff {y : κ → Op Ω} : Spans k X B y ↔
    ∀ e ∈ X.ops, ∀ ξ : Op Ω, k ξ.graph → ξ.range ≤ B → e * ξ ∈ AddSubgroup.closure (Set.range y * {ξ | k ξ.graph}) :=
  (AddSubgroup.closure_le _).trans (by simp [Set.mul_subset_iff])

theorem Spans.mono {y : κ → Op Ω} {z : κ' → Op Ω} (h : Spans k X B y) (l : Set.range y ⊆ .range z) : Spans k X B z :=
  fun x m => AddSubgroup.closure_mono (Set.mul_subset_mul_right l) (h x m)

theorem Spans.exists_eq {y : κ → Op Ω} (h : Spans k X B y) (m : x ∈ sec k X B) : ∃ ξ : κ → Op Ω, (∀ q, k (ξ q).graph) ∧ ∑ q, y q * ξ q = x := by
  obtain ⟨U, u, o⟩ := exists_on_family fun q => (y q).graph
  simpa using (mem_sec (k := k) (X := ⟨U, .range y, u, fun ⟨q, e⟩ => e ▸ o q⟩) (B := ⊤) rfl).1 (by simpa [sec] using h x m)

theorem Spans.smul {y : κ → Op Ω} (h : Spans k X B y) (g : Equiv.Perm Site) : Spans k (g • X) (perm g B) (g • y ·) := fun x m => by
  obtain ⟨ξ, c, e⟩ := h.exists_eq (x := g⁻¹ • x) (by simpa using smul_mem_sec g⁻¹ m)
  rw [← eq_inv_smul_iff.1 e, smul_sum]
  exact sum_mem fun q _ => AddSubgroup.subset_closure ⟨_, ⟨q, rfl⟩, g • ξ q, by simp [c], by simp⟩

theorem IsChart.exists_spans [Complete Ω] (h : IsChart F X N K n) (r : k.Rich) (b : k B) {m : ℕ} (l : n * rk B ≤ m) :
    ∃ y : Fin m → Op Ω, (∀ q, y q ∈ sec k X B) ∧ Spans k X B y := by
  obtain ⟨e, i, -⟩ := h.exists_index
  obtain ⟨ξ, s, c⟩ := exists_mat_range (b := Fin m) (B := B.pow (Fin n)) r Set.countable_empty (Class.pow _ b) (by simp) (by simpa)
  refine ⟨fun q => ∑ p, e p * ξ p q, fun q => (mem_sec i).2 ⟨_, fun p => ⟨(c p q).1, range_le_pow.1 s.le p q⟩, rfl⟩, spans_iff.2 ?_⟩
  rw [← i]
  rintro _ ⟨p, rfl⟩ η x l
  obtain ⟨θ, t, z⟩ := exists_mul_eq (g := .of fun q (_ : Unit) => if q = p then η else 0) r (fun p q => (c p q).1)
    (fun q _ => by by_cases n : q = p <;> simp [n, x]) (s ▸ range_le_pow.2 fun q _ => by by_cases n : q = p <;> simp [n, l])
  convert sum_mem (t := univ) fun q _ => AddSubgroup.subset_closure (Set.mul_mem_mul (t := {ξ : Op Ω | k ξ.graph})
    (Set.mem_range_self (f := fun q => ∑ p, e p * ξ p q) q) (z q ()))
  replace t := congr((row e * $t.symm) () ())
  rw [← Matrix.mul_assoc] at t
  simpa [Matrix.mul_apply] using t

theorem Spans.mul [Complete Ω] {y : κ → Op Ω} {z : κ' → Op Ω} (h : Spans k X B y) (h' : Spans k Y B' z) (r : k.Rich) (o : ∀ q, On X.sites (y q).graph)
    (b : k B') (o' : On X.sitesᶜ B') : Spans k (X * Y) (B ⊓ B') fun q : κ × κ' => y q.1 * z q.2 := by
  obtain ⟨C, c, oc, i⟩ := r.exists_isCompl_off (le_baseConstantPart b) X.countable o'
  obtain ⟨π, p, m⟩ := exists_mat (hasMap_projAlong i (P := k.toClass ⊓ On X.sitesᶜ) ⟨b, o'⟩ ⟨c, oc⟩)
  replace p (t) : (fun _ => π () () t) = projAlong i fun _ => t := by simp [← p]
  refine spans_iff.2 ?_
  rintro _ ⟨d, e, u, f, v, rfl⟩ ξ x l
  have fix : π () () * ξ = ξ := Op.ext fun t => congrFun ((p _).trans ((projAlong_eq_self i).2 (l (Op.mem_range.2 ⟨t, rfl⟩)).2)) ()
  obtain ⟨η, n, s⟩ := h.exists_eq (AddSubgroup.subset_closure (Set.mul_mem_mul u ⟨x, l.trans inf_le_left⟩))
  choose θ t w using fun q => h'.exists_eq (x := f * (π () () * η q)) (AddSubgroup.subset_closure (Set.mul_mem_mul v
    ⟨(ops _).mul_mem (m () ()).1 (n q), Op.range_mul_le.trans fun _ h => have ⟨t, e⟩ := Op.mem_range.1 h; by simpa [← p, e] using projAlong_mem i fun _ => t⟩))
  convert sum_mem (t := univ) fun (q : κ × κ') _ => AddSubgroup.subset_closure (Set.mul_mem_mul (t := {ξ : Op Ω | k ξ.graph})
    (Set.mem_range_self (f := fun q : κ × κ' => y q.1 * z q.2) q) (t q.1 q.2))
  simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum, w, (commute (o _) (On.compl (Y.on v) d)).left_comm, (commute (o _) (m () ()).2).left_comm, s]
  rw [← (commute (X.on u) (m () ()).2).left_comm, fix, (commute (X.on u) (On.compl (Y.on v) d)).left_comm]

end SteinbergForms.Twigs
