import Gln.GaussianModel.SteinbergForms.Descent.Transport.ExactFunctors.CohomologyBounds
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Cx
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] {J ι κ : Type} [Preorder J] [Finite ι] [Finite κ] {A E : Cx Ω J} (δ : Op Ω) (f : A.Hom E) {B Q Q' : Ω.Sub Unit}

def graphOf (m : Mat ι κ) : Ω.Sub (ι ⊕ κ) := inter fun i => δ.graph.comap (.pair ((Mat.pull fun _ => i).comp (m.comp .fst)) (.pull fun _ => .inr i))

@[simp] theorem mem_graphOf {m : Mat ι κ} {x} : x ∈ graphOf δ m ↔ ∀ i, x (.inr i) = δ (m.app (fun a => x (.inl a)) i) := by
  simp only [graphOf, mem_inter, Lin.Sub.mem_comap, Mat.pair_app]; exact forall_congr' fun _ => Op.rel_graph.trans (by simp [eq_comm])

theorem graphOf_mem {P : Class Ω} (h : P δ.graph) (m : Mat ι κ) : P (graphOf δ m) := P.inter fun _ => P.comap h

attribute [irreducible] graphOf

theorem app_op (m : Mat ι κ) (x : ι → Ω.M) (k) : m.app (fun i => δ (x i)) k = δ (m.app x k) := m.app_natural (δ : Ω.M →+ Ω.M) x k

abbrev twist (T : Ω.Sub Unit) : Cx Ω J where
  ι := A.ι ⊕ E.ι
  d := .pair (A.d.comp .fst) (E.d.comp .snd)
  sub n j := ((A.cut T).sub n j).comap .fst ⊓ graphOf δ f.mat
  dd := by simp
  mono n _ _ l := inf_le_inf_right _ (comap_mono _ ((A.cut T).mono n l))
  d_mem h := Lin.Sub.mem_inf.2 ⟨by simpa using (A.cut T).d_mem (Lin.Sub.mem_comap.1 h.1), by simp [(mem_graphOf δ).1 h.2, app_op, f.comm]⟩
  bounded := A.bounded.mono fun _ h _ => le_bot_iff.1 fun x => by simp +contextual [h, funext_iff, ← Pi.zero_def]

@[simps] def untwist (T) : (twist δ f T).Hom (A.cut T) := ⟨.fst, by simp, And.left⟩

theorem elim_mem_twist {T n j x} (h : x ∈ (A.cut T).sub n j) : Sum.elim x (fun i => δ (f.mat.app x i)) ∈ (twist δ f T).sub n j :=
  Lin.Sub.mem_inf.2 ⟨by simpa using h, by simp⟩

theorem isQuasi_untwist (T) : (untwist δ f T).IsQuasi := by
  refine ⟨fun n j x h => Lin.Sub.mem_sup.2 ⟨x, ⟨_, mem_cycles.2 ⟨elim_mem_twist δ f h.1, ?_⟩, by simp⟩, 0, zero_mem _, add_zero _⟩,
    fun n j x ⟨h, y, m, e⟩ => ⟨_, elim_mem_twist δ f m, ?_⟩⟩
  · have z : A.d.app x = 0 := (mem_cycles.1 h).2
    ext (i | i) <;> simp [app_op, f.comm, z]
  · simp at e; ext (i | i) <;> simp [app_op, f.comm, e, (mem_graphOf δ).1 h.1.2]

structure Takes (T Q : Ω.Sub Unit) : Prop where
  mem {n j x} : x ∈ A.sub n j → (fun i => δ (f.mat.app x i)) ∈ E.sub n j
  le {v} : v ∈ T → (fun i => δ (v i)) ∈ Q

variable {δ f}

@[simps] def Takes.hom {T} (t : Takes δ f T Q) : (twist δ f T).Hom (E.cut Q) := ⟨.snd, by simp, fun h => by
  have k := Lin.Sub.mem_comap.1 h.1
  simp only [Mat.pull_app, (mem_graphOf δ).1 h.2] at k ⊢
  exact ⟨t.mem k.1, mem_pow.2 fun i => t.le (mem_pow.1 (app_mem_pow f.mat k.2) i)⟩⟩

variable {T Γ : ℕ →o Ω.Sub Unit}

variable (δ f T) in
abbrev twists : Cx Ω (J × ℕ) where
  ι := A.ι ⊕ E.ι
  d := .pair (A.d.comp .fst) (E.d.comp .snd)
  sub n p := ((A.cut (T p.2)).sub n p.1).comap .fst ⊓ graphOf δ f.mat
  dd := by simp
  mono n _ _ l := inf_le_inf_right _ (comap_mono _ (inf_le_inf (A.mono n l.1) fun _ h => mem_pow.2 fun i => T.mono l.2 (mem_pow.1 h i)))
  d_mem {n p x} h := (twist δ f (T p.2)).d_mem (n := n) (j := p.1) (x := x) h
  bounded := A.bounded.mono fun _ h _ => le_bot_iff.1 fun x => by simp +contextual [h, funext_iff, ← Pi.zero_def]

@[simps] def spanning (t : ∀ j, Takes δ f (T j) Q) : (twists δ f T).Hom ((E.cut Q).comap Prod.fst monotone_fst) :=
  ⟨.snd, by simp, fun {n p x} h => (t p.2).hom.mem (n := n) (j := p.1) (x := x) h⟩

theorem exists_leading (t : ∀ j, Takes δ f (T j) Q) (t' : ∀ j, Takes δ f (Γ j) Q') (le : Q' ≤ Q) (inf : ∀ j, Γ j ⊓ T (j - 1) = Γ (j - 1))
    (sup : ∀ n S j, (A.cut (T (j - 1))).sub n S ⊔ (A.cut (Γ j)).sub n S = (A.cut (T (j - 1))).sub n S ⊔ (A.cut (T j ⊓ B)).sub n S)
    (keep : ∀ v ∈ B, (fun i => δ (v i)) ∈ B) : ∃ g : (spanning t').cone.Hom (layer (spanning t).cone B), g.mat = 1 ∧ (leading g).IsQuasi := by
  let v (x : A.ι → Ω.M) (y : E.ι → Ω.M) := Sum.elim (Sum.elim x fun i => δ (f.mat.app x i)) y
  have add (x y x' y') : v x y + v x' y' = v (x + x') (y + y') := by ext ((i | i) | i) <;> simp [v]
  have mem {T : ℕ →o Ω.Sub Unit} {Q} (t : ∀ j, Takes δ f (T j) Q) {n p z} :
      z ∈ (spanning t).cone.sub n p ↔ ∃ x ∈ (A.cut (T p.2)).sub (n + 1) p.1, ∃ y ∈ (E.cut Q).sub n p.1, v x y = z := by
    rw [mem_prod, Lin.Sub.mem_inf, Lin.Sub.mem_comap, mem_graphOf]
    exact ⟨fun h => ⟨_, h.1.1, _, h.2, by ext ((i | i) | i) <;> simp [v, h.1.2]⟩, fun ⟨_, p, _, q, e⟩ => e ▸ ⟨⟨by simpa [v] using p, by simp [v]⟩, q⟩⟩
  have lands {n p z} (h : z ∈ (spanning t').cone.sub n p) : z ∈ (layer (spanning t).cone B).sub n p := by
    obtain ⟨x, a, y, b, rfl⟩ := (mem t').1 h
    obtain ⟨u, c, w, d, rfl⟩ := Lin.Sub.mem_sup.1 (le_sup_right.trans (sup (n + 1) p.1 p.2).le (x := x) a)
    have k : w ∈ B.pow _ := mem_pow.2 fun i => (mem_pow.1 d.2 i).2
    refine Lin.Sub.mem_sup.2 ⟨v u y, (mem t).2 ⟨u, c, y, ⟨b.1, mem_pow.2 fun i => le (mem_pow.1 b.2 i)⟩, rfl⟩, v w 0,
      ⟨(mem t).2 ⟨w, ⟨d.1, mem_pow.2 fun i => (mem_pow.1 d.2 i).1⟩, 0, zero_mem _, rfl⟩, mem_pow.2 ?_⟩, by rw [add, add_zero]⟩
    rintro ((i | i) | i); exacts [mem_pow.1 k i, keep _ (mem_pow.1 (app_mem_pow f.mat k) i), zero_mem _]
  refine ⟨⟨1, by simp, fun h => by rw [Mat.one_app]; exact lands h⟩, rfl, isQuasi_coneMap _ _ _ _ _ (by simp) (by simp) (fun n p z h => ?_) fun n p z h z' h' e => ?_⟩
  · obtain ⟨z, m, _, ⟨k, b⟩, rfl⟩ := Lin.Sub.mem_sup.1 h
    obtain ⟨x, a, y, q, rfl⟩ := (mem t).1 k
    obtain ⟨u, c, w, d, rfl⟩ := Lin.Sub.mem_sup.1 (le_sup_right.trans (sup (n + 1) p.1 p.2).ge (x := x)
      ⟨a.1, mem_pow.2 fun i => ⟨mem_pow.1 a.2 i, mem_pow.1 b (.inl (.inl i))⟩⟩)
    exact ⟨z + v u y, add_mem m ((mem t).2 ⟨u, c, y, q, rfl⟩), v w 0, (mem t').2 ⟨w, d, 0, zero_mem _, rfl⟩, by simp [add_assoc, add]⟩
  obtain rfl : z = z' := by simpa using e
  obtain ⟨x, a, y, q, rfl⟩ := (mem t').1 h'
  obtain ⟨x', b, _, -, k⟩ := (mem t).1 h
  obtain rfl : x' = x := funext fun i => congrFun k (.inl (.inl i))
  exact ⟨v x' y, (mem t').2 ⟨x', ⟨a.1, mem_pow.2 fun i => (inf p.2).le ⟨mem_pow.1 a.2 i, mem_pow.1 b.2 i⟩⟩, y, q, rfl⟩, by simp⟩

theorem rk_twist_le {T} (t : Takes δ f T Q) (inj : ∀ x : _ → Ω.M, f.mat.app x = 0 → x = 0) (n j) : rk ((twist δ f T).sub n j) = rk ((A.cut T).sub n j) ∧
    rk ((twist δ f T).sub n j) ≤ Nat.card E.ι * rk (T ⊓ δ.ker) + rk (((twist δ f T).sub n j).map t.hom.mat) := by
  have z {x} (h : x ∈ (twist δ f T).sub n j) (e : Mat.fst.app x = 0) : x = 0 := by
    rw [Mat.pull_app] at e; ext (i | i); exacts [congrFun e i, by simp [(mem_graphOf δ).1 h.2, e]]
  refine ⟨(rk_map_eq fun _ => z).symm.trans (congrArg rk (le_antisymm (map_le_iff.2 inf_le_left) fun x h => ⟨_, elim_mem_twist δ f h, by simp⟩)), ?_⟩
  rw [← rk_exact t.hom.mat, ← rk_pow, ← rk_map_eq (f := f.mat.comp .fst) (X := (twist δ f T).sub n j ⊓ .ker t.hom.mat) fun _ h e => z h.1 (inj _ (by simpa using e))]
  refine add_le_add_left (rk_mono (map_le_iff.2 ?_)) _
  rintro x ⟨h, k⟩; refine Lin.Sub.mem_comap.2 (mem_pow.2 fun i => ?_)
  rw [Mat.comp_app]
  exact ⟨mem_pow.1 (app_mem_pow f.mat h.1.2) i, Op.mem_ker.2 (by simpa [(mem_graphOf δ).1 h.2] using congrFun (Lin.Sub.mem_bot.1 k) i)⟩

end SteinbergForms.Descent.Transport
