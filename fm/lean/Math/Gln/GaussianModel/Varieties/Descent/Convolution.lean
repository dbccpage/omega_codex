import Gln.GaussianModel.Varieties.Descent.DegreeInterval
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Function
open GaussianFoundations (Site)
open Fintype (card)
variable {N N' σ ι ν ω κ : Type} [OpField N] [OpField N']

theorem distributive_of {L : Type} [Lattice L] [BoundedOrder L] {V : ι → L} (P : ι → L → Prop) (top : ∀ t, P t ⊤) (bot : ∀ t, P t ⊥)
    (step : ∀ s t X, s ≠ t → P s X → P t X → P s (X ⊓ V t)) (sup : ∀ t X Y, P t X → P t Y → P t (X ⊓ Y) → P t (X ⊔ Y) ∧ (X ⊔ Y) ⊓ V t ≤ X ⊓ V t ⊔ Y ⊓ V t) :
    ∀ S T : Finset ι, Disjoint S T → S.inf V ⊓ T.sup V ≤ T.sup (S.inf V ⊓ V ·) := by
  classical
  have key (T : Finset ι) : ∀ X s, s ∉ T → (∀ t ∈ insert s T, P t X) → P s (T.sup (X ⊓ V ·)) ∧ T.sup (X ⊓ V ·) ⊓ V s = T.sup (X ⊓ V s ⊓ V ·) := by
    induction T using Finset.induction with
    | empty => simp [bot]
    | insert t T n ih =>
      intro X s m h
      simp only [Finset.mem_insert, not_or, forall_eq_or_imp] at m h ih
      have a := step s t X m.1 h.1 h.2.1
      have b := ih X s m.2 ⟨h.1, h.2.2⟩
      obtain ⟨p, l⟩ := sup s _ _ a b.1 <| by
        rw [inf_right_comm, inf_of_le_right (Finset.sup_le (s := T) (f := (X ⊓ V ·)) fun _ _ => inf_le_left), (ih X t n h.2).2]
        exact (ih _ s m.2 ⟨a, fun r m => step r t X (ne_of_mem_of_not_mem m n) (h.2.2 r m) h.2.1⟩).1
      refine ⟨by simpa, le_antisymm (by simpa only [Finset.sup_insert, b.2, inf_right_comm X (V t)] using l) (Finset.sup_le fun r m => ?_)⟩
      exact inf_right_comm X .. ▸ inf_le_inf_right _ (Finset.le_sup (f := (X ⊓ V ·)) m)
  have reg (S : Finset ι) : ∀ t ∉ S, P t (S.inf V) := by
    induction S using Finset.induction with
    | empty => simp [top]
    | insert s S n ih => exact fun t m => by rw [Finset.inf_insert, inf_comm]; exact step _ _ _ (by grind) (ih t (by grind)) (ih s n)
  intro S T d
  induction S using Finset.induction with
  | empty => simp only [Finset.inf_empty, top_inf_eq, le_rfl]
  | insert s S n ih =>
    rw [Finset.disjoint_insert_left] at d
    rw [Finset.inf_insert, inf_comm (V s), ← (key T _ s d.1 fun t m => reg S t (by grind [Finset.disjoint_left])).2, inf_right_comm]
    exact inf_le_inf_right _ (ih d.2)

structure HomOn (B : Subring N) (α : N →+ N') : Prop where
  one : α 1 = 1
  mul {x y} : x ∈ B → y ∈ B → α (x * y) = α x * α y

theorem HomOn.commute {B} {α : N →+ N'} (h : HomOn B α) {x y} (a : x ∈ B) (b : y ∈ B) (c : Commute x y) : Commute (α x) (α y) := by
  rw [commute_iff_eq, ← h.2 a b, c.eq, h.2 b a]

theorem HomOn.mono {A B} {α : N →+ N'} (h : HomOn B α) (l : A ≤ B) : HomOn A α := ⟨h.1, fun a b => h.2 (l a) (l b)⟩

theorem HomOn.mem {s : Set N} {α : N →+ N'} (h : HomOn (.closure s) α) {K : Subring N'} (k : ∀ x ∈ s, α x ∈ K) {x} (m : x ∈ Subring.closure s) : α x ∈ K :=
  Subring.closure_induction k (by simp) (h.1 ▸ one_mem _) (fun _ _ _ _ a b => α.map_add .. ▸ add_mem a b) (by simp) (fun _ _ x y a b => h.2 x y ▸ mul_mem a b) m

theorem Var.ops_map (v : Var σ N) (α : N → N') : (v.map α).ops = α '' v.ops := by simp only [ops, Set.image_union, ← Set.range_comp]; rfl

theorem HomOn.hasDeg {B} {α : N →+ N'} (h : HomOn B α) {v : Var σ N} {d o} (l : v.ops ⊆ B) (m : o ∈ B) (k : v.HasDeg d o) : (v.map α).HasDeg d (α o) :=
  ⟨fun a => (h.2 (l (.inr ⟨a, rfl⟩)) m).symm.trans (k.1 a ▸ h.2 m (l (.inr ⟨_, rfl⟩))), fun j => h.commute (l (.inl ⟨j, rfl⟩)) m (k.2 j)⟩

theorem HomOn.valid {B} {α : N →+ N'} (k : HomOn B α) {v : Var σ N} (w : v.Valid) (l : v.ops ⊆ B) : (v.map α).Valid :=
  ⟨fun a b => (k.2 (l (.inr ⟨a, rfl⟩)) (l (.inr ⟨b, rfl⟩))).symm.trans (by simp [w.1, apply_ite α]), fun j => k.hasDeg l (l (.inl ⟨j, rfl⟩)) (w.2 j)⟩

variable [Fintype σ] [Fintype κ]

structure Link (C : ℕ) (p q : Var σ N) (A : Subring N) (f g : κ → N) : Prop where
  valid : p.Valid ∧ q.Valid
  mem : p.ops ⊆ A ∧ q.ops ⊆ A
  out : ∃ (n : ℕ) (s : Fin n → σ × σ) (c d : ℕ), (∀ a b, ∃ j, p.x (s j).1 = p.x a ∧ q.x (s j).2 = q.x b) ∧ n * c + d + room σ (Fin n) + card σ ≤ C ∧
    Splitting (fun e => {o ∈ A | p.HasDeg e o ∧ q.HasDeg e o}) (fun j => p.x (s j).1 * q.x (s j).2) c d f g

namespace Link
variable {C : ℕ} {p q : Var σ N} {A : Subring N} {f g : κ → N} (h : Link C p q A f g)
include h

theorem left (k) : f k ∈ A := let ⟨_, _, _, _, _, _, s⟩ := h.out; (s.2 k).1
theorem right (k) : g k ∈ A := let ⟨_, _, _, _, _, _, s⟩ := h.out; (s.4.choose_spec.1 k).1

theorem keeps {o} (c : ∀ a ∈ A, Commute o a) : o ∈ keeping (kernel g) := fun x m => mem_kernel.2 fun k => by rw [(c _ (h.right k)).right_comm, mem_kernel.1 m, zero_mul]

theorem ops_keep : p.ops ⊆ keeping (kernel g) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, m, _⟩ := h.out
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) x z <;> refine mem_kernel.2 fun k => ?_
  exacts [by rw [((m k).2.1.2 j).right_comm, mem_kernel.1 z, zero_mul], by rw [mul_assoc, (m k).2.1.1, ← mul_assoc, mem_kernel.1 z, zero_mul]]

theorem symm (c : ∀ i j, Commute (p.x i) (q.x j)) : Link C q p A f g := let ⟨n, s, a, d, onto, l, sp⟩ := h.out
  ⟨h.1.symm, h.2.symm, n, (s · |>.swap), a, d, fun a b => (onto b a).imp fun _ => .symm, l, by
    simpa only [(c _ _).eq] using! sp.map (.id N) (ops' := fun e => {o ∈ A | q.HasDeg e o ∧ p.HasDeg e o}) fun _ _ m => ⟨m.1, m.2.symm⟩⟩

theorem map {α : N →+ N'} (k : HomOn A α) : Link C (p.map α) (q.map α) (.closure (α '' A)) (α <| f ·) (α <| g ·) := by
  have mem {v : Var σ N} (l : v.ops ⊆ A) := (v.ops_map α).subset.trans ((Set.image_mono l).trans Subring.subset_closure)
  have ops {e o} (m : o ∈ {o ∈ A | p.HasDeg e o ∧ q.HasDeg e o}) := And.intro (Subring.subset_closure (Set.mem_image_of_mem α m.1))
    (m.2.imp (k.hasDeg h.2.1 m.1) (k.hasDeg h.2.2 m.1))
  obtain ⟨n, s, c, d, onto, l, ax, mf, zero, e, mg, out⟩ := h.out
  have z j : α (p.x (s j).1 * q.x (s j).2) = (p.map α).x (s j).1 * (q.map α).x (s j).2 := k.2 (h.2.1 (.inl ⟨_, rfl⟩)) (h.2.2 (.inl ⟨_, rfl⟩))
  refine ⟨⟨k.valid h.1.1 h.2.1, k.valid h.1.2 h.2.2⟩, h.2.imp mem mem, n, s, c, d, fun a b => (onto a b).imp fun _ => .imp (congrArg α) (congrArg α), l, fun j => z j ▸ ops (ax j),
    (ops <| mf ·), fun i j => by rw [← k.2 (mf i).1 (mg j).1, zero, map_zero], e, (ops <| mg ·), fun j => ?_⟩
  obtain ⟨a, b, m, e⟩ := out j
  refine ⟨_, _, fun i => (m i).imp ops ops, .trans (by simp [k.2 (mg _).1 (m _).1.1, k.2 (m _).2.1 (mf _).1]) ((congrArg α e).trans ?_)⟩
  exact z j ▸ MonoidHom.map_pow (M := A) ⟨⟨(α ·), k.1⟩, fun x y => k.2 x.2 y.2⟩ ⟨_, (ax j).1⟩ c
end Link

variable [LinearOrder σ] [DecidableEq ι] [DecidableEq ν] [DecidableEq ω] {v : ι → Var σ N} {p q : ν → Var σ N} {X Y : Submodule N N} {T : Set Site} {lo hi : ι → ℤ} {lo' hi' : ν → ℤ}

omit [Fintype σ] [LinearOrder σ] [DecidableEq ι] [DecidableEq ν] in
theorem degs_sum (a b) : degs (Sum.elim v q) (Sum.elim a b) = degs v a ⊓ degs q b := iInf_sum

theorem regular_sum : Regular (Sum.elim v q) X (Sum.elim lo lo') (Sum.elim hi hi') ↔
    (∀ b ∈ Set.Icc lo' hi', Regular v (X ⊓ degs q b) lo hi) ∧ ∀ a ∈ Set.Icc lo hi, Regular q (X ⊓ degs v a) lo' hi' := by
  have l (a : ι → ℤ) (b : ν → ℤ) (k : ℤ) i : Sum.elim a b + k • Pi.single (.inl i) 1 = Sum.elim (a + k • Pi.single i 1) b := by ext (j | j) <;> simp [Pi.single_apply]
  have r (a : ι → ℤ) (b : ν → ℤ) (k : ℤ) i : Sum.elim a b + k • Pi.single (.inr i) 1 = Sum.elim a (b + k • Pi.single i 1) := by ext (j | j) <;> simp [Pi.single_apply]
  have all (P : (ι ⊕ ν → ℤ) → Prop) : (∀ g, P g) ↔ ∀ a b, P (Sum.elim a b) := ⟨fun h _ _ => h _, fun h g => Sum.elim_comp_inl_inr g ▸ h ..⟩
  simp only [Regular, ExactAt, Sum.forall, all, l, r, degs_sum, Sum.elim_le_elim_iff, Sum.elim_inl, Sum.elim_inr, inf_assoc, inf_comm (degs q _) (degs v _)]
  exact and_congr ⟨fun h b m i a x y => h i a b ⟨x, m.1⟩ ⟨y, m.2⟩, fun h i a b x y => h b ⟨x.2, y.2⟩ i a x.1 y.1⟩
    ⟨fun h a m i b x y => h i a b ⟨m.1, x⟩ ⟨m.2, y⟩, fun h i a b x y => h a ⟨x.1, y.1⟩ i b x.2 y.2⟩

variable (T v X) in
structure IsModule : Prop where
  vars : IsVars v
  finite : Module.Finite N X
  lies : Lies T X
  ops (i) : ∀ o ∈ (v i).ops, Lies T o ∧ o ∈ keeping X

theorem _root_.GaussianFoundations.Laurent.Lies.of₂ {α β γ : Type} [MulAction Sym α] [MulAction Sym β] [MulAction Sym γ] {x : α} {y : β} {z : γ} (a : Lies T x) (b : Lies T y)
    (h : ∀ g : Sym, g • x = x → g • y = y → g • z = z) : Lies T z := (lies_prod.2 ⟨a, b⟩).of fun g e => h g congr($e.1) congr($e.2)

theorem lies_inf (a : Lies T X) (b : Lies T Y) : Lies T (X ⊓ Y) := a.of₂ b (by simp +contextual)
theorem lies_sup (a : Lies T X) (b : Lies T Y) : Lies T (X ⊔ Y) := a.of₂ b (by simp +contextual)
theorem lies_pre {f : N} (a : Lies T X) (b : Lies T f) : Lies T (pre X f) := a.of₂ b (by simp +contextual)
theorem lies_span {f : N} (b : Lies T f) : Lies T (N ∙ f) := b.of (by simp +contextual)
theorem lies_top : Lies T (⊤ : Submodule N N) := Lies.of (lying N T).one_mem (by simp)
theorem lies_bot : Lies T (⊥ : Submodule N N) := Lies.of (lying N T).one_mem (by simp)

omit [Fintype κ] in
theorem lies_iInf [Countable κ] {V : κ → Submodule N N} (h : ∀ i, Lies T (V i)) : Lies T (⨅ i, V i) := (lies_pi.2 h).of fun _ e => copy_iInf.trans (congrArg iInf e)

variable [Fintype ι] [Fintype ν] [Fintype ω]

namespace IsModule
variable (h : IsModule v X T)
include h

theorem lies_deg (a) : Lies T (X ⊓ degs v a) := lies_inf h.lies (lies_iInf fun i => lies_span (h.ops i _ (.inr ⟨_, rfl⟩)).1)

theorem regular (e : ∀ i a, lo i ≤ a → a + card σ ≤ hi i → (v i).Exact X a) : Regular v X lo hi := fun i _ a b =>
  h.vars.exactAt (e i _ (a i) (by simpa using b i)) (fun j _ => (h.ops j _ (.inr ⟨_, rfl⟩)).2) le_rfl fun _ m _ => m

theorem inf [Module.Finite N Y] (r : Regular v X lo hi) (l : Lies Tᶜ Y) : Regular v (X ⊓ Y) lo hi := fun i g a b => by
  have := h.finite
  obtain ⟨o, p, d⟩ := exists_projects_apart (l.apart (lies_prod.2 ⟨lies_pi.2 h.lies_deg, lies_pi.2 fun j => (h.ops i _ (.inl ⟨j, rfl⟩)).1⟩) disjoint_compl_left)
  rw [apart_prod] at d
  exact (r i g a b).retract (act o) (fun j => commute_act (d.2.symm.apply j).symm.commute)
    (fun _ x m => have := keeps_apart (d.1.symm.apply _) x m; ⟨⟨this.1, Y.smul_mem x p.mem⟩, this.2⟩) fun _ _ m => ⟨⟨m.1.1, m.2⟩, p.mul m.1.2⟩

theorem prod (k : IsModule q Y Tᶜ) : IsVars (Sum.elim v q) ∧ ∀ {lo hi lo' hi'}, Regular v X lo hi → Regular q Y lo' hi' →
    Regular (Sum.elim v q) (X ⊓ Y) (Sum.elim lo lo') (Sum.elim hi hi') := by
  have := h.finite; have := k.finite
  refine ⟨⟨Sum.rec h.1.1 k.1.1, ?_⟩, fun a b => regular_sum.2 ⟨fun g _ => inf_assoc X .. ▸ h.inf a (k.lies_deg g), fun g _ => ?_⟩⟩
  · rintro (i | i) (j | j) n o m
    exacts [h.1.2 (by simpa using n) o m, Var.hasDeg_zero.2 fun _ l => commute_lies (h.ops i _ l).1 (k.ops j o m).1 disjoint_compl_right,
      Var.hasDeg_zero.2 fun _ l => commute_lies (k.ops i _ l).1 (h.ops j o m).1 disjoint_compl_left, k.1.2 (by simpa using n) o m]
  · rw [inf_comm X, inf_assoc]; exact k.inf b ((compl_compl T).symm ▸ h.lies_deg g)
end IsModule

variable (T) in
structure Joined (C : ℕ) (v : ι → Var σ N) (e : ν → ι) (q : ν → Var σ N) (A : ν → Subring N) (f g : ν → κ → N) (X Y : Submodule N N) : Prop where
  left : IsModule v X T
  right : IsModule q Y Tᶜ
  link (k) : Link C (v (e k)) (q k) (A k) (f k) (g k)
  commute : Pairwise fun k l => ∀ a ∈ A k, ∀ b ∈ A l, Commute a b
  other (i k) : i ≠ e k → ∀ a ∈ (v i).ops, ∀ b ∈ A k, Commute a b
  keeps (k) : A k ≤ keeping X ∧ A k ≤ keeping Y

namespace Joined
variable {C : ℕ} {e : ν → ι} {A : ν → Subring N} {f g : ν → κ → N} (h : Joined T C v e q A f g X Y)
include h

theorem isKernel (k) : IsKernel (Sum.elim v q) (.inl (e k)) (.inr k) C (A k) (.range (f k)) (kernel (g k)) := by
  obtain ⟨n, s, c, d, onto, l, sp⟩ := (h.link k).out
  refine ⟨Fin n, κ, inferInstance, _, _, s, c, d, f k, g k, onto, by simpa, rfl, by simp, sp.map (.id N) fun _ o m => ⟨m.1, ?_⟩⟩
  rintro (i | i)
  · obtain rfl | n := eq_or_ne i (e k)
    exacts [by simpa using m.2.1, by simpa [n] using Var.hasDeg_zero.2 fun a l => h.other i k n a l o m.1]
  · obtain rfl | n := eq_or_ne i k
    exacts [by simpa using m.2.2, by simpa [n] using Var.hasDeg_zero.2 fun a l => h.commute n a ((h.link i).2.2 l) o m.1]

theorem ring_keeps : Subring.closure ((⋃ i, (v i).ops) ∪ ⋃ k, A k) ≤ keeping (X ⊓ Y) := have := h.2.finite; Subring.closure_le.2 (Set.union_subset (Set.iUnion_subset fun i o m =>
  keeping_inf (h.1.ops i o m).2 (keeps_apart (h.2.lies.apart (h.1.ops i o m).1 disjoint_compl_left))) (Set.iUnion_subset fun k _ m => keeping_inf ((h.keeps k).1 m) ((h.keeps k).2 m)))

variable (a : Regular v X lo hi) (b : Regular q Y lo' hi')
include a b

theorem regular (two : card ν ≤ 2) {d : ι → ℤ} (pos : 0 ≤ d) (room : ∀ k, C ≤ d (e k)) : letI Z := X ⊓ Y ⊓ ⨅ k, kernel (g k)
    (∀ y ∈ Set.Icc (lo' · + 2 * C) (hi' · - 2 * C), Regular v (Z ⊓ degs q y) (lo + 2 • d) (hi - 2 • d)) ∧
    ∀ x ∈ Set.Icc (lo + 2 • d) (hi - 2 • d), Regular q (Z ⊓ degs v x) (lo' · + 2 * C) (hi' · - 2 * C) ∧ ∀ y ∈ Set.Icc (lo' · + 2 * C) (hi' · - 2 * C),
      Pure (.closure ((⋃ i, (v i).ops) ∪ ⋃ k, A k)) (X ⊓ Y) ((⨅ k, kernel (g k)) ⊓ (degs v x ⊓ degs q y)) := by
  have := h.1.finite; have := h.2.finite
  obtain ⟨vars, r⟩ := h.1.prod h.2
  have le k : A k ≤ .closure ((⋃ i, (v i).ops) ∪ ⋃ k, A k) := fun _ m => Subring.subset_closure (.inr (Set.mem_iUnion_of_mem k m))
  obtain ⟨r, pure⟩ := (r a b).kernels vars (d := Sum.elim d fun _ => C) h.ring_keeps
    (Sum.rec (fun i _ m => Subring.subset_closure (.inl (Set.mem_iUnion_of_mem i m))) fun k => (h.link k).2.2.trans (le k)) h.isKernel le
    (fun k l n o m => (h.link l).keeps (h.commute n o m)) (fun k i j => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e, _, _, _, _, _, m, _⟩ := h.isKernel k
      exact e ▸ fun x z => mem_kernel.2 fun r => by rw [(((m r).2 i).2 j).right_comm, mem_kernel.1 z, zero_mul])
    (Sum.rec pos fun _ => by simp) (fun k => ⟨by simp, room k, le_rfl⟩) .univ
  have l : (Finset.univ : Finset ν).card • Sum.elim d (fun _ : ν => (C : ℤ)) ≤ 2 • Sum.elim d fun _ => C := nsmul_le_nsmul_left (Sum.rec pos fun _ => by simp) two
  have x := (add_le_add (le_refl (Sum.elim lo lo')) l).trans_eq (c := Sum.elim (lo + 2 • d) (lo' · + 2 * C)) (by ext (_ | _) <;> simp)
  have y := (sub_le_sub_left l (Sum.elim hi hi')).trans_eq' (c := Sum.elim (hi - 2 • d) (hi' · - 2 * C)) (by ext (_ | _) <;> simp)
  rw [Finset.inf_univ_eq_iInf] at r pure
  exact (regular_sum.1 (r.mono x y)).imp_right fun r a m => ⟨r a m, fun b k => degs_sum (v := v) a b ▸
    pure _ ⟨x.trans (Sum.elim_le_elim_iff.2 ⟨m.1, k.1⟩), (Sum.elim_le_elim_iff.2 ⟨m.2, k.2⟩).trans y⟩⟩

theorem le_img (k) {x y} (mx : x ∈ Set.Icc (lo · + C) (hi · - C)) (my : y ∈ Set.Icc (lo' · + C) (hi' · - C)) :
    X ⊓ Y ⊓ kernel (g k) ⊓ (degs v x ⊓ degs q y) ≤ ⨆ r, img (X ⊓ Y) (f k r) := by
  have := h.1.finite; have := h.2.finite
  obtain ⟨vars, r⟩ := h.1.prod h.2
  obtain ⟨_, -, l⟩ := ((h.isKernel k).regular (d := fun _ => C) vars (by simp) (Sum.rec
    (fun i j => have m := h.1.ops i _ (.inl ⟨j, rfl⟩); keeping_inf m.2 (keeps_apart (h.2.lies.apart m.1 disjoint_compl_left)))
    fun i j => have m := h.2.ops i _ (.inl ⟨j, rfl⟩); keeping_inf (keeps_apart (h.1.lies.apart m.1 disjoint_compl_right)) m.2)
    (fun _ m => keeping_inf ((h.keeps k).1 m) ((h.keeps k).2 m)) (r a b) (fun _ => by simp) le_rfl le_rfl).2 (Sum.elim x y) ⟨Sum.rec mx.1 my.1, Sum.rec mx.2 my.2⟩
  exact degs_sum (v := v) x y ▸ l.trans (iSup₂_le fun _ _ => iSup_le fun ⟨⟨r, e⟩, _⟩ => le_iSup_of_le r (e ▸ img_mono inf_le_left))
end Joined
end GaussianVarieties.Descent
