import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.RelationSections

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_apply)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ m n : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Fintype m] [Fintype n] {S : Variety Ω G P}
  {F : S.Ground} {U V : Set Site} {X X' : Ω.Sub n} {Q : Ω.Sub Unit} {g : Ω.Map n m} {A : Complex Ω G P ι n} {Y : Complex Ω G P ι Unit} {f : ℕ → Ω.Map n Unit} {a : ℕ}
set_option linter.unusedSectionVars false

variable (κ) in
def rows (X : Ω.Sub n) : Ω.Sub (κ × n) := inter fun k => X.comap (.pull (k, ·))

variable (κ) in
def rowMap (g : Ω.Map n m) : Ω.Map (κ × n) (κ × m) := ⟨fun x p => g (x ⟨p.1, ·⟩) p.2, inter fun k => g.graph.comap (.pull (Sum.map (k, ·) (k, ·))), fun x y => by
  have e (k) : (Sum.elim x y <| Sum.map (k, ·) (k, ·) ·) = Sum.elim (x ⟨k, ·⟩) (y ⟨k, ·⟩) := funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
  change Sum.elim x y ∈ _ ↔ _; simp [e, Lin.Map.mem_graph, funext_iff]⟩

@[simp] theorem mem_rows {x} : x ∈ rows κ X ↔ ∀ k, (x ⟨k, ·⟩) ∈ X := by simp [rows]
@[simp] theorem rowMap_apply (x p) : rowMap κ g x p = g (x ⟨p.1, ·⟩) p.2 := rfl
theorem rows_mono (l : X ≤ X') : rows κ X ≤ rows κ X' := fun _ m => mem_rows.2 fun k => l (mem_rows.1 m k)
theorem rows_inf : rows κ (X ⊓ X') = rows κ X ⊓ rows κ X' := by ext; simp [forall_and]
theorem rows_pow : rows κ (Q.pow n) = Q.pow _ := by ext; simp
theorem rows_preimage {X} : rows κ (g.preimage X) = (rowMap κ g).preimage (rows κ X) := by ext; simp

theorem rows_sup : rows κ (X ⊔ X') = rows κ X ⊔ rows κ X' := by
  ext x; simp only [mem_sup_iff, mem_rows]
  exact ⟨fun h => by choose y a b using h; exact ⟨y.uncurry, a, b⟩, fun ⟨y, a, b⟩ k => ⟨_, a k, b k⟩⟩

theorem rows_image : rows κ (g.image X) = (rowMap κ g).image (rows κ X) := by
  ext x; simp only [mem_image, mem_rows]
  exact ⟨fun h => by choose y a b using h; exact ⟨y.uncurry, a, funext fun p => congrFun (b p.1) p.2⟩, fun ⟨y, a, b⟩ k => ⟨_, a k, b ▸ rfl⟩⟩

theorem excess_rows₂ : exc (rows κ X) (rows κ X') = Fintype.card κ * exc X X' := by
  have e (X : Ω.Sub n) : rows κ X = Lin.Sub.pi fun _ => X := by ext; simp
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← rows_inf, e, e, rk_pi, rk_pi]; simp [mul_sub]

theorem rows_mem {C : Class Ω} (h : C X) : C (rows κ X) := C.inter fun _ => C.comap h
theorem rowMap_mem {C : Class Ω} (h : C g.graph) : C (rowMap κ g).graph := by
  convert C.inter fun k : κ => C.comap (f := .pull (Sum.map (k, ·) (k, ·))) h
  ext w; obtain ⟨x, y, rfl⟩ := exists_elim w
  have e (k) : (Sum.elim x y <| Sum.map (k, ·) (k, ·) ·) = Sum.elim (x ⟨k, ·⟩) (y ⟨k, ·⟩) := funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
  simp [e, Lin.Map.mem_graph, funext_iff]

variable (κ) in
def copies (A : Complex Ω G P ι n) : Complex Ω G P ι (κ × n) := ⟨A.toStop, (rows κ <| A.source ·), (rows κ <| A.rel ·), (rowMap κ <| A.d ·)⟩

theorem copies_top : (copies κ A).top a = rows κ (A.top a) := by simp only [Complex.top, rows_inf, rows_pow]; rfl

theorem copies_along {l} : (copies κ A).along l = copies κ (A.along l) := by
  induction l generalizing A with
  | nil => rfl
  | cons T l i =>
    refine .trans (congrArg (Complex.along · l) (Complex.ext (x := (copies κ A).hang T) (y := copies κ (A.hang T)) rfl rfl (funext fun _ => copies_top) (funext fun a => ?_) rfl)) (i (A := A.hang T))
    simp only [copies, Complex.hang, Complex.term, Term.null, Term.top, rows_sup, rows_inf, rows_pow]

theorem homology_copies : (copies κ A).homology a = Fintype.card κ * A.homology a := by
  rw [Complex.homology, Complex.homology, ← excess_rows₂]
  cases a <;> simp only [Complex.cycles, Complex.bounds, copies_top, rows_sup, rows_image, rows_inf, rows_preimage] <;> rfl

theorem valid_copies (h : A.Valid F U) : (copies κ A).Valid F U :=
  ⟨fun a => have t := h.term a; ⟨t.mem, t.fits, ⟨rows_mem t.const.1, rows_mem t.const.2⟩, t.sites, rows_mem t.on_source, rows_mem t.on_rel,
    (rows_mono t.rel_le).trans (copies_top (a := a)).ge⟩, (rowMap_mem <| h.const ·), (rowMap_mem <| h.on_d ·), fun a => rows_image.ge.trans (rows_mono (h.source a)),
    fun a => rows_image.ge.trans (rows_mono (h.rel a)), fun a => by have := rows_mono (κ := κ) (h.square a); rwa [rows_image, rows_image, ← copies_top] at this⟩

theorem isSumOfHangingFrames_copies : (A.term a).IsSumOfHangingFrames F U → ((copies κ A).term a).IsSumOfHangingFrames F U
  | ⟨T, C, v, h, s, r⟩ => ⟨(T ·.2), (C ·.2), v, (h ·.2), (congrArg (rows κ) s).trans (by ext; simp), (congrArg (rows κ) r).trans (by ext; simp; rfl)⟩

structure Packs (u : Matrix Unit (κ × Unit) (Op Ω)) (Q : Ω.Sub Unit) (F : S.Ground) (U : Set Site) : Prop where
  mem : ∀ i j, F.const (u i j).graph ∧ On Uᶜ (u i j).graph
  inv : ∃ v : Matrix _ Unit _, (∀ i j, On Uᶜ (Op.graph (v i j))) ∧ (∀ x, mat v x ∈ Q.pow _ ∧ mat u (mat v x) = x) ∧ ∀ y ∈ Q.pow _, mat v (mat u y) = y

theorem exists_packs (c : F.const Q) (w : U.Countable) (o : On Uᶜ Q) (r : Fintype.card κ * rk Q = 1) : ∃ u, Packs (κ := κ) u Q F U := by
  replace r : rk (Q.pow (κ × Unit)) = 1 := by simpa
  obtain ⟨v, e, h⟩ := Twigs.exists_mat_range (b := Unit) F.rich w (Class.pow _ c) (Class.pow _ o) (r.trans_le (by simp))
  obtain ⟨u, k, -, -, i⟩ := (Split.roomy_zone F.rich (Split.not_countable_compl w)).exists_section (f := mat v) (Twigs.hasMap_mat h) (Class.top _) (Class.bot _)
  obtain ⟨u, rfl, m⟩ := Twigs.exists_mat k
  have into (x) : mat v x ∈ Q.pow _ := e ▸ apply_mem le_rfl trivial
  replace i (y) (m : y ∈ Q.pow (κ × Unit)) := (sub_eq_zero.1 (Lin.Sub.mem_bot.1 (i y (inr (e.ge m))))).symm
  have z : (mat v).ker = ⊥ := by have := (mat v).rk_exact ⊤; rw [← Lin.Map.range, e, r] at this; simpa using this
  exact ⟨u, m, v, (h · · |>.2), fun x => ⟨into x, sub_eq_zero.1 (Lin.Sub.mem_bot.1 (z.le (mem_ker.2 (by rw [map_sub, i _ (into x), sub_self]))))⟩, i⟩

theorem mat_mem {u : Matrix m n (Op Ω)} (o : ∀ i j, On Uᶜ (u i j).graph) (q : On U Q) {x} (h : ∀ j, (fun _ => x j) ∈ Q) (i) : (fun _ => mat u x i) ∈ Q := by
  simpa only [mat_apply, Finset.sum_fn] using sum_mem (t := .univ) fun j _ => Twigs.apply_mem (On.indep_compl q (o i j)) (h j)

theorem mat_comm {u : Matrix m n (Op Ω)} (o : ∀ i j, On Uᶜ (u i j).graph) {d : Ω.Map Unit Unit} (q : On U d.graph) (x : n → Ω.M) :
    mat u (fun j => d (fun _ => x j) ()) = fun i => d (fun _ => mat u x i) () := by
  classical
  simpa only [toOp_apply] using mat_commute (z := toOp d) (fun i j => (Twigs.commute (by simpa) (o i j)).symm) x

theorem mem_cycles (s : A.toStop = Y.toStop) {y x} : Sum.elim y x ∈ (Y.cone A f).cycles (a + 2) ↔
    (y ∈ Y.top (a + 2) ∧ x ∈ A.top (a + 1)) ∧ Y.d (a + 1) y + f (a + 1) x ∈ Y.rel (a + 1) ∧ A.d a x ∈ A.rel a := by
  rw [Complex.mem_cone_cycles s, Complex.cycles, Lin.Sub.mem_inf, mem_preimage]; tauto

theorem mem_bounds (s : A.toStop = Y.toStop) {y x} : Sum.elim y x ∈ (Y.cone A f).bounds (a + 1) ↔
    ∃ u ∈ Y.top (a + 2), ∃ z ∈ A.top (a + 1), y - (Y.d (a + 1) u + f (a + 1) z) ∈ Y.rel (a + 1) ∧ x + A.d a z ∈ A.rel a := by
  rw [Complex.mem_cone_bounds s]; simp only [Complex.bounds, mem_sup_image, sub_add_eq_sub_sub_swap]
  exact ⟨fun ⟨z, a, ⟨u, b, c⟩, d⟩ => ⟨u, b, z, a, c, d⟩, fun ⟨u, b, z, a, c, d⟩ => ⟨z, a, ⟨u, b, c⟩, d⟩⟩

namespace Packs
variable {u : Matrix Unit (κ × Unit) (Op Ω)} (p : Packs u Q F U) (y : Y.Valid F U)
include p y

theorem isMap (h : Y.IsMap A f F V) (o : On V (mat u).graph) : Y.IsMap (copies κ A) (fun a => (mat u).comp (rowMap κ (f a))) F V := by
  have on (i j) := (p.mem i j).2
  have into {X Z a} (z : On U Z) (l : (f a).image X ≤ Z) : ((mat u).comp (rowMap κ (f a))).image (rows κ X) ≤ Z :=
    image_le_iff.2 fun x m => mem_preimage.2 (mat_mem on z (x := rowMap κ (f a) x) (fun j => apply_mem l (mem_rows.1 m j.1)) ())
  refine ⟨h.stop, fun a => (Twigs.hasMap_mat (p.mem · · |>.1)).comp (rowMap_mem (h.const a)),
    fun a => Class.HasMap.comp (On.inter o (On.mono (Twigs.hasMap_mat on) (Set.compl_subset_compl.2 (y.term 0).sites))) (rowMap_mem (h.on_f a)),
    fun a => into (On.mono (y.term a).on_source Set.sdiff_subset) (h.source a), fun a => into (y.term a).on_rel (h.rel a), fun a x m => ?_⟩
  rw [copies_top, mem_rows] at m
  convert mat_mem on (y.term a).on_rel (x := (fun j => Y.d a (fun _ => rowMap κ (f (a + 1)) x j) ()) - rowMap κ (f a) (rowMap κ (A.d a) x)) (fun j => h.comm a _ (m j.1)) ()
  · rfl
  rw [map_sub, mat_comm on (On.mono (y.on_d a) Set.sdiff_subset)]; rfl

theorem homology_le (s : A.toStop = Y.toStop) (r : ∀ x ∈ A.top (a + 1), f (a + 1) x ∈ Q) :
    (Y.cone (copies κ A) fun a => (mat u).comp (rowMap κ (f a))).homology (a + 2) ≤
      Fintype.card κ * exc ((Y.cone A f).cycles (a + 2) ⊓ Q.prod ⊤) ((Y.cone A f).bounds (a + 2)) := by
  obtain ⟨v, o, left, right⟩ := p.inv
  have on (i j) := (p.mem i j).2; have d (a) := On.mono (y.on_d a) Set.sdiff_subset
  let φ : Ω.Map (κ × (Unit ⊕ n)) (Unit ⊕ κ × n) := ((mat u).comp (.ofMat (.pull (Prod.map id .inl)))).pair (.ofMat (.pull (Prod.map id .inr)))
  have e (x : κ → Unit → Ω.M) (z : κ → n → Ω.M) : φ (fun p => Sum.elim (x p.1) (z p.1) p.2) = Sum.elim (mat u x.uncurry) z.uncurry := by
    ext (_ | _) <;> simp [φ, Function.uncurry]
  rw [← excess_rows₂]; refine le_trans (excess_mono₃ (fun w m => ?_) (image_le_iff.2 fun w m => mem_preimage.2 ?_)) (φ.excess_image_le₄ ..)
  · obtain ⟨x, z, rfl⟩ := exists_elim w
    obtain ⟨⟨t, t'⟩, c, c'⟩ := (mem_cycles (A := copies κ A) s).1 m; rw [copies_top, mem_rows] at t'
    refine mem_image.2 ⟨_, mem_rows.2 fun k => ⟨(mem_cycles s).2 ⟨⟨mat_mem o (y.term _).on_top (x := x) (fun _ => t) (k, ()), t' k⟩, ?_, mem_rows.1 c' k⟩,
      by simpa using mem_pow.1 (left x).1 (k, ())⟩, (e (mat v x).curry z.curry).trans (by rw [Function.uncurry_curry, (left x).2]; rfl)⟩
    have := mat_mem o (y.term _).on_rel (x := Y.d (a + 1) x + mat u (rowMap κ (f (a + 1)) z)) (fun _ => c) (k, ())
    rwa [map_add, right _ (mem_pow.2 fun j => r _ (t' j.1)), show mat v (Y.d _ x) = _ from mat_comm o (d (a + 1)) x] at this
  obtain ⟨x, z, rfl⟩ : ∃ (x : κ → Unit → Ω.M) (z : κ → n → Ω.M), (fun p => Sum.elim (x p.1) (z p.1) p.2) = w :=
    ⟨fun k i => w (k, .inl i), fun k i => w (k, .inr i), by ext ⟨_, _ | _⟩ <;> rfl⟩
  choose x' t z' t' b b' using fun k => (mem_bounds s).1 (mem_rows.1 m k)
  rw [e]; refine (mem_bounds (A := copies κ A) s).2 ⟨mat u x'.uncurry, mat_mem on (y.term _).on_top (x := x'.uncurry) (t ·.1) (), z'.uncurry,
    copies_top.ge (mem_rows.2 t'), ?_, mem_rows.2 b'⟩
  have := mat_mem on (y.term (a + 2)).on_rel (x := x.uncurry - ((fun j => Y.d (a + 2) (fun _ => x'.uncurry j) ()) + rowMap κ (f (a + 2)) z'.uncurry)) (b ·.1) ()
  rwa [map_sub, map_add, mat_comm on (d _)] at this

end Packs
end SteinbergForms.Cycle.Small
