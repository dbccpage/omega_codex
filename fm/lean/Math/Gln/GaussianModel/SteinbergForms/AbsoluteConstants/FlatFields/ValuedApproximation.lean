import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Basic
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.TightSubspaces
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.OperatorRings
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergForms.Absolute
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree (Bop)

variable {k K K' : Lin} [Tensor k] [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ : Type} [Finite ι] [Finite κ]

def toPartialRankEmbedding {L M : Lin} [Ranked L] [Ranked M] {P : Class L} (y : PSpec P M)
    (r : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A : L.Sub ι}, P A → rk ((y A).map f) = rk (A.map f))
    (prod : ∀ {ι : Type} [Finite ι] {A B : L.Sub ι}, P A → P B → y (A.prod B) = (y A).prod (y B)) : PartialRankEmbedding P M :=
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A : L.Sub ι} (a : P A) : y (A.map f) = (y A).map f :=
    (eq_of_le_of_rk_le (map_le_iff.2 (y.le_comap a (P.map a) (map_le_iff.1 le_rfl))) (by rw [r f a, y.rk_eq (P.map a)])).symm
  have exc {ι : Type} [Finite ι] {A B : L.Sub ι} (a : P A) (b : P B) : exc (y A) (y B) = exc A B := by
    rw [GaussianFoundations.exc, GaussianFoundations.exc, Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← prod a b, r _ (P.prod a b), y.rk_eq b]
  ⟨⟨(y ·), fun a b => eq_of_le_of_rk_le (le_inf (y.mono (P.inf a b) a inf_le_left) (y.mono (P.inf a b) b inf_le_right))
      (by have := exc a b; rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at this; linarith [y.rk_eq a, y.rk_eq (P.inf a b)]), map,
    fun f _ a => eq_of_le_of_rk_le (y.le_comap (P.comap a) a le_rfl) (by
      have := exc (P.map (f := f) P.top) a
      rw [map f P.top, y.map_top, Flat.exc_map_eq_exc_comap₂, Flat.exc_map_eq_exc_comap₂] at this
      simp [excess_eq_rank_sub_rank_inf₂] at this; linarith [y.rk_eq (P.comap (f := f) a)])⟩, y.rk_eq⟩

structure Imitation (j : SitedFieldEmbedding k K) (C : SubField K) (θ : ℝ) (H : Set Site) where
  L : Lin
  [tensor : Tensor L]
  [complete : Complete L]
  [rich : IsRich L]
  d : SitedFieldEmbedding k L
  absolute : Absolute d
  val {ι : Type} [Finite ι] : K.Sub ι → L.Sub ι
  rk_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A : K.Sub ι} : (C.toClass ⊓ On Hᶜ) A → rk ((val A).map f) = test θ f A
  prod {ι κ : Type} [Finite ι] [Finite κ] {A : K.Sub ι} {B : K.Sub κ} :
    (C.toClass ⊓ On Hᶜ) A → (C.toClass ⊓ On Hᶜ) B → val (A.prod B) = (val A).prod (val B)
  const {ι : Type} [Finite ι] {X : k.Sub ι} : On Hᶜ X → val (j X) = d X
  on_val {ι : Type} [Finite ι] {A : K.Sub ι} {S} : (C.toClass ⊓ On Hᶜ) A → On S A → On (H ∪ S) (val A)

attribute [instance] Imitation.tensor Imitation.complete Imitation.rich

namespace Imitation
variable {j : SitedFieldEmbedding k K} {C : SubField K} {θ : ℝ} {H : Set Site} (x : Imitation j C θ H) (p : 0 < θ)

include p in
theorem rk_val {A : K.Sub ι} (a : (C.toClass ⊓ On Hᶜ) A) : rk (x.val A) = rk A := by simpa [test_eq_rk _ _ p] using x.rk_map (1 : Mat ι ι) a

def toPSpec : PSpec (C.toClass ⊓ On Hᶜ) x.L := ⟨x.val, x.rk_val p, fun {_ _ _ _ f A B} a b l => by
  have e {L : Lin} (X : L.Sub _) (Y) : (X.prod Y).map (f.comp .fst + .snd) = X.map f ⊔ Y := by
    ext; rw [Lin.Sub.mem_map, (Equiv.sumArrowEquivProdArrow ..).exists_congr_left]; simp [Lin.Sub.mem_sup, and_assoc]
  have := x.rk_map (f.comp .fst + .snd) (Class.prod _ a b)
  rw [x.prod a b, test_eq_rk _ _ p, Lax.map_prod, e, e, sup_eq_right.2 (map_le_iff.2 ((redMod θ).le_comap l)), Spec.rk_eq, ← x.rk_val p b] at this
  exact map_le_iff.1 (sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right this.le).symm)⟩

end Imitation

structure Imitable (j : SitedFieldEmbedding k K) (C : SubField K) : Prop where
  mem {ι : Type} [Finite ι] (X : k.Sub ι) : C (j X)
  out {θ : ℝ} {H : Set Site} : 0 < θ → H.Countable → H.Infinite → Nonempty (Imitation j C θ H)

namespace Imitable
variable {j : SitedFieldEmbedding k K} {j' : SitedFieldEmbedding k K'} {C : SubField K} {C' : SubField K'}

theorem comap (h : Imitable j C) (e : SitedFieldEmbedding K' K) {c : ℝ} (p : 0 < c)
    (t : ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (A : K'.Sub ι), test (θ * c) f (e A) = test θ f A)
    (const : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), C' (j' X) ∧ e (j' X) = j X) (l : C' ≤ C.preimage e) : Imitable j' C' := by
  refine ⟨fun X => (const X).1, fun {θ H} q a b => (h.out (mul_pos q p) a b).map fun x => ?_⟩
  have m {ι : Type} [Finite ι] {A : K'.Sub ι} (h : (C'.toClass ⊓ On Hᶜ) A) : (C.toClass ⊓ On Hᶜ) (e A) := ⟨l h.1, e.on h.2⟩
  exact ⟨x.L, x.d, x.absolute, (x.val <| e ·), fun f _ a => (x.rk_map f (m a)).trans (t q f _), fun a b => by rw [Lax.map_prod, x.prod (m a) (m b)],
    fun o => by rw [(const _).2, x.const o], fun a o => x.on_val (m a) (e.on o)⟩

theorem mono {C' : SubField K} (h : Imitable j C) (l : C' ≤ C) (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), C' (j X)) : Imitable j C' :=
  h.comap (.id K) one_pos (by simp) (fun _ _ X => ⟨m X, rfl⟩) l

theorem limit {I : Type} {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] [∀ i, ValuedField (F i)] {e : ∀ i, SitedFieldEmbedding k (F i)} {D : ∀ i, SubField (F i)}
    (h : ∀ i, Imitable (e i) (D i)) (x : Point (FieldUltraproduct 𝒰 F) K) {c : I → ℝ} (p : ∀ i, 0 < c i)
    (t : ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : ∀ i, (F i).Sub ι) [HasLim X],
      Tendsto (fun i => test (θ * c i) f (X i)) 𝒰 (𝓝 (test θ f (x (ulim 𝒰 X)))))
    (const : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), C (j X) ∧ x (ulim 𝒰 (e · X)) = j X)
    (onto : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : K.Sub ι⦄, C A → ∃ X, SubField.uprod 𝒰 D X ∧ x X = A) : Imitable j C := by
  refine ⟨fun X => (const X).1, fun {θ H} q cH big => ?_⟩
  have y (i) := ((h i).out (mul_pos q (p i)) cH big).some
  let Lift {ι : Type} [Finite ι] (X : ∀ i, (F i).Sub ι) (A) := HasLim X ∧ (∀ i, ((D i).toClass ⊓ On Hᶜ) (X i)) ∧ x (ulim 𝒰 X) = A
  have lim {ι : Type} [Finite ι] {X} {A : K.Sub ι} : Lift X A → HasLim fun i => (y i).val (X i) := fun ⟨_, m, _⟩ =>
    have ⟨_, c, o⟩ := HasLim.exists_on X; .of_on (cH.union c) fun i => (y i).on_val (m i) (o i)
  have test {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X A} (l : Lift X A) : rk ((ulim 𝒰 fun i => (y i).val (X i)).map f) = test θ f A := by
    have := lim l; obtain ⟨_, m, rfl⟩ := l
    rw [← ultralimit_map₂]; exact rk_ultralimit_eq ((t q f X).congr fun i => ((y i).rk_map f (m i)).symm)
  have prod {ι κ : Type} [Finite ι] [Finite κ] {X Y} {A : K.Sub ι} {B : K.Sub κ} (a : Lift X A) (b : Lift Y B) : Lift (fun i => (X i).prod (Y i)) (A.prod B) ∧
      (ulim 𝒰 fun i => (y i).val ((X i).prod (Y i))) = (ulim 𝒰 fun i => (y i).val (X i)).prod (ulim 𝒰 fun i => (y i).val (Y i)) := by
    have := lim a; have := lim b; obtain ⟨_, a, rfl⟩ := a; obtain ⟨_, b, rfl⟩ := b
    exact ⟨⟨inferInstance, fun i => Class.prod _ (a i) (b i), by simp⟩, by simp only [fun i => (y i).prod (a i) (b i), ultralimit_prod₂]⟩
  have same {ι : Type} [Finite ι] {X Y} {A : K.Sub ι} (a : Lift X A) (b : Lift Y A) : (ulim 𝒰 fun i => (y i).val (X i)) ≤ ulim 𝒰 fun i => (y i).val (Y i) := by
    have := (test (.fst + .snd) (prod a b).1).trans (test _ (prod b b).1).symm
    rw [(prod a b).2, (prod b b).2, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map, sup_idem] at this
    exact sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right this.le).symm
  have lift {ι : Type} [Finite ι] {A : K.Sub ι} (a : (C.toClass ⊓ On Hᶜ) A) {T : Set Site} (c : T.Countable) (o : On Tᶜ A) : ∃ X, Lift X A ∧ ∀ i, On Tᶜ (X i) := by
    obtain ⟨_, ⟨X, _, m, rfl⟩, rfl⟩ := onto a.1
    obtain ⟨U, cU, u⟩ := HasLim.exists_on X
    obtain ⟨S, l, cS, fix⟩ := Set.compl_union H T ▸ On.inter a.2 o
    obtain ⟨g, f, d⟩ := exists_perm_disjoint cS cU (cH.union c) (Set.subset_compl_iff_disjoint_left.1 l)
    exact ⟨fun i => perm g (X i), ⟨inferInstance, fun i => ⟨(D i).perm_mem g (m i), by have := u i; sites⟩, by rw [ultralimit_perm, x.map_perm, fix g f]⟩,
      fun i => by have := u i; sites⟩
  have (ι : Type) [Finite ι] (A : K.Sub ι) : ∃ B, ∀ {X}, Lift X A → B = ulim 𝒰 fun i => (y i).val (X i) := by
    by_cases! h : ∃ X, Lift X A
    exacts [⟨_, fun l => (same h.choose_spec l).antisymm (same l h.choose_spec)⟩, ⟨⊥, fun l => (h _ l).elim⟩]
  choose v eq using this
  have any {ι : Type} [Finite ι] {A : K.Sub ι} (a) := (lift (A := A) a Set.countable_empty (by simp)).choose_spec.1
  refine ⟨_, _, uprod (𝒰 := 𝒰) fun i => (y i).absolute, v _, fun f _ a => eq _ _ (any a) ▸ test f (any a), fun a b => ?_, fun {_ _ X} o => ?_, fun {_ _ A S} a o => ?_⟩
  · rw [eq _ _ (prod (any a) (any b)).1, (prod (any a) (any b)).2, eq _ _ (any a), eq _ _ (any b)]
  · rw [eq _ _ ⟨HasLim.fEmb (X := fun _ => X) e, fun i => ⟨(h i).mem X, (e i).on o⟩, (const X).2⟩]; simp [(y _).const o]
  obtain ⟨U, c, u⟩ := exists_on (v _ A)
  obtain ⟨X, l, off⟩ := lift a (c.mono (Set.sdiff_subset (t := S))) (by sites)
  have := lim l
  have := eq _ _ l ▸ on_ultralimit (𝒰 := 𝒰) (.of_forall fun i => (y i).on_val (l.2.1 i) (off i))
  exact On.mono (On.inter u this) (by grind)

theorem flat (h : Imitable j C) : ValuedFlat j C := fun θ p => Joins.of_local fun S c => by
  obtain ⟨H, cH, big, d⟩ := exists_hidden c
  obtain ⟨x⟩ := h.out p cH big
  let y := x.toPSpec p
  have mem {a : integers C} (o : On S (Bop.val a.1).graph) : (C.toClass ⊓ On Hᶜ) (Bop.val a.1).graph := ⟨a.2.2, On.compl o d.symm⟩
  have int (a : integers C) := Flat.lat_graph (a := Bop.val a.1) a.2.1
  have (a : integers C) (o : On S (Bop.val a.1).graph) : ∃ b : Op x.L, b.graph = x.val (Bop.val a.1).graph := by
    have top : (x.val (Bop.val a.1).graph).map .fst = ⊤ := eq_of_le_of_rk_le le_top <| by
      rw [x.rk_map _ (mem o), test_eq_rkMod, (int a).1, ← lat_top, rkMod_lat _ p]; simp
    refine Op.exists_graph.2 ⟨top, rk_eq_zero.1 ?_⟩
    simpa [x.rk_val p (mem o), top] using rk_map_fst_add (x.val (Bop.val a.1).graph)
  choose! φ g using this
  let m (b : Op x.L) : x.L.Map Unit Unit := .ofGraph b.graph Op.graph_fst Op.graph_inr
  have app (b v) : m b v = fun _ => b (v ()) := ((m b).rel_graph (x := v)).1 (by simp [m])
  have rel {a} (o) : (OpHom.ofPSpec y).Rel (Bop.val a.1) (m (φ a)) := ⟨mem o, (g a o).symm.trans (by simp [m])⟩
  have eq {a : integers C} {b : Op x.L} {f : x.L.Map Unit Unit} (o : On S (Bop.val a.1).graph)
      (r : (OpHom.ofPSpec y).Rel (Bop.val a.1) f) (e : ∀ v, f v () = b (v ())) : φ a = b :=
    Op.ext fun v => by simpa [← OpHom.unique _ (rel o) r, app] using e fun _ => v
  refine ⟨x.L, _, x.d, φ, x.absolute, eq (Class.HasMap.one (P := On S)) .one (by simp),
    fun a b => eq (Class.HasMap.add (P := On S) a b) ((rel a).add (rel b)) (by simp [app]),
    fun a b => eq (Class.HasMap.comp (P := On S) a b) (OpHom.comp _ (rel a) (rel b)) (by simp [app]), fun {a} o => ?_,
    fun o e => by rw [g _ o, e, x.const (j.on_iff.1 (e ▸ (mem o).2))], fun o l t => g _ o ▸
      On.mono (x.on_val (mem o) t) (Set.union_subset (d.mono_left l).subset_compl_left le_rfl)⟩
  rw [← Op.rk_range, Op.range, g a o, x.rk_map _ (mem o), eq_div_iff p.ne', mul_comm, mul_test _ _ p, (int a).2]; rfl

protected theorem absolute (h : Imitable j C) : Absolute (j.codRestrict C fun _ _ => h.mem) := Joins.of_local fun S c => by
  obtain ⟨H, cH, big, d⟩ := exists_hidden c
  have x (n : ℕ) := (h.out (θ := n + 1) (by positivity) cH big).some
  let 𝒰 := hyperfilter ℕ
  have rank {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A} (a : (C.toClass ⊓ On Hᶜ) A) : rk ((ulim 𝒰 fun n => (x n).val A).map f) = rk (A.map f) := by
    rw [← ultralimit_map₂]
    exact rk_ultralimit_eq (((tendsto_test_atTop f A).comp ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).mono_left
      Nat.hyperfilter_le_atTop)).congr fun n => ((x n).rk_map f a).symm)
  let y : PSpec (C.toClass ⊓ On Hᶜ) (FieldUltraproduct 𝒰 fun n => (x n).L) := ⟨fun A => ulim 𝒰 fun n => (x n).val A, fun {ι} _ _ a => by simpa using rank (1 : Mat ι ι) a,
    fun a b l => by rw [← ultralimit_comap]; exact ultralimit_mono₄ (.of_forall fun n => ((x n).toPSpec (by positivity)).le_comap a b l)⟩
  let e := toPartialRankEmbedding y (fun f _ => rank f) fun a b => by simp only [y, fun n => (x n).prod a b, ultralimit_prod₂]
  have mem {X : C.lin.Sub (Unit ⊕ Unit)} (o : On S X) : (C.toClass ⊓ On Hᶜ) (C.incl X) := ⟨C.incl_mem X, On.compl (C.incl.on o) d.symm⟩
  refine ⟨_, _, _, (exists_imitates e (Op.mapHom C.incl.toHom) ?_ (by simp) (fun {a X} o q => ?_) fun o l t => ?_).imp fun _ =>
    And.intro (uprod (𝒰 := 𝒰) fun n => (x n).absolute)⟩ <;> simp only [Op.mapHom_apply, Op.graph_map]
  · exact mem
  · have q : C.incl a.graph = j X := by simp [q]
    have o := j.on_iff.1 (q ▸ (mem o).2)
    show ulim 𝒰 _ = _; simp [q, (x _).const o]
  · exact on_ultralimit (.of_forall fun n => On.mono ((x n).on_val (mem o) (C.incl.on t)) (Set.union_subset (d.mono_left l).subset_compl_left le_rfl))

end Imitable
end SteinbergForms.Absolute
