import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic
import Gln.GaussianModel.Ramanujan.Field.DeFinetti.SymmetricSites
import Gln.GaussianModel.Ramanujan.Pigeonhole.GateMaps

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open RamanujanBound.DeFinettiTheory (stable stable_graph)
open RamanujanBound.Pigeon (Lawful)

structure MatrixUnits (ι : Type) [Fintype ι] [DecidableEq ι] (A : Type) [Ring A] where
  e : ι → ι → A
  mul (i j k l) : e i j * e k l = if j = k then e i l else 0
  sum : ∑ i, e i i = 1

variable {N : Lin} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem stable_iff_keeps {a : Op N} {X : N.Sub Unit} : stable a X ↔ Keeps a X :=
  ⟨fun h => keeps_iff.2 fun _ m => h _ m, fun h x m => keeps_iff.1 h (x ()) m⟩

theorem lawful_matrix (M : κ → ι → Op N) : Lawful ⊤ fun (x : ι → N.M) k => ∑ i, M k i (x i) := by
  classical
  refine ⟨Op.null fun k => Sum.elim (M k) fun l => if k = l then -1 else 0, trivial, fun x y => ?_⟩
  simp [Lin.Sub.Rel, DFunLike.ite_apply, funext_iff, add_neg_eq_zero]

theorem rk_ker_add_img [Ranked N] (a : Op N) (X : N.Sub Unit) : rk (X ⊓ a.ker) + rk (img a X) = rk X := by
  convert (lawful_matrix fun _ _ : Unit => a).rk_img X using 3 <;> ext <;> simp [funext_iff, exists_unit_fun, Unique.forall_iff]

theorem keeps_ker {a b : Op N} (c : Commute a b) : Keeps a b.ker := keeps_iff.2 fun x m => by
  simp only [Op.mem_ker] at *; rw [← Op.mul_apply, ← c.eq]; simp [m]

theorem keeps_image {a b : Op N} (c : Commute a b) : Keeps a b.range := by rw [Keeps, img_range, c.eq]; exact Op.range_mul_le

namespace MatrixUnits
variable [DecidableEq ι] [DecidableEq κ] {A B : Type} [Ring A] [Ring B]

@[simps] def map (E : MatrixUnits ι A) (φ : A →+* B) : MatrixUnits ι B :=
  ⟨fun i j => φ (E.e i j), fun _ _ _ _ => by simp only [← map_mul, E.mul, apply_ite φ, map_zero], by rw [← map_sum, E.sum, _root_.map_one]⟩

@[simps] def prod (E : MatrixUnits ι A) (F : MatrixUnits κ A) (c : ∀ i j k l, Commute (E.e i j) (F.e k l)) : MatrixUnits (ι × κ) A where
  e p q := E.e p.1 q.1 * F.e p.2 q.2
  mul i j k l := by rw [(c ..).symm.mul_mul_mul_comm, E.mul, F.mul]; split_ifs <;> simp_all [Prod.ext_iff]
  sum := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, F.sum, E.sum]

variable (E : MatrixUnits ι (Op N))

@[simp] theorem app_app (i j k l x) : E.e i j (E.e k l x) = if j = k then E.e i l x else 0 := by rw [← Op.mul_apply, E.mul]; split <;> rfl
@[simp] theorem sum_app (x) : ∑ i, E.e i i x = x := by simpa using DFunLike.congr_fun E.sum x

def pk (X : N.Sub ι) : N.Sub Unit :=
  inter fun a => ((inter fun i => (E.e a i).graph.comap (.pull (Sum.map id fun _ => i))) ⊓ X.comap .snd).map .fst

@[simp] theorem mem_matrixUnitPullback {X : N.Sub ι} {v} : v ∈ E.pk X ↔ ∀ a, (fun i => E.e a i (v ())) ∈ X := by
  refine mem_inter.trans (forall_congr' fun a => ?_)
  rw [mem_map_fst]; simp [Lin.Sub.Rel, mem_graph, ← funext_iff]

theorem matrixUnitPullback_mem {P : Class N} {X : N.Sub ι} (h : ∀ i j, P (E.e i j).graph) (m : P X) : P (E.pk X) := by unfold pk; in_class

variable [Ranked N]

theorem rank_eq_card_mul_rank_matrixUnitPullback {X : N.Sub ι} (h : ∀ i j, stable (E.e i j) X) : rk X = Fintype.card ι * rk (E.pk X) := by
  have l := lawful_matrix fun i a => E.e a i
  have : l.pre X = (E.pk X).pow ι := Lin.Sub.ext fun w => by
    simp only [l.mem_pre, mem_pow, mem_matrixUnitPullback]
    refine ⟨fun m b a => by simpa using h a b _ m, fun m => ?_⟩
    rw [← Finset.sum_fn]; exact sum_mem fun a _ => m a a
  rw [← l.rk_pre (Involutive.bijective fun w => by simp) X, this]; simp

theorem rk_corner {X : N.Sub Unit} (h : ∀ i j, Keeps (E.e i j) X) (o : ι) : rk X = Fintype.card ι * rk (X ⊓ (E.e o o).range) := by
  let f : Mat Unit ι := .of fun x i => if i = o then x () else 0
  have app (x : Unit → N.M) : f.app x = fun i => if i = o then x () else 0 := by simp [f]
  have : E.pk (X.map f) = X ⊓ (E.e o o).range := Lin.Sub.ext fun v => by
    simp only [mem_matrixUnitPullback, Lin.Sub.mem_map, app, funext_iff, exists_unit_fun, mem_inf, Op.mem_range]
    refine ⟨fun m => ?_, fun ⟨m, x, e⟩ a => ⟨_, keeps_iff.1 (h a o) (v ()) m, fun i => by simp [← e]⟩⟩
    choose x m e using m
    have : x o = v () := by simpa only [← e, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using E.sum_app (v ())
    exact ⟨by simpa only [this] using m o, v (), by simpa [← e]⟩
  rw [← this, ← E.rank_eq_card_mul_rank_matrixUnitPullback fun i j => (stable _).map (stable_iff_keeps.2 (h i j)), rk_map_eq]
  exact fun x _ z => funext fun _ => by simpa [app] using congrFun z o

theorem rk_null (E : MatrixUnits (Option (κ ⊕ ι)) (Op N)) {M : κ → ι → Op N} (c : ∀ a b k i, Commute (E.e a b) (M k i)) :
    Fintype.card κ + 1 + rk (Op.null M) = Fintype.card (Option (κ ⊕ ι)) * (1 - ‖Op.flat E.e M‖) := by
  let f : Mat (Option (κ ⊕ ι)) ι := .pull fun i => some (.inr i)
  have c' a b k i x : M k i (E.e a b x) = E.e a b (M k i x) := DFunLike.congr_fun (c a b k i).eq.symm x
  have : E.pk ((Op.null M).comap f) = (Op.flat E.e M).ker := Lin.Sub.ext fun v => by
    simp only [mem_matrixUnitPullback, Lin.Sub.mem_comap, Op.mem_null, f, Mat.pull_app, Op.mem_ker, Op.flat, Op.sum_apply, Op.mul_apply]
    exact ⟨fun h => by simp [h], fun h a k => by simpa [c'] using congrArg (E.e a (some (.inl k))) h⟩
  rw [← Op.rk_ker, ← this, ← E.rank_eq_card_mul_rank_matrixUnitPullback fun a b => (stable _).comap (Op.null_mem fun k i => stable_graph.2 (c ..)), rk_comap,
    show Lin.Sub.map f (⊤ : N.Sub _) = ⊤ from top_unique fun v _ => ⟨fun o => o.elim 0 (Sum.elim 0 v), trivial, by simp [f]⟩]
  simp [exc]; ring

variable (E : MatrixUnits Bool (Op N)) {x y : Op N} (c : ∀ i j, Commute (E.e i j) x) (d : ∀ i j, Commute (E.e i j) y)
include c d

theorem norm_row : 2 * ‖E.e false false * x + E.e false true * y‖ = rk (x.range ⊔ y.range) := by
  have c' a b v : x (E.e a b v) = E.e a b (x v) := DFunLike.congr_fun (c a b).eq.symm v
  have d' a b v : y (E.e a b v) = E.e a b (y v) := DFunLike.congr_fun (d a b).eq.symm v
  have : (E.e false false * x + E.e false true * y).range = (x.range ⊔ y.range) ⊓ (E.e false false).range := by
    refine le_antisymm (le_inf ?_ ((range_le_idem (by simp [E.mul])).2 (by simp [mul_add, ← mul_assoc, E.mul]))) fun v m => ?_
    · rw [(c ..).eq, (d ..).eq]; exact Op.range_add_le.trans (sup_le_sup Op.range_mul_le Op.range_mul_le)
    · obtain ⟨a, p, b, q, rfl⟩ := Lin.Sub.mem_sup.1 m.1
      obtain ⟨u, p⟩ := Op.mem_range.1 p; obtain ⟨w, q⟩ := Op.mem_range.1 q
      refine Op.mem_range.2 ⟨E.e false false u + E.e true false w, ?_⟩
      simpa [c', d', p, q] using (Op.mem_range_idem (by simp [E.mul])).1 m.2
  rw [E.rk_corner (fun i j => (keeps_image (c i j)).sup (keeps_image (d i j))) false, ← this]; simp

theorem norm_col : 2 * ‖E.e false false * x + E.e true false * y‖ = 1 - rk (x.ker ⊓ y.ker) := by
  have c' a b v : x (E.e a b v) = E.e a b (x v) := DFunLike.congr_fun (c a b).eq.symm v
  have d' a b v : y (E.e a b v) = E.e a b (y v) := DFunLike.congr_fun (d a b).eq.symm v
  set u := E.e false false * x + E.e true false * y with hu
  have a : (E.e false false).range ⊓ u.ker = x.ker ⊓ y.ker ⊓ (E.e false false).range := Lin.Sub.ext fun v => by
    simp only [mem_inf, Op.mem_ker, Op.mem_range, and_comm (a := _ ∧ _)]
    refine and_congr_right fun ⟨w, e⟩ => ⟨fun h => ⟨?_, ?_⟩, fun h => by simp [hu, h]⟩
    · simpa [hu, ← e, c', d'] using congrArg (E.e false false) h
    · simpa [hu, ← e, c', d'] using congrArg (E.e false true) h
  have b := rk_ker_add_img u (E.e false false).range
  rw [a, img_range, show u * E.e false false = u from Op.ext fun v => by simp [hu, c', d']] at b
  have p := E.rk_corner (fun i j => (keeps_ker (c i j)).inf (keeps_ker (d i j))) false
  have q := E.rk_corner (fun i j => .top) false
  simp at b p q; linarith

end MatrixUnits

end FormsAsCovers.Tuples.Stab
