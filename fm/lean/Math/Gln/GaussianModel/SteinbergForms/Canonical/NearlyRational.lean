import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointType
import Gln.GaussianModel.SteinbergForms.Canonical.NearlyIntegralOperators
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.MeanLength

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub

variable {a b c : Type} [Finite a] [Finite b] [Finite c] {ε δ t : ℝ}

section
variable {K : Lin} [Tensor K] {P : Type}

@[fun_prop] theorem bdd_rk (A : P → K.Sub a) : Bdd fun y => rk (A y) := .of_mem fun _ => ⟨rk_nonneg _, rk_le_card _⟩
@[fun_prop] theorem bounded_excess (A B : P → K.Sub a) : Bdd fun y => exc (A y) (B y) := by simp only [excess_eq_rank_sub_rank_inf₂]; fun_prop
@[fun_prop] theorem bdd_dist (A B : P → K.Sub a) : Bdd fun y => dist (A y) (B y) := by simp only [dist_eq_excess_add_excess]; fun_prop

variable [ValuedField K]

theorem bdd_len_of_twist {M Z : P → K.Mod a} (t : ℝ) (l : ∀ y, twist t (M y) ≤ Z y) : Bdd fun y => len (M y) (Z y) :=
  .of_mem fun y => ⟨len_nonneg .., len_le_mul_card (abs_nonneg t) ((twist_le_twist (le_abs_self t) le_rfl).trans (l y))⟩

theorem mean_len_le (w : Weight P) {M Z : K.Mod a} (A B : P → K.Sub a) (p : 0 ≤ t) (l : twist t M ≤ Z) :
    (w fun y => len M (Z ⊔ sub (A y))) ≤ (w fun y => len M (Z ⊔ sub (B y))) + t * w fun y => dist (A y) (B y) := by
  have b (A : P → K.Sub a) : Bdd fun y => len M (Z ⊔ sub (A y)) := bdd_len_of_twist t fun _ => le_sup_of_le_left l
  simpa using w.mono (g := fun y => len M (Z ⊔ sub (B y)) + t * dist (A y) (B y))
    (fun y => by grw [len_sub_le M Z (A y) (B y) p l, excess_le_dist₂, dist_comm]) (b A) ((b B).add (by fun_prop))

end

variable {n : ℕ} {ι : Type} {C : ι → Chart n}

instance (C : Chart n) : C.mean.IsMean := letI := C.datum; C.Y.gauss.isMean

namespace Common
variable (Q : Common C)

def Near (ε : ℝ) (A : Family C a) : Prop := ∃ B, Q.Mem B ∧ ∀ p, ((C p).mean fun y => dist (A p y) (B p y)) ≤ ε

def NearMap (ε : ℝ) (f : ∀ p, (C p).Pt → (C p).K.Map a b) : Prop := Q.Near ε fun p y => (f p y).graph

variable {Q} {A B : Family C a}

theorem Mem.near (h : Q.Mem A) : Q.Near 0 A := ⟨A, h, by simp⟩

namespace Near

theorem mono (h : Q.Near ε A) (l : ε ≤ δ) (e : ∀ p y, A p y = B p y := by intros; rfl) : Q.Near δ B :=
  h.imp fun _ k => ⟨k.1, fun p => by simpa only [e] using (k.2 p).trans l⟩

theorem trans (h : Q.Near ε A) (l : ∀ p, ((C p).mean fun y => dist (B p y) (A p y)) ≤ δ) : Q.Near (δ + ε) B :=
  h.imp fun D k => ⟨k.1, fun p => ((C p).mean.mono fun y => dist_triangle (B p y) (A p y) (D p y)).trans (by simpa using add_le_add (l p) (k.2 p))⟩

theorem inf : Q.Near ε A → Q.Near δ B → Q.Near (ε + δ) fun p y => A p y ⊓ B p y := fun ⟨D, d, h⟩ ⟨E, e, k⟩ =>
  ⟨_, Q.inf d e, fun p => ((C p).mean.mono fun y => dist_inf_inf (A p y) (B p y) (D p y) (E p y)).trans (by simpa using add_le_add (h p) (k p))⟩

theorem map (f : Mat a b) : Q.Near ε A → Q.Near ε fun p y => (A p y).map f := fun ⟨D, d, h⟩ =>
  ⟨_, Q.map f d, fun p => ((C p).mean.mono fun y => dist_map_le f (A p y) (D p y)).trans (h p)⟩

theorem comap (f : Mat b a) : Q.Near ε A → Q.Near ε fun p y => (A p y).comap f := fun ⟨D, d, h⟩ =>
  ⟨_, Q.comap f d, fun p => ((C p).mean.mono fun y => dist_comap_le f (A p y) (D p y)).trans (h p)⟩

protected theorem perm (g : Equiv.Perm Site) : Q.Near ε A → Q.Near ε fun p y => GaussianFoundations.perm g (A p y) := fun ⟨_, d, h⟩ => ⟨_, Q.perm g d, by simpa using h⟩

theorem sup (h : Q.Near ε A) (k : Q.Near δ B) : Q.Near (ε + δ) fun p y => A p y ⊔ B p y :=
  (((h.comap .fst).inf (k.comap .snd)).map _).mono le_rfl fun _ _ => (Lin.Sub.sup_eq_map ..).symm

theorem nonneg (h : Q.Near ε A) (p : ι) : 0 ≤ ε := let ⟨_, _, h⟩ := h; ((C p).mean.const_le fun _ => dist_nonneg).trans (h p)

theorem sample (h : Q.Near ε A) (l : ε < δ) (s : ℝ) (q : 0 < t) : ∃ (P : Type) (w : Weight P) (X : P → Q.F.Sub a), IsSample Q.k Q.k₀ w X ∧
    (∀ p r, (w fun j => |rk (X j) - r|) ≤ ((C p).mean fun y => |rk (A p y) - r|) + δ) ∧ ∀ p (M Z : (C p).K.Mod a), M ≤ ball (-s) → ball s ≤ Z →
      Z ≤ ball (-s) → twist t M ≤ Z → |((C p).mean fun y => len M (Z ⊔ sub (A p y))) - w fun j => len M (Z ⊔ sub (Q.emb p (X j)))| ≤ t * δ := by
  obtain ⟨B, m, d⟩ := h
  have e := sub_pos.2 l
  obtain ⟨N, w, X, i, r, k⟩ := Q.sample m s (min (δ - ε) (t * (δ - ε))) (by positivity)
  refine ⟨N, w, X, i, fun p x => ?_, fun p M Z u v o l => ?_⟩
  · have := (C p).mean.mono (f := fun y => |rk (B p y) - x|) (g := fun y => dist (A p y) (B p y) + |rk (A p y) - x|) fun y => by
      grw [abs_sub_le _ (rk (A p y)), abs_rk_sub_le, dist_comm]
    simp at this; linarith [r p x, d p, min_le_left (δ - ε) (t * (δ - ε))]
  · have k := abs_le.1 ((k p M Z u v o).trans (min_le_right ..))
    have x := mean_len_le (C p).mean (A p) (B p) q.le l
    have y := mean_len_le (C p).mean (B p) (A p) q.le l
    simp only [dist_comm (B p _)] at y
    exact abs_le.2 ⟨by linear_combination k.1 + y + t * d p, by linear_combination k.2 + x + t * d p⟩

theorem exists_transverse (h : Q.Near ε A) (l : ε < δ) (q : 0 < t) {r : ℝ} (lo : 0 ≤ r) : ∃ X : Q.F.Sub a, (Q.k X ∧ rk X ≤ r) ∧ ∀ p,
    ((C p).mean fun y => len (ball 0) (lat (Q.emb p X) ⊔ ball t ⊔ sub (A p y))) ≤ t * (((C p).mean fun y => |rk (A p y) - (Nat.card a - r)|) + 2 * δ) := by
  obtain ⟨δ', l, l'⟩ := exists_between l
  obtain ⟨N, w, B, ⟨_, -, turns, S, c, o⟩, u, v⟩ := h.sample l t q
  rw [show B = fun j => (1 : Q.F.Map a a).preimage (B j) by ext; simp] at turns
  obtain ⟨X, m, e, g⟩ := Q.ground.exists_lat (w := w) (Z := B) (1 : Q.F.Map a a) @turns c o lo (sub_pos.2 l')
  refine ⟨X, ⟨Q.ground.le m, e⟩, fun p => ?_⟩
  have k := w.mono (f := fun j => len (ball 0) (lat (Q.emb p X) ⊔ ball t ⊔ sub (Q.emb p (B j)))) (g := fun j => t * gens (ball 0) (lat X ⊔ sub (B j))) (fun j => by
    have := (Q.scales p).len_mod (ball 0) (lat X ⊔ sub (B j) ⊔ ball t)
    simp only [Hom.map_sup, IsScalingEmbedding.mod_ball, IsScalingEmbedding.mod_lat, IsScalingEmbedding.mod_sub, div_one] at this
    rw [sup_right_comm, this]; simpa using len_sup_twist_le (ball 0) (lat X ⊔ sub (B j)) q.le) (bdd_len_of_twist t fun _ => by simp only [twist_ball, add_zero]; order)
  simp only [act_one] at g
  grw [Weight.const_mul, g, w.mono (f := fun j => max (exc (1 : Q.F.Map a a).range (B j) - r) 0) (g := fun j => |rk (B j) - (Nat.card a - r)|) fun j => by
    simp [excess_of_ge₂]; grind] at k
  linear_combination k + t * l'.le + t * u p (Nat.card a - r) + le_of_abs_le (v p (ball 0) (lat (Q.emb p X) ⊔ ball t) (by gcongr; linarith) le_sup_right
    (sup_le ((lat_le_ball _).trans (by gcongr; linarith)) (by gcongr; linarith)) (by simp))

end Near

namespace NearMap
variable {f f' : ∀ p, (C p).Pt → (C p).K.Map a b} {g : ∀ p, (C p).Pt → (C p).K.Map b c}

theorem const (f : Q.F.Map a b) (m : Q.k f.graph := by first | assumption | exact Common.Full.all _) : Q.NearMap 0 fun p _ => (Q.emb p).onMap f := (Q.const f.graph).near.mono le_rfl (by simp)

theorem ofMat (f : Mat a b) : Q.NearMap 0 fun _ _ => .ofMat f := by simpa using const (Q := Q) (.ofMat f) (Class.HasMap.ofMat f)

theorem comp (k : Q.NearMap δ g) (h : Q.NearMap ε f) : Q.NearMap (δ + ε) fun p y => (g p y).comp (f p y) :=
  (((h.comap _).inf ((k.comap _).comap _)).map _).mono (add_comm ..).le fun _ _ => (Lin.Map.graph_comp ..).symm

theorem add (h : Q.NearMap ε f) (k : Q.NearMap δ f') : Q.NearMap (ε + δ) fun p y => f p y + f' p y := by
  have : Q.NearMap (ε + δ) fun p y => (f p y).prod (f' p y) := ((h.comap _).inf (k.comap _)).mono le_rfl fun _ _ => (Lin.Map.graph_prod ..).symm
  exact ((ofMat (.fst + .snd)).comp (this.comp (ofMat (.pair 1 1)))).mono (by simp) fun _ _ => congrArg _ (by ext; simp)

theorem range (h : Q.NearMap ε f) : Q.Near ε fun p y => (f p y).range := (h.map .snd).mono le_rfl fun _ _ => by simp [Lin.Map.range, Lin.Map.image, relImage]

theorem length_le (h : Q.NearMap ε f) (i : ∀ p y, (f p y).act (ball 0) ≤ ball 0) (p q) (z : 0 < t) :
    ((C p).mean fun y => len ((f p y).act (ball 0)) (ball t)) ≤ ((C q).mean fun y => len ((f q y).act (ball 0)) (ball t)) + 2 * t * ε := by
  have e p y : len ((f p y).act (ball 0)) (ball t) = len ((ball 0).prod (ball t)) (ball t ⊔ sub (f p y).graph) := by
    let g := (f p y).comp (.ofMat .fst) - Lin.Map.ofMat .snd
    have k : g.ker = (f p y).graph := by ext; simp [g, Lin.Map.mem_graph, sub_eq_zero]
    have m (M Z) : g.act (M.prod Z) = (f p y).act M ⊔ Z := by
      ext x; simp only [mem_act, mem_sup]
      exact ⟨fun ⟨v, h, e⟩ => ⟨_, ⟨_, (mem_prod.1 h).1, rfl⟩, _, neg_mem (mem_prod.1 h).2, by simpa [g, sub_eq_add_neg] using e⟩,
        fun ⟨_, ⟨u, h, r⟩, v, k, e⟩ => ⟨Sum.elim u (-v), mem_prod.2 ⟨h, neg_mem k⟩, by simpa [g, r, ← Pi.neg_def] using e⟩⟩
    rw [← k, ← len_act_act g _ (ball t), ← ball_prod (ι := a), m, m,
      sup_eq_right.2 (show (f p y).act (ball t) ≤ ball t by simpa [← act_twist] using (twist t).mono (i p y)), len_sup]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' (by positivity)]
  refine le_of_forall_gt_imp_ge_of_dense fun δ l => (div_le_iff₀' (by positivity)).2 ?_
  obtain ⟨N, w, X, ⟨_, -⟩, -, k⟩ := h.sample l t z
  have s p := k p ((ball 0).prod (ball t)) (ball t) (by rw [← ball_prod]; gcongr <;> linarith) le_rfl (by gcongr; linarith) (by
    rw [Lax.map_prod, ← ball_prod, twist_ball, twist_ball]; gcongr <;> linarith)
  have c p j := (Q.scales p).len_mod ((ball 0).prod (ball t)) (ball t ⊔ sub (X j))
  simp only [Lax.map_prod, Hom.map_sup, IsScalingEmbedding.mod_ball, IsScalingEmbedding.mod_sub, div_one] at c
  simp only [c, ← e] at s
  linarith [le_of_abs_le (s p), neg_le_of_abs_le (s q)]

end NearMap
end Common
end SteinbergForms.Canonical
