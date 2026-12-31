import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.QuarticRootTwist
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.SecondTwist
namespace SteinbergRankThree.Isogeny
open Lam Submodule
variable {A V : Type} {E R G B J ι : Type*} [CommRing A] [Ring E] [Ring R] [AddCommGroup V] [Module A V] [Module E V] [Module R V] [AddCommMonoid G]
  [LinearOrder ι] {T T' M M' : G → Submodule R V} {e μ : G}

theorem HasDeg.bot {f : E} : HasDeg (⊥ : G → Submodule R V) f e := by simp [HasDeg]

theorem HasDeg.sup {f : E} (h : HasDeg T f e) (k : HasDeg T' f e) : HasDeg (T ⊔ T') f e := fun _ _ m =>
  let ⟨u, p, v, q, e⟩ := mem_sup.1 m
  e ▸ smul_add f u v ▸ add_mem_sup (h p) (k q)

theorem IsNet.bot {q : ι → E} (c : ∀ i k, Commute (q i) (q k)) : IsNet (⊥ : G → Submodule R V) q e :=
  ⟨c, fun _ => .bot, fun _ x m _ => ⟨0, by simp, by rw [kos_zero]; exact funext fun I => (m I).symm⟩⟩

theorem IsNet.sup {q : ι → E} (h : IsNet T q e) (k : IsNet T' q e) (i : IsNet (T ⊓ T') q e) : IsNet (T ⊔ T') q e := by
  refine ⟨h.commute, fun _ => (h.deg _).sup (k.deg _), fun a x m z => ?_⟩
  choose u p v r f using fun I => mem_sup.1 (m I)
  obtain rfl : u + v = x := funext f
  rw [kos_add] at z
  obtain ⟨w, o, f⟩ := i.exact a _ (fun I => ⟨h.kos_mem p I, by rw [eq_neg_of_add_eq_zero_left z]; exact neg_mem (k.kos_mem r I)⟩) (kos_kos h.commute' u)
  obtain ⟨y, p, f₁⟩ := h.exact a (u - w) (fun I => sub_mem (p I) (o I).1) (by rw [kos_sub, f, sub_self])
  obtain ⟨y', r, f₂⟩ := k.exact a (w + v) (fun I => add_mem (o I).2 (r I)) (by rw [kos_add, f, z])
  exact ⟨y + y', fun I => add_mem_sup (p I) (r I), by rw [kos_add, f₁, f₂]; abel⟩

theorem AreRoots.solved_sup [SMulCommClass A R V] {x : B → Fin 2 → A} {η Θ d} (h : AreRoots T x η Θ d) (k : AreRoots T' x η Θ d)
    (i : AreRoots (T ⊓ T') x η Θ d) (S a) : solved (T ⊔ T') η Θ d S a ≤ solved T η Θ d S a ⊔ solved T' η Θ d S a := by
  induction S using Finset.cons_induction generalizing a with
  | empty => simp [solved]
  | cons b S n l =>
    intro s m
    simp only [mem_sup, mem_solved_cons] at m ⊢
    obtain ⟨u, p, v, q, rfl⟩ := mem_sup.1 (l _ m.1)
    have P := mem_solved.1 ((h.inherits S).deg ((h.deg_η b).sub (h.deg_Θ b)) p)
    have Q := mem_solved.1 (neg_mem ((k.inherits S).deg ((k.deg_η b).sub (k.deg_Θ b)) q))
    rw [smul_add] at m
    rw [← eq_neg_of_add_eq_zero_left m.2] at Q
    obtain ⟨r, o, f⟩ := (i.exact (i.inherits S) n true a _).1 ⟨mem_solved.2 ⟨⟨P.1, Q.1⟩, P.2⟩, by
      simp only [Bool.not_true, Bool.cond_false]; linear_combination (norm := module) -(h.sq b • u)⟩
    rw [mem_solved] at o; rw [Bool.cond_true] at f
    exact ⟨u - r, ⟨sub_mem p (mem_solved.2 ⟨o.1.1, o.2⟩), by rw [smul_sub, f, sub_self]⟩, r + v,
      ⟨add_mem (mem_solved.2 ⟨o.1.2, o.2⟩) q, by rw [smul_add, f, m.2]⟩, by abel⟩

theorem IsNext.sup {z : Fin 2 → A} (h : IsNext z T M) (k : IsNext z T' M') : IsNext z (T ⊔ T') (M ⊔ M') := fun a s => by
  simp only [Pi.sup_apply, mem_sup, h a, k a]
  constructor
  · rintro ⟨_, ⟨u, p, v, q, rfl⟩, _, ⟨u', p', v', q', rfl⟩, rfl⟩
    exact ⟨_, ⟨u, p, u', p', rfl⟩, _, ⟨v, q, v', q', rfl⟩, by module⟩
  · rintro ⟨_, ⟨u, p, v, q, rfl⟩, _, ⟨u', p', v', q', rfl⟩, rfl⟩
    exact ⟨_, ⟨u, p, u', p', rfl⟩, _, ⟨v, q, v', q', rfl⟩, by module⟩

theorem IsRow.chain_inf {m} {z : Fin 2 → A} {M M' N : ℕ → G → Submodule R V} (h : IsRow (M 0) m z μ) (h' : IsRow (M' 0) m z μ)
    (i : IsRow (N 0) m z μ) (u : IsRow (M 0 ⊔ M' 0) m z μ) (n : ∀ c, IsNext z (M c) (M (c + 1))) (n' : ∀ c, IsNext z (M' c) (M' (c + 1)))
    (k : ∀ c, IsNext z (N c) (N (c + 1))) (l : M 0 ⊓ M' 0 ≤ N 0) (c a) : M c (a + 2 • μ) ⊓ M' c (a + 2 • μ) ≤ N c (a + 2 • μ) := by
  induction c using Nat.strong_induction_on with | _ c ih =>
  obtain _ | c := c
  · exact l _
  rintro s ⟨o, o'⟩
  obtain ⟨v, p, w, q, rfl⟩ := (n ..).1 o
  obtain ⟨v', p', w', q', e⟩ := (n' ..).1 o'
  rw [k]
  obtain _ | c := c
  · have f := u.syzygy (sub_mem_sup p p') (sub_mem_sup q q') (by linear_combination (norm := module) -e)
    obtain ⟨r, o, g⟩ := (i.exact true a (matEnd V m ![v, w])).1 ⟨fun j => l _ ⟨by simpa using add_mem ((h.deg j 0).mem p) ((h.deg j 1).mem q), by
      rw [show matEnd V m ![v, w] j = m j 0 • v' + m j 1 • w' by simp; linear_combination (norm := module) f j]
      exact add_mem ((h'.deg j 0).mem p') ((h'.deg j 1).mem q')⟩, ((h.exact true a _).2 ⟨![v, w], Fin.forall_fin_two.2 ⟨p, q⟩, rfl⟩).2⟩
    obtain ⟨t, -, f⟩ := h.row
    exact ⟨_, o 0, _, o 1, by simp [funext_iff, f] at g ⊢; linear_combination (norm := module) g.1 + t • g.2⟩
  have N (c) := (n c).sup (n' c)
  obtain ⟨_, o, f, g⟩ := (u.inherit (u.chain (M := M ⊔ M') rfl N c)).glue (fun _ => N c _) (neg_mem (sub_mem_sup q q')) (sub_mem_sup p p')
    (by linear_combination (norm := module) e)
  obtain ⟨r, b, r', b', rfl⟩ := mem_sup.1 o
  have Z {M : ℕ → G → Submodule R V} (n : IsNext z (M c) (M (c + 1))) {a r} (b : r ∈ M c a) : z 0 • r ∈ M (c + 1) a ∧ z 1 • r ∈ M (c + 1) a :=
    ⟨(n ..).2 ⟨r, b, 0, by simp⟩, (n ..).2 ⟨0, zero_mem _, r, b, by simp⟩⟩
  refine ⟨v - z 1 • r, ih _ (lt_add_one _) ⟨sub_mem p (Z (n c) b).2, ?_⟩, w + z 0 • r, ih _ (lt_add_one _) ⟨add_mem q (Z (n c) b).1, ?_⟩, by module⟩
  · rw [show v - z 1 • r = v' + z 1 • r' by linear_combination (norm := module) -g]; exact add_mem p' (Z (n' c) b').2
  · rw [show w + z 0 • r = w' - z 0 • r' by linear_combination (norm := module) f]; exact sub_mem q' (Z (n' c) b').1

theorem IsRow.several_inf {m : J → _} {z : J → Fin 2 → A} {μ : J → G} {M M' N : (J →₀ ℕ) → G → Submodule R V}
    (h : ∀ j, IsRow (M 0) (m j) (z j) (μ j)) (h' : ∀ j, IsRow (M' 0) (m j) (z j) (μ j)) (i : ∀ j, IsRow (N 0) (m j) (z j) (μ j))
    (u : ∀ j, IsRow (M 0 ⊔ M' 0) (m j) (z j) (μ j)) (n : ∀ c j, IsNext (z j) (M c) (M (c + .single j 1)))
    (n' : ∀ c j, IsNext (z j) (M' c) (M' (c + .single j 1))) (k : ∀ c j, IsNext (z j) (N c) (N (c + .single j 1))) (l : M 0 ⊓ M' 0 ≤ N 0)
    (S : Finset J) (c : J →₀ ℕ) (o : ∀ j ∉ S, c j = 0) (a) : letI b := a + ∑ j ∈ S, 2 • μ j; M c b ⊓ M' c b ≤ N c b := by
  classical
  induction S using Finset.cons_induction generalizing c a with
  | empty => obtain rfl : c = 0 := by ext; simp [o]
             exact l _
  | cons j S _ ih =>
    have o (k) (p : k ∉ S) : c.erase j k = 0 := by simp +contextual [Finsupp.erase_apply, o, p]
    let F (N : (J →₀ ℕ) → G → Submodule R V) (k a) := N (c.erase j + .single j k) (a + ∑ j ∈ S, 2 • μ j)
    have row {N : (J →₀ ℕ) → G → Submodule R V} (h : ∀ j, IsRow (N 0) (m j) (z j) (μ j)) (n : ∀ c j, IsNext (z j) (N c) (N (c + .single j 1))) :
        IsRow (F N 0) (m j) (z j) (μ j) ∧ ∀ c, IsNext (z j) (F N c) (F N (c + 1)) :=
      ⟨by simpa [F] using (h j).inherit (several h n S _ o), fun k a => by simpa only [F, Finsupp.single_add, ← add_assoc] using n _ j _⟩
    simpa only [F, Finsupp.erase_add_single, Finset.sum_cons, add_assoc] using (row h n).1.chain_inf (row h' n').1 (row i k).1
      (row (N := M ⊔ M') u fun c j => (n c j).sup (n' c j)).1 (row h n).2 (row h' n').2 (row i k).2 (fun a => by simpa [F] using ih _ o a) (c j) a

end SteinbergRankThree.Isogeny
