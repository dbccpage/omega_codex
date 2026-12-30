import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.GradedRing.QuotientSummands
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.GradedRing.RingQuotient

namespace SteinbergRankThree.Picard.Slices.Onto
open GaussianFoundations Finset Picard.Graded

variable {κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] {sec : (κ → ℕ) → AddSubgroup S} {sec' : (κ → ℕ) → AddSubgroup S'} {D : κ → ℕ}

theorem exists_descent [SetLike.GradedMonoid sec] (φ : Onto sec sec') (E : Graded sec D) (h : ∀ d, ∀ s ∈ sec d, φ.map d s = 0 → E.Kills d s) :
    ∃ (F : Graded sec' D) (f : E.Sub → F.Sub), (f E.whole).graded = F ∧ (∀ A B, B.obj ≤ A.obj → (f B).obj ≤ (f A).obj) ∧
      (∀ d, ∀ s ∈ sec d, E.Kills d s → F.Kills d (φ.map d s)) ∧ ∃ u > 0, (∀ A, ∀ a ≤ D, rk ((f A).obj a) = u * A.graded.rank a) ∧
        ∀ (A : E.Sub) {d n} {s : Fin n → S} {ε}, (∀ i, s i ∈ sec d) → A.graded.Exact d s ε →
          (f A).graded.Exact d (fun i => φ.map d (s i)) (u * ε) := by
  classical
  obtain ⟨Q, z⟩ := exists_summands E.bot (Set.finite_Iic D)
  have zero {a x} (l : a ≤ D) (m : x ∈ E.bot a) : Q.down a x = 0 := funext fun _ => (z a l x).2 m
  have ex (a b t) : ∃ g : Q.K.Map Unit Unit, ∀ {d s x}, a + d = b → b ≤ D → s ∈ sec d → x ∈ E.top a → φ.map d s = t →
      g (Q.down a x) = Q.down b (E.act a b s x) := by
    by_cases o : ∃ d s, a + d = b ∧ b ≤ D ∧ s ∈ sec d ∧ φ.map d s = t
    · obtain ⟨d, s, rfl, l, m, rfl⟩ := o
      obtain ⟨g, k⟩ := Q.exists_map (a := a) (b := a + d) (E.act a (a + d) s) fun x u =>
        (z _ l _).2 (E.act_bot rfl l m ((z a (le_self_add.trans l) x).1 u))
      refine ⟨g, fun {d' t x} e _ n u v => (k x).trans (?_ : Q.down _ _ = _)⟩
      obtain rfl := add_left_cancel e
      rw [← sub_eq_zero, ← _root_.map_sub, ← act_sub rfl l m n u]
      exact zero l (h _ _ (sub_mem m n) (by rw [φ.map_sub m n, v, sub_self]) a l x u)
    · exact ⟨0, fun e l m _ v => (o ⟨_, _, e, l, m, v⟩).elim⟩
  choose g ex using ex
  have k {a d b s x} (e : a + d = b) (l : b ≤ D) (m : s ∈ sec d) (t : x ∈ E.top a) := ex a b _ e l m t rfl
  have stable (A : E.Sub) {a d b s x} (e : a + d = b) (l : b ≤ D) (m' : s ∈ sec' d) (t' : x ∈ Q.image a (A.obj a)) :
      g a b s x ∈ Q.image b (A.obj b) := by
    obtain ⟨⟨s, m, rfl⟩, x, t, rfl⟩ := And.intro (φ.mem_iff.1 m') (Q.mem_image.1 t')
    exact Q.mem_image.2 ⟨_, A.act_mem e l m t, (k e l m (A.le_top _ t)).symm⟩
  let F : Graded sec' D :=
    { L := Q.K
      top a := Q.image a (E.top a)
      bot _ := ⊥
      bot_le _ := bot_le
      act := g
      act_top := stable E.whole
      act_bot := by simp +contextual
      act_one l u := by
        obtain ⟨x, t, rfl⟩ := Q.mem_image.1 u
        rw [← φ.map_one, k (add_zero _) l (SetLike.one_mem_graded sec) t, E.act_one l t]
      act_add e l i j v := by
        obtain ⟨⟨s, m, rfl⟩, ⟨t, n, rfl⟩, x, u, rfl⟩ := And.intro (φ.mem_iff.1 i) (And.intro (φ.mem_iff.1 j) (Q.mem_image.1 v))
        rw [← φ.map_add m n, k e l m u, k e l n u, k e l (add_mem m n) u, E.act_add e l m n u, _root_.map_add]
      act_mul e f l i j v := by
        obtain ⟨⟨s, m, rfl⟩, ⟨t, n, rfl⟩, x, u, rfl⟩ := And.intro (φ.mem_iff.1 i) (And.intro (φ.mem_iff.1 j) (Q.mem_image.1 v))
        have o := le_self_add.trans (f.trans_le l)
        rw [← φ.map_mul m n, k e o n u, k f l m (E.act_top e o n u), k (by rw [← f, ← e]; abel) l (SetLike.mul_mem_graded m n) u, E.act_mul e f l m n u] }
  let f (A : E.Sub) : F.Sub := ⟨fun a => Q.image a (A.obj a), fun _ => bot_le, fun a => Q.image_mono (A.le_top a), stable A⟩
  refine ⟨F, f, rfl, fun A B l a => Q.image_mono (l a), fun d s m v a l x u => ?_, Q.unit, Q.pos,
    fun A a l => (Q.rk_image (z a l)).trans (by rw [excess_of_ge₂ (A.bot_le a)]; rfl), fun A d n s ε m r a l => ?_⟩
  · obtain ⟨x, t, rfl⟩ := Q.mem_image.1 u
    exact (k rfl l m t).trans (zero l (v a l x t))
  let Φ (x : Finset (Fin n) × Unit → E.L.M) (p : Finset (Fin n) × Unit) : F.L.M := Q.cls (a + #p.1 • d) (x p)
  have size {X : E.L.Sub _} {Y : F.L.Sub _} (e : ∀ y, y ∈ Y ↔ ∃ x ∈ X, Φ x = y) : rk Y = Q.unit * exc X (chains a d n E.bot) := by
    obtain ⟨Y', u, v⟩ := Q.exists_sub (fun p => a + #p.1 • d) X
    obtain rfl : Y = Y' := Lin.Sub.ext fun y => (e y).trans (u y).symm
    exact v _ fun x => by simp only [mem_chains, ← z _ (degree_le l _), Prod.forall, Unique.forall_iff]
  have onto (y) : y ∈ chains a d n (f A).obj ↔ ∃ x ∈ chains a d n A.obj, Φ x = y := by
    simp only [mem_chains]
    refine ⟨fun t => ?_, by rintro ⟨x, t, rfl⟩ I; exact Q.mem_image.2 ⟨_, t I, rfl⟩⟩
    choose x t e using fun I => Q.mem_image.1 (t I)
    exact ⟨fun p => x p.1 p.2, t, funext fun p => congrFun (e p.1) p.2⟩
  have comm {x} (t : x ∈ chains a d n A.obj) : (f A).graded.koszul a d (fun i => φ.map d (s i)) (Φ x) = Φ (A.graded.koszul a d s x) := by
    simp only [koszul_apply]
    refine funext fun p => congrFun (?_ : _ = Q.down _ (A.graded.diff a d s (fun I i => x (I, i)) p.1)) p.2
    simp only [diff, map_sum, map_zsmul]
    exact sum_congr rfl fun c u => congrArg _ (k (degree_erase u) (degree_le l _) (m c) (A.le_top _ (mem_chains.1 t _)))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (r a l) Q.pos.le)
  have b : chains a d n (f A).graded.bot = ⊥ := bot_unique fun x t => funext fun p => congrFun (mem_chains.1 t p.1) p.2
  rw [defect_eq _ (fun i => φ.mem (m i)) l, defect_eq _ m l, b, excess_bot₂, rk_bot, size onto, excess_of_ge₂ (chains_mono A.bot_le),
    size (X := (A.graded.koszul a d s).image (chains a d n A.obj)) fun y => ?_]
  · ring
  · simp only [Lin.Map.mem_image, onto, exists_exists_and_eq_and]
    exact exists_congr fun x => and_congr_right fun t => by rw [comm t]

end SteinbergRankThree.Picard.Slices.Onto
