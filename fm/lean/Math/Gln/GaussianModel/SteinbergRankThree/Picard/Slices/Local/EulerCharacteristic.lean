import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.HomogeneousOperators

namespace SteinbergRankThree.Picard.Local.Pieces
open GaussianFoundations Lin.Sub Finset

variable {L : Lin} {G V : Type} [AddCommGroup G] [AddCommGroup V] {P : Pieces L G} {n : ℕ} (φ : Fin n → AddMonoid.End P.All) (d : Fin n → G)

def δ (v : Finset (Fin n) → P.All) (I : Finset (Fin n)) : P.All := ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • φ c (v (I.erase c))

def Reps (v : Finset (Fin n) → P.All) (x : Finset (Fin n) × Unit → L.M) : Prop := ∀ I, Rep (v I (∑ i ∈ I, d i)) fun i => x (I, i)

theorem exists_reps (v : Finset (Fin n) → P.All) : ∃ x, Reps d v x := by
  choose x h using fun I => exists_rep (v I (∑ i ∈ I, d i)); exact ⟨fun p => x p.1 p.2, h⟩

variable {φ d}

theorem exists_homogeneous_reps_of_mem_top {x : Finset (Fin n) × Unit → L.M} (h : ∀ I, (fun i => x (I, i)) ∈ P.top (∑ i ∈ I, d i)) :
    ∃ v : _ → P.All, Reps d v x ∧ ∀ I a, a ≠ ∑ i ∈ I, d i → v I a = 0 := by
  classical
  choose m h using fun I => exists_of_mem (h I)
  exact ⟨fun I => Pi.single _ (m I), fun I => by simpa using h I, fun _ _ h => Pi.single_eq_of_ne h _⟩

variable (h : ∀ c, HasDeg (φ c) (d c))
include h

theorem δ_congr {v w : Finset (Fin n) → P.All} {I : Finset (Fin n)}
    (e : ∀ c ∈ I, v (I.erase c) (∑ i ∈ I.erase c, d i) = w (I.erase c) (∑ i ∈ I.erase c, d i)) :
    δ φ v I (∑ i ∈ I, d i) = δ φ w I (∑ i ∈ I, d i) := by
  simp only [δ, Finset.sum_apply, Pi.smul_apply]
  exact sum_congr rfl fun c m => by rw [(h c).congr (sum_erase_add I d m) (e c m)]

theorem exists_rel : ∃ R : L.Sub _, ∀ v x z, Reps d v x → (R.Rel x z ↔ Reps d (δ φ v) z) := by
  have k (I J : Finset (Fin n)) (l : J ⊆ I) : ∃ R : L.Sub (_ ⊕ Unit), ∀ v x z, Reps d v x →
      (R.Rel x z ↔ Rep ((∑ c ∈ J, (-1 : ℤ) ^ #(I.filter (· < c)) • φ c (v (I.erase c))) (∑ i ∈ I, d i)) z) := by
    induction J using Finset.cons_induction with
    | empty => exact ⟨(P.bot (∑ i ∈ I, d i)).comap .snd, fun _ _ _ _ => by simp [rep_zero]⟩
    | cons c J _ k =>
      rw [cons_subset] at l
      obtain ⟨R, k⟩ := k l.2; obtain ⟨S, s⟩ := h c _ _ (sum_erase_add I d l.1)
      set ε := (-1 : ℤ) ^ #(I.filter (· < c))
      refine ⟨((ε • (1 : L.Map Unit Unit)).copair 1).graph.relComp ((S.relProd R).relComp (relOfMat (.pair (.pull (I.erase c, ·)) 1))),
        fun v x z r => ?_⟩
      rw [sum_cons, Pi.add_apply, Pi.smul_apply]
      simp only [rel_relComp, rel_relOfMat, exists_eq_left', rel_relProd, Mat.pair_app, Sum.elim_inl, Sum.elim_inr, Mat.one_app, Mat.pull_app,
        k v x _ r, s _ _ _ (r _), Lin.Map.rel_graph, Lin.Map.copair_apply, Lin.Map.zsmul_apply, Lin.Map.one_apply]
      refine ⟨fun ⟨u, m, e⟩ => e ▸ (m.1.zsmul ε).add m.2, fun m => ?_⟩
      obtain ⟨u, q⟩ := exists_rep (φ c (v (I.erase c)) (∑ i ∈ I, d i))
      have t := m.sub (q.zsmul ε); rw [add_sub_cancel_left] at t
      exact ⟨Sum.elim u (z - ε • u), ⟨q, t⟩, add_sub_cancel (ε • u) z⟩
  choose R k using fun I => k I I subset_rfl
  refine ⟨inter fun I => (R I).comap (.prod 1 (.pull (I, ·))), fun v x z r => Lin.Sub.mem_inter.trans (forall_congr' fun I => ?_)⟩
  exact rel_comap_prod.trans (by rw [Mat.one_app, Mat.pull_app]; exact k I v x _ r)

theorem euler (r : Size L V) (exact : ∀ v, δ φ v = 0 ↔ ∃ w, δ φ w = v) :
    ∑ I : Finset (Fin n), (-1 : ℤ) ^ #I • (r.rk (P.top (∑ i ∈ I, d i)) - r.rk (P.bot (∑ i ∈ I, d i))) = 0 := by
  obtain ⟨R, k⟩ := exists_rel h
  let T (p : ℕ) : L.Sub (Finset (Fin n) × Unit) := .pi fun I => if #I % 2 = p then P.top (∑ i ∈ I, d i) else P.bot (∑ i ∈ I, d i)
  have top {p x} (m : x ∈ T p) (I) : (fun i => x (I, i)) ∈ P.top (∑ i ∈ I, d i) := by
    have m := Lin.Sub.mem_pi.1 m I; split_ifs at m; exacts [m, P.le _ m]
  have mem {p v x} (q : P.Reps d v x) : x ∈ T p ↔ ∀ I, #I % 2 ≠ p → v I (∑ i ∈ I, d i) = 0 :=
    Lin.Sub.mem_pi.trans (forall_congr' fun I => by split_ifs with e <;> simp [e, (q I).mem, (q I).eq_zero])
  have zero : P.Reps d 0 0 := fun _ => .zero
  have δ₀ : δ φ 0 = 0 := funext fun _ => by simp [δ]
  have card {I : Finset (Fin n)} {c} (m : c ∈ I) := card_erase_add_one m
  let S p := (T p).comap .fst ⊓ R
  have dom p : (S p).map .fst = T p := by
    ext x; simp only [S, mem_map_fst, rel_inf, rel_comap_fst, exists_and_left, and_iff_left_iff_imp]; intro m
    obtain ⟨v, q, -⟩ := exists_homogeneous_reps_of_mem_top (top m)
    exact (exists_reps d _).imp fun z => (k v x z q).2
  have ind p : (S p).comap .inr = R.comap .inr := by ext z; simp [← relImage_bot, S]
  have ran p q (e : p + q = 1) : (S p).map .snd = (S q).comap .inl := by
    ext z; simp only [S, mem_map_snd, ← relPreimage_bot, mem_relPreimage, Lin.Sub.mem_bot, exists_eq_left, rel_inf, rel_comap_fst]
    refine ⟨fun ⟨x, m, l⟩ => ?_, fun ⟨m, l⟩ => ?_⟩ <;> obtain ⟨v, s, hom⟩ := exists_homogeneous_reps_of_mem_top (top m) <;> rw [k _ _ _ s] at l <;> rw [mem s] at m
    · rw [k _ _ _ l, mem l, (exact _).2 ⟨v, rfl⟩]; refine ⟨fun I ne => ?_, zero⟩
      rw [δ_congr h (w := 0) fun c i => m _ (by have := card i; omega), δ₀]; rfl
    · obtain ⟨w, rfl⟩ := (exact v).1 <| funext fun I => funext fun a => by
        obtain rfl | ne := eq_or_ne a (∑ i ∈ I, d i)
        · exact (l I).unique .zero
        · rw [δ, Finset.sum_apply]; refine sum_eq_zero fun c i => ?_
          rw [Pi.smul_apply, (h c).eq_zero (sub_add_cancel a _) (hom _ _ (by rwa [Ne, sub_eq_iff_eq_add, sum_erase_add I d i])), smul_zero]
      obtain ⟨x, t⟩ := exists_reps d fun I => if #I % 2 = p then w I else 0
      refine ⟨x, (mem t).2 fun I ne => by simp [ne], (k _ _ _ t).2 fun I => ?_⟩
      by_cases o : #I % 2 = q
      · rw [δ_congr h (w := w) fun c i => by rw [ite_eq_left (by have := card i; omega)]]; exact s I
      · rw [δ_congr h (w := 0) fun c i => by rw [ite_eq_right (by have := card i; omega)]; rfl, δ₀]; simpa only [m I o, Pi.zero_apply] using s I
  have a := r.rel (S 0); have b := r.rel (S 1)
  rw [dom, ind, ran 0 1 rfl] at a; rw [dom, ind, ran 1 0 rfl] at b
  have e := sub_eq_zero.2 (add_right_cancel (a.trans ((add_comm ..).trans b.symm)))
  rw [r.pi, r.pi, ← sum_sub_distrib] at e
  refine (sum_congr rfl fun I _ => ?_).trans e
  rw [neg_one_pow_eq_pow_mod_two]; obtain o | o := Nat.mod_two_eq_zero_or_one #I <;> simp [o]

end SteinbergRankThree.Picard.Local.Pieces
