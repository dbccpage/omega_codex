import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.Rank

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Numbers
open CategoryTheory Function NefGradedModule RegularModule Finset
universe u
variable {M : Weights} {R : Type u} [Ring R] {ι : Type} (A : ι → NefGradedModule M R) {P : NefGradedModule M R}

@[reducible] def total : NefGradedModule M R where
  obj a := ∀ i, (A i).obj a
  act a b s := .pi fun i => (A i).act a b s ∘ₗ .proj i
  act_one _ _ := by ext; simp
  act_add h k _ := funext fun i => (A i).act_add h k _
  act_act h k _ := funext fun i => (A i).act_act h k _

@[simp] theorem total_zero (a i) : (0 : (total A).obj a) i = 0 := rfl

variable [DecidableEq ι]

@[simps] def only (s : Finset ι) : total A ⟶ total A :=
  ⟨fun _ => .pi fun i => if i ∈ s then .proj i else 0, fun _ _ => funext fun i => by by_cases i ∈ s <;> simp [*]⟩

@[simps] def out (i) : total A ⟶ A i := ⟨fun _ => .proj i, fun _ _ => rfl⟩

@[simps] def into (i) : A i ⟶ total A :=
  ⟨fun a => .single R (fun i => (A i).obj a) i, fun _ _ => funext fun j => by obtain rfl | e := eq_or_ne j i <;> simp [*]⟩

theorem only_insert {i s} (h : i ∉ s) : only A (insert i s) = out A i ≫ into A i + only A s := by
  ext a x j; obtain rfl | e := eq_or_ne j i <;> simp [*]

theorem only_empty : only A ∅ = 0 := by ext; simp
theorem only_univ [Fintype ι] : only A univ = 𝟙 _ := by ext; simp

variable [Length R] {A}

theorem good_total [Fintype ι] (h : ∀ i, (A i).Good) : (total A).Good := by
  have (s : Finset ι) : ∃ (Q : NefGradedModule M R) (u : total A ⟶ Q) (v : Q ⟶ total A), Q.Good ∧ u ≫ v = only A s := by
    induction s using Finset.induction with
    | empty => exact ⟨total Empty.elim, 0, 0, .of_subsingleton inferInstance, by simp [only_empty]⟩
    | insert i s m k =>
      obtain ⟨Q, u, v, q, e⟩ := k
      refine ⟨_, out A i ≫ inl _ _ + u ≫ inr _ _, fst _ _ ≫ into A i + snd _ _ ≫ v, (h i).prod q, ?_⟩
      rw [only_insert A m, ← e]; ext; simp
  obtain ⟨Q, u, v, q, e⟩ := this univ
  exact q.of_retract u v (e.trans (only_univ A))

variable (M R) in
structure Size extends Rank fun P : NefGradedModule M R => P.Good where
  half {P : NefGradedModule M R} {d : P ⟶ P} : P.Good → d ≫ d = 0 → (∀ a, LinearMap.ker (d.app a) ⊑ LinearMap.range (d.app a)) → toRank.size P ≤ rk d + rk d
  add {P Q N : NefGradedModule M R} {u : P ⟶ Q} {v : Q ⟶ N} : P.Good → Q.Good → N.Good → (∀ a, Injective (u.app a)) →
    (∀ a, Function.Exact (u.app a) (v.app a)) → (∀ a, Surjective (v.app a)) → toRank.size Q = toRank.size P + toRank.size N

variable (σ : Size M R)

local instance : HasSums fun P : NefGradedModule M R => P.Good := ⟨fun p q => ⟨_, isSum _ _, p.prod q⟩⟩

theorem Size.rk_only [Fintype ι] (h : ∀ i, (A i).Good) (s) : σ.rk (only A s) = ∑ i ∈ s, σ.size (A i) := by
  have g := good_total h
  induction s using Finset.induction with
  | empty => simpa [only_empty] using σ.rk_zero g g
  | insert i s m k =>
    have e : into A i ≫ out A i = 𝟙 _ := by ext; simp
    rw [only_insert A m, sum_insert m, ← k, σ.rk_add g g (out A i ≫ into A i) (out A i ≫ into A i) (by simp [reassoc_of% e]) (by simp [reassoc_of% e])]
    · exact congrArg (· + _) (le_antisymm (σ.le_of_eq g g (h i) (h i) (out A i) (into A i) (by simp))
        (σ.le_of_eq (h i) (h i) g g (into A i) (out A i) (by simp [e])))
    · ext a x j; by_cases o : j ∈ s; exacts [by simp [o, ne_of_mem_of_not_mem o m], by simp [o]]
    · ext; simp [m]

theorem Size.euler (p : P.Good) {n} {s : Fin n → M.S} {μ : M.nef} (h : M.IsNet μ s) :
    ∑ k ∈ range (n + 1), (-1) ^ (n - k) * n.choose k * σ.size (P.shift (k • μ)) = 0 := by
  let A (I : Finset (Fin n)) := P.shift (#I • μ)
  have a (I) : (A I).Good := p.shift _
  have g := good_total a
  have t (a) : IsTower (fun I => #I • μ + a) s := ⟨a, μ, h, by simp [add_comm]⟩
  let d : total A ⟶ total A := ⟨fun a => kos P (fun I => #I • μ + a) s, fun {a b r} m x => funext fun I => by
    refine (kos_apply ..).trans (Eq.trans ?_ (congrArg (P.act _ _ r) (kos_apply (w := fun I => #I • μ + a) x I)).symm)
    rw [map_sum]
    exact sum_congr rfl fun i o => by rw [map_zsmul]; exact congrArg _ (P.act_comm ((t a).fits o) (by simpa using m) (by abel) _)⟩
  have ap (a x I) : d.app a x I = _ := kos_apply (P := P) (w := fun I => #I • μ + a) x I
  have z : d ≫ d = 0 := hom_ext fun a => Fits.kos_kos (t a).fits
  have l (E : Finset _) (e : ∀ I, ∀ i ∈ I, I.erase i ∈ E ↔ I ∉ E) : σ.rk d ≤ σ.rk (only A E) := by
    have : d ≫ only A E + only A E ≫ d = d := hom_ext fun a x => funext fun I => by
      have o (x I) : (only A E).app a x I = if I ∈ E then x I else 0 := by by_cases I ∈ E <;> simp [*]
      show (only A E).app a (d.app a x) I + d.app a ((only A E).app a x) I = _
      rw [o]; split_ifs with m
      · rw [add_eq_left, ap]; exact sum_eq_zero fun i k => by rw [o, ite_eq_right (by simp [e I i k, m])]; exact (congrArg _ (map_zero _)).trans (smul_zero _)
      · rw [zero_add, ap, ap]; exact sum_congr rfl fun i k => by rw [o, ite_eq_left ((e I i k).2 m)]
    have f := σ.frobenius g g g g d (only A E) d
    rw [show d ≫ only A E ≫ d = 0 by simpa [z] using this =≫ d, σ.rk_zero g g, zero_add] at f
    exact (congrArg σ.rk this).ge.trans ((σ.add_le g g ..).trans f)
  let E : Finset (Finset (Fin n)) := {I | Even (n - #I)}
  have e (I i) (m : i ∈ I) : Finset.erase I i ∈ E ↔ I ∉ E := by
    have := card_erase_add_one m
    have := card_finset_fin_le I
    simp only [E, mem_filter_univ, Nat.even_iff]; omega
  have u := l E e
  have v := l Eᶜ fun I i m => by simp [e I i m]
  have w := σ.half g z fun a => p.regular.tower (t a)
  rw [Rank.size, ← only_univ] at w
  rw [σ.rk_only a] at u v w
  rw [← sum_add_sum_compl E] at w
  have : ∑ I, (-1) ^ (n - #I) * σ.size (A I) = ∑ I ∈ E, σ.size (A I) + ∑ I ∈ Eᶜ, -σ.size (A I) := by
    rw [← sum_add_sum_compl E]; congr 1 <;> refine sum_congr rfl fun I m => ?_ <;> simp [E] at m <;> simp [m.neg_one_pow]
  rw [sum_neg_distrib, ← powerset_univ, sum_powerset_apply_card fun k => (-1) ^ (n - k) * σ.size (P.shift (k • μ))] at this
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm (Nat.cast _)] at this
  simp only [mul_assoc]; linarith

end SteinbergRankThree.Bundles.Curves.Numbers
