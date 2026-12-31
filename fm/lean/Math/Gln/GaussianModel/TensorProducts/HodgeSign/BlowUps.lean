import Gln.GaussianModel.AllRanks.HodgeSign.BlowUpCycles

noncomputable section
namespace GaussianTensorProducts.Sign
open Grand Grand.Sign Nullity Finset Filter

variable {U J : Type} [AddCommGroup U] [Fintype J]

def Summand (H D L : Val U → ℝ) : Prop := IsPolytope L ∧ ∃ R, IsPolytope R ∧ (∀ G, L G + R G ≤ H G) ∧ ∀ G, D G ≠ 0 → L G + R G = H G

variable {N : Nullity U} (rich : N.HasGenericMembers) {H : Val U → ℝ} {k : ℕ}
include rich

theorem exists_cycles {D : J → Val U → ℝ} {L : J → Fin k → Val U → ℝ} {T : Set N.Ring} (fin : T.Finite) (h : IsPolytope H) (d : ∀ j, IsEffective (D j))
    (d' : ∀ j, IsPolytope (H - D j)) (loc : ∀ j i, Summand H (D j) (L j i)) (mem : ∀ j, ∏ i, N.cl (L j i) ∈ T)
    (dim : ∀ j, ∀ m ∈ T, (∏ i, N.cl (L j i)) * m ∈ N.nullOn {G | D j G ≠ 0}) :
    ∃ A : J → Val U → ℝ, (∀ j, IsToric (A j)) ∧ (∀ j, IsPolytope (H - A j)) ∧ (∀ᶠ G in N.places, ∀ j, 0 ≤ A j G) ∧
      (∀ j, (N.cl (D j) - N.cl (A j)) * ∏ i, (N.cl (L j i) - N.cl (A j)) = 0) ∧ (∀ j, ∀ m ∈ T, m ∈ N.nullOn {G | A j G ≠ 0}) ∧
      Pairwise fun a b => ∀ᶠ G in N.places, A a G ≠ 0 → A b G = 0 := by
  choose p R r le eq using loc
  have := fin.to_subtype
  obtain ⟨l, _, pos, null⟩ := rich.members' fun j : J × Fin k => p j.1 j.2
  have one (j : J × T) := null (j.1, ·) (Prod.mk_right_injective _) (.ne (d j.1).toric .fun_zero) (dim j.1 _ j.2.2)
  have two (j : {j : J × J // j.1 ≠ j.2}) := null (Sum.elim (j.1.1, ·) (j.1.2, ·)) (by simp [Function.Injective, j.2, j.2.symm]) (x := 1)
    (.ne (d j.1.1).toric .fun_zero) (by simpa using dim j.1.1 _ (mem j.1.2))
  obtain ⟨u, pos, one, two⟩ := (pos.and ((eventually_all.2 one).and (eventually_all.2 two))).exists
  let F (j) : Fin (k + 1) → Val U → ℝ := Fin.cons (D j) fun i G => L j i G - G (u (j, i))
  have t (j) : ∀ i, IsToric (F j i) := Fin.cases (d j).toric fun i => ((p j i).sub_unit _).toric
  let F' (j) : Fin (k + 1) → Val U → ℝ := Fin.cons (D j) fun i G => H G - (R j i G + G (u (j, i)))
  have t' (j) : ∀ i, IsToric (F' j i) := Fin.cases (d j).toric fun i => h.toric.sub ((r j i).add (isPolytope_unit _)).toric
  replace pos := pos.mono fun G h j => (Fin.cases ((d j).nonneg G) fun i => h (j, i) : ∀ i, 0 ≤ F j i G)
  have same : ∀ᶠ G in N.places, ∀ j, least (F' j) G = least (F j) G := pos.mono fun G h j => by
    have l : ∀ i, F j i G ≤ F' j i G := Fin.cases le_rfl fun i => by simp only [F, F', Fin.cons_succ]; linarith [le j i G]
    obtain z | n := eq_or_ne (D j G) 0
    · exact (le_antisymm ((least_le _ 0 G).trans z.le) (least_pos fun i => (h j i).trans (l i)).1).trans
        (le_antisymm (least_pos (h j)).1 ((least_le _ 0 G).trans z.le))
    · exact inf'_congr _ rfl (Fin.cases (fun _ => rfl) fun i _ => by simp only [F, F', Fin.cons_succ]; linarith [eq j i G n])
  replace pos := (pos.and same).mono fun G h j => h.2 j ▸ least_pos (h.1 j)
  have rest (j) (i : Fin k) : IsPolytope (H - F' j i.succ) := by
    convert (r j i).add (isPolytope_unit (u (j, i))) using 1
    exact sub_sub_cancel ..
  refine ⟨fun j => least (F' j), fun j => isToric_least (t' j), fun j => isPolytope_sub_least (Fin.cases (d' j) (rest j)),
    pos.mono fun G h j => (h j).1, fun j => ?_, fun j m n => nullOn_subset (one (j, ⟨m, n⟩)) ?_, fun a b n => ?_⟩
  · rw [Nullity.cl_congr (isToric_least (t' j)) (isToric_least (t j)) (same.mono fun _ h => h j)]
    simpa only [Fin.prod_univ_succ, F, Fin.cons_zero, Fin.cons_succ, cl_sub_unit (p j _).toric] using prod_sub_least (N := N) (t j)
  · exact pos.mono fun G h n => ⟨((h j).2 n 0).ne', fun i => (h j).2 n i.succ⟩
  · exact ((one_mem_nullOn.1 (two ⟨(a, b), n⟩)).and pos).mono fun G h x => by_contra fun y =>
      h.1 ⟨((h.2 a).2 x 0).ne', Sum.forall.2 ⟨fun i => (h.2 a).2 x i.succ, fun i => (h.2 b).2 y i.succ⟩⟩

theorem exists_exceptional {D : J → Val U → ℝ} {L : J → Fin k → Val U → ℝ} {T : Set N.Ring} (fin : T.Finite) (h : IsPolytope H)
    (d : ∀ j, IsEffective (D j)) (d' : ∀ j, IsPolytope (H - D j)) (loc : ∀ j i, Summand H (D j) (L j i))
    (mem : ∀ j, ∏ i, N.cl (L j i) ∈ T) (dim : ∀ j, ∀ m ∈ T, (∏ i, N.cl (L j i)) * m ∈ N.nullOn {G | D j G ≠ 0}) (z : Bool → U) :
    ∃ e : Bool × J → N.Ring, (Pairwise fun a b => e a * e b = 0) ∧ (∀ b, e b * N.cl (poles (z b.1)) = 0) ∧ (∀ b, ∀ m ∈ T, e b * m = 0) ∧
      (∀ b, e b * ((N.cl (D b.2) - e b) * ∏ i, (N.cl (L b.2 i) - e b)) = N.cl (poles (z b.1)) * (N.cl (D b.2) * ∏ i, N.cl (L b.2 i))) ∧
      ∀ s (t : Finset J), N.cl H + ∑ j ∈ t, (N.cl (poles (z s)) - e (s, j)) ∈ N.cone := by
  obtain ⟨A, t, a, pos, rel, null, orth⟩ := exists_cycles (J := Bool × J) rich fin h (d ·.2) (d' ·.2) (loc ·.2) (mem ·.2) (dim ·.2)
  choose F f sub apart quad room using fun s => rich.exists_fibres h (fun j => t (s, j)) (fun _ => a _) (pos.mono fun _ h _ => h _) (z s)
  refine ⟨fun b => N.cl (F b.1 b.2), fun a b n => cl_mul_cl (f _ _) ?_, fun _ => apart _ _,
    fun b m n => cl_mul (nullOn_subset (null b m n) ((sub b.1).mono fun _ h => h b.2)), fun ⟨s, j⟩ => ?_, room⟩
  · filter_upwards [orth n, sub a.1, sub b.1] with G o x y n using by_contra fun m => y _ m (o (x _ n))
  · have shift (a b : N.Ring) : a - b ∣ (N.cl (D j) - a) * ∏ i, (N.cl (L j i) - a) - (N.cl (D j) - b) * ∏ i, (N.cl (L j i) - b) :=
      dvd_mul_sub_mul ⟨-1, by ring⟩ (dvd_prod_sub fun _ => ⟨-1, by ring⟩)
    obtain ⟨u, x⟩ := shift (N.cl (A (s, j))) (N.cl (F s j))
    obtain ⟨v, y⟩ := shift (N.cl (F s j)) 0
    simp only [sub_zero] at y
    linear_combination (N.cl (poles (z s)) - N.cl (F s j)) * (x - rel (s, j)) + u * quad s j + N.cl (poles (z s)) * y + v * apart s j

end GaussianTensorProducts.Sign
