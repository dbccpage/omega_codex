import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ExpressionWeight

namespace SteinbergRankThree.Surface
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {K : Lin} [Tensor K] [Complete K] {G : HaarGroup} {P J : Type} [Fintype J] [MulAction G P] (S : Surface K G P) {T : Frame K G P}
  {α : Profile G} {R : Set Site} {δ : ℝ}

theorem eventually_excess_kernel (f : S.Fits T α) (Q y) (p : 0 < δ) : ∀ᶠ x in S.generic, exc Q (T.K y α) ≤ exc Q (T.K x α) + δ := by
  have t := S.tendsto_excess₂ (fun _ : Unit => f) (.pi fun _ => Q)
  simp only [Frame.block, excess_pi₂, Fintype.sum_unique] at t
  have b := le_ciSup (f := fun x => exc (T.K x α) Q) ⟨_, Set.forall_mem_range.2 fun _ => excess_mono₃ le_top le_rfl⟩ y
  filter_upwards [t.eventually_const_lt (sub_lt_self _ p)] with x h
  rw [excess_swap₂ _ Q, excess_swap₂ _ Q, S.rk_K f, S.rk_K f]; linarith

theorem abs_excess_inf_sub_le {N Q M C I Z : K.Sub Unit} (n : Indep N (C.prod Z)) (q : Indep Q (C.prod Z)) (i : I ≤ M ⊓ C) (l : N ≤ M)
    (a : rk (N ⊓ Q) ≤ δ) (b : exc M (Q ⊔ N) ≤ δ) : |exc ((I ⊔ N ⊓ C) ⊓ (Q ⊓ C)) Z - exc I (N ⊔ Z)| ≤ δ := by
  have c {X : K.Sub Unit} (h : Indep X (C.prod Z)) : Indep X C ∧ Indep X Z := by
    obtain ⟨S, x, y⟩ := h
    exact ⟨⟨S, x, by simpa using Class.map (f := .fst) _ y⟩, S, x, by simpa using Class.map (f := .snd) _ y⟩
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add]
  constructor
  · refine (excess_triangle₄ _ ((N ⊔ Z) ⊓ (Q ⊔ Z)) _).trans (add_le_add ?_ ?_)
    · refine (excess_inf_inf ..).trans ?_
      rw [excess_eq_zero₂.2 (le_sup_of_le_left inf_le_left : Q ⊓ C ≤ Q ⊔ Z), add_zero]
      exact (excess_sup_le₂ ..).trans (by rw [excess_eq_zero₂.2 (le_sup_of_le_left inf_le_left : N ⊓ C ≤ N ⊔ Z), add_zero])
    · have := inf_sup_pow (c n).2 (c q).2
      simp only [Lin.Sub.pow_unit] at this
      exact this ▸ (excess_sup_le₂ ..).trans (by simpa using (excess_le_rk₂ ..).trans a)
  · refine (excess_triangle₄ _ ((I ⊔ N ⊓ C) ⊓ (Q ⊓ C) ⊔ N ⊓ C) _).trans (add_le_add ?_ ?_)
    · rw [inf_sup_assoc_of_le _ le_sup_right, ← (c q).1.sup_inf (c n).1]
      refine (excess_inf_le₂ ..).trans ?_
      rw [excess_eq_zero₂.2 le_sup_left, zero_add]
      exact (excess_mono₃ i le_rfl).trans ((excess_inf_right_le ..).trans b)
    · rw [sup_comm N]
      exact (excess_sup_sup ..).trans (by rw [excess_eq_zero₂.2 (inf_le_left : N ⊓ C ≤ N), add_zero])

theorem exists_excess_difference_approx [IsRich K] (f : S.Fits T α) (r : R.Countable) (d : Disjoint T.sites R) {C : Option J → K.Sub Unit}
    (c : ∀ a, On (T.sites ∪ R)ᶜ (C a)) (n : 0 < T.unit * α.area * rk (C none)) {X} (l : X ≤ pi fun a => T.space ⊓ C a) {Y : J → K.Sub Unit}
    (y : ∀ a, On R (Y a)) (p : 0 < δ) : ∃ I, S.Built T.width α I ((∑ a, rk (C a)) / rk (C none)) ∧ ∀ᶠ x in S.generic, ∀ Z, On R Z →
      |T.unit * α.area * rk (C none) * exc (I x) Z -
        (exc X (pi fun a => T.K x α ⊔ a.elim Z Y) - exc X (pi fun a => T.K x α ⊔ a.elim ⊤ Y))| ≤ δ := by
  obtain ⟨x₀⟩ := S.nonempty
  obtain ⟨U, u, ox, oc, tu, ru⟩ := Site.exists_large <| (eventually_on X).and <| (eventually_all.2 fun a => eventually_on (C a)).and <|
    (Site.eventually_subset T.countable).and (Site.eventually_subset r)
  obtain ⟨Q, V, v, uv, oq, ql, qr, qk⟩ : ∃ (Q : K.Sub Unit) (V : Set Site), V.Countable ∧ Disjoint U V ∧ On (T.sites ∪ V) Q ∧ Q ≤ T.space ∧
      rk Q = T.unit * α.area ∧ Q ⊓ T.K x₀ α = ⊥ := by
    obtain ⟨Q, -, a, b, -, e⟩ := rich_top.exists_compl_in (X := T.K x₀ α) (N := T.space) auxiliaryOperator_top trivial
    obtain ⟨g, V, h, v, -, i, o⟩ := exists_perm_fresh T.countable u Q
    refine ⟨_, V, v, i, o, On.fixed T.on_space h ▸ by simpa, by simpa [S.exc_K f] using e, ?_⟩
    rw [← On.fixed (T.on_K ..) h, inf_comm]; simpa using congr(perm g $b)
  have c₀ := c none; have o₀ := oc none
  have ind {N : K.Sub Unit} {Z : K.Sub Unit} (o : On (T.sites ∪ V) N) (z : On R Z) : Indep N ((C none).prod Z) :=
    On.indep_compl o (Class.prod _ (On.mono (On.inter c₀ o₀) (by grind)) (On.mono z (by grind)))
  have e : rk (Q ⊓ C none) = T.unit * α.area * rk (C none) := by rw [Indep.rk_inf (On.indep_compl oq (On.mono (On.inter c₀ o₀) (by grind))), qr]
  obtain ⟨k, kd⟩ := exists_cancel (S := (U ∪ V) \ R) (E' := ⊥) (E := Q ⊓ C none) (bot_lt_iff_ne_bot.2 fun h => by simp [← e, h] at n)
    ((u.union v).mono Set.sdiff_subset) (Class.bot _) (Class.inf _ (On.mono oq (by grind)) (On.mono (On.inter c₀ o₀) (by grind))) u
  let sol (x) := X ⊓ pi fun a => T.K x α ⊔ a.elim ⊤ Y
  have cut (a) : S.Built T.width α (fun x => T.K x α ⊓ C a) (rk (C a) * (T.unit * α.area)) := by
    simpa using (Built.kernel f rfl).cut (T.on_K · α) (C := C a) (On.mono (c a) (by simp))
  have b : S.Built T.width α sol ((∑ a : J, rk (C a)) * (T.unit * α.area)) := by
    refine ((Built.const X).inf <| .pi (B := fun a x => T.K x α ⊓ C a ⊔ a.elim ⊤ Y) (μ := (·.elim 0 fun a => rk (C a) * (T.unit * α.area))) ?_).congr
      (fun x => le_antisymm (by dsimp only [sol]; gcongr; exact inf_le_left) (le_inf inf_le_left ?_)) (by simp [sum_mul])
    · rintro (_ | a)
      exacts [by simpa using Built.const ⊤, by simpa using (cut a).sup (.const (Y a))]
    refine (inf_le_inf_right _ l).trans ?_
    rw [← pi_inf]; refine Lin.Sub.pi_mono fun a => ?_
    obtain _ | a := a
    · simp
    have := inf_sup_pow (On.indep (T.on_K x α) (y a) d) (On.indep (c a) (y a) (by grind))
    simp only [Lin.Sub.pow_unit] at this
    exact le_trans (le_inf inf_le_right (inf_le_of_left_le (le_sup_of_le_left inf_le_right))) this.ge
  have o (x) : On k.newᶜ ((sol x).map (.pull (none, ·)) ⊔ T.K x α ⊓ C none) := by
    have t := On.mono (T.on_K x α) tu
    refine On.mono (Class.sup _ (Class.map _ (Class.inf _ ox (Class.pi _ fun a => Class.sup _ t ?_))) (Class.inf _ t o₀)) kd.subset_compl_left
    cases a; exacts [Class.top _, On.mono (y _) ru]
  refine ⟨_, (((b.map _).sup (cut none)).down k o).mono (le_of_eq ?_), ?_⟩
  · rw [e, ← add_mul, mul_comm, mul_div_mul_left _ _ (left_ne_zero_of_mul n.ne'), Fintype.sum_option, add_comm]
  filter_upwards [S.eventually_excess_kernel f Q x₀ p] with x h Z z
  rw [excess_eq_rank_sub_rank_inf₂ Q (T.K x₀ α), qk, rk_bot, sub_zero] at h
  rw [k.excess_down_left_eq_div (o x) (On.mono z (by grind)), e, rk_bot, sub_zero, mul_div_cancel₀ _ n.ne']
  convert abs_excess_inf_sub_le (I := (sol x).map (.pull (none, ·))) (δ := δ) (ind (On.mono (T.on_K x α) (by simp)) z) (ind oq z) ?_ (T.K_le ..) ?_ ?_ using 3
  · simp
  · rw [← Generation.excess_comap₇, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_sub_sub_cancel_left]
    congr 2; ext; simp [sol, Option.forall]; tauto
  · exact Lin.Sub.map_le_iff.2 fun v m => by simpa using Lin.Sub.mem_pi.1 (l (Lin.Sub.mem_inf.1 m).1) none
  · rw [excess_eq_rank_sub_rank_inf₂, inf_comm] at h; linarith
  · rw [excess_of_ge₂ (sup_le ql (T.K_le ..)), T.rk_space]; rw [exc, S.rk_K f] at h; linarith

end SteinbergRankThree.Surface
