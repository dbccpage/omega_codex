import Gln.GaussianModel.MaassForms.Line.Interpolation.Existence

noncomputable section
namespace Maass.Frame
open GaussianFoundations Finset Filter Line Topology
variable {k : Lin} [Tensor k] {G G' : HaarGroup} {P P' : Type} [MulAction G P] [LocallyFree G P] [MulAction G' P'] [LocallyFree G' P']
  {T : Frame k G P} {T' : Frame k G' P'} {α : Profile G} {α' : Profile G'} {l : Filter P} {l' : Filter P'} {A : P → k.Sub Unit}
  {A' : P' → k.Sub Unit} {a δ : ℝ} {S S' Y Y' : k.Sub Unit} {n n' : ℕ}

theorem pairKernel_eq_bot (d : Disjoint T.sites T'.sites) {x : ℕ → P} {y : ℕ → ℕ → P'} (e : T.width = n * α.mass) (e' : T'.width = n' * α'.mass)
    (l : IsList α n x) (l' : ∀ i, IsList α' n' (y i)) : T.pairKernel T' α α' (fun p : Fin n × Fin n' => (x p.1, y p.1 p.2)) = ⊥ := by
  set Z := T.pairKernel T' α α' fun p : Fin n × Fin n' => (x p.1, y p.1 p.2)
  have a : Z ≤ T.K 0 ⊓ T'.K 0 := inf_le_left
  have b (p : Fin n × Fin n') : Z ≤ T.K (α.about (x p.1)) ⊔ T'.K (α'.about (y p.1 p.2)) := Finset.le_inf_iff.1 (inf_le_right : Z ≤ _) p (mem_univ p)
  clear_value Z
  rw [eq_bot_iff, ← inf_K_eq_bot T l (by simp [e])]
  refine le_inf (a.trans inf_le_left) (Finset.le_inf fun i m => excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg _ _)))
  refine (excess_le_sum_of_pairwiseDisjoint T' (l' i) (by simp [e']) (a.trans inf_le_right) (On.compl (T.on_K _) d.symm)).trans (sum_eq_zero fun j m' => ?_).le
  rw [excess_eq_zero₂, sup_comm]; exact b (⟨i, mem_range.1 m⟩, ⟨j, mem_range.1 m'⟩)

theorem excess_pair_le₂ (d : Disjoint T.sites T'.sites) (E : Divisor G P) (E' : Divisor G' P') (l : S ≤ T.K 0) (l' : S' ≤ T'.K 0)
    (s : On T'.sitesᶜ S) (s' : On T.sitesᶜ S') (y : On T.sitesᶜ Y) (y' : On T'.sitesᶜ Y) :
    exc (T'.K 0 ⊓ S ⊔ T.K 0 ⊓ S') (T.K E ⊔ T'.K E') ≤ T'.unit * E'.mass * exc S (T.K E ⊔ Y) + T.unit * E.mass * exc S' (T'.K E' ⊔ Y) +
      T.unit * E.mass * (T'.unit * E'.mass * rk Y) := by
  have t E := On.compl (T.on_K E) d.symm
  have t' E := On.compl (T'.on_K E) d
  set Z := T'.K 0 ⊓ S ⊔ T.K 0 ⊓ S'
  have z : Z ≤ T'.K 0 := sup_le inf_le_left (inf_le_right.trans l')
  have a := excess_mark_le₂ T (S := Z) (Y := T'.K E' ⊔ T'.K 0 ⊓ Y) E (sup_le (inf_le_right.trans l) inf_le_left) (by in_class) (t' E')
  have b : exc (T'.K E' ⊔ T'.K 0 ⊓ Y) (T'.K E') ≤ T'.unit * E'.mass * rk Y := by
    have := excess_product₂ (T'.on_K 0) (T'.on_K E') y' (Class.bot _)
    rw [sup_bot_eq, excess_bot₂] at this
    linarith [excess_sup_le₂ (T'.K E') (T'.K 0 ⊓ Y) (T'.K E'), excess_self₃ (T'.K E'), mul_le_mul_of_nonneg_right (excess_kernel_le_mass₂ T' E') (rk_nonneg Y)]
  have c := excess_inf_mark_le T (S := Z) (Y' := T'.K E' ⊔ Y) E (t' 0) (by in_class)
  rw [inf_of_le_left z, sup_inf_assoc_of_le _ (K_le T' E'), inf_comm Y] at c
  have e := excess_sup_le₂ (T'.K 0 ⊓ S) (T.K 0 ⊓ S') (T.K E ⊔ (T'.K E' ⊔ Y))
  rw [excess_product₂ (T.on_K 0) (T.on_K E) s' (by in_class)] at e
  nth_rw 2 [sup_left_comm] at e
  rw [excess_product₂ (T'.on_K 0) (T'.on_K E') s (by in_class)] at e
  linarith [mul_le_mul_of_nonneg_right (excess_kernel_le_mass₂ T' E') (exc_nonneg S (T.K E ⊔ Y)), mul_le_mul_of_nonneg_right (excess_kernel_le_mass₂ T E) (exc_nonneg S' (T'.K E' ⊔ Y)),
    mul_le_mul_of_nonneg_left b (mul_nonneg T.unit_pos.le E.mass_nonneg)]

variable {𝒩 : P → Filter P} {𝒩' : P' → Filter P'} {𝓕 : Filter (P × P')}

theorem Interpolates.constant_aux (h : T.Interpolates α l A a δ S) (h' : T'.Interpolates α' l' A' a δ S') (p : 0 < δ)
    (d : Disjoint T.sites T'.sites) (s : On T'.sitesᶜ S) (s' : On T.sitesᶜ S') (o : ∀ᶠ x in l, On T'.sitesᶜ (A x))
    (o' : ∀ᶠ x in l', On T.sitesᶜ (A' x)) (c : T.Semicontinuous T' α α' 𝒩 𝒩') (f : 𝓕 ≤ l ×ˢ l') (near : ∀ᶠ q in 𝓕, exc (A' q.2) (A q.1) ≤ δ)
    (adh : ∃ᶠ x in Maass.far G P, ∃ᶠ x' in Maass.far G' P', (𝒩 x ×ˢ 𝒩' x' ⊓ 𝓕).NeBot) :
    ∀ᶠ x' in l', exc S (A' x') ≤ 8 * δ * (T.unit * T.width) := by
  obtain ⟨n, -, m, e⟩ := h.exists_nat
  obtain ⟨n', -, m', e'⟩ := h'.exists_nat
  obtain ⟨x, adh, lx⟩ := exists_list α adh
  choose y adh ly using fun i => exists_list α' (adh i)
  have : l.NeBot := (prod_neBot.1 ((adh 0 0).mono (inf_le_right.trans f))).1
  have r := h.rk_pos; have r' := h'.rk_pos; have u := T.unit_pos; have u' := T'.unit_pos
  have b := c _ (fun p : Fin n × Fin n' => (x p.1, y p.1 p.2)) (δ * (T.unit * T.width) * (T'.unit * T'.width)) (by positivity)
  rw [pairKernel_eq_bot d e e' (lx n) fun i => ly i n', rk_bot, zero_add] at b
  obtain ⟨_, -, V, v, b⟩ := mem_pi.1 b
  have good := near.and (((h.follows.and o).prod_mk (h'.follows.and o')).filter_mono f)
  choose q mem near g g' using fun i : Fin n × Fin n' => (adh i.1 i.2).nonempty_of_mem (inter_mem_inf (v i) good)
  replace b : rk (T.pairKernel T' α α' q) ≤ _ := b fun i _ => mem i
  set Z := T'.K 0 ⊓ S ⊔ T.K 0 ⊓ S'
  have z : rk Z ≤ (a + 4 * δ) * (T.unit * T.width) * (T'.unit * T'.width) := by
    have t := (Line.excess_finsetInf_le₇ Z univ fun i => T.K (α.about (q i).1) ⊔ T'.K (α'.about (q i).2)).trans
      (sum_le_sum (g := fun _ => T'.unit * α'.mass * (δ * (T.unit * α.mass)) + T.unit * α.mass * (δ * (T'.unit * α'.mass)) +
        T.unit * α.mass * (T'.unit * α'.mass * (a + δ))) fun i _ => by
      refine (excess_pair_le₂ (Y := A (q i).1 ⊔ A' (q i).2) d _ _ h.le h'.le s s' ((On _).sup (g i).1.1 (g' i).2) ((On _).sup (g i).2 (g' i).1.1)).trans ?_
      simp only [Divisor.mass_about]
      gcongr
      · exact (excess_mono₃ le_rfl (sup_le_sup_left le_sup_left _)).trans (g i).1.2.2
      · exact (excess_mono₃ le_rfl (sup_le_sup_left le_sup_right _)).trans (g' i).1.2.2
      · have := near i; rw [exc, sup_comm, (g i).1.2.1] at this; linarith)
    have : rk (Z ⊓ univ.inf fun i => T.K (α.about (q i).1) ⊔ T'.K (α'.about (q i).2)) ≤ rk (T.pairKernel T' α α' q) :=
      rk_mono (inf_le_inf_right _ (sup_le ((inf_comm _ _).trans_le (inf_le_inf_right _ h.le)) (inf_le_inf_left _ h'.le)))
    rw [excess_eq_rank_sub_rank_inf₂] at t
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at t
    rw [e, e'] at b ⊢; linarith
  have k : exc (S' ⊓ T.K 0) S / (T'.unit * T'.width) ≤ 5 * δ * (T.unit * T.width) := by
    have t : exc (S' ⊓ T.K 0) S ≤ exc Z (T'.K 0 ⊓ S) := excess_mono₃ ((inf_comm _ _).trans_le le_sup_right) inf_le_right
    rw [excess_of_ge₂ (le_sup_left : _ ≤ Z), (On.indep_compl (T'.on_K 0) s).rk_inf, rk_space T' h'.pos.le] at t
    rw [div_le_iff₀ r']; linarith [mul_le_mul_of_nonneg_right h.le_rk r'.le]
  filter_upwards [(h'.inf (T.on_K 0) d s' o').eventually_excess_le₂ s, o', h'.follows] with x' b o f
  rw [excess_swap₂, (On.indep_compl (T.on_K 0) o).symm.rk_inf, rk_space T h.pos.le, f.2.1] at b
  linarith [excess_mono₃ (le_refl S) (inf_le_left : A' x' ⊓ T.K 0 ≤ _), h.rk_le]

theorem Interpolates.constant {R : Set Site} (h : T.Interpolates α l A a δ S) (h' : T'.Interpolates α' l' A' a δ S') (p : 0 < δ)
    (d : Disjoint T.sites T'.sites) (cR : R.Countable) (r : Disjoint T.sites R) (r' : Disjoint T'.sites R) (o : ∀ᶠ x in l, On R (A x))
    (o' : ∀ᶠ x in l', On R (A' x)) (c : T.Semicontinuous T' α α' 𝒩 𝒩') (f : 𝓕 ≤ l ×ˢ l') (near : ∀ᶠ q in 𝓕, exc (A' q.2) (A q.1) ≤ δ)
    (adh : ∃ᶠ x in Maass.far G P, ∃ᶠ x' in Maass.far G' P', (𝒩 x ×ˢ 𝒩' x' ⊓ 𝓕).NeBot) :
    ∀ᶠ x' in l', ∀ᶠ x in l, dist (A x) (A' x') ≤ 20 * δ := by
  have off {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P] {T : Frame k G P} {α l A S} (h : T.Interpolates α l A a δ S) {U : Set Site}
      (cU : U.Countable) (d : Disjoint U T.sites) (r : Disjoint U R) (o : ∀ᶠ x in l, On R (A x)) : ∃ S, T.Interpolates α l A a δ S ∧ On Uᶜ S := by
    obtain ⟨g, V, fix, -, -, v, s⟩ := exists_perm_fresh (T.countable.union cR) cU S
    have e E : perm g (T.K E) = T.K E := On.fixed (On.inl (T.on_K E)) fix
    have m := h.move g
    refine ⟨perm g S, ⟨h.far, h.pos, h.multiple, e 0 ▸ m.le, m.le_rk, ?_⟩, On.compl s (by simp [*])⟩
    filter_upwards [h.follows, m.follows, o] with x f f' o
    exact ⟨f.1, f.2.1, by simpa [e, On.fixed (On.inr o) fix] using f'.2.2⟩
  obtain ⟨S, h, s⟩ := off h T'.countable d.symm r' o
  obtain ⟨S', h', s'⟩ := off h' T.countable d r o'
  filter_upwards [h.constant_aux h' p d s s' (o.mono fun _ o => On.compl o r') (o'.mono fun _ o => On.compl o r) c f near adh, o', h'.follows]
    with x' b o f'
  filter_upwards [h.eventually_excess_le₂ (On.compl o r), h.follows] with x e f
  rw [dist_eq_two_mul_excess, f.2.1, f'.2.1]; linarith [(div_le_iff₀ h.rk_pos).2 b]

end Maass.Frame
