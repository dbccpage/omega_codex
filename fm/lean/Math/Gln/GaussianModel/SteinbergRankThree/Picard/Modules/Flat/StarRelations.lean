import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.TestSheaves

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Stars

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {R : ℕ → Frame Ω G P} {γ : ℕ → Profile G} {I : Type} [Fintype I]

omit [IsRich Ω] in
theorem on_starRelations {T : Frame Ω G P} {L : I → Frame Ω G P} {Q} (t : T.sites ⊆ Q) (l : ∀ i, (L i).sites ⊆ Q) (α) : On Q (starRelations₂ T L α) :=
  sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) fun i _ => On.mono (Frame.on_D ..) (Set.union_subset t (l i))

omit [IsRich Ω] in
theorem spaces_inf_sup_relations_le {T : Frame Ω G P} {L : I → Frame Ω G P} {U : Ω.Sub Unit} (t : ∀ i, Disjoint T.sites (L i).sites)
    (d : Pairwise fun i j => Disjoint (L i).sites (L j).sites) (u : ∀ i ∈ univ, On (L i).sitesᶜ U) (α) :
    spaces L ⊓ (U ⊔ starRelations₂ T L α) ≤ U ⊔ starRelations₂ T L α ⊓ spaces L := by
  unfold spaces starRelations₂
  generalize (univ : Finset I) = s at *
  induction s using cons_induction generalizing U with | empty => simp | cons j s n h => ?_
  rw [forall_mem_cons] at u
  have e (i) (m : i ∈ s) := d (ne_of_mem_of_not_mem m n).symm
  have o {i j} (d : Disjoint (L i).sites (L j).sites) := On.compl (T.on_D _ (α j)) ((t i).symm.union_right d)
  have k {X : Ω.Sub Unit} (x : ∀ i ∈ s, On (L i).sitesᶜ X) : Indep X (s.inf fun i => (L i).space) := Indep.symm <|
    inf_induction (p := (Indep · X)) Indep.top_left (fun _ a _ b => a.inf_left b) fun i m => On.indep_compl (Frame.on_space _) (x i m)
  specialize h fun i m => Class.sup _ (u.2 i m) (o (e i m).symm)
  have z : On (L j).sitesᶜ (s.sup fun i => T.D (L i) (α i)) := sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) fun i m => o (e i m)
  rw [inf_cons, sup_cons]
  refine le_trans (le_sup_inf_of_indep (A := T.D (L j) (α j) ⊓ s.inf fun i => (L i).space) ?_ (by order)
    (inf_le_of_left_le ((T.D_le ..).trans inf_le_right)) (On.indep_compl (Frame.on_space _) u.1).symm
    (On.indep_compl (Frame.on_space _) (Class.inf _ z (on_inf e))).symm) (by have := T.D_le (L j) (α j); order)
  exact (le_sup_inf_of_indep (A := (s.sup fun i => T.D (L i) (α i)) ⊓ s.inf fun i => (L i).space) (by order) (by order) inf_le_right (k u.2)
    (k fun i m => o (e i m).symm)).trans (by order)

theorem IsStem.relations (s : IsStem 𝓕 R γ) {L : I → ℕ → Frame Ω G P} {α φ χ : I → ℕ → Profile G} {w : I → ℝ} {κ ω : ℕ → ℝ} {N A : ℕ → Ω.Sub Unit}
    (h : ∀ i, HasWidth 𝓕 (L i) (w i)) (f : ∀ i n, S.Fits (L i n) (α i n)) (t : ∀ i, IsThin S (φ i)) (o : ∀ i, Outer S (α i) (χ i))
    (z : ∀ i n, 0 < (χ i n).area) (g : ∀ n i, InGraphs (α i n) (γ n) (φ i n)) (d : ∀ n i, Disjoint (R n).sites (L i n).sites)
    (e : ∀ n, Pairwise fun i j => Disjoint (L i n).sites (L j n).sites) (x : 𝓕.Tempered κ N A) (hN : ∀ n, N n = (R n).space ⊓ spaces (L · n))
    (hA : ∀ n, A n = (R n).K v.pt (γ n) ⊔ kernels (L · n) (φ · n) v.pt) (hκ : ∀ n, exc (N n) (A n) = κ n)
    (hω : ∀ n, ω n * κ n = 𝓕.unit n ^ 2 * (R n).unit * jets (L · n) (χ · n)) : 𝓕.Relations κ ω N A fun n => N n ⊓ starRelations₂ (R n) (L · n) (α · n) := by
  have p : 𝓕.lim (fun n => exc (N n) (A n) / κ n) = 1 := 𝓕.lim_eq (by simp [hκ, (x.pos _).ne'])
  have l : (1 + ∑ i, w i) ^ 2 ≤ 𝓕.dimOf κ N A := by
    have m := x.modest (p ▸ one_pos)
    grw [x.dimOf_eq .one, p, one_mul, mul_one, ← m.finiteDim.hull_le m.over.sourced (sq_nonneg (1 + ∑ i, w i))]
    convert le_hull_pads (𝓕 := 𝓕) (L := fun i : Option I => i.elim R L) (α := (·.elim γ φ)) (w := (·.elim 1 w)) (Option.rec s.hasWidth h)
      (Option.rec s.thin t) (sq_nonneg (1 + ∑ i, w i)) using 3 with n
    · simp
    rw [hN, hA, ← sys_mul (R n).on_space (Frame.on_K ..) (on_spaces (d n)) (on_kernels (d n) ..), ← prod_sys (e n), Fintype.prod_option]; rfl
  refine ⟨fun n => Class.inf _ (x.source n) (sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) fun i _ =>
    v.const_D (s.mem n) ((h i).mem n) (d n i) (s.fits (o i).toIsThin n) (f i n)), fun ε p => .of_forall fun n => ?_, fun ε p => ?_⟩
  · exact (excess_eq_zero₂.2 (hA n ▸ inf_le_of_right_le (inf_le_of_right_le (starRelations_le₂ (g n) _)))).trans_le (mul_pos p (x.pos n)).le
  filter_upwards [excess_starRelations_le h s.hasWidth o z (eventually_isStar h s.hasWidth (o · |>.toIsThin) d e) (lt_add_of_le_of_pos l p)] with n k
  rw [← hN, ← hω] at k
  simp only [Pi.mul_apply, Hulls.excess_self_inf₃]; linarith

variable (𝓛 : LeafFamily v) in
theorem exists_base {Q : ℕ → Set Site} (c : ∀ n, (Q n).Countable) {F : (ℕ → Sys Ω × ℝ) → Prop} (h : ∀ᶠ p in 𝓕.bases, F p) :
    ∃ B : LeafSequence 𝓕 𝓛, B.start = 0 ∧ (∀ n, Disjoint (B.sites n) (Q n)) ∧ ∀ᶠ δ in late G, F fun n => (v.pad (B.frame 0 n) (δ n), 1 / (δ n).area) := by
  obtain ⟨k, h, t, l⟩ := ((eventually_bind.1 h).and (slow_tendsto.and (𝓕.slow_of_narrow (P := fun w _ => 1 ≤ w)
    (eventually_mem_nhdsWithin.mono fun _ p => (𝓕.large.const_mul_atTop p).eventually_ge_atTop 1)))).exists
  obtain ⟨B, z, -, d, e⟩ := exists_leafSequence_disjoint_sites 𝓕 𝓛 c (fun n => le_max_left 1 (𝓕.unit n / k n)) <|
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t).congr' <| l.mono fun n l => by simp [l, div_div_cancel_left' (𝓕.unit_pos n).ne']
  obtain ⟨T, m, h⟩ := 𝓕.eventually_pads.1 h
  exact ⟨B, z, d, (eventually_forall_of_thin fun n => eventually_imp_distrib_left.2 fun l => Level.thin_bot (G := G) ▸
    v.tower.eventually_pads.1 (m n) _ ((B.leaf n).mem 0) ((e n).1.trans (max_eq_right l))).mono fun _ k => h _ (l.mono k)⟩

end SteinbergRankThree.Picard.Modules.Flat
