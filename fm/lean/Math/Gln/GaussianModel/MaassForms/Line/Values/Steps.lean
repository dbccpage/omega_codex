import Gln.GaussianModel.MaassForms.Line.Values.Count
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison

noncomputable section
namespace Maass.Line
open GaussianFoundations GaussianFoundations.Galois Filter Topology Set
variable {k k' : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
  {C : Curve k G P} {T : Frame k G P} {M N : Problem k G P} [Finite M] [Finite N] {A B E : Divisor G P} {Y : k.Sub Unit} {D D' : ℝ} {R : Set Site} {u : P}

theorem pow_unit (X : k.Sub Unit) : X.pow Unit = X := by ext; simp [Unique.forall_iff]

theorem Off.mono (h : Off B u) (l : A ≤ B) : Off A u := Eventually.mono h fun _ e => ((l _).trans e.le).antisymm (A.nonneg _)
theorem Off.add (h : Off A u) (h' : Off B u) : Off (A + B) u := by filter_upwards [h, h'] with g a b; simp [a, b]
theorem off_zero : Off (0 : Divisor G P) u := .of_forall fun _ => rfl

theorem Off.thin (h : Off A u) : ∀ᶠ β in thin G, Disjoint (β.about u) A := (thin_support h).mono fun β s => Divisor.disjoint_def.2 fun x =>
  ((β.about u).nonneg x).eq_or_lt'.imp_right fun p => by obtain ⟨g, q, rfl⟩ := Divisor.about_pos.1 p; exact s (subset_tsupport _ q.ne')

theorem off_of_disjoint (p : 0 < E u) (d : Disjoint E A) : Off A u :=
  (((E.continuous_orbit u).tendsto 1).eventually_const_lt (by simpa using p)).mono fun _ p => (Divisor.disjoint_def.1 d _).resolve_left p.ne'

theorem Unmarked.thin (h : Unmarked M u) : ∀ᶠ β in thin G, ∀ m ∈ M, Disjoint (β.about u) m.1 := (toFinite M).eventually_all.2 fun m k => (h m k).thin

theorem frequently_pos : ∃ᶠ α : Profile G in thin G, 0 < α 1 := frequently_iff.2 fun m => by
  obtain ⟨V, v, δ, d, h⟩ := eventually_thin.1 m
  obtain ⟨f, a, b, c, e⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : G))) isOpen_interior.isClosed_compl
    (disjoint_singleton_left.2 (not_not.2 (mem_interior_iff_mem_nhds.2 v)))
  have p : 0 < (δ • Divisor.ofFun f (fun g => (e g).1) f.continuous c) 1 := by simp [a rfl, d]
  exact ⟨_, h _ (fun z => by rw [z] at p; simp at p) (fun g n => interior_subset (not_not.1 fun z => by simp [b z] at n))
    fun g => by simpa [d.le, d] using (e g).2, p⟩

theorem about_self_pos {α : Profile G} (p : 0 < α 1) (u : P) : 0 < α.about u u := Divisor.about_pos.2 ⟨1, p, one_smul _ _⟩

variable (M) in
theorem eventually_unmarked : ∀ᶠ u in far G P, Unmarked M u := (toFinite M).eventually_all.2 fun m _ =>
  frequently_pos.exists.elim fun α p => (Divisor.eventually_disjoint α m.1).mono fun u => off_of_disjoint (about_self_pos p u)

theorem step_le (p : 0 < E u) (h : excess C M D E Y = 0) : step C M D u ≤ Y := sInf_le ⟨E, p, h⟩

theorem step_induction {p : k.Sub Unit → Prop} (c : IsClosed {Y | p Y}) (h : ∀ Y (E : Divisor G P), 0 < E u → excess C M D E Y = 0 → p Y) :
    p (step C M D u) := by
  obtain ⟨α, a⟩ := (frequently_pos (G := G)).exists
  have : Nonempty {Y | ∃ E : Divisor G P, 0 < E u ∧ excess C M D E Y = 0} := ⟨⊤, _, about_self_pos a u, excess_top⟩
  rw [step, sInf_eq_iInf']
  refine iInf_of_directed (fun ⟨Y, E, p, e⟩ ⟨Y', E', p', e'⟩ => ⟨⟨Y ⊓ Y', E ⊓ E', lt_min p p', ?_⟩, inf_le_left, inf_le_right⟩) c
    fun ⟨Y, E, p, e⟩ => h Y E p e
  exact (excess_inf_le.trans (add_nonpos ((excess_mono inf_le_left le_rfl).trans e.le) ((excess_mono inf_le_right le_rfl).trans e'.le))).antisymm excess_nonneg

theorem step_le_step (h : N ⊆ M) (l : D ≤ D') : step C M D u ≤ step C N D' u :=
  le_sInf fun _ ⟨_, p, e⟩ => step_le p (((excess_le_excess h l).trans e.le).antisymm excess_nonneg)

theorem monotone_step : Monotone (step C M · u) := fun _ _ => step_le_step subset_rfl

theorem excess_of_not_lt (h : ¬(0 < D ∧ E ≠ 0)) : excess C M D E Y = 0 := by
  obtain l | l := le_or_gt D 0
  · simp [excess, count_of_nonpos l]
  · exact (excess_le_mass.trans (by simp_all)).antisymm excess_nonneg

theorem K_lt (h : 0 < T.width ∧ E ≠ 0) : T.K E < T.K 0 := (T.K_le E).lt_of_ne fun e => by
  have := congr(rk $e); have := Divisor.mass_pos.2 h.2
  simp only [T.rk_K, Divisor.mass_zero, mul_right_inj' T.unit_pos.ne'] at *; grind

theorem exists_least_of_le (j : SitedFieldEmbedding k k') (o : MarksOn R M) (d : Disjoint T.sites R) {Y} (y : On T.sitesᶜ Y) (a : j (sol T M) ≤ j (T.K E) ⊔ Y) :
    ∃ X, On R X ∧ sol T M ≤ T.K E ⊔ X ∧ j X ≤ Y := by
  obtain z | z := (T.K_le E).eq_or_lt
  · exact ⟨⊥, Class.bot _, le_sup_of_le_left (z ▸ sol_le), by simp⟩
  obtain ⟨R, l, cR, o⟩ := On.exists_countable_family fun m : M => o m m.2
  replace o : MarksOn R M := fun m k => o ⟨m, k⟩
  obtain ⟨U, u, cU, y⟩ := On.exists_countable y
  replace d := And.intro (d.mono_right l) (disjoint_compl_right.mono_right u)
  obtain ⟨c, n⟩ := exists_cancel z T.countable (T.on_K _) (T.on_K _) (cR.union cU)
  rw [disjoint_union_right] at n
  have s : On c.newᶜ (sol T M) := On.compl (on_sol o) (c.disjoint.symm.union_right n.1)
  have b : j (c.down (sol T M)) ≤ Y := by
    rw [c.map_down, ← (c.map j).down_off (On.compl y (d.2.union_left (by simpa using n.2))), ← (c.map j).down_sup_kernel Y, pow_unit, sup_comm]
    exact (c.map j).down_mono a
  obtain ⟨X, x, lo, hi⟩ := IndepOver.exists_between (S := R) (X := c.down (sol T M))
    (Y := ⨆ (g : Equiv.Perm Site) (_ : ∀ s ∈ R ∪ U, g s = s), perm g (c.down (sol T M)))
    (On.indepOver (U := R ∪ U) (c.on_down (on_sol o)) ((on_iff (cR.union cU)).2 fun g f => eq_of_le_of_rk_le (by
      simp only [Emb.map_iSup, ← perm_mul]
      exact iSup₂_le fun g' f' => le_iSup₂_of_le (g * g') (fun s m => by simp [f s m, f' s m]) le_rfl) ((perm g).rk_eq _).ge)
      (by have := d.2; have := n.2; simp only [Set.disjoint_left] at *; grind))
    (le_iSup₂_of_le 1 (by simp) (by rw [perm_one]))
  refine ⟨X, On.mono x l, ?_, (j.mono hi).trans ?_⟩
  · rwa [← c.down_off (On.compl x (d.1.union_left n.1)), c.down_le_iff s (On.compl x n.1), pow_unit, pow_unit, inf_of_le_left sol_le, sup_comm] at lo
  · simp only [Emb.map_iSup]
    exact iSup₂_le fun g f => (j.map_perm _ _).trans_le (((perm g).mono b).trans (On.fixed (On.inr y) f).le)

theorem exists_least (j : SitedFieldEmbedding k k') {C' : Curve k' G P} (h : ∀ T ∈ C.frames, T.map j ∈ C'.frames) (o : MarksOn R M) {Y}
    (e : excess C' (Prod.map id (j ·) '' M) D E Y = 0) : ∃ X, On R X ∧ excess C M D E X = 0 ∧ j X ≤ Y := by
  obtain ⟨R, l, cR, o⟩ := On.exists_countable_family fun m : M => o m m.2
  replace o : MarksOn R M := fun m k => o ⟨m, k⟩
  obtain ⟨U, cU, y⟩ := exists_on Y
  obtain ⟨T, m, rfl, d⟩ := C.exists_frame D (cR.union cU)
  rw [disjoint_union_right] at d
  have a := (excess_eq_zero (h T m) ((marksOn_map j).2 (o.compl d.1)) (On.compl y d.2)).1 e
  rw [sol_map] at a
  obtain ⟨X, x, a, b⟩ := exists_least_of_le j o d.1 (On.compl y d.2) a
  exact ⟨X, On.mono x l, (excess_eq_zero m (o.compl d.1) (On.compl x d.1)).2 a, b⟩

theorem on_step (o : MarksOn R M) : On R (step C M D u) := by
  suffices step C M D u = ⨅ (X) (_ : On R X ∧ step C M D u ≤ X), X by rw [this]; exact on_iInf fun _ => on_iInf And.left
  refine le_antisymm (le_iInf₂ fun _ h => h.2) (le_sInf fun Y ⟨E, p, e⟩ => ?_)
  obtain ⟨X, x, e, l⟩ := exists_least (C := C) (C' := C) (D := D) (E := E) (Y := Y) (.id k) (fun _ h => h) o (by convert e; exact image_id M)
  exact iInf₂_le_of_le X ⟨x, step_le p e⟩ l

theorem step_map (j : SitedFieldEmbedding k k') {C' : Curve k' G P} (h : ∀ T ∈ C.frames, T.map j ∈ C'.frames) :
    step C' (Prod.map id (j ·) '' M) D u = j (step C M D u) := by
  refine le_antisymm (step_induction (p := fun Y => _ ≤ j Y) (isClosed_le continuous_const j.continuous) fun Y E p e => step_le p ?_)
    (le_sInf fun Y ⟨E, p, e⟩ => ?_)
  · simpa only [excess, ← count_map j h, image_insert_eq, Prod.map_apply, id] using e
  · obtain ⟨X, -, e, l⟩ := exists_least j h (fun _ _ => on_univ _) e
    exact (j.mono (step_le p e)).trans l

theorem count_sub_le_step (f : Unmarked M u) (l : D' ≤ D) : count C M D - count C M D' ≤ (D - D') * rk (step C M D u) := by
  refine step_induction (p := fun Y => _ ≤ (D - D') * rk Y) (isClosed_le continuous_const (by fun_prop)) fun Y E p e => ?_
  obtain ⟨α, a, f⟩ := (frequently_pos.and_eventually f.thin).exists
  have q : 0 < (E ⊓ α.about u).mass := Divisor.mass_pos.2 fun z => (lt_min p (about_self_pos a u)).ne' congr($z u)
  obtain ⟨n, b⟩ := exists_nat_gt ((D - D') / (E ⊓ α.about u).mass)
  have l := sub_nonneg.2 l
  have z : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) b
  obtain ⟨A, le, m⟩ : ∃ A ≤ E ⊓ α.about u, n * A.mass = D - D' := by
    refine ⟨((D - D') / (E ⊓ α.about u).mass / n) • (E ⊓ α.about u), fun x => mul_le_of_le_one_left (Divisor.nonneg _ x)
      (max_le ((div_le_one z).2 b.le) zero_le_one), ?_⟩
    rw [Divisor.mass_smul, max_eq_left (by positivity)]; field_simp
  have c := excess_le_add (C := C) (M := M) (D := D) (E := A) (E' := A) (Y := Y) (Y' := ⊥)
  rw [excess_bot fun m k => (f m k).mono_left (le.trans inf_le_right), tsub_self, Divisor.mass_zero, excess_bot₂] at c
  have (n : ℕ) : count C M D - count C M (D - n * A.mass) ≤ n * A.mass * rk Y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := count_sub_le (C := C) (M := M) A.mass_nonneg (sub_le_self D (mul_nonneg n.cast_nonneg A.mass_nonneg))
      rw [Nat.cast_succ, add_one_mul, ← sub_sub]; linarith [(excess_mono (le.trans inf_le_left) le_rfl).trans e.le]
  simpa only [m, sub_sub_cancel] using this n

end Maass.Line
