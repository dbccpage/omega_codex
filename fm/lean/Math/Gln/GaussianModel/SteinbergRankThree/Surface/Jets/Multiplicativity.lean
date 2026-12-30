import Gln.GaussianModel.SteinbergRankThree.Surface.Jets.Density
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {U : Level G} {ε : ℝ}

theorem K_le_jets (T E) (A : Ω.Sub ι) : (T.K v.pt E).pow ι ≤ v.jets T E A := by rw [jets]; exact T.K_le_mark ..

theorem jets_le (T E) (A : Ω.Sub ι) : v.jets T E A ≤ T.space.pow ι := by rw [jets]; exact T.mark_le ..

theorem reads_inf (a : (A, X) ∈ closure (v.reads T E)) (b : (B, Y) ∈ closure (v.reads T E)) : (A ⊓ B, X ⊓ Y) ∈ closure (v.reads T E) := by
  refine map_mem_closure₂ (f := fun p q : Ω.Sub ι × Ω.Sub ι => (p.1 ⊓ q.1, p.2 ⊓ q.2)) (by unfold Function.uncurry; fun_prop) a b ?_
  rintro _ ⟨_, _, f, _, _, s, rfl⟩ _ ⟨_, _, g, _, _, t, rfl⟩
  exact ⟨_, inferInstance, f.pair g, _, _, s.prod t, by
    rw [Lin.Sub.pow_sum, ← Lin.Sub.prod_sup, comap_pair_prod, comap_pair_prod, ← inf_inf_distrib_right]⟩

theorem reads_comap (a : (A, X) ∈ closure (v.reads T E)) (g : Mat κ ι) : (A.comap g, X.comap g ⊓ T.space.pow κ) ∈ closure (v.reads T E) := by
  refine map_mem_closure (f := fun p : Ω.Sub ι × Ω.Sub ι => (p.1.comap g, p.2.comap g ⊓ T.space.pow κ)) (by fun_prop) a ?_
  rintro _ ⟨_, _, f, _, _, s, rfl⟩
  exact ⟨_, _, f.comp g, _, _, s, by simp only [Lin.Sub.comap_inf, Lin.Sub.comap_comap, inf_assoc, inf_eq_right.2 (pow_le_comap T.space g)]⟩

variable (m : T ∈ v.frames)
include m

theorem dom_induction {p : ∀ {ι : Type} [Finite ι], Ω.Sub ι → Prop} (a : v.dom T A)
    (span : ∀ {ι : Type} [Finite ι] (Z B : Ω.Sub ι), v.Spans T Z B → p B)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) (B), v.dom T B → p B → p (B.comap f))
    (lim : ∀ B : ℕ → Ω.Sub ι, (∀ n, v.dom T (B n)) → Tendsto B atTop (𝓝 A) → (∀ n, p (B n)) → p A) : p A := by
  obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 (v.dom_le_closure m a)
  refine lim B (fun n => v.exprs_le m (b n)) t fun n => ?_
  obtain ⟨_, _, f, _, _, s, e⟩ := b n
  exact e ▸ comap f _ s.dom (span _ _ s)

variable (e : S.Fits T E)
include e

theorem reads_spec (h : (A, Y) ∈ closure (v.reads T E)) :
    (T.K v.pt E).pow ι ≤ Y ∧ Y ≤ T.space.pow ι ∧ rk Y = rk ((T.K v.pt E).pow ι) + T.unit * E.area * rk A := by
  refine closure_minimal (t := {p : Ω.Sub ι × Ω.Sub ι | (T.K v.pt E).pow ι ≤ p.2 ∧ p.2 ≤ T.space.pow ι ∧
    rk p.2 = rk ((T.K v.pt E).pow ι) + T.unit * E.area * rk p.1}) ?_ ((isClosed_le (by fun_prop) (by fun_prop)).and <|
      (isClosed_le (by fun_prop) (by fun_prop)).and (isClosed_eq (by fun_prop) (by fun_prop))) h
  rintro _ ⟨κ, _, f, Z, B, s, rfl⟩
  refine ⟨le_inf ((pow_le_comap ..).trans (comap_mono f le_sup_right)) (T.K_pow_le ..), inf_le_right, ?_⟩
  have r := (((v.spans_const m (Class.top _) (Class.top _)).map f).sup s).excess_eq_of_spans₂ m e
  have k := excess_comap_eq f (T.space.pow ι) (Z ⊔ (T.K v.pt E).pow κ)
  rw [top_inf_eq] at r
  rw [excess_sup_right_eq_sub₃, r, s.excess_eq_of_spans₂ m e, excess_eq_rank_sub_rank_inf₂, inf_comm] at k
  simp only [rk_comap, exc, rk_pow, ← S.rk_sub_rk_K e v.pt] at k ⊢
  linarith

theorem exc_eq_of_mem_closure_reads₂ (a : (A, X) ∈ closure (v.reads T E)) (b : (B, Y) ∈ closure (v.reads T E)) : exc X Y = T.unit * E.area * exc A B := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, (v.reads_spec m e a).2.2, (v.reads_spec m e (v.reads_inf a b)).2.2]; ring

theorem jets_eq_of_reads (a : (A, Y) ∈ closure (v.reads T E)) : v.jets T E A = Y := by
  have : sSup {Y | (A, Y) ∈ closure (v.reads T E)} = Y := le_antisymm (sSup_le fun X x => by simpa using v.exc_eq_of_mem_closure_reads₂ m e x a) (le_sSup a)
  have s := v.reads_spec m e a
  rw [jets, this, Frame.mark, inf_eq_left.2 s.2.1, sup_eq_right.2 s.1]

theorem reads_jets (a : v.dom T A) : (A, v.jets T E A) ∈ closure (v.reads T E) := by
  obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 (v.dom_le_closure m a)
  have (n : ℕ) : ∃ Y, (B n, Y) ∈ closure (v.reads T E) := by
    obtain ⟨_, _, f, _, _, s, e⟩ := b n
    exact ⟨_, subset_closure ⟨_, _, f, _, _, s, by rw [e]⟩⟩
  choose Y y using this
  obtain ⟨X, x⟩ := cauchySeq_tendsto_of_complete (u := Y) <| cauchySeq_iff_tendsto_dist_atTop_0.2 <| by
    simpa [dist_eq_excess_add_excess, v.exc_eq_of_mem_closure_reads₂ m e (y _) (y _), mul_add] using (cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).const_mul (T.unit * E.area)
  have h := isClosed_closure.mem_of_tendsto (t.prodMk_nhds x) (.of_forall y)
  rwa [v.jets_eq_of_reads m e h]

theorem rk_jets (a : v.dom T A) : rk (v.jets T E A) = rk ((T.K v.pt E).pow ι) + T.unit * E.area * rk A :=
  (v.reads_spec m e (v.reads_jets m e a)).2.2

theorem excess_jets_jets (a : v.dom T A) (b : v.dom T B) : exc (v.jets T E A) (v.jets T E B) = T.unit * E.area * exc A B :=
  v.exc_eq_of_mem_closure_reads₂ m e (v.reads_jets m e a) (v.reads_jets m e b)

theorem dist_jets (a : v.dom T A) (b : v.dom T B) : dist (v.jets T E A) (v.jets T E B) = T.unit * E.area * dist A B := by
  simp only [dist_eq_excess_add_excess, v.excess_jets_jets m e, a, b, mul_add]

theorem jets_mono (a : v.dom T A) (b : v.dom T B) (l : A ≤ B) : v.jets T E A ≤ v.jets T E B := by
  rw [← excess_eq_zero₂, v.excess_jets_jets m e a b, excess_eq_zero₂.2 l, mul_zero]

theorem continuousOn_jets : ContinuousOn (v.jets T E) {A : Ω.Sub ι | v.dom T A} :=
  (LipschitzOnWith.of_dist_le' fun _ a _ b => (v.dist_jets m e a b).le).continuousOn

theorem tendsto_jets {I : Type*} {l : Filter I} {B : I → Ω.Sub ι} (a : v.dom T A) (b : ∀ i, v.dom T (B i)) (t : Tendsto B l (𝓝 A)) :
    Tendsto (fun i => v.jets T E (B i)) l (𝓝 (v.jets T E A)) :=
  (v.continuousOn_jets m e A a).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall b⟩)

theorem jets_inf (a : v.dom T A) (b : v.dom T B) : v.jets T E (A ⊓ B) = v.jets T E A ⊓ v.jets T E B :=
  v.jets_eq_of_reads m e (v.reads_inf (v.reads_jets m e a) (v.reads_jets m e b))

theorem jets_comap (a : v.dom T A) (f : Mat κ ι) : v.jets T E (A.comap f) = (v.jets T E A).comap f ⊓ T.space.pow κ :=
  v.jets_eq_of_reads m e (v.reads_comap (v.reads_jets m e a) f)

theorem jets_of_spans (s : v.Spans T Z B) : v.jets T E B = Z ⊔ (T.K v.pt E).pow ι :=
  v.jets_eq_of_reads m e (subset_closure ⟨_, _, 1, _, _, s, by simp [s.le, T.K_pow_le]⟩)

theorem jets_const (c : v.const X) (o : On T.sitesᶜ X) : v.jets T E X = T.mark v.pt E X :=
  (v.jets_of_spans m e (v.spans_const m c o)).trans (sup_comm ..)

theorem jets_bot : v.jets T E (⊥ : Ω.Sub ι) = (T.K v.pt E).pow ι := by simp [v.jets_const m e]

theorem jets_top : v.jets T E (⊤ : Ω.Sub ι) = T.space.pow ι := by simp [v.jets_const m e]

theorem jets_K (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T ψ) (f' : S.Fits T' ψ) :
    v.jets T E (T'.K v.pt ψ) = T.D T' ψ ⊔ T.K v.pt E := by simp [v.jets_of_spans m e (v.spans_K m m' d f f')]

theorem jets_sup (a : v.dom T A) (b : v.dom T B) : v.jets T E (A ⊔ B) = v.jets T E A ⊔ v.jets T E B := by
  have c := Class.sup _ a b
  refine (eq_of_le_of_rk_le (sup_le (v.jets_mono m e a c le_sup_left) (v.jets_mono m e b c le_sup_right)) ?_).symm
  have h := v.excess_jets_jets m e a b
  rw [exc, exc] at h
  linarith [v.rk_jets m e b, v.rk_jets m e c]

theorem jets_map (a : v.dom T A) (f : Mat ι κ) : v.jets T E (A.map f) = (v.jets T E A).map f ⊔ (T.K v.pt E).pow κ := by
  have c : v.dom T (A.map f) := Class.map _ a
  have l := v.jets_mono m e a (Class.comap _ c) (map_le_iff.1 (le_refl (A.map f)))
  have h := v.excess_jets_jets m e a (B := ker f) (by in_class)
  rw [v.jets_comap m e c] at l
  rw [v.jets_comap m e (Class.bot _), excess_inf_of_le₈ (v.jets_le ..), excess_comap_eq, excess_comap_eq, excess_bot₂, v.jets_bot m e, exc] at h
  exact (eq_of_le_of_rk_le (sup_le (map_le_iff.2 (l.trans inf_le_left)) (v.K_le_jets ..)) (by linarith [v.rk_jets m e c])).symm

theorem jets_prod {B : Ω.Sub κ} (a : v.dom T A) (b : v.dom T B) : v.jets T E (A.prod B) = (v.jets T E A).prod (v.jets T E B) := by
  rw [Lin.Sub.prod, v.jets_inf m e (Class.comap _ a) (Class.comap _ b), v.jets_comap m e a, v.jets_comap m e b, ← inf_inf_distrib_right,
    Lin.Sub.pow_sum]
  exact inf_eq_left.2 (Lin.Sub.prod_mono (v.jets_le ..) (v.jets_le ..))

theorem jets_finsetInf {I : Type*} (s : Finset I) {A : I → Ω.Sub ι} (a : ∀ i, v.dom T (A i)) :
    v.jets T E (s.inf A) = (s.inf fun i => v.jets T E (A i)) ⊓ T.space.pow ι := by
  induction s using Finset.cons_induction with
  | empty => simp [v.jets_top m e]
  | cons i s _ h => rw [Finset.inf_cons, Finset.inf_cons, v.jets_inf m e (a i) (Class.finsetInf _ fun i _ => a i), h, inf_assoc]

theorem jets_pi {A : κ → Ω.Sub ι} (a : ∀ k, v.dom T (A k)) : v.jets T E (pi A) = pi fun k => v.jets T E (A k) := by
  rw [Lin.Sub.pi, inter, v.jets_finsetInf m e _ fun k => Class.comap _ (a k)]
  ext x
  have (k) (h : (fun i => x (k, i)) ∈ v.jets T E (A k)) := mem_pow.1 (v.jets_le T E _ h)
  simp only [v.jets_comap m e (a _), Lin.Sub.mem_inf, mem_finsetInf, Lin.Sub.mem_pi, mem_pow, Finset.mem_univ, true_imp_iff, Lin.Sub.mem_comap, Mat.pull_app]
  exact ⟨fun h k => (h.1 k).1, fun h => ⟨fun k => ⟨h k, fun i => this _ (h _) _⟩, fun i => this _ (h _) _⟩⟩

theorem jets_pow {Q : Ω.Sub Unit} (a : v.dom T Q) : v.jets T E (Q.pow ι) = (v.jets T E Q).pow ι := by
  rw [Lin.Sub.pow, inter, v.jets_finsetInf m e _ fun k => Class.comap _ a]
  ext x
  have (i) (h : (fun _ => x i) ∈ v.jets T E Q) := mem_pow.1 (v.jets_le T E _ h) ()
  simp only [v.jets_comap m e a, Lin.Sub.mem_inf, mem_finsetInf, mem_pow, Finset.mem_univ, true_imp_iff, Lin.Sub.mem_comap, Mat.pull_app]
  exact ⟨fun h k => (h.1 k).1, fun h => ⟨fun k => ⟨h k, fun i => this _ (h _)⟩, fun i => this _ (h _)⟩⟩

theorem jets_mem {F : SubField Ω} (l : v.const ≤ F) (k : F (T.K v.pt E)) (a : v.dom T A) : F (v.jets T E A) :=
  v.dom_induction m (p := fun A => F (v.jets T E A)) a (fun _ _ s => v.jets_of_spans m e s ▸ Class.sup _ (l s.const) (Class.pow _ k))
    (fun f _ b h => v.jets_comap m e b f ▸ Class.inf _ (Class.comap _ h) (Class.pow _ (l (v.const_space m))))
    fun _ b t h => F.closed.of_tendsto (v.tendsto_jets m e a b t) (.of_forall h)

theorem field_jets (a : v.dom T A) : v.field (v.jets T E A) := v.jets_mem m e v.const_le (v.field_K m E) a

theorem jets_of_le (a : v.dom T A) (l : E' ≤ E) : v.jets T E' A = v.jets T E A ⊔ (T.K v.pt E').pow ι := by
  have e' := e.mono l
  have k := Lin.Sub.pow_mono (κ := ι) (T.K_anti v.pt l)
  have h {A : Ω.Sub ι} (a : v.dom T A) : v.jets T E A ≤ v.jets T E' A := v.dom_induction m (p := fun A => v.jets T E A ≤ v.jets T E' A) a
    (fun _ _ s => by rw [v.jets_of_spans m e s, v.jets_of_spans m e' s]; gcongr)
    (fun f _ b h => by rw [v.jets_comap m e b, v.jets_comap m e' b]; gcongr)
    fun _ b t => le_of_tendsto_of_tendsto' (v.tendsto_jets m e a b t) (v.tendsto_jets m e' a b t)
  obtain ⟨X, c, o, i⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const a.1) T.countable a.2
  have x := v.dom_const c o
  refine le_antisymm ?_ (sup_le (h a) (v.K_le_jets ..))
  grw [← v.jets_bot m e', ← i.symm.inf_eq_bot, v.jets_inf m e' x a, ← sup_inf_assoc_of_le _ (h a), ← h x, ← v.jets_sup m e a x, i.sup_eq_top,
    v.jets_top m e]
  exact le_inf (v.jets_le ..) le_rfl

theorem act_jets (a : v.dom T A) {g : G} (f : S.Fits T (E.about g)) : v.act g (v.jets T E A) = v.jets T (E.about g) A := by
  have k := v.field_K m E
  refine v.dom_induction m (p := fun A => v.act g (v.jets T E A) = v.jets T (E.about g) A) a (fun _ _ s => ?_) (fun _ _ b h => ?_)
    fun B b t h => tendsto_nhds_unique (.congr h ?_) (v.tendsto_jets m f a b t)
  · rw [v.jets_of_spans m e s, v.jets_of_spans m f s, PHom.map_sup _ (v.const_le s.const) (Class.pow _ k), PHom.map_pow _ k,
      v.act_const g s.const, v.act_K g m, T.K_smul]
  · rw [v.jets_comap m e b, v.jets_comap m f b, PHom.map_inf _ (Class.comap _ (v.field_jets m e b)) (v.const_le (Class.pow _ (v.const_space m))),
      PHom.map_comap _ _ (v.field_jets m e b), h, v.act_const g (Class.pow _ (v.const_space m))]
  · exact (PartialRankEmbedding.tendsto_iff _ (.of_forall fun n => v.field_jets m e (b n)) (v.field_jets m e a)).2 (v.tendsto_jets m e a b t)

end SteinbergRankThree.Surface.Var
