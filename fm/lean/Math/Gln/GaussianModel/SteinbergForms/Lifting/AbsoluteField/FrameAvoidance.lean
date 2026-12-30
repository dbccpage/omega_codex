import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.ApproximateIsomorphism

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois Maass SteinbergForms.Cycle Filter Topology
open RankTwoForms (ValuedField)
open RankTwoForms.ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [NeZero n] {U V : Set Site} {I : Type} {x big : ℝ} {l : Filter I} (π : Equiv.Perm Site)

theorem len_act_perm {α β : Type} [Finite α] [Finite β] {f : K.Map α β} (h : f.act (ball 0) ≤ ball 0) (e : perm π f.graph = f.graph) (X) {θ} (p : 0 < θ) :
    len (f.act (lat (perm π X))) (ball θ) = len (f.act (lat X)) (ball θ) := by
  have k X : f.act (lat X) = (lat (f.graph ⊓ Lin.Sub.comap .fst X)).map .snd := by
    ext y
    rw [Lin.Map.act, Lin.Map.mem_image, Lin.Sub.mem_map_snd]
    refine exists_congr fun x => ?_
    have := @h (sub.onMap f x)
    simp [-ball_prod, lat, ← ball_prod, Lin.Sub.Rel, Lin.Map.mem_graph, Lin.Map.act] at this ⊢; grind
  simpa only [RankTwoForms.ValuedField.test, Hom.map_inf, Hom.map_comap, e, ← k, div_left_inj' p.ne'] using test_perm .snd (f.graph ⊓ X.comap .fst) θ π

theorem tends_perm {ι κ : Type} [Fintype κ] [DecidableEq κ] {A : Nets κ n} {S : ι → A.Parts} {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] {R : Lifting.Rep K A.degrees σ}
    (r : R.IsAdic S) (fix : ∀ a b, ∀ s ∈ A.hom a b, (perm π).onMap (R.act a b s) = R.act a b s) {X : I → ∀ a, K.Sub (σ a)} (s : ∀ i, R.Stable (X i)) {ν W}
    {Φ : Nets.Functional S ν W} (h : Piece.Tends Φ l (fun i => ⟨r, s i⟩) x) : ∃ t : ∀ i, R.Stable fun a => perm π (X i a), Piece.Tends Φ l (fun i => ⟨r, t i⟩) x := by
  have t i : R.Stable fun a => perm π (X i a) := Rep.stable_iff.2 ((Rep.stable_iff.1 (s i)).imp (fun h a b s m => by simpa [fix a b s m] using (perm π).mono (h a b s m))
    fun h a => by simpa [fix a a 1 (A.degrees.one_mem a)] using (perm π).mono (h a))
  have e i : ∀ᶠ θ in atTop, A.degrees.depthRanks R.act (fun a => perm π (X i a)) θ = A.degrees.depthRanks R.act (X i) θ := (eventually_gt_atTop 0).mono fun θ p =>
    funext fun m => by
      rw [Degrees.depthRanks, ← hom_sigma (perm π).toHom]
      exact len_act_perm π (blockMap_integral (f := fun i j => R.act (m.src i) (m.tgt j) (m.entry i j)) fun i j => r.integral (m.mem i j))
        (by simp [blockMap, fun i j => fix _ _ _ (m.mem i j)]) _ p
  refine ⟨t, fun W => (h.1 W).congr fun i => tendsto_nhds_unique_of_eventuallyEq ((r.lattice (s i)).tends.defect W) ((r.lattice (t i)).tends.defect W) ?_,
    h.2.congr fun i => limsup_congr ((e i).mono fun θ e => by dsimp only; rw [e])⟩
  filter_upwards [e i, eventually_ge_atTop 0] with θ e p
  simp only [← Nets.defectOf_ranks, (r.lattice (s i)).ranks_cut p, (r.lattice (t i)).ranks_cut p, e]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {j : PartialFieldEmb F.const K} {𝒰 : Ultrafilter I}
  {e : G → ℝ} {M : Tuple Ω G P Unit} {N : Tuple Ω G P Unit → G → ℝ → Prop}

variable (F) in
def ExtrapolatesOffSites (e : G → ℝ) (w : ℝ) (U : Set Site) (N : Tuple Ω G P Unit → G → ℝ → Prop) (x : ℝ) : Prop := ∃ p : G → MvPolynomial (Unit × Fin 2) ℝ,
  (∀ M g, Cyc.Wide F (M.frame ()) (max 1 w) U → N M g ((p g).eval ((M.frame ()).width ·.2))) ∧ (∀ g k, (p g).degreeOf k ≤ G.m) ∧
    MeasureTheory.Integrable (fun g => e g * (p g).eval 0) ∧ x = ∫ g, e g * (p g).eval 0

theorem Extrapolates.off (h : Extrapolates F e big N x) (c : U.Countable)
    (k : ∀ (π : Equiv.Perm Site) M g x, (∀ s ∈ U, π s = s) → Cyc.Wide F (Tuple.frame M ()) (max 1 big) U → N M g x → N (M.move π) g x) : ExtrapolatesOffSites F e big U N x := by
  obtain ⟨p, V, v, h, rest⟩ := h
  refine ⟨p, fun M g m => ?_, rest⟩
  classical
  obtain ⟨σ, d⟩ := Site.exists_disjoint (M.frame ()).countable (c.union v)
  have new {s} (z : s ∈ (M.frame ()).sites) : σ s ∉ U ∪ V ∧ s ∉ U := ⟨Set.disjoint_right.1 d ⟨s, z, rfl⟩, Set.disjoint_right.1 m.off z⟩
  obtain ⟨π, e⟩ := Site.exists_extend (c.union (M.frame ()).countable) (f := fun s => if s ∈ U then s else σ s) fun a p b q => by
    have x := @new a; have y := @new b; have := σ.injective.eq_iff (a := a) (b := b); generalize (M.frame ()).sites = W at x y p q; clear * - x y p q this; grind
  have far : Disjoint (U ∪ V) (π '' (M.frame ()).sites) := Set.disjoint_right.2 (Set.forall_mem_image.2 fun s z => by simpa only [e s (.inr z), (new z).2, ite_false] using (new z).1)
  convert k π⁻¹ (M.move π) g _ (fun s z => π.symm_apply_eq.2 (by simp [e s (.inl z), z])) ⟨F.move_mem m.mem π, m.le, far.mono_left le_sup_left⟩
    (h _ g ⟨F.move_mem m.mem π, m.le, far.mono_left le_sup_right⟩) using 1
  · cases M; simp [Tuple.move]
  rfl

theorem map_box {α β : Type} [Fintype α] [Fintype β] (X : K.Sub α) (Y : K.Sub β) : perm π (box X Y) = box (perm π X) (perm π Y) := by simp [box]

namespace Frames
variable {X : Frames K n}

theorem Path.move (p : X.Path U j) (fix : ∀ s ∈ U ∪ p.sites, π s = s) (m : Cyc.Wide F (M.frame ()) 1 (U ∪ p.sites)) :
    (∀ a b, ∀ s ∈ X.Y.nets.hom a b, (perm π).onMap (X.rep.act a b s) = X.rep.act a b s) ∧ (∀ a, perm π (X.frame a) = X.frame a ∧ perm π (p.rel a) = p.rel a) ∧
      perm π (j (spaces (p.stop :: p.path))) = j (spaces (p.stop :: p.path)) ∧ perm π (j M.space) = j (M.move π).space ∧
        ∀ W g, perm π (diagonals j W (links p.stop p.path M g)) = diagonals j (perm π W) (links p.stop p.path (M.move π) g) := by
  have own s z := fix s (.inl (p.subset z))
  have path s z := fix s (.inr z)
  refine ⟨fun _ _ _ h => Lin.Map.graph_injective ((Hom.map_graph ..).symm.trans (On.fixed (X.lies h) own)), fun a => ⟨On.fixed (on_frame a) own,
    On.fixed (p.lies a) fun s z => z.elim (own s) (path s ∘ .inl)⟩, On.fixed (j.on (Arm.const_spaces p.isPath) (on_spaces _)) path,
      by rw [Tuple.move_space, j.map_perm _ (M.const_space fun _ => m.mem)], fun W g => ?_⟩
  have e T l (h : ∀ s ∈ sitesOf (T :: l), π s = s) : links T l (M.move π) g = (links T l M g).map (perm π ·) := by
    induction l generalizing T with
    | nil =>
      have h s z := h s (.inl z)
      have : (T.frame ()).move π = T.frame () := Frame.move_eq_self _ fun s z => h s (T.subset_sites () z)
      simp [links, Stop.edgeDiagonal, On.fixed T.on_space h, ← Frame.D_move, this]; rfl
    | cons T' l ih =>
      simpa [links, -List.getLastD_eq_getLast?, List.getLastD_cons] using And.intro
        (On.fixed (T.on_path_relations T'.toTuple id 1) fun s z => h s (z.imp_right .inl)).symm (ih T' fun s z => h s (.inr z))
  have c : ∀ A ∈ links p.stop p.path M g, F.const A :=
    (Arm.mk p.stop p.path () ()).const_starRelations M g (p.isPath.off (sites_unit M ▸ m.off.symm.mono_right le_sup_right)) (fun _ => m.mem) fun _ => m.le
  rw [e _ _ path]
  generalize links p.stop p.path M g = l at c
  induction l with
  | nil => simp [diagonals]
  | cons A l ih =>
    rw [List.forall_mem_cons] at c
    simp only [diagonals, List.map_cons, List.toFinset_cons, sup_insert, Hom.map_sup, Hom.map_inf, j.map_perm _ c.1]; exact congrArg _ (ih c.2)

theorem Path.One.off {p : X.Path U j} {L : Lin} {y : Cyc L F} {Y : I → K.Sub Unit} (h : p.One 𝒰 e big y Y x) (valid : ∀ i, (y.at' (Y i)).Valid V) (c : V.Countable) :
    ExtrapolatesOffSites F e (max big ‖y.frame.width‖) (U ∪ p.sites ∪ V) (p.Meets 𝒰 y Y) x := by
  refine Extrapolates.off h ((p.countable.union (countable_sitesOf _)).union c) fun π M g x fix m ⟨a, b, s, t, z⟩ => ⟨a, b, ?_⟩
  obtain ⟨i⟩ := 𝒰.neBot.nonempty
  obtain ⟨act, rel, path, root, links⟩ := p.move π (fun s z => fix s (.inl z)) ⟨m.mem, (le_of_max_le_left <| m.le ·), m.off.mono_left le_sup_left⟩
  have frame s z := fix s (.inr ((valid i).sites z))
  have space := On.fixed (Cyc.on_space (j := j) y.mem) frame
  have tie : perm π (j (((M.frame ()).translate g⁻¹).D y.frame y.cell)) = j ((((M.move π).frame ()).translate g⁻¹).D y.frame y.cell) := by
    rw [← j.map_perm (X := ((M.frame ()).translate g⁻¹).D y.frame y.cell) _ ((valid i).const_D
      (Cyc.Root.translate ⟨m.mem, ⟨F.subset m.mem, (valid i).fits.small, (valid i).fits.wide.trans fun a => ((le_abs_self _).trans
      (norm_le_pi_norm y.frame.width a)).trans (le_of_max_le_right (le_of_max_le_right (m.le a)))⟩, m.off.mono_left le_sup_right⟩ _) : F.const (Frame.D _ y.frame y.cell)),
        ← Frame.D_move, Frame.move_eq_self y.frame frame]; rfl
  have null i : perm π (((y.at' (Y i)).term j).null j ((M.frame ()).translate g⁻¹)) = ((y.at' (Y i)).term j).null j (((M.move π).frame ()).translate g⁻¹) := by
    simp only [space_unit] at root
    simp only [Cyc.Term.null, Cyc.Term.top, Cyc.term, Cyc.at', Hom.map_inf, Hom.map_sup, top_inf_eq, space, tie, Frame.translate_space, root,
      show perm π (Y i) = Y i from On.fixed (valid i).on fun s z => fix s (.inr z)]
  replace s : X.Tends 𝒰 _ a := tends_perm π X.adic act s.1 s.2
  replace t : X.Tends 𝒰 _ b := tends_perm π X.adic act t.1 t.2
  simp only [mix, Hom.map_sup, Hom.map_inf, Lax.map_pow, Lax.map_bot, rel, path, root, links, space, null] at s t
  exact ⟨s, t, M.move_unit π ▸ z⟩

theorem Box.Two.off {X : Bool → Frames K n} {R : Box X} {p : (X true).Path U j} {q : (X false).Path V j} (h : R.Two 𝒰 e big p q x) :
    ExtrapolatesOffSites F e big (U ∪ p.sites ∪ (V ∪ q.sites)) (R.Pairs 𝒰 p q) x := by
  refine Extrapolates.off h ((p.countable.union (countable_sitesOf _)).union (q.countable.union (countable_sitesOf _))) fun π M g x fix m ⟨a, b, s, t, z⟩ => ⟨a, b, ?_⟩
  obtain ⟨i⟩ := 𝒰.neBot.nonempty
  obtain ⟨act, rel, path, root, links⟩ := p.move π (fun s z => fix s (.inl z)) ⟨m.mem, (le_of_max_le_left <| m.le ·), m.off.mono_left le_sup_left⟩
  obtain ⟨act', rel', path', -, links'⟩ := q.move π (fun s z => fix s (.inr z)) ⟨m.mem, (le_of_max_le_left <| m.le ·), m.off.mono_left le_sup_right⟩
  have both a b s (m : s ∈ (Scheme.prod (X · |>.Y)).hom a b) : (perm π).onMap (R.rep.act a b s) = R.rep.act a b s := by
    refine induction_pure (A := (X · |>.Y.nets)) true m ?_ (fun s t h k a b => by simp [R.rep.act_add h k, a, b]) fun s h => ?_
    · simp [show R.rep.act a b 0 = 0 by simpa using R.rep.act_add (a := a) (b := b) (zero_mem _) (zero_mem _)]
    rw [show R.rep.act a b _ = boxMap _ _ from DFunLike.ext _ _ fun v => funext fun z => (R.act_pure h v z.1 z.2).trans (boxMap_apply ..).symm]
    simp [boxMap, act _ _ _ (h true), act' _ _ _ (h false)]
  have k {Q x} (h : R.Tends (𝒰 : Filter I) Q x) : R.Tends (𝒰 : Filter I) (fun a => perm π (Q a)) x := let ⟨s, k⟩ := tends_perm π R.adic both (fun _ => h.1) h.2; ⟨s i, k⟩
  have append W l l' : diagonals j W (l ++ l') = diagonals j W l ⊔ diagonals j W l' := by simp only [diagonals, List.toFinset_append, sup_union]
  replace s := k s; replace t := k t
  simp only [append, Hom.map_sup, Hom.map_inf, Lax.map_pow, map_box, rel, rel', path, path', root, links, links'] at s t ⊢
  exact ⟨s, t, M.move_unit π ▸ z⟩

end Frames
end SteinbergForms.Lifting.Field
