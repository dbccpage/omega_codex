import Gln.GaussianModel.Varieties.Fibre.Generic.Smoothing
import Gln.GaussianModel.Varieties.Fibre.Composite.Span

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open Filter Topology RamanujanBound GaussianCohomology GaussianFoundations.Laurent Contract Weil CategoryTheory MonoidalCategory

variable {A F R α β : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β]
  {γ : Germs F R} {Z : Variety A} [Embedded Z E.S] [Jets.Base Z] {S S' : Blocks} {tw : ℕ → ℤ} {c q : ℕ} {σ : Qbar ≃+* Qbar}

omit [Fintype α] in
theorem implies_image {D : Type} {s : Set D} {f g : D → S.Mark × (α → F)} (h : ∀ w ∈ s, (f w).2 = (g w).2 ∧ ∀ u, (∀ k, 0 < u k) → (f w).1.ideal u = (g w).1.ideal u) :
    Implies (f '' s) (g '' s) ∧ Implies (g '' s) (f '' s) :=
  ⟨Set.forall_mem_image.2 fun w m => ⟨_, ⟨w, m, Prod.ext rfl (h w m).1⟩, ((h w m).2 · · |>.le)⟩, Set.forall_mem_image.2 fun w m => ⟨_, ⟨w, m, Prod.ext rfl (h w m).1.symm⟩, ((h w m).2 · · |>.ge)⟩⟩

omit [Fintype α] in
theorem implies_union {V W V' W' : Problem S F α} (h : Implies V W ∧ Implies W V) (k : Implies V' W' ∧ Implies W' V') : Implies (V ∪ V') (W ∪ W') ∧ Implies (W ∪ W') (V ∪ V') :=
  have {V W V' W' : Problem S F α} (h : Implies V W) (k : Implies V' W') : Implies (V ∪ V') (W ∪ W') := fun w =>
    Or.rec (h w · |>.imp fun _ => .imp_left .inl) (k w · |>.imp fun _ => .imp_left .inr)
  ⟨this h.1 k.1, this h.2 k.2⟩

theorem limit_eq {V W : Problem S F α} (h : Implies V W ∧ Implies W V) {μ} {a : β → _} (t : Problem.Tame μ a) : γ.limit μ V = γ.limit μ W :=
  have {V W : Problem S F α} (h : Implies V W) : γ.limit μ V = γ.limit μ (V ∪ W) := by simpa [h.dim_union, sub_eq_zero] using γ.abs_limit_sub' t (V.subset_union_left (t := W))
  (this h.1).trans (V.union_comm W ▸ (this h.2).symm)

omit [Fintype α] in
theorem move_evens (W : Problem S F α) (t) (θ : F →ₒ[Qbar] F) : (W.map Marked.evens).move σ t θ = (W.move σ t θ).map Marked.evens :=
  Set.image_comm fun _ => Prod.ext rfl (funext fun _ => Marked.map_copyAlong θ.toOpHom ..)

section
open Classical
variable (B : Chain Z 1 tw c) (d : ℕ) (ψ : Problem (S.prod E.S) F α) (φ : Problem (E.S.prod S') F β)

variable (S' β) in
def first : Problem (S.prod S') F ((α × β) × B.Middle d d) := Contract.sliced <| Set.image2 (fun c b => ((Blocks.Mark.inl S' (c.1 <| .inl ·), fun p => if p.2 = b then c.2 p.1 else 0),
  {k | ∀ v q, (k ⟨v, ·, q⟩) ∈ annihilatingForms₃ Z (c.1 <| .inr ·) d})) ψ .univ

theorem first_union : first β S' B d ψ ∪ B.comp d d ∅ φ = B.comp d d ψ φ := by
  simp only [first, Chain.comp, Contract.sliced, Set.image2_empty_left, Set.empty_union, Set.biUnion_union, Set.union_assoc]

theorem implies_comp (mov : ∀ k, S.moving k) (pos : 0 < q) (θ : F →ₒ[Qbar] F) :
    letI V := stretch (S := S.prod S') (fun k => (Sum.elim (fun _ => q) 1 k : ℕ)) (Prod.map (.turn (Sum.elim (fun _ => σ.toRingHom) fun _ => .id _)) id '' ((first β S' B d ψ).map θ ∪ B.comp d d ∅ φ))
    Implies V (B.comp d d (ψ.move σ q θ) φ) ∧ Implies (B.comp d d (ψ.move σ q θ) φ) V := by
  let f (m : (S.prod S').Mark) : (S.prod S').Mark := .inl S' (Blocks.Mark.move σ q (m <| .inl ·))
  have : first β S' B d (ψ.move σ q θ) = Prod.map f (θ ∘ ·) '' first β S' B d ψ := .symm <| (image_sliced f (.ofClass θ) _).trans <| congrArg Contract.sliced <| by
    rw [Problem.move, Set.image_image2, Set.image2_image_left]
    exact Set.image2_congr' fun c b => Prod.ext (Prod.ext rfl (funext fun _ => (apply_ite θ ..).trans (by rw [map_zero]; rfl))) rfl
  have l : ∀ w ∈ first β S' B d ψ, ∃ m, w.1 = .inl S' m := Set.iUnion₂_subset (Set.forall_mem_image2.2 fun _ _ _ _ => Set.forall_mem_image.2 fun _ _ => ⟨_, rfl⟩)
  have r : ∀ w ∈ B.comp d d (∅ : Problem (S.prod _) F α) φ, ∃ m, w.1 = .inr S m := Set.iUnion₂_subset <| by
    rintro _ ((⟨_, ⟨⟩, -⟩ | ⟨_, -, _, -, rfl⟩) | ⟨_, rfl⟩) _ ⟨_, -, rfl⟩
    exacts [⟨_, rfl⟩, ⟨.zero, funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩]
  rw [← first_union B d (ψ.move σ q θ), this, ← Set.image_id (B.comp d d ∅ φ)]
  simp only [stretch, Problem.map, Set.image_union, Set.image_image]
  refine implies_union (implies_image fun w m => ⟨rfl, fun u p => iSup_congr fun k => congrArg (fun m => Ideal.map _ (Factor.Mark.ideal m _)) ?_⟩)
    (implies_image fun w m => ⟨rfl, fun u p => iSup_congr fun k => congrArg (fun I => Ideal.map _ (saturate (I ⊔ _))) ?_⟩)
  · obtain ⟨m, h⟩ := l w m; cases k <;> simp [h, f, Blocks.Mark.turn, Blocks.Mark.inl, Blocks.Mark.move, Blocks.Mark.zero, mov]
  · obtain ⟨m, h⟩ := r w m
    cases k <;> simp [h, Blocks.Mark.turn, Blocks.Mark.inr, Blocks.Mark.zero, MvPolynomial.map_id, Factor.Mark.product, Ideal.bot_pow, (p _).ne', pos, p]

end

variable [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasModels] [Module.Flat A Qbar] {X X' : Obj} [mov : X.Moving] [X'.Moving] [Nonempty X.S.ι] (L : Link Z γ X X')

theorem Link.eventually_limit_scaledDefect_comp_eq_zero : ∀ᶠ d in atTop, ∀ᶠ b : ℕ in atTop, ∀ {σ θ} {q : ℕ}, γ.IsSymmetry σ q θ → ∀ a : (X.S.prod X'.S).ι → ℝ, (∀ k, b ≤ a k) →
    γ.limit (scaledDefect (Sum.elim (fun _ => q) 1) a) (L.comp d (L.ψ.move σ q θ)) = 0 := by
  obtain ⟨⟨N, through⟩, n, box⟩ := And.intro (exists_tendsto_flaw_of_join X.var X'.var E.var L.B γ fun _ => rfl) (exists_tendsto_flaw_outer_zero (X ⊗ E).S (E ⊗ X').S γ)
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro L.cycle.1.exists_nat L.cycle.2.exists_nat
  obtain ⟨c, div, p, p'⟩ := ((X ⊗ E).S.eventually_divides.and ((eventually_ge_atTop a).and (eventually_ge_atTop b))).exists
  have big := tendsto_natCast_atTop_atTop.eventually_ge_atTop (c + 1 + n + N)
  refine big.mono fun d l => big.mono fun e l' σ θ q h v high => ?_
  have o : 0 < q := Nat.cast_pos.1 h.pos
  have pos : ∀ k : (X.S.prod X'.S).ι, 0 < Sum.elim (fun _ => q) 1 k := by simp [o]
  obtain ⟨J, _, _, _, _, _, f, g, -⟩ := exists_exhausts (L.ψ.move σ q θ) L.φ L.φ
  have W := (f.image (Prod.map id (Marked.evens ∘ ·))).comp (d := d) (d' := d) L.B (g.image (Prod.map id (Marked.odds ∘ ·)))
  refine tendsto_nhds_unique (W.tendsto (tame_flaw_of_pos pos _)) (through pos (fun j => ⟨through_comp R d d _ _ _ L.B _ _, ((f.image _).outer (g.image _)).1 j, W.1 j⟩) fun z k =>
    box (a₀ := c + 1) (by rintro ((_ | _) | _ | _) <;> simp [o]) f g (fun z k => ?_) (fun z k => ?_) z fun j => le_trans ?_ (k j))
  · convert limit_scaledDefect_move_eq_zero h div (fun j => (lt_add_one _).trans_le (k j)) (x z fun j => by grw [p, ← k]; simp) using 3
    exact funext (Sum.rec (fun j => (ite_eq_left (mov.out j)).symm) fun _ => rfl)
  · convert limit_flaw_one_eq_defect.trans (y z fun j => by grw [p', ← k]; simp) using 3
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  rcases j with (k | k) | k | k <;> first | exact le_sub_iff_add_le.2 l | exact le_sub_iff_add_le.2 (l'.trans (high _))

theorem Link.eventually_moves : ∀ᶠ d in atTop, ∀ {σ θ} {q : ℕ} (h : γ.IsSymmetry σ q θ) (c), γ.IsCycle (L.comp d (L.ψ.move σ q θ)) ∧
    (symmetry h c).half (toH γ (γ.cl (X ⊗ X').var (L.comp d L.ψ))) = toH γ (γ.cl (X ⊗ X').var (L.comp d (L.ψ.move σ q θ))) := by
  obtain ⟨a, x⟩ := L.cycle.1.exists_nat
  obtain ⟨b, reg⟩ := exists_regular γ a x
  filter_upwards [L.eventually_cl, eventually_cl_comp γ (X := X) L.B (lim_constant _) L.cycle.2 b] with d p k σ θ q h c
  refine (k (a₀ := fun _ => q * b) fun z l => reg h z (Sum.rec (fun j => (congrArg (· * b) (ite_eq_left (mov.out j))).trans_le (l (.inl j)))
    fun j => (one_mul b).trans_le (l (.inr j)))).imp_right fun k => ?_
  have (u : Λ _ γ) (v : Λ _ γ) : toH γ (compose (scaled γ) (X := X) (X' := X') (E := E) (L.kernel d) u v) = composeH _ (toH γ (W := X ⊗ E) u) (toH γ (W := E ⊗ X') v) :=
    (congrArg Super.H.of (real_compose ..)).trans (of_compose ..)
  rw [k, p.2, this, half_composeH, half_curve, onH_toH, move_cl h L.cycle.1]; exact (this ..).symm

variable {P : Factor} {m : ℕ} [Transfer.Rational A]

theorem dimAt_eq {X : Variety A} [Embedded X (P.power m)] [Jets.Base X] (g : Good (X.prod X) γ Sum.isLeft curve) (const : ∀ t x, g.move t (γ.const x) = γ.const x) {t b : ℕ}
    {V W : Problem ((P.power m).prod (P.power m)) F α} (reg : ∀ a ≥ fun _ => (b : ℝ), γ.defect W a = 0)
    (z : ∀ a, (∀ k, (b : ℝ) ≤ a k) → γ.limit (scaledDefect ((g.v t).scale Sum.isLeft) a) (stretch ((g.v t).scale Sum.isLeft ·) V) = 0)
    (h : Moves (g.symmetry t) (const t) (γ.cl (square P m).var W) (γ.cl (square P m).var (stretch ((g.v t).scale Sum.isLeft ·) V))) :
    γ.dimAt ((g.v t).scale Sum.isLeft) V b = γ.dim W b :=
  (dimAt_eq_chi (square P m).var (scale_pos g t) z).trans <| (chi_moves g const ((moves_unitLineBundle' g const t b).mul h)).trans <|
    .trans (by simp [Blocks.vol, unitLineBundle]; rfl) (γ.dim_eq_chi (square P m).var reg).symm

set_option maxHeartbeats 800000 in
variable (Z γ) in
include Z in
theorem exists_special [NeZero m] (X : Variety A) [Embedded X (P.power m)] [Jets.Base X] :
    ∃ s : Set F, s.Countable ∧ ∀ (g : Good (X.prod X) γ Sum.isLeft curve) (const), s ⊆ g.tame → Spans g const := by
  have : Nonempty (Fibre.power P m).S.ι := ⟨(0 : Fin m)⟩
  obtain ⟨J, _, L, span⟩ := exists_links Z γ (Fibre.power P m) (Fibre.power P m)
  obtain ⟨d, span, h⟩ := (span.and (eventually_all.2 fun j => (L j).eventually_cl.and ((L j).eventually_limit_scaledDefect_comp_eq_zero.and (L j).eventually_moves))).exists
  refine ⟨⋃ j, ⋃ w ∈ (L j).comp d (L j).ψ, .range w.2, Set.countable_iUnion fun j => .biUnion (.biUnion (.union (.union (((L j).countable.1.image _).image2 Set.countable_univ _)
    (((L j).countable.2.image _).image2 Set.countable_univ _)) (Set.countable_range _)) fun _ _ => (Finset.countable_toSet _).image _) fun _ _ => Set.countable_range _, fun g const tame => ?_⟩
  have eq (j) := first_union (L j).B d ((L j).ψ.map Marked.evens) ((L j).φ.map Marked.odds)
  have same (j t) := implies_comp (σ := (g.v t).conj) (L j).B d ((L j).ψ.map Marked.evens) ((L j).φ.map Marked.odds) (fun _ => rfl) (g.v t).q.pos (g.move t)
  have conj (t) : Sum.elim (fun _ => (g.v t).conj.toRingHom) (fun _ => .id _) = (g.L t).conj := funext fun k => by rw [(g.isUnitLayout_at_each_place t).conj]; cases k <;> rfl
  simp only [conj, move_evens] at same
  let V (j t) := stretch (S := (square P m).S) ((g.v t).scale Sum.isLeft ·) (Prod.map (.turn (g.L t).conj) id ''
    ((first (L j).β _ (L j).B d ((L j).ψ.map Marked.evens)).map (g.move t) ∪ (L j).B.comp d d ∅ ((L j).φ.map Marked.odds)))
  replace same (j t) : letI W := (L j).comp d ((L j).ψ.move (g.v t).conj (g.v t).q (g.move t)); Implies (V j t) W ∧ Implies W (V j t) := by
    unfold V; erw [scale_eq]; exact same j t
  have zero (j) : ∀ᶠ b : ℕ in atTop, ∀ t a, (∀ k, (b : ℝ) ≤ a k) → γ.limit (scaledDefect ((g.v t).scale Sum.isLeft) a) (V j t) = 0 :=
    (h j).2.1.mono fun b z t a l => (limit_eq (same j t) (tame_flaw_of_pos (scale_pos g t) _)).trans (scale_eq g t ▸ z (g.symmetry t) a l)
  have moves (j t) : γ.IsCycle (V j t) ∧ Moves (g.symmetry t) (const t) (γ.cl (square P m).var ((L j).comp d (L j).ψ)) (γ.cl (square P m).var (V j t)) :=
    have ⟨cyc, cl⟩ := (h j).2.2 (g.symmetry t) (const t)
    ⟨cyc.mono fun a => ((same j t).1.defect_eq γ (same j t).2 a).trans, cl.trans (congrArg _ ((same j t).1.cl_eq (same j t).2 cyc).symm)⟩
  refine ⟨J, inferInstance, fun j => { α := _, moved := _, fixed := _, isCycle := (congrArg _ (eq j)).mpr (h j).1.1, tame := fun w m a => ?_, regular := ?_, dim_eq := ?_ },
    by simpa only [eq] using span, by simpa only [eq] using! moves⟩
  · exact tame (Set.mem_iUnion_of_mem j (Set.mem_biUnion ((eq j).le m) ⟨a, rfl⟩))
  · exact (zero j).mono fun b z t => (defectAt_eq (scale_pos g t) b).trans (div_eq_zero_iff.2 (.inl (z t _ fun _ => le_rfl)))
  filter_upwards [zero j, (Class.tendsto_const_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_forall_ge_atTop.2 (h j).1.1)] with b z reg t
  exact (dimAt_eq g const reg (z t) (moves j t).2).trans (congrArg (γ.dim · _) (eq j).symm)

end GaussianVarieties.Fibre.Generic
