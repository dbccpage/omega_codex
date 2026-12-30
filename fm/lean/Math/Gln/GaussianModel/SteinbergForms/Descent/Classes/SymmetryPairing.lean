import Gln.GaussianModel.SteinbergForms.Descent.Classes.Limit

noncomputable section
namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Variety
open Nullstellensatz (FlatExt)

set_option linter.unusedSectionVars false

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
  [Tensor K] [Complete K] [IsRich K] {j j' : PartialFieldEmb F.const K} {e : G → ℝ} {v w : ℝ} {U V : Set Site} {τ : Scaling G} {f : F.Hom F τ} {σ : SitedFieldEmbedding K K}
  {y z : Cyc K F} {M : Frame Ω G P}

variable (j j' f σ) in
def Twists : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : Ω.Sub ι⦄, F.const A → σ (j A) = j' (f.emb A)

theorem IsBundle.sym (b : y.IsBundle j v) (flat : FlatExt F.const.incl) (h : Twists j j' f σ) (small : (τ.app y.cell).supp ⊆ S.nhd) :
    (y.sym f σ).IsBundle j' (size G Unit v * max ‖τ.scale‖ ‖τ.scale⁻¹‖) := by
  obtain ⟨N, _, _, _, X, x, i, fr, a⟩ := exists_ext flat j
  let R := overOf (x.toHom F) (x.target_like fr.le) a
  obtain ⟨R'⟩ : Nonempty (F.Over j') := inferInstance
  have : Nonempty (Frame Ω G P) := ⟨y.frame⟩
  let c := R'.hom.comp f le_rfl (one_mul τ).symm
  obtain ⟨W, fr⟩ : ∃ W : _ → _, ∀ T ∈ F.frames, W (R.hom.frame T) = c.frame T :=
    ⟨c.frame ∘ Function.invFunOn x.frame S.frames, fun T m => congrArg c.frame (x.injOn_frame.leftInvOn_invFunOn (F.subset m))⟩
  obtain ⟨θ, t⟩ : ∃ θ : PartialFieldEmb i.range R'.N, ∀ (ι : Type) [Finite ι] (A : K.Sub ι), θ (i A) = R'.emb (σ A) := ⟨(R'.emb.comp σ).compPartialFieldEmb i.invOn, by simp⟩
  have em {A : Ω.Sub Unit} (m : F.const A) : θ (R.hom.emb A) = c.emb A := by rw [R.comm m, t, h m]; exact (R'.comm (f.const m)).symm
  have all {p : _ → Prop} (h : ∀ T ∈ F.frames, p (R.hom.frame T)) {T} (m : T ∈ R.ground.frames) : p T := m.elim fun T m => m.2 ▸ h T m.1
  let k : R.ground.Hom R'.ground τ := by
    refine ⟨θ, W, ?_, all (p := (W · ∈ R'.ground.frames)) ?_, all (p := fun T => (W T).width = τ.scale * T.width) ?_,
      all (p := fun T => (W T).sites = T.sites) ?_, all (p := fun T => ∀ g, W (T.translate g) = (W T).translate (τ.aut g)) ?_,
      all (p := fun T => ∀ g, W (T.move g) = (W T).move g) ?_, all (p := fun T => θ T.space = (W T).space) ?_, ?_⟩
    · rintro _ _ _ ⟨A, -, rfl⟩; exact R'.const_eq.ge ⟨_, trivial, (t ..).symm⟩
    · intro T m; rw [fr T m]; exact c.mem m
    · intro T m; rw [fr T m, c.width_eq m, R.hom.width_eq m]; simp
    · intro T m; rw [fr T m, c.sites_eq m, R.hom.sites_eq m]
    · intro T m g; rw [fr T m, ← c.frame_translate m, ← fr _ (F.translate_mem m g), R.hom.frame_translate m]; rfl
    · intro T m g; rw [fr T m, ← c.frame_move m, ← fr _ (F.move_mem m g), R.hom.frame_move m]
    · intro T m; rw [fr T m, ← R.hom.map_space m, em (F.const_space m), c.map_space m]
    intro T T' ψ m m'
    obtain ⟨T, m, rfl⟩ : T ∈ R.hom.frame '' F.frames := m
    obtain ⟨T', m', rfl⟩ : T' ∈ R.hom.frame '' F.frames := m'
    rw [R.hom.disjoint m m', R.fits_iff m, R.fits_iff m']; intro d p q
    rw [fr T m, fr T' m', ← c.map_D m m' d p q, ← em (F.const_D m m' d p q), R.hom.map_D m m' d p q, Scaling.one_app]
  refine ⟨R', ?_⟩
  convert (b.sheaf R).map k (R'.like.bound_eq.trans R.like.bound_eq.symm) fun _ => R'.like.nhd_eq ▸ small
  exact Sheaf.ext (funext fun _ => (fr _ y.mem).symm) rfl (t ..).symm

theorem Twists.top (h : Twists j j' f σ) (y : Cyc K F) : ((y.sym f σ).term j').top j' = σ ((y.term j).top j) := by
  simp [Term.top, term, h (F.const_space y.mem), f.map_space y.mem]

theorem Twists.null (h : Twists j j' f σ) (p : y.Valid U) (r : Root F M y.cell U) : ((y.sym f σ).term j').null j' (f.frame M) = σ ((y.term j).null j M) := by
  rw [Term.null, h.top]
  simp [Term.null, term, h (F.const_space y.mem), h (F.const_space r.mem), f.map_space y.mem, f.map_space r.mem, h (p.const_D r),
    f.map_D r.mem y.mem (r.off.mono_left p.sites).symm r.fits p.fits]

theorem Valid.sym (p : y.Valid U) (b : (y.sym f σ).IsBundle j v) : (y.sym f σ).Valid U := ⟨b.fits, (f.sites_eq y.mem).trans_subset p.sites, σ.on p.on⟩

theorem Twists.pair (h : Twists j j' f σ) (k : ∀ g, e (τ.aut g) = e g) (b : y.IsBundle j v) (c : z.IsBundle j v) (b' : (y.sym f σ).IsBundle j' v)
    (c' : (z.sym f σ).IsBundle j' v) : pair j' e (y.sym f σ) (z.sym f σ) = G.vol τ.scale ^ 3 * pair j e y z := by
  obtain ⟨U, u, p⟩ := b.exists_valid; obtain ⟨s, V, n, d, q⟩ := c.exists_apart u
  have m : (z.sym f σ).move s = (z.move s).sym f σ := by simp [Cyc.move, Cyc.sym, f.frame_move z.mem]
  replace c := c.move s; replace c' := m ▸ c'.move s
  obtain ⟨R⟩ : Nonempty (F.Over j) := inferInstance
  obtain ⟨R'⟩ : Nonempty (F.Over j') := inferInstance
  rw [← pair_move s, ← pair_move (z := z) s, m, b.pair_eq_integral c R, b'.pair_eq_integral c' R', ← integral_const_mul,
    ← τ.preserving.integral_comp τ.aut.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun g => ?_); beta_reduce; rw [k, mul_left_comm]; congr 1
  generalize z.move s = z at *
  have ev (x : Unit × Fin 2 → ℝ) (p : MvPolynomial _ ℝ) : (p.bind₁ fun k => .C (τ.scale k.2) * .X k).eval x = p.eval fun k => τ.scale k.2 * x k := by
    induction p using MvPolynomial.induction_on <;> simp [*]
  suffices (poly R' (y.sym f σ) (z.sym f σ) (τ.aut g)).bind₁ (fun k => .C (τ.scale k.2) * .X k) = .C (G.vol τ.scale ^ 3) * poly R y z g by
    have := congrArg (MvPolynomial.eval 0) this; rw [ev] at this; simpa using this
  refine poly_ext F (max (width G v) ‖fun a => width G v / τ.scale a‖) (u.union n) fun M w => ?_
  have w' : Wide F M (width G v) (U ∪ V) := ⟨w.mem, fun a => le_of_max_le_left (w.le a), w.off⟩
  have := b'.number_eq (g := τ.aut g) c' R' (p.sym b') (q.sym c') d ⟨f.mem w.mem, fun a => by
    rw [f.width_eq w.mem]; exact (div_le_iff₀' (τ.scale_pos a)).1 ((Width.le_norm (fun a => width G v / τ.scale a) a).trans (le_of_max_le_right (w.le a))),
    f.sites_eq w.mem ▸ w.off⟩
  simp only [f.width_eq w.mem, Pi.mul_apply] at this
  rw [ev, ← this, map_mul, MvPolynomial.eval_C, ← b.number_eq c R p q d w', number, number, Term.pairing, Term.pairing, ← map_inv, ← f.frame_translate w.mem, h.top, h.top,
    h.null p (b.root w' Set.subset_union_left), h.null q ((c.root w' Set.subset_union_right).translate _), ← f.map_space w.mem, ← h (F.const_space w.mem),
    ← f.unit_eq y.mem, ← f.unit_eq z.mem, ← f.unit_eq w.mem]
  have := G.vol_pos τ.scale_pos
  simp only [← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, sym_frame]; field_simp

variable (G) in
def width₁ (v : ℝ) : ℝ := max (width G v) (Sheaf.exists_reach G Unit Unit (size G Unit v)).choose

theorem IsBundle.exists_rk_null (b : y.IsBundle j v) (p : y.Valid U) :
    ∃ φ : Width → ℝ, Continuous φ ∧ ∀ M, Wide F M (width₁ G v) U → rk ((y.term j).null j M) = M.unit * φ M.width := by
  obtain ⟨R⟩ : Nonempty (F.Over j) := inferInstance
  have h := ((Sheaf.exists_reach G Unit Unit _).choose_spec (b.sheaf R) id fun _ => 1).1
  generalize (R.sheaf y).poly R.X id (fun _ => 1) = q at h
  refine ⟨fun w => rk y.frame.space * G.vol w - y.frame.unit * q.eval (w ·.2), by unfold DimGroup.vol; have := q.continuous_eval; fun_prop, fun M w => ?_⟩
  have r := b.root ⟨w.mem, fun a => le_of_max_le_left (w.le a), w.off⟩ le_rfl
  have := (R.sheaf y).term_number (M := R.tuple M) (π := id) (g := fun _ => 1)
  rw [h (R.tuple M), R.sheaf_term, Cycle.Term.number, R.term_null p.term r, R.term_top, Ground.Over.pow_unit, R.tuple_space w.mem, ← Hom.map_inf, Emb.excess_hom_eq, inv_one,
    Frame.translate_one, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (p.term.null_le r), (On.indep_compl p.term.on_top (On.mono (on_space w.mem) w.off.subset_compl_left)).rk_inf,
    R.tuple_unit w.mem, div_eq_iff M.unit_pos.ne', j.rk_eq (F.const_space w.mem), M.rk_space, show (R.sheaf y).unit = _ from R.tuple_unit y.mem,
    show rk ((y.term j).top j) = rk y.frame.space by simp [Term.top, term, j.rk_eq (F.const_space y.mem)]] at this
  · simp [R.hom.width_eq w.mem] at this; linarith
  all_goals first
    | exact fun _ => R.ground.subset (R.hom.mem w.mem)
    | exact R.liesOn (p.mono (R.tuple_sites w.mem ▸ w.off.subset_compl_right))
    | exact fun _ a => (le_of_max_le_right (w.le a)).trans (by simp [R.hom.width_eq w.mem])

theorem pair_translate {u : S.Var} {j : PartialFieldEmb u.const K} {x y z : Cyc K u.toGround} {g : G} (a : x.IsBundle j v) (b : y.IsBundle j v) (c : z.IsBundle j v)
    (inv : ∀ h, e (h * g) = e h) (ker : ∀ ψ, x.frame.K u.pt ψ = y.frame.K u.pt (g • ψ)) (cell : g • x.cell = y.cell.about g) (rel : x.rel = y.rel)
    (wd : x.frame.width = y.frame.width) (st : x.frame.sites = y.frame.sites) : pair j e x z = pair j e y z := by
  obtain ⟨U, n, p⟩ := b.exists_valid; obtain ⟨s, V, k, d, q⟩ := c.exists_apart n
  obtain ⟨R⟩ : Nonempty (u.Over j) := inferInstance
  have o : x.Valid U := ⟨a.fits, st ▸ p.sites, rel ▸ p.on⟩
  have sp : x.frame.space = y.frame.space := by simpa [x.frame.K_zero, y.frame.K_zero] using ker 0
  have un : x.frame.unit = y.frame.unit := mul_right_cancel₀ (G.vol_pos y.frame.width_pos).ne' (by rw [← y.frame.rk_space, ← sp, x.frame.rk_space, wd])
  rw [← pair_move s, ← pair_move (z := z) s, a.pair_eq_integral (c.move s) R, b.pair_eq_integral (c.move s) R, ← integral_mul_right_eq_self _ g]
  simp only [inv]; congr! 4 with h
  refine poly_ext u.toGround (width G v) (n.union k) fun M w => ?_
  rw [← a.number_eq (c.move s) R o q d w]; refine .trans ?_ (b.number_eq (c.move s) R p q d (M := M.translate g⁻¹) ⟨u.translate_mem w.mem _, w.le, w.off⟩)
  have r := a.root w Set.subset_union_left
  have m := u.translate_mem y.mem g; have d := (r.off.mono_left o.sites).symm; have d' : Disjoint M.sites (y.frame.translate g).sites := (r.off.mono_left p.sites).symm
  have f : S.Fits (y.frame.translate g) x.cell := ⟨u.subset m, o.fits.small, o.fits.wide.trans wd.le⟩
  have D : M.D x.frame x.cell = M.D (y.frame.translate g) x.cell := by
    have {X} (c : u.const X) : X ≤ M.D x.frame x.cell ↔ X ≤ M.D (y.frame.translate g) x.cell := by
      rw [u.le_D_iff r.mem x.mem d r.fits o.fits c, u.le_D_iff r.mem m d' r.fits f c]; simp [Frame.box, ker, sp]
    exact ((this (o.const_D r)).1 le_rfl).antisymm ((this (u.const_D r.mem m d' r.fits f)).2 le_rfl)
  rw [Frame.D_translate_right, cell, ← inv_inv g, ← Frame.D_translate_left] at D
  simp [number, Term.pairing, Term.null, Term.top, term, un, D, sp, rel]

end SteinbergForms.Cyc
