import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.CommutingCriterion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.SmallHeightGraph
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ThinCells

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal
open OpHom (ofFEmb)

variable {K R : Type} [OpField K] [OpField R] [Consts K R] {Z : Set Site}

theorem Thin.Layout.agrees_of_keeps {C : Thin K R} (A : C.Layout) {s : R} (o : Lies (A.A ∪ A.B)ᶜ s) {h : ℝ} (z : 0 ≤ h)
    (k : ∀ t > (0 : ℝ), ∀ᶠ N : ℕ in late, Keeps C.thin (C.V (shrink N (t, t))) C.p (C.pad N) (2 * (h / (N + 1)) * (t / (N + 1))) (h / (N + 1)) s) {ε} (p : 0 < ε) :
    A.exchange.Agrees ε (mk₃ fun _ => s) (mk₃ fun _ => s) := ⟨p.le, by
  obtain ⟨T, sub, count, on⟩ := o.exists_countable
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * h / ε)] with t pos big
  let W (N) := {a : K // Lies (C.S ∪ (A.A ∪ A.B)ᶜ) a ∧ C.V (shrink N (t, t)) * a = a}
  have : ∀ N, Nonempty (W N × W N) := fun N => have x : W N := ⟨0, .of_fixed smul_zero, mul_zero _⟩; ⟨x, x⟩
  replace k : ∀ᶠ N : ℕ in late, ∃ x : W N × W N, ‖C.V (shrink N (t, t))‖ - ‖x.1.1‖ ≤ 2 * (h / (N + 1)) * (t / (N + 1)) ∧
      ∀ᶠ j in C.thin, ‖s * (C.pad N j * emb K R x.1) - C.pad N j * emb K R x.2‖ ≤ h / (N + 1) * ‖C.p j‖ := (k t pos).mono fun N ⟨a, b, x, y, l, e⟩ => by
    obtain ⟨g, fix, off⟩ := Free.exists_into (C.countable.union count) (Nominal.lies (a, b)) A.spare
    replace off := lies_prod.1 (off.mono (Set.union_subset (Set.inter_subset_left.trans (Set.union_subset_union_right _ sub)) (A.off_spare.subset_compl_right.trans Set.subset_union_right)))
    have deg {a} (e : C.V (shrink N (t, t)) * a = a) : C.V (shrink N (t, t)) * g • a = g • a := by rw [← (C.lies_V _).fixed (g := g) (fix · <| .inl ·), ← smul_mul', e]
    refine ⟨(⟨_, off.1, deg x⟩, ⟨_, off.2, deg y⟩), by simpa using l, e.mono fun j => le_trans (le_of_eq (.trans (congrArg _ ?_) (rank_smul g _)))⟩
    simp only [smul_sub, smul_mul', smul_emb, on.fixed (g := g) (fix · <| .inr ·), (C.lies_pad ..).fixed (g := g) (fix · <| .inl ·)]
  obtain ⟨x, k⟩ := Filter.skolem.1 k
  rw [area_diag pos.le]; rw [div_le_iff₀ p] at big
  refine A.Rk_agree (a := fun q => (x q.1).1) (b := fun q => (x q.1).2) (ε := fun q => h / (q.1 + 1)) (fun _ => o) (fun _ => ⟨(x _).1.2.1, (x _).2.2.1⟩) (fun _ => ⟨(x _).1.2.2, (x _).2.2.2⟩)
    (by positivity) ((tendsto_stage.eventually k).mono fun q l => by grw [l.1]; field_simp; linarith)
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_stage.mono_right Nat.hyperfilter_le_atTop)))) (fun _ => by positivity)
    (C.eventually (k.mono fun N k => k.2.mono fun _ a => k.2.mono fun _ b => by rintro q rfl rfl rfl _ (rfl | rfl) <;> assumption))⟩

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {𝓣 : F.Two} {G : Set (Op F.lin)}

def Fixes (B : Diagonal.Base 𝓣 G) (s : Op F.Sq) : Prop := ∀ ⦃K R : Type⦄ [OpField K] [OpField R] [Consts K R] [Serves K R] (c : Change (Op F.sqConsts.lin) (Op F.Sq) K R)
  (A : (thin c B).Layout) ⦃Z⦄, A.A ∪ A.B ⊆ Z → c.hom s ∈ A.exchange.fixedElements Z

theorem keeps_leg (B : Diagonal.Base 𝓣 G) {y} (m : y ∈ G) {δ : ℚ} (z : (δ : ℝ) ∈ Set.Ioc 0 1) (size : HasSize (F.incl y.graph) δ 0) {g : 𝔖} (o : Lies B.cells.Sᶜ (g • y))
    {t : ℝ} (l : t ∈ Set.Icc 0 1) (j : Fin 2) : Keeps B.cells.thin (B.cells.V (t, t)) B.cells.p B.cells.e (2 * (10 * δ) * t) (10 * δ) (ofFEmb (![F.leg₁, F.leg₂] j) (g • y)) := by
  have v : Vanishing (pole L) δ (0 : ℚ) (F.incl y.graph) := ⟨z, by simp, by simp, size.mono (by simp) (sq_nonneg _), by simpa using z.1.le⟩
  have k {a b C D} (h : IsLeg (k := F.sqConsts) a (withPowers 𝓣 G) C) (k : IsLeg (k := F.sqConsts) b (withPowers 𝓣 G) D) (d : Disjoint C.S D.S) (o : Lies (C.S ∪ D.S)ᶜ (g • y)) :=
    keeps_of_lowers (Rat.cast_zero (α := ℝ) ▸ h.lowers g (.inl m) (o.mono (by simp)) v) d ((ofFEmb _).lies_iff.2 (o.mono (by simp))) l.2 (by simp [h.rank, l.1, l.2]) (by simp [k.rank, l.1, l.2]) k.target
  have d := B.disjoint.mono Set.subset_union_left Set.subset_union_left
  fin_cases j
  exacts [k B.first B.second d o, (k B.second B.first d.symm (Set.union_comm .. ▸ o)).swap d]

theorem Keeps.map {K' R' ι : Type} [OpField K'] [OpField R'] [Consts K' R'] (j : K →ₒ K') (φ : R →ₒ R') (c : ∀ a, φ (emb K R a) = emb K' R' (j a)) {l : Filter ι} {V p e r ε y} :
    Keeps l V p e r ε y → Keeps l (j V) (j <| p ·) (φ <| e ·) r ε (φ y) := by
  rintro ⟨a, b, x, y, k⟩
  exact ⟨j a, j b, by simpa only [← c, ← map_mul, ← map_sub, OpHom.rank_map, x, y, true_and]⟩

theorem eventually_leg {y : Op F.lin} (b : Bdl (F.incl y.graph)) (j : Fin 2) : ∀ᶠ B in large 𝓣, Fixes B.2 (ofFEmb (![F.leg₁, F.leg₂] j) y) := by
  filter_upwards [eventually_countable_forall.2 fun N => eventually_large (ofFEmb (F.flow (-time L N)) y) 1] with ⟨G, B⟩ m K R _ _ _ _ c A Z sub
  refine Exchange.mem_fixedElements.2 fun J d _ p => ⟨still J _, ⟨lies_mk₃ fun _ => lies_off d _, fun ε => ?_⟩, by rwa [sub_self, norm_zero]⟩
  obtain ⟨⟨g, e⟩, h, big⟩ := And.intro (exists_move_eq J y) (exists_nat_gt (max 0 (scale L * ht (F.incl y.graph))))
  rw [max_lt_iff] at big
  refine A.agrees_of_keeps (h := 10 * h) ((lies_off d _).mono (Set.compl_subset_compl.2 sub)) (by positivity) fun t pos => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop).eventually_ge_atTop (max t h)] with N large
  rw [max_le_iff] at large
  have k := keeps_leg B (m N).1 (δ := h / (N + 1)) (g := g) (t := t / (N + 1)) (by push_cast; exact ⟨div_pos big.1 (by positivity), div_le_one_of_le₀ (by linarith) (by positivity)⟩)
    (graph_ofFEmb (F.flow _) y ▸ (F.hasSize_flow (hasSize_zero.2 ⟨b, le_rfl⟩) _).mono (by push_cast; grw [← big.2, ← exp_time (L := L), Real.exp_neg]; have := scale_pos (L := L); field_simp; rfl) le_rfl)
    (by rw [← map_smul (ofFEmb _), ← e, OpHom.lies_iff]; exact (lies_off d y).mono (Set.compl_subset_compl.2 (A.left.trans (Set.subset_union_left.trans sub))))
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩ j
  replace k := k.map c.j _ (flowed_emb c N)
  have same : ofFEmb (F.flows (time L N) (time L N)) (ofFEmb (![F.leg₁, F.leg₂] j) (ofFEmb (F.flow (-time L N)) (g • y))) = ofFEmb (![F.leg₁, F.leg₂] j) (g • y) := by
    generalize g • y = y; fin_cases j <;> exact Op.graph_inj.1 (by simp)
  rw [← map_move J c.hom c.hom.map_smul', ← map_move J (ofFEmb _) (OpHom.map_smul' _), e, ← same, map_smul (ofFEmb (F.flow _)), mul_div_assoc,
    show shrink N (t, t) = (t / (N + 1), t / (N + 1)) by simp [shrink, div_eq_inv_mul]]
  push_cast at k; exact k

theorem isClosed_fixes (B : Diagonal.Base 𝓣 G) : IsClosed {s | Fixes B s} := by
  simp only [Fixes, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact Exchange.isClosed_fixedElements.preimage (AddMonoidHomClass.isometry_of_norm _ (OpHom.rank_map _)).continuous

theorem eventually_fixes_of (dense : Dense {y : Op F.lin | Bdl (F.incl y.graph)}) (s : Op F.Sq) : ∀ᶠ B in large 𝓣, Fixes B.2 s := by
  have closed : IsClosed {s | ∀ᶠ B in large 𝓣, Fixes B.2 s} := IsSeqClosed.isClosed fun x s h t => by
    simp only [Set.mem_ofPred] at h ⊢; filter_upwards [eventually_countable_forall.2 h] with B h using (isClosed_fixes B.2).isSeqClosed h t
  have leg (j y) := (closed.preimage (AddMonoidHomClass.isometry_of_norm _ (ofFEmb (![F.leg₁, F.leg₂] j)).rank_map).continuous).closure_subset_iff.2 (fun _ b => eventually_leg b j) (dense y)
  refine legs_induction (fun y => ⟨leg 0 y, leg 1 y⟩) (fun a => .of_forall fun B K R _ _ _ _ c A Z sub => c.const a ▸ Exchange.const_mem_fixedElements sub _)
    (fun a b h k => (h.and k).mono fun B h K R _ _ _ _ c A Z sub => map_add c.hom a b ▸ add_mem (h.1 c A sub) (h.2 c A sub))
    (fun a b h k => (h.and k).mono fun B h K R _ _ _ _ c A Z sub => map_mul c.hom a b ▸ mul_mem (h.1 c A sub) (h.2 c A sub)) ?_ closed s
  rintro _ ⟨u, rfl⟩ h
  rw [Ring.inverse_unit]; exact h.mono fun B h K R _ _ _ _ c A Z sub => Exchange.inv_mem_fixedElements (x := u.map c.hom.toMonoidHom) sub (h c A sub)

end FormsAsCovers.Summit.Prime.Yoneda
