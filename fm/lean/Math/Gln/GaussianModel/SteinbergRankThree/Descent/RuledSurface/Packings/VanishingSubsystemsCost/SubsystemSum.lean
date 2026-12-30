import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.VanishingSubsystemsCost.VolumeDecrease

noncomputable section
namespace SteinbergRankThree.Surface.Var.Fresh
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge Hodge.Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {z : P}
  {o : v.Fresh z} {T : Frame Ω G P} {E E' α : Profile G} {X Y Y' Z Z' D : Sys Ω} {N A B B' C C' : Ω.Sub Unit}
  {δ δ' e e' ε θ η Λ : ℝ}

omit [IsRich Ω] in
theorem cls_sup_add_le {V : Hodge.Variety Ω} {R : Ω.Sub Unit} (x : V.Finite (sys N A)) (c : V.const C) (c' : V.const C') (k : V.const R)
    (l : C ⊔ C' ≤ N) (i : R ≤ C ⊓ C') (r : exc R A = exc N A) : V.cls (sys (C ⊔ C') A) + V.cls (sys R A) ≤ V.cls (sys C A) + V.cls (sys C' A) := by
  have pos := (Sys.over_sys.1 x.over).2.2
  have e {M} (a : R ≤ M) (b : M ≤ N) : exc M A = exc N A := le_antisymm (by gcongr) (by rw [← r]; gcongr)
  have f {M} (m : V.const M) (a : R ≤ M) (b : M ≤ N) := x.sub m b (e a b ▸ pos)
  obtain ⟨i₁, i₂⟩ := le_inf_iff.1 i; obtain ⟨l₁, l₂⟩ := sup_le_iff.1 l
  refine sub_nonneg.1 <| (sum_cls_nonneg (c := ![1, 1, -1, -1]) (Y := ![sys C A, sys C' A, sys (C ⊔ C') A, sys R A]) (fun a _ => ?_)
    (by simp [Fin.sum_univ_four]) fun M m Λ p => ?_).trans_eq (by simp [Fin.sum_univ_four]; abel)
  · fin_cases a; exacts [f c i₁ l₁, f c' i₂ l₂, f (Class.sup _ c c') (le_sup_of_le_left i₁) l, f k le_rfl (i₁.trans l₁)]
  have h : (sys (C ⊔ C') A * M).raw V.const Λ + (sys R A * M).raw V.const Λ ≤ (sys C A * M).raw V.const Λ + (sys C' A * M).raw V.const Λ := by
    obtain ⟨Q, B, U, oC, oC', oR, oA, oQ, oB, rfl⟩ := M.exists_apart₄ C C' R A
    simp only [sys_mul oC oA oQ oB, sys_mul oC' oA oQ oB, sys_mul oR oA oQ oB, sys_mul (Class.sup _ oC oC') oA oQ oB, Sys.raw_sys_eq_unnormalisedHull]
    grw [← unnormalisedHull_submodular p (C ⊓ Q), sup_idem, inf_idem, ← inf_inf_distrib_right, ← (On.indep_compl oC oQ).sup_inf (On.indep_compl oC' oQ), i]
  simp only [Fin.sum_univ_four, Matrix.cons_val, Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, r, e i₁ l₁, e i₂ l₂, e (le_sup_of_le_left i₁) l]
  have := m.pos
  linear_combination h / (exc N A * M.rank)

theorem cost_exists_self_inter_add_area_le [v.Pointed] (o : v.Fresh z) (l : θ < 1) : ∃ δ > 0, ∀ (E : Profile G) (X Y Y' Z : Sys Ω), tsupport E ⊆ interior S.nhd →
    o.var.variety.Finite X → Y.IsSub o.old.const X → Y'.rank = X.rank → Z.rank = X.rank → o.Van E δ Z X → o.Van E δ Y' Y →
      ∃ a b, Nef a ∧ Nef b ∧ v.variety.cls Z ≤ a ∧ a ≤ b ∧ b ≤ v.variety.cls X ∧ b - a ≤ v.variety.cls Y - v.variety.cls Y' ∧
        ∀ u > S.bound * E.peak, (u • v.H + a) ⬝ (u • v.H + a) + θ * E.area ≤ (u • v.H + b) ⬝ (u • v.H + b) := by
  obtain ⟨δ, δ0, cost⟩ := o.exists_volume_le (Real.sqrt_nonneg θ) ((Real.sqrt_lt' one_pos).2 (by simpa))
  refine ⟨δ / 2, half_pos δ0, ?_⟩
  rintro E _ _ Y' Z small x ⟨R, N, A, kR, iR, rfl, rfl⟩ r' r h h'
  obtain ⟨C, B, rfl, c, i, j, b, h⟩ := van_sys.1 h
  obtain ⟨C', B', rfl, c', i', j', b', h'⟩ := van_sys.1 h'
  simp only [Sys.rank_sys] at r r'
  have fin : v.variety.Finite (sys N A) := (sys N A).sys_source ▸ o.incl.towerHom.finite x
  have pos := (Sys.over_sys.1 x.over).2.2
  have e {C M} (r : exc C A = exc N A) (a : C ≤ M) (b : M ≤ N) : exc M A = exc N A := le_antisymm (by gcongr) (by rw [← r]; gcongr)
  have le {M M'} (m : v.const M) (m' : v.const M') (a : C ≤ M) (b : M ≤ M') (n : M' ≤ N) : v.variety.cls (sys M A) ≤ v.variety.cls (sys M' A) :=
    cls_le_of_incl (Sys.incl_sys b (by simp) (by simp [e r a (b.trans n), e r (a.trans b) n]))
      (fin.sub m (b.trans n) (e r a (b.trans n) ▸ pos)) (fin.sub m' n (e r (a.trans b) n ▸ pos))
  have k := Class.sup _ c c'; have k' := Class.sup _ c (o.le.const kR)
  have s := sup_le_sup_left i' C; have t := sup_le i iR
  refine ⟨_, _, nef_cls _, nef_cls _, le c k le_rfl le_sup_left (s.trans t), le k k' le_sup_left s t,
    le k' (Sys.over_sys.1 fin.over).1 le_sup_left t le_rfl, ?_, fun u w => le_trans ?_ (cost (small.trans interior_subset)
      (x.over.mono le_rfl o.var.tower.le_field) fin (van_sys.2 ⟨_, _, rfl, k, s.trans t, sup_le j (j'.trans iR), ?_, h.sup h'⟩)
      (Sys.isSub_sys k' t A) (Sys.isSub_sys k s A) (Sys.isSub_sys kR le_sup_right A) (by simpa using e r le_sup_left (s.trans t))
      (by simpa using e r' i' iR) u w)⟩
  · have := cls_sup_add_le fin k (o.le.const kR) c' (sup_le (s.trans t) iR) (le_inf le_sup_right i') r'
    rwa [sup_assoc, sup_of_le_right i', add_comm _ (v.variety.cls (sys R A)), ← sub_le_sub_iff] at this
  · have := E.area_nonneg
    gcongr; simp [Real.sq_sqrt']
  · grw [excess_sup_le₂, b, b', e r' i' iR]; linarith

end SteinbergRankThree.Surface.Var.Fresh
