import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.VanishingSubsystemsCost.VanishingCalculus
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.WideVolume
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity

noncomputable section
namespace SteinbergRankThree.Surface.Var.Fresh
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge Hodge.Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {z : P}
  {o : v.Fresh z} {T : Frame Ω G P} {E E' α : Profile G} {X Y Y' Z Z' D : Sys Ω} {N A B B' C C' : Ω.Sub Unit}
  {δ δ' e e' ε θ η Λ : ℝ}

theorem VanishesOnCellModulo.eventually_excess_le_add_area_mul (h : o.VanishesOnCellModulo E C B) (c : o.old.const C') (m : T ∈ o.old.frames) (f : S.Fits T E) (oB : On T.sitesᶜ B) (oC : On T.sitesᶜ C')
    (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ M, o.old.const M → M ≤ T.space →
      T.unit * E.area * exc C' B ≤ exc (C' ⊓ T.space) (M ⊔ C ⊓ T.space) + E.area * (exc M (B ⊔ T.K v.pt α) / α.area) + ε := by
  have b : o.centre.dom T (o.value B) := ⟨o.field_value h.1, o.value.on h.1 oB⟩
  have u (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext; simp
  have t := o.centre.excess_jets_le_excess_mark (U := ⊥) m f v.tower.small (by simp) (o.centre.fieldAt_bot.ge b.1) b.2 p
  rw [Level.thin_bot] at t
  filter_upwards [t] with α t M k l
  have K := o.var.field_K m α
  have e : exc M (T.mark z α (o.value B)) = exc M (B ⊔ T.K v.pt α) := by
    rw [← o.excess_value_eq k (Class.sup _ h.1 K), o.value.map_sup h.1 K, o.value_K m, Frame.mark, u, u, ← sup_inf_assoc_of_le _ (T.K_le ..), inf_comm,
      excess_inf_right_of_le₂ l, sup_comm]
  have j := o.centre.excess_inf_space_jets₂ m f b c oC
  have i := h.2.le_jets m f b.2
  replace t := t o.centre (.refl _) rfl M k (by rwa [u])
  rw [u] at i j
  rw [← o.excess_value_eq c h.1, ← j, ← e, add_assoc]
  refine (excess_triangle₄ _ (M ⊔ C ⊓ T.space) _).trans (add_le_add le_rfl ((excess_sup_le₂ ..).trans ?_))
  rwa [excess_eq_zero₂.2 i, add_zero]

theorem Low.frequently_hull [v.Pointed] (h : o.Low E (δ * X.rank) Z) (x : o.IsOverBaseField X) (d : D.IsSub v.const X) (s : Z.IsSub v.const D) (t : Y.IsSub o.old.const D)
    (r : Z.rank = X.rank) (r' : Y.rank = X.rank) (small : tsupport E ⊆ S.nhd) (w : 0 < η) (wide : S.bound * E.peak ≤ η) (l : 0 < Λ) (e : 0 < ε) :
    ∃ᶠ p in v.variety.pads η, letI f (X : Sys Ω) (Λ) := (p.1 * X).hull v.const (p.2 * Λ) / p.2
      f Z (2 * Λ) + E.area * (1 - δ) ≤ f D (2 * Λ) + (2 + E.area / Λ) * (f X (2 * Λ) - f X Λ) + ε := by
  have rD := d.rank_le.antisymm (r ▸ s.rank_le)
  obtain ⟨R, N, A, kR, iR, rfl, rfl⟩ := d
  obtain ⟨C, -, iC, rfl⟩ := Sys.isSub_sys_iff.1 s
  obtain ⟨C', kC, iC', rfl⟩ := Sys.isSub_sys_iff.1 t
  obtain ⟨B, b, h⟩ := low_sys.1 h
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 x
  obtain ⟨U, u, oN, oA, oB, oC, oC', oR⟩ := Site.exists_large ((eventually_on N).and <| (eventually_on A).and <| (eventually_on B).and <|
    (eventually_on C).and <| (eventually_on C').and (eventually_on R))
  obtain ⟨T, m, rfl, j⟩ := o.old.exists_frame_off u w
  have m' := o.le.frames m
  have u0 := T.unit_pos
  intro k
  replace k := v.tower.eventually_pads.1 k T m' rfl
  rw [Level.thin_bot] at k
  obtain ⟨α, k, f, cost⟩ := (k.and <| (Level.thin_bot ▸ v.tower.thin_fits m').and <| (h.enlarge le_sup_right (Class.sup _ a h.1)).eventually_excess_le_add_area_mul kC m
    ⟨v.subset m', small, wide⟩ (On.compl (Class.sup _ oA oB) j) (On.compl oC' j) (ε := ε * (T.unit * exc N A)) (by positivity)).exists
  have a0 := Divisor.area_pos.2 f.ne_zero
  have hull {C} (o : On U C) (Λ) : (v.pad T α * sys C A).hull v.const (1 / α.area * Λ) / (1 / α.area) =
      rawHull v.const (Λ / α.area) (C ⊓ T.space) (A ⊔ T.K v.pt α) / (T.unit * exc C A) := by
    have p := On.compl T.on_space j.symm; have q := On.compl (T.on_K v.pt α) j.symm
    rw [mul_comm, pad, sys_mul o oA p q, Sys.hull_sys, excess_inf_sup_of_on_compl₂ o oA p q, S.exc_K f.fits, one_div_mul_eq_div]
    field_simp
  obtain ⟨M, kM, min⟩ := o.exists_minimiser (Class.inf _ n (o.old.const_space m)) (Class.sup _ a (o.var.field_K m α)) (Λ := 2 * Λ / α.area) (by positivity)
  refine k ?_
  simp only [Sys.rank_sys] at r r' rD b
  simp only [hull oN, hull oC, hull oR, r, rD]
  have E0 := E.area_nonneg
  have h₁ := cost M kM (min.le.trans inf_le_right)
  have h₂ := rawHull_le (N := C ⊓ T.space) (A := A ⊔ T.K v.pt α) min.nonneg min.mem
  have h₃ := min.excess_le_rawHull (Class.inf _ kR (v.const_space m')) (inf_le_inf_right _ iR)
  have h₄ := min.tangent (Λ' := Λ / α.area) (by positivity)
  have h₅ : (1 - δ) * exc N A ≤ exc C' (A ⊔ B) := by linarith [excess_triangle₄ C' (A ⊔ B) A, excess_sup_le₂ A B A, excess_self₃ A]
  grw [← h₅, iC', exc_sup_eq_sub_of_le (inf_le_inf_right _ iC), ← le_sup_left (a := A) (b := B)] at h₁
  dsimp only at h₃ h₄
  generalize rawHull v.const (Λ / α.area) (N ⊓ T.space) _ = c at h₄ ⊢
  generalize rawHull (ι := Unit) v.const (2 * Λ / α.area) = F at h₂ h₃ h₄ ⊢
  linear_combination (norm := (apply le_of_eq; field)) (h₁ + h₂ + h₃ + (2 + E.area / Λ) * h₄) / (T.unit * exc N A)

theorem exists_volume_le [v.Pointed] (o : v.Fresh z) (p : 0 ≤ θ) (l : θ < 1) : ∃ δ > 0, ∀ {E : Profile G} {X D Y Z : Sys Ω}, tsupport E ⊆ S.nhd → o.IsOverBaseField X →
    v.variety.Finite X → o.Van E δ Z X → D.IsSub v.const X → Z.IsSub v.const D → Y.IsSub o.old.const D → Z.rank = X.rank → Y.rank = X.rank →
      ∀ u > S.bound * E.peak, (u • v.H + v.variety.cls Z) ⬝ (u • v.H + v.variety.cls Z) + θ ^ 2 * E.area ≤
        (u • v.H + v.variety.cls D) ⬝ (u • v.H + v.variety.cls D) := by
  obtain ⟨δ, δ0, pow⟩ := o.exists_van_pow p l
  refine ⟨δ, δ0, fun {E X D Y Z} small x fin h d s t r r' u wide => ?_⟩
  have b0 := mul_nonneg S.bound_pos.le E.peak_nonneg
  have u0 := b0.trans_lt wide
  have E0 := E.area_nonneg
  let vol (X) := (u • v.H + v.variety.cls X) ⬝ (u • v.H + v.variety.cls X)
  obtain ⟨Λ, l0, lX, lD, lZ⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop (vol X)).and <| (eventually_ge_atTop (vol D)).and
    (eventually_ge_atTop (vol Z))).exists
  suffices ∀ ε > 0, vol Z + θ ^ 2 * E.area ≤ vol D + (7 + θ ^ 2 * E.area + 2 * (θ ^ 2 * E.area / Λ)) * ε from le_of_forall_pos_le_add fun γ g =>
    let ⟨ε, e, l⟩ := exists_pos_mul_lt g _; (this ε e).trans (add_le_add le_rfl l.le)
  intro ε e
  have fD := fin.of_isSub d ((r ▸ x.pos).trans_le s.rank_le)
  obtain ⟨m, hull, van, m0⟩ := ((frequently_hull_pads (V := v.variety) (v.tower.toPolarised_eq ▸ v.isAdditive _) (by simp) (fun _ => v.tower.tendsto_pads)
    (X := ![Z, D, X, X]) (Λ := ![2 * Λ, 2 * Λ, 2 * Λ, Λ]) (fun i => by fin_cases i; exacts [fD.of_isSub s (r ▸ x.pos), fD, fin, fin]) u0
    (fun i => by fin_cases i <;> simp [l0.le]) e).and_eventually ((pow E Z X x h ε e).and (eventually_gt_atTop 0))).exists
  have q : 0 ≤ θ * m := by positivity
  have t' : (Y ^ m).IsSub o.old.const (D ^ m) := by
    have y : o.IsOverBaseField Y := by
      obtain ⟨_, _, _, -, -, rfl, rfl⟩ := d
      obtain ⟨_, c, -, rfl⟩ := Sys.isSub_sys_iff.1 t
      exact ⟨t.source, by simpa using x.2, r' ▸ x.pos⟩
    obtain ⟨C, N, A, c, k⟩ := t
    obtain ⟨C, N, A, -, i, j, k⟩ := Sys.IsSub.pow ⟨C, N, A, o.le.const c, k⟩ d.source m
    exact ⟨C, N, A, by simpa [← j] using (y.pow m).1, i, j, k⟩
  obtain ⟨p, cost, hull⟩ := ((van.low.frequently_hull (x.pow m) (d.pow fin.over.1 m) (s.pow d.source m) t' (by simp [r]) (by simp [r'])
    ((Divisor.tsupport_smul_subset ..).trans small) (η := u * m) (Λ := m ^ 2 * Λ) (ε := m ^ 2 * ε) (by positivity)
    (by grw [Divisor.peak_smul, max_eq_left q, mul_left_comm, l, wide.lt, one_mul, mul_comm]) (by positivity) (by positivity)).and_eventually
    (eventually_all.2 hull)).exists
  have h₀ := (abs_le.1 (hull 0)).1; have h₁ := (abs_le.1 (hull 1)).2; have h₂ := (abs_le.1 (hull 2)).2; have h₃ := (abs_le.1 (hull 3)).1
  simp only [Matrix.cons_val, Stage.variety_const, ← div_div, mul_assoc p.2] at h₀ h₁ h₂ h₃
  rw [min_eq_left (by first | exact lX | linarith)] at h₀ h₁ h₂ h₃
  simp only [Divisor.area_smul, max_eq_left q, mul_left_comm (2 : ℝ)] at cost
  generalize (m ^ 2 * (2 * Λ) : ℝ) = L at h₀ h₁ h₂ cost
  generalize p.2 * (m ^ 2 * Λ) = L' at h₃ cost
  dsimp only [vol]
  linear_combination (norm := (apply le_of_eq; field)) cost / (m ^ 2 : ℝ) + h₀ + h₁ + (2 + θ ^ 2 * E.area / Λ) * (h₂ + h₃)

end SteinbergRankThree.Surface.Var.Fresh
