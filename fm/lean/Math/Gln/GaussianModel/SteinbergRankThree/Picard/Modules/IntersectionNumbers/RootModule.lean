import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.ThickJets

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Lower

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {E : Profile G} {g : G} {V : Set G}

theorem exists_quotient (cell : IsCell S E) (pos : 0 < E 1) (m : V ∈ 𝓝 g) : ∃ W ∈ 𝓝 g, ∃ t > 0, ∀ᶠ β : Profile G in thin G, ∀ ψ : Profile G, ψ ≠ 0 →
    tsupport ψ ⊆ W → ψ.peak ≤ t → ∀ w, ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ᶠ γ : Profile G in thin G, ∀ u ≥ 1, ∀ {R p N A Q q₁ q₂}, Based v R p N A Q → u ≤ R.width →
      Sized v u w q₁ → Sized v u w q₂ → ∀ᶠ α in thin G ×ˢ thin G, ∀ {T T' Z}, Sized v u w T → Sized v u w T' → Disjoint T.sites T'.sites →
        Disjoint (T.sites ∪ T'.sites) Q → v.const Z → On Q Z → NearlyInThickJets v R p N A Z γ (u • E) δ → ∃ J,
          T.K v.pt (u • β) ⊔ T.D T' (u • ψ) ⊔ (R.D T' (u • β) ⊔ Z) ≤ J ∧ v.field J ∧ On (T.sites ∪ T'.sites ∪ Q) J ∧
          (1 - ε) * (T.unit * (u • β).area * (T'.unit * (u • ψ).area * (R.unit * (u • β).area)) * (p.unit * γ.area * exc N A)) ≤
            exc (T.space ⊓ T'.space ⊓ (R.space ⊓ (p.space ⊓ N))) J ∧
          ∀ M : Sys Ω, M.Over v.const v.field → ∀ c ≥ 0, (∀ h ∈ V, (1 - δ) * c ≤ (M * moved v h (sys N A)).hull v.const c) →
            (1 - ε) * c ≤ (M * (v.pad q₁ α.1 * v.pad q₂ α.2) * sys (T.space ⊓ T'.space ⊓ (R.space ⊓ (p.space ⊓ N))) J).hull v.const c := by
  obtain ⟨U, mu, mix⟩ := thin_le_hull_thick v m
  obtain ⟨F, ⟨le, sf, su, zf⟩, pos⟩ := exists_pos ((thin_le_profile pos).and
    ((Scaling.inner g).tendsto_app_thin.eventually ((eventually_thin_fitsWideFrames S).and ((thin_support mu).and thin_ne_zero))))
  obtain ⟨W, mw, t, pt, cells⟩ := Lower.exists_cells S g sf (by simpa)
  refine ⟨W, mw, t, pt, ?_⟩
  filter_upwards [cells, thin_ne_zero] with β cells zb ψ zp s k w ε e
  rw [← Divisor.area_pos] at zb zp zf
  obtain ⟨δ, pd, small⟩ := exists_pos_mul_lt (lt_min (div_pos e four_pos) one_half_pos) (w ^ 4 * E.area / (β.area ^ 2 * ψ.area))
  refine ⟨δ, pd, ?_⟩
  filter_upwards [tendsto_star.eventually (mix.and (eventually_thin_fitsWideFrames S)), thin_ne_zero] with γ ⟨mix, sg⟩ zg u o R p N A Q q₁ q₂ b wr s₁ s₂
  have up := one_pos.trans_le o
  have cells := cells ψ s k u up
  have fr := cells.all.fits ⟨b.mem, wr⟩
  have fp := sg.fits ⟨b.base, b.wide⟩
  have pad {q} (s : Sized v u w q) := ((S.thin_fits (v.subset s.mem)).and thin_ne_zero).mono fun _ h => v.over_pad s.mem h.1 h.2
  filter_upwards [mix b ⟨s₁.mem, le_trans o s₁.lo⟩ s₂.mem fr (cells.all.fits ⟨s₂.mem, s₂.lo⟩) (Divisor.area_pos.1 (by rw [Divisor.area_smul]; positivity))
    ((Divisor.tsupport_smul_subset ..).trans su) (δ / 3) (by positivity), (pad s₁).prod_mk (pad s₂)] with α mix pad T T' Z st st' d d' cz oz null
  have chain : Chain v u T T' R := ⟨⟨st.mem, st.lo⟩, ⟨st'.mem, st'.lo⟩, ⟨b.mem, wr⟩, d, d'.mono_right (Set.subset_union_left.trans b.subset)⟩
  obtain ⟨cn, -, px⟩ := Sys.over_sys.1 b.over
  have cb := Class.inf _ (v.const_space b.base) cn
  have db := b.dom_jets fp
  have da : v.dom (R.translate g) _ := v.dom_act db g
  have mr := v.translate_mem b.mem g
  have oa := Jets.on_emb (v.act g) db.1 (v.on_jets b.base fp b.dom b.kernel)
  have ou : On Q _ := On.mono (v.on_jets mr (fr.translate g) da oa) (by rw [Frame.translate_sites]; sites [b.subset])
  have rank := chain.le_excess_sup_add_excess_mul_rk cells cb da.1 (by sites [b.source, b.subset, b.apart, p.on_space]) (On.mono oa (by sites [b.subset, b.apart])) (On.compl oz d')
  have all := Lower.excess_space_inf_jets v mr (fr.translate g) da cb (show On R.sitesᶜ _ by sites [b.source, b.apart, p.on_space])
  rw [excess_act_of_const v cb db.1, Lower.excess_space_inf_jets v b.base fp b.dom cn (by sites [b.source]), Divisor.area_star] at rank all
  have fe := (cell.fitsWideFrames_one.smul up).fits ⟨b.mem, wr⟩
  have le' : u • F ≤ u • E := fun x => mul_le_mul_of_nonneg_left (le x) (le_max_right ..)
  replace null := (excess_mono₃ le_rfl (le_sup_left.trans (v.jets_of_le b.mem fe db le').ge)).trans null
  rw [← excess_act_of_const v cz (v.field_jets b.mem (fe.mono le') db) g, Lower.act_jets v b.mem (fe.mono le') (by rwa [Scaling.app_smul]) db, Scaling.app_smul] at null
  have field := v.field_jets mr (fr.translate g) da
  generalize v.jets (R.translate g) _ (v.act g (v.jets p γ.star A)) = J at mix ou rank all null field
  rw [← Divisor.area_pos] at zg
  have := T.unit_pos; have := T'.unit_pos; have := R.unit_pos; have := T.width_pos; have := T'.width_pos
  have pn := mul_pos (mul_pos p.unit_pos zg) px
  generalize p.unit * γ.area * exc N A = n at pn rank all null ⊢
  replace all : exc (R.space ⊓ (p.space ⊓ N)) J ≤ R.unit * (u • E).area * n := all.trans_le (by simp; gcongr)
  have size := (On.indep T.on_space T'.on_space d).rk_inf
  rw [T.rk_space, T'.rk_space] at size
  have crude : R.unit * (u • E).area * n * rk (T.space ⊓ T'.space) ≤
      w ^ 4 * E.area / (β.area ^ 2 * ψ.area) * (T.unit * (u • β).area * (T'.unit * (u • ψ).area * (R.unit * (u • β).area)) * n) := by
    have := E.area_nonneg
    simp only [size, Divisor.area_smul, max_eq_left up.le]
    grw [st.hi, st'.hi]; apply le_of_eq; field_simp
  have pr : 0 < T.unit * (u • β).area * (T'.unit * (u • ψ).area * (R.unit * (u • β).area)) * n := by simp only [Divisor.area_smul]; positivity
  generalize T.unit * (u • β).area * _ * n = ρ at pr crude rank ⊢
  generalize w ^ 4 * E.area / _ = C at crude small
  obtain ⟨small, half⟩ := lt_min_iff.1 small
  have pw : 0 < rk (T.space ⊓ T'.space) := by rw [size]; positivity
  grw [null, mul_assoc δ, crude] at rank
  refine ⟨_ ⊔ J, le_sup_left, ?_, ?_, by nlinarith only [rank, small, pr, e], fun M y c pc h => ?_⟩
  · have := v.field_K st.mem (u • β)
    have := v.const_le (v.const_D b.mem st'.mem (Set.disjoint_union_left.1 chain.off).2.symm (cells.first.fits chain.third) (cells.first.fits chain.second))
    have := v.const_le cz
    have m := (chain.translate g).second
    have := v.const_le (v.const_D st.mem m.1 d (cells.step.fits chain.first) (cells.step.fits m))
    rw [Frame.D_translate_right, smul_inv_smul] at this
    in_class
  · sites [T.on_K v.pt (u • β), T.on_D T' (u • ψ), R.on_D T' (u • β), b.subset]
  have h := mix M y c pc _ h
  have k := deficit_le v.rich (Class.inf _ (v.const_space st.mem) (v.const_space st'.mem)) (fun e => by simp [e] at pw) (Class.inf _ (v.const_space b.mem) cb)
    (by sites [T.on_space, T'.on_space]) (by sites [R.on_space, p.on_space, b.source, b.subset]) ou
    (le_sup_right (a := T.K v.pt (u • β) ⊔ T.D T' (u • ψ) ⊔ (R.D T' (u • β) ⊔ Z))) (y.mul (pad.1.mul pad.2)) pc
  replace k := k.trans (mul_le_mul_of_nonneg_left (c := 2 * δ * c) (by linarith only [h]) (mul_nonneg (exc_nonneg ..) pw.le))
  grw [all, crude] at k
  generalize exc (T.space ⊓ T'.space ⊓ _) _ = x at k rank
  have l : ρ ≤ 2 * x := by nlinarith only [rank, half, pr]
  have : C * ρ * (2 * δ) ≤ x * ε := by nlinarith only [l, small, pr, e]
  have := le_of_mul_le_mul_left (c := ε * c) (k.trans (by nlinarith only [this, pc])) (by linarith only [l, pr])
  linarith only [this]

end SteinbergRankThree.Picard.Modules
