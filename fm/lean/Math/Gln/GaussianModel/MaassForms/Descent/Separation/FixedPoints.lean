import Gln.GaussianModel.MaassForms.Descent.Separation.Points
import Gln.GaussianModel.MaassForms.Descent.Defs

namespace Maass.Descent.Separation
open GaussianFoundations GaussianFoundations.Galois Filter Topology Function MulAction

variable {k Ω F : Lin} [Tensor k] [Complete k] [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor F] {G : HaarGroup} {P P' : Type} [MulAction G P]
  [Points G P] [MulAction G P'] [Points G P'] {C : Curve k G P} {C' : Curve Ω G P'} {v : C'.Var} {σ : PartialFieldEmb v.const F} {T T' : Frame k G P}
  {α ψ ψ' : Profile G} {f : G}

theorem eventually_isBox (h : 0 < ψ f) : ∀ᶠ α in thin G, ∀ y : P, IsBox ψ (α.about (f • y)) (α.about y) := by
  filter_upwards [Divisor.thin_isBox (P := P) ψ (half_pos h), thin_le_profile (ψ := (ψ.lower (ψ f / 2)).about f⁻¹) (by simpa)] with α b l y s t i j
  have := Divisor.le_def.1 (Divisor.about_mono l (f • y)) s
  rw [Divisor.about_about, inv_smul_smul] at this
  linarith [b y s t (i.trans_le this) j]

theorem mul_excess_le₂ {S : Set Site} {Q A L B : F.Sub Unit} (q : On S Q) (a : On S A) (l : On Sᶜ L) (b : On Sᶜ B) (h : A ≤ Q) :
    (rk Q - rk A) * exc L B ≤ exc (Q ⊓ L) (A ⊔ B) := by
  have := exc_pow_sup_inf_pow (On.indep_compl q l).symm (On.indep_compl a l).symm (On.indep_compl q b).symm (On.indep_compl a b).symm h
  simp only [Lin.Sub.pow_unit] at this
  rw [mul_comm, ← this]
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 le_sup_left, zero_add, ← sup_inf_assoc_of_le _ h]
  exact (excess_mono₃ (by simp) le_rfl).trans (excess_inf_right_le ..)

section
variable (e : C.Ext C') (c : ∀ X : k.Sub Unit, v.const (e.emb X)) (fr : ∀ T ∈ C.frames, e.frame T ∈ v.frames)
  (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites)
include c fr m m' d

theorem D_le (b : ∀ y : P, IsBox ψ (α.about (f • y)) (α.about y)) (p : Pt v σ) :
    σ (e.emb (T.D T' ψ)) ≤ (f • p).K (e.frame T) α ⊔ p.K (e.frame T') α := by
  have a := v.field_K (fr T m) (α.about f)
  have a' := v.field_K (fr T' m') α
  have s := v.field.sup a a'
  rw [Pt.K_smul (fr T m), Pt.K, Pt.K, ← p.const.eq (c _), ← p.val.map_sup_of_indep a a'
    (On.indep (Frame.on_K ..) (Frame.on_K ..) (by rwa [e.sites_eq m, e.sites_eq m']))]
  refine p.val.mono (v.const_le (c _)) s (excess_eq_zero₂.1 (tendsto_nhds_unique_of_frequently_eq (v.tendsto_excess_value (v.const_le (c _)) s)
    tendsto_const_nhds ((Points.unbounded (e.pt (Points.nonempty G).some)).mono ?_)))
  rintro _ ⟨g, rfl⟩
  refine excess_eq_zero₂.2 (le_trans ?_ ((v.val _).sup_le a a'))
  simp only [← map_smul, v.val_const _ (c _), v.val_K _ (fr T m), v.val_K _ (fr T' m'), e.K_about m, e.K_about m']
  rw [Divisor.about_about, ← e.emb.map_sup, e.emb.le_iff]
  exact (T.D_le_box T' (b _)).trans (sup_le_sup inf_le_left inf_le_right)

theorem excess_le_excess_sup_diagonal_of_fixed (b : ∀ y : P, IsBox ψ (α.about y) (α.about y) ∧ IsBox ψ' (α.about (f • y)) (α.about y)) {p : Pt v σ} (h : f • p = p)
    (w : α.mass ≤ T.width) {L : k.Sub Unit} (o : On T.sitesᶜ L) :
    T.unit * α.mass * exc (σ (e.emb L)) (p.K (e.frame T') α) ≤ exc (T.K 0 ⊓ L) (T.D T' ψ ⊔ T.D T' ψ') := by
  have l := sup_le (D_le e c fr m m' d (f := 1) (ψ := ψ) (α := α) (by simpa using fun y => (b y).1) p)
    (by simpa only [h, one_smul] using D_le e c fr m m' d (fun y => (b y).2) p)
  have s {T} (m : T ∈ C.frames) : On T.sites (p.K (e.frame T) α) := p.val.on (v.field_K (fr T m) α) (e.sites_eq m ▸ Frame.on_K ..)
  rw [one_smul] at l
  have := (mul_excess_le₂ (σ.on (c _) (e.emb.on (T.on_K 0))) (s m) (σ.on (c _) (e.emb.on o)) (On.mono (s m') d.subset_compl_left)
    (e.K_zero m ▸ p.K_le (fr T m) α)).trans (excess_mono₃ le_rfl l)
  have r : rk (σ (e.emb (T.K 0))) - rk (p.K (e.frame T) α) = T.unit * α.mass := by
    rw [σ.rk_eq (c _), e.emb.rk_eq, Pt.K, p.val.rk_eq (v.field_K (fr T m) α), Frame.rk_K, Frame.rk_K, e.unit_eq m, e.width_eq m]
    simp [w, α.mass_nonneg.trans w, mul_sub]
  rwa [r, ← σ.map_inf (c _) (c _), ← σ.map_sup (c _) (c _), ← e.emb.map_inf, ← e.emb.map_sup, σ.exc_apply_apply (c _) (c _), e.emb.excess_hom_eq] at this
end

theorem isSpecial {x : P} (i : ∃ f : G, f • x = x ∧ ¬IsOfFinOrder f) (h : ∀ f : G, f • x = x → ¬IsOfFinOrder f →
    ∃ (α : Profile G) (n : ℕ) (g : Fin n → G) (E : Divisor G P), ∃ T ∈ C.frames, ∃ T' ∈ C.frames, ∃ L, Disjoint T.sites T'.sites ∧ 0 < α.mass ∧
      (Pairwise fun a b => Disjoint (α.about (g a • x)) (α.about (g b • x))) ∧ α.mass ≤ T.width ∧ E.mass + n * α.mass ≤ T'.width ∧
      On T'.sites L ∧ exc (T'.K E) L < T'.unit * (n * α.mass / 2) ∧ ∀ a, ∃ ψ ψ' : Profile G,
        (∀ y : P, IsBox ψ (α.about y) (α.about y) ∧ IsBox ψ' (α.about ((g a * f * (g a)⁻¹) • y)) (α.about y)) ∧
          exc (T.K 0 ⊓ L) (T.D T' ψ ⊔ T.D T' ψ') ≤ T.unit * T'.unit * (α.mass ^ 2 / 2)) : IsSpecial C x := by
  intro Ω _ _ _ P' _ _ C' e v range fr r
  have c (X : k.Sub Unit) : v.const (e.emb X) := range ▸ ⟨X, trivial, rfl⟩
  refine ⟨i.imp fun f h => ⟨by rw [← map_smul, h.1], h.2⟩, fun {F} _ p σ f ext o fix stab => ?_⟩
  simp only [Pt.stabilises_iff ext, ← map_smul, e.injective.eq_iff] at fix stab
  suffices ∃ y, Pt.of p ext = .actual σ (r y) from this.elim fun y k => ⟨_, ⟨y, rfl⟩, r y, (Pt.isAt_iff ext _).2 k⟩
  generalize Pt.of p ext = p at fix stab ⊢
  by_contra! no
  obtain ⟨α, n, g, E, T, m, T', m', L, d, pos, cells, w, w', s, small, h⟩ := h f (stab f fix) o
  have im (y) (z : E.push e.pt e.injective y ≠ 0) : y ∈ Set.range e.pt := by_contra fun t => z (E.push_apply_of_notMem _ _ t)
  have large := Pt.excess_cells (fr T' m') (E := E.push e.pt e.injective) (fun y z => (im y z).elim fun _ k => k ▸ r _) (p := (g · • p)) (α := α)
    (by simpa [e.width_eq m'])
    (fun y z a u k => by
      obtain ⟨y, rfl⟩ := im y z
      exact no ((g a)⁻¹ • u • y) (by simp only [← inv_smul_eq_iff.2 k, Pt.smul_actual, map_smul]))
    fun a b u u' i j k => by_contra fun ne => by
      have : u • g a • x = u' • g b • x := by
        simpa [mul_smul, inv_smul_eq_iff] using stab ((g b)⁻¹ * u'⁻¹ * u * g a) (by simp [mul_smul, k])
      exact (Divisor.disjoint_def.1 (cells ne) _).elim (Divisor.about_pos.2 ⟨u, i, this⟩).ne' (Divisor.about_pos.2 ⟨u', j, rfl⟩).ne'
  have one (a) : exc (σ (e.emb L)) ((g a • p).K (e.frame T') α) ≤ T'.unit * α.mass / 2 := by
    obtain ⟨ψ, ψ', b, l⟩ := h a
    refine le_of_mul_le_mul_left ?_ (mul_pos T.unit_pos pos)
    linarith [excess_le_excess_sup_diagonal_of_fixed e c fr m m' d b (p := g a • p) (by simp [mul_smul, fix]) w (On.mono s d.subset_compl_left)]
  have all (t : Finset (Fin n)) : exc (σ (e.emb L)) (t.inf fun a => (g a • p).K (e.frame T') α) ≤ t.card * (T'.unit * α.mass / 2) := by
    induction t using Finset.cons_induction with
    | empty => simp [excess_eq_rank_sub_rank_inf₂]
    | cons a t _ ih => rw [Finset.inf_cons, Finset.card_cons]; exact (excess_inf_le₂ ..).trans (by push_cast; linarith [one a])
  have := (excess_triangle₄ (σ (e.emb (T'.K E))) ..).trans (add_le_add le_rfl (all .univ))
  rw [σ.exc_apply_apply (c _) (c _), e.emb.excess_hom_eq, ← e.K_push m', large, e.unit_eq m', Finset.card_univ, Fintype.card_fin] at this
  linarith

end Maass.Descent.Separation
