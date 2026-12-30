import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder.Basic

noncomputable section

namespace Maass.Curve.Remainder

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Divisor

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι]
  {C : Curve Ω G P} {v : C.Var} {T T' : Frame Ω G P} {δ r : ℝ} (σ : PartialFieldEmb v.const Ω') {α : Profile G} {A : Divisor G P} {X X' Y : Ω'.Sub Unit}

theorem excess_le_rk_inf_add_excess (X Y D : Ω'.Sub ι) : exc X D ≤ rk (Y ⊓ (X ⊔ D)) + exc X (Y ⊔ D) := by
  have := rk_sup_add_inf Y (X ⊔ D)
  rw [sup_left_comm] at this; rw [exc, exc]; linarith [rk_sup_le Y D]

theorem excess_finsetInf_sup_le {U D : Ω'.Sub ι} (z : D ⊓ U = ⊥) (S N : Ω'.Sub ι) (K : κ → Ω'.Sub ι) (s : Finset κ) :
    exc S (N ⊓ s.inf K ⊓ U ⊔ D) ≤ exc S (N ⊓ U ⊔ D) + ∑ k ∈ s, exc S (K k ⊓ U ⊔ D) := by
  have e (X Y : Ω'.Sub ι) : (X ⊓ U ⊔ D) ⊓ (Y ⊓ U ⊔ D) ≤ X ⊓ Y ⊓ U ⊔ D := by
    rw [sup_comm _ D, sup_inf_assoc_of_le _ le_sup_right, inf_assoc, inf_comm U, sup_inf_assoc_of_le _ inf_le_right, z, sup_bot_eq, sup_comm, inf_assoc]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s n ih => grw [Finset.inf_cons, inf_left_comm, ← e, excess_inf_le₂, ih, Finset.sum_cons, add_left_comm]

theorem mass_lower_le (α : Profile G) (δ) : (α.lower δ).mass ≤ α.mass := mass_mono (le_def.2 (by simp))

section Two

variable (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites)
include m m' d

theorem D_inf_K (a : v.Div A) (h : T'.width ≤ A.mass + α.mass) : σ (T.D T' α) ⊓ σ (T'.K A) = ⊥ := by
  rw [← σ.map_inf (v.const_D m m' d α) (v.const_K m' a), Frame.D_inf_K d h, σ.map_bot]

theorem D_inf_K' (a : v.Div A) (h : T.width ≤ A.mass + α.mass) : σ (T.D T' α) ⊓ σ (T.K A) = ⊥ := by
  rw [← Frame.D_symm, D_inf_K σ m' m d.symm a (by simpa)]

theorem thin_box (α : Profile G) (p : 0 < δ) : ∀ᶠ β : Profile G in thin G, ∀ x, v.Rational x →
    σ (T.D T' α) ≤ σ (T'.K (β.about x)) ⊔ σ (T.K ((α.lower δ).about x)) := (thin_isBox (P := P) α p).mono fun β h x r => by
  have k := v.const_K m (r.div (α.lower δ))
  have k' := v.const_K m' (r.div β)
  rw [sup_comm, ← σ.map_sup k k']
  exact σ.mono (v.const_D m m' d α) (Class.sup _ k k') ((T.D_le_box T' (h x)).trans (sup_le_sup inf_le_left inf_le_right))

theorem rk_D_inf_le (p : 0 < δ) (o : On T.sites Y) (l : Y ≤ σ (T.K 0)) (x : On T'.sites X) (x' : On T'.sites X')
    (h : ∃ᶠ x in remote v, rk ((σ (T'.K ((α.star.lower δ).about x)) ⊔ X) ⊓ X') ≤ r) : rk ((σ (T.D T' α) ⊔ X) ⊓ X' ⊓ Y) ≤ r * rk Y := by
  obtain ⟨β, b, q⟩ := ((thin_box σ m' m d.symm α.star p).and thin_mass_pos).exists
  refine Eq.trans_le (by rw [pow_unit]) ((rk_inf_le m (S := (σ (T.D T' α) ⊔ X) ⊓ X') (r := r) (ε := 0) o l ((div_le_iff₀ q).1 (Nat.le_ceil _)) ?_).trans (by simp))
  refine (h.and_eventually (remote_rational v)).mono fun z ⟨h, c⟩ => ?_
  have k := on_K σ m' (c.div (α.star.lower δ))
  refine ⟨_, by sites, h, (excess_eq_zero₂.2 (le_trans ?_ (sup_inf_le (on_K σ m (c.div β)) (by sites) (by sites)))).le⟩
  grw [← Frame.D_symm, b z c, pow_unit, sup_assoc]

theorem scalar_fills (p : 0 < δ) (a : v.Div A) (w : A.mass + (α.lower δ).mass = T.width) (w' : T'.width = T.width) (o : On T.sites X) (l : X ≤ σ (T.K 0))
    (o' : On T'.sites X') (h : exc (σ (T.K A) ⊓ X') (X ⊓ σ (T'.K A) ⊔ σ (T.D T' α)) < T.unit * (α.lower δ).mass * rk X' - r * rk X) :
    ∀ᶠ x in remote v, r ≤ exc X' (σ (T'.K ((α.star.lower δ).about x))) := by
  by_contra n
  have b := rk_D_inf_le σ m m' d (α := α) (r := r) p o l o' (on_K σ m' a) <| (not_eventually.1 n).mp <| by
    filter_upwards [remote_rational v, remote_disjoint v (α.star.lower δ) A] with x c j h
    have z : σ (T'.K ((α.star.lower δ).about x)) ⊓ σ (T'.K A) = ⊥ := by
      rw [← σ.map_inf (v.const_K m' (c.div _)) (v.const_K m' a), ← T'.K_add j, T'.K_eq_bot.2, σ.map_bot]
      rw [mass_add, mass_about, show α.star.lower δ = (α.lower δ).star from rfl, mass_star]; linarith
    grw [← excess_bot₂, ← z, excess_inf_right_le, excess_sup_le₂, excess_self₃]; linarith
  have c := excess_le_rk_inf_add_excess (σ (T.K A) ⊓ X') (X ⊓ σ (T'.K A)) (σ (T.D T' α))
  have z := D_inf_K' σ m m' d (α := α) a (by linarith [mass_lower_le α δ])
  rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_comm _ (σ (T.D T' α)), z, bot_inf_eq, rk_bot, (On.indep (on_K σ m a) o' d).rk_inf, σ.rk_eq (v.const_K m a),
    T.rk_K_of_le (by simp [← w]), ← w, add_sub_cancel_left] at c
  have : X ⊓ σ (T'.K A) ⊓ (σ (T.K A) ⊓ X' ⊔ σ (T.D T' α)) ≤ (σ (T.D T' α) ⊔ X') ⊓ σ (T'.K A) ⊓ X := by order
  linarith [rk_mono this]

theorem mul_rank_le_excess_diagonal (p : 0 < δ) (o : On T.sites Y) (l : Y ≤ σ (T.K 0)) (o' : On T'.sites X')
    (h : ∀ᶠ x in remote v, r ≤ exc X' (σ (T'.K ((α.star.lower δ).about x)))) : r * rk Y ≤ exc (Y ⊓ X') (σ (T.D T' α)) := by
  have := rk_D_inf_le σ m m' d (α := α) (r := rk X' - r) p o l (Class.bot _) o' <| h.frequently.mono fun x h => by
    rw [excess_eq_rank_sub_rank_inf₂] at h; rw [sup_bot_eq, inf_comm]; linarith
  rw [sup_bot_eq, inf_assoc, inf_comm, inf_comm X'] at this
  rw [excess_eq_rank_sub_rank_inf₂, (On.indep o o' d).rk_inf]; linarith

end Two

theorem exists_mul {s : Set (Profile G)} (f : s.Finite) {w η : ℝ} (q : 0 < w) (W : ℝ) (p : 0 < η) {t : Profile G → Prop} (h : ∀ᶠ γ in thin G, t γ) :
    ∃ (α : Profile G) (δ : ℝ) (A : Divisor G P), 0 < δ ∧ t (α.lower δ) ∧ v.Div A ∧ A.mass + (α.lower δ).mass = w ∧ ∀ T ∈ v.frames, ∀ T' ∈ v.frames,
      Disjoint T.sites T'.sites → T.width ≤ W → T'.width = w → ∀ ψ ∈ s, ∀ φ ∈ s, (ψ + φ).mass + (α.lower δ).mass ≤ T.width →
        ∀ y : PPoint v.field Ω', y.Extends σ → exc (y ((T.sub A).K (ψ.about v.pt)) ⊓ y (T'.K (φ.about v.pt)))
          (y (T.K ((ψ + φ).about v.pt)) ⊓ σ (T'.K A) ⊔ σ (T.D T' α)) ≤ T.unit * T'.unit * (η * (α.lower δ).mass) := by
  obtain ⟨A, a, one, -⟩ := v.exists_div 0 zero_le_one
  have u := ((Uniform.of_finite (Set.finite_singleton A)).smul w).union (.of_finite (f.image (·.about v.pt)))
  obtain ⟨V, n, c, c0, h⟩ := eventually_thin.1 (h.and (tendsto_mass_thin.eventually_le_const q))
  obtain ⟨α, mul, pos, sup, le⟩ := ((C.excess_move_zeros_le (u.union (u.add u)) (W + w) (half_pos p)).and (thin_mass_pos.and ((thin_support n).and (thin_le c0)))).exists
  have l := α.tendsto_mass_lower
  obtain ⟨δ, δ0, pos, err⟩ := ((l.eventually_const_lt pos).and ((((l.const_sub α.mass).const_mul (W + w)).const_add (η / 2 * α.mass)).eventually_lt
    (l.const_mul η) (by nlinarith))).exists_gt
  have l g : α.lower δ g ≤ α g := by simp
  obtain ⟨t, small⟩ := h _ (mass_pos.1 pos) (fun g n => sup (subset_tsupport _ ((apply_pos.2 n).trans_le (l g)).ne')) fun g => (l g).trans (le g)
  have e : ((w - (α.lower δ).mass) • A).mass + (α.lower δ).mass = w := by simp [one, small]
  have i : (w - (α.lower δ).mass) • A ∈ Set.image2 (· • ·) (.Iic w) {A} := ⟨_, by simp, _, rfl, rfl⟩
  replace a := a.smul (w - (α.lower δ).mass)
  generalize (w - (α.lower δ).mass) • A = B at e i a
  refine ⟨α, δ, B, δ0, t, a, e, fun T m T' m' d wT wT' ψ j φ j' b y x => ?_⟩
  have H := mul T m.1 T' m'.1 d (by linarith) (B + ψ.about v.pt) (.inr ⟨_, .inl i, _, .inr ⟨ψ, j, rfl⟩, rfl⟩) (φ.about v.pt) (.inl (.inr ⟨φ, j', rfl⟩))
    ((ψ + φ).about v.pt) (.inr ⟨_, .inr ⟨ψ, j, rfl⟩, _, .inr ⟨φ, j', rfl⟩, (about_add ..).symm⟩) B (.inl (.inl i)) (by rw [about_add, ← add_rotate])
    _ ⟨pos.le, mass_lower_le α δ⟩ (by rwa [mass_about]) (by linarith)
  have k := v.field_K m (ψ + φ)
  have k' := v.const_le (v.const_K m' a)
  have D := v.const_D m m' d α
  have U := v.field_K (v.sub_mem m a) ψ
  have e' : y (T.K ((ψ + φ).about v.pt) ⊓ T'.K B) = y (T.K ((ψ + φ).about v.pt)) ⊓ σ (T'.K B) := by
    rw [y.map_inf_of_indep k k' (On.indep (T.on_K _) (T'.on_K _) d), x.eq (v.const_K m' a)]
  rw [← y.map_inf_of_indep U (v.field_K m' φ) (On.indep (T.on_K _) (T'.on_K _) d), ← e', ← x.eq D,
    ← (y.map_inf_iff (Class.inf _ k k') (v.const_le D)).1 ((y.inf_le (Class.inf _ k k') (v.const_le D)).antisymm ?_)]
  · exact (y.exc_value_le₂ (Class.inf _ U (v.field_K m' φ)) (Class.sup _ (Class.inf _ k k') (v.const_le D))).trans
      (H.trans (mul_le_mul_of_nonneg_left err.le (mul_pos T.unit_pos T'.unit_pos).le))
  · rw [e', x.eq D, inf_assoc, inf_comm (σ _), D_inf_K σ m m' d a (by linarith [mass_lower_le α δ])]; simp

end Maass.Curve.Remainder
