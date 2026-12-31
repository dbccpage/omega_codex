import Gln.Results.AllFields.NormalCone.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Gm

variable {Λ : Type} [CommRing Λ] {O O' G G' A : Scheme.{0}}

theorem chart {f : A ⟶ O} {t : Γ(A, ⊤)} (hA : IsAffineLineOver f t) {q : G ⟶ O} {s : Γ(G, ⊤)} (h : IsGm q s) :
    ∃ j : G ⟶ A, IsOpenImmersion j ∧ j ≫ f = q ∧ fn j t = s ∧ Set.range j = A.basicOpen t := by
  obtain ⟨j, h₁, h₂⟩ := gam_A1_ex hA q s
  obtain ⟨a, ⟨a₁, a₂⟩, -⟩ := h.2 _ ((A.basicOpen t).ι ≫ f) _ (gam_unit_of_mem (A.basicOpen t).ι t fun x => x.2)
  obtain ⟨b, hb⟩ := gam_lift (A.basicOpen t).ι j fun x => ⟨⟨_, gam_mem_of_unit j t (h₂ ▸ h.1) x⟩, rfl⟩
  have ha : a ≫ j = (A.basicOpen t).ι := gam_A1_ext hA _ _ (by rw [Category.assoc, h₁, a₁]) (by rw [gam_fn_comp, h₂, a₂])
  have : IsIso b := ⟨a, (h.2 G q s h.1).unique ⟨by rw [Category.assoc, a₁, ← Category.assoc, hb, h₁], by rw [gam_fn_comp, a₂, ← gam_fn_comp, hb, h₂]⟩
    ⟨Category.id_comp q, gam_fn_id s⟩, by rw [← cancel_mono (A.basicOpen t).ι, Category.assoc, hb, ha, Category.id_comp]⟩
  refine ⟨j, by rw [← hb]; infer_instance, h₁, h₂, Set.ext fun x => ⟨?_, fun hx => ⟨a ⟨x, hx⟩, ?_⟩⟩⟩
  · rintro ⟨y, rfl⟩
    exact gam_mem_of_unit j t (h₂ ▸ h.1) y
  · exact res_app ha ⟨x, hx⟩

theorem bc {q : G ⟶ O} {s : Γ(G, ⊤)} (h : IsGm q s) {a : G' ⟶ G} {q' : G' ⟶ O'} {b : O' ⟶ O} (sq : IsPullback a q' q b) : IsGm q' (fn a s) := by
  refine ⟨h.1.map a.appTop.hom, fun T g σ hσ => ?_⟩
  obtain ⟨c, ⟨c₁, c₂⟩, c₃⟩ := h.2 T (g ≫ b) σ hσ
  refine ⟨sq.lift c g c₁, ⟨sq.lift_snd _ _ _, by rw [← gam_fn_comp, sq.lift_fst, c₂]⟩, fun d ⟨d₁, d₂⟩ => sq.hom_ext ?_ (by rw [sq.lift_snd, d₁])⟩
  rw [sq.lift_fst]
  exact c₃ _ ⟨by rw [Category.assoc, sq.w, ← Category.assoc, d₁], d₂⟩

theorem comp_eq_zero_of_kummer_operator_eq_zero {n : ℕ} [Tor Λ n] {ζ t : Γ(A, ⊤)} (hζ : Prim n ζ) (j : G ⟶ A) [IsOpenImmersion j] (hj : Set.range j = A.basicOpen t) (hu : IsUnit (fn j t))
    {K P J P₁ : D Λ A} {ρ : DerivedArrowOver (𝟙 A) 0 P K} (hρ : IsRes (SectionZeroSet t) ρ) (R : Tri J (done Λ A) P₁) (h₁ : IsRes (SectionZeroSet t) R.b) {K' : D Λ G} {e : DerivedArrowOver j 0 K' K} (he : e.IsCartesianOfDegree)
    {a : ℤ} (c : EtaleHypercohomology K a) (hc : (kap n (hζ.fn j) hu K').act (e.act c a) (a + 1) = 0) (b : DerivedArrowOver (𝟙 A) a P P₁) (hb : b.comp R.b (𝟙 A) a = ρ.comp c (𝟙 A) a) :
    (kummerGysinArrow n hζ t hρ).comp b (𝟙 A) (a + 2) = 0 := by
  have he₁ := IsSub.isExt0 (ι := R.a) j (by rw [hj]; exact R.isSub_iff_isRes.2 h₁) (DerivedArrowOver.cst_isCartesianOfDegree (f := j) (.of Λ Λ))
  obtain ⟨k, hk, -⟩ := existsUnique_extension_comp_eq he₁ (kap n (hζ.fn j) hu _)
  have N := kap_nat (hζ.fn j) hu (e.act c a) (hζ.fn j) hu (gam_fn_id _).symm (gam_fn_id _).symm
  rw [DerivedArrowOver.act_id_map] at hc
  rw [hc, eq_comm, smul_eq_zero_iff_eq] at N
  have Z : (c.comp R.a (𝟙 A) a).comp k (𝟙 A) (a + 1) = 0 := (bijective_comp_of_isExt0 he₁ he (a + 1)).1 (by
    beta_reduce
    rw [DerivedArrowOver.comp_assoc_symm_of_eq e _ k j a, DerivedArrowOver.comp_assoc_symm_of_eq e c R.a j a, ← DerivedArrowOver.act_comp_u e c (zero_add a), DerivedArrowOver.gam_asc _ _ R.a j 0, DerivedArrowOver.gam_asc _ _ k j 1, hk,
      DerivedArrowOver.comp_assoc_symm_of_eq _ _ _ (𝟙 G) (a + 1), N, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero])
  rw [bet_naturality hζ c b hb hζ (gam_fn_id _).symm (gam_fn_id _).symm hρ h₁, bet_eq_triangle_comp hζ t R h₁ j hj hu _ he₁.1 k hk, DerivedArrowOver.comp_assoc_symm_of_eq c R.a _ (𝟙 A) a,
    DerivedArrowOver.comp_assoc_symm_of_eq _ k R.c (𝟙 A) (a + 1), Z, DerivedArrowOver.zero_comp]

theorem inj {l k : ℕ} [Coef Λ l k] [IsQuasiCompactSeparated O] {q : G ⟶ O} {s : Γ(G, ⊤)} (h : IsGm q s) {ζ : Γ(O, ⊤)} (hζ : Prim (l ^ k) ζ) {M : D Λ O} (hM : Bdd M)
    {K : D Λ G} {ψ : DerivedArrowOver q 0 K M} (hψ : ψ.IsCartesianOfDegree) {a : ℤ} (x : EtaleHypercohomology M a) (hx : (kap (l ^ k) (hζ.fn q) h.1 K).act (ψ.act x a) (a + 1) = 0) : x = 0 := by
  obtain ⟨Q⟩ := P1.nonempty O
  have hχ := DerivedArrowOver.cart_isCartesianOfDegree (Q.j ≫ Q.p) M
  obtain ⟨B, ε, hε, -⟩ := exists_isExt0 Q.j ((derivedEtalePullback Λ (Q.j ≫ Q.p)).obj M)
  obtain ⟨d⟩ := cpt_gam_exists Q hζ hM hχ hε
  have ht : Q.t - fn (Q.j ≫ Q.p) 0 = Q.t := by rw [ind_fn_zero, sub_zero]
  obtain ⟨j, _, rfl, rfl, hj⟩ := chart (t := Q.t - fn (Q.j ≫ Q.p) 0) (by rw [ht]; exact Q.a1) h
  obtain ⟨e, w, he⟩ := hχ.gam_fac j 0 ψ rfl
  have eT : SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) 0) = Q.j ⁻¹' (Set.range Q.j')ᶜ := by
    rw [ht]
    exact Set.ext fun y => not_congr (Q.ov y).symm
  have hT : IsClosed (Set.range Q.j')ᶜ := Q.j'.isOpenEmbedding.isOpen_range.isClosed_compl
  obtain ⟨J₁, P₁, R₁, -, b₁, -⟩ := exists_res_tri (gam_closed (Q.t - fn (Q.j ≫ Q.p) 0)) (done Λ Q.A)
  obtain ⟨J₂, P₂, R₂, -, b₂, -⟩ := exists_res_tri hT (done Λ Q.P)
  obtain ⟨θ, hθ, -⟩ := IsRes.lift (DerivedArrowOver.u Q.j) b₁ b₂ (gam_closed _) eT.le
  have hθ' : θ.IsExt0 := ⟨IsRes.lift_isCartesianOfDegree (DerivedArrowOver.u Q.j) (eT ▸ b₁) b₂ (DerivedArrowOver.cst_isCartesianOfDegree _) hθ,
    fun x hx => b₂.1 x (not_not.2 ((Q.cov _).resolve_left hx))⟩
  obtain ⟨b, hb, -⟩ := IsRes.lift ((DerivedArrowOver.cartesianArrow (Q.j ≫ Q.p) M).act x a) d.hρ b₁ (gam_closed _) fun _ h => h
  have Z := comp_eq_zero_of_kummer_operator_eq_zero (hζ.fn (Q.j ≫ Q.p)) j hj h.1 d.hρ R₁ b₁ (he hψ) _ (by
    rw [DerivedArrowOver.act_act e _ x rfl (zero_add a) (zero_add a) (zero_add 0), w]
    exact hx) b hb
  obtain ⟨b', hb'⟩ := (bijective_comp_of_isExt0 hθ' d.heP.1 a).2 (b.comp θ Q.j a)
  beta_reduce at hb'
  have Z' : d.v.comp b' (𝟙 _) (a + 2) = 0 := (bijective_comp_of_isExt0 hθ' hε.1 (a + 2)).1 (by
    beta_reduce
    rw [DerivedArrowOver.comp_assoc_symm_of_eq ε d.v b' Q.j 2, d.wv, DerivedArrowOver.gam_asc _ d.eP b' Q.j a, hb', DerivedArrowOver.comp_assoc_symm_of_eq _ b θ (𝟙 _) (a + 2), Z, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero])
  have hv : d.v.Acyc := DerivedArrowOver.Acyc.of_comp_right _ _ (d.ww ▸ d.hφ.acyc.comp d.hw.gam_acyc _ _) d.hψ.acyc
  have Y : b'.comp R₂.b (𝟙 _) a = 0 := (hv a (a + 2) (by omega)).1 (by
    beta_reduce
    rw [DerivedArrowOver.act_id_map, DerivedArrowOver.act_id_map, DerivedArrowOver.comp_assoc_symm_of_eq d.v b' R₂.b (𝟙 _) (a + 2), Z', DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero])
  have Y' : b.comp R₁.b (𝟙 _) a = 0 := DerivedArrowOver.act_inj Q.j (by
    rw [DerivedArrowOver.gam_asc b R₁.b _ Q.j 0, ← hθ, DerivedArrowOver.comp_assoc_symm_of_eq b θ R₂.b Q.j a, ← hb', DerivedArrowOver.gam_asc d.eP b' R₂.b (𝟙 _) a, Y, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero])
  have : IsClosedImmersion d.σ := isClosedImmersion_affineLine_section Q d.hσ
  refine (gam_res_acyc d.hσ hχ d.hρ' a a (zero_add a)).1 ?_
  beta_reduce
  rw [DerivedArrowOver.gam_act_l d.ρ _ x a, ← hb, Y']
  exact ((d.ρ.comp (DerivedArrowOver.cartesianArrow (Q.j ≫ Q.p) M) (Q.j ≫ Q.p) 0).actLinearMap a a).map_zero.symm

end Gm

end MainClauses.ArithmeticGeometry.Mixed
