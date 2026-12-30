import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyFunctoriality

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function EtaleCohomologyTheory
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Mixed

namespace LongExactSequence

open RelativeEtaleCohomology

variable {Λ : Type} [CommRing Λ] {X Z X₁ Z₁ : Scheme.{0}}

abbrev m (U : X.Opens) (M : ModuleCat.{0} Λ) : Sh Λ X := (sub Λ U).obj ((cst Λ X).obj M)

def α (V' V : X.Opens) (M : ModuleCat.{0} Λ) : m V' M ⟶ m V M := inv (pi _) ≫ c (𝟙 X) V' V M

def ε (i : Z ⟶ X) (G : Sh Λ Z) : (pb Λ i).obj ((push Λ i).obj G) ⟶ G := (etalePullbackPushAdj Λ i).counit.app G

def ad (i : Z ⟶ X) {F : Sh Λ X} {G : Sh Λ Z} (a : (pb Λ i).obj F ⟶ G) : F ⟶ (push Λ i).obj G := (etalePullbackPushAdj Λ i).homEquiv _ _ a

@[reassoc]
theorem ad_ε (i : Z ⟶ X) {F : Sh Λ X} {G : Sh Λ Z} (a : (pb Λ i).obj F ⟶ G) : (pb Λ i).map (ad i a) ≫ ε i G = a :=
  ((etalePullbackPushAdj Λ i).homEquiv_counit _ _ _).symm.trans (((etalePullbackPushAdj Λ i).homEquiv _ _).symm_apply_apply a)

theorem ε_ext (i : Z ⟶ X) {F : Sh Λ X} {G : Sh Λ Z} {a b : F ⟶ (push Λ i).obj G} (h : (pb Λ i).map a ≫ ε i G = (pb Λ i).map b ≫ ε i G) : a = b :=
  ((etalePullbackPushAdj Λ i).homEquiv _ _).symm.injective (((etalePullbackPushAdj Λ i).homEquiv_counit _ _ _).trans (h.trans ((etalePullbackPushAdj Λ i).homEquiv_counit _ _ _).symm))

theorem ε_nat (i : Z ⟶ X) {G G' : Sh Λ Z} (a : G ⟶ G') : (pb Λ i).map ((push Λ i).map a) ≫ ε i G' = ε i G ≫ a := (etalePullbackPushAdj Λ i).counit.naturality a

theorem pull_α (V' V : X.Opens) (M : ModuleCat.{0} Λ) (n x) : RelativeEtaleCohomology₂.pull (𝟙 X) V' V M n x = x.comp (Ext.mk₀ (α V' V M)) (add_zero n) := by
  rw [pull_eq, ← P_id, α, IsIso.hom_inv_id_assoc]

theorem pull_β (i : Z ⟶ X) (V W) (M : ModuleCat.{0} Λ) (n x) :
    RelativeEtaleCohomology₂.pull i V W M n x = P i (ε i _) n (x.comp (Ext.mk₀ (ad i (c i V W M))) (add_zero n)) := by
  rw [pull_eq, P_pre, ad_ε]

variable (hS : St_Sub Λ)
include hS

@[reassoc]
theorem α_ι {V' V : X.Opens} (h : V' ≤ V) (M : ModuleCat.{0} Λ) : α V' V M ≫ ι V _ = ι V' _ := by
  rw [α, Category.assoc, c_ι hS (𝟙 X) (U := V') h, map_id_eq_pi, pi_nat, IsIso.inv_hom_id_assoc]

variable {i : Z ⟶ X} {V' V : X.Opens} {W : Z.Opens} (hT : IsTriple i V' V W)
include hT

omit hS in
theorem le : V' ≤ V := fun _ hx => (hT.2.1.le hx).1

theorem zero (M : ModuleCat.{0} Λ) : α V' V M ≫ ad i (c i V W M) = 0 :=
  ε_ext i ((hS.outside i V' _ fun y hy => (hT.2.1.le hy).2 ⟨y, rfl⟩).eq_of_src _ _)

theorem bij (G : Sh Λ Z) (n) : Bijective (P i (ε i G) n) :=
  have := hT.1
  have := (hS.push i).1
  P_bij i G n

theorem openClosed_shortExact (M : ModuleCat.{0} Λ) : (ShortComplex.mk _ _ (zero hS hT M)).ShortExact := by
  have := hT.1
  let U : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨h0, hE⟩ := hS.exact i U (m V M) (compl_compl _).symm
  have hU : U.ι ⁻¹ᵁ V = U.ι ⁻¹ᵁ V' := le_antisymm (fun x hx => hT.2.1.ge ⟨hx, x.2⟩) fun x hx => le hT hx
  have h1 := c_iso hS U.ι (U := V) rfl M
  have h2 := c_iso hS U.ι hU M
  have h3 : (pb Λ U.ι).map (α V' V M) ≫ c U.ι V (U.ι ⁻¹ᵁ V) M = c U.ι V' (U.ι ⁻¹ᵁ V) M := by
    apply ι_ext hS
    rw [Category.assoc, c_ι hS _ le_rfl, c_ι hS _ hU.ge, ← Functor.map_comp_assoc, α_ι hS (le hT)]
  have h4 : IsIso ((pb Λ U.ι).map (α V' V M)) := IsIso.of_isIso_fac_right h3
  have h5 : IsIso ((sub Λ U).map (α V' V M)) := inferInstanceAs (IsIso ((etaleLowerShriek U.ι Λ).map ((pb Λ U.ι).map (α V' V M))))
  have h6 := c_iso hS i hT.2.2 M
  have h7 : ad i (c i V W M) = ad i (𝟙 _) ≫ (push Λ i).map (c i V W M) := by
    apply ε_ext
    rw [ad_ε, Functor.map_comp, Category.assoc, ε_nat, ad_ε_assoc, Category.id_comp]
  have h8 : ad i (𝟙 _) = (etalePullbackPushAdj Λ i).unit.app (m V M) := (etalePullbackPushAdj Λ i).homEquiv_id _
  have h9 : Epi (ad i (𝟙 ((pb Λ i).obj (m V M)))) := h8 ▸ hE.epi_g
  have h10 : IsIso ((push Λ i).map (c i V W M)) := inferInstance
  have h11 : Mono ((push Λ i).map (c i V W M)) := IsIso.mono_of_iso _
  have h12 : Epi ((push Λ i).map (c i V W M)) := IsIso.epi_of_iso _
  have hm : Mono (ι V' ((cst Λ X).obj M)) := hS.mono _ _
  refine { exact := ?_, mono_f := mono_of_mono_fac (α_ι hS (le hT) M), epi_g := ?_ }
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    have hx' : x ≫ ad i (𝟙 _) = 0 := by
      rw [← cancel_mono ((push Λ i).map (c i V W M)), Category.assoc, ← h7, zero_comp]
      exact hx
    obtain ⟨A', π, hπ, y, hy⟩ := hE.exact.exact_up_to_refinements x ((congrArg (x ≫ ·) h8).symm.trans hx')
    refine ⟨A', π, hπ, (y : A' ⟶ (sub Λ U).obj (m V M)) ≫ inv ((sub Λ U).map (α V' V M)) ≫ ι U _, hy.trans ?_⟩
    change (y : A' ⟶ (sub Λ U).obj (m V M)) ≫ ι U _ = (_ ≫ _ ≫ _) ≫ α V' V M
    rw [Category.assoc, Category.assoc, ← ι_nat, IsIso.inv_hom_id_assoc]
  · change Epi (ad i (c i V W M))
    rw [h7]
    exact epi_comp _ _

def cl (M : ModuleCat.{0} Λ) : Ext ((push Λ i).obj (m W M)) (m V' M) 1 := (openClosed_shortExact hS hT M).extClass

omit hT in
def δ (i : Z ⟶ X) (V' V : X.Opens) (W : Z.Opens) (M : ModuleCat.{0} Λ) (n : ℕ) : RelativeEtaleCohomology₂ W M n →ₗ[Λ] RelativeEtaleCohomology₂ V' M (n + 1) :=
  if h : IsTriple i V' V W then (cl hS h M).postcompOfLinear Λ _ rfl ∘ₗ (LinearEquiv.ofBijective _ (bij hS h (m W M) n)).symm.toLinearMap else 0

theorem δ_P (M : ModuleCat.{0} Λ) (n z) : δ hS i V' V W M n (P i (ε i _) n z) = z.comp (cl hS hT M) rfl := by
  rw [δ, dite_eq_left hT]
  exact congrArg (Ext.comp · (cl hS hT M) rfl) ((LinearEquiv.ofBijective _ (bij hS hT (m W M) n)).symm_apply_apply z)

theorem exact₂ (M : ModuleCat.{0} Λ) (n) : Exact (RelativeEtaleCohomology₂.pull (𝟙 X) V' V M n) (RelativeEtaleCohomology₂.pull i V W M n) := fun y => by
  rw [pull_β, map_eq_zero_iff _ (bij hS hT _ n).1]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₂ _ (openClosed_shortExact hS hT M) y h
    exact ⟨x, (pull_α ..).trans hx⟩
  · rintro ⟨x, rfl⟩
    rw [pull_α, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, zero hS hT, Ext.mk₀_zero, Ext.comp_zero]

theorem exact₃ (M : ModuleCat.{0} Λ) (n) : Exact (RelativeEtaleCohomology₂.pull i V W M n) (δ hS i V' V W M n) := fun y => by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := (bij hS hT _ n).2 y
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ (openClosed_shortExact hS hT M) z rfl ((δ_P hS hT M n z).symm.trans h)
    exact ⟨x, (pull_β ..).trans (congrArg _ hx)⟩
  · rintro ⟨x, rfl⟩
    have h : (Ext.mk₀ (ad i (c i V W M))).comp (cl hS hT M) (zero_add 1) = 0 := (openClosed_shortExact hS hT M).comp_extClass
    rw [pull_β, δ_P hS hT, Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]

theorem exact₁ (M : ModuleCat.{0} Λ) (n) : Exact (δ hS i V' V W M n) (RelativeEtaleCohomology₂.pull (𝟙 X) V' V M (n + 1)) := fun y => by
  rw [pull_α]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ (openClosed_shortExact hS hT M) y h rfl
    exact ⟨_, (δ_P hS hT M n z).trans hz⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (bij hS hT _ n).2 x
    have h : (cl hS hT M).comp (Ext.mk₀ (α V' V M)) (add_zero 1) = 0 := (openClosed_shortExact hS hT M).extClass_comp
    rw [δ_P hS hT, Ext.comp_assoc_of_third_deg_zero, h, Ext.comp_zero]

theorem inj (M : ModuleCat.{0} Λ) : Function.Injective (RelativeEtaleCohomology₂.pull (𝟙 X) V' V M 0) := fun _ _ h =>
  have : Mono (α V' V M) := (openClosed_shortExact hS hT M).mono_f
  Ext.postcomp_mk₀_injective_of_mono _ (α V' V M) ((pull_α ..).symm.trans (h.trans (pull_α ..)))

theorem δ_map {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (n x) : δ hS i V' V W N n (RelativeEtaleCohomology₂.map W a n x) = RelativeEtaleCohomology₂.map V' a (n + 1) (δ hS i V' V W M n x) := by
  obtain ⟨z, rfl⟩ := (bij hS hT _ n).2 x
  have h₁ : (sub Λ V').map ((cst Λ X).map a) ≫ α V' V N = α V' V M ≫ (sub Λ V).map ((cst Λ X).map a) := by
    apply ι_ext hS
    rw [Category.assoc, Category.assoc, α_ι hS (le hT), ι_nat, ι_nat, α_ι_assoc hS (le hT)]
  have h₂ : (sub Λ V).map ((cst Λ X).map a) ≫ ad i (c i V W N) = ad i (c i V W M) ≫ (push Λ i).map ((sub Λ W).map ((cst Λ Z).map a)) := by
    apply ε_ext
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ad_ε, ε_nat, ad_ε_assoc, c_nat hS i hT.2.2.ge]
  have h : (cl hS hT M).comp (Ext.mk₀ ((sub Λ V').map ((cst Λ X).map a))) (add_zero 1) =
      (Ext.mk₀ ((push Λ i).map ((sub Λ W).map ((cst Λ Z).map a)))).comp (cl hS hT N) (zero_add 1) :=
    (openClosed_shortExact hS hT M).extClass_naturality (openClosed_shortExact hS hT N) ⟨_, _, _, h₁, h₂⟩
  rw [map_eq, map_eq, P_post, ← ε_nat, ← P_pre, δ_P hS hT, δ_P hS hT, Ext.comp_assoc_of_third_deg_zero, h, Ext.comp_assoc_of_second_deg_zero]

theorem δ_pull {i₁ : Z₁ ⟶ X₁} {V₁' V₁ W₁} (hT₁ : IsTriple i₁ V₁' V₁ W₁) (γ : X₁ ⟶ X) (ζ : Z₁ ⟶ Z) (w : ζ ≫ i = i₁ ≫ γ) (hV : γ ⁻¹ᵁ V ≤ V₁)
    (hV' : γ ⁻¹ᵁ V' ≤ V₁') (M : ModuleCat.{0} Λ) (n x) :
    δ hS i₁ V₁' V₁ W₁ M n (RelativeEtaleCohomology₂.pull ζ W W₁ M n x) = RelativeEtaleCohomology₂.pull γ V' V₁' M (n + 1) (δ hS i V' V W M n x) := by
  obtain ⟨z, rfl⟩ := (bij hS hT _ n).2 x
  have hW : ζ ⁻¹ᵁ W ≤ W₁ := by
    rw [hT.2.2, hT₁.2.2, ← Scheme.Hom.comp_preimage, w]
    exact fun x hx => hV hx
  obtain ⟨b, hb⟩ : ∃ b : (pb Λ γ).obj ((push Λ i).obj (m W M)) ⟶ (push Λ i₁).obj (m W₁ M),
      pc i₁ γ _ rfl _ ≫ (pb Λ i₁).map b ≫ ε i₁ _ = pc ζ i _ w _ ≫ (pb Λ ζ).map (ε i _) ≫ c ζ W W₁ M :=
    ⟨ad i₁ (inv (pc i₁ γ _ rfl _) ≫ _), by rw [ad_ε, IsIso.hom_inv_id_assoc]⟩
  have h₁ : c γ V' V₁' M ≫ α V₁' V₁ M = (pb Λ γ).map (α V' V M) ≫ c γ V V₁ M := by
    apply ι_ext hS
    rw [Category.assoc, Category.assoc, α_ι hS (le hT₁), c_ι hS γ hV', c_ι hS γ hV, ← Functor.map_comp_assoc, α_ι hS (le hT)]
  have h₂ : c γ V V₁ M ≫ ad i₁ (c i₁ V₁ W₁ M) = (pb Λ γ).map (ad i (c i V W M)) ≫ b := by
    apply ε_ext
    rw [← cancel_epi (pc i₁ γ _ rfl _), Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ad_ε,
      c_comp hS γ i₁ _ rfl hV hT₁.2.2.ge, pc_nat_assoc, hb, ← pc_nat_assoc, ← Functor.map_comp_assoc, ad_ε, c_comp hS i ζ _ w hT.2.2.ge hW]
  have h : ((cl hS hT M).mapExactFunctor (pb Λ γ)).comp (Ext.mk₀ (c γ V' V₁' M)) (add_zero 1) = (Ext.mk₀ b).comp (cl hS hT₁ M) (zero_add 1) :=
    (congrArg (Ext.comp · (Ext.mk₀ (c γ V' V₁' M)) (add_zero 1)) (Ext.mapExactFunctor_extClass (pb Λ γ) (openClosed_shortExact hS hT M))).trans
      (((openClosed_shortExact hS hT M).map_of_exact (pb Λ γ)).extClass_naturality (openClosed_shortExact hS hT₁ M) ⟨_, _, _, h₁, h₂⟩)
  rw [pull_eq, pull_eq, P_comp i ζ _ w, ← hb, ← P_comp, δ_P hS hT₁, δ_P hS hT, P_ext γ b _ _ _ h]

end LongExactSequence

open LongExactSequence in
theorem longExactSequence_of_openClosedFunctorLaws : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → EtaleTripleLongExactSequence := fun hS _ Λ _ =>
  ⟨δ (hS Λ), fun _ _ _ _ hT => ⟨fun M => ⟨inj (hS Λ) hT M, fun n => ⟨exact₂ (hS Λ) hT M n, exact₃ (hS Λ) hT M n, exact₁ (hS Λ) hT M n⟩⟩,
    δ_map (hS Λ) hT, fun _ _ _ _ hT₁ => δ_pull (hS Λ) hT hT₁⟩⟩

end MainClauses.ArithmeticGeometry.Mixed
