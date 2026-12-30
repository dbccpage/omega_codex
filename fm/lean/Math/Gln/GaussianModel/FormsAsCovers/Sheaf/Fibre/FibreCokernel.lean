import Gln.GaussianModel.FormsAsCovers.Sheaf.RationalSheaves

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits RamanujanBound
open Formula (lift)

variable {P C : Type*} [Category P] [Preadditive P] [Category C] [Abelian C]

variable (P C) in
structure Point where
  (W₀ W₁ W₂ O : P ⥤ C)
  [additive₀ : W₀.Additive]
  [additive₁ : W₁.Additive]
  [additive₂ : W₂.Additive]
  [additive : O.Additive]
  (x₀ y₀ : W₀ ⟶ W₁)
  (x₁ y₁ : W₁ ⟶ W₂)
  p : W₂ ⟶ O
  comm : x₀ ≫ y₁ = y₀ ≫ x₁
  zero : x₁ ≫ p = 0
  epi (V) : Epi (p.app V)
  desc {V Z} (u : W₂.obj V ⟶ Z) : x₁.app V ≫ u = 0 → ∃ v, p.app V ≫ v = u

attribute [instance] Point.additive₀ Point.additive₁ Point.additive₂ Point.additive Point.epi

def FlatOn [SemiLength C] (W : P ⥤ C) (S : P → Prop) : Prop := ∀ ⦃U V : P⦄ (g : U ⟶ V), ∀ ε > 0,
  ∃ (N : P) (k : N ⟶ U), S N ∧ k ≫ g = 0 ∧ len (W.obj U) ≤ rank (W.map k) + rank (W.map g) + ε

variable [HasFiniteBiproducts P] {A B F F' : Formula P} {ε : ℝ}

theorem FlatOn.exists_onto [SemiLength C] {W : P ⥤ C} [W.Additive] {S} (h : FlatOn W S) (F : Formula P) (pos : 0 < ε) :
    ∃ (N : P) (q : (Formula.of P).obj N ⟶ F), S N ∧ len ((lift W).obj F) ≤ rank ((lift W).map q) + ε := by
  obtain ⟨K, -, p, -, ⟨U, V, g, ⟨e⟩⟩, _, -⟩ := Formula.exists_subquotient F
  obtain ⟨N, k, s, z, l⟩ := h g ε pos
  let q := kernel.lift ((Formula.of P).map g) ((Formula.of P).map k) (by simp [← Functor.map_comp, z])
  refine ⟨N, q ≫ e.inv ≫ p, s, ?_⟩
  have a := rank_comp_le_left ((lift W).map q) ((lift W).map (kernel.ι _))
  have b := rank_sylvester ((lift W).map q) ((lift W).map (e.inv ≫ p))
  rw [← Functor.map_comp, kernel.lift_ι, rank_lift_of] at a
  rw [← Functor.map_comp, rank_of_epi ((lift W).map (e.inv ≫ p)), len_lift_kernel, W.map_id, rank_id] at b
  linarith

theorem epi_liftNat_of {W W' : P ⥤ C} [W.Additive] [W'.Additive] (u : W ⟶ W') (V : P) [Epi (u.app V)] : Epi ((liftNat u).app ((Formula.of P).obj V)) := by
  rw [liftNat_of]; infer_instance

namespace Point

variable (L : Point P C)

abbrev fib (F : Formula P) : C := cokernel ((liftNat L.x₁).app F)

abbrev fibMap (f : F ⟶ F') : L.fib F ⟶ L.fib F' := cokernel.map _ _ ((lift L.W₁).map f) ((lift L.W₂).map f) ((liftNat L.x₁).naturality f).symm

structure IsChart (a : A ⟶ F) : Prop where
  epi : Epi ((liftNat (L.y₁ ≫ L.p)).app A)
  ex : ∃ φ : _ ⟶ L.fib F, (liftNat L.p).app A ≫ φ = (lift L.W₂).map a ≫ cokernel.π _

variable {L} {a : A ⟶ F} {b : B ⟶ F}

namespace IsChart

def φ (h : L.IsChart a) : (lift L.O).obj A ⟶ L.fib F := h.ex.choose

@[reassoc (attr := simp)] theorem w (h : L.IsChart a) : (liftNat L.p).app A ≫ h.φ = (lift L.W₂).map a ≫ cokernel.π _ := h.ex.choose_spec

theorem map_φ {b : B ⟶ F'} (h : L.IsChart a) (k : L.IsChart b) {i : A ⟶ B} {f : F ⟶ F'} (e : i ≫ b = a ≫ f) :
    (lift L.O).map i ≫ k.φ = h.φ ≫ L.fibMap f := by
  have := h.epi
  have : Epi ((liftNat L.p).app A) := epi_of_epi_fac (f := (liftNat L.y₁).app A) (h := (liftNat (L.y₁ ≫ L.p)).app A) (by simp)
  rw [← cancel_epi ((liftNat L.p).app A), ← NatTrans.naturality_assoc, w, ← Functor.map_comp_assoc, e]; simp

theorem comp (h : L.IsChart a) (f : F ⟶ F') : L.IsChart (a ≫ f) := ⟨h.epi, h.φ ≫ L.fibMap f, by simp⟩

theorem desc (h : L.IsChart a) (k : L.IsChart b) : L.IsChart (biprod.desc a b) where
  epi := Preadditive.epi_of_cancel_zero _ fun u z => by
    have n {X} (i : X ⟶ A ⊞ B) (_ : Epi ((liftNat (L.y₁ ≫ L.p)).app X)) : (lift L.O).map i ≫ u = 0 :=
      zero_of_epi_comp ((liftNat (L.y₁ ≫ L.p)).app X) (by rw [← NatTrans.naturality_assoc, z, comp_zero])
    rw [← Category.id_comp u, ← (lift L.O).map_id, ← biprod.total]
    simp [-biprod.total, n _ h.epi, n _ k.epi]
  ex := ⟨(lift L.O).map biprod.fst ≫ h.φ + (lift L.O).map biprod.snd ≫ k.φ, by
    rw [Preadditive.comp_add, ← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc, w, w, biprod.desc_eq]; simp⟩

theorem of {V : P} (e : Epi ((L.y₁ ≫ L.p).app V)) (q : (Formula.of P).obj V ⟶ F) : L.IsChart q := by
  have z : (liftNat L.x₁).app _ ≫ (lift L.W₂).map q ≫ cokernel.π ((liftNat L.x₁).app F) = 0 := by rw [← NatTrans.naturality_assoc]; simp [-NatTrans.naturality_assoc]
  obtain ⟨v, h⟩ := L.desc ((Formula.liftIso L.W₂).inv.app V ≫ (lift L.W₂).map q ≫ cokernel.π ((liftNat L.x₁).app F))
    (zero_of_epi_comp ((Formula.liftIso L.W₁).hom.app V) (by simpa only [liftNat_of, Category.assoc] using z))
  exact ⟨epi_liftNat_of .., (Formula.liftIso L.O).hom.app V ≫ v, by simp [liftNat_of, h]⟩

theorem quot (h : L.IsChart a) {N : P} (k : (Formula.of P).obj N ⟶ A) (z : k ≫ a = 0) : L.IsChart (cokernel.desc k a z) := by
  have := h.epi; have := epi_liftNat_of L.p N
  have : Epi ((ShortComplex.mk k _ (cokernel.condition k)).map (lift L.O)).g := (lift L.O).map_epi (cokernel.π k)
  obtain ⟨v, e⟩ := ((ShortComplex.exact_cokernel k).map (lift L.O)).desc' (A := L.fib F) h.φ <| zero_of_epi_comp ((liftNat L.p).app ((Formula.of P).obj N)) <|
    ((liftNat L.p).naturality_assoc k _).symm.trans (by rw [w, ← Functor.map_comp_assoc, z]; simp)
  change (lift L.O).map (cokernel.π k) ≫ v = _ at e
  refine ⟨epi_of_epi_fac ((liftNat (L.y₁ ≫ L.p)).naturality (cokernel.π k)), v, ?_⟩
  rw [← cancel_epi ((lift L.W₂).map (cokernel.π k)), NatTrans.naturality_assoc, e, w, ← Functor.map_comp_assoc, cokernel.π_desc]

end IsChart

variable [SemiLength C] (L)

def defect (F : Formula P) : ℝ := len ((lift L.W₁).obj F) - rank ((liftNat L.x₀).app F) + len (L.fib F) -
  2 * rank ((liftNat (L.y₀ ≫ L.y₁)).app F ≫ cokernel.π ((liftNat L.x₁).app F))

def IsFlat : Prop := FlatOn L.W₁ fun _ => True

variable {L}

theorem IsChart.isoError_le (h : L.IsChart a) : isoError h.φ ≤ L.defect F + 3 * (len ((lift L.W₀).obj F) - rank ((lift L.W₀).map a)) +
    (len ((lift L.W₁).obj A) - rank ((lift L.W₁).map a)) := by
  have := h.epi
  have k := rank_add_rank_le (f := (liftNat L.x₀).app A) (g := (liftNat (L.y₁ ≫ L.p)).app A) <| by
    rw [← NatTrans.comp_app, ← liftNat_comp, reassoc_of% L.comm, L.zero, comp_zero]
    exact NatTrans.congr_app (liftNatHom L.W₀ L.O).map_zero A
  have l := rank_sylvester ((lift L.W₀).map a) ((liftNat L.x₀).app F)
  have m := rank_sylvester ((lift L.W₀).map a) ((liftNat (L.y₀ ≫ L.y₁)).app F ≫ cokernel.π ((liftNat L.x₁).app F))
  rw [rank_of_epi ((liftNat (L.y₁ ≫ L.p)).app A)] at k
  rw [NatTrans.naturality] at l
  rw [NatTrans.naturality_assoc, ← h.w, ← Category.assoc] at m
  unfold defect
  linarith [isoError_eq h.φ, rank_comp_le_left ((liftNat L.x₀).app A) ((lift L.W₁).map a), rank_le_tgt ((lift L.W₁).map a),
    rank_comp_le_right ((liftNat (L.y₀ ≫ L.y₁)).app A ≫ (liftNat L.p).app A) h.φ]

theorem IsChart.exists_near (flat : L.IsFlat) (h : L.IsChart a) {q : B ⟶ F} (e : L.IsChart q) (pos : 0 < ε) : ∃ (B : Formula P) (b : B ⟶ F) (k : L.IsChart b) (i : A ⟶ B),
    i ≫ b = a ∧ isoError k.φ ≤ L.defect F + 3 * (len ((lift L.W₀).obj F) - rank ((lift L.W₀).map q)) + ε := by
  obtain ⟨N, k, -, m⟩ := FlatOn.exists_onto flat (kernel (biprod.desc a q)) pos
  have z : (k ≫ kernel.ι _) ≫ biprod.desc a q = 0 := by simp
  have c := (h.desc e).quot _ z
  refine ⟨_, _, c, biprod.inl ≫ cokernel.π _, by simp, c.isoError_le.trans ?_⟩
  have u := rank_comp_le_right ((lift L.W₀).map (biprod.inr ≫ cokernel.π _)) ((lift L.W₀).map (cokernel.desc _ _ z))
  have v := rank_epi_comp ((lift L.W₁).map (cokernel.π _)) ((lift L.W₁).map (cokernel.desc _ _ z))
  rw [← Functor.map_comp, Category.assoc, cokernel.π_desc, biprod.inr_desc] at u
  rw [← Functor.map_comp, cokernel.π_desc] at v
  rw [len_congr (PreservesKernel.iso _ _), len_kernel] at m
  rw [len_congr (PreservesCokernel.iso (lift L.W₁) _), len_cokernel, Functor.map_comp, rank_comp_mono]
  linarith

theorem exists_generators {τ : P ⥤ P} [τ.Additive] (epi : ∀ V, Epi ((L.y₁ ≫ L.p).app (τ.obj V))) (flat : FlatOn (τ ⋙ L.W₀) fun _ => True) (F : Formula P) (pos : 0 < ε) :
    ∃ (A : Formula P) (a : A ⟶ (lift (τ ⋙ Formula.of P)).obj F), L.IsChart a ∧ len (cokernel ((lift L.W₀).map a)) ≤ ε := by
  obtain ⟨N, q, -, l⟩ := flat.exists_onto F pos
  let i : (lift (τ ⋙ Formula.of P)).obj ((Formula.of P).obj N) ≅ (Formula.of P).obj (τ.obj N) := (Formula.liftIso (τ ⋙ Formula.of P)).app N
  refine ⟨_, i.inv ≫ (lift _).map q, .of (epi N) _, ?_⟩
  let T := lift (τ ⋙ Formula.of P) ⋙ lift L.W₀
  have _l : PreservesFiniteLimits T := comp_preservesFiniteLimits ..
  have _r : PreservesFiniteColimits T := comp_preservesFiniteColimits ..
  let e : Formula.of P ⋙ T ≅ τ ⋙ L.W₀ := Functor.isoWhiskerRight (Formula.liftIso (τ ⋙ Formula.of P)) (lift L.W₀) ≪≫ Functor.isoWhiskerLeft τ (Formula.liftIso L.W₀)
  obtain ⟨f, h⟩ := exists_kernels (cokernel q)
  have k := (h _ (isAdditive_len.comp T)).trans <| .trans (Finset.sum_congr rfl fun j _ => congrArg _ <| by
    rw [len_lift_kernel (τ ⋙ L.W₀), len_congr (PreservesKernel.iso T _), len_kernel, (τ ⋙ L.W₀).map_id, rank_id]
    exact congrArg₂ _ (len_congr (e.app _)) (rank_congr (e.app _) (e.app _) (e.hom.naturality (f j).hom).symm)) (h _ (isAdditive_lift (τ ⋙ L.W₀))).symm
  rw [len_congr (PreservesCokernel.iso T q), len_congr (PreservesCokernel.iso (lift (τ ⋙ L.W₀)) q), len_cokernel, len_cokernel] at k
  rw [len_cokernel, Functor.map_comp, rank_epi_comp]
  exact k.trans_le (by linarith)

end Point

end FormsAsCovers.Sheaf
