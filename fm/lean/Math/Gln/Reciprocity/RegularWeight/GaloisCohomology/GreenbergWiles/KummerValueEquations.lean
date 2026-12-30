import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.ArithmeticSide
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ReciprocityAtMinusOne

open scoped NumberField Pointwise Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace KummerValueEquations
variable {l : ℕ} {E : Dat l} (O : Obj E)

theorem of_mul_normElement {Γ : Type} [Group Γ] [Fintype Γ] (S : Subgroup Γ) {g : Γ} (hg : g ∈ S) :
    o g * GroupRingNormElement₂ S = GroupRingNormElement₂ S := by
  rw [GroupRingNormElement₂, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.mulLeft g) (fun x => ?_) (fun x _ => ?_)
  · simp [Subgroup.mul_mem_cancel_left _ hg]
  · simp [map_mul]

def evJ (w : ClassFieldsTheory.Pl E.K) : GroupRingModuleOfAction O.aJ →+ Additive (FinitePlaceCompletion w)ˣ where
  toFun a := Additive.ofMul (evI w (1, a.val))
  map_zero' := by rw [IsPerfectModEll.evI_zero]; rfl
  map_add' a b := by
    rw [← ofMul_mul, ← map_mul, Prod.mk_mul_mk, one_mul]; rfl

theorem eval_smul_place {s : E.Γ} {w w' : ClassFieldsTheory.Pl E.K} (e : s • w = w') {f : FinitePlaceCompletion w →+* FinitePlaceCompletion w'}
    (hf : Ex s.1.toRingHom f) (a : GroupRingModuleOfAction O.aJ) :
    evI w' (1, (o s • a).val) = un f (evI w (1, a.val)) := by
  subst e
  rw [GroupRingModuleOfAction.val_smul]
  exact IsPerfectModEll.ideleComponent_smul O s w hf a.val

variable {O} {w : ClassFieldsTheory.Pl E.K}

theorem exF (hF : O.IsClassFieldData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) :
    ∃ F : LocalPresentationModule O →+ Additive (FinitePlaceCompletion w)ˣ, (∀ a, F (inJ E.p E.D O.ρ a) = evJ O w a) ∧
      ∀ (γ : E.Γ) i g, F (o γ • dd E.p E.D O.ρ i g) = 0 :=
  Sp.exists_addMonoidHom_from_Sp (evJ O w) (fun _ _ _ => 0) (fun _ _ _ _ => by rw [add_zero]) fun γ i n hn => by
    have e1 : O.pr (E.y i) (O.ρ i n) = O.ρ i n := (hF.ρ_range i _).2 ⟨n, n.2, hn, rfl⟩
    rw [← e1, hF.projectionSmul₂]
    change (0 : Additive (FinitePlaceCompletion w)ˣ) = Additive.ofMul (evI w (1, (O.pr _ _).val))
    rw [IsPerfectModEll.ideleComponent_proj_of_ne O (hw i γ).symm]; rfl

theorem F_span {F : LocalPresentationModule O →+ Additive (FinitePlaceCompletion w)ˣ}
    (F2 : ∀ (γ : E.Γ) i g, F (o γ • dd E.p E.D O.ρ i g) = 0) {z : LocalPresentationModule O}
    (hz : z ∈ Submodule.span (IntegralGroupRing₂ E.Γ) {w | ∃ i g, w = dd E.p E.D O.ρ i g}) : F z = 0 := by
  have h1 : ∀ γ : E.Γ, F (o γ • z) = 0 := by
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨i, g, rfl⟩ := hx; exact fun γ => F2 γ i g
    | zero => intro γ; rw [smul_zero, map_zero]
    | add x y _ _ hx hy => intro γ; rw [smul_add, map_add, hx, hy, add_zero]
    | smul t x _ hx =>
      intro γ
      refine IntegralGroupRing₂.ind (q := fun t => F (o γ • t • x) = 0) t (fun g => by rw [o_smul_smul, hx])
        (fun s t hs ht => by rw [add_smul, smul_add, map_add, hs, ht, add_zero]) fun n s hs => ?_
      rw [smul_assoc, smul_comm, map_zsmul, hs, smul_zero]
  have h2 := h1 1
  rwa [o_one_smul] at h2

theorem F_smul {F : LocalPresentationModule O →+ Additive (FinitePlaceCompletion w)ˣ} (F1 : ∀ a, F (inJ E.p E.D O.ρ a) = evJ O w a)
    (F2 : ∀ (γ : E.Γ) i g, F (o γ • dd E.p E.D O.ρ i g) = 0) {s : E.Γ} (hs : s • w = w)
    {f : FinitePlaceCompletion w →+* FinitePlaceCompletion w} (hf : Ex s.1.toRingHom f) (x : LocalPresentationModule O) :
    F (o s • x) = MonoidHom.toAdditive (un f) (F x) := by
  refine Sp.extA (f := F.comp (AddMonoidHom.mk' (fun x => o s • x) (smul_add _)))
    (g := (MonoidHom.toAdditive (un f)).comp F) (fun a => ?_) (fun γ i g => ?_) x
  · change F (o s • inJ E.p E.D O.ρ a) = MonoidHom.toAdditive (un f) (F (inJ E.p E.D O.ρ a))
    rw [← map_smul, F1, F1]
    exact congrArg Additive.ofMul (eval_smul_place O hs hf a)
  · change F (o s • o γ • dd E.p E.D O.ρ i g) = MonoidHom.toAdditive (un f) (F (o γ • dd E.p E.D O.ρ i g))
    rw [o_smul_smul, F2, F2, map_zero]

theorem core0 {Γ Y A : Type} [Group Γ] [Fintype Γ] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup A]
    (F : Y →+ A) (S : Subgroup Γ) {γ : Γ} (hγ : γ ∈ S) (c x y a b : Y) (L : ℕ)
    (hs : ∀ s ∈ S, F (o s • (c - L • x)) = 0)
    (e1 : a = GroupRingNormElement₂ S • c - L • y) (e2 : b = o γ • y - y) :
    ∃ q, F a = L • F q ∧ b = q - o γ • q := by
  have FN : F (GroupRingNormElement₂ S • (c - L • x)) = 0 := by
    rw [GroupRingNormElement₂, Finset.sum_smul, map_sum]
    exact Finset.sum_eq_zero fun s h => hs s (Finset.mem_filter.1 h).2
  have hoN : o γ • GroupRingNormElement₂ S • x = GroupRingNormElement₂ S • x := by rw [← mul_smul, of_mul_normElement _ hγ]
  refine ⟨GroupRingNormElement₂ S • x - y, ?_, ?_⟩
  · have E1 : a = GroupRingNormElement₂ S • (c - L • x) + L • (GroupRingNormElement₂ S • x - y) := by
      rw [e1, smul_sub, smul_sub, smul_comm _ L x]; abel
    rw [E1, map_add, FN, zero_add, map_nsmul]
  · rw [e2, smul_sub, hoN]; abel

theorem ofMul_eq_nsmul_of_eq_pow {A : Type} [CommGroup A] {s t : A} {L : ℕ} (h : s = t ^ L) :
    Additive.ofMul s = L • Additive.ofMul t := by rw [h]; rfl

theorem eq_toMul_pow_of_nsmul_eq {A : Type} [CommGroup A] {s : A} {q : Additive A} {L : ℕ}
    (h : L • q = Additive.ofMul s) : s = Additive.toMul q ^ L := by
  rw [← toMul_nsmul, h]; rfl

theorem to_sub {A : Type} [CommGroup A] {s : A} {q q' : Additive A}
    (h : q - q' = Additive.ofMul s) : s = Additive.toMul q * (Additive.toMul q')⁻¹ := by
  rw [← toMul_neg, ← toMul_add, ← sub_eq_add_neg, h]; rfl

theorem core1 {L : ℕ} {φ : Gal E.F} (w : ClassFieldsTheory.Pl E.K) (hF : O.IsClassFieldData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w)
    (hS : ∀ s ∈ Subgroup.zpowers (E.p φ), s • w = w) (c' : LocalPresentationModule O) (v' : GroupRingModuleOfAction O.aJ) (t : (FinitePlaceCompletion w)ˣ)
    (ht : evI w (1, v'.val) = t ^ L)
    (hD : c' - inJ E.p E.D O.ρ v' ∈ Submodule.span (IntegralGroupRing₂ E.Γ) {w | ∃ i g, w = dd E.p E.D O.ρ i g})
    (a b : GroupRingModuleOfAction E.aK) (y : LocalPresentationModule O)
    (e1 : iE O a = GroupRingNormElement₂ (Subgroup.zpowers (E.p φ)) • c' - L • y)
    (e2 : iE O b = o (E.p φ) • y - y) :
    ∃ (z : (FinitePlaceCompletion w)ˣ) (f : FinitePlaceCompletion w →+* FinitePlaceCompletion w),
      Ex (E.p φ).1.toRingHom f ∧ evI w (principalIdele₄ E.K a.val) = z ^ L ∧
      evI w (principalIdele₄ E.K b.val) = z * (un f z)⁻¹ := by
  obtain ⟨F, F1, F2⟩ := exF hF hw
  have hφ : E.p φ ∈ Subgroup.zpowers (E.p φ) := Subgroup.mem_zpowers _
  let tt : GroupRingModuleOfAction O.aJ := GroupRingModuleOfAction.mk _ (atI w t).2
  have htt : evI w (1, tt.val) = t := by
    change evI w (1, (atI w t).2) = t
    rw [IsPerfectModEll.one_at]; exact (isLocalIdeleAtFinitePlace_localIdele w t).self
  have Fc : F (c' - L • inJ E.p E.D O.ρ tt) = 0 := by
    have h1 : F c' = F (inJ E.p E.D O.ρ v') := by
      have := F_span F2 hD
      rwa [map_sub, sub_eq_zero] at this
    have h2 : F (inJ E.p E.D O.ρ v') = L • F (inJ E.p E.D O.ρ tt) := by
      rw [F1, F1]
      exact ofMul_eq_nsmul_of_eq_pow (ht.trans (by rw [htt]))
    rw [map_sub, map_nsmul, h1, h2, sub_self]
  obtain ⟨q, Eq1, Eq2⟩ := core0 F _ hφ c' (inJ E.p E.D O.ρ tt) y _ _ L (fun s hs => by
    have hs' := hS s hs
    obtain ⟨f, hf⟩ := (show PlaceLiesOverAlong₂ s.1.toRingHom w w by have := IsPerfectModEll.ovS E s w; rwa [hs'] at this).ex
    rw [F_smul F1 F2 hs' hf, Fc, map_zero]) e1 e2
  obtain ⟨f, hf⟩ := (show PlaceLiesOverAlong₂ (E.p φ).1.toRingHom w w by have := IsPerfectModEll.ovS E (E.p φ) w; rwa [hS _ hφ] at this).ex
  have ev : ∀ a : GroupRingModuleOfAction E.aK, F (iE O a) = Additive.ofMul (evI w (principalIdele₄ E.K a.val)) := fun a => by
    change F (inJ E.p E.D O.ρ (O.κ a)) = _
    rw [F1]
    change Additive.ofMul (evI w (1, (O.κ a).val)) = _
    rw [O.hκ]; rfl
  refine ⟨Additive.toMul (F q), f, hf, eq_toMul_pow_of_nsmul_eq (Eq1.symm.trans (ev a)), ?_⟩
  have h5 := ev b
  rw [Eq2, map_sub, F_smul F1 F2 (hS _ hφ) hf] at h5
  exact to_sub h5

theorem core {L : ℕ} {P : Ideal Zb} {hP : P.IsMaximal} {φ τ : Gal E.F} {χJ : GroupRingModuleOfAction O.aJ →+ ZMod L}
    {χ : TateDataModule O →+ ZMod L} {u : GroupRingModuleOfAction O.aJ} (hF : O.IsClassFieldData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ IsPerfectModEll.ptK E P hP)
    (h : IsTameCharacterMod O L P hP φ τ χJ χ u) (c' : TateDataModule O) (hc : χ c' = 0) (a b : GroupRingModuleOfAction E.aK) (y : LocalPresentationModule O)
    (e1 : iE O a = GroupRingNormElement₂ (Subgroup.zpowers (E.p φ)) • (c' : LocalPresentationModule O) - L • y)
    (e2 : iE O b = o (E.p φ) • y - y) :
    ∃ (z : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ) (f : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP) →+* FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)),
      Ex (E.p φ).1.toRingHom f ∧ evI (IsPerfectModEll.ptK E P hP) (principalIdele₄ E.K a.val) = z ^ L ∧
      evI (IsPerfectModEll.ptK E P hP) (principalIdele₄ E.K b.val) = z * (un f z)⁻¹ := by
  obtain ⟨v', hv', D, hD, hc'⟩ : ∃ v' ∈ O.U, ∃ D ∈ Submodule.span (IntegralGroupRing₂ E.Γ)
      {w | ∃ i g, w = dd E.p E.D O.ρ i g}, inJ E.p E.D O.ρ v' + D = (c' : LocalPresentationModule O) := by
    obtain ⟨_, ⟨v', hv', rfl⟩, D, hD, e⟩ := Submodule.mem_sup.1 (mem_SpU.1 c'.2)
    exact ⟨v', hv', D, hD, e⟩
  have hD' : (c' : LocalPresentationModule O) - inJ E.p E.D O.ρ v' ∈ Submodule.span (IntegralGroupRing₂ E.Γ)
      {w | ∃ i g, w = dd E.p E.D O.ρ i g} := by rw [← hc', add_sub_cancel_left]; exact hD
  have hχ : χJ v' = 0 := by rw [← h.chi c' v' hD', hc]
  obtain ⟨t, ht⟩ := h.ker v' hv' hχ
  exact core1 _ hF hw (fun s hs => by rw [← h.stab] at hs; exact hs) (c' : LocalPresentationModule O) v' t ht hD' a b y e1 e2

end KummerValueEquations
end FramedDeformation.GreenbergWiles₄
