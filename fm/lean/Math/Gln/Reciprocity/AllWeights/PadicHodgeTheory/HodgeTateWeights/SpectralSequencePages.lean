import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.KernelCokernelTwist

noncomputable section

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

namespace Spectral

section sq

variable {M : SemilinearOperatorModule.{u} S} {Z B : Submodule A M.X} {hZ : M.Stable Z} {hB : M.Stable B}
  {N : SemilinearOperatorModule.{u} S} {Z' B' : Submodule A N.X} {hZ' : N.Stable Z'} {hB' : N.Stable B'}

def cls (x : M.X) (h : x ∈ Z) : (M.sq Z B hZ hB).X := Submodule.Quotient.mk ⟨x, h⟩

theorem cls_surj (y : (M.sq Z B hZ hB).X) : ∃ x h, cls x h = y := by
  obtain ⟨⟨x, h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x, h, rfl⟩

theorem cls_eq_zero {x : M.X} {h : x ∈ Z} : (cls x h : (M.sq Z B hZ hB).X) = 0 ↔ x ∈ B :=
  Submodule.Quotient.mk_eq_zero _

theorem cls_eq {x y : M.X} {h : x ∈ Z} {h' : y ∈ Z} : (cls x h : (M.sq Z B hZ hB).X) = cls y h' ↔ x - y ∈ B :=
  Submodule.Quotient.eq _

def sqMap (f : M.Hom N) (fZ : ∀ x ∈ Z, f.f x ∈ Z') (fB : ∀ x ∈ B, f.f x ∈ B') : (M.sq Z B hZ hB).Hom (N.sq Z' B' hZ' hB') where
  f := Submodule.mapQ _ _ (f.f.restrict fZ) fun x hx => fB x hx
  comm g y := by
    obtain ⟨x, h, rfl⟩ := cls_surj y
    exact congrArg Submodule.Quotient.mk (Subtype.ext (f.comm g x))

def idHom (M : SemilinearOperatorModule.{u} S) : M.Hom M := ⟨LinearMap.id, fun _ _ => rfl⟩

end sq

section page

variable {K : Cx.{u} S}

def Q (U V W Y : K.Sub) (m : ℕ) : SemilinearOperatorModule.{u} S :=
  (K.X m).sq (U.W m ⊓ (W.W (m + 1)).comap (K.d m).f) (V.W m ⊔ Y.bd m)
    (fun g x h => ⟨U.st m g x h.1, by
      change (K.d m).f _ ∈ W.W (m + 1)
      rw [(K.d m).comm]
      exact W.st _ g _ h.2⟩)
    fun g x h => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
      rw [map_add]
      exact Submodule.add_mem_sup (V.st m g a ha) (Y.bd_st m g b hb)

theorem d_bd (U : K.Sub) : ∀ m, ∀ x ∈ U.bd m, (K.d m).f x = 0
  | 0, x, h => by rw [(Submodule.mem_bot _).1 h, map_zero]
  | m + 1, _, ⟨y, _, rfl⟩ => K.dd m y

theorem bd_mono {U V : K.Sub} (h : ∀ m, V.W m ≤ U.W m) : ∀ m, V.bd m ≤ U.bd m
  | 0 => le_rfl
  | m + 1 => Submodule.map_mono (h m)

def incl {U V W Y U' V' W' Y' : K.Sub} (m : ℕ) (hU : ∀ m, U.W m ≤ U'.W m) (hV : ∀ m, V.W m ≤ V'.W m) (hW : ∀ m, W.W m ≤ W'.W m)
    (hY : ∀ m, Y.W m ≤ Y'.W m) : (Q U V W Y m).Hom (Q U' V' W' Y' m) :=
  sqMap (idHom _) (fun _ h => ⟨hU m h.1, hW _ h.2⟩) fun _ h => sup_le_sup (hV m) (bd_mono hY m) h

def dif (U V W Y : K.Sub) (m : ℕ) : (Q U V W U m).Hom (Q W Y Y V (m + 1)) :=
  sqMap (K.d m)
    (fun x h => ⟨h.2, by
      change (K.d _).f _ ∈ Y.W _
      rw [K.dd]
      exact zero_mem _⟩)
    fun x h => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
      rw [map_add, d_bd U m b hb, add_zero]
      exact Submodule.mem_sup_right ⟨a, ha, rfl⟩

end page

theorem step (T : S.AxTate) {K : ℕ → Cx.{u} S} (U V W Y : ∀ n, (K n).Sub) (hV : ∀ n m, (V n).W m ≤ (U n).W m)
    (hY : ∀ n m, (Y n).W m ≤ (W n).W m) {j j' : ℤ} {m : ℕ} (h : HasTwist j fun n => Q (U n) (V n) (W n) (U n) m)
    (h' : HasTwist j' fun n => Q (W n) (Y n) (Y n) (V n) (m + 1)) :
    (HasTwist j fun n => Q (U n) (V n) (Y n) (U n) m) ∧ HasTwist j' fun n => Q (W n) (Y n) (Y n) (U n) (m + 1) := by
  constructor
  · refine h.ker T h' (fun n => incl m (fun _ => le_rfl) (fun _ => le_rfl) (hY n) fun _ => le_rfl) (fun n => dif _ _ _ _ m)
      ⟨0, fun n => ⟨fun y hy => ?_, fun y => ?_, fun y hy => ?_⟩⟩
    all_goals
      rw [pow_zero, one_smul]
      obtain ⟨x, hx, rfl⟩ := cls_surj y
    · exact cls_eq_zero.2 (cls_eq_zero.1 hy)
    · exact cls_eq_zero.2 (Submodule.mem_sup_left hx.2)
    · obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, e⟩ := Submodule.mem_sup.1 (cls_eq_zero.1 hy)
      have e' : a + ((K n).d m).f b = ((K n).d m).f x := e
      refine ⟨cls (x - b) ⟨sub_mem hx.1 (hV n m hb), ?_⟩, ?_⟩
      · change ((K n).d m).f _ ∈ (Y n).W _
        rwa [map_sub, ← e', add_sub_cancel_right]
      · refine cls_eq.2 (Submodule.mem_sup_left ?_)
        change x - b - x ∈ _
        rw [sub_sub_cancel_left]
        exact neg_mem hb
  · refine h.coker T h' (fun n => dif _ _ _ _ m) (fun n => incl (m + 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (hV n))
      ⟨0, fun n => ⟨fun y => ?_, fun y => ?_, fun y hy => ?_⟩⟩
    all_goals
      rw [pow_zero, one_smul]
      obtain ⟨x, hx, rfl⟩ := cls_surj y
    · exact ⟨cls x hx, rfl⟩
    · exact cls_eq_zero.2 (Submodule.mem_sup_right ⟨x, hx.1, rfl⟩)
    · obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, e⟩ := Submodule.mem_sup.1 (cls_eq_zero.1 hy)
      have e' : ((K n).d m).f b = x - a := eq_sub_of_add_eq' e
      refine ⟨cls b ⟨hb, ?_⟩, ?_⟩
      · change ((K n).d m).f _ ∈ (W n).W _
        rw [e']
        exact sub_mem hx.1 (hY n _ ha)
      · refine cls_eq.2 (Submodule.mem_sup_left ?_)
        change ((K n).d m).f b - x ∈ _
        rw [e', sub_sub_cancel_left]
        exact neg_mem ha

theorem hasTwist_pages (T : S.AxTate) {K : ℕ → Cx.{u} S} (F : ∀ n, ℕ → (K n).Sub) (le : ∀ n s m, (F n (s + 1)).W m ≤ (F n s).W m)
    (tw : ∀ s m : ℕ, HasTwist ((s : ℤ) - m) fun n => Cx.QuotientComplexCohomology (F n s) (F n (s + 1)) m) (r : ℕ) : ∀ s t m : ℕ, t = s + r →
    (HasTwist ((s : ℤ) - m) fun n => Q (F n s) (F n (s + 1)) (F n (t + 1)) (F n s) m) ∧
      HasTwist ((t : ℤ) - m) fun n => Q (F n t) (F n (t + 1)) (F n (t + 1)) (F n s) m := by
  induction r with
  | zero =>
    rintro s _ m rfl
    exact ⟨tw _ m, tw _ m⟩
  | succ r ih =>
    rintro s _ m rfl
    have key := fun m => step T _ _ _ _ (fun n => le n s) (fun n => le n (s + r + 1)) (ih s (s + r) m rfl).1
      (ih (s + 1) (s + r + 1) (m + 1) (by omega)).2
    refine ⟨(key m).1, ?_⟩
    cases m with
    | zero => exact tw _ 0
    | succ m => exact (key m).2

end Spectral

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
