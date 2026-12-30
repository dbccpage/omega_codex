import Gln.GaussianModel.MaassForms.Curve.Values.GenericPoints
import Gln.GaussianModel.MaassForms.Curve.Values.AlgebraicFamilies

noncomputable section

namespace Maass.Curve

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {E : Divisor G P} {A B S X : Ω.Sub ι} {w ε : ℝ} {x y : P}

namespace Var

variable (v : C.Var)

def val (y : P) : PPoint v.field Ω := Values.val v y

variable [IsRich Ω]

theorem fixes (y) : (v.val y).Fixes v.const := (Values.isVal v y).1
theorem val_const (y) (c : v.const X) : v.val y X = X := (v.fixes y).eq c
theorem val_K (y) (m : T ∈ v.frames) (ψ : Profile G) : v.val y (T.K (ψ.about v.pt)) = T.K (ψ.about y) := (Values.isVal v y).2 T m ψ
theorem val_K_add (y) (m : T ∈ v.frames) (d : v.Div E) (ψ : Profile G) : v.val y (T.K (E + ψ.about v.pt)) = T.K (E + ψ.about y) :=
  v.val_K y (Ground.sub_mem m d) ψ
theorem eq_val {p : PPoint v.field Ω} (f : p.Fixes v.const) (h : ∀ T ∈ v.frames, ∀ ψ : Profile G, p (T.K (ψ.about v.pt)) = T.K (ψ.about y))
    (a : v.field A) : p A = v.val y A := Values.IsVal.eq ⟨f, h⟩ a
theorem val_pt (a : v.field A) : v.val v.pt A = A := Values.val_pt v a
theorem val_mem (y) (a : v.field A) : v.adjoin y (v.val y A) := Values.val_mem v y a
theorem const_val (r : v.Rational y) (a : v.field A) : v.const (v.val y A) := r.adjoin_eq ▸ v.val_mem y a
theorem dist_val_smul (a : v.field A) (p : 0 < ε) : ∀ᶠ g : G in 𝓝 1, ∀ y, dist (v.val (g • y) A) (v.val y A) ≤ ε := Values.dist_val_smul v a p
theorem continuous_val (a : v.field A) (y : P) : Continuous fun g : G => v.val (g • y) A := Values.continuous_val v a y
theorem becomeGeneric : BecomeGeneric (far G P) v.val := Values.becomeGeneric v
theorem tendsto_excess_value (a : v.field A) (b : v.field B) : Tendsto (fun y => exc (v.val y A) (v.val y B)) (far G P) (𝓝 (exc A B)) :=
  Values.tendsto_excess₂ v a b
theorem tendsto_dist_val (a : v.field A) (b : v.field B) : Tendsto (fun y => dist (v.val y A) (v.val y B)) (far G P) (𝓝 (dist A B)) :=
  Values.tendsto_dist v a b
theorem tendsto_val_sup (a : v.field A) (b : v.field B) : Tendsto (fun y => dist (v.val y (A ⊔ B)) (v.val y A ⊔ v.val y B)) (far G P) (𝓝 0) :=
  (v.becomeGeneric.sup (.self a) (.self b)).tendsto
theorem tendsto_val_inf (a : v.field A) (b : v.field B) : Tendsto (fun y => dist (v.val y (A ⊓ B)) (v.val y A ⊓ v.val y B)) (far G P) (𝓝 0) :=
  (v.becomeGeneric.inf (.self a) (.self b)).tendsto
theorem tendsto_val_map (a : v.field A) (f : Mat ι κ) : Tendsto (fun y => dist (v.val y (A.map f)) ((v.val y A).map f)) (far G P) (𝓝 0) :=
  (v.becomeGeneric.map (.self a) f).tendsto
theorem tendsto_val_comap (a : v.field A) (f : Mat κ ι) : Tendsto (fun y => dist (v.val y (A.comap f)) ((v.val y A).comap f)) (far G P) (𝓝 0) :=
  (v.becomeGeneric.comap (.self a) f).tendsto
theorem jets_Γ_val (a : v.field A) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, On T.sitesᶜ A → ∀ y,
    T.jets (α.about y) (v.Γ T A) (v.val y A) ≤ ε * α.mass := (Values.eventually_excess_mark_val_le v a p).mono fun _ h T m o y => Values.jets_le.2 (h T m o y)
theorem jets_Γ_val_sub (a : v.field A) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, On T.sitesᶜ A → ∀ E y,
    (T.sub E).jets (α.about y) (v.Γ T A ⊓ (T.K E).pow ι) (v.val y A) ≤ ε * α.mass := Values.jets_Γ_val_sub v a p
theorem rk_Γ_inf (m : T ∈ v.frames) (a : v.dom T A) (E : Divisor G P) : rk (v.Γ T A ⊓ (T.K E).pow ι) = T.unit * v.h0 A (T.width - E.mass) :=
  Values.rk_Γ_inf v m a E
theorem jets_Γ (m : T ∈ v.frames) (a : v.dom T A) (E : Divisor G P) : T.jets E (v.Γ T A) ⊥ = v.h0 A T.width - v.h0 A (T.width - E.mass) := by
  rw [Frame.jets, Values.mark_bot, excess_eq_rank_sub_rank_inf₂, v.rk_Γ_inf m a, v.rk_Γ m a, ← mul_sub, mul_div_cancel_left₀ _ T.unit_pos.ne']
theorem dist_Γ_val (a : v.Subbundle₃ A) (p : 0 < ε) : ∃ W, ∀ᶠ α in thin G, ∀ T ∈ v.frames, W ≤ T.width → On T.sitesᶜ A → ∀ y,
    dist (v.Γ T A ⊔ (T.K (α.about y)).pow ι) (T.mark (α.about y) (v.val y A)) ≤ ε * T.unit * α.mass := Values.dist_Γ_val v a p

theorem Γ_K (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (ψ : Profile G) :
    v.Γ T (T'.K (ψ.about v.pt)) = T'.D T ψ := Values.Γ_K v m' m d.symm ψ

theorem dist_inf_mark_sections_le (m : T ∈ v.frames) (a : v.dom T A) (p : 0 < ε) : ∃ M, ∀ M', ∀ᶠ α in thin G, ∀ s : Finset P,
    (s : Set P).PairwiseDisjoint α.about → (s.card * α.mass : ℝ) ∈ Set.Icc M M' →
      dist ((T.K 0).pow ι ⊓ s.inf fun y => T.mark (α.about y) (v.val y A)) (v.Γ T A) ≤ ε := Values.dist_solutions_sections_le v m a p

theorem le_Γ_of_val (m : T ∈ v.frames) (a : v.dom T A) (l : S ≤ (T.K 0).pow ι)
    (h : ∀ η > 0, ∃ᶠ α in thin G, ∃ᶠ y in far G P, T.jets (α.about y) S (v.val y A) ≤ η * α.mass) : S ≤ v.Γ T A := Values.le_Γ_of_val v m a l h

def genericExcess₂ (A X : Ω.Sub ι) : ℝ := ⨆ y, exc (v.val y A) X

theorem tendsto_farExc (a : v.field A) (X) : Tendsto (fun y => exc (v.val y A) X) (far G P) (𝓝 (v.genericExcess₂ A X)) := Values.tendsto_farExc v a X
theorem excess_le_genericExcess (a : v.field A) (X y) : exc (v.val y A) X ≤ v.genericExcess₂ A X := have := a; Values.excess_le_supremumExcess v A X y
theorem genericExcess_sub_excess_mem (m : T ∈ v.frames) (p : 0 ≤ T.width) (a : v.Subbundle₃ A) (o : On T.sitesᶜ A) (o' : On T.sitesᶜ X) :
    T.width * v.genericExcess₂ A X - exc (v.Γ T A) X / T.unit ∈ Set.Icc 0 (v.ht A) := Values.supremumExcess_sub_excess_mem v m p a o o'
theorem sum_farExc (a : v.Subbundle₃ A) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ s : Finset P, (s : Set P).PairwiseDisjoint α.about → ∀ X,
    α.mass * ∑ y ∈ s, (v.genericExcess₂ A X - exc (v.val y A) X - ε) ≤ v.ht A := Values.sum_farExc v a p
theorem exists_sample (a : v.field A) (p : 0 < ε) {q : P → Prop} (h : ∃ᶠ y in far G P, q y) : ∃ s : Finset P, s.Nonempty ∧ (∀ y ∈ s, q y) ∧
    ∀ X, v.genericExcess₂ A X - ε ≤ (∑ y ∈ s, exc (v.val y A) X) / s.card := Values.exists_sample v a p h

theorem generic_iff : v.Generic y ↔ ∀ (ι : Type) [Finite ι] (A B : Ω.Sub ι), v.field A → v.field B → exc (v.val y A) (v.val y B) = exc A B :=
  Values.generic_iff v
theorem generic_enlarge_iff {F : C.Ground} (l : v.Le F) :
    F.Generic y ↔ ∀ (ι : Type) [Finite ι] (A X : Ω.Sub ι), v.Subbundle₃ A → F.const X → exc (v.val y A) X = v.genericExcess₂ A X := Values.generic_enlarge_iff v l

def emb (h : v.Generic y) : PartialFieldEmb v.field Ω := (v.val y).toPartialFieldEmb fun ι _ A B a b => by
  have := v.generic_iff.1 h ι A B a b; rw [exc, exc, (v.val y).rk_eq b] at this; linarith

def tr (g : G) : PartialFieldEmb v.field Ω := v.emb (v.generic.smul g)

@[simp] theorem emb_apply (h : v.Generic y) : v.emb h A = v.val y A := rfl
theorem tr_apply (g : G) : v.tr g A = v.val (g • v.pt) A := rfl
theorem field_tr (g : G) (a : v.field A) : v.field (v.tr g A) := Values.field_tr v g a
theorem val_tr (g : G) (y) (a : v.field A) : v.val y (v.tr g A) = v.val (g • y) A := Values.val_val v (.refl _) g y a
theorem tr_one (a : v.field A) : v.tr 1 A = A := by rw [tr_apply, one_smul, v.val_pt a]
theorem tr_tr (g h : G) (a : v.field A) : v.tr h (v.tr g A) = v.tr (g * h) A := by rw [v.tr_apply h, v.val_tr g _ a, tr_apply, mul_smul]
theorem Γ_translate (g : G) (m : T ∈ v.frames) (a : v.dom T A) : v.Γ (T.translate g) (v.tr g A) = v.Γ T A := Values.Γ_translate v g m a
theorem h0_tr (g : G) (a : v.field A) : v.h0 (v.tr g A) = v.h0 A := Values.h0_tr v g a
theorem ht_tr (g : G) (a : v.field A) : v.ht (v.tr g A) = v.ht A := by unfold ht; rw [v.h0_tr g a, (v.tr g).rk_eq a]
theorem subbundle_translate (g : G) (a : v.Subbundle₃ A) : v.Subbundle₃ (v.tr g A) := ⟨v.field_tr g a.1, by rw [v.h0_tr g a.1, (v.tr g).rk_eq a.1]; exact a.2⟩

theorem exists_of_family {l : Filter P} [l.NeBot] (le : l ≤ far G P) {A : P → Ω.Sub ι} {R : Set Site} {r h : ℝ} (c : R.Countable)
    (a : ∀ᶠ y in l, On R (A y) ∧ rk (A y) = r)
    (s : ∃ᶠ w in atTop, ∀ η > 0, ∃ T ∈ v.frames, ∃ S, T.width = w ∧ Disjoint T.sites R ∧ v.const S ∧ S ≤ (T.K 0).pow ι ∧
      w * r - h - η ≤ rk S / T.unit ∧ ∃ᶠ β in thin G, ∀ᶠ y in l, T.jets (β.about y) S (A y) ≤ η * β.mass) :
    ∃ B, v.Subbundle₃ B ∧ v.ht B ≤ h ∧ On R B ∧ Tendsto (fun y => dist (v.val y B) (A y)) l (𝓝 0) := Values.exists_of_family v le c a s

theorem smul_pt {g : G} (h : g • v.pt = v.pt) (y : P) : g • y = y := Values.smul_pt v h y

end Var

variable [IsRich Ω]

section

variable (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites)
include m m' d

theorem D_sub (E E' ψ) : (T.sub E).D (T'.sub E') ψ = T.D T' ψ ⊓ (T.K E ⊓ T'.K E') := Values.D_sub m m' d E E' ψ

theorem le_D_of_far {Y} {ψ : Profile G} (l : Y ≤ T.K 0 ⊓ T'.K 0)
    (h : ∀ η > 0, ∃ᶠ β in thin G, ∃ᶠ y in far G P, exc Y (T.box T' (ψ.about y) (β.about y)) ≤ η * β.mass) : Y ≤ T.D T' ψ :=
  Values.le_D_of_far m m' d l h

theorem D_sup (ψ φ) : T.D T' (ψ ⊔ φ) ≤ T.D T' ψ ⊓ T.D T' φ ∧ (FaithfulSMul G P → T.D T' (ψ ⊔ φ) = T.D T' ψ ⊓ T.D T' φ) :=
  ⟨le_inf (T.D_anti T' le_sup_left) (T.D_anti T' le_sup_right), fun _ => Values.D_sup m m' d ψ φ⟩

theorem rk_D_eq {U U' : Frame Ω G P} (u : U ∈ C.frames) (u' : U' ∈ C.frames) (d' : Disjoint U.sites U'.sites) (e : U.width = T.width)
    (e' : U'.width = T'.width) (ψ) : rk (U.D U' ψ) / (U.unit * U'.unit) = rk (T.D T' ψ) / (T.unit * T'.unit) := Values.rk_D_eq m m' d u u' d' e e' ψ

end

theorem K_eq_of_orbit (m : T ∈ C.frames) (m' : T' ∈ C.frames) (h : ∀ ψ : Profile G, T.K (ψ.about x) = T'.K (ψ.about x)) : T.K = T'.K :=
  Values.K_eq_of_orbit m m' h

namespace Ground

variable {F F' : C.Ground}

theorem const_D (m : T ∈ F.frames) (m' : T' ∈ F.frames) (d : Disjoint T.sites T'.sites) (ψ) : F.const (T.D T' ψ) := Values.const_D m m' d ψ
theorem adjoin_le_of_frame {N : SubField Ω} (m : T ∈ F.frames) (p : 0 < T.width) (l : F.const ≤ N) (h : T.Over N x) : F.adjoin x ≤ N :=
  F.adjoin_le.2 ⟨l, fun _ => Values.over_of_frame m p l h⟩
theorem rational_of_frame (m : T ∈ F.frames) (p : 0 < T.width) (h : T.Over F.const x) : F.Rational x := fun _ => Values.over_of_frame m p le_rfl h
theorem Le.rational (l : F.Le F') (r : F.Rational x) : F'.Rational x := fun _ => Values.over_of_le l le_rfl fun T m ψ => l.const (r T m ψ)
theorem Le.adjoin_eq (l : F.Le F') (x) : F'.adjoin x = F'.const ⊔ F.adjoin x := Values.adjoin_enlarge l x
theorem mem_frames_iff (r : F.Rational x) : T ∈ F.frames ↔ T ∈ C.frames ∧ T.Over F.const x :=
  ⟨fun m => ⟨m.1, r T m⟩, fun h => Values.mem_frames r h.1 h.2⟩
theorem adjoin_le_overfield_const (F : C.Ground) (x) : F.adjoin x ≤ old F.const := Values.adjoin_le_overfield_const F x

end Ground

end Maass.Curve
