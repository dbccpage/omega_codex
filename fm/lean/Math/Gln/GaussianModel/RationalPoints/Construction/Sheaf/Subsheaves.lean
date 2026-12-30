import Gln.GaussianModel.RationalPoints.Construction.Sheaf.ChangeOfVariables
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Sites
import Gln.GaussianModel.RationalPoints.Scalars.Maps

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  {V V' : Vars c} {F G : Axis c} {A B X Y : L.Sub ι} {P : Class L} {Q : L.Sub Unit} {S : Set Site} {ψ : Z → ℝ} {η : ℝ}

namespace Vars

theorem closed_sh (V : Vars c) : V.SubsheafClass.Closed := by rw [SubsheafClass, sInf_eq_iInf]; exact Class.closed_iInf fun _ => Class.closed_iInf (·.1)
theorem closed_moving (V : Vars c) : V.Mov.Closed := by rw [Mov, sInf_eq_iInf]; exact Class.closed_iInf fun _ => Class.closed_iInf (·.1)
theorem sh_of_coef (h : V.Coef X) : V.SubsheafClass X := fun _ p => p.2.1 h
theorem rat_of_coef (h : V.Coef X) : V.Rat X := ⟨c.alg_of_const h.1, h.2⟩
theorem moving_of_rational (h : V.Rat X) : V.Mov X := fun _ p => p.2.1 h
theorem moving_of_subsheaf (h : V.SubsheafClass X) : V.Mov X := fun _ p => p.2.2.1 h
theorem sh_Γ (m : F ∈ V.axes) (h : V.Rat B) : V.SubsheafClass (F.Γ B ⊓ (F.T (V.w F)).pow ι) := fun _ p => p.2.2 F m ι B h
theorem sh_T (m : F ∈ V.axes) : V.SubsheafClass (F.T (V.w F)) := by simpa using sh_Γ (ι := Unit) m (Class.top _)
theorem subsheaf_ambient (V : Vars c) : V.SubsheafClass V.amb := Class.finsetInf _ fun _ => sh_T
theorem moving_K_inf_T (m : F ∈ V.axes) (p : Profile ψ) : V.Mov (F.K ψ ⊓ F.T (V.w F)) := fun _ h => h.2.2.2 F m ψ p
theorem moving_T (m : F ∈ V.axes) : V.Mov (F.T (V.w F)) := moving_of_subsheaf (sh_T m)
theorem moving_ambient (V : Vars c) : V.Mov V.amb := moving_of_subsheaf V.subsheaf_ambient
theorem off_of_rat (m : F ∈ V.axes) (h : V.Rat B) : F.Off B := ⟨h.1, On.mono h.2 (Set.compl_subset_compl.2 (V.sites_subset m))⟩

theorem sh_le (closed : P.Closed) (coef : ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, V.Coef B → P B)
    (Γ : ∀ {F} {ι : Type} [Finite ι] {B : L.Sub ι}, F ∈ V.axes → V.Rat B → P (F.Γ B ⊓ (F.T (V.w F)).pow ι)) : V.SubsheafClass ≤ P :=
  sInf_le ⟨closed, fun _ _ _ => coef, fun _ m _ _ _ => Γ m⟩

theorem moving_le_of_generators (closed : P.Closed) (rat : ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, V.Rat B → P B)
    (Γ : ∀ {F} {ι : Type} [Finite ι] {B : L.Sub ι}, F ∈ V.axes → V.Rat B → P (F.Γ B ⊓ (F.T (V.w F)).pow ι))
    (K : ∀ {F ψ}, F ∈ V.axes → Profile ψ → P (F.K ψ ⊓ F.T (V.w F))) : V.Mov ≤ P :=
  sInf_le ⟨closed, fun _ _ _ => rat, sh_le closed (rat <| rat_of_coef ·) Γ, fun _ m _ => K m⟩

theorem const_of_sh (h : V.SubsheafClass X) : c.C X := sh_le c.C.ample.closed (·.1) (fun _ _ => by in_class) h
theorem alg_of_moving (h : V.Mov X) : c.Alg X := moving_le_of_generators (P := c.Alg) c.square.copious_alg.closed (·.1) (fun _ _ => by in_class) (fun _ _ => by in_class) h

theorem mem_image_of_moving (φ : PartialRankEmbedding V.Mov L) (h : V.Mov X) (closed : P.Closed) (rat : ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, V.Rat B → P (φ B))
    (Γ : ∀ {F} {ι : Type} [Finite ι] {B : L.Sub ι}, F ∈ V.axes → V.Rat B → P (φ (F.Γ B ⊓ (F.T (V.w F)).pow ι)))
    (K : ∀ {F ψ}, F ∈ V.axes → Profile ψ → P (φ (F.K ψ ⊓ F.T (V.w F)))) : P (φ X) :=
  (moving_le_of_generators (φ.closed_preimage V.closed_moving closed) (fun r => ⟨moving_of_rational r, rat r⟩) (fun m r => ⟨moving_of_subsheaf (sh_Γ m r), Γ m r⟩)
    (fun m p => ⟨moving_K_inf_T m p, K m p⟩) h).2

theorem ext_of_moving (φ χ : PartialRankEmbedding V.Mov L) (h : V.Mov X) (rat : ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, V.Rat B → φ B = χ B)
    (Γ : ∀ {F} {ι : Type} [Finite ι] {B : L.Sub ι}, F ∈ V.axes → V.Rat B → φ (F.Γ B ⊓ (F.T (V.w F)).pow ι) = χ (F.Γ B ⊓ (F.T (V.w F)).pow ι))
    (K : ∀ {F ψ}, F ∈ V.axes → Profile ψ → φ (F.K ψ ⊓ F.T (V.w F)) = χ (F.K ψ ⊓ F.T (V.w F))) : φ X = χ X :=
  (moving_le_of_generators (closed_equalizer φ χ V.closed_moving V.closed_moving) (fun r => ⟨and_self_iff.2 (moving_of_rational r), rat r⟩)
    (fun m r => ⟨and_self_iff.2 (moving_of_subsheaf (sh_Γ m r)), Γ m r⟩) (fun m p => ⟨and_self_iff.2 (moving_K_inf_T m p), K m p⟩) h).2

theorem rat_shift (h : V.Rat X) (z : Z) : V.Rat (c.tr z X) := ⟨c.alg_tr z h.1, c.on_tr z h.2⟩

theorem shift_K_T (F : Axis c) (p : Profile ψ) (w z) : c.tr z (F.K ψ ⊓ F.T w) = F.K (Z.shift z ψ) ⊓ F.T w := by
  rw [(c.tr z).map_inf (F.alg_K _) (by in_class), F.tr_K p, c.tr_const (F.const_T w)]

theorem moving_shift (h : V.Mov X) (z : Z) : V.Mov (c.tr z X) := by
  refine mem_image_of_moving ((c.tr z).restrict fun _ _ _ => alg_of_moving) h V.closed_moving (fun r => moving_of_rational (rat_shift r z)) (fun m r => ?_) fun m p => ?_
  · rw [PartialRankEmbedding.restrict_apply, c.tr_const (by in_class)]; exact moving_of_subsheaf (sh_Γ m r)
  · rw [PartialRankEmbedding.restrict_apply, shift_K_T _ p]; exact moving_K_inf_T m (p.shift z)

section
variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
instance : V.Coef.HasScalars k := ⟨fun a => ⟨c.C.scalar a, (On _).scalar a⟩⟩
instance : V.Rat.HasScalars k := ⟨fun a => rat_of_coef (V.Coef.scalar a)⟩
instance : V.SubsheafClass.HasScalars k := ⟨fun a => sh_of_coef (V.Coef.scalar a)⟩
instance : V.Mov.HasScalars k := ⟨fun a => moving_of_subsheaf (V.SubsheafClass.scalar a)⟩
end

theorem map_inf_ambient (h : V.SubsheafClass X) (f : Mat ι κ) : X.map f ⊓ V.amb.pow κ = (X ⊓ V.amb.pow ι).map f := by
  let P : Class L := ⨅ F ∈ V.axes, splits (F.on_T (w := V.w F) subset_rfl)
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} : P X ↔ ∀ F ∈ V.axes, ∃ N, Split F.sites (F.T (V.w F)) N X := by
    simp only [P, Class.iInf_apply]; rfl
  have Γ {G} {ι : Type} [Finite ι] {B : L.Sub ι} (n : G ∈ V.axes) (r : V.Rat B) : P (G.Γ B ⊓ (G.T (V.w G)).pow ι) := mem.2 fun F m => by
    obtain rfl | e := eq_or_ne F G
    · exact ⟨_, .of_le inf_le_right⟩
    · have := V.disjoint m n e; have := off_of_rat m r
      exact ⟨_, .refl (by in_class)⟩
  have := sh_le P.closed_closure (fun b => P.le_closure (mem.2 fun F m => ⟨_, .refl (off_of_rat m (rat_of_coef b)).2⟩)) (fun m r => P.le_closure (Γ m r)) h
  refine Class.closure_induction (p := fun X => X.map f ⊓ V.amb.pow κ = (X ⊓ V.amb.pow ι).map f) this (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  refine V.axes.induction_on' (motive := fun s => ∀ X : L.Sub ι, P X → X.map f ⊓ (s.inf fun F => F.T (V.w F)).pow κ =
    (X ⊓ (s.inf fun F => F.T (V.w F)).pow ι).map f) (by simp) fun F s m _ _ ih X p => ?_
  obtain ⟨N, k⟩ := mem.1 p F m
  simp only [Finset.inf_insert, pow_inf, ← inf_assoc]
  rw [k.map_inf (F.on_T subset_rfl), ih _ (P.inf p (by simpa using Γ (ι := ι) m (Class.top _)))]

namespace Copy
variable {g : Equiv.Perm Site} {e : Axis c → Axis c} (k : V.Copy V' g e)
include k

theorem on_iff : On V'.sitesᶜ (perm g X) ↔ On V.sitesᶜ X := by rw [k.sites, ← g.image_compl, on_image_perm]

theorem rat_iff : V'.Rat (perm g X) ↔ V.Rat X :=
  and_congr ⟨fun h => perm_inv_perm g X ▸ c.square.copious_alg.perm g⁻¹ h, c.square.copious_alg.perm g⟩ k.on_iff

theorem coef_iff : V'.Coef (perm g X) ↔ V.Coef X := and_congr ⟨fun h => perm_inv_perm g X ▸ c.C.ample.perm g⁻¹ h, c.C.ample.perm g⟩ k.on_iff

theorem perm_Γ (m : F ∈ V.axes) : perm g (F.Γ B ⊓ (F.T (V.w F)).pow ι) = (e F).Γ (perm g B) ⊓ ((e F).T (V'.w (e F))).pow ι := by
  simp [k.w_eq m, (k.copy m).T, (k.copy m).Γ]

theorem perm_K (m : F ∈ V.axes) (p : Profile ψ) : perm g (F.K ψ ⊓ F.T (V.w F)) = (e F).K ψ ⊓ (e F).T (V'.w (e F)) := by
  simp [k.w_eq m, (k.copy m).T, (k.copy m).K p]

theorem sh_iff : V'.SubsheafClass (perm g X) ↔ V.SubsheafClass X := by
  refine ⟨fun h => perm_inv_perm g X ▸ sh_le (V.closed_sh.preimage (perm g⁻¹)) (fun b => sh_of_coef (k.coef_iff.1 (by simpa))) (fun {_ _ _ B} n r => ?_) h,
    fun h => sh_le (V'.closed_sh.preimage (perm g)) (fun b => sh_of_coef (k.coef_iff.2 b)) (fun m r => ?_) h⟩
  · obtain ⟨F, m, rfl⟩ := k.exists_eq n
    rw [Class.preimage_apply, ← perm_perm_inv g B, ← k.perm_Γ m, perm_inv_perm]
    exact sh_Γ m (k.rat_iff.1 (by simpa))
  · rw [Class.preimage_apply, k.perm_Γ m]; exact sh_Γ (k.mem m) (k.rat_iff.2 r)

theorem moving_perm (h : V.Mov X) : V'.Mov (perm g X) := by
  refine moving_le_of_generators (V'.closed_moving.preimage (perm g)) (fun b => moving_of_rational (k.rat_iff.2 b)) (fun m r => ?_) (fun m p => ?_) h
  · rw [Class.preimage_apply, k.perm_Γ m]; exact moving_of_subsheaf (sh_Γ (k.mem m) (k.rat_iff.2 r))
  · rw [Class.preimage_apply, k.perm_K m p]; exact moving_K_inf_T (k.mem m) p

end Copy

theorem exists_sh_near {Q' Q : L.Sub Unit} (q' : V.Coef Q') (q : V.Coef Q) (l : Q' < Q) (i' : Indep Q' A) (i : Indep Q A) (h : V.SubsheafClass X)
    (d : dist X (A ⊓ Q.pow ι ⊔ Q'.pow ι) < η * (rk Q - rk Q')) : ∃ Y, V.SubsheafClass Y ∧ dist Y A < η :=
  exists_near V.countable (fun _ f => (copy_self f).sh_iff.2 h) q'.2 q.2 l i' i d

theorem coef_freeze (l : V ≤ V') (h : V'.Coef X) : V.Coef X := ⟨h.1, On.mono h.2 (Set.compl_subset_compl.2 (sites_mono l))⟩
theorem rat_freeze (l : V ≤ V') (h : V'.Rat X) : V.Rat X := ⟨h.1, On.mono h.2 (Set.compl_subset_compl.2 (sites_mono l))⟩

theorem disjoint_frozen (l : V ≤ V') (m : F ∈ V'.axes) (n : F ∉ V.axes) : Disjoint V.sites F.sites :=
  Set.disjoint_iUnion₂_left.2 fun _ k => V'.disjoint (l k).1 m (ne_of_mem_of_not_mem k n)

theorem coef_frozen (l : V ≤ V') (m : F ∈ V'.axes) (n : F ∉ V.axes) (r : V'.Rat B) (w) : V.Coef (F.Γ B ⊓ (F.T w).pow ι) :=
  have := disjoint_frozen l m n; have := (rat_freeze l r).2
  ⟨by in_class, by in_class⟩

theorem rat_frozen (l : V ≤ V') (m : F ∈ V'.axes) (n : F ∉ V.axes) (ψ w) : V.Rat (F.K ψ ⊓ F.T w) :=
  have := disjoint_frozen l m n
  ⟨by in_class, by in_class⟩

theorem subsheafClass_freeze (l : V ≤ V') (h : V'.SubsheafClass X) : V.SubsheafClass X := by
  refine sh_le V.closed_sh (fun b => sh_of_coef (coef_freeze l b)) (fun {F _ _ _} m r => ?_) h
  by_cases n : F ∈ V.axes
  exacts [(l n).2 ▸ sh_Γ n (rat_freeze l r), sh_of_coef (coef_frozen l m n r _)]

theorem moving_of_le_vars (l : V ≤ V') (h : V'.Mov X) : V.Mov X := by
  refine moving_le_of_generators V.closed_moving (fun b => moving_of_rational (rat_freeze l b)) (fun m r => moving_of_subsheaf (subsheafClass_freeze l (sh_Γ m r))) (fun {F _} m p => ?_) h
  by_cases n : F ∈ V.axes
  exacts [(l n).2 ▸ moving_K_inf_T n p, moving_of_rational (rat_frozen l m n ..)]

theorem moving_induction_local (l : V ≤ V') (h : V.Mov X) (o : On (V'.sites \ V.sites)ᶜ X) (closed : P.Closed)
    (coef : ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, V'.Coef B → P B)
    (Γ : ∀ {F} {ι : Type} [Finite ι] {B : L.Sub ι}, F ∈ V.axes → V'.Rat B → P (F.Γ B ⊓ (F.T (V'.w F)).pow ι))
    (K : V.SubsheafClass X ∨ V'.Rat ≤ P ∧ ∀ {F ψ}, F ∈ V.axes → Profile ψ → P (F.K ψ ⊓ F.T (V'.w F))) : P X := by
  refine of_moved V.countable (V'.countable.mono Set.sdiff_subset) Set.disjoint_sdiff_right o ?_
  have off {ι : Type} [Finite ι] {B : L.Sub ι} (a : On V.sitesᶜ B) (b : On (V'.sites \ V.sites)ᶜ B) : On V'.sitesᶜ B := On.mono (On.inter a b) (by grind)
  have Γ' {F} {ι : Type} [Finite ι] {B : L.Sub ι} (m : F ∈ V.axes) (r : V.Rat B) : moved P V.sites (V'.sites \ V.sites) (F.Γ B ⊓ (F.T (V.w F)).pow ι) := by
    refine (eventually_on B).mono fun R o g f d => ?_
    replace r := (copy_self f).rat_iff.2 r
    rw [(copy_self f).perm_Γ m, id, ← (l m).2]
    exact Γ m ⟨r.1, off r.2 (On.compl (On.image o g) d)⟩
  rcases K with s | ⟨rat, K⟩
  · exact sh_le (closed_moved closed) (fun b => moved_of fun g f o => have b := (copy_self f).coef_iff.2 b; coef ⟨b.1, off b.2 o⟩) Γ' s
  · refine moving_le_of_generators (closed_moved closed) (fun b => moved_of fun g f o => have b := (copy_self f).rat_iff.2 b; rat ⟨b.1, off b.2 o⟩) Γ'
      (fun m p => moved_of fun g f _ => ?_) h
    rw [(copy_self f).perm_K m p, id, ← (l m).2]; exact K m p

theorem sh_extend (l : V ≤ V') (h : V.SubsheafClass X) (o : On (V'.sites \ V.sites)ᶜ X) : V'.SubsheafClass X :=
  moving_induction_local l (moving_of_subsheaf h) o V'.closed_sh sh_of_coef (fun m => sh_Γ (l m).1) (.inl h)

theorem moving_extend (l : V ≤ V') (h : V.Mov X) (o : On (V'.sites \ V.sites)ᶜ X) : V'.Mov X :=
  moving_induction_local l h o V'.closed_moving (moving_of_subsheaf <| sh_of_coef ·) (fun m r => moving_of_subsheaf (sh_Γ (l m).1 r)) (.inr ⟨fun _ _ _ => moving_of_rational, fun m => moving_K_inf_T (l m).1⟩)

theorem New.on {w} (n : V.New F w) (o : On F.sitesᶜ X) : On (n.vars.sites \ V.sites)ᶜ X := On.mono o (by rw [n.vars_sites]; grind)
theorem New.sh {w} (n : V.New F w) (h : V.SubsheafClass X) (o : On F.sitesᶜ X) : n.vars.SubsheafClass X := sh_extend n.le h (n.on o)
theorem New.moving_new_vars {w} (n : V.New F w) (h : V.Mov X) (o : On F.sitesᶜ X) : n.vars.Mov X := moving_extend n.le h (n.on o)

end Vars
end GaussianFoundations.Points.Construction
