import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.Gysin
import Gln.GaussianModel.Ramanujan.Cycles.Product.Coverings
import Gln.GaussianModel.Ramanujan.Cycles.Product.Subvarieties
import Gln.GaussianModel.Ramanujan.Cycles.Product.SheafPullback
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Points

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Covering Gysin
variable {k : Type} [Field k] {X Y X' Y' : Variety k} {Γ Γ' M M' N : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [Group Γ'] [AddCommGroup M']
  [Module ℂ M'] [AddCommGroup N] [Module ℂ N] {C : X.Covering Γ} {D : Y.Covering Γ} {C' : X'.Covering Γ'} {D' : Y'.Covering Γ'}
  {ρ : Representation ℂ Γ M} {ρ' : Representation ℂ Γ' M'} {τ : Representation ℂ (Γ × Γ') N}

variable (ρ ρ' τ) in
structure External where
  map : M →ₗ[ℂ] M' →ₗ[ℂ] N
  equivariant (γ γ' m m') : τ (γ, γ') (map m m') = map (ρ γ m) (ρ' γ' m')

namespace External
variable (β : External ρ ρ' τ) {c : X.Point → M} {c' : X'.Point → M'} {V : X.Mod} {V' : X'.Mod}

def coef (c : X.Point → M) (c' : X'.Point → M') (z : (X.prod X').Point) : N := β.map (c ((X.fst X').pt z)) (c' ((X.snd X').pt z))

theorem dom_subset : (X.fst X').pt ⁻¹' C.dom ρ c ∩ (X.snd X').pt ⁻¹' C'.dom ρ' c' ⊆ (C.prod C').dom τ (β.coef c c') := fun _ ⟨a, b⟩ =>
  ⟨mem_prod_Z.2 ⟨a.1, b.1⟩, fun _ l => (congrArg₂ (β.map · ·) (a.2 _ (Map.pt_mono _ l)) (b.2 _ (Map.pt_mono _ l))).trans (β.equivariant ..).symm⟩

theorem on_dom (o : V.IsCoherentSupportedIn (C.dom ρ c)) (o' : V'.IsCoherentSupportedIn (C'.dom ρ' c')) : (V.box V').IsCoherentSupportedIn ((C.prod C').dom τ (β.coef c c')) := (on_box o o').mono β.dom_subset

@[irreducible] def box : C.Test ρ →ₗ[ℂ] C'.Test ρ' →ₗ[ℂ] (C.prod C').Test τ :=
  Test.extend fun c V => Test.extend fun c' V' => (C.prod C').of τ (β.coef c c') (V.box V')

variable [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective]

theorem box_of (o : V.IsCoherentSupportedIn (C.dom ρ c)) (o' : V'.IsCoherentSupportedIn (C'.dom ρ' c')) :
    β.box (C.of ρ c V) (C'.of ρ' c' V') = (C.prod C').of τ (β.coef c c') (V.box V') := by
  have r {c} {V : X.Mod} (o : V.IsCoherentSupportedIn (C.dom ρ c)) : C'.IsRule ρ' fun c' V' => (C.prod C').of τ (β.coef c c') (V.box V') :=
    ⟨fun _ => ⟨fun n => of_null (n.pull _).tensor_right, fun u v o' i e s => (isRule_of.additive _).exact _ _ (β.on_dom o o')
      (Mod.boxMap_injective injective_id i) (Mod.boxMap_exact_right V e) (Mod.boxMap_surjective surjective_id s)⟩,
      fun a b h h' e => isRule_of.linear a b (β.on_dom o h) (β.on_dom o h') fun z m => by simp [coef, e _ ((on_box o h.self).2 m).2]⟩
  rw [box, IsRule.extend_of ⟨fun c => ⟨fun n => ?_, fun u v o i e s => ?_⟩, fun a b h h' e => ?_⟩ o, (r o).extend_of o'] <;>
    refine Test.hom_ext fun c' V' _ o' => ?_
  · exact ((r (.of_null n)).extend_of o').trans (of_null (n.pull _).tensor_left)
  · rw [LinearMap.add_apply, (r o).extend_of o', (r (o.of_injective u i)).extend_of o', (r (o.of_surjective v s)).extend_of o']
    exact (isRule_of.additive _).exact _ _ (β.on_dom o o') (Mod.boxMap_injective i injective_id) (Mod.boxMap_exact_left V' e)
      (Mod.boxMap_surjective s surjective_id)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, (r h).extend_of o', (r h').extend_of o', (r (h.dom_linear a b h' e)).extend_of o']
    exact isRule_of.linear a b (β.on_dom h o') (β.on_dom h' o') fun z m => by simp [coef, e _ ((on_box h.self o').2 m).1]

variable (f : D.Hom C) (f' : D'.Hom C') (t : C.Test ρ) (t' : C'.Test ρ')

theorem twist_box (g : X.G) (g' : X'.G) : twist (X := X.prod X') (g, g') (β.box t t') = β.box (twist g t) (twist g' t') := by
  induction t using Test.induction with
  | of c _ V _ _ o =>
    induction t' using Test.induction with
    | of c' _ V' _ _ o' =>
      rw [twist_of o, twist_of o', β.box_of o o', β.box_of (o.twist g) (o'.twist g')]
      exact (twist_of (β.on_dom o o') _).trans ((isRule_of.additive _).of_bijective (β.on_dom (o.twist g) (o'.twist g')) (V.boxTwist V' g g').hom
        (Mod.equiv (V.boxTwist V' g g')).bijective).symm
    | _ => simp only [map_zero, map_add, *]
  | _ => simp only [map_zero, map_add, LinearMap.add_apply, LinearMap.zero_apply, *]

private theorem twist_left (g : X.G) (t : C.Test ρ) : β.box.flip t' (twist g t) = twist (X := X.prod X') (g, 0) (β.box.flip t' t) := by
  simpa using (β.twist_box t t' g 0).symm

private theorem twist_right (g : X'.G) (t' : C'.Test ρ') : β.box t (twist g t') = twist (X := X.prod X') (0, g) (β.box t t') := by
  simpa using (β.twist_box t t' 0 g).symm

theorem chern_box (g : X.G) (g' : X'.G) : chern (X := X.prod X') (g, g') (β.box t t') = β.box (chern g t) t' + β.box t (chern g' t') := by
  rw [← Prod.fst_add_snd (g, g')]
  exact (LinearMap.congr_fun (chern_add ..) _).trans (congrArg₂ (· + ·) (map_chern _ (β.twist_left t' g) t) (map_chern _ (β.twist_right t g') t')).symm

omit [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective] in
theorem coef_comp [f.Linear] [f'.Linear] : β.coef c c' ∘ (f.prod f').pt = β.coef (c ∘ f.pt) (c' ∘ f'.pt) := by ext; simp [coef]

theorem pull_box [C.Smooth] [C'.Smooth] [f.Linear] [f'.Linear] : (f.prod f').pull (β.box t t') = β.box (f.pull t) (f'.pull t') := by
  induction t using Test.induction with
  | of c _ V _ _ o =>
    induction t' using Test.induction with
    | of c' _ V' _ _ o' =>
      have b := f.finOn_tor o
      have b' := f'.finOn_tor o'
      have a := (D.prod D').isAdditive_of τ (β.coef (c ∘ f.pt) (c' ∘ f'.pt))
      have e : (f.prodMap (.id X')).comp ((Map.id Y).prodMap f'.toMap) = (f.prod f').toMap := congrArg Hom.toMap (f.prod_comp (.id C') (.id D) f')
      have l := like_tor_left f.toMap V V'
      have l' (n j) := ((((Map.id Y).prodMap f'.toMap).rightExact.like_tor (l n) j).trans (like_tor_right f'.toMap _ V' j)).symm
      have fin (n) : FinOn _ fun j => (f.tor V n).box (f'.tor V' j) :=
        ⟨fun j => β.on_dom (b.each n) (b'.each j), b'.null.mono fun _ z => (z.pull _).tensor_right⟩
      rw [β.box_of o o', Hom.pull_of _ (β.on_dom o o'), coef_comp, ← e, Map.altSum_tor_comp _ _
        (b.null.mono fun n z => ((l n).symm.on (.of_null (z.pull _).tensor_left)).null) (fun n => (fin n).of_like (l' n)) a,
        f.pull_of o, f'.pull_of o', ← LinearMap.flip_apply, map_altSum (β.box.flip _) (b.zero (D.isAdditive_of ρ _))]
      refine altSum_congr fun n => ((fin n).altSum_like a (l' n)).symm.trans ?_
      rw [LinearMap.flip_apply, map_altSum _ (b'.zero (D'.isAdditive_of ρ' _))]
      exact altSum_congr fun j => (β.box_of (b.each n) (b'.each j)).symm
    | _ => simp only [map_zero, map_add, *]
  | _ => simp only [map_zero, map_add, LinearMap.add_apply, LinearMap.zero_apply, *]

theorem push_box [f.Onto] [f'.Onto] (t t') : (f.prod f').push (β.box t t') = β.box (f.push t) (f'.push t') := by
  induction t using f.push_induction with
  | of c V o =>
    induction t' using f'.push_induction with
    | of c' V' o' =>
      rw [f.push_of o, f'.push_of o', β.box_of o o', β.box_of (f.on_direct o) (f'.on_direct o'), ← coef_comp]
      let u := boxOver f.toMap f'.toMap (f.pullDesc (f.direct V) V (f.ofDirect V) fun _ _ => id) (f'.pullDesc (f'.direct V') V' (f'.ofDirect V') fun _ _ => id)
      refine (f.prod f').push_of_bijective (β.coef_comp f f' ▸ β.on_dom o o') (u.hom ∘ₛₗ (f.prodMap f'.toMap).toPull _) ?_
        fun _ _ m => u.map_mem (Map.toPull_mem _ m)
      refine (Bijective.of_comp_iff _ (Mod.toBox_bijective ..)).1 ((congrArg Bijective (funext fun x => ?_)).mpr (V.toBox_bijective V'))
      induction x using TensorProduct.inductionOn with
      | tmul v v' => exact (boxOver_apply ..).trans (congrArg₂ (fun v v' => V.toBox V' (v ⊗ₜ v')) (f.descLin_toPull ..) (f'.descLin_toPull ..))
      | add x y a b => exact Eq.trans (by simp only [Function.comp_apply, map_add]) ((congrArg₂ (· + ·) a b).trans ((V.toBox V').map_add x y).symm)
    | _ => simp only [map_zero, map_add, *]
  | _ => simp only [map_zero, map_add, LinearMap.add_apply, LinearMap.zero_apply, *]

theorem gysin_box_left [f.Onto] (g : X.G) (t) : (f.prod (.id C')).gysin (g, 0) (β.box t t') = β.box (f.gysin g t) t' :=
  (congrArg (todd _) (by rw [β.push_box, Hom.push_id]; rfl)).trans (map_todd _ (β.twist_left t' g) (f.push t)).symm

theorem gysin_box_right [f'.Onto] (g : X'.G) (t') : ((Covering.Hom.id C).prod f').gysin (0, g) (β.box t t') = β.box t (f'.gysin g t') :=
  (congrArg (todd _) (by rw [β.push_box, Hom.push_id])).trans (map_todd _ (β.twist_right t g) (f'.push t')).symm

theorem box_mem_below {i j : ℕ} {t : C.Test ρ} {t' : C'.Test ρ'} (h : t ∈ C.below ρ (i + 1)) (h' : t' ∈ C'.below ρ' j) :
    β.box t t' ∈ (C.prod C').below τ (i + j) := by
  refine Submodule.map₂_le.1 ?_ t h t' h'
  rw [below, below, Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨c, V, o, d, rfl⟩, _, ⟨c', V', o', d', rfl⟩, rfl⟩
  refine Set.mem_of_eq_of_mem (β.box_of o o') (of_mem_below (β.on_dom o o') fun z m => ?_)
  have m := (on_box o.self o'.self).2 m
  linarith [d _ m.1, d' _ m.2, dim_le_pt_prod X X' z]

theorem box_gen [IsAlgClosed k] (x : X.Point) (x' : X'.Point) (m m') :
    β.box (C.gen ρ x m) (C'.gen ρ' x' m') = (C.prod C').gen τ (x.prod x') (β.map m m') := by
  by_cases h : x ∈ C.Z ∧ x' ∈ C'.Z
  swap
  · rw [gen_of_notMem (x := x.prod x') (by simpa only [mem_prod_Z, Point.fst_prod, Point.snd_prod])]
    obtain h | h := not_and_or.1 h <;> simp [gen_of_notMem h]
  have d := mem_dom_spread (ρ := ρ) h.1 m
  have d' := mem_dom_spread (ρ := ρ') h.2 m'
  have z := β.dom_subset (a := x.prod x') ⟨(Set.mem_of_eq_of_mem (x.fst_prod x') d :), (Set.mem_of_eq_of_mem (x.snd_prod x') d' :)⟩
  have e := of_sheaf z
  rw [coef, Point.fst_prod, Point.snd_prod, spread_self h.1, spread_self h.2] at e
  rw [← e, gen_eq_of h.1, gen_eq_of h.2, β.box_of (x.over.on_dom d) (x'.over.on_dom d')]
  obtain ⟨u, b⟩ := exists_box_quot x.ideal x'.ideal (x.prod x').ideal rfl
  exact (((C.prod C').isAdditive_of τ _).of_bijective ((x.prod x').over.on_dom z) u b).symm

theorem box_point [IsGround k] {z : (X.prod X').Point} (h : z ∈ (C.prod C').Z) (m m') :
    β.box (C.point ρ ((X.fst X').pt z) m) (C'.point ρ' ((X.snd X').pt z) m') = (C.prod C').point τ z (β.map m m') := by
  obtain ⟨w, l, top⟩ := z.exists_isMax
  obtain ⟨m, rfl⟩ := (ρ.apply_bijective (C.move ((X.fst X').pt z) ((X.fst X').pt w))).2 m
  obtain ⟨m', rfl⟩ := (ρ'.apply_bijective (C'.move ((X.snd X').pt z) ((X.snd X').pt w))).2 m'
  have ⟨a, b⟩ := Point.isMax_prod.1 ((Point.prod_pt top).symm ▸ top)
  rw [point_of_le (mem_prod_Z.1 h).1 (Map.pt_mono _ l), point_of_le (mem_prod_Z.1 h).2 (Map.pt_mono _ l), point_of_isMax a, point_of_isMax b,
    box_gen, Point.prod_pt top, ← point_of_isMax top, ← point_of_le h l, ← β.equivariant]
  rfl

variable {Δ Δ' P P' Q : Type} [Group Δ] [Group Δ'] [AddCommGroup P] [Module ℂ P] [AddCommGroup P'] [Module ℂ P'] [AddCommGroup Q] [Module ℂ Q]
  {E : X.Covering Δ} {E' : X'.Covering Δ'} {σ : Representation ℂ Δ P} {σ' : Representation ℂ Δ' P'} {υ : Representation ℂ (Δ × Δ') Q}

theorem recolour_box (γ : External σ σ' υ) (R : LocalSystemAddMap C ρ E σ) (R' : LocalSystemAddMap C' ρ' E' σ') (S : LocalSystemAddMap (C.prod C') τ (E.prod E') υ)
    (h : ∀ z ∈ (C.prod C').Z, ∀ m m', S.map z (β.map m m') = γ.map (R.map ((X.fst X').pt z) m) (R'.map ((X.snd X').pt z) m')) :
    recolour S (β.box t t') = γ.box (recolour R t) (recolour R' t') := by
  induction t using Test.induction with
  | of c _ V _ _ o =>
    induction t' using Test.induction with
    | of c' _ V' _ _ o' =>
      rw [β.box_of o o', recolour_of _ o, recolour_of _ o', recolour_of _ (β.on_dom o o'), γ.box_of (o.mono R.dom_subset) (o'.mono R'.dom_subset)]
      exact of_congr (γ.on_dom (o.mono R.dom_subset) (o'.mono R'.dom_subset)) fun z m => h z ((β.on_dom o o').2 m).1 ..
    | _ => simp only [map_zero, map_add, *]
  | _ => simp only [map_zero, map_add, LinearMap.add_apply, LinearMap.zero_apply, *]

end External
end RamanujanBound.Variety
