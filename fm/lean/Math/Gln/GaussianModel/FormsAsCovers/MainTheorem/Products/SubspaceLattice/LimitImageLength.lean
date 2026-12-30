import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RealLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.TwistedEndomorphismSystems
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.FreeCover

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound

section

variable {K V U T : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup T] [Module Kᵐᵒᵖ T] [IsLat K T]

theorem exists_lift_map {f : V →ₗ[Kᵐᵒᵖ] U} {u : T →ₗ[Kᵐᵒᵖ] U} {A} (h : u.range ≤ .map f A) : ∃ v : T →ₗ[Kᵐᵒᵖ] V, v.range ≤ A ∧ f ∘ₗ v = u := by
  obtain ⟨v, e⟩ := Module.projective_lifting_property (f.submoduleMap A) (u.codRestrict _ fun x => h ⟨x, rfl⟩) (f.submoduleMap_surjective A)
  exact ⟨A.subtype ∘ₗ v, fun _ ⟨x, k⟩ => k ▸ (v x).2, LinearMap.ext fun x => congr(($e x).1)⟩

theorem exists_descend {f : V →ₗ[Kᵐᵒᵖ] U} {u : V →ₗ[Kᵐᵒᵖ] T} {A} (h : .comap f A ≤ u.ker) : ∃ v : U →ₗ[Kᵐᵒᵖ] T, A ≤ v.ker ∧ v ∘ₗ f = u := by
  have : IsLat K Kᵐᵒᵖ := {}
  have b : Module.Baer Kᵐᵒᵖ T := fun I g => (Free.exists_extension I.injective_subtype g (map_sub g) fun _ => map_smul g _).imp fun _ e x m => e ⟨x, m⟩
  obtain ⟨v, e⟩ := b.extension_property (Submodule.mapQ (.comap f A) A f le_rfl) (LinearMap.ker_eq_bot.1 (by simp [Submodule.ker_mapQ])) (Submodule.liftQ _ u h)
  exact ⟨v ∘ₗ A.mkQ, A.ker_mkQ.ge.trans (LinearMap.ker_le_ker_comp ..), LinearMap.ext fun x => congr($e (Submodule.Quotient.mk x))⟩

theorem exists_projection {A : Submodule Kᵐᵒᵖ T} (h : A.FG) : ∃ p : T →ₗ[Kᵐᵒᵖ] T, LinearMap.IsProj A p := by
  have := IsLat.of_fg h
  obtain ⟨p, e⟩ := Free.exists_extension A.injective_subtype id (fun _ _ => rfl) fun _ _ => rfl
  exact ⟨A.subtype ∘ₗ p, fun x => (p x).2, fun x m => congr($(e ⟨x, m⟩).1)⟩

theorem fg_comap [Module.Finite Kᵐᵒᵖ V] (f : V →ₗ[Kᵐᵒᵖ] T) {A : Submodule Kᵐᵒᵖ T} (h : A.FG) : (A.comap f).FG := by
  obtain ⟨p, k⟩ := exists_projection h
  have := IsLat.of_fg (Submodule.fg_range (p ∘ₗ f - f))
  have := Module.finitePresentation_of_projective Kᵐᵒᵖ (p ∘ₗ f - f).range
  convert Module.FinitePresentation.fg_ker _ (p ∘ₗ f - f).surjective_rangeRestrict
  ext; simp [k.mem_iff_map_id, sub_eq_zero]

theorem fg_inf_comap (f : V →ₗ[Kᵐᵒᵖ] T) {A : Submodule Kᵐᵒᵖ V} {B : Submodule Kᵐᵒᵖ T} (a : A.FG) (b : B.FG) : (A ⊓ B.comap f).FG :=
  have := Module.Finite.iff_fg.2 a
  A.map_comap_subtype (B.comap f) ▸ (fg_comap (f ∘ₗ A.subtype) b).map _

theorem mapRank_single {V U : ModuleCat.{0} Kᵐᵒᵖ} (u : V ⟶ U) : Transport.mapRank (fun _ _ : Unit => u) = xs u.hom.range ⊥ := by
  rw [Transport.mapRank, xs, ← Rk.map_eq (f := (LinearEquiv.funUnique Unit Kᵐᵒᵖ U).toLinearMap) (LinearEquiv.injective _), Submodule.map_bot, ← LinearMap.range_comp]
  congr 2; exact le_antisymm (fun _ ⟨v, e⟩ => ⟨v (), by simpa using e⟩) fun _ ⟨v, e⟩ => ⟨fun _ => v, by simpa using e⟩

end

namespace Rough.Copy

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H} {w : ℝ} (f : Copy w M M')
  {a b c : Deg H}

structure Holds (a : Deg H) (V : Submodule Y.Cᵐᵒᵖ (M.obj a)) (V' : Submodule Y'.Cᵐᵒᵖ (M'.obj a)) : Prop where
  isConvex : IsConvex a.1
  fg : V.FG
  lower {c : Deg H} {u} : IsConvex c.1 → LinearMap.range u ≤ V → (f.lim c a u).range ≤ V'
  upper {c : Deg H} {u} : V ≤ LinearMap.ker u → V' ≤ (f.lim a c u).ker

structure Takes (a b : Deg H) (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b) (u' : M'.obj a →ₗ[Y'.Cᵐᵒᵖ] M'.obj b) : Prop where
  source : IsConvex a.1
  target : IsConvex b.1
  left : f.lim a b u = u' ∘ₗ f.lim a a .id
  right : f.lim a b u = f.lim b b .id ∘ₗ u'

theorem takes_lim (p : IsConvex a.1) (q : IsConvex b.1) (u) : f.Takes a b u (f.lim a b u) := ⟨p, q, f.comp p p .id u, f.comp p q u .id⟩

theorem takes_hom {s} (u : Shifted M s) (p : IsConvex a.1) (q : IsConvex b.1) (e : a + s = b) : f.Takes a b (u.app a b) ((f.hom u).app a b) := by
  cases e; exact f.app u p q ▸ f.takes_lim p q _

theorem corner_comm (p : IsConvex a.1) (q : IsConvex b.1) (x) : (M'.act a b x).hom ∘ₗ f.lim a a .id = f.lim b b .id ∘ₗ (M'.act a b x).hom := by
  have k {a : Deg H} (p : IsConvex a.1) : f.lim a a .id = (f.hom (.central M 0 1)).app a a := by
    have := f.app (.central M 0 1) p (by simpa)
    rw [add_zero] at this; simp [this]
  rw [k p, k q]; exact LinearMap.ext fun v => (Shifted.comm _ (add_zero a) (add_zero b) x v).symm

variable {f} {V U : Submodule Y.Cᵐᵒᵖ (M.obj a)} {V' U' : Submodule Y'.Cᵐᵒᵖ (M'.obj a)}

namespace Takes

variable {u v : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b} {u' v' : M'.obj a →ₗ[Y'.Cᵐᵒᵖ] M'.obj b} (t : f.Takes a b u u')
include t

theorem after (p : IsConvex c.1) (v) : f.lim c b (u ∘ₗ v) = u' ∘ₗ f.lim c a v := by
  rw [f.comp p t.source, t.left, LinearMap.comp_assoc, ← f.comp p t.source]; rfl

theorem before (v) : f.lim a c (v ∘ₗ u) = f.lim b c v ∘ₗ u' := by
  rw [f.comp t.source t.target, t.right, ← LinearMap.comp_assoc, ← f.comp t.target t.target]; rfl

theorem sub (k : f.Takes a b v v') : f.Takes a b (u - v) (u' - v') :=
  ⟨t.source, t.target, by rw [map_sub, t.left, k.left]; rfl, by rw [map_sub, t.right, k.right, LinearMap.comp_sub]⟩

end Takes

theorem pow_apply {κ : Type} [Fintype κ] [DecidableEq κ] {u : κ → κ → M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b} {U : (κ → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj b}
    (h : ∀ v i, U v i = ∑ j, u i j (v j)) (v i) : (f.pow κ).lim a b U v i = ∑ j, f.lim a b (u i j) (v j) := by
  refine (LinearMap.sum_apply ..).trans (Finset.sum_congr rfl fun j _ => congrArg (f.lim a b · (v j)) (LinearMap.ext fun x => (h _ i).trans ?_))
  rw [Finset.sum_eq_single j] <;> simp +contextual

theorem pow_corner {κ : Type} [Fintype κ] [DecidableEq κ] (v i) : (f.pow κ).lim a a .id v i = f.lim a a .id (v i) := by
  rw [pow_apply (u := fun i => Pi.single i .id) (fun v i => ?_)] <;> rw [Finset.sum_eq_single i] <;> simp +contextual

theorem takes_pow {κ : Type} [Fintype κ] [DecidableEq κ] {u : κ → κ → _} {u' : κ → κ → _} {U : (κ → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj b}
    {U' : (κ → M'.obj a) →ₗ[Y'.Cᵐᵒᵖ] κ → M'.obj b} (p : IsConvex a.1) (q : IsConvex b.1) (t : ∀ i j, f.Takes a b (u i j) (u' i j))
    (h : ∀ v i, U v i = ∑ j, u i j (v j)) (k : ∀ v i, U' v i = ∑ j, u' i j (v j)) : (f.pow κ).Takes a b U U' := by
  refine ⟨p, q, ?_, ?_⟩ <;> refine LinearMap.ext fun v => funext fun i => (pow_apply h v i).trans ?_
  · exact ((k _ i).trans (Finset.sum_congr rfl fun j _ => by rw [pow_corner, (t i j).left]; rfl)).symm
  · exact ((pow_corner _ i).trans (by simp only [LinearMap.comp_apply, k, (t _ _).right, map_sum])).symm

theorem Takes.pow {u u'} (t : f.Takes a b u u') (κ : Type) [Fintype κ] [DecidableEq κ] : (f.pow κ).Takes a b (u.compLeft κ) (u'.compLeft κ) := by
  refine takes_pow (u := (Pi.single · u)) (u' := (Pi.single · u')) t.source t.target (fun i j => ?_) (fun v i => ?_) fun v i => ?_
  · by_cases h : j = i
    exacts [by simpa [h] using t, by simpa [h] using t.sub t]
  all_goals rw [Finset.sum_eq_single i] <;> simp +contextual

namespace Holds

theorem top [IsLat Y.C (M.obj a)] (p : IsConvex a.1) : f.Holds a ⊤ ⊤ := ⟨p, Module.Finite.fg_top, fun _ _ => le_top, fun h => by simp [LinearMap.ker_eq_top.1 (top_unique h)]⟩

theorem bot (p : IsConvex a.1) : f.Holds a ⊥ ⊥ := ⟨p, Submodule.fg_bot, fun _ h => by simp [LinearMap.range_eq_bot.1 (bot_unique h)], fun _ => bot_le⟩

variable [∀ a, IsLat Y.C (M.obj a)]

theorem map {u u'} (h : f.Holds a V V') (t : f.Takes a b u u') : f.Holds b (V.map u) (V'.map u') where
  isConvex := t.target
  fg := h.fg.map _
  lower p l := by
    obtain ⟨v, l, rfl⟩ := exists_lift_map l
    rw [t.after p, LinearMap.range_comp]; exact Submodule.map_mono (h.lower p ‹_›)
  upper {_ v} l := Submodule.map_le_iff_le_comap.2 ((h.upper (u := v ∘ₗ u) fun x m => l ⟨x, m, rfl⟩).trans_eq (by rw [t.before]; rfl))

theorem comap {u u'} (h : f.Holds a V V') (t : f.Takes b a u u') : f.Holds b (V.comap u) (V'.comap u') where
  isConvex := t.source
  fg := fg_comap _ h.fg
  lower {_ v} p l := by
    rw [← Submodule.map_le_iff_le_comap, ← LinearMap.range_comp] at l ⊢; exact t.after p v ▸ h.lower p l
  upper l := by
    obtain ⟨v, l, rfl⟩ := exists_descend l
    rw [t.before]; exact Submodule.comap_mono (h.upper ‹_›)

theorem sup (h : f.Holds a V V') (k : f.Holds a U U') : f.Holds a (V ⊔ U) (V' ⊔ U') where
  isConvex := h.isConvex
  fg := h.fg.sup k.fg
  lower {_ u} p l := by
    obtain ⟨v, m, rfl⟩ := exists_lift_map (u := u) (f := .coprod .id .id) (A := V.prod U) (by simpa)
    rw [show LinearMap.coprod .id .id ∘ₗ v = .fst .. ∘ₗ v + .snd .. ∘ₗ v from rfl, map_add]
    exact (LinearMap.range_add_le ..).trans (sup_le_sup (h.lower p fun _ ⟨x, e⟩ => e ▸ (m ⟨x, rfl⟩).1) (k.lower p fun _ ⟨x, e⟩ => e ▸ (m ⟨x, rfl⟩).2))
  upper l := sup_le (h.upper (le_sup_left.trans l)) (k.upper (le_sup_right.trans l))

theorem inf (h : f.Holds a V V') (k : f.Holds a U U') : f.Holds a (V ⊓ U) (V' ⊓ U') where
  isConvex := h.isConvex
  fg := fg_inf_comap .id h.fg k.fg
  lower p l := le_inf (h.lower p (l.trans inf_le_left)) (k.lower p (l.trans inf_le_right))
  upper {_ u} l x m := by
    obtain ⟨v, z, rfl⟩ := exists_descend (u := u) (f := LinearMap.id.prod .id) (A := V.prod U) (by exact l)
    rw [show v ∘ₗ .prod .id .id = v ∘ₗ .inl .. + v ∘ₗ .inr .. by ext; simp [← map_add], map_add]
    exact (congrArg₂ (· + ·) (h.upper (u := v ∘ₗ .inl ..) (fun _ y => z ⟨y, U.zero_mem⟩) m.1) (k.upper (u := v ∘ₗ .inr ..) (fun _ y => z ⟨V.zero_mem, y⟩) m.2)).trans (add_zero 0)

theorem solve {α β : Type} [Fintype α] [Fintype β] {s : System α β M} {u' : ∀ j i, Shifted M' (s.b j - s.a i)} {N : α → GradedSubmodules M} {A : β → GradedSubmodules M}
    {N' : α → GradedSubmodules M'} {A' : β → GradedSubmodules M'} {i₀} (z : s.a i₀ = 0) (h : ∀ i, f.Holds (a + s.a i) ((N i).1 _) ((N' i).1 _)) (k : ∀ j, f.Holds (a + s.b j) ((A j).1 _) ((A' j).1 _))
    (t : ∀ j i, f.Takes (a + s.a i) (a + s.b j) ((s.u j i).app _ _) ((u' j i).app _ _)) :
    f.Holds a ((s.solve N A i₀).1 a) ((System.solve ⟨s.a, s.b, u'⟩ N' A' i₀).1 a) := by
  classical
  have one {b} (e : b = a) (p : IsConvex b.1) : f.Takes b a (M.act b a 1).hom (M'.act b a 1).hom := by cases e; exact ⟨p, p, by simp, by simp⟩
  simp only [System.solve, Submodule.map_comp]
  let S : (∀ i, M.obj (a + s.a i)) →ₗ[Y.Cᵐᵒᵖ] ∀ j, M.obj (a + s.b j) := .pi fun j => ∑ i, (s.u j i).app _ _ ∘ₗ .proj (φ := fun i => M.obj (a + s.a i)) i
  have fg : (s.solutions N A a).FG := by
    convert fg_inf_comap S (Submodule.fg_pi (h · |>.fg)) (Submodule.fg_pi (k · |>.fg)); ext; simp [System.solutions, System.Solves, S]
  refine map ⟨(h i₀).isConvex, fg.map _, fun {c u} p l => ?_, fun {c u} l => ?_⟩ (one (by simp [z]) (h i₀).isConvex)
  · obtain ⟨v, m, rfl⟩ := exists_lift_map l
    rintro _ ⟨x, rfl⟩
    refine ⟨fun i => f.lim c _ (.proj i ∘ₗ v) x, ⟨fun i => (h i).lower p (fun _ ⟨y, e⟩ => e ▸ (m ⟨y, rfl⟩).1 i) ⟨x, rfl⟩, fun j => ?_⟩, rfl⟩
    refine (k j).lower (u := ∑ i, (s.u j i).app _ _ ∘ₗ .proj i ∘ₗ v) p (fun _ ⟨y, e⟩ => by simpa [← e] using (m ⟨y, rfl⟩).2 j) ⟨x, ?_⟩
    simp [(t j _).after p]
  · obtain ⟨v, m, e⟩ := exists_descend (u := u ∘ₗ .proj (φ := fun i => M.obj (a + s.a i)) i₀) (f := .prod .id S)
      (A := .prod (.pi .univ fun i => (N i).1 _) (.pi .univ fun j => (A j).1 _)) fun x m => l ⟨x, ⟨fun i => m.1 i trivial, fun j => by simpa [S] using m.2 j trivial⟩, rfl⟩
    rintro _ ⟨x, y, rfl⟩
    let p i := v ∘ₗ .inl .. ∘ₗ .single _ (fun i => M.obj (a + s.a i)) i
    let q j := v ∘ₗ .inr .. ∘ₗ .single _ (fun j => M.obj (a + s.b j)) j
    have key i : (u ∘ₗ .proj (φ := fun i => M.obj (a + s.a i)) i₀) ∘ₗ .single _ _ i = p i + ∑ j, q j ∘ₗ (s.u j i).app _ _ := LinearMap.ext fun y => by
      simp only [← e, p, q, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum, ← map_add]
      congr 1; ext j
      · simp [Prod.fst_sum]
      · simpa [S, Prod.snd_sum] using Finset.sum_eq_single (s := .univ) (f := fun l => (s.u j l).app _ (a + s.b j) (Pi.single (M := fun i => M.obj (a + s.a i)) i y l)) i
          (by simp +contextual) (by simp)
    have p0 i : f.lim _ c (p i) (x i) = 0 := (h i).upper (u := p i) (fun v y => m (x := (Pi.single i v, 0)) ⟨Submodule.le_comap_single_pi (fun i => (N i).1 (a + s.a i)) y, Submodule.zero_mem _⟩) (y.1 i)
    have q0 j : f.lim _ c (q j) _ = 0 := (k j).upper (u := q j) (fun v y => m (x := (0, Pi.single j v)) ⟨Submodule.zero_mem _, Submodule.le_comap_single_pi (fun j => (A j).1 (a + s.b j)) y⟩) (y.2 j)
    have all : ∑ i, f.lim _ c ((u ∘ₗ .proj (φ := fun i => M.obj (a + s.a i)) i₀) ∘ₗ .single _ (fun i => M.obj (a + s.a i)) i) (x i) = 0 := by
      simp only [key, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, p0, zero_add, (t _ _).before, LinearMap.comp_apply]
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => (map_sum ..).symm.trans (q0 j)
    rwa [Finset.sum_eq_single i₀ (fun i _ n => by simp [LinearMap.comp_assoc, LinearMap.proj_comp_single_ne _ _ _ _ n.symm]) (by simp), LinearMap.comp_assoc,
      LinearMap.proj_comp_single_same] at all

theorem exists_proj (h : f.Holds a V V') : ∃ p, LinearMap.range p = V ∧ (f.lim a a p).range = V'.map (f.lim a a .id) := by
  obtain ⟨p, k⟩ := exists_projection h.fg
  refine ⟨p, k.range, le_antisymm (fun _ ⟨x, e⟩ => ⟨_, h.lower h.isConvex k.range.le ⟨x, rfl⟩, e ▸ congr($((f.takes_lim h.1 h.1 p).right.symm) x)⟩) ?_⟩
  rintro _ ⟨x, m, rfl⟩
  exact ⟨x, sub_eq_zero.1 (congr($(map_sub (f.lim a a) p .id) x).symm.trans (h.upper (u := p - LinearMap.id) (fun y m => by simp [k.map_id y m]) m))⟩

theorem of_proj (c : IsConvex a.1) {p} (k : LinearMap.IsProj V p) (l : (f.lim a a p).range ≤ V') (u : ∀ x ∈ V', f.lim a a p x = f.lim a a .id x) : f.Holds a V V' where
  isConvex := c
  fg := k.range ▸ Submodule.fg_range p
  lower {_ v} q h := by rw [show v = p ∘ₗ v from LinearMap.ext fun x => (k.map_id _ (h ⟨x, rfl⟩)).symm, f.comp q c]; exact (LinearMap.range_comp_le_range ..).trans l
  upper {_ v} h x m := by
    have := congr($(f.comp c c p v) x)
    rw [show v ∘ₗ p = 0 from LinearMap.ext fun x => h (k.map_mem x), map_zero, LinearMap.comp_apply, u x m] at this
    exact congr($(f.comp c c .id v) x).trans this.symm

theorem corner_le (h : f.Holds a V V') : V'.map (f.lim a a .id) ≤ V' :=
  let ⟨_, e, k⟩ := h.exists_proj; k ▸ h.lower h.isConvex e.le

theorem space_eq (h : f.Holds a V V') : f.space a V = V'.map (f.lim a a .id) :=
  let ⟨p, e, k⟩ := h.exists_proj
  le_antisymm (iSup₂_le fun _ l => (h.map (f.takes_lim h.1 h.1 .id)).lower h.1 (by simpa)) (le_iSup₂_of_le p e.le k.ge)

theorem excess_map_lim_bot_eq_mul (h : f.Holds a V V') : xs (V'.map (f.lim a a .id)) ⊥ = w * xs V ⊥ := by
  obtain ⟨p, rfl, k⟩ := h.exists_proj
  have := f.rank (fun _ _ : Unit => ModuleCat.ofHom p) (fun _ => h.1) fun _ => h.1
  rw [mapRank_single, mapRank_single] at this; exact k ▸ this

end Holds

end Rough.Copy

end FormsAsCovers.Summit.Products
