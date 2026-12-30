import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.UniformSector
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Degrees Finset
open BigLength (finite)

namespace Degrees.Mod

variable {B J R : Type} [Ring B] [Algebra ℚ B] [Ring R] {A : Degrees B J} (T : Set J) {M N : A.Mod (ModuleCat.{0} R)} {a b : J} {s : B}

variable (M) in
def span (b : J) : Submodule R (M.obj b) := ⨆ (a ∈ T) (s ∈ A.hom a b), LinearMap.range (M.act a b s).hom

variable {T}

theorem span_le {X} : M.span T b ≤ X ↔ ∀ a ∈ T, ∀ s ∈ A.hom a b, ∀ y, M.act a b s y ∈ X := by simp [span, LinearMap.range_le_iff_comap, Submodule.eq_top_iff']

theorem mem_span (h : a ∈ T) (m : s ∈ A.hom a b) (y) : M.act a b s y ∈ M.span T b := span_le.1 le_rfl a h s m y

theorem act_mem_span (m : s ∈ A.hom a b) : M.span T a ≤ (M.span T b).comap (M.act a b s).hom :=
  span_le.2 fun _ h _ k y => by simpa [M.act_mul m k] using mem_span h (A.mul_mem m k) y

theorem map_span_le (u : M ⟶ N) : M.span T a ≤ (N.span T a).comap (u.app a).hom :=
  span_le.2 fun _ h _ k y => Submodule.mem_comap.2 (Set.mem_of_eq_of_mem congr($(u.comm k) y) (mem_span h k _))

attribute [irreducible] span

end Degrees.Mod

namespace Levels

variable {J R : Type} [Ring R] [BigLength R] {r : ℕ} {A : Levels J r} (T : Set J) (M : A.Mod (ModuleCat.{0} R))

theorem hom_shift (k : ℕ) {a b : J × ℕ} {s} (m : s ∈ A.hom a b) : s ∈ A.hom (a.1, k + a.2) (b.1, k + b.2) := by
  obtain rfl | ⟨_, _, h⟩ := hom_cases m; exacts [zero_mem _, mem_hom h]

abbrev part (a : J × ℕ) := M.span (T ×ˢ {r}) (a.1, r + 1 + a.2)

variable {T M}

omit [BigLength R] in
theorem part_le {γ a X} (h : ∀ i, part T M (γ, a) ≤ Submodule.comap (net M γ (r + 1 + a) i).hom X) : part T M (γ, a + 1) ≤ X := Mod.span_le.2 <| by
  rintro ⟨α, _⟩ ⟨m, e⟩ s k y
  obtain rfl : r = _ := e.symm
  obtain ⟨t, n, rfl⟩ := A.generates a.succ_pos s ((A.hom_eq (by omega)).le k)
  have n i : t i ∈ A.hom (α, r) (γ, r + 1 + a) := mem_hom (n i)
  have x i : A.x i ∈ A.hom (γ, r + 1 + a) (γ, r + 1 + (a + 1)) := mem_hom (A.x_mem γ i)
  have z i := Mod.mem_span (T := T ×ˢ {r}) (M := M) (a := (α, r)) ⟨m, rfl⟩ (n i) y
  rw [M.act_sum _ fun i => A.degrees.mul_mem (x i) (n i)]
  show ModuleCat.Hom.hom _ y ∈ X
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact sum_mem fun i _ => by rw [M.act_mul (x i) (n i)]; exact h i (z i)

abbrev generate (f : ∀ a, finite R (.of R (part T M a))) : A.Mod (finite R).FullSubcategory :=
  .ofPartial (C := (finite R).FullSubcategory) (fun a => ⟨_, f a⟩)
    (fun _ _ s m => ObjectProperty.homMk (ModuleCat.ofHom ((M.act _ _ s).hom.restrict (Mod.act_mem_span (hom_shift _ m)))))
    (fun _ => by ext y; exact congr($(M.act_one _) y.1)) (fun h k => by ext y; exact congr($(M.act_add (hom_shift _ h) (hom_shift _ k)) y.1))
    fun h k => by ext y; exact congr($(M.act_mul (hom_shift _ h) (hom_shift _ k)) y.1)

variable (f : ∀ a, finite R (.of R (part T M a)))

theorem generate_act {a b s} (m : s ∈ A.hom a b) (y) : (((generate f).act a b s).hom y).1 = M.act _ _ s y.1 := by simp only [m]; rfl

theorem generated : Generated (generate f) := fun γ a _ u h => by
  have := part_le (T := T) (M := M) (γ := γ) (a := a) (X := (LinearMap.ker u.hom.hom).map (Submodule.subtype _)) fun i y m =>
    ⟨_, congr(($(h i)).hom ⟨y, m⟩), generate_act f (mem_hom (A.x_mem γ i)) ⟨y, m⟩⟩
  ext y
  obtain ⟨z, k, e⟩ := this y.2
  exact Subtype.ext e ▸ k

def generateMap {N} (g : ∀ a, finite R (.of R (part T N a))) (u : M ⟶ N) : generate f ⟶ generate g where
  app _ := ObjectProperty.homMk (ModuleCat.ofHom ((u.app _).hom.restrict (Mod.map_span_le u)))
  comm m := by simp only [m]; ext y; exact congr($(u.comm (hom_shift _ m)) y.1)

end Levels

namespace poly

variable {C : Type*} [Category* C] [Abelian C] [SemiLength C] {r w : ℕ} {G P : (poly r).Mod C}

structure Dense (i : G ⟶ (shift (r + 1)).obj P) : Prop where
  mono (a : ℕ) : Mono (i.app a)
  first (k : Fin r) : ∃ f, f ≫ i.app 0 = net P r k

theorem rank_le_net [NeZero r] {a X} (f : P.obj (a + 1) ⟶ X) (l : r ≤ a) (k : a < w) : rank f ≤ ∑ i, rank (net P a i ≫ f) + defect w P := by
  have := NeZero.pos r
  have key {b c d} (f : P.obj d ⟶ X) (p : b + (r - 1) = c) (q : b + r = d) (l : b < w) : rank f ≤ ∑ i, rank (P.act c d (.X i) ≫ f) + defect w P := by
    subst p q
    grw [defect, ← single_le_sum (fun a _ => P.homology_nonneg (isChain r a)) (mem_range.2 l)]
    exact P.rank_le_sum' (isChain r b) f
  exact key (b := a + 1 - r) f (by omega) (by omega) (by omega)

theorem Dense.isoError_le [NeZero r] {i : G ⟶ _} (h : Dense (P := P) i) {a} (l : r + a < w) : isoError (i.app a) ≤ (r + 1) ^ w * defect w P := by
  have := h.mono a; have pos := defect_nonneg w P
  suffices len (cokernel (i.app a)) ≤ (r + 1) ^ a * defect w P by
    grw [isoError, len_kernel, rank_of_mono, sub_self, zero_add, this]; gcongr; exacts [by simp, by omega]
  clear this; rw [← rank_of_epi (cokernel.π _)]
  induction a with
  | zero =>
    refine (rank_le_net (P := P) (a := r) (cokernel.π (i.app 0)) le_rfl l).trans ?_
    rw [sum_eq_zero fun k _ => (h.first k).elim fun f e => e ▸ (congrArg rank (by simp : (f ≫ i.app 0) ≫ cokernel.π (i.app 0) = 0)).trans rank_zero]; simp
  | succ a ih =>
    refine (rank_le_net (w := w) (P := P) (a := r + 1 + a) (cokernel.π (i.app (a + 1))) (by omega) (by omega)).trans ?_
    grw [sum_le_sum (g := fun _ => (r + 1) ^ a * defect w P) fun k _ => le_trans ?_ (ih (by omega))]
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
      nlinarith [one_le_pow₀ (n := a) (by simp : (1 : ℝ) ≤ r + 1)]
    exact (congrArg rank (cokernel.π_desc (i.app a) (net ((shift (r + 1)).obj P) a k ≫ cokernel.π (i.app (a + 1)))
      (by rw [← i.comm_assoc (mem_X a k), cokernel.condition, comp_zero]))).ge.trans (rank_comp_le_left ..)

end poly

namespace Levels

variable {J R : Type} [Ring R] [BigLength R] {r : ℕ} {A : Levels J r} {T : Set J} {M : A.Mod (ModuleCat.{0} R)} (f : ∀ a, finite R (.of R (part T M a)))
  {γ : J} {P : (poly r).Mod (finite R).FullSubcategory} (e : A.ray M γ ⟶ P.map (finite R).ι)

def include' (γ a) : ((generate f).obj (γ, a)).obj ⟶ M.obj (γ, r + 1 + a) := ModuleCat.ofHom (Submodule.subtype _)

theorem act_include {α β a b s} (m : s ∈ A.hom (α, a) (β, b)) : ((generate f).act _ _ s).hom ≫ include' f β b = include' f α a ≫ M.act _ _ s :=
  ModuleCat.hom_ext (LinearMap.ext (generate_act f m))

private theorem square {C : Type*} [Category* C] [Preadditive C] {F : ObjectProperty C} {G : A.Mod F.FullSubcategory} {M : A.Mod C} {P : (poly r).Mod F.FullSubcategory}
    (e : A.ray M γ ⟶ P.map F.ι) (i : ∀ a, (G.obj (γ, a)).obj ⟶ M.obj (γ, r + 1 + a)) {a b p} (m : p ∈ (poly r).hom a b)
    (h : (G.act _ _ (A.eval p)).hom ≫ i b = i a ≫ M.act _ _ (A.eval p)) : (A.ray G γ).act a b p ≫ ObjectProperty.homMk (i b ≫ e.app _) =
      ObjectProperty.homMk (i a ≫ e.app _) ≫ P.act _ (r + 1 + b) p :=
  ObjectProperty.hom_ext _ (((reassoc_of% h) _).trans ((_ ≫= e.comm ((Forms.hom_cases m).elim (· ▸ zero_mem _) fun ⟨_, _, k⟩ =>
    Forms.mem_hom k (by omega))).trans (Category.assoc ..).symm))

def toRay : A.ray (generate f) γ ⟶ (poly.shift (r + 1)).obj P := ⟨_, fun m => square e (include' f γ) m (act_include f (A.eval_hom γ m))⟩

theorem exists_include {s} (m : γ ∈ T) (k : s ∈ A.hom (γ, r) (γ, r + 1 + 0)) : ∃ u, u ≫ include' f γ 0 = M.act (γ, r) _ s :=
  have z := Mod.mem_span (T := T ×ˢ {r}) (M := M) (a := (γ, r)) ⟨m, rfl⟩ k
  have key {U V : ModuleCat.{0} R} (u : U ⟶ V) (X : Submodule R V) (h : ∀ y, u y ∈ X) : ∃ v, v ≫ ModuleCat.ofHom X.subtype = u :=
    ⟨ModuleCat.ofHom (u.hom.codRestrict X h), rfl⟩
  key _ _ z

private theorem triangle {C : Type*} [Category* C] [Preadditive C] {F : ObjectProperty C} {X : ℕ → F.FullSubcategory} {M : A.Mod C}
    {P : (poly r).Mod F.FullSubcategory} (e : A.ray M γ ⟶ P.map F.ι) (i : ∀ a, (X a).obj ⟶ M.obj (γ, r + 1 + a)) {k} (u)
    (h : u ≫ i 0 = M.act (γ, r) _ (A.eval (.X k))) (_ : IsIso (e.app r)) :
    ∃ v : _ ⟶ X 0, v ≫ ObjectProperty.homMk (i 0 ≫ e.app _) = P.act r (r + 1) (.X k) :=
  ⟨ObjectProperty.homMk (inv (e.app r) ≫ u), ObjectProperty.hom_ext _
    ((Category.assoc ..).trans ((IsIso.inv_comp_eq (e.app r)).2 (((reassoc_of% h) _).trans (e.comm (poly.mem_X r k)))))⟩

theorem dense_toRay (m : γ ∈ T) (h : ∀ a, Function.Bijective (e.app a)) : poly.Dense (toRay f e) := by
  refine ⟨fun a => (finite R).ι.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 ((h _).1.comp Subtype.val_injective)), fun k => ?_⟩
  have := (ConcreteCategory.isIso_iff_bijective _).2 (h r)
  obtain ⟨u, w⟩ := exists_include f m (A.eval_hom γ (poly.mem_X r k))
  exact triangle e (include' f γ) u w this

end Levels

theorem finite_sub {R : Type} [Ring R] [BigLength R] {V : ModuleCat.{0} R} {A : Submodule R V} (h : finite R V) : finite R (.of R A) :=
  have := (ModuleCat.mono_iff_injective (ModuleCat.ofHom A.subtype)).2 A.injective_subtype; (finite R).prop_of_mono (ModuleCat.ofHom A.subtype) h

section
variable {C : LenCat ℚ} (E : Enlargement C)

@[reducible] def toFinite : C ⥤ (finite E.R).FullSubcategory where
  obj X := ⟨E.F.obj X, (E.elen_obj X).trans_lt ENNReal.ofReal_lt_top⟩
  map f := ObjectProperty.homMk (E.F.map f)

instance : (toFinite E).Additive := ⟨ObjectProperty.hom_ext _ E.F.map_add⟩
instance : Scales (toFinite E) 1 := ⟨fun X => by simp [BigLength.len_eq, E.elen_obj]⟩

instance : PreservesFiniteLimits (toFinite E) :=
  have : PreservesFiniteLimits (toFinite E ⋙ (finite E.R).ι) := E.leftExact; preservesFiniteLimits_of_reflects_of_preserves _ (finite E.R).ι

instance : PreservesFiniteColimits (toFinite E) :=
  have : PreservesFiniteColimits (toFinite E ⋙ (finite E.R).ι) := E.rightExact; preservesFiniteColimits_of_reflects_of_preserves _ (finite E.R).ι

end

open poly

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
structure Sector.Line.Tight {C : Type*} [Category* C] [Abelian C] [SemiLength C] {r : ℕ} {S : Sector D r} {M : ℝ} (L : S.Line C M) (w : ℕ) (K : ℝ)
    (c : ℕ → ℂ) : Prop where
  near (P : (poly r).Mod C) : ∃ (X : D) (φ : _ ⟶ X), L.Near ((poly.shift r).obj ((poly.shift (r + 1)).obj P)) (charge w c P) (K * defect w P) φ
  round {J : Type} {A : Levels J r} {G : A.Mod C} (R : L.Round r G) {γ : J} {P : (poly r).Mod C} {i : A.ray G γ ⟶ (poly.shift (r + 1)).obj P} :
    Levels.Generated G → poly.Dense i → L.Close (Levels.net G γ) r (R.E.obj γ) (charge w c P) (K * defect w P)

open scoped ModuleCat.Algebra in
theorem exists_tight (r : ℕ) [NeZero r] : ∃ (w : ℕ) (K M : ℝ) (c : ℕ → ℂ), 2 * r + 6 < w ∧ 0 ≤ K ∧ (∑ j ∈ range w, c j).re = 1 ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ (S : Sector ((Axes.lines r).Mod R) (r + 1)) (L : S.Line (finite R).FullSubcategory M),
      L.Tight w K c := by
  obtain ⟨w, K, M, c, _, one, line⟩ := OnLines.exists_line.{1, 0} r
  obtain ⟨W, hw⟩ : ∃ W, W = w + 2 * r + 7 := ⟨_, rfl⟩
  obtain ⟨c', hc⟩ : ∃ c' : ℕ → ℂ, ∀ f : ℕ → ℂ, ∑ j ∈ range W, c' j * f j = ∑ j ∈ range w, c j * f (r + 1 + 1 + j) := by
    refine ⟨fun j => ∑ k ∈ range w, if r + 1 + 1 + k = j then c k else 0, fun f => ?_⟩
    simp only [sum_mul, sum_comm (s := range W)]
    exact sum_congr rfl fun _ m => by simp at m ⊢; omega
  obtain ⟨E, _, he⟩ : ∃ E ≥ (0 : ℝ), ((r + 1 : ℕ) + 1) ^ W = E := ⟨_, by positivity, rfl⟩
  refine ⟨W, 10 ^ 19 * K * (1 + w * 2 ^ (r + 1) * E) + (∑ j ∈ range w, ‖c j‖) * E, M, c', by omega, by positivity,
    by rwa [show ∑ j ∈ _, c' j = _ by simpa using hc 1], fun R _ _ _ => ?_⟩
  obtain ⟨S, L, h⟩ := line (finite R).ι fun X => (ENNReal.ofReal_toReal X.2.ne).symm
  have le (P : (poly (r + 1)).Mod (finite R).FullSubcategory) : defect w ((poly.shift (r + 1 + 1)).obj P) ≤ defect W P := by
    linarith [defect_add (r + 1 + 1) w P, defect_nonneg (r + 1 + 1) P, defect_mono P (show r + 1 + 1 + w ≤ W by omega)]
  have sum : 0 ≤ (∑ j ∈ range w, ‖c j‖) * E := by positivity
  refine ⟨S, L, fun P => ?_, fun {J A G} X γ P i g d => ?_⟩ <;> have := defect_nonneg W P
  · obtain ⟨X, φ, n⟩ := (h ((poly.shift (r + 1 + 1)).obj P)).2
    refine (fun l => ⟨X, φ, n.1, n.2, n.3, n.4.trans l, le_trans (by rw [charge, hc]; exact n.5) l⟩) ?_
    grw [le, ← sum, ← show 0 ≤ w * 2 ^ (r + 1) * E by positivity]; gcongr; linarith
  have err a (l : a < w + (r + 1)) : isoError (i.app a) ≤ E * defect W P := he ▸ d.isoError_le (by omega)
  have small : defect w (A.ray G γ) ≤ defect W P + w * (2 ^ (r + 1) * (E * defect W P)) := by
    rw [← sub_le_iff_le_add']; nth_grw 1 [← le P]; rw [defect, defect, ← sum_sub_distrib]
    refine (sum_le_sum fun a m => (le_abs_self _).trans ((Mod.abs_homology_sub_le (isChain _ a) i).trans (sum_le_sum fun I _ => err _ ?_))).trans (by simp)
    have := I.card_le_univ; simp at this m; omega
  obtain ⟨miss, _, _, n⟩ := h (A.ray G γ)
  obtain ⟨_, _, t, b⟩ := X.fibre γ
  obtain ⟨ψ, next, -⟩ := X.isMap γ
  have eq : poly.net ((poly.shift (r + 1)).obj (A.ray G γ)) = fun a => Levels.net G γ (r + 1 + a) := funext₂ fun _ i => congrArg _ (A.eval_X i)
  obtain ⟨p, q, T, φ, quot, long, l⟩ :=
    n.tight (fun _ => by rw [eq]; exact g _ _) miss t b (X.within.1 γ) (ψ := ψ) (by rwa [eq]) fun z l => X.high z (by rwa [eq] at l)
  constructor
  · grw [norm_sub_le_norm_sub_add_norm_sub _ (charge w c (A.ray G γ)), p, small, charge, charge, hc, ← sum_sub_distrib, norm_sum_le,
      sum_le_sum (g := fun j => ‖c j‖ * (E * defect W P)) fun j m => ?_, ← sum_mul]
    · linarith
    rw [← mul_sub, norm_mul]; gcongr
    exact_mod_cast (abs_len_sub_le (i.app j)).trans (err j (by simp at m; omega))
  · grw [q, small, ← sum]; linarith
  · exact ⟨T, φ, quot, by rwa [eq] at long, by grw [l, small, ← sum]; linarith⟩

end SteinbergForms.Lifting
