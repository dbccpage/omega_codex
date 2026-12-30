import Gln.GaussianModel.SteinbergForms.Lifting.Sections.RationalWeights
import Gln.GaussianModel.SteinbergForms.Lifting.Sections.GluingFunctionals
import Gln.GaussianModel.SteinbergForms.Lifting.Sections.GeneratedSubmodules

noncomputable section

namespace SteinbergForms.Lifting.Spread
open CategoryTheory Limits RamanujanBound Degrees Finset Scheme
open BigLength (finite)

variable {n q W H : ℕ} [NeZero n] {Y : Scheme n} (large : W + n < H) {C : LenCat ℚ} (E : Enlargement C) {N P : Y.nets.Mod C}

def cut (γ : Y.Cut q) : (levels Y large).Sides where
  ϖ := ⟨γ.ϖ, fun _ => ((grid_generates Y large).sec_zero ..).ge (Forms.mem_hom (A := Y.forms) γ.ϖ_mem), γ.ϖ_comm⟩
  I p α β := {s | ∃ d, α.1 + d = β ∧ s ∈ γ.ideal p 1 d}
  mem := fun ⟨_, e, m⟩ => ((grid_generates Y large).sec_zero ..).ge (Forms.mem_hom ((γ.isIdeal _ 1).le _ m) e)
  cover := by
    rintro α β β' δ a g b ⟨u, eu, p⟩ m ⟨w, ew, q⟩
    obtain rfl | ⟨v, ev, k⟩ := Forms.hom_cases m; · exact ⟨0, by simp⟩
    obtain ⟨f, m, e⟩ := γ.cover q ((γ.isIdeal _ 1).mul_left k p)
    refine ⟨f, Forms.mem_hom (A := Y.forms) m ?_, e.trans (γ.ϖ_comm f)⟩
    dsimp only [Grid.level] at ev ⊢; rw [← ew, add_right_comm β'.1, ← ev, ← eu]; abel

theorem level_hom {a b s} (m : s ∈ (levels Y large).hom a b) : s ∈ Y.forms.hom ((grid Y).level H a.1 a.2) ((grid Y).level H b.1 b.2) := by
  obtain rfl | ⟨d, e, k⟩ := Levels.hom_cases m
  exacts [zero_mem _, e ▸ (grid Y).level_mem H k]

variable (Y) in
def coinduce : Y.nets.Mod C ⥤ Y.forms.Mod (ModuleCat.{0} E.R) where
  obj N := coind (N.map E.F)
  map u := coindMap ((Mod.mapFunctor _ E.F).map u)
  map_id N := (congrArg coindMap ((Mod.mapFunctor _ E.F).map_id N)).trans rfl
  map_comp u v := (congrArg coindMap ((Mod.mapFunctor _ E.F).map_comp u v)).trans rfl

instance : (coinduce Y E).Additive := ⟨(congrArg coindMap (Mod.mapFunctor _ E.F).map_add).trans rfl⟩

variable (Y) in
@[reducible] def spread : Y.nets.Mod C ⥤ (levels Y large).Mod (ModuleCat.{0} E.R) where
  obj N := (grid_generates Y large).mod ((coinduce Y E).obj N)
  map u := ⟨fun _ => ((coinduce Y E).map u).app _, fun m => ((coinduce Y E).map u).comm (level_hom large m)⟩

instance : (spread Y large E).Additive where

variable (Y) in
theorem finite_spread (N a) : finite E.R (.of _ (Levels.part (.range colour) ((spread Y large E).obj N) a)) :=
  finite_part large (N := N.map E.F) (fun _ => ((toFinite E).obj _).2) a

variable (Y) in
def generated := Levels.generator (finite_spread Y large E)

instance : (generated Y large E).Additive := Levels.generator_additive _

theorem is_generated (N) : Levels.Generated ((generated Y large E).obj N) := Levels.generated _

variable (H N) in
abbrev ray (a) := Y.nets.grid.ray H (N.map (toFinite E)) a

variable (Y H) in
theorem level_colour (a : Nets.window (Fin 2) W) (l) : (grid Y).level H (colour a) l = weight (Y.nets.grid.level H a.1 l) := (map_add ..).symm

theorem eval_levels : (levels Y large).eval = Y.nets.grid.eval H := MvPolynomial.algHom_ext fun _ => (Levels.eval_X ..).trans (Y.nets.grid.eval_X ..).symm

def rayMap {D : Type*} [Category* D] [Abelian D] {M : Y.forms.Mod D} {N : Y.nets.Mod D} (v : ∀ {w a}, w = weight a → (M.obj w ⟶ N.obj a))
    (h : ∀ {u w a b s} (e : u = weight a) (e' : w = weight b), s ∈ Y.nets.hom a b → M.act u w s ≫ v e' = v e ≫ N.act a b s) (a : Nets.window (Fin 2) W) :
    (levels Y large).ray ((grid_generates Y large).mod M) (colour a) ⟶ Y.nets.grid.ray H N a :=
  ⟨fun l => v (level_colour H Y a l), fun {_ _ p} m => (congrArg (M.act _ _) congr($(eval_levels large) p) =≫ _).trans (h _ _ (Y.nets.grid.eval_hom H a m))⟩

theorem exists_dense (a : Nets.window (Fin 2) W) (N) :
    ∃ i : (levels Y large).ray ((generated Y large E).obj N) (colour a) ⟶ (poly.shift (Grid.count (Fin 2) n H + 1)).obj (ray H E N a),
      poly.Dense (P := ray H E N a) i :=
  Levels.exists_dense (finite_spread Y large E) (N := N) (ray H E N a) (rayMap large (value (N.map E.F)) act_value a) ⟨a, rfl⟩
    fun l => value_bijective (level_colour H Y a l)

theorem post_value {R : Type} [Ring R] {N P : Y.nets.Mod (ModuleCat.{0} R)} (u : N ⟶ P) {w a} (e : w = weight a) :
    value P e ∘ (coindMap u).app w = u.app a ∘ value N e := rfl

theorem mono_generated (u : N ⟶ P) [Mono u] (a l) : Mono (((generated Y large E).map u).app (colour a, l)) :=
  Levels.mono_generator _ u fun l => Function.Injective.of_comp ((congrArg _ (post_value ((Mod.mapFunctor _ E.F).map u) (level_colour H Y a l))).mpr
    (((ModuleCat.mono_iff_injective (E.F.map (u.app _))).1 inferInstance).comp (value_bijective _).1))

theorem epi_generated (u : N ⟶ P) [Epi u] (a) : Epi (((generated Y large E).map u).app a) :=
  Levels.epi_generator _ u (Set.forall_mem_range.2 fun a l =>
    Function.Surjective.of_comp_left ((congrArg _ (post_value ((Mod.mapFunctor _ E.F).map u) (level_colour H Y a l))).mpr
      (((ModuleCat.epi_iff_surjective (E.F.map (u.app _))).1 inferInstance).comp (value_bijective _).2)) (value_bijective _).1) a

theorem act_coind {R : Type} [Ring R] {N : Y.nets.Mod (ModuleCat.{0} R)} {x v w a s t} (e : x = weight a) (p : s ∈ Y.forms.hom v w) (k : t ∈ Y.forms.hom x v)
    (h : ∀ b, ∀ f ∈ Y.forms.hom w (weight b), N.act a b (f * s * t) = 0) : (coind N).act x v t ≫ (coind N).act v w s = 0 := by
  subst e
  have z (u : maps N _) : act N p (act N k u) = 0 := Subtype.ext <| funext fun b => AddMonoidHom.ext fun f =>
    have m := Y.forms.degrees.mul_mem (Y.forms.degrees.mul_mem f.2 p) k
    (u.2 a b _ ((hom_weight a b).le m) ⟨1, Y.forms.degrees.one_mem _⟩ ⟨_, m⟩ (mul_one _).symm).trans (by rw [h b f f.2]; rfl)
  rw [coind_act p, coind_act k]; exact ModuleCat.hom_ext (LinearMap.ext z)

theorem act_coinduce {α β u x : Weight} {a s t} (h : ∀ {a b v w} f t, t ∈ Y.sec v → f ∈ Y.sec w → weight a + v + w + β = weight b + α → N.act a b (f * s * t) = 0)
    (e : x = weight a) (p : s ∈ Y.forms.hom (α + u) (β + u)) (k : t ∈ Y.forms.hom x (α + u)) :
    ((coinduce Y E).obj N).act x _ t ≫ ((coinduce Y E).obj N).act (α + u) (β + u) s = 0 := by
  refine act_coind (N := N.map E.F) e p k fun b f o => (E.F.congr_map ?_).trans (E.F.map_zero ..)
  obtain rfl | ⟨v, ev, y⟩ := Forms.hom_cases k; · simp
  obtain rfl | ⟨w, ew, z⟩ := Forms.hom_cases o; · simp
  exact h f t y z (by rw [← e, ev, ← ew]; abel)

theorem act_generated {α β s} (m : s ∈ (levels Y large).sec α β 0) (l)
    (h : ∀ {a b v w} f t, t ∈ Y.sec v → f ∈ Y.sec w → weight a + v + w + β = weight b + α → N.act a b (f * s * t) = 0) :
    ((generated Y large E).obj N).act (α, l) (β, l) s = 0 :=
  Levels.act_generator (finite_spread Y large E) m <| Set.forall_mem_range.2 fun a b _ k =>
    act_coinduce E h (level_colour H Y a _) ((grid Y).hom_le (fun _ => H * b) (((grid_generates Y large).sec_zero ..).le m)) (level_hom large k)

variable (γ : Y.Cut q)

theorem kills_generated {p α β s} (h : N.Kills (γ.parts.ideal p)) (m : s ∈ (cut large γ).I p α β) (l) : ((generated Y large E).obj N).act (α, l) (β, l) s = 0 :=
  act_generated large E ((cut large γ).mem m) l fun {a b v w} f t x y e => by
    obtain ⟨d, ed, m⟩ := m
    replace e : weight a + (w + d + v) = weight b := add_right_cancel (.trans (by rw [← ed]; abel) e)
    obtain ⟨c, rfl⟩ := exists_add_of_le (show a ≤ b from fun k => Nat.cast_le.1 (le_self_add.trans congr($e k).le))
    rw [map_add, add_right_inj] at e
    exact h a c _ (e ▸ (γ.isIdeal p 1).mul_right ((γ.isIdeal p 1).mul_left y m) x :)

theorem torsion_generated {k} (h : ∀ a, N.act a a (γ.ϖ ^ k) = 0) (α l) : ((generated Y large E).obj N).act (α, l) (α, l) (γ.ϖ ^ (k : ℕ)) = 0 :=
  act_generated large E (s := γ.ϖ ^ k) (((cut large γ).ϖ ^ k).2.1 α) l fun {a b v w} f t x y e => by
    have m := (hom_weight a b).le (Forms.mem_hom (Y.forms.mul_mem y x) (add_right_cancel (.trans (by abel) e)))
    have p : γ.ϖ ^ k ∈ Y.nets.hom a a := k.rec (pow_zero γ.ϖ ▸ Y.nets.degrees.one_mem a) fun k h =>
      pow_succ γ.ϖ k ▸ Y.nets.degrees.mul_mem h (Forms.mem_hom γ.parts.ϖ_mem)
    rw [show f * _ * t = f * t * γ.ϖ ^ k from ((γ.ϖ_comm t).pow_left k).right_comm f, N.act_mul m p, h, zero_comp]

attribute [irreducible] generated

end SteinbergForms.Lifting.Spread
