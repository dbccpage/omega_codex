import Gln.GaussianModel.Ramanujan.Averaging.CubeFaces
import Gln.GaussianModel.Ramanujan.Averaging.SheavesOverRoots
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Action

namespace RamanujanBound.Average

open CategoryTheory Limits Variety Descent GrMod

variable {k K : Type} [Field k] [Field K] {P X : Variety k} {C : Type} [SmallCategory C] [Abelian C] {s : ℕ} {v : Cube s} {F : Frame s (X.Sheaf C)}
  {N : X.Sheaf C} {x : F.Fork v N}

variable (X C) in
noncomputable abbrev elF : X.Sheaf C ⥤ ModuleCat.{0} X.A where
  obj E := .of X.A E.el
  map f := ModuleCat.ofHom f.el.hom

instance : (elF X C).Additive := ⟨ModuleCat.hom_ext (modMap_add ..)⟩

instance : PreservesFiniteLimits (elF X C) :=
  have := (elF X C).preservesHomology_of_map_exact fun S h => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 ((exact_iff_mod (FreydMitchellEmbedding C) S).1 h)
  Functor.preservesFiniteLimits_of_preservesHomology _

def Meets {A B E : X.Sheaf C} (u : A ⟶ E) (v : B ⟶ E) (m : A.el) (n : B.el) : Prop := u.el m = v.el n

theorem meets {A B B' E : X.Sheaf C} {f : A ⟶ B} {g : B ⟶ E} {f' : A ⟶ B'} {g' : B' ⟶ E} (h : f ≫ g = f' ≫ g') (m) : Meets g g' (f.el m) (f'.el m) := by
  simpa [Meets] using congr(modMap (FreydMitchellEmbedding C) $h m)

namespace Frame.Fork.Universal

variable (h : x.Universal)
include h

theorem el_ext_of_corners_edges {m n : N.el} (a : ∀ c, (x.m c).el m = (x.m c).el n) (b : ∀ e, (x.w e).el m = (x.w e).el n) : m = n := by
  have := (h.map (elF X C)).ext (f := ModuleCat.ofHom (.toSpanSingleton X.A _ m)) (g := ModuleCat.ofHom (.toSpanSingleton X.A _ n))
    (fun c => by ext; simpa using a c) fun e => by ext; simpa using b e
  simpa using congr($(this).hom 1)

theorem exists_el_of_corners_edges (m : ∀ c : Corners v, (F.M c).el) (w : ∀ e : Arrows v, (F.W e).el) (a : ∀ e : Arrows v, Meets (F.src e) (F.jet _) (w e) (m e.src))
    (b : ∀ e : Arrows v, Meets (F.tgt e) (F.jet _) (w e) (m e.tgt)) : ∃ n, (∀ c, (x.m c).el n = m c) ∧ ∀ e, (x.w e).el n = w e := by
  obtain ⟨f, p, q⟩ := (h.map (elF X C)).lift ⟨fun c => ModuleCat.ofHom (.toSpanSingleton X.A _ (m c)), fun e => ModuleCat.ofHom (.toSpanSingleton X.A _ (w e)),
    fun e => by ext; simpa [Meets] using a e, fun e => by ext; simpa [Meets] using b e⟩
  exact ⟨f.hom 1, fun c => by simpa using congr($(p c).hom 1), fun e => by simpa using congr($(q e).hom 1)⟩

theorem saturated {T} (M : ∀ c : Corners v, X.SaturatedOn T (F.M c).el) (J : ∀ c : Corners v, X.SaturatedOn T (F.J c).el)
    (W : ∀ e : Arrows v, X.SaturatedOn T (F.W e).el) : X.SaturatedOn T N.el := by
  refine ⟨fun {m} z => ?_, fun t m a q => ?_⟩
  · have {E : X.Sheaf C} (f : N ⟶ E) (S : X.SaturatedOn T E.el) : f.el m = f.el 0 :=
      S.eq fun y i => (z y i).imp fun t e => ⟨e.1, by simp [← map_smul, e.2]⟩
    exact h.el_ext_of_corners_edges (fun c => this _ (M c)) fun e => this _ (W e)
  choose g e using fun {E : X.Sheaf C} (f : N ⟶ E) (S : X.SaturatedOn T E.el) => S.glue t (fun i => f.el (m i)) a fun i j => by rw [← map_smul, q, map_smul]
  obtain ⟨n, p, r⟩ := h.exists_el_of_corners_edges (fun c => g (x.m c) (M c)) (fun c => g (x.w c) (W c))
    (fun c => (J c.src).cancel a fun i => by simpa only [← map_smul, e, Meets] using meets (x.src c) (m i))
    fun c => (J c.tgt).cancel a fun i => by simpa only [← map_smul, e, Meets] using meets (x.tgt c) (m i)
  exact ⟨n, fun i => h.el_ext_of_corners_edges (by simp [p, e]) (by simp [r, e])⟩

theorem rooted [Linear K C] {l} {q : Polynomial K} (M : ∀ c : Corners v, Rooted l q (F.M c)) (J : ∀ c : Corners v, Rooted l q (F.J c))
    (W : ∀ e : Arrows v, Rooted l q (F.W e)) : Rooted l q N :=
  ⟨h.saturated (fun c => (M c).1) (fun c => (J c).1) fun e => (W e).1, fun a b => (h.map (eval X.deg C b)).ext
    (fun c => by simpa [Preadditive.sum_comp, Preadditive.comp_sum] using (x.m c).app a ≫= (M c).kills a b)
    fun e => by simpa [Preadditive.sum_comp, Preadditive.comp_sum] using (x.w e).app a ≫= (W e).kills a b⟩

end Frame.Fork.Universal

variable {𝒜 : P.Alg} {f : Map X P}

def Respects {A B : X.Sheaf C} (α : 𝒜.Action f A) (β : 𝒜.Action f B) (u : A ⟶ B) : Prop := ∀ x m, u.el (α.ρ x m) = β.ρ x (u.el m)

theorem exists_action (r : 𝒜.B → N.el → N.el)
    (inj : ∀ {m n}, (∀ {E} (β : 𝒜.Action f E) (u : N ⟶ E), (∀ y m, u.el (r y m) = β.ρ y (u.el m)) → u.el m = u.el n) → m = n) :
    ∃ α : 𝒜.Action f N, ∀ y m, α.ρ y m = r y m := by
  have lin (y : 𝒜.B) : ∃ l : Module.End X.A N.el, ⇑l = r y := ⟨⟨⟨r y, fun _ _ => inj fun _ _ e => by rw [map_add, e, e, e, map_add, map_add]⟩,
    fun c m => show r y (c • m) = c • r y m from inj fun _ _ e => by rw [map_smul, e, e, map_smul, map_smul]⟩, rfl⟩
  choose l eq using lin
  simp only [← eq] at inj ⊢
  have one : l 1 = 1 := LinearMap.ext fun m => inj fun _ _ e => by rw [e, map_one, Module.End.one_apply, Module.End.one_apply]
  have mul (y z) : l (y * z) = l y * l z := LinearMap.ext fun m => inj fun _ _ e => by rw [Module.End.mul_apply, e, e, e, map_mul, Module.End.mul_apply]
  have add (y z) : l (y + z) = l y + l z := LinearMap.ext fun m => inj fun _ _ e => by
    rw [LinearMap.add_apply, map_add, e, e, e, map_add, LinearMap.add_apply]
  have base (a m) : l (algebraMap P.A _ a) m = f.ring a • m := inj fun β _ e => by rw [e, β.ρ_algebraMap, map_smul]
  have op (y r m) : l y (N.op (FreydMitchellEmbedding C) r m) = N.op (FreydMitchellEmbedding C) r (l y m) := inj fun β _ e => by rw [e, Hom.el, modMap_op, modMap_op, e, β.ρ_op]
  have mem {g a y m} (hy : y ∈ 𝒜.deg g) (hm : m ∈ N.el.deg a) : l y m ∈ N.el.deg (f.deg g + a) := N.el.mem_iff_proj.2 <| inj fun β u e => by
    rw [← Mod.proj_hom, e, Mod.proj_of_mem _ (β.ρ_mem hy (u.el.map_mem hm))]
  exact ⟨⟨.mk' ⟨⟨l, one⟩, mul⟩ add, base, mem, op⟩, fun _ _ => rfl⟩

theorem Respects.of_comp {A B E : X.Sheaf C} {α : 𝒜.Action f A} {β : 𝒜.Action f B} {γ : 𝒜.Action f E} {u v w} (b : Respects β γ v) (h : u ≫ v = w)
    (a : Respects α γ w) (y m) : v.el (Hom.el u (α.ρ y m)) = v.el (β.ρ y (Hom.el u m)) := by simpa [← h, b y] using a y m

theorem Meets.act {A B E : X.Sheaf C} {α : 𝒜.Action f A} {β : 𝒜.Action f B} {γ : 𝒜.Action f E} {u v m n} (h : Meets u v m n) (a : Respects α γ u)
    (b : Respects β γ v) (y) : Meets u v (α.ρ y m) (β.ρ y n) := (a y m).trans ((congrArg _ h).trans (b y n).symm)

variable {M : ∀ c, 𝒜.Action f (F.M c)} {J : ∀ c, 𝒜.Action f (F.J c)} {W : ∀ e, 𝒜.Action f (F.W e)} (jet : ∀ c, Respects (M c) (J c) (F.jet c))
  (src : ∀ e, Respects (W e) (J _) (F.src e)) (tgt : ∀ e, Respects (W e) (J _) (F.tgt e))
include jet src tgt

theorem Frame.Fork.Universal.exists_action (h : x.Universal) : ∃ α, (∀ c, Respects α (M _) (x.m c)) ∧ ∀ e, Respects α (W _) (x.w e) := by
  choose r p q using fun y n => h.exists_el_of_corners_edges (fun c => (M c).ρ y ((x.m c).el n)) (fun e => (W e).ρ y ((x.w e).el n))
    (fun e => (meets (B' := F.M e.src.1) (x.src e) n).act (src e) (jet e.src.1) y) fun e => (meets (B' := F.M e.tgt.1) (x.tgt e) n).act (tgt e) (jet e.tgt.1) y
  obtain ⟨α, e⟩ := Average.exists_action (f := f) r fun H => h.el_ext_of_corners_edges (fun c => H (M c) (x.m c) (p · · c)) fun e => H (W e) (x.w e) (q · · e)
  exact ⟨α, fun c y n => by rw [e, p], fun c y n => by rw [e, q]⟩

theorem Frame.Faces.exists_action {N : Cube s ⥤ X.Sheaf C} (h : F.Faces N) :
    ∃ α : ∀ v, 𝒜.Action f (N.obj v), (∀ u v g, Respects (α u) (α v) (N.map g)) ∧ Respects (α _) (M _) h.top := by
  choose α p q using fun v => (h.universal v).exists_action jet src tgt
  exact ⟨α, fun u v g y m => (h.universal v).el_ext_of_corners_edges (fun c => (p v c).of_comp (h.map_m g c) (p u (c.of_le g.le)) y m)
    fun e => (q v e).of_comp (h.map_w g e) (q u (e.of_le g.le)) y m, p _ _⟩

end RamanujanBound.Average
