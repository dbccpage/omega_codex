import Gln.GaussianModel.Varieties.Jets.Filtration
import Gln.GaussianModel.Varieties.Jets.KernelWidth
import Gln.GaussianModel.Varieties.Jets.ChainKernel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Jets Filter
open CategoryTheory hiding Mod

variable {A : Type} [CommRing A] {X Y Z : Variety A} {S T U : Blocks} [e : Embedded X S] [e' : Embedded Y T] [Embedded Z U] {E F G : X.Mod} {u : S.ι → ℕ}

structure Nice (E : X.Mod) : Prop where
  finite : Module.Finite X.A E := by infer_instance
  good : e.GoodFrom E 0
  flat {g m} {r : A} : g ∈ e.cone → m ∈ E.deg g → r ≠ 0 → r • m = 0 → m = 0

theorem Nice.at (h : Nice E) {g} (m : g ∈ e.cone) : E.Good g := h.good.at (by simpa)

theorem Nice.injOn (h : Nice E) {r : A} (n : r ≠ 0) : X.InjOn .univ (r • 𝟙 E).hom := Mod.injOn_of_deg _ fun x _ g m hm z =>
  have ⟨s, ns, c⟩ := e.exists_cone x g 0
  ⟨s.val, ns, h.flat (by simpa using c) (E.smul_mem s.mem hm) n ((smul_comm ..).trans ((congrArg _ z).trans (smul_zero _)))⟩

theorem Nice.of [Module.Finite X.A E] (g : e.GoodFrom E 0) (h : ∀ r ≠ (0 : A), X.InjOn .univ (r • 𝟙 E).hom) : Nice E where
  good := g
  flat c m n z := (g.at (by simpa)).eq_zero m (mem_torsion_iff_forms.2 fun x => (Mod.injOn_iff _).1 (h _ n) x trivial _ z)

theorem Nice.twist (h : Nice E) {g} (c : g ∈ e.cone) : Nice (E.twist g) :=
  ⟨h.finite, Embedded.goodFrom_twist.2 (h.good.up c), fun m => h.flat (add_mem m c)⟩

theorem Nice.pi (h : Nice E) (ι : Type) [Finite ι] : Nice (Mod.pi fun _ : ι => E) := have := h.finite
  { good v := Mod.good_pi.2 fun _ => h.good v, flat c m n z := funext fun i => h.flat c (Mod.mem_pi.1 m i) n congr($z i) }

variable (E F G) in
structure Seq : Prop where
  left : Nice E
  middle : Nice F
  right : Nice G
  out : ∃ (i : E ⟶ F) (π : F ⟶ G), e.Short i π

structure Gentle (Φ : X.Mod ⥤ Y.Mod) : Prop where
  additive : Φ.Additive := by infer_instance
  nice {M : X.Mod} : Nice M → Nice (Φ.obj M)
  short {E F G : X.Mod} {i : E ⟶ F} {π : F ⟶ G} : Seq E F G → e.Short i π → e'.Short (Φ.map i) (Φ.map π)

theorem gentle_id : Gentle (𝟭 X.Mod) := ⟨inferInstance, id, fun _ => id⟩

theorem Gentle.seq {Φ : X.Mod ⥤ Y.Mod} (h : Gentle Φ) (s : Seq E F G) : Seq (Φ.obj E) (Φ.obj F) (Φ.obj G) :=
  ⟨h.nice s.1, h.nice s.2, h.nice s.3, have ⟨_, _, t⟩ := s.out; ⟨_, _, h.short s t⟩⟩

theorem Gentle.comp {Φ : X.Mod ⥤ Y.Mod} {Ψ : Y.Mod ⥤ Z.Mod} (h : Gentle Φ) (k : Gentle Ψ) : Gentle (Φ ⋙ Ψ) :=
  have := h.additive; have := k.additive
  { nice n := k.nice (h.nice n), short s t := k.short (h.seq s) (h.short s t) }

theorem gentle_twist {g} (c : g ∈ e.cone) : Gentle (Mod.twistFunctor g) := ⟨inferInstance, (·.twist c), fun _ s => s.twist c⟩

theorem gentle_push [IsNoetherianRing A] (f : Map Y X) [f.Linear] (inj : Injective f.deg) (fin : ∀ (N : Y.Mod) [Module.Finite Y.A N], Module.Finite X.A (f.push N))
    (pos : ∀ g ∈ e.cone, f.deg g ∈ e'.cone) : Gentle f.pushFunctor where
  nice {E} h := ⟨have := h.finite; fin E, h.good.push f pos, fun {_ m r} c hm n z => f.fromPush_injective E inj <| .trans
    (h.flat (pos _ c) (f.fromPush_mem hm) n ((f.fromPush_smul r m).symm.trans ((congrArg _ z).trans (map_zero _)))) (map_zero _).symm⟩
  short _ s := s.push f pos

variable [base : Base X]

theorem nice_line {g} (h : e.GoodFrom X.O g) : Nice (X.O.twist g) := have := base.flat; have := base.domain
  { good := Embedded.goodFrom_twist.2 (by simpa), flat {_ m _} _ _ n z := (smul_eq_zero_iff_right (m := (m : X.A)) n).1 z }

theorem gentle_thicken (p : Map Y X) [p.Linear] (pos : ∀ g ∈ e.cone, p.deg g ∈ e'.cone) : ∃ c c', ∀ t g h, g - e.unit c - e.unit t ∈ e.cone →
    h - e'.unit c' - p.deg (e.unit t) ∈ e'.cone → Gentle (thicken p (e.thick t) ⋙ Mod.twistFunctor (X := X.prod Y) (g, h)) := by
  obtain ⟨c, c', H⟩ := exists_good_thicken p pos
  refine ⟨c, c', fun t g h a b => ?_⟩
  set Φ := thicken p (e.thick t)
  have good {E : Y.Mod} (n : Nice E) : Embedded.prod.GoodFrom ((Φ.obj E).twist (g, h)) 0 := fun v => Mod.good_twist.2 <| by
    have := n.finite
    rw [zero_add]
    exact H t (e.unit (v ∘ .inl) + g) (e'.unit (v ∘ .inr) + h) (by simpa only [add_sub_assoc] using add_mem (e.unit_mem_cone _) a) E
      (n.good.up (add_mem (e'.unit_mem_cone (v ∘ .inr)) b))
  refine ⟨inferInstance, fun {E} n => ?_, fun {E F G i π} s x => ⟨good s.1, good s.2, good s.3, fun m => ?_, shortExact_map Φ exactOn_thicken i π x.zero x.out⟩⟩
  · have := n.finite
    refine .of (E := (Φ.obj E).twist (g, h)) (good n) fun r z => ?_
    have := exactOn_thicken (p := p) (t := t) (0 : E ⟶ E) (r • 𝟙 E) (fun _ => smul_zero r) ((exactOn_zero_left _).2 (n.injOn z))
    rw [Φ.map_zero, show Φ.map (r • 𝟙 E) = r • 𝟙 _ from Mod.hom_ext ((Submodule.mkQ_surjective _).forall.2 fun m => congrArg (Submodule.mkQ _) <|
      LinearMap.congr_fun (f := ((X.snd Y).pullMap (r • 𝟙 E)).hom) (g := r • .id) (Map.Pull.ext _ ((X.snd Y).toPull_smul r)) m)] at this
    exact (exactOn_zero_left _).1 this
  · exact congr(($((Φ.map_comp i π).symm.trans ((congrArg Φ.map (Mod.hom_ext x.zero : i ≫ π = 0)).trans (Φ.map_zero ..)))).hom m)

variable (X) in
theorem gentle_fst : Gentle (X.fst Y).pushFunctor := by
  have := base.noetherian
  refine gentle_push _ (fun _ _ => congrArg Prod.fst) (finite_push _ (fun _ _ => congrArg Prod.fst) fun g b m => ?_) fun g c => e.mem_cone_prod.2 ⟨c, zero_mem _⟩
  refine prod_induction (C := fun b => ∃ a, (X.fst Y).ring a = b) m (fun a _ b m => ?_) fun _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [map_add, p, q]⟩
  obtain ⟨c, rfl⟩ : ∃ c, algebraMap A _ c = b := e'.unit_induction (v := 0) (C := fun v b => v = 0 → ∃ c, algebraMap A _ c = b) (fun c _ => ⟨c, rfl⟩)
    (fun _ _ => ⟨0, map_zero _⟩) (fun _ _ _ p q z => have ⟨a, p⟩ := p z; have ⟨b, q⟩ := q z; ⟨a + b, by rw [map_add, p, q]⟩)
    (fun _ i _ _ _ _ z => by simpa using congr($z i)) (by rw [e'.unit_nought]; exact m) rfl
  exact ⟨c • a, (TensorProduct.smul_tmul c a 1).trans (by rw [Algebra.algebraMap_eq_smul_one])⟩

variable (X u) in
abbrev jetOf (a b : ℕ) : X.Mod ⥤ X.Mod := (thicken (.id X) (e.thick u) ⋙ Mod.twistFunctor (X := X.prod X) (a • e.unit u, b • e.unit u)) ⋙ (X.fst X).pushFunctor

omit base in
theorem eventually_room (c) : ∀ᶠ a : ℕ in atTop, ∀ b ≥ a, ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → b • e.unit u - e.unit c - e.unit u ∈ e.cone :=
  eventually_forall_ge_atTop.2 <| (eventually_size c).mono fun a h u p => by
    rw [sub_sub, ← e.unit_plus, ← e.unit_times]; exact e.sub_mem_cone (h ⟨u, u, p, le_rfl⟩)

variable (X) in
structure Roomy (a : ℕ) : Prop where
  line {u : S.ι → ℕ} : (∀ i, 0 < u i) → e.GoodFrom X.O (a • e.unit u)
  thicken {u : S.ι → ℕ} {b} : (∀ i, 0 < u i) → a ≤ b → Gentle (thicken (.id X) (e.thick u) ⋙ Mod.twistFunctor (X := X.prod X) (a • e.unit u, b • e.unit u))

variable (X) in
theorem eventually_roomy : ∀ᶠ a in atTop, Roomy X a := by
  have := base.noetherian
  obtain ⟨c, c', h⟩ := gentle_thicken (.id X) fun _ => id
  filter_upwards [eventually_goodFrom X X.O, eventually_room (X := X) c, eventually_room (X := X) c'] with a l r r'
  exact ⟨l _, fun p m => h _ _ _ (r a le_rfl _ p) (r' _ m _ p)⟩

variable {a b : ℕ}

theorem Roomy.jet (h : Roomy X a) (p : ∀ i, 0 < u i) (l : a ≤ b) : Gentle (jetOf X u a b) := (h.thicken p l).comp (gentle_fst X)

theorem Roomy.filtration (h : Roomy X a) (p : ∀ i, 0 < u i) (l : a ≤ b) (n : Nice E) {B : Type*} [AddCommMonoid B] (P : X.Mod → B → Prop) (x : (S.ι → ℕ) → B)
    (null : ∀ F : X.Mod, X.Null F → P F 0) (iso : ∀ (F G : X.Mod) (f : F ⟶ G) x, X.IsoOn .univ f.hom → (P F x ↔ P G x))
    (ext : ∀ (F G H : X.Mod) (i : F ⟶ G) (π : G ⟶ H) x y, (∀ m, π (i m) = 0) → X.ShortExact i.hom π.hom → P F x → P H y → P G (x + y))
    (layer : ∀ s, P ((E.tensor (e.layer s)).twist ((a + b) • e.unit u)) (x s)) : P ((jetOf X u a b).obj E) (∑ s ∈ below u, x s) :=
  have := n.finite
  Adds.jets ⟨null, iso, ext⟩ E (by simpa only [add_smul] using layer) fun _ c => Mod.good_twist.1 (((h.thicken p l).nice n).at (e.mem_cone_prod.2 ⟨c, zero_mem _⟩))

end GaussianVarieties.Fibre
