import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Complex
import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Functor

noncomputable section
namespace FormsAsCovers.Near.Lift
open CategoryTheory RamanujanBound RamanujanBound.Axes Submodule Sheaf Grand
open Grand.Lift (Induces moduleLength_submodule_prod)
open LinearMap (range)
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {R : Type} {I : Type*} [Ring R] [BigLength R]

theorem inj_of_le {E F : Sheaf 𝔽 R} {f : E ⟶ F} {n b : ℕ} (h : ∀ x ∈ E.sec (b • 𝔽.h), lin f x = 0 → x = 0) (l : n ≤ b) :
    ∀ x ∈ E.sec (n • 𝔽.h), lin f x = 0 → x = 0 := by
  induction l using Nat.decreasingInduction with
  | self => exact h
  | of_succ k _ ih =>
    intro x m z
    obtain ⟨b, e⟩ := 𝔽.span
    have this a : E.act (𝔽.val (𝔸.x a)) x = 0 := ih _ (E.act_mem (by simpa [add_smul] using 𝔸.mem a) m) ((f.2.1 ..).trans ((congrArg _ z).trans (map_zero _)))
    simpa [this] using congr(E.act $e x).symm

abbrev pair (E F : Sheaf 𝔽 R) : Sheaf 𝔽 R where
  M := E.M × F.M
  act := (LinearMap.prodMapRingHom R _ _).comp (E.act.prod F.act)
  sec P := (E.sec P).prod (F.sec P)
  act_mem a m := ⟨E.act_mem a m.1, F.act_mem a m.2⟩
  exact g c m z := by
    obtain ⟨a, p, e⟩ := E.exact g (c · |>.1) (m · |>.1) (funext fun T => by simpa [kos_apply, Prod.fst_sum] using congr(($z T).1))
    obtain ⟨b, q, f⟩ := F.exact g (c · |>.2) (m · |>.2) (funext fun T => by simpa [kos_apply, Prod.snd_sum] using congr(($z T).2))
    exact ⟨fun T => (a T, b T), fun T => ⟨p T, q T⟩, funext fun T => Prod.ext (Prod.fst_sum.trans (congrFun e T)) (Prod.snd_sum.trans (congrFun f T))⟩
  chi := E.chi + F.chi
  finite p := by simp [moduleLength_submodule_prod, E.finite p, F.finite p]
  len_sec p := by rw [moduleLength_submodule_prod, ENNReal.toReal_add (E.finite p) (F.finite p), E.len_sec p, F.len_sec p]; rfl

structure Sections (E : I → Sheaf 𝔽 R) (z : PolyFun G →ₗ[ℝ] ℝ) (β : 𝔽.nef) where
  R' : Type
  [ring : Ring R']
  [algebra : Algebra ℚ R']
  [big : BigLength R']
  obj : I → ModuleCat.{0} R'
  map (i j) : (E i ⟶ E j) →+ obj i →ₗ[R'] obj j
  map_id (i x) : map i i (𝟙 _) x = x
  map_comp {i j k} {f g h} : (∀ x, lin g (lin f x) = lin h x) → ∀ x, map j k g (map i j f x) = map i k h x
  finite (i) : moduleLength R' (obj i) ≠ ⊤
  len (i) : (moduleLength R' (obj i)).toReal = z (E i).chi
  inj (i j) {f} : (∀ x ∈ (E i).sec β, lin f x = 0 → x = 0) → Function.Injective (map i j f)
  exact (i j k) {f : E i ⟶ E j} {g : E j ⟶ E k} : Filtered.Short f g → Function.Exact (map i j f) (map j k g)
  onto (i j k) {f : E i ⟶ E j} {g : E j ⟶ E k} : Filtered.Short f g → Function.Surjective (map j k g)
  square (a b c d) (u : E c ⟶ E a) (u' : E c ⟶ E b) (v v') : (∀ x, lin v (lin u x) = lin v' (lin u' x)) → Function.Injective (lin u) →
    (∀ P, (∀ x ∈ (E a).sec P, ∀ y ∈ (E b).sec P, lin v x = lin v' y → ∃ w ∈ (E c).sec P, lin u w = x ∧ lin u' w = y) ∧
      ∀ w ∈ (E d).sec P, ∃ x ∈ (E a).sec P, ∃ y ∈ (E b).sec P, lin v x + lin v' y = w) →
    (∀ x y, map a d v x = map b d v' y → ∃ w, map c a u w = x) ∧ ∀ w, ∃ x y, map a d v x + map b d v' y = w

attribute [instance] Sections.ring Sections.algebra Sections.big

namespace Sections
variable {R : Type} {I : Type*} [Ring R] [BigLength R] {E : I → Sheaf 𝔽 R} {z : PolyFun G →ₗ[ℝ] ℝ} {β : 𝔽.nef} (H : Sections E z β) (o a b c d : I)

def im (p : E a ⟶ E o) : Submodule H.R' (H.obj o) := range (H.map a o p)

variable {p : E a ⟶ E o} {q : E b ⟶ E o} {r : E c ⟶ E o} {s : E d ⟶ E o} {f : E o ⟶ E o}

theorem len_im (i : ∀ x ∈ (E a).sec β, lin p x = 0 → x = 0) : (moduleLength H.R' (H.im o a p)).toReal = z (E a).chi :=
  (congrArg _ (moduleLength_congr (.ofInjective _ (H.inj a o i))).symm).trans (H.len a)

theorem map_mem (v : E a ⟶ E b) (e : ∀ x, lin q (lin v x) = lin f (lin p x)) : ∀ y ∈ H.im o a p, H.map o o f y ∈ H.im o b q := by
  rintro _ ⟨x, rfl⟩; exact ⟨_, (H.map_comp (h := p ≫ f) e x).trans (H.map_comp (fun _ => rfl) x).symm⟩

theorem induces (u : E c ⟶ E a) (u' : E c ⟶ E b) (v : E a ⟶ E d) (v' : E b ⟶ E d) (i : ∀ x ∈ (E d).sec β, lin s x = 0 → x = 0)
    (e : (∀ x, lin v (lin u x) = lin v' (lin u' x) ∧ lin p (lin u x) = lin r x) ∧ (∀ x, lin s (lin v x) = lin f (lin p x)) ∧ ∀ x, lin s (lin v' x) = lin q x)
    (j : Function.Injective (lin u))
    (k : ∀ P, (∀ x ∈ (E a).sec P, ∀ y ∈ (E b).sec P, lin v x = lin v' y → ∃ w ∈ (E c).sec P, lin u w = x ∧ lin u' w = y) ∧
      ∀ w ∈ (E d).sec P, ∃ x ∈ (E a).sec P, ∃ y ∈ (E b).sec P, lin v x + lin v' y = w) :
    Induces (H.map o o f) (H.im o a p) (H.im o b q) (H.im o c r) (H.im o d s) := by
  obtain ⟨mid, onto⟩ := H.square a b c d u u' v v' (fun x => (e.1 x).1) j k
  have e₁ := H.map_comp fun x => (e.1 x).2
  have e₂ x : H.map d o s (H.map a d v x) = H.map o o f (H.map a o p x) := (H.map_comp (h := p ≫ f) e.2.1 x).trans (H.map_comp (fun _ => rfl) x).symm
  have e₃ := H.map_comp e.2.2
  refine ⟨le_antisymm ?_ (le_inf (fun _ ⟨x, h⟩ => ⟨_, (e₁ x).trans h⟩) (H.map_mem o c b u' fun x => ?_)),
    le_antisymm (sup_le (map_le_iff_le_comap.2 (H.map_mem o a d v e.2.1)) fun _ ⟨x, h⟩ => ⟨_, (e₃ x).trans h⟩) ?_⟩
  · rintro _ ⟨⟨x, rfl⟩, y, h⟩
    obtain ⟨w, rfl⟩ := mid x y (H.inj d o i (by rw [e₂, e₃, h]))
    exact ⟨w, (e₁ w).symm⟩
  · rw [← e.2.2, ← (e.1 x).1, e.2.1, (e.1 x).2]
  · rintro _ ⟨w, rfl⟩
    obtain ⟨x, y, rfl⟩ := onto w
    rw [map_add, e₂, e₃]; exact add_mem_sup ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨y, rfl⟩

theorem map_square {i j k l} (u : E i ⟶ E j) (v : E j ⟶ E l) (u' : E i ⟶ E k) (v' : E k ⟶ E l) (e : ∀ x, lin v (lin u x) = lin v' (lin u' x)) (x) :
    H.map j l v (H.map i j u x) = H.map k l v' (H.map i k u' x) := (H.map_comp (h := u' ≫ v') e x).trans (H.map_comp (fun _ => rfl) x).symm

theorem map_im {u : E c ⟶ E a} {v : E a ⟶ E d} (h : Filtered.Short u v) (e : ∀ x, lin s (lin v x) = lin f (lin p x)) :
    (H.im o a p).map (H.map o o f) = H.im o d s := by
  ext; simp [im, (H.onto c a d h).exists, H.map_square v s p f e]

theorem len_comp {u : E c ⟶ E a} {q : E c ⟶ E o} (i : ∀ x ∈ (E a).sec β, lin p x = 0 → x = 0) (e : ∀ x, lin p (lin u x) = lin q x) :
    moduleLength H.R' (H.im o c q) = moduleLength H.R' (H.im a c u) := by
  rw [moduleLength_congr (equivMapOfInjective _ (H.inj a o i) (H.im a c u)), im, im, ← LinearMap.range_comp, ← LinearMap.ext (f := _ ∘ₗ _) (H.map_comp e)]

theorem len_scale {K : Type} [GaussianFoundations.Laurent.OpField K] (φ : K →+* Module.End R (E o).M) (m : ∀ x, φ x ∈ (E o).F.maps (E o).F)
    (comm : ∀ x, ∃ v : E a ⟶ E a, ∀ w, lin p (lin v w) = φ x (lin p w)) {u} {q : E a ⟶ E o} (e : ∀ w, φ u (lin p w) = lin q w) :
    (moduleLength H.R' (H.im o a q)).toReal = ‖u‖ * (moduleLength H.R' (H.im o a p)).toReal := by
  let f x : E o ⟶ E o := ⟨φ x, m x⟩
  let ψ : K →+* Module.End H.R' (H.obj o) := .mk' ⟨⟨fun x => H.map o o (f x), (congrArg _ (Subtype.ext φ.map_one : f 1 = 𝟙 _)).trans (LinearMap.ext (H.map_id o))⟩,
    fun x y => LinearMap.ext fun w => (H.map_comp (f := f y) (g := f x) (h := f (x * y)) (fun w => congr($(φ.map_mul x y) w).symm) w).symm⟩
    fun x y => (congrArg (H.map o o) (Subtype.ext (φ.map_add x y) : f (x + y) = f x + f y)).trans ((H.map o o).map_add ..)
  have := Grand.Lift.gauge_map (ParametrisedFamilies.gauge H.R') (X := H.im o a p) (by simpa using ne_top_of_le_ne_top (H.finite o) (moduleLength_submodule_le _)) ψ
    (fun x => (comm x).elim fun v e => H.map_mem o a a (f := f x) v e) u
  rw [show (H.im o a p).map (ψ u) = H.im o a q from (LinearMap.range_comp ..).symm.trans (congrArg _ (LinearMap.ext (H.map_comp (g := f u) e)))] at this
  simpa using congrArg ENNReal.toReal this

end Sections

variable [NeZero r] [FineAxes 𝔸] {s : Scale r} {z : PolyFun G →ₗ[ℝ] ℝ}

variable (𝔽 s z) in
def IsSlight : Prop := ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability (𝔸.Mod R), Standard s σ ∧ ∃ Q β, IsTestOn σ Q (1 / 2) β ∧
  ∀ E : Sheaf 𝔽 R, Q E.complex ∧ (σ.Z E.complex).re + β E.complex = z E.chi

theorem IsSlight.exists_functor {I : Type} [Algebra ℚ R] (h : IsSlight 𝔽 s z) (b₀ : s.b₀ = 0) (E : I → Sheaf 𝔽 R) :
    ∃ (C : LenCat ℚ) (Φ : InducedCategory _ E ⥤ C) (_ : Φ.Additive), (∀ i, len (Φ.obj i) = z (E i).chi) ∧
      (∀ {i j : InducedCategory _ E} (f : i ⟶ j), (∀ x ∈ (E i).sec (s.b₁.toNat • 𝔽.h), lin f.hom x = 0 → x = 0) → Mono (Φ.map f)) ∧
      ∀ {i j k : InducedCategory _ E} (f : i ⟶ j) (g : j ⟶ k), Filtered.Short f.hom g.hom → ∃ w, (ShortComplex.mk (Φ.map f) (Φ.map g) w).ShortExact := by
  obtain ⟨σ, st, Q, β, test, eq⟩ := h R
  obtain ⟨C, Φ, _, len, mono, ex⟩ := test.exists_functor st b₀ (by norm_num)
    (inducedFunctor fun i => (E i).mod) (fun i => (E i).complex.property) (fun i => (eq (E i)).1) fun i n => Filtered.good (E i).exact (n • 𝔽.h)
  let T : InducedCategory _ E ⥤ InducedCategory _ fun i => (E i).mod := ⟨id, fun f => ⟨Filtered.map f.hom⟩, fun _ => rfl, fun _ _ => rfl⟩
  have : T.Additive := ⟨rfl⟩
  refine ⟨C, T ⋙ Φ, inferInstance, fun i => (len i).trans (.trans (by simp; rfl) (eq (E i)).2),
    fun {i j} f inj => mono (T.map f) fun t n l => homologyLength_cone_eq_zero_of_injective (f := f.hom) t (inj_of_le inj l), 
    fun f g w => ⟨_, ex (.mk (T.map f) (T.map g) (InducedCategory.hom_ext w.map_zero)) w.isTri⟩⟩

abbrev both {I : Type} (E : I → Sheaf 𝔽 R) : I ⊕ I × I → Sheaf 𝔽 R := Sum.elim E fun p => pair (E p.1) (E p.2)

omit [NeZero r] [FineAxes 𝔸] in
theorem exists_sections {I : Type} {β} (E : I → Sheaf 𝔽 R) {C : LenCat ℚ} (Φ : InducedCategory _ (both E) ⥤ C) [Φ.Additive]
    (len : ∀ i, len (Φ.obj i) = z (both E i).chi)
    (mono : ∀ {i j : InducedCategory _ (both E)} (f : i ⟶ j), (∀ x ∈ (both E i).sec β, lin f.hom x = 0 → x = 0) → Mono (Φ.map f))
    (short : ∀ {i j k : InducedCategory _ (both E)} (f : i ⟶ j) (g : j ⟶ k), Filtered.Short f.hom g.hom → ∃ w, (ShortComplex.mk (Φ.map f) (Φ.map g) w).ShortExact) :
    ∃ H : Sections E z β, ∀ i j f, (moduleLength H.R' (H.im j i f)).toReal = rank (Φ.map (X := .inl i) (Y := .inl j) (InducedCategory.homMk f)) := by
  let E' := both E
  obtain ⟨L⟩ := nonempty_enlargement C
  let H := Φ ⋙ L.F
  let m (i j) : (E' i ⟶ E' j) →+ H.obj i →ₗ[L.R] H.obj j := .mk' (fun f => (H.map (X := i) (Y := j) (InducedCategory.homMk f)).hom) fun f g =>
    congrArg ModuleCat.Hom.hom (H.map_add (X := i) (Y := j) (f := InducedCategory.homMk f) (g := InducedCategory.homMk g))
  have comp (i j k) {f g h} (e : ∀ x, lin g (lin f x) = lin h x) (x) : m j k g (m i j f x) = m i k h x := by
    obtain rfl : f ≫ g = h := Subtype.ext (LinearMap.ext e)
    exact congr(ModuleCat.Hom.hom $((H.map_comp (X := i) (Y := j) (Z := k) (InducedCategory.homMk f) (InducedCategory.homMk g)).symm) x)
  have one (i x) : m i i (𝟙 _) x = x := congr(ModuleCat.Hom.hom $(H.map_id i) x)
  have ex (i j k) {f : E' i ⟶ E' j} {g : E' j ⟶ E' k} (s : Filtered.Short f g) : Function.Exact (m i j f) (m j k g) ∧ Function.Surjective (m j k g) :=
    have t := (@short i j k (InducedCategory.homMk f) (InducedCategory.homMk g) s).choose_spec.map_of_exact L.F
    ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 t.exact, t.moduleCat_surjective_g⟩
  have inj (i j) {f} (k : ∀ x ∈ (E' i).sec β, lin f x = 0 → x = 0) : Function.Injective (m i j f) :=
    (ModuleCat.mono_iff_injective _).1 (@Functor.map_mono _ _ _ _ L.F _ _ _ _ (@mono i j (InducedCategory.homMk f) k))
  have rk (i j f) : moduleLength L.R (range (m i j f)) = .ofReal (rank (Φ.map (X := i) (Y := j) (InducedCategory.homMk f))) := L.erank_map _
  clear_value m
  refine ⟨⟨L.R, fun i => H.obj (.inl i), fun i j => m (.inl i) (.inl j), fun _ => one (.inl _), comp (.inl _) (.inl _) (.inl _),
    fun _ => (L.elen_obj _).trans_ne ENNReal.ofReal_ne_top, fun i => (congrArg _ (L.elen_obj _)).trans ((ENNReal.toReal_ofReal (len_nonneg _)).trans (len (.inl i))),
    fun i j => inj (.inl i) (.inl j), fun i j k _ _ s => (ex (.inl i) (.inl j) (.inl k) s).1, fun i j k _ _ s => (ex (.inl i) (.inl j) (.inl k) s).2,
    fun a b c d u u' v v' w i k => ?_⟩, fun i j f => (congrArg _ (rk (.inl i) (.inl j) f)).trans (ENNReal.toReal_ofReal (rank_nonneg _))⟩
  let f : E c ⟶ pair (E a) (E b) := ⟨(lin u).prod (-lin u'), fun r x => Prod.ext (u.2.1 r x) ((-u').2.1 r x), fun p x n => ⟨u.2.2 p x n, (-u').2.2 p x n⟩⟩
  let p₁ : pair (E a) (E b) ⟶ E a := ⟨.fst .., fun _ _ => rfl, fun _ _ n => n.1⟩
  let p₂ : pair (E a) (E b) ⟶ E b := ⟨.snd .., fun _ _ => rfl, fun _ _ n => n.2⟩
  let i₁ : E a ⟶ pair (E a) (E b) := ⟨.inl .., fun _ _ => Prod.ext rfl (map_zero ((E b).act _)).symm, fun _ _ n => ⟨n, zero_mem ((E b).sec _)⟩⟩
  let i₂ : E b ⟶ pair (E a) (E b) := ⟨.inr .., fun _ _ => Prod.ext (map_zero ((E a).act _)).symm rfl, fun _ _ n => ⟨zero_mem ((E a).sec _), n⟩⟩
  obtain ⟨e, s⟩ := ex (.inl c) (.inr (a, b)) (.inl d) (f := f) (g := p₁ ≫ v + p₂ ≫ v') ⟨
    fun _ x _ => show lin v (lin u x) + lin v' (-lin u' x) = 0 by simp [w x],
    fun _ x _ e => i ((congrArg Prod.fst e).trans (map_zero _).symm),
    fun p y n (e : lin v y.1 + lin v' y.2 = 0) => ((k p).1 _ n.1 (-y.2) (neg_mem n.2) (by simpa [eq_neg_iff_add_eq_zero])).imp fun x h =>
      ⟨h.1, Prod.ext h.2.1 (neg_eq_iff_eq_neg.2 h.2.2)⟩,
    fun p y n => let ⟨x, r, x', r', e⟩ := (k p).2 y n; ⟨(x, x'), ⟨r, r'⟩, e⟩⟩
  refine ⟨fun x y q => ?_, fun y => ?_⟩
  · obtain ⟨t, e⟩ := (e (m (.inl a) (.inr (a, b)) i₁ x - m (.inl b) (.inr (a, b)) i₂ y)).1 <| (map_sub ..).trans <| sub_eq_zero.2 <|
      (comp (.inl a) _ (.inl d) (h := v) (fun x => show lin v x + lin v' 0 = lin v x by simp) x).trans
        (q.trans (comp (.inl b) _ (.inl d) (h := v') (fun x => show lin v 0 + lin v' x = lin v' x by simp) y).symm)
    refine ⟨t, (comp (.inl c) (.inr (a, b)) (.inl a) (f := f) (g := p₁) (h := u) (fun _ => rfl) t).symm.trans ?_⟩
    rw [e, map_sub, comp (.inl a) (.inr (a, b)) (.inl a) (f := i₁) (g := p₁) (h := 𝟙 _) fun _ => rfl,
      comp (.inl b) (.inr (a, b)) (.inl a) (f := i₂) (g := p₁) (h := 0) fun _ => rfl, one, map_zero]
    exact sub_zero x
  · obtain ⟨t, rfl⟩ := s y
    exact ⟨m (.inr (a, b)) (.inl a) p₁ t, m (.inr (a, b)) (.inl b) p₂ t,
      congr($(comp (.inr (a, b)) (.inl a) (.inl d) (h := p₁ ≫ v) (fun _ => rfl) t) + $(comp (.inr (a, b)) (.inl b) (.inl d) (h := p₂ ≫ v') (fun _ => rfl) t)).trans
        congr($((map_add (m (.inr (a, b)) (.inl d)) (p₁ ≫ v) (p₂ ≫ v')).symm) t)⟩

omit [NeZero r] [FineAxes 𝔸] in
theorem Sections.exists_range {I : Type} {β} {E : I → Sheaf 𝔽 R} (H : Sections E z β) (Q : ∀ E F : Sheaf 𝔽 R, (E ⟶ F) → ℝ → Prop)
    (h : ∀ i j f, Q _ _ f (moduleLength H.R' (H.im j i f)).toReal) :
    ∃ H : Sections (Subtype.val : Set.range E → _) z β, ∀ i j f, Q _ _ f (moduleLength H.R' (H.im j i f)).toReal := by
  rw [← Set.comp_rangeSplitting]
  generalize Set.rangeSplitting E = f
  exact ⟨⟨H.R', (H.obj <| f ·), fun i j => H.map (f i) (f j), fun _ => H.map_id _, H.map_comp, fun _ => H.finite _, fun _ => H.len _,
    fun _ _ => H.inj _ _, fun _ _ _ => H.exact _ _ _, fun i _ _ => H.onto (f i) _ _, fun _ _ _ _ => H.square _ _ _ _⟩, fun i j => h (f i) (f j)⟩

theorem IsSlight.nonempty_range {I : Type} [Algebra ℚ R] (h : IsSlight 𝔽 s z) (b₀ : s.b₀ = 0) (E : I → Sheaf 𝔽 R) :
    Nonempty (Sections (Subtype.val : Set.range E → _) z (s.b₁.toNat • 𝔽.h)) :=
  let ⟨_, Φ, _, len, mono, short⟩ := h.exists_functor b₀ (both E)
  ((exists_sections E Φ len mono short).choose.exists_range ⊤ fun _ _ _ => trivial).nonempty

end FormsAsCovers.Near.Lift
