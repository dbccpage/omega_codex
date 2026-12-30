import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.LiftedFactors
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.DeFinetti

noncomputable section

namespace SteinbergForms.Lifting.Field
open Filter Topology Finset CategoryTheory Limits RamanujanBound Degrees Nets IntegralOperators Function
open GaussianFoundations (Lin Tensor Site On)
open RankTwoForms (ValuedField)

attribute [local simp] Preadditive.sum_comp Preadditive.comp_sum

section
variable {B J R R' : Type} [Ring B] [Algebra ℚ B] [Ring R] [Ring R'] {A : Degrees B J} {C D : Type} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D]
  {σ : J → Type} [∀ a, Fintype (σ a)] {ρ : Action A σ R} {E : Coef R C} {M N : A.Mod C}

abbrev Coef.map (E : Coef R C) (Φ : C ⥤ D) [Φ.Additive] : Coef R D := ⟨Φ.obj E.obj, (Amalgam.mapEnd Φ _).comp E.act⟩
@[simp] theorem Coef.hom_map (Φ : C ⥤ D) [Φ.Additive] (r) : (E.map Φ).hom r = Φ.map (E.hom r) := rfl

theorem Coef.sub_rk_map [SemiLength D] (E : Coef R C) (Φ : C ⥤ D) [Φ.Additive] (r) : len (E.map Φ).obj - (E.map Φ).rk r = len (cokernel (Φ.map (E.hom r))) :=
  (len_cokernel (Φ.map (E.hom r))).symm

def Action.Presents.map (p : ρ.Presents E N) (Φ : C ⥤ D) [Φ.Additive] : ρ.Presents (E.map Φ) (N.map Φ) :=
  ⟨fun a x => Φ.map (p.ι a x), fun a x => Φ.map (p.π a x), fun a => by simpa using congr(Φ.map $(p.total a)), fun m x y => .trans (by simp) (congrArg Φ.map (p.entry m x y))⟩

theorem sum_app {α : Type} (s : Finset α) (f : α → (M ⟶ N)) (a) : (∑ i ∈ s, f i).app a = ∑ i ∈ s, (f i).app a := (Mod.eval A C a).map_sum f s

theorem len_cokernel_obj [SemiLength C] (u : M ⟶ N) (a) : len ((cokernel u).obj a) = len (N.obj a) - rank (u.app a) :=
  (len_congr (PreservesCokernel.iso (Mod.eval A C a) u)).trans (len_cokernel _)

theorem homology_le_of_sum [SemiLength C] {α : Type} [Fintype α] (i : α → (M ⟶ N)) (p : α → (N ⟶ M)) (e : ∑ x, i x ≫ p x = 𝟙 M) {n a} {x : Fin n → B}
    (h : A.IsChain a x) : M.homology a x ≤ Fintype.card α * N.homology a x := by
  let G : A.Mod C ⥤ ShortComplex C :=
    { obj N := .mk _ _ (N.koszul_koszul h)
      map u := ⟨_, _, _, (Mod.koszul_comm h u).symm, (Mod.koszul_comm h u).symm⟩
      map_id _ := by ext : 1 <;> exact biproduct.hom_ext _ _ (by simp)
      map_comp _ _ := by ext : 1 <;> exact biproduct.hom_ext _ _ (by simp) }
  have : G.Additive := ⟨by intros; ext : 1 <;> exact biproduct.hom_ext _ _ (by simp [G])⟩
  obtain ⟨H, _, k⟩ : ∃ H : A.Mod C ⥤ C, H.Additive ∧ ∀ N, N.homology a x = len (H.obj N) :=
    ⟨G ⋙ ShortComplex.homologyFunctor C, inferInstance, fun N => .trans (by simp [G, Mod.homology]; ring) (len_homology (G.obj N)).symm⟩
  rw [k, k, ← rank_id, ← H.map_id, ← e, H.map_sum]; simp only [H.map_comp]
  grw [rank_sum_le, rank_comp_le_mid]; simp

end

section
variable {ι ι₁ ι₂ κ κ₁ κ₂ R R' : Type} [Ring R] [Ring R'] [DecidableEq κ] [DecidableEq κ₁] [DecidableEq κ₂] {n : ℕ} {A : Nets κ n} {A₁ : Nets κ₁ n} {A₂ : Nets κ₂ n}
  {S : ι → A.Parts} {S₁ : ι₁ → A₁.Parts} {S₂ : ι₂ → A₂.Parts} {d₁ : (κ₁ → ℕ) →+ κ → ℕ} {d₂ : (κ₂ → ℕ) →+ κ → ℕ} {f : ι₁ → ι} {g : ι₂ → ι}
  {σ : (κ → ℕ) → Type} {σ₁ : (κ₁ → ℕ) → Type} {σ₂ : (κ₂ → ℕ) → Type} [∀ a, Fintype (σ a)] [∀ a, Fintype (σ₁ a)] [∀ a, Fintype (σ₂ a)] {C : LenCat ℚ}
  {ρ : Action A.degrees σ R} {ρ₁ : Action A₁.degrees σ₁ R} {ρ₂ : Action A₂.degrees σ₂ R} {E : Coef R C}

theorem Action.exists_coef (t : Tors S (ρ.on E)) (u : R' → (E.obj ⟶ E.obj)) (one : u 1 = 𝟙 _) (add : ∀ x y, u (x + y) = u x + u y) (mul : ∀ x y, u (x * y) = u y ≫ u x)
    (c : ∀ r a b x y s, u r ≫ E.hom (ρ.act a b x y s) = E.hom (ρ.act a b x y s) ≫ u r) : ∃ φ : R' →+* End (⟨_, t⟩ : TorsCat S C),
      ∀ r a x, ((Coef.mk _ φ).hom r).hom.app a ≫ (ρ.frame E).ι a x = (ρ.frame E).ι a x ≫ u r := by
  choose v e using fun r => (ρ.frame E).exists_hom (ρ.frame E) (u r) fun _ _ _ m x z => by rw [← ρ.mul_one m x z]; simp [c, E.hom_comp_assoc]
  exact ⟨(Coef.of (⟨_, t⟩ : TorsCat S C) (fun r => ObjectProperty.homMk (v r)) (by ext : 2; exact (ρ.frame E).ext (by simp [e, one]))
    (fun r s => by ext : 2; exact (ρ.frame E).ext fun x => (e ..).trans (.trans (by simp [e, add]) (Preadditive.add_comp _ _ _ ((v r).app _) ((v s).app _) _).symm)) fun _ _ => by ext : 2; exact (ρ.frame E).ext (by simp [e, reassoc_of% e, mul])).act, e⟩

theorem Action.presents_curry [Fintype κ] (sp : Splitting S₁ S₂ S d₁ d₂ f g) (e : ∀ a b, σ₁ a × σ₂ b ≃ σ (d₂ b + d₁ a))
    (box : ∀ a a' b b', ∀ s ∈ A₁.hom a a', ∀ t ∈ A₂.hom b b', ∀ x y u v,
      ρ.act _ _ (e a b (x, u)) (e a' b' (y, v)) (sp.right.φ t * sp.left.φ s) = ρ₂.act b b' u v t * ρ₁.act a a' x y s)
    (comm : ∀ a a' x y s b b' u v t, Commute (ρ₁.act a a' x y s) (ρ₂.act b b' u v t)) {N : TorsCat S C} (p : ρ.Presents E N.obj) {E₁ : Coef R (TorsCat S₁ C)}
    (q : ρ₁.Presents E E₁.obj.obj) (h : ∀ b b' u v t a x, (E₁.hom (ρ₂.act b b' u v t)).hom.app a ≫ q.ι a x = q.ι a x ≫ E.hom (ρ₂.act b b' u v t)) :
    Nonempty (ρ₂.Presents E₁ (sp.curry N)) := by
  obtain ⟨I, P, ext, ext', entry⟩ : ∃ (I : ∀ a b, σ₁ a → σ₂ b → (N.obj.obj (d₂ b + d₁ a) ⟶ E.obj)) (P : ∀ a b, σ₁ a → σ₂ b → (E.obj ⟶ N.obj.obj (d₂ b + d₁ a))),
      (∀ {a b X} {f g : X ⟶ _}, (∀ x u, f ≫ I a b x u = g ≫ I a b x u) → f = g) ∧ (∀ {a b X} {f g : _ ⟶ X}, (∀ x u, P a b x u ≫ f = P a b x u ≫ g) → f = g) ∧
      ∀ {a a' b b' s t}, s ∈ A₁.hom a a' → t ∈ A₂.hom b b' → ∀ x y u v,
        P a b x u ≫ N.obj.act _ _ (sp.right.φ t * sp.left.φ s) ≫ I a' b' y v = E.hom (ρ₂.act b b' u v t * ρ₁.act a a' x y s) :=
    ⟨fun a b x u => p.ι _ (e a b (x, u)), fun a b x u => p.π _ (e a b (x, u)), fun h => p.ext ((e ..).surjective.forall.2 fun _ => h ..),
      fun h => p.ext' ((e ..).surjective.forall.2 fun _ => h ..), fun m k _ _ _ _ => by
        rw [p.entry (A.degrees.mul_mem (sp.mem k _) (sp.left.mem_hom _ m)), box _ _ _ _ _ m _ k]⟩
  have o₁ a : 1 ∈ A₁.hom a a := A₁.degrees.one_mem a
  have o₂ a : 1 ∈ A₂.hom a a := A₂.degrees.one_mem a
  have left {a a' s} (m : s ∈ A₁.hom a a') b := entry m (o₂ b)
  have one a := left (o₁ a)
  simp only [map_one, _root_.one_mul, Mod.act_one, Category.id_comp] at left one
  have i b u : ∃ i : (sp.slice b).obj N ⟶ E₁.obj, ∀ a z, i.hom.app a ≫ q.ι a z = I a b z u := by
    have k {a a' s} (m : s ∈ A₁.hom a a') z : (∑ x, I a b x u ≫ q.π a x) ≫ E₁.obj.obj.act a a' s ≫ q.ι a' z = N.obj.act _ _ (sp.left.φ s) ≫ I a' b z u :=
      ext' fun x v => by rw [left m, ← ρ₁.mul_one m]; simp [q.entry m, reassoc_of% one, E.hom_comp, mul_sum, (comm ..).left_comm]
    have l a := k (o₁ a)
    simp only [map_one, Mod.act_one, Category.id_comp] at l
    exact ⟨ObjectProperty.homMk ⟨fun a => ∑ x, I a b x u ≫ q.π a x, fun m => q.ext fun z => by simp only [Category.assoc, k m, l]⟩, l⟩
  have r b u : ∃ r : E₁.obj ⟶ (sp.slice b).obj N, ∀ a z b' v, ∀ t ∈ A₂.hom b b',
      r.hom.app a ≫ N.obj.act _ _ (sp.right.φ t) ≫ I a b' z v = q.ι a z ≫ E.hom (ρ₂.act b b' u v t) := by
    have k {a a' s b' t} (m : s ∈ A₁.hom a a') (l : t ∈ A₂.hom b b') z v : (∑ x, q.ι a x ≫ P a b x u) ≫ N.obj.act _ _ (sp.right.φ t * sp.left.φ s) ≫ I a' b' z v =
        E₁.obj.obj.act a a' s ≫ q.ι a' z ≫ E.hom (ρ₂.act b b' u v t) :=
      q.ext' fun x => by rw [reassoc_of% q.entry m, ← ρ₁.mul_one m]; simp [entry m l, q.π_ι_assoc, E.hom_comp, mul_assoc]
    have l a {b' t} (m : t ∈ A₂.hom b b') := k (o₁ a) m
    have k' {a a' s} (m : s ∈ A₁.hom a a') := k m (o₂ b)
    have l' a := l a (o₂ b)
    simp only [map_one, _root_.one_mul, _root_.mul_one, Mod.act_one, Category.id_comp] at l k' l'
    exact ⟨ObjectProperty.homMk ⟨fun a => ∑ x, q.ι a x ≫ P a b x u, fun m => ext fun z v => by simp only [Category.assoc, k' m, l']⟩, fun a z _ v _ m => l a m z v⟩
  choose i hi using i
  choose r hr using r
  refine ⟨i, r, fun b => ObjectProperty.hom_ext _ (((Tors S₁).ι.map_sum ..).trans (Mod.hom_ext fun a => ext fun z v => ext' fun x w => ?_)),
    fun m u v => ObjectProperty.hom_ext _ (Mod.hom_ext fun a => q.ext fun z => ?_)⟩
  · have l u := hr b u a z b v 1 (o₂ b)
    simp only [map_one, Mod.act_one, Category.id_comp] at l
    simpa [sum_app, l, reassoc_of% hi, one, reassoc_of% one, E.hom_comp, sum_mul, mul_assoc] using congr(E.hom ($(ρ₂.mul_one (o₂ b) w v) * ρ₁.act a a x z 1))
  simp only [h, ObjectProperty.FullSubcategory.comp_hom, Mod.comp_app, Category.assoc, hi]
  exact (_ ≫= sp.curry_act N m a =≫ _).trans (hr _ _ _ _ _ _ _ m)

theorem Action.Presents.homology_le [Fintype κ] [Fintype κ₁] {sp : Splitting S₁ S₂ S d₁ d₂ f g} {N : TorsCat S C} {E₁ : Coef R (TorsCat S₁ C)}
    (p : ρ₂.Presents E₁ (sp.curry N)) (a b) {k l} (e : ∀ j, d₁ (Pi.single k j) = Pi.single l j) (x : ∀ j, sp.left.φ (A₁.x k j) = A.x l j) :
    N.obj.homology (fun j => d₂ b + d₁ a + Pi.single l j) (A.x l) ≤ Fintype.card (σ₂ b) * A₁.defect (univ.sup a) E₁.obj.obj := by
  simp only [← e, ← funext x, add_assoc, ← map_add]
  have sum := congrArg (Tors S₁).ι.map (p.total b)
  simp only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] at sum
  have le := homology_le_of_sum _ _ sum (a := fun j => a + Pi.single k j) (x := A₁.x k) (by simpa using! A₁.grid.isChain a 0 k)
  have def' := homology_le_defect A₁ E₁.obj.obj (W := univ.sup a) (a := a) (mem_Iic.2 fun i => le_sup (f := a) (mem_univ i)) k
  grw [← def']
  exact le

theorem Action.Presents.ranks_eq {N} (p : ρ.Presents E N) : N.ranks = (ρ.on E).ranks := funext fun m => (p.ranks m).trans (ρ.ranks_on E m).symm

end

variable {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {ι ι₁ ι₂ I : Type} {S T : Set Site} {l : Filter I} {x y : ℝ}

namespace IntegralOperators
open GaussianFoundations

theorem graph_inj {a b : IntegralOperators K} (h : (val a).graph = (val b).graph) : a = b := ext (Lin.Map.graph_injective h)

theorem exists_move (e : Site ↪ Site) : ∃ c : IntegralOperators K →+* IntegralOperators K, ∀ a, (val (c a)).graph = TestsBoundedBy.move e (val a).graph := by
  choose g h using fun a : IntegralOperators K => TestsBoundedBy.exists_move_eq e (val a).graph
  have k (a : IntegralOperators K) : (val (copy (g a) a)).graph = TestsBoundedBy.move e (val a).graph := by rw [graph_copy, h]
  have v (a : IntegralOperators K) : val (copy (g a) a) = (TestsBoundedBy.move e).onMap (val a) := Lin.Map.graph_injective (by simp [k])
  exact ⟨.mk' ⟨⟨fun a => copy (g a) a, map_one _⟩, fun _ _ => ext (by simp only [val.map_mul, v]; exact GaussianFoundations.Hom.onMap_comp ..)⟩
    fun _ _ => ext (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, val.map_add, v]; simp), k⟩

def move (e : Site ↪ Site) : IntegralOperators K →+* IntegralOperators K := (exists_move e).choose
theorem graph_move (e) (a : IntegralOperators K) : (val (move e a)).graph = TestsBoundedBy.move e (val a).graph := (exists_move e).choose_spec a

theorem move_mem (e : Site ↪ Site) {a} (o : a ∈ onSites K S) : move e a ∈ onSites K (e '' S) := mem_onSites.2 (graph_move e a ▸ SteinbergRankThree.Bundles.DeFinettiTheory.on_move_image e o)
theorem move_mem_range (e : Site ↪ Site) (a : IntegralOperators K) : move e a ∈ onSites K (.range e) := by simpa using move_mem e (S := .univ) (a := a) (on_univ _)

theorem move_eq {e : Site ↪ Site} {a} (o : a ∈ onSites K S) (h : ∀ s ∈ S, e s = s) : move e a = a :=
  graph_inj (by rw [graph_move, TestsBoundedBy.move_eq (g := 1) o fun s m => (h s m).symm, perm_one])

@[simp] theorem move_power (e t) : move e (power K t) = power K t := move_eq (on_power ∅ t) (by simp)

end IntegralOperators

theorem exists_emb_fix (s : S.Countable) (t : T.Countable) (d : Disjoint S T) : ∃ e : Site ↪ Site, Set.range e = Sᶜ ∧ ∀ s ∈ T, e s = s := by
  obtain ⟨e, r⟩ := exists_range_compl s
  have i s (m : s ∈ T) : e (invFun e s) = s := invFun_eq (r.ge (d.subset_compl_left m))
  obtain ⟨g, h⟩ := GaussianFoundations.Site.exists_extend t (Set.LeftInvOn.injOn i)
  exact ⟨g.toEmbedding.trans e, (g.surjective.range_comp e).trans r, fun s m => by simp [h s m, i s m]⟩

namespace Factors
open Scheme
variable [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {f : ι₁ → ι} {g : ι₂ → ι} (R : Factors n K ι) (h : Bijective (Sum.elim f g))
include h

omit [Fintype ι] [DecidableEq ι₂] in
theorem push_left (a : ι₁ × Fin 2 → ℕ) (b) : (pi.push g b + pi.push f a) ∘ Prod.map f id = a := by
  have ne i j : f i ≠ g j := h.1.ne Sum.inl_ne_inr
  have p : Injective f := h.1.comp Sum.inl_injective
  ext; simp [pi.push, inc_apply, ne, p.eq_iff]

omit [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
theorem swap : Bijective (Sum.elim g f) := by convert h.comp (Equiv.sumComm ι₂ ι₁).bijective; ext (_ | _) <;> rfl

structure IsBox (e₁ : (ι₁ × Fin 2 → ℕ) → IntegralOperators K) (e₂ : (ι₂ × Fin 2 → ℕ) → IntegralOperators K) (e : (ι × Fin 2 → ℕ) → IntegralOperators K) : Prop where
  left : (R.left h).action.Cuts e₁
  right : (R.right h).action.Cuts e₂
  both : R.action.Cuts e
  mul (d) : e d = e₂ (d ∘ Prod.map g id) * e₁ (d ∘ Prod.map f id)
  sites : ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ Disjoint S T ∧ (∀ i, (R.get (f i)).sites ⊆ S) ∧ (∀ i, (R.get (g i)).sites ⊆ T) ∧
    (∀ a, e₁ a ∈ onSites K S) ∧ ∀ b, e₂ b ∈ onSites K T

variable {R h} {e₁ : (ι₁ × Fin 2 → ℕ) → IntegralOperators K} {e₂ : (ι₂ × Fin 2 → ℕ) → IntegralOperators K} {e : (ι × Fin 2 → ℕ) → IntegralOperators K} {D : LenCat ℚ} {E : Coef (IntegralOperators K) D}

theorem IsBox.symm (b : R.IsBox h e₁ e₂ e) : R.IsBox (swap h) e₂ e₁ e :=
  let ⟨S, T, s, t, d, u, v, o, p⟩ := b.sites
  ⟨b.right, b.left, b.both, fun _ => (b.mul _).trans (commute_of_disjoint (p _) (o _) d.symm), T, S, t, s, d.symm, v, u, p, o⟩

omit h in
variable (R) in
abbrev obj (e : (ι × Fin 2 → ℕ) → IntegralOperators K) (t : E.Torsion) : TorsCat (parts R.cuts) D := ⟨(R.action.restrict e).on E, (R.small.restrict e).tors t⟩

theorem IsBox.exists_coef (b : R.IsBox h e₁ e₂ e) (t : E.Torsion) : ∃ φ : IntegralOperators K →+* End ((R.left h).obj e₁ t),
    Nonempty (((R.right h).action.restrict e₂).Presents ⟨_, φ⟩ ((R.splitting h).curry (R.obj e t))) ∧
      ∀ s a x, ((Coef.mk _ φ).hom (power K s)).hom.app a ≫ (Action.frame _ E).ι a x = (Action.frame _ E).ι a x ≫ E.hom (power K s) := by
  obtain ⟨S, T, s, c, d, u, v, o, p⟩ := b.sites
  obtain ⟨w, r, fix⟩ := exists_emb_fix s c d
  have m₁ a a' x y s : ((R.left h).action.restrict e₁).act a a' x y s ∈ onSites K S := b.left.act x y ▸ MulMemClass.mul_mem ((R.left h).entry_mem u _) (o _)
  have m₂ a a' x y s : ((R.right h).action.restrict e₂).act a a' x y s ∈ onSites K T := b.right.act x y ▸ MulMemClass.mul_mem ((R.right h).entry_mem v _) (p _)
  obtain ⟨φ, k⟩ := Action.exists_coef ((R.left h).obj e₁ t).2 (fun r => E.hom (move w r)) (by simp) (by simp) (by simp [E.hom_comp]) fun _ _ _ _ _ _ => by
    simp only [E.hom_comp, (commute_of_disjoint (m₁ ..) (move_mem_range w _) (r ▸ disjoint_compl_right)).eq]
  have r (a : ι₁ × Fin 2 → ℕ) b := add_comm (pi.push f a) _ ▸ push_left (swap h) b a
  let θ := ((Equiv.ofBijective _ h).symm.arrowCongr (.refl ℕ)).trans (.sumArrowEquivProdArrow ..)
  have eq a b : ∃ e : (R.left h).coords a × (R.right h).coords b ≃ R.coords (pi.push g b + pi.push f a), ∀ z, (e z).1 ∘ f = z.1 ∧ (e z).1 ∘ g = z.2 := by
    have k d x : x ∈ R.coords d ↔ (θ x).1 ∈ (R.left h).coords (d ∘ Prod.map f id) ∧ (θ x).2 ∈ (R.right h).coords (d ∘ Prod.map g id) := by
      simp only [coords, Fintype.mem_piFinset]; exact h.2.forall.trans Sum.forall
    specialize k (pi.push g b + pi.push f a)
    rw [push_left h, r] at k
    let e := (θ.subtypeEquiv (q := fun z => z.1 ∈ (R.left h).coords a ∧ z.2 ∈ (R.right h).coords b) k).trans .subtypeProdEquivProd
    exact ⟨e.symm, e.surjective.forall.2 fun z => by rw [e.symm_apply_apply]; exact ⟨rfl, rfl⟩⟩
  choose eq spec using eq
  refine ⟨φ, Action.presents_curry (R.splitting h) eq (fun a a' c c' s _ t _ x y u' v' => ?_) (fun _ _ _ _ _ _ _ _ _ _ => commute_of_disjoint (m₁ ..) (m₂ ..) d)
    ((R.action.restrict e).frame E) (Action.frame _ E) fun _ _ _ _ _ _ _ => (k ..).trans (by rw [move_eq (m₂ ..) fix]), fun s a x => (k ..).trans (by rw [move_power])⟩
  rw [b.both.act, b.left.act, b.right.act, action_act, R.entry_split h, b.mul]
  simp only [push_left h, r, spec]
  exact (commute_of_disjoint ((R.left h).entry_mem u _) (p _) d).mul_mul_mul_comm ..

theorem IsBox.homology_le (d : ι × Fin 2 → ℕ) (i k) : ∃ V c : ℕ, ∀ {e₁ e₂ e} {D : LenCat ℚ} {E : Coef (IntegralOperators K) D}, R.IsBox h e₁ e₂ e → E.Torsion →
    ((R.action.restrict e).on E).homology (fun j => d + Pi.single (f i, k) j) (R.nets.x (f i, k)) ≤
      c * (R.left h).nets.defect V (((R.left h).action.restrict e₁).on E) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, pi.push g b + pi.push f a = d := ⟨d ∘ Prod.map f id, d ∘ Prod.map g id, funext <| Prod.forall.2 <| h.2.forall.2 <| Sum.forall.2
    ⟨fun i k => congrFun (push_left h ..) (i, k), fun i k => (add_comm ..).trans (congrFun (push_left (swap h) ..) (i, k))⟩⟩
  refine ⟨univ.sup a, Fintype.card ((R.right h).coords b), fun {e₁ e₂ e D E} box t => ?_⟩
  obtain ⟨φ, ⟨p⟩, -⟩ := box.exists_coef t
  exact p.homology_le a b (k := (i, k)) (l := (f i, k)) (fun j => by rw [← inc_single i, pi.push_inc, inc_single]) fun j => pi.hom_single (fun i => (R.get i).Y.nets) _ i _

omit h [NeZero n] in
theorem _root_.SteinbergForms.Lifting.Field.len_cokernel_power {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {σ : J → Type} [∀ a, Fintype (σ a)]
    {ρ : Action A σ (IntegralOperators K)} {N} (p : ρ.Presents E N) {u : N ⟶ N} {t a} (e : ∀ x, u.app a ≫ p.ι a x = p.ι a x ≫ E.hom (power K t)) :
    len ((cokernel u).obj a) ≤ Fintype.card (σ a) * (len E.obj - E.rk (power K t)) := by
  rw [len_cokernel_obj, ← len_cokernel, ← rank_of_epi (cokernel.π _), ← Coef.rk_one]
  refine p.rank_out _ (fun x => ?_) (by simp) (one_mul _)
  have : E.hom (power K t) ≫ p.π a x = p.π a x ≫ u.app a := p.ext fun y => by simp only [Category.assoc, e, p.π_ι, p.π_ι_assoc, Coef.hom_comp, (commute_power ..).eq]
  simp [reassoc_of% this]

variable (R h) in
theorem exists_inner : ∃ U V W : ℕ, ∀ {e₁ e₂ e} {D : LenCat ℚ} {E : Coef (IntegralOperators K) D}, R.IsBox h e₁ e₂ e → E.Torsion → ∀ δ > 0,
    letI N := ((R.left h).action.restrict e₁).on E
    ∃ (D' : LenCat ℚ) (E' : Coef (IntegralOperators K) D'), E'.Torsion ∧ |len E'.obj - total (R.left h).cuts N.ranks| ≤ U * Nets.defect _ U N + δ ∧
      |total (R.right h).cuts (((R.right h).action.restrict e₂).on E').ranks - total R.cuts ((R.action.restrict e).on E).ranks| ≤
        V * R.nets.defect V ((R.action.restrict e).on E) + δ ∧ ∀ t, len E'.obj - E'.rk (power K t) ≤
          W * (∑ a ∈ window _ W, Fintype.card ((R.left h).coords a) * (len E.obj - E.rk (power K t)) + Nets.defect _ W N + Nets.defect _ W N) := by
  obtain ⟨U, t₁⟩ := tower_len n fun i => (R.get (f i)).q
  obtain ⟨V, t₂⟩ := fubini n (fun i => (R.get i).q) h
  obtain ⟨W, t₃⟩ := tower_rank n fun i => (R.get (f i)).q
  refine ⟨U, V, W, fun {e₁ e₂ e D E} box t δ pos => ?_⟩
  obtain ⟨s, _, size, fub⟩ := ((Stage.has D).and ((t₁ (R.left h).cuts ((R.left h).obj e₁ t) _ pos).and (t₂ R.cuts (R.obj e t) _ pos))).exists
  obtain ⟨φ, ⟨p⟩, pow⟩ := box.exists_coef t
  refine ⟨_, (Coef.mk _ φ).map (tower (R.left h).cuts s D), t.imp fun t z => ⟨z.1, ?_⟩, size, ?_,
    fun t => (Coef.sub_rk_map ..).trans_le ((t₃ (R.left h).cuts s ((Coef.mk _ φ).hom (power K t))).2.trans ?_)⟩
  · rw [Coef.rk, Coef.hom_map, show (Coef.mk _ φ).hom (power K t) = 0 from ObjectProperty.hom_ext _ (Mod.hom_ext fun a => (Action.frame _ _).ext fun x =>
      (pow t a x).trans (by simp [rank_eq_zero_iff.1 z.2])), Functor.map_zero, rank_zero]
  · rw [← (p.map (tower (R.left h).cuts s D)).ranks_eq]; exact fub
  have le a := len_cokernel_power (((R.left h).action.restrict e₁).frame E) (u := ((Coef.mk _ φ).hom (power K t)).hom) (pow t a)
  rw [Nets.size]; gcongr with a; exact le a

theorem IsBox.has {e₁ : I → _} {e₂ : I → _} {e : I → _} (box : ∀ i, R.IsBox h (e₁ i) (e₂ i) (e i))
    (a : Action.Has (total (R.left h).cuts) l (fun i => (R.left h).action.restrict (e₁ i)) x)
    (b : Action.Has (total (R.right h).cuts) l (fun i => (R.right h).action.restrict (e₂ i)) y) :
    Action.Has (total R.cuts) l (fun i => R.action.restrict (e i)) (x * y) := by
  obtain ⟨q⟩ := R.rat
  obtain ⟨D, E, deep, -⟩ := exists_deep R.nets (R.coords ·) q
  rw [Action.has_iff q (isLong_total _) deep fun _ => (small _).restrict _] at a ⊢
  have b' := (Action.has_iff q (isLong_total _) deep fun _ => (small _).restrict _).1 b
  have reg V : Tendsto (fun i => R.nets.defect V ((R.action.restrict (e i.1)).on (E i.2))) (l.curry atTop) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ window (ι × Fin 2) V, ∑ _ : ι × Fin 2, 0 by simp]
    refine tendsto_finsetSum _ fun d _ => tendsto_finsetSum _ fun ⟨i, k⟩ _ => ?_
    have pos (j : I × ℝ) := ((R.action.restrict (e j.1)).on (E j.2)).homology_nonneg (a := fun j => d + Pi.single (i, k) j) (x := R.nets.x (i, k))
      (by simpa using! R.nets.grid.isChain d 0 (i, k))
    obtain ⟨i | i, rfl⟩ := h.2 i
    · obtain ⟨V, c, le⟩ := IsBox.homology_le (R := R) (h := h) d i k
      exact squeeze_zero pos (fun _ => le (box _) (deep.torsion _)) (by simpa using (a.2 V).const_mul (c : ℝ))
    obtain ⟨V, c, le⟩ := IsBox.homology_le (R := R) (h := swap h) d i k
    exact squeeze_zero pos (fun _ => le (box _).symm (deep.torsion _)) (by simpa using (b'.2 V).const_mul (c : ℝ))
  refine ⟨fun _ => ((small _).restrict _).tors (deep.torsion _), reg, ?_⟩
  obtain ⟨U, V, W, k⟩ := R.exists_inner h
  choose D' E' tors size fub pow using fun i : I × ℝ => k (box i.1) (deep.torsion i.2) _ (Real.exp_pos (-i.2))
  have exp : Tendsto (fun i : I × ℝ => Real.exp (-i.2)) (l.curry atTop) (𝓝 0) := (tendsto_curry_iff fun _ => Real.tendsto_exp_neg_atTop_nhds_zero).2 tendsto_const_nhds
  refine (tendsto_iff_of_near fub (by simpa using ((reg V).const_mul (V : ℝ)).add exp)).1 ?_
  rw [mul_comm]
  refine b.tendsto q (isLong_total _) (p := Prod.fst) (tendsto_fst.mono_left curry_le_prod) tors
    ((tendsto_iff_of_near size (by simpa using ((a.2 U).const_mul (U : ℝ)).add exp)).2 a.3) fun t pos =>
      squeeze_zero (fun _ => sub_nonneg.2 (Coef.rk_le ..)) (fun i => pow i _) ?_
  have := (tendsto_curry_iff (L := l) (x := 0) (f := fun i : I × ℝ => 1 - (E i.2).rk (power K (t i.1))) fun i => (deep.tendsto _ (pos i)).const_sub 1).2
    (by simp [tendsto_const_nhds])
  simp only [← sum_mul, deep.len_eq]
  simpa only [mul_zero, add_zero] using (((this.const_mul _).add (a.2 W)).add (a.2 W)).const_mul (W : ℝ)

omit h [NeZero n] in
theorem _root_.SteinbergForms.Lifting.Field.range_mul_of_commute {a b : IntegralOperators K} (i : a * a = a) (c : Commute a b) : (val (a * b)).range = (val a).range ⊓ (val b).range := by
  refine le_antisymm (le_inf (IntegralOperators.range_mul a b ▸ Lin.Map.image_mono _ le_top) (c.eq ▸ IntegralOperators.range_mul b a ▸ Lin.Map.image_mono _ le_top)) fun x ⟨p, q⟩ => ?_
  obtain ⟨y, rfl⟩ := mem_range.1 p
  exact IntegralOperators.range_mul a b ▸ Lin.Map.mem_image.2 ⟨_, q, congr(val $i y)⟩

omit [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] h in
theorem Stable.extend {k : Injective f} {P} (s : (R.comap f k).Stable P) (o : ∀ i ∉ Set.range f, ∀ a, On (R.get i).sitesᶜ (P a)) :
    R.Stable fun d => P (d ∘ Prod.map f id) := fun i a b e => by
  by_cases m : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := m; exact s i (a ∘ Prod.map f id) (b ∘ Prod.map f id) fun j z => e _ (k.ne z)
  have : a ∘ Prod.map f id = b ∘ Prod.map f id := funext fun p => congrFun (e (f p.1) fun z => m ⟨_, z⟩) p.2
  exact fun _ _ _ _ => (image_le_of_on (Factor.act_mem ..) (o i m _)).trans (congrArg P this).le

variable (h) in
theorem Has.mul {P Q : I → _} (a : (R.left h).Has l P x) (b : (R.right h).Has l Q y) (s : S.Countable) (t : T.Countable) (d : Disjoint S T)
    (u : ∀ i, (R.get (f i)).sites ⊆ S) (v : ∀ i, (R.get (g i)).sites ⊆ T) (o : ∀ i a, On S (P i a)) (p : ∀ i a, On T (Q i a)) :
    R.Has l (fun i d => P i (d ∘ Prod.map f id) ⊓ Q i (d ∘ Prod.map g id)) (x * y) := by
  have st i := ((a.stable i).extend (h.2.forall.2 (Sum.forall.2 ⟨by simp, fun j _ _ => On.compl (o ..) (d.symm.mono_left (v j))⟩))).inf
    ((b.stable i).extend (h.2.forall.2 (Sum.forall.2 ⟨fun j _ _ => On.compl (p ..) (d.mono_left (u j)), by simp⟩)))
  have ex i : ∃ e₁ e₂ e, R.IsBox h e₁ e₂ e ∧ (∀ a, (val (e₁ a)).range = P i a) ∧ (∀ a, (val (e₂ a)).range = Q i a) ∧
      ∀ d, (val (e d)).range = P i (d ∘ Prod.map f id) ⊓ Q i (d ∘ Prod.map g id) := by
    choose e₁ o₁ i₁ r₁ using fun a => exists_proj_off t (On.compl (o i a) d.symm)
    choose S₁ l₁ c₁ o₁ using fun a => On.exists_countable (o₁ a)
    have c := s.union (Set.countable_iUnion c₁)
    have d₁ : Disjoint (S ∪ ⋃ a, S₁ a) T := by simpa [d, Set.subset_compl_iff_disjoint_right] using l₁
    choose e₂ o₂ i₂ r₂ using fun a => exists_proj_off c (On.compl (p i a) d₁)
    choose S₂ l₂ c₂ o₂ using fun a => On.exists_countable (o₂ a)
    have d₂ := d₁.union_right (Set.subset_compl_iff_disjoint_left.1 (Set.iUnion_subset l₂))
    have m₁ a : e₁ a ∈ onSites K (S ∪ ⋃ a, S₁ a) := On.inr (On.mono (o₁ a) (Set.subset_iUnion ..))
    have m₂ a : e₂ a ∈ onSites K (T ∪ ⋃ a, S₂ a) := On.inr (On.mono (o₂ a) (Set.subset_iUnion ..))
    have r a b : (val (e₂ b * e₁ a)).range = P i a ⊓ Q i b := by rw [range_mul_of_commute (i₂ b) (commute_of_disjoint (m₂ b) (m₁ a) d₂.symm), r₁, r₂, inf_comm]
    exact ⟨e₁, e₂, _, ⟨(a.stable i).action.cuts_of i₁ r₁, (b.stable i).action.cuts_of i₂ r₂,
      (st i).action.cuts_of (fun _ => IsIdempotentElem.mul_of_commute (commute_of_disjoint (m₂ _) (m₁ _) d₂.symm) (i₂ _) (i₁ _)) fun _ => r .., fun _ => rfl,
      _, _, c, t.union (Set.countable_iUnion c₂), d₂, fun i => (u i).trans le_sup_left, fun i => (v i).trans le_sup_left, m₁, m₂⟩, r₁, r₂, fun _ => r ..⟩
  choose e₁ e₂ e box r₁ r₂ r using ex
  obtain ⟨q⟩ := R.rat
  exact ⟨st, (Action.has_restrict q (isLong_total _) R.small (fun i => (st i).action) (fun i => (box i).both.idem) r).1 (IsBox.has box
    ((Action.has_restrict q (isLong_total _) (small _) (fun i => (a.stable i).action) (fun i => (box i).left.idem) r₁).2 a.out)
    ((Action.has_restrict q (isLong_total _) (small _) (fun i => (b.stable i).action) (fun i => (box i).right.idem) r₂).2 b.out))⟩

end Factors
end SteinbergForms.Lifting.Field
