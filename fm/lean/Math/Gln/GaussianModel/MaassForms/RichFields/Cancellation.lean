import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι κ : Type} [Finite ι] [Finite κ] {S T A : Set Site} {E' E F' F : Ω.Sub Unit} {X Y : Ω.Sub κ}

structure Cancel (S : Set Site) (E' E : Ω.Sub Unit) where
  n : ℕ
  ψ : Ω.Map Unit (Fin n)
  Q : Ω.Sub Unit
  new : Set Site
  countable : new.Countable
  disjoint : Disjoint S new
  le : E' ≤ E
  on_bot : On S E'
  on_top : On S E
  on_Q : On new Q
  on_ψ : On (S ∪ new) ψ.graph
  injective : ψ.preimage (E'.pow _) = ⊥
  range : ψ.range ⊔ E'.pow _ = (E' ⊔ E ⊓ Q).pow _

namespace Cancel
variable (c : Cancel S E' E) {P : Class Ω}

def In (P : Class Ω) : Prop := P c.ψ.graph ∧ P c.Q

theorem In.mono {c : Cancel S E' E} {P' : Class Ω} (h : c.In P) (l : P ≤ P') : c.In P' := ⟨l h.1, l h.2⟩
theorem in_on : c.In (On (S ∪ c.new)) := ⟨c.on_ψ, On.inr c.on_Q⟩

def along (κ : Type) [Finite κ] : Ω.Map κ (κ × Fin c.n) := (c.ψ.right κ).comp (.ofMat (.pull Prod.fst))

@[simp] theorem along_apply (y) : c.along κ y = fun p => c.ψ (fun _ => y p.1) p.2 := by simp [along]

theorem In.along {c : Cancel S E' E} (h : c.In P) : P.HasMap (c.along κ) := (Class.HasMap.right h.1).comp (.ofMat _)

def down (X : Ω.Sub κ) : Ω.Sub κ := (c.along κ).preimage ((X ⊔ E'.pow κ).left _)

theorem mem_down {y} : y ∈ c.down X ↔ ∀ a, (fun i => c.ψ (fun _ => y i) a) ∈ X ⊔ E'.pow κ := by simp [down]

theorem In.down {c : Cancel S E' E} (h : c.In P) (e : P E') (x : P X) : P (c.down X) := h.along.preimage (by in_class)

theorem on_down (x : On T X) : On (S ∪ c.new ∪ T) (c.down X) :=
  In.down ⟨On.inl c.on_ψ, On.inl c.in_on.2⟩ (On.inl (On.inl c.on_bot)) (On.inr x)

theorem on_down_of_subset (x : On T X) (s : S ⊆ T) (n : c.new ⊆ T) : On T (c.down X) := On.mono (c.on_down x) (by simp [s, n])

theorem off_new {X : Ω.Sub ι} (x : On S X) : On c.newᶜ X := On.compl x c.disjoint.symm

@[gcongr] theorem down_mono (l : X ≤ Y) : c.down X ≤ c.down Y := by unfold down; gcongr

@[fun_prop] theorem continuous_down : Continuous (c.down (κ := κ)) := by unfold down; fun_prop

@[simp] theorem down_sup_kernel (X : Ω.Sub κ) : c.down (X ⊔ E'.pow κ) = c.down X := by simp [down]
@[simp] theorem down_top : c.down (⊤ : Ω.Sub κ) = ⊤ := by simp [down]

@[simp] theorem down_bot : c.down (⊥ : Ω.Sub κ) = ⊥ := bot_unique fun y m => funext fun i => by
  simp only [mem_down, bot_sup_eq, mem_pow] at m
  exact congrFun (c.injective.le (a := _) (Lin.Map.mem_preimage.2 (mem_pow.2 fun a => m a i))) ()

@[simp] theorem down_kernel : c.down (E'.pow κ) = ⊥ := by simpa using c.down_sup_kernel (κ := κ) ⊥

@[simp] theorem down_source : c.down (E.pow κ) = ⊤ := top_unique fun y _ => c.mem_down.2 fun a => le_sup_left (a := E.pow κ) <| mem_pow.2 fun i =>
  sup_le c.le inf_le_left (mem_pow.1 ((le_sup_left.trans c.range.le) (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)) a)

theorem down_inf (l : E'.pow κ ≤ X) (Y) : c.down (X ⊓ Y) = c.down X ⊓ c.down Y := by
  rw [down, inf_sup_assoc_of_le _ l, left_inf, Lin.Map.preimage_inf, down, down, sup_eq_left.2 l]

theorem down_comap (l : E'.pow κ ≤ X) (f : Mat ι κ) : c.down (X.comap f) = (c.down X).comap f := by
  ext y; simp only [mem_comap, mem_down, sup_eq_left.2 l, sup_eq_left.2 ((pow_le_comap _ f).trans (comap_mono f l))]
  refine forall_congr' fun a => Eq.to_iff (congrArg _ (funext fun i => ?_))
  exact f.app_natural (.mk' (fun m => c.ψ (fun _ => m) a) fun m m' => congrFun (map_add c.ψ (fun _ => m) fun _ => m') a) y i

@[simp] theorem down_inf_source (X : Ω.Sub κ) : c.down (X ⊓ E.pow κ) = c.down X := by rw [inf_comm, c.down_inf (pow_mono c.le)]; simp

theorem range_along : (c.along κ).range ⊔ E'.pow _ = (E' ⊔ E ⊓ c.Q).pow _ := by
  have : (Lin.Map.ofMat (.pull Prod.fst) : Ω.Map κ (κ × Unit)).image ⊤ = (⊤ : Ω.Sub Unit).right κ := by
    ext x; simpa using ⟨fun k => x (k, ()), rfl⟩
  rw [along, Lin.Map.range, Lin.Map.image_comp, this, Lin.Map.image_right, ← pow_right, ← right_sup, c.range, pow_right]

theorem scale : c.n * rk c.Q * (rk E - rk E') = 1 := by
  have h := c.ψ.rk_preimage (E'.pow _)
  have r := rk_sup_inf_pow (On.indep c.on_top c.on_Q c.disjoint) (On.indep c.on_bot c.on_Q c.disjoint) c.le
  rw [pow_unit] at r
  simp [c.injective, exc, c.range, r] at h; linarith

include c in
theorem pos : 0 < rk E - rk E' := pos_of_mul_pos_right (c.scale ▸ one_pos) (mul_nonneg (by simp) (by simp))

theorem rk_down (x : On c.newᶜ X) : rk (c.down X) = exc (X ⊓ E.pow κ) (E'.pow κ) / (rk E - rk E') := by
  have e := c.off_new c.on_top; have e' := c.off_new c.on_bot
  have l : E'.pow κ ≤ E.pow κ := pow_mono c.le
  have r {Z : Ω.Sub κ} (z : On c.newᶜ Z) := rk_sup_inf_pow (On.indep_compl c.on_Q z).symm (On.indep_compl c.on_Q ((On _).pow e')).symm
  rw [← c.down_inf_source, down, Lin.Map.rk_preimage, exc.eq_1 _ (E'.pow κ)]
  have z : On c.newᶜ (X ⊓ E.pow κ ⊔ E'.pow κ) := by in_class
  have lo : E'.pow κ ≤ X ⊓ E.pow κ ⊔ E'.pow κ := le_sup_right
  have hi : X ⊓ E.pow κ ⊔ E'.pow κ ≤ E.pow κ := sup_le inf_le_right l
  generalize X ⊓ E.pow κ ⊔ E'.pow κ = Z at *
  have : exc (c.along κ).range (Z.left _) = exc (((E' ⊔ E ⊓ c.Q).pow κ).left (Fin c.n)) (Z.left _) := by
    rw [pow_left, ← range_along, exc, exc, sup_assoc, ← pow_left, ← left_sup, sup_eq_right.2 lo]
  rw [this, excess_left₂, excess_eq_rank_sub_rank_inf₂, pow_sup, pow_inf, sup_inf_assoc_of_le _ lo, inf_right_comm, inf_eq_right.2 hi, r z lo, r ((On _).pow e) l,
    eq_div_iff c.pos.ne']
  simp only [rk_pow, Nat.card_fin]
  linear_combination (rk Z - Nat.card κ * rk E) * c.scale

theorem rk_down_of_le (x : On c.newᶜ X) (lo : E'.pow κ ≤ X) (hi : X ≤ E.pow κ) : rk (c.down X) = (rk X - Nat.card κ * rk E') / (rk E - rk E') := by
  rw [c.rk_down x, inf_eq_left.2 hi, excess_of_ge₂ lo, rk_pow]

theorem excess_down (x : On c.newᶜ X) (y : On c.newᶜ Y) : exc (c.down X) (c.down Y) = exc (X ⊓ E.pow κ) (Y ⊔ E'.pow κ) / (rk E - rk E') := by
  have e' := c.off_new c.on_bot
  rw [excess_eq_rank_sub_rank_inf₂, ← c.down_sup_kernel Y, inf_comm, ← c.down_inf le_sup_right, c.rk_down x, c.rk_down (by in_class)]
  simp only [excess_eq_rank_sub_rank_inf₂, show (Y ⊔ E'.pow κ) ⊓ X ⊓ E.pow κ = X ⊓ E.pow κ ⊓ (Y ⊔ E'.pow κ) by ac_rfl,
    show X ⊓ E.pow κ ⊓ (Y ⊔ E'.pow κ) ⊓ E'.pow κ = X ⊓ E.pow κ ⊓ E'.pow κ by order]
  ring

theorem down_le_iff (x : On c.newᶜ X) (y : On c.newᶜ Y) : c.down X ≤ c.down Y ↔ X ⊓ E.pow κ ≤ Y ⊔ E'.pow κ := by
  rw [← excess_eq_zero₂, c.excess_down x y]; simp [c.pos.ne']

theorem excess_down_eq_div (x : On c.newᶜ X) (y : On c.newᶜ Y) :
    exc (c.down X) (c.down Y) = exc (X ⊓ E.pow κ ⊔ E'.pow κ) (Y ⊓ E.pow κ ⊔ E'.pow κ) / (rk E - rk E') := by
  have : exc (X ⊓ E.pow κ ⊔ E'.pow κ) (Y ⊓ E.pow κ ⊔ E'.pow κ) = exc (X ⊓ E.pow κ) (Y ⊓ E.pow κ ⊔ E'.pow κ) := by
    unfold exc; congr 2; order
  rw [c.excess_down x y, this, inf_comm Y, inf_sup_assoc_of_le _ (pow_mono c.le), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_right_idem]

theorem dist_down (x : On c.newᶜ X) (y : On c.newᶜ Y) :
    dist (c.down X) (c.down Y) = dist (X ⊓ E.pow κ ⊔ E'.pow κ) (Y ⊓ E.pow κ ⊔ E'.pow κ) / (rk E - rk E') := by
  rw [dist_eq_excess_add_excess, c.excess_down_eq_div x y, c.excess_down_eq_div y x, dist_eq_excess_add_excess, add_div]

theorem excess_down_le (x : On c.newᶜ X) (y : On c.newᶜ Y) : exc (c.down X) (c.down Y) ≤ exc X Y / (rk E - rk E') := by
  have := c.pos; grw [c.excess_down_eq_div x y, excess_sup_right_le, excess_inf_right_le]

theorem dist_down_le (x : On c.newᶜ X) (y : On c.newᶜ Y) : dist (c.down X) (c.down Y) ≤ dist X Y / (rk E - rk E') := by
  grw [dist_eq_excess_add_excess, c.excess_down_le x y, c.excess_down_le y x, dist_eq_excess_add_excess, add_div]

theorem down_sup (x : On c.newᶜ X) (y : On c.newᶜ Y) (l : X ≤ E.pow κ) : c.down (X ⊔ Y) = c.down X ⊔ c.down Y := by
  have le := c.down_mono (le_sup_right (a := X) (b := Y))
  refine (eq_of_le_of_rk_le (sup_le (c.down_mono le_sup_left) le) ?_).symm
  have : exc (c.down (X ⊔ Y)) (c.down Y) = exc (c.down X) (c.down Y) := by
    rw [c.excess_down x y, c.excess_down ((On _).sup x y) y, sup_inf_assoc_of_le _ l]; unfold exc; congr 3; order
  rw [excess_of_ge₂ le, exc] at this; linarith

theorem down_map (x : On c.newᶜ X) (l : X ≤ E.pow κ) (f : Mat κ ι) : c.down (X.map f) = (c.down X).map f := by
  have e' := c.off_new c.on_bot
  have le : (c.down X).map f ≤ c.down (X.map f) := by
    rw [map_le_iff, ← c.down_sup_kernel (X.map f), ← c.down_comap le_sup_right]; exact c.down_mono (map_le_iff.1 le_sup_left)
  refine (eq_of_le_of_rk_le le (le_of_eq ?_)).symm
  have H (X : Ω.Sub κ) (Y) : exc (X.map f) Y = exc X (Y.comap f) := by
    have := rk_exact f (X ⊓ Y.comap f)
    rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]
  rw [c.rk_down ((On _).map x), inf_eq_left.2 (map_le_iff.2 (l.trans (pow_le_comap _ f))), H, ← excess_bot₂ (map f _), H, ← c.down_kernel,
    ← c.down_comap le_rfl, c.excess_down x (by in_class), inf_eq_left.2 l, sup_eq_left.2 (pow_le_comap _ f)]

private theorem off (y : On (S ∪ c.new)ᶜ Y) : On c.newᶜ Y := On.mono y (by simp)

theorem down_off (y : On (S ∪ c.new)ᶜ Y) : c.down Y = Y := by
  have i {Z : Ω.Sub Unit} (z : On S Z) : Indep Y Z := (On.indep_compl (On.inl z) y).symm
  refine (eq_of_le_of_rk_le (fun v m => ?_) (le_of_eq ?_)).symm
  · have := (tens_map (On.indep_compl c.on_ψ y).symm .fst).le (a := _) (show (fun p => v p.1) ∈ _ by simpa)
    obtain ⟨w, t, e⟩ := mem_map.1 this
    simp only [mem_tens, Lin.Map.mem_graph] at t
    replace e (k) : (fun _ => v k) = fun u => w (k, .inl u) := funext fun u => by simpa using (congrFun e (k, u)).symm
    exact c.mem_down.2 fun a => le_sup_left (a := Y) (by simpa only [e, t.2] using t.1 (.inr a))
  · rw [c.rk_down (c.off y), excess_eq_rank_sub_rank_inf₂, inf_assoc, ← pow_inf, inf_eq_right.2 c.le, rk_inf_pow (i c.on_top), rk_inf_pow (i c.on_bot),
      ← mul_sub, mul_div_cancel_right₀ _ c.pos.ne']

theorem excess_down_left_eq_div (x : On c.newᶜ X) (y : On (S ∪ c.new)ᶜ Y) : exc (c.down X) Y = exc (X ⊓ E.pow κ) (Y ⊔ E'.pow κ) / (rk E - rk E') := by
  rw [← c.excess_down x (c.off y), c.down_off y]

theorem excess_down_right_eq_div (y : On (S ∪ c.new)ᶜ Y) (x : On c.newᶜ X) : exc Y (c.down X) = exc (Y ⊓ E.pow κ) (X ⊔ E'.pow κ) / (rk E - rk E') := by
  rw [← c.excess_down (c.off y) x, c.down_off y]

theorem dist_down_off (x : On c.newᶜ X) (y : On (S ∪ c.new)ᶜ Y) :
    dist (c.down X) Y = dist (X ⊓ E.pow κ ⊔ E'.pow κ) (Y ⊓ E.pow κ ⊔ E'.pow κ) / (rk E - rk E') := by
  rw [← c.dist_down x (c.off y), c.down_off y]

theorem down_sup_off (x : On c.newᶜ X) (y : On (S ∪ c.new)ᶜ Y) (l : X ≤ E.pow κ) : c.down (X ⊔ Y) = c.down X ⊔ Y := by
  rw [c.down_sup x (c.off y) l, c.down_off y]

theorem down_inf_off (y : On (S ∪ c.new)ᶜ Y) (l : E'.pow κ ≤ X) : c.down (X ⊓ Y) = c.down X ⊓ Y := by rw [c.down_inf l, c.down_off y]

theorem excess_down_down_eq_div_mul (d : Cancel T F' F) (h : Disjoint (S ∪ c.new) (T ∪ d.new)) (x : On c.newᶜ X) (x' : On (T ∪ d.new)ᶜ X)
    (y : On d.newᶜ Y) (y' : On (S ∪ c.new)ᶜ Y) :
    exc (c.down X) (d.down Y) = exc (X ⊓ E.pow κ ⊓ F.pow κ) (Y ⊓ F.pow κ ⊔ E'.pow κ ⊔ F'.pow κ) / ((rk E - rk E') * (rk F - rk F')) := by
  have e : On (T ∪ d.new)ᶜ E := On.compl (On.inl c.on_top) h.symm
  have e' : On (T ∪ d.new)ᶜ E' := On.compl (On.inl c.on_bot) h.symm
  have f := d.off_new d.on_top; have e'' := d.off e'
  have s := Set.union_subset_iff.1 h.subset_compl_left
  rw [c.excess_down_left_eq_div x (d.on_down_of_subset y' s.1 s.2), ← d.down_inf_source, ← d.down_sup_off (by in_class) ((On _).pow e') inf_le_right,
    d.excess_down_right_eq_div (by in_class) (by in_class), div_div, mul_comm]

theorem pHom_down (φ : PHom P Ω) (h : c.In P) (e : P E') (x : P X) (fix : φ c.ψ.graph = c.ψ.graph) (fix' : φ E' = E') : φ (c.down X) = c.down (φ X) := by
  have m : P.HasMap c.ψ := h.1
  rw [down, φ.map_preimage h.along (by in_class)]
  simp (disch := first | exact m | exact m.right | exact .ofMat _ | (intros; in_class)) [down, along, φ.onMap_eq_self m fix, fix']

theorem perm_down {g : Perm Site} (f : ∀ s ∈ S ∪ c.new, g s = s) (X : Ω.Sub κ) : perm g (c.down X) = c.down (perm g X) :=
  c.pHom_down ((perm g : Emb Ω Ω).toPHom ⊤) ⟨trivial, trivial⟩ trivial trivial (On.fixed c.on_ψ f) (On.fixed (On.inl c.on_bot) f)

theorem mem_of_down {k : SubField Ω} (h : c.In k.toClass) (e : k E') (x : On c.newᶜ X) (m : k (c.down X)) : k (X ⊓ E.pow κ ⊔ E'.pow κ) := by
  have o := c.off_new c.on_top; have o' := c.off_new c.on_bot; have s := c.scale
  have : NeZero c.n := ⟨fun z => by simp [z] at s⟩
  have z : On c.newᶜ (X ⊓ E.pow κ ⊔ E'.pow κ) := by in_class
  have lo : E'.pow κ ≤ X ⊓ E.pow κ ⊔ E'.pow κ := le_sup_right
  have hi : X ⊓ E.pow κ ⊔ E'.pow κ ≤ E.pow κ := sup_le inf_le_right (pow_mono c.le)
  rw [← c.down_inf_source, down] at m
  generalize X ⊓ E.pow κ ⊔ E'.pow κ = Z at *
  refine k.copious.of_inf_pow (On.indep_compl c.on_Q z).symm (fun z => by simp [z] at s) ?_
  replace m := k.sup (k.pow e) (h.along.image m)
  rw [Lin.Map.image_preimage, ← sup_inf_assoc_of_le _ ((pow_left ..).ge.trans (left_mono lo)), sup_comm, range_along, ← pow_left, ← left_inf] at m
  convert k.inf (k.comap (f := .pull Prod.fst) m) (k.pow h.2) using 1
  rw [show ∀ Z : Ω.Sub κ, (Z.left (Fin c.n)).comap (.pull Prod.fst) = Z from fun _ => by ext; simp, pow_sup, pow_inf]; order

@[simps n new] def transport (φ : PHom P Ω') (g : Perm Site) (h : c.In P) (e' : P E') (e : P E)
    (o : ∀ {ι : Type} [Finite ι] {S} {X : Ω.Sub ι}, P X → On S X → On (g '' S) (φ X)) {F' F : Ω'.Sub Unit} (s : g '' S = T) (f' : φ E' = F') (f : φ E = F) :
    Cancel T F' F where
  n := c.n
  ψ := φ.onMap c.ψ
  Q := φ c.Q
  new := g '' c.new
  countable := c.countable.image g
  disjoint := s ▸ (Set.disjoint_image_iff g.injective).2 c.disjoint
  le := f ▸ f' ▸ φ.mono e' e c.le
  on_bot := s ▸ f' ▸ o e' c.on_bot
  on_top := s ▸ f ▸ o e c.on_top
  on_Q := o h.2 c.on_Q
  on_ψ := by rw [φ.graph_onMap h.1, ← s, ← Set.image_union]; exact o h.1 c.on_ψ
  injective := by rw [← f', ← φ.map_pow e', ← φ.map_preimage h.1 (P.pow e'), c.injective, φ.map_bot]
  range := by
    have m : P.HasMap c.ψ := h.1
    have q := h.2; have r := m.image P.top
    simpa (disch := (intros; in_class)) [f, f', φ.map_image m P.top] using congr(φ $c.range)

theorem transport_down (φ : PHom P Ω') (g h e' e o) {F' F : Ω'.Sub Unit} (s : _ = T) (f' : _ = F') (f : _ = F) (x : P X) :
    (c.transport φ g h e' e @o s f' f).down (φ X) = φ (c.down X) := by
  have m : P.HasMap c.ψ := h.1
  rw [down.eq_1 c, φ.map_preimage h.along (by in_class), φ.map_left (by in_class), φ.map_sup x (P.pow e'), φ.map_pow e', along,
    φ.onMap_comp m.right (.ofMat _), φ.onMap_right m, φ.onMap_ofMat]
  subst f'; rfl

def map (σ : SitedFieldEmbedding Ω Ω') : Cancel S (σ E') (σ E) :=
  c.transport (σ.toPHom ⊤) 1 ⟨trivial, trivial⟩ trivial trivial (by simp) (by simp) rfl rfl

@[simp] theorem map_new (σ : SitedFieldEmbedding Ω Ω') : (c.map σ).new = c.new := Set.image_id _
@[simp] theorem map_down (σ : SitedFieldEmbedding Ω Ω') (X : Ω.Sub κ) : σ (c.down X) = (c.map σ).down (σ X) :=
  (c.transport_down (σ.toPHom ⊤) _ _ _ _ _ _ _ _ (X := X) trivial).symm

def copy (g : Perm Site) (s : g '' S = T) (f' : perm g E' = F') (f : perm g E = F) : Cancel T F' F :=
  c.transport ((perm g : Emb Ω Ω).toPHom ⊤) g ⟨trivial, trivial⟩ trivial trivial (by simp) s f' f

@[simp] theorem copy_new (g) (s : _ = T) (f' : _ = F') (f : _ = F) : (c.copy g s f' f).new = g '' c.new := rfl
theorem copy_down (g) (s : _ = T) (f' : _ = F') (f : _ = F) (X : Ω.Sub κ) : (c.copy g s f' f).down (perm g X) = perm g (c.down X) :=
  c.transport_down ((perm g : Emb Ω Ω).toPHom ⊤) _ _ _ _ _ _ _ _ (X := X) trivial

theorem In.copy {c : Cancel S E' E} {k : SubField Ω} (h : c.In k.toClass) (g) (s : _ = T) (f' : _ = F') (f : _ = F) : (c.copy g s f' f).In k.toClass :=
  ⟨show k ((perm g : Emb Ω Ω).onMap c.ψ).graph by rw [← Hom.map_graph]; exact k.perm_mem g h.1, k.perm_mem g h.2⟩

end Cancel

variable [Complete Ω] {k : SubField Ω}

theorem _root_.GaussianFoundations.Galois.SubField.Rich.exists_cancel (h : k.Rich) (e' : old k E') (e : k E) (l : E' < E) (cS : S.Countable)
    (o' : On S E') (o : On S E) (cA : A.Countable) : ∃ c : Cancel S E' E, c.In k.toClass ∧ Disjoint c.new A := by
  obtain ⟨U, u, -, z, s, r⟩ := h.exists_compl_in e' e
  rw [inf_eq_left.2 l.le] at s
  have p : 0 < rk U := by simpa [r, excess_of_ge₂ l.le] using rk_strictMono l
  obtain ⟨n, big⟩ := exists_nat_gt (1 / rk U); rw [div_lt_iff₀ p] at big
  obtain ⟨R, cR, oU⟩ := exists_on U
  obtain ⟨Q, q, f, rQ⟩ := h.ample.exists_rk (cS.union cR) (t := (n * rk U)⁻¹) (by positivity) (inv_le_one_of_one_le₀ big.le)
  have i : Indep U Q := On.indep_compl (On.inr oU) f
  obtain ⟨ψ, m, ker, ran⟩ := h.exists_map (E := (⊥ : Ω.Sub Unit)) (F := (U ⊓ Q).pow (Fin n)) k.bot (by in_class)
    (by rw [rk_pow, i.rk_inf, rQ, Nat.card_fin, ← mul_assoc, mul_inv_cancel₀ (by linarith)]; simp)
  obtain ⟨T, cT, d, oψ⟩ := exists_on_union S ψ.graph
  obtain ⟨T', sub, cT', oQ⟩ := On.exists_countable f
  let c : Cancel S E' E := ⟨n, ψ, Q, T ∪ T', cT.union cT', d.union_right (Set.disjoint_right.2 fun _ t s => sub t (.inl s)), l.le, o', o, On.inr oQ,
    On.mono oψ (by gcongr; simp), bot_unique (ker ▸ ψ.image_le_iff.1 (by rw [ψ.image_preimage, ran, ← pow_inf, inf_comm, ← inf_assoc, z]; simp)), by
      rw [ran, ← pow_sup, ← s, (On.indep_compl (On.inl o') f).sup_inf i]; congr 1; order⟩
  obtain ⟨g, fix, off⟩ := exists_copy cS c.countable cA c.disjoint
  exact ⟨c.copy g (Site.image_of_fix fix) (On.fixed o' fix) (On.fixed o fix), Cancel.In.copy (c := c) ⟨m, q⟩ .., off.symm⟩

theorem exists_cancel [IsRich Ω] (l : E' < E) (cS : S.Countable) (o' : On S E') (o : On S E) (cA : A.Countable) :
    ∃ c : Cancel S E' E, Disjoint c.new A :=
  (rich_top.exists_cancel auxiliaryOperator_top trivial l cS o' o cA).imp fun _ => And.right

end Maass
