import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.FreeSheafCover

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Products.Lat
open Summit.Model (dim)
open Roofs (Cv)

variable {P κ κ' : Type} [Divisors P] {d n₀ : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {Y Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {a h : Deg H} {w x B : ℝ}

def diagonal (M : Y.Mod H) [∀ a, IsLat Y.C (M.obj a)] (κ : Type) [Fintype κ] : Rough.Copy (Fintype.card κ) M (power M κ) where
  lim _ _ := .mk' (·.compLeft κ) fun _ _ => rfl
  comp _ _ _ _ := rfl
  hom u := u.pow κ
  app _ _ _ _ := rfl
  rank {α β _ _ a b} u _ _ := by
    let T := LinearMap.pi fun j => ∑ i, (u j i).hom ∘ₗ .proj (φ := (M.obj <| a ·)) i
    let e : (κ → ∀ j, M.obj (b j)) →ₗ[Y.Cᵐᵒᵖ] ∀ j, κ → M.obj (b j) := ⟨⟨fun v j c => v c j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have k v : (LinearMap.pi fun j => ∑ i, (u j i).hom.compLeft κ ∘ₗ .proj (φ := fun i => κ → M.obj (a i)) i) v = e fun c => T (v · c) := by ext; simp [T, e]
    refine Eq.trans (congrArg (xs · ⊥) (le_antisymm ?_ ?_)) ((relLength_map_bot_of_injective (f := e) (fun _ _ h => funext₂ fun c j => congr($h j c))
      (.pi .univ fun _ => T.range)).trans (by rw [← Submodule.pi_univ_bot, excess_pi_const]; rfl))
    · rintro _ ⟨v, rfl⟩; exact ⟨_, fun _ _ => ⟨_, rfl⟩, (k v).symm⟩
    · rintro _ ⟨w, m, rfl⟩
      choose v h using (m · trivial)
      exact ⟨fun i c => v c i, (k _).trans (congrArg e (funext h))⟩

variable [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def slot (M : Y.Mod H) (a) (z : κ × κ') : M.obj a →ₗ[Y.Cᵐᵒᵖ] κ → κ' → M.obj a := .pi fun i => .pi fun j => if (i, j) = z then .id else 0

def entry (M : Y.Mod H) (a) (z : κ × κ') : (κ → κ' → M.obj a) →ₗ[Y.Cᵐᵒᵖ] M.obj a := ⟨⟨(· z.1 z.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩

omit [Fintype κ] [Fintype κ'] in
theorem slot_apply (z : κ × κ') (v i j) : slot M a z v i j = if (i, j) = z then v else 0 := by simp only [slot, LinearMap.pi_apply]; split <;> rfl

theorem sum_slot (U : Module.End Y.Cᵐᵒᵖ (κ → κ' → M.obj a)) (v : κ → κ' → M.obj a) (i j) : ∑ z, U (slot M a z (v z.1 z.2)) i j = U v i j := by
  rw [← Finset.sum_apply, ← Finset.sum_apply, ← map_sum]; exact congrArg (U · i j) (by ext; simp [slot_apply])

theorem lim_apply (f : Rough.Copy w M M') (U v i j) : ((f.pow κ').pow κ).lim a a U v i j = ∑ z, f.lim a a (entry M a (i, j) ∘ₗ U ∘ₗ slot M a z) (v z.1 z.2) := by
  let u i k : Module.End Y.Cᵐᵒᵖ (κ' → M.obj a) := .pi fun j => ∑ l, (entry M a (i, j) ∘ₗ U ∘ₗ slot M a (k, l)) ∘ₗ .proj l
  refine (congrFun (Rough.Copy.pow_apply (f := f.pow κ') (u := u) (fun v i => funext fun j => (sum_slot U v i j).symm.trans ?_) v i) j).trans ?_
  · simp [u, entry, Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type]
    exact (Finset.sum_apply ..).trans (Finset.sum_congr rfl fun k _ => Rough.Copy.pow_apply (f := f) (u := fun j l => entry M a (i, j) ∘ₗ U ∘ₗ slot M a (k, l)) (U := u i k)
      (fun _ _ => LinearMap.sum_apply ..) (v k) j)

def carry (M : Y.Mod H) (z y : κ × κ') : power (power M κ') κ ⟶ power (power M κ') κ :=
  ⟨fun a => ModuleCat.ofHom (slot M a z ∘ₗ entry M a y), fun a b x => ModuleCat.hom_ext <| LinearMap.ext fun v => funext₂ fun i j =>
    show slot M b z (M.act a b x (v y.1 y.2)) i j = M.act a b x (slot M a z (v y.1 y.2) i j) by rw [slot_apply, slot_apply]; split <;> simp⟩

def swap (f : Rough.Copy w (power (power M κ') κ) M') : Shifted (power (power M' κ') κ) 0 := .matrix fun i k => .matrix fun j l => f.hom (still (carry M (k, l) (i, j)))

section
variable (f : Rough.Copy w (power (power M κ') κ) M') (c : Cv a) (y : κ → κ' → M'.obj a)
include c

theorem swap_apply (i j) : (swap f).app a a y i j = ∑ z, f.lim a a (slot M a z ∘ₗ entry M a (i, j)) (y z.1 z.2) := by
  rw [Fintype.sum_prod_type]
  refine (congrFun (Shifted.matrix_apply (M := power M' κ') _ y i) j).trans ((Finset.sum_apply ..).trans (Finset.sum_congr rfl fun k _ =>
    (Shifted.matrix_apply ..).trans (Finset.sum_congr rfl fun l _ => ?_)))
  have := f.app (still (carry M (k, l) (i, j))) c (c.add .zero)
  rw [add_zero, still_app] at this; exact congr($this _)

theorem sum_swap (U : κ × κ' → Module.End Y.Cᵐᵒᵖ (κ → κ' → M.obj a)) :
    ∑ z, f.lim a a (U z) ((swap f).app a a y z.1 z.2) = ∑ x, f.lim a a (∑ z, U z ∘ₗ slot M a x ∘ₗ entry M a z) (y x.1 x.2) := by
  simp only [swap_apply f c, map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => congr($(f.comp c c (slot M a x ∘ₗ entry M a z) (U z)) (y x.1 x.2)).symm)

theorem swap_swap (i j) : (swap f).app a a ((swap f).app a a y) i j = f.lim a a .id (y i j) := by
  have e (x : κ × κ') : ∑ z : κ × κ', (slot M a z ∘ₗ entry M a (i, j)) ∘ₗ slot M a x ∘ₗ entry M a z = if (i, j) = x then .id else 0 :=
    LinearMap.ext fun v => funext₂ fun k l => by by_cases e : (i, j) = x <;> simp [entry, slot_apply, e]
  rw [swap_apply f c, sum_swap f c, Finset.sum_eq_single_of_mem (i, j) (Finset.mem_univ _) fun x _ n => by rw [e, ite_eq_right n.symm]; simp, e, ite_eq_left rfl]

omit c in
def heavy [∀ a, IsLat Y.C (M.obj a)] : Rough.Copy (w * (Fintype.card κ * Fintype.card κ')) M M' :=
  haveI : ∀ b, IsLat Y.C ((power M κ').obj b) := fun b => inferInstanceAs (IsLat _ (κ' → M.obj b))
  ((diagonal M κ').trans (diagonal (power M κ') κ)).trans f

theorem lim_swap [∀ a, IsLat Y.C (M.obj a)] {p : Module.End Y.Cᵐᵒᵖ (κ → κ' → M.obj a)} (e : ∀ i j, f.lim a a p (y i j) = y i j) :
    (((heavy f).pow κ').pow κ).lim a a p ((swap f).app a a y) = (swap f).app a a y := funext₂ fun i j => by
  rw [lim_apply, swap_apply f c y i j]
  refine (sum_swap f c y fun z => ((entry M a (i, j) ∘ₗ p ∘ₗ slot M a z).compLeft κ').compLeft κ).trans (Finset.sum_congr rfl fun x _ => ?_)
  conv_rhs => rw [← e, ← LinearMap.comp_apply, ← f.comp c c]
  refine congrArg (f.lim a a · (y x.1 x.2)) (LinearMap.ext fun v => funext₂ fun k l => ?_)
  by_cases e : (k, l) = x <;> simp [entry, slot_apply, e, sum_slot]

omit c in
theorem row_swap (u : Shifted M' h) : (((((u.pow κ').pow κ).comp (swap f)).cast (add_zero h)).map ⊤).1 a =
    (Submodule.pi .univ fun _ : κ => .pi .univ fun _ : κ' => (u.map ⊤).1 a).map ((swap f).app a a) := by
  obtain ⟨b, rfl⟩ : ∃ b, b + h = a := ⟨_, sub_add_cancel ..⟩
  generalize swap f = σ
  rw [Shifted.map_apply _ rfl, Shifted.map_apply _ rfl]
  refine le_antisymm (fun _ ⟨v, _, e⟩ => ⟨fun i j => u.app _ _ (v i j), fun i _ j _ => ⟨v i j, trivial, rfl⟩, e⟩) ?_
  rintro _ ⟨y, m, rfl⟩
  choose v _ e using fun i j => m i trivial j trivial
  exact ⟨v, trivial, congrArg (σ.app _ _) (funext₂ e)⟩

theorem le_swap [∀ a, IsLat Y'.C (M'.obj a)] {G : Submodule Y'.Cᵐᵒᵖ (M'.obj a)} (e : ∀ y ∈ G, f.lim a a .id y = y) :
    Fintype.card κ * (Fintype.card κ' * xs G ⊥) ≤ xs ((Submodule.pi .univ fun _ : κ => .pi .univ fun _ : κ' => G).map ((swap f).app a a)) ⊥ := by
  rw [← excess_pi_const, ← excess_pi_const, Submodule.pi_univ_bot, Submodule.pi_univ_bot]
  exact (relLength_map_le₂ (V := κ → κ' → M'.obj a) ((swap f).app a a) _ ⊥).trans' (relLength_mono₂ (V := κ → κ' → M'.obj a)
    (fun y m => ⟨_, ⟨y, m, rfl⟩, funext₂ fun i j => (swap_swap f c y i j).trans (e _ (m i trivial j trivial))⟩) (Submodule.map_bot _).le)

end

variable (κ κ') in
structure Cover (n₀ : ℕ) (M : Y.Mod H) (h : Deg H) where
  Y' : X.Over
  M' : Y'.Mod H
  w : ℝ
  copy : Rough.Copy w M M'
  pos : 0 < w
  keeps : copy.Keeps n₀
  isSheaf : Rough.IsSheaf M'
  π : Shifted (power (power M' κ') κ) h

structure Cover.Fits (L : Cover κ κ' n₀ M h) (B : ℝ) (N : GradedSubmodules (power (power M κ') κ)) (a : Deg H) (x : ℝ) : Prop where
  light : IsLight M L.M' L.w B
  lies {p : Module.End Y.Cᵐᵒᵖ (κ → κ' → M.obj a)} : (∀ v ∈ N.1 a, p v = v) → ∀ y ∈ (L.π.map ⊤).1 a, ((L.copy.pow κ').pow κ).lim a a p y = y
  large : L.w * x ≤ xs ((L.π.map ⊤).1 a) ⊥

def Cover.none (E : Y.Sheaf H) : Cover κ κ' n₀ E.M h := ⟨Y, E.M, 1, ⟨fun _ _ => .id _, fun _ _ _ _ => rfl, fun _ _ _ => (one_mul _).symm, id, fun _ _ _ _ => rfl⟩, one_pos,
  fun _ _ _ _ _ _ => rfl, ⟨E.plain, E.regular, fun _ p => (eventually_mem_nhdsWithin.and 
    (E.eventually_kernels (a := Tests.Space.polar H) (v := Tests.Space.polar H) H.2 H.2 p)).exists⟩, 0, by simp⟩

theorem fits_none (E : Y.Sheaf H) {N : GradedSubmodules (power (power E.M κ') κ)} (z : 0 ≤ B) (l : x ≤ 0) : (Cover.none (n₀ := n₀) (h := h) E).Fits B N a x := by
  have light : IsLight E.M E.M 1 B := ⟨fun c => (le_add_of_nonneg_right (mul_nonneg z (Model.dim_nonneg.trans_eq (vol_eq (X := X) c).symm))).trans (one_mul _).ge,
    fun {_ _ _ δ} _ _ _ k => (k.anti (E.finite _) (Cv.smul (a := Tests.Space.polar H) H.2 δ).is).mono (one_mul _).ge⟩
  refine ⟨light, fun _ y ⟨_, _, e⟩ => ?_, (one_mul x).trans_le (l.trans (relLength_nonneg ..))⟩
  rw [← show 0 = y from e, map_zero]

theorem keeps_heavy_of_keeps [∀ a, IsLat Y.C (M.obj a)] {f : Rough.Copy w (power (power M κ') κ) M'} (k : f.Keeps n₀) : (heavy f).Keeps n₀ := fun a b φ p q l => by
  have := k p q l
  generalize Transport.fixed Y _ = s, Transport.fixed Y' _ = t at this ⊢
  exact this

theorem exists_cover_fits [∀ a, IsLat Y.C (M.obj a)] {N : GradedSubmodules (power (power M κ') κ)}
    (f : Rough.Copy 2 (power (power M κ') κ) M') (u : Shifted M' h) (keeps : f.Keeps n₀) (sheaf : Rough.IsSheaf M') (c : Cv a)
    (pos : (0 : ℝ) < Fintype.card κ * Fintype.card κ') (light : IsLight (power (power M κ') κ) M' 2 (Fintype.card κ * Fintype.card κ' * B))
    (lies : ∀ p : Module.End Y.Cᵐᵒᵖ (κ → κ' → M.obj a), (∀ v ∈ N.1 a, p v = v) → ∀ y ∈ (u.map ⊤).1 a, f.lim a a p y = y) (large : 2 * x ≤ xs ((u.map ⊤).1 a) ⊥) :
    ∃ L : Cover κ κ' n₀ M h, L.Fits B N a x := by
  have := sheaf.plain.space
  have row := row_swap (a := a) f u
  replace light : IsLight M M' (2 * (Fintype.card κ * Fintype.card κ')) B := ⟨fun c => (light.size c).trans_eq (by rw [dim_power, dim_power]; ring),
    fun p q z k => (light.kernels p q z (kernels_power κ (kernels_power κ' k))).mono (le_of_eq (by ring))⟩
  generalize (((u.pow κ').pow κ).comp (swap f)).cast (add_zero h) = π at row
  have one {p : Module.End Y.Cᵐᵒᵖ (κ → κ' → M.obj a)} (e : ∀ v ∈ N.1 a, p v = v) : ∀ y ∈ (π.map ⊤).1 a, (((heavy f).pow κ').pow κ).lim a a p y = y := by
    have := fun y => lim_swap f c y (p := p)
    generalize (swap f).app a a = σ at row this
    generalize (((heavy f).pow κ').pow κ).lim a a p = q at this ⊢
    rw [row]; rintro _ ⟨y, m, rfl⟩; exact this y fun i j => lies p e _ (m i trivial j trivial)
  have two : 2 * (Fintype.card κ * Fintype.card κ') * x ≤ xs ((π.map ⊤).1 a) ⊥ := by
    rw [row]; linarith only [le_swap f c (lies .id fun _ _ => rfl), mul_le_mul_of_nonneg_left large pos.le]
  replace keeps := keeps_heavy_of_keeps keeps
  generalize heavy f = k at one keeps
  exact ⟨⟨_, M', _, k, mul_pos two_pos pos, keeps, sheaf, π⟩, light, one, two⟩

theorem Site.Lies.fix {S : Site n₀ M fun _ : Unit => h} {N} (l : S.Lies N a) (c : Cv a) (p : Module.End Y.Cᵐᵒᵖ (M.obj a)) (e : ∀ v ∈ N.1 a, p v = v) (y)
    (m : y ∈ (S.roof ()).1 a) : S.copy.lim a a p y = y := by
  have := l a (p - .id) (fun v m => sub_eq_zero.2 (e v m)) m
  rw [map_sub, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, S.corner_apply c] at this
  obtain ⟨_, -, rfl⟩ := m; exact this

theorem exists_fits (E : Y.Sheaf H) {N : GradedSubmodules (power (power E.M κ') κ)} (c : Cv a) (z : 0 ≤ B) (l : x ≤ dim (power (power E.M κ') κ) a)
    (k : (0 : ℝ) < Fintype.card κ * Fintype.card κ' → ∃ S : Site n₀ (power (power E.M κ') κ) fun _ : Unit => h, S.E.IsLike (many (many E κ') κ) ∧
      S.F.IsFree (2 * (Fintype.card κ * Fintype.card κ' * B)) ∧ S.Lies N a ∧ 2 * x ≤ xs ((S.roof ()).1 a) ⊥) : ∃ L : Cover κ κ' n₀ E.M h, L.Fits B N a x := by
  obtain e | pos := (show (0 : ℝ) ≤ Fintype.card κ * Fintype.card κ' by positivity).eq_or_lt
  · rw [dim_power, dim_power, ← mul_assoc, ← e, zero_mul] at l
    exact ⟨_, fits_none E z l⟩
  obtain ⟨S, like, free, lies, large⟩ := k pos
  exact exists_cover_fits S.copy (S.gen ()) S.keeps S.isSheaf c pos (Site.isLight (M := many (many E κ') κ) like free le_rfl) (lies.fix c) large

end FormsAsCovers.Summit.Products.Bridges
