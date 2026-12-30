import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.LevelSubmodule
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.RingLevels

noncomputable section

namespace SteinbergForms.Lifting.Spread
open CategoryTheory Limits RamanujanBound Degrees Finset Scheme Exp
open BigLength (finite)
open scoped NNRat

variable {n W H : ℕ} [NeZero n] {Y : Scheme n} {R : Type} [Ring R] {M N : Y.nets.Mod (ModuleCat.{0} R)} {v w : Weight} {a b : Fin 2 → ℕ} {s : Y.B}

theorem hom_weight (a b) : Y.forms.hom (weight a) (weight b) = Y.nets.hom a b := by
  refine le_antisymm (fun s m => ?_) fun s m => ?_ <;> obtain rfl | ⟨d, e, k⟩ := Forms.hom_cases m <;> try exact zero_mem _
  · obtain ⟨c, rfl⟩ := exists_add_of_le (show a ≤ b from fun k => Nat.cast_le.1 (le_self_add.trans congr($e k).le))
    exact Forms.mem_hom (d := c) ((Y.forms.hom_eq (map_add ..).symm).le m)
  · exact Forms.mem_hom (A := Y.forms) k (by simp [← e])

variable (N w) in
def maps : Submodule R (∀ b, Y.forms.hom w (weight b) →+ N.obj b) where
  carrier := {u | ∀ a b, ∀ s ∈ Y.nets.hom a b, ∀ f g, g.1 = s * f.1 → u b g = N.act a b s (u a f)}
  zero_mem' := by simp
  add_mem' p q a b s m f g e := by simp [p a b s m f g e, q a b s m f g e]
  smul_mem' _ _ p a b s m f g e := by simp [p a b s m f g e]

variable (N) in
def act (m : s ∈ Y.forms.hom v w) : maps N v →ₗ[R] maps N w where
  toFun u := ⟨fun b => (u.1 b).comp (.mk' (fun f => ⟨f * s, Y.forms.degrees.mul_mem f.2 m⟩) fun _ _ => Subtype.ext (add_mul ..)),
    fun a b t k f g e => u.2 a b t k _ _ (by simp [e, mul_assoc])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (N) in
abbrev coind : Y.forms.Mod (ModuleCat.{0} R) := .ofPartial (fun w => .of R (maps N w)) (fun _ _ _ m => ModuleCat.ofHom (act N m))
  (fun _ => by ext u b f; exact congrArg (u.1 b) (Subtype.ext (mul_one _)))
  (fun _ _ => by ext u b f; exact (congrArg (u.1 b) (Subtype.ext (mul_add ..))).trans (map_add (u.1 b) _ _))
  fun _ _ => by ext u b f; exact congrArg (u.1 b) (Subtype.ext (mul_assoc ..).symm)

theorem coind_act (m : s ∈ Y.forms.hom v w) : (coind N).act v w s = ModuleCat.ofHom (act N m) := dite_eq_left m

def post (f : M ⟶ N) (w) : maps M w →ₗ[R] maps N w where
  toFun u := ⟨fun b => (f.app b).hom.toAddMonoidHom.comp (u.1 b), fun a b s m g h e =>
    (congrArg (f.app b) (u.2 a b s m g h e)).trans congr($(f.comm m) (u.1 a g))⟩
  map_add' _ _ := Subtype.ext <| funext fun b => AddMonoidHom.ext fun _ => (f.app b).hom.map_add ..
  map_smul' _ _ := Subtype.ext <| funext fun b => AddMonoidHom.ext fun _ => (f.app b).hom.map_smul ..

theorem post_act (f : M ⟶ N) (m : s ∈ Y.forms.hom v w) (u) : post f w (act M m u) = act N m (post f v u) :=
  Subtype.ext <| funext fun _ => AddMonoidHom.ext fun _ => rfl

def coindMap (f : M ⟶ N) : coind M ⟶ coind N := ⟨fun w => ModuleCat.ofHom (post f w), fun m => by
  rw [coind_act m, coind_act m]; exact ModuleCat.hom_ext (LinearMap.ext (post_act f m))⟩

variable (N) in
def value (e : w = weight a) : (coind N).obj w ⟶ N.obj a :=
  ModuleCat.ofHom ⟨⟨fun u => u.1 a ⟨1, e ▸ Y.forms.degrees.one_mem _⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem value_bijective (e : w = weight a) : Function.Bijective (value N e) := by
  subst e
  have k {b} (f : Y.forms.hom (weight a) (weight b)) := (hom_weight a b).le f.2
  refine ⟨fun u v h => Subtype.ext (funext fun b => AddMonoidHom.ext fun f =>
    ((u.2 a b _ (k f) _ f (mul_one _).symm).trans (congrArg _ h)).trans (v.2 a b _ (k f) _ f (mul_one _).symm).symm), fun y => ?_⟩
  exact ⟨⟨fun b => .mk' (N.act a b · y) fun f g => by simp [N.act_add (k f) (k g)], fun b c s m f g e => by simp [e, N.act_mul m (k f)]⟩,
    congr($(N.act_one a) y)⟩

theorem act_value (e : v = weight a) (e' : w = weight b) (m : s ∈ Y.nets.hom a b) : (coind N).act v w s ≫ value N e' = value N e ≫ N.act a b s := by
  subst e e'
  rw [coind_act ((hom_weight a b).ge m)]; ext u; exact u.2 a b s m _ _ ((one_mul _).trans (mul_one _).symm)

theorem generates (k) {d : ℚ≥0} (le : d ≤ 1) (h : ∀ l, n < w l) (m : s ∈ Y.sec (w + Pi.single k d)) :
    ∃ t : Fin n → Y.B, (∀ i, t i ∈ Y.sec w) ∧ s = ∑ i, Y.mono (d • coord k i) * t i := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have lt l : ((N + 1) • Pi.single k d : Weight) l < w l := lt_of_le_of_lt (by by_cases l = k <;> simp [*, mul_le_of_le_one_right]) (h l)
  obtain ⟨u, rfl⟩ := exists_add_of_le (Pi.le_def.2 fun l => (lt l).le)
  have z : order (fun _ : Fin 1 => (0 : Exp (N + 1))) = 0 := by ext; simp [order]
  have z' : order (fun i : Fin (N + 1) => d • coord k i) = 0 := funext fun v => (v.2 k).elim fun i h =>
    nonpos_iff_eq_zero.1 (ciInf_le_of_le' i (sum_eq_zero fun l _ => sum_eq_zero fun j _ => by by_cases l = k <;> by_cases j = i <;> simp [coord, *]).le)
  have := Y.generates (d • coord k ·) (fun _ : Fin 1 => 0) (d := Pi.single k d) (w := u)
    (fun _ => funext fun l => by by_cases l = k <;> simp [deg, coord, ← mul_sum, *]) (fun _ l => by simpa [deg] using lt l) s
  simp only [z, z', smul_zero, add_zero, add_comm u] at this
  exact this (by rwa [succ_nsmul _ (N + 1), add_right_comm])

theorem span_le_of_generates {M : Y.forms.Mod (ModuleCat.{0} R)} {T : Set Weight} (k) {d : ℚ≥0} (le : d ≤ 1) (h : ∀ v ∈ T, ∀ l, v l + n < w l) :
    M.span T (w + Pi.single k d) ≤ ⨆ i, (M.span T w).map (M.act _ _ (Y.mono (d • coord k i))).hom := Mod.span_le.2 fun v m s p y => by
  obtain ⟨u, rfl⟩ := exists_add_of_le (show v ≤ w from fun l => le_self_add.trans (h v m l).le)
  obtain ⟨t, q, rfl⟩ := generates (w := u) k le (by simpa using h v m ·) ((Y.forms.hom_eq (add_assoc ..).symm).le p)
  have x i : Y.mono (d • coord k i) ∈ Y.forms.hom (v + u) (v + u + Pi.single k d) :=
    Forms.mem_hom (A := Y.forms) (Y.mono_sec _) (congrArg _ (funext fun l => by by_cases l = k <;> simp [deg, coord, ← mul_sum, *]))
  have q i : t i ∈ Y.forms.hom v (v + u) := Forms.mem_hom (q i)
  rw [M.act_sum _ fun i => Y.forms.degrees.mul_mem (x i) (q i)]
  show ModuleCat.Hom.hom _ y ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, Mod.mem_span m (q i) y, congr($(M.act_mul (x i) (q i)) y).symm⟩

variable (Y) in
abbrev grid : Y.forms.degrees.Grid (Fin 2) n := Y.forms.grid weight Y.nets.x Y.nets.x_mem Y.nets.x_comm

variable (W) in
abbrev Colour := {w : Weight // ∀ k, w k ≤ W}

def colour (a : Nets.window (Fin 2) W) : Colour W := ⟨weight a, fun k => Nat.cast_le.2 (Nets.mem_window.1 a.2 k)⟩

variable (Y) (large : W + n < H)

include large in
theorem grid_generates : (grid Y).Generates H (Subtype.val : Colour W → _) := fun α β d k l s m => by
  have lt k : α.1 k + n < (β.1 + weight d) k := by
    grw [α.2 k, Pi.add_apply, ← le_add_self (a := weight d k), weight_apply, ← l k]; exact_mod_cast large
  obtain ⟨u, e⟩ := exists_add_of_le (show α.1 ≤ β.1 + weight d from fun l => le_self_add.trans (lt l).le)
  obtain ⟨t, q, h⟩ := Y.generates_coord (w := u) k (fun k => lt_of_add_lt_add_left ((lt k).trans_eq congr($e k))) s
    ((Y.forms.hom_eq (by simp only [map_add, ← add_assoc, e])).le m)
  exact ⟨t, fun i => Forms.mem_hom (A := Y.forms) (q i) e.symm, h⟩

abbrev levels := (grid_generates Y large).levels

variable {Y} [BigLength R]

theorem finite_of_le {V : ModuleCat.{0} R} {A B : Submodule R V} (h : finite R (.of R B)) (l : A ≤ B) : finite R (.of R A) :=
  have := (ModuleCat.mono_iff_injective (ModuleCat.ofHom (Submodule.inclusion l))).2 (Submodule.inclusion_injective l)
  (finite R).prop_of_mono (ModuleCat.ofHom (Submodule.inclusion l)) h

theorem finite_iSup {U V : ModuleCat.{0} R} {A : Submodule R U} (h : finite R (.of R A)) {n} (f : Fin n → U →ₗ[R] V) :
    finite R (.of R ↥(⨆ i, A.map (f i))) := by
  let X : (finite R).FullSubcategory := ⟨_, h⟩
  let u := ((finite R).ι.mapBiproduct fun _ : Fin n => X).hom ≫ biproduct.desc fun i => ModuleCat.ofHom (f i ∘ₗ A.subtype)
  have := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom u.hom.rangeRestrict)).2 u.hom.surjective_rangeRestrict
  refine finite_of_le ((finite R).prop_of_epi (ModuleCat.ofHom u.hom.rangeRestrict) (⨁ fun _ : Fin n => X).2) (iSup_le fun i => ?_)
  rintro _ ⟨y, m, rfl⟩
  have : biproduct.ι _ i ≫ ((finite R).ι.mapBiproduct fun _ : Fin n => X).inv ≫ u = _ :=
    (biproduct.ι _ i ≫= Iso.inv_hom_id_assoc ..).trans (biproduct.ι_desc ..)
  exact ⟨_, ConcreteCategory.congr_hom this ⟨y, m⟩⟩

theorem finite_part (h : ∀ a, finite R (N.obj a)) (a) :
    finite R (.of R (Levels.part (.range colour) ((grid_generates Y large).mod (coind N)) a)) := by
  obtain ⟨r, hr⟩ : ∃ r, Grid.count (Fin 2) n H = r := ⟨_, rfl⟩
  let T : Set Weight := {v | ∀ k, v k ≤ W + H * r}
  have key (w : Weight) (l : ∀ k, (H * (r + 1) : ℕ) ≤ w k) : finite R (.of R ((coind N).span T w)) := by
    let b k := ⌊w k⌋₊
    have lt v (m : v ∈ T) k : v k + n < weight b k := by grw [m k, weight_apply, ← show _ ≤ b k from Nat.le_floor (l k)]; norm_cast; linarith
    have le k : w k - b k ≤ 1 := tsub_le_iff_left.2 (Nat.lt_floor_add_one _).le
    have := (ModuleCat.mono_iff_injective _).2 (value_bijective (N := N) (a := b) rfl).1
    rw [show w = weight b + Pi.single 0 (w 0 - b 0) + Pi.single 1 (w 1 - b 1) from
      funext fun k => by fin_cases k <;> simpa using (add_tsub_cancel_of_le (Nat.floor_le zero_le)).symm]
    refine finite_of_le (finite_iSup (finite_of_le (finite_iSup ?_ _) (span_le_of_generates 0 (le 0) lt)) _)
      (span_le_of_generates 1 (le 1) fun v m k => (lt v m k).trans_le le_self_add)
    exact finite_sub ((finite R).prop_of_mono (value N rfl) (h b))
  refine finite_of_le (key (a.1.1 + weight fun _ => H * (_ + 1 + a.2)) fun k => le_add_left (Nat.cast_le.2 (by simp [hr, mul_add]))) (Mod.span_le.2 ?_)
  rintro ⟨α, _⟩ ⟨-, rfl : _ = _⟩ s m y
  obtain rfl | ⟨d, e, k⟩ := Levels.hom_cases m; · rw [Mod.act_zero]; exact zero_mem _
  exact Mod.mem_span (T := T) (M := coind N) (fun k => by simpa [hr, Grid.level] using α.2 k) (e ▸ (grid Y).level_mem H k) y

end SteinbergForms.Lifting.Spread
