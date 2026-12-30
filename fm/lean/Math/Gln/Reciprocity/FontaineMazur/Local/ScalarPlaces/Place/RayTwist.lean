import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Basic
import Gln.Reciprocity.FontaineMazur.Extension.Scalars.CompletedFractions

noncomputable section

open MetricLattice FontaineMazurTheory.Scalars
open scoped NNReal

namespace FontaineMazurTheory.Local.NewPlaces

open IndexRelabelling Move

def Drop : Type := ℝ≥0

namespace Drop

instance instAddCommMonoid : AddCommMonoid Drop := inferInstanceAs (AddCommMonoid ℝ≥0)

instance : Lattice Drop := inferInstanceAs (Lattice ℝ≥0ᵒᵈ)

instance instInhabited : Inhabited Drop := ⟨0⟩

def amount (a : Drop) : ℝ := NNReal.toReal a

def of (t : ℝ) : Drop := t.toNNReal

variable (a b : Drop)

theorem nonneg : 0 ≤ a.amount := NNReal.coe_nonneg _

@[ext] theorem ext {a b : Drop} (h : a.amount = b.amount) : a = b := NNReal.eq h

theorem le_iff {a b : Drop} : a ≤ b ↔ b.amount ≤ a.amount := .rfl

@[simp] theorem amount_zero : (0 : Drop).amount = 0 := rfl

@[simp] theorem amount_add : (a + b).amount = a.amount + b.amount := rfl

@[simp] theorem amount_inf : (a ⊓ b).amount = max a.amount b.amount := NNReal.coe_max ..

@[simp] theorem amount_sup : (a ⊔ b).amount = min a.amount b.amount := NNReal.coe_min ..

@[simp] theorem amount_of (t : ℝ) : (of t).amount = max t 0 := rfl

instance : MetricLattice Drop where
  toMetricSpace := .induced amount (fun _ _ => ext) inferInstance
  val a := -a.amount
  val_sup_add_val_inf a b := by simp only [amount_inf, amount_sup]; grind
  val_strictMono _ _ h := neg_lt_neg h
  dist_eq a b := show |a.amount - b.amount| = _ by simp only [amount_inf, amount_sup]; grind

@[simp] theorem val_eq : val a = -a.amount := rfl

instance : IsTwist Drop Drop where
  vadd_inf _ _ _ := by ext; simp only [vadd_eq_add, amount_add, amount_inf]; grind
  inf_vadd _ _ _ := by ext; simp only [vadd_eq_add, amount_add, amount_inf]; grind
  val_vadd _ _ := neg_add ..

def real : ℝ →+ Frac Drop Drop := .mk' (fun t => .mk (of t) (of (-t))) fun s t => by
  rw [Frac.mk_add_mk, Frac.mk_eq_mk]
  ext; simp only [vadd_eq_add, amount_add, amount_of]; grind

theorem real_apply (t : ℝ) : real t = .mk (of t) (of (-t)) := rfl

@[simp] theorem val_real (t : ℝ) : val (real t) = t := by
  simp only [real_apply, Frac.val_mk, val_eq, amount_of]; grind

theorem real_mono : Monotone real := fun s t h => by
  rw [real_apply, real_apply, ← Frac.mk_vadd (of t) (of s), ← Frac.mk_vadd' (of s) (of t), Frac.mk_le_mk, le_iff]
  simp only [vadd_eq_add, amount_add, amount_of]; grind

theorem real_neg_amount : real (-a.amount) = .mk 0 a := by
  rw [real_apply]; congr 1 <;> ext <;> simp [a.nonneg]

end Drop

variable {Λ : DepthSpace} {G : Ground Λ}

variable (G) in
structure Place where
  I : Ideals G
  ray : I.Ray
  closed : I.IsClosed
  descends : Descends G

namespace Place

theorem exists_eq_both {f : ℕ ↪ ℕ} (h : even.trans f = even) : ∃ g, f = both (.refl ℕ) g := by
  have key n : f (2 * n + 1) % 2 = 1 := by
    by_contra not
    have fix : f (2 * (f (2 * n + 1) / 2)) = 2 * (f (2 * n + 1) / 2) := DFunLike.congr_fun h _
    have := f.injective (fix.trans (by omega : _ = f (2 * n + 1)))
    omega
  refine ⟨⟨fun n => f (2 * n + 1) / 2, fun m n (e : _ / 2 = _ / 2) => ?_⟩, natEmbedding_ext_even_odd (by rw [h, even_trans_both]; rfl) ?_⟩
  · have := f.injective (by have := key m; have := key n; omega : f (2 * m + 1) = f (2 * n + 1))
    omega
  · rw [odd_trans_both]
    ext n
    change f (2 * n + 1) = 2 * (f (2 * n + 1) / 2) + 1
    have := key n
    omega

variable (D : Place G) (a b : Drop) (Y Z : D.I.Lat) {S T : G.Sub}

theorem exists_scale : ∃ Y', D.I.rename even Y' = D.I.mul Y (D.ray a.amount) := D.closed.descend fun f h => by
  obtain ⟨g, rfl⟩ := exists_eq_both h
  rw [D.I.mul_natural, D.I.rename_refl, D.ray.rename_eq a.nonneg]

def scale : D.I.Lat := (D.exists_scale a Y).choose

theorem rename_scale : D.I.rename even (D.scale a Y) = D.I.mul Y (D.ray a.amount) := (D.exists_scale a Y).choose_spec

theorem rename_inj (f) : Function.Injective (D.I.rename f) := (Ideals.isometry_rename f).injective

theorem ray_zero : D.ray 0 = ⊤ := eq_of_le_of_val_le le_top (by simp [D.ray.val_eq])

theorem scale_inf : D.scale a (Y ⊓ Z) = D.scale a Y ⊓ D.scale a Z := D.rename_inj even <| by
  simp only [map_inf, rename_scale, Ideals.inf_mul]

theorem scale_mono : Monotone (D.scale a) := .of_map_inf (D.scale_inf a)

theorem scale_ray : D.scale a (D.ray b.amount) = D.ray (a + b).amount := D.rename_inj even <| by
  rw [rename_scale, D.ray.mul_eq b.nonneg a.nonneg, D.ray.rename_eq (Drop.nonneg _), add_comm]; rfl

theorem scale_top : D.scale a ⊤ = D.ray a.amount := by simpa [ray_zero] using D.scale_ray a 0

theorem ray_mono : Monotone fun a : Drop => D.ray a.amount := fun a b h => by
  obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨.of (a.amount - b.amount), by ext; simp [Drop.le_iff.1 h]⟩
  simpa only [scale_ray, scale_top] using D.scale_mono b (le_top (a := D.ray c.amount))

theorem loss_scale (h : S.FinDeg) : D.I.loss (D.scale a Y) S = D.I.loss Y S + a.amount * val S := by
  rw [← D.I.loss_rename h even, rename_scale, ← G.left_eq, Ideals.loss_mul_left h, D.ray.val_eq a.nonneg]; ring

theorem mul_scale : D.I.mul Y (D.scale a Z) = D.scale a (D.I.mul Y Z) := by
  have ne (m n) : both (.refl ℕ) even m ≠ odd.trans odd n := by
    change (if m % 2 = 0 then 2 * (m / 2) else 2 * (2 * (m / 2)) + 1) ≠ 2 * (2 * n + 1) + 1
    split_ifs <;> omega
  have := D.I.mul_assoc (h := join _ _ ne) (by rw [Move.trans_assoc, even_trans_join, even_trans_both]; rfl)
    (by rw [Move.trans_assoc, even_trans_join, odd_trans_both]) (odd_trans_join ..) Y Z (D.ray a.amount)
  rw [← rename_scale, ← rename_scale, D.I.rename_rename, even_trans_join] at this
  exact D.rename_inj (both (.refl ℕ) even) (by rw [this, D.I.mul_natural, D.I.rename_refl])

structure Symmetry where
  old : Embedding G.toBundle G.toBundle
  map : LatticeHom D.I.Lat D.I.Lat
  loss_map : ∀ {S}, S.FinDeg → ∀ Y, D.I.loss (map Y) (old.sub S) = D.I.loss Y S
  extend : ∃ σ : D.I.Lat → D.I.Lat, ∀ Y Z, σ (D.I.mul Y Z) = D.I.mul (map Y) Z

@[simps] def renamed (f : ℕ ↪ ℕ) : D.Symmetry :=
  ⟨G.rename f, D.I.rename f, (D.I.loss_rename · f), D.I.rename (both f (.refl ℕ)), by simp [D.I.mul_natural]⟩

variable {D}

theorem Symmetry.val_map (s : D.Symmetry) (Y) : val (s.map Y) = val Y := by simpa using s.loss_map .top Y

theorem Symmetry.map_top (s : D.Symmetry) : s.map ⊤ = ⊤ := eq_of_le_of_val_le le_top (s.val_map _).ge

theorem Symmetry.map_scale (s : D.Symmetry) (a Y) : s.map (D.scale a Y) = D.scale a (s.map Y) := D.rename_inj even <| by
  obtain ⟨σ, h⟩ := s.extend
  rw [rename_scale, ← D.I.mul_top, ← h, D.I.mul_top, rename_scale, h]

variable (D)

theorem scale_mul : D.I.mul (D.scale a Y) Z = D.scale a (D.I.mul Y Z) := by
  rw [← D.I.mul_comm, mul_scale, ← D.I.mul_comm Z Y]; exact (D.renamed exchange).map_scale ..

def Bounded : Sublattice D.I.Lat where
  carrier := {Y | ∃ a : Drop, D.ray a.amount ≤ Y}
  supClosed' _ h _ _ := h.imp fun _ => le_sup_of_le_left
  infClosed' := fun _ ⟨a, h⟩ _ ⟨b, k⟩ => ⟨a ⊓ b, (D.ray_mono.map_inf_le a b).trans (inf_le_inf h k)⟩

instance : MetricLattice D.Bounded where
  val Y := val Y.1
  val_sup_add_val_inf Y Z := val_sup_add_val_inf Y.1 Z.1
  dist_eq Y Z := MetricLattice.dist_eq Y.1 Z.1

@[simps] def whole : D.Bounded := ⟨⊤, 0, le_top⟩

instance : Inhabited D.Bounded := ⟨D.whole⟩

instance : AddAction Drop D.Bounded where
  vadd a Y := ⟨D.scale a Y, let ⟨b, h⟩ := Y.2; ⟨a + b, D.scale_ray a b ▸ D.scale_mono a h⟩⟩
  zero_vadd Y := Subtype.ext <| D.rename_inj even <| (D.rename_scale 0 Y).trans <| by simp [ray_zero, D.I.mul_top]
  add_vadd a b Y := Subtype.ext <| show D.scale _ _ = D.scale a (D.scale b Y) from D.rename_inj even <| by
    rw [rename_scale, rename_scale, scale_mul, ← mul_scale, scale_ray, add_comm]

variable {D}

@[simp] theorem coe_vadd (a : Drop) (Y : D.Bounded) : (a +ᵥ Y).1 = D.scale a Y := rfl

theorem val_bounded (Y : D.Bounded) : val Y = val Y.1 := rfl

instance : IsTwist Drop D.Bounded where
  vadd_inf a Y Z := Subtype.ext (D.scale_inf a Y Z)
  inf_vadd a b Y := Subtype.ext <| D.rename_inj even <| by
    simp only [Sublattice.coe_inf, coe_vadd, map_inf, rename_scale, ← Ideals.mul_inf]
    obtain h | h : a ≤ b ∨ b ≤ a := le_total b.amount a.amount
    · rw [inf_of_le_left h, inf_of_le_left (D.ray_mono h)]
    · rw [inf_of_le_right h, inf_of_le_right (D.ray_mono h)]
  val_vadd a Y := by
    rw [val_bounded, coe_vadd, ← Ideals.val_rename even, rename_scale, Ideals.val_mul, D.ray.val_eq a.nonneg, add_comm]; rfl

@[simps] def Symmetry.bounded (s : D.Symmetry) (Y : D.Bounded) : D.Bounded := ⟨s.map Y, Y.2.imp fun a h => by
  simpa only [← scale_top, s.map_scale, s.map_top] using OrderHomClass.mono s.map h⟩

@[simps] def mulBounded (Y Z : D.Bounded) : D.Bounded := ⟨D.I.mul Y Z, let ⟨a, h⟩ := Y.2; let ⟨b, k⟩ := Z.2
  ⟨a + b, (D.ray.mul_eq a.nonneg b.nonneg).ge.trans (Ideals.mul_mono h k)⟩⟩

theorem dist_loss_le {a : Drop} {Y : D.I.Lat} (h : D.ray a.amount ≤ Y) (hS : S.FinDeg) (hT : T.FinDeg) :
    dist (D.I.loss Y S) (D.I.loss Y T) ≤ a.amount * dist S T := by
  have key := Ideals.loss_sub_loss_mono (hS.inf hT) (hS.sup hT) inf_le_sup h
  rw [D.ray.loss_eq a.nonneg (hS.inf hT), D.ray.loss_eq a.nonneg (hS.sup hT)] at key
  rw [Real.dist_eq, abs_le, MetricLattice.dist_eq]
  constructor <;> linarith [D.I.loss_mono (hS.inf hT) hS inf_le_left Y, D.I.loss_mono (hS.inf hT) hT inf_le_right Y,
    D.I.loss_mono hS (hS.sup hT) le_sup_left Y, D.I.loss_mono hT (hS.sup hT) le_sup_right Y]

theorem exists_length (Y : D.Bounded) : ∃ f : G.Sub → ℝ, Continuous f ∧ ∀ {S : G.Sub}, S.FinDeg → f S = D.I.loss Y S := by
  obtain ⟨a, h⟩ := Y.2
  obtain ⟨f, lip, eq⟩ := G.dense_finDeg.denseRange_val.exists_lipschitzWith_extension (b := fun S => D.I.loss Y S.1)
    (C := ⟨a.amount, a.nonneg⟩) fun S T => dist_loss_le h S.2 T.2
  exact ⟨f, lip.continuous, fun h => eq ⟨_, h⟩⟩

def length (Y : D.Bounded) : G.Sub → ℝ := (exists_length Y).choose

@[fun_prop] theorem continuous_length (Y : D.Bounded) : Continuous (length Y) := (exists_length Y).choose_spec.1

theorem length_eq (Y : D.Bounded) (h : S.FinDeg) : length Y S = D.I.loss Y S := (exists_length Y).choose_spec.2 h

theorem of_finDeg {p : G.Sub → Prop} (h : ∀ S : G.Sub, S.FinDeg → p S) (closed : IsClosed {S | p S} := by
    first | exact isClosed_eq (by fun_prop) (by fun_prop) | exact isClosed_le (by fun_prop) (by fun_prop)) : ∀ S, p S :=
  G.dense_finDeg.induction h closed

theorem length_vadd (a : Drop) (Y : D.Bounded) : ∀ S, length (a +ᵥ Y) S = length Y S + a.amount * val S :=
  of_finDeg fun _ h => by simp only [length_eq _ h, coe_vadd, D.loss_scale _ _ h]

theorem abs_length_sub_le (Y Z : D.Bounded) : ∀ S, |length Y S - length Z S| ≤ dist Y Z :=
  of_finDeg fun _ h => by simp only [length_eq _ h]; exact Ideals.abs_loss_sub_le h ..

theorem abs_length_sub_loss_le {a : Drop} {Y : D.Bounded} (le : D.ray a.amount ≤ Y) (hT : T.FinDeg) :
    ∀ S, |length Y S - D.I.loss Y T| ≤ a.amount * dist S T :=
  of_finDeg fun _ h => by rw [length_eq _ h]; exact dist_loss_le le h hT

end Place

end FontaineMazurTheory.Local.NewPlaces
