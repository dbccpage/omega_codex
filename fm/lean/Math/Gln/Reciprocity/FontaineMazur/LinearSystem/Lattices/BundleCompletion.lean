import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.Basic
import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.MetricCompletion

noncomputable section

open MetricLattice FontaineMazurTheory.Completed

namespace FontaineMazurTheory.PreBundle

variable {Λ : DepthSpace} {C : PreBundle Λ}

local syntax "by_density" (colGt ident)* : tactic

local macro_rules
  | `(tactic| by_density) => `(tactic| skip)
  | `(tactic| by_density $x $xs*) => `(tactic| (
    refine Completed.ind $x ?_ fun _ => ?_
    · (with_reducible first | refine isClosed_eq ?_ ?_ | refine isClosed_le ?_ ?_) <;> fun_prop
    by_density $xs*))

namespace Complete

variable (C) in
theorem exists_twist (δ : Λ) : ∃ f : Completed C.Lat → Completed C.Lat,
    LipschitzWith 1 f ∧ ∀ Y, f (of Y) = of (δ +ᵥ Y) :=
  denseRange_of.exists_lipschitzWith_extension fun Y Z => by simpa using ((isometry_vadd δ).dist_eq Y Z).le

instance : VAdd Λ (Completed C.Lat) := ⟨fun δ => (exists_twist C δ).choose⟩

instance : ContinuousConstVAdd Λ (Completed C.Lat) := ⟨fun δ => (exists_twist C δ).choose_spec.1.continuous⟩

theorem vadd_of (δ : Λ) (Y : C.Lat) : δ +ᵥ of Y = of (δ +ᵥ Y) := (exists_twist C δ).choose_spec.2 Y

instance : AddAction Λ (Completed C.Lat) where
  zero_vadd Y := by by_density Y; rw [vadd_of, zero_vadd]
  add_vadd _ _ Y := by by_density Y; simp only [vadd_of, add_vadd]

section

variable (δ δ' : Λ) (S T : Completed C.Sub) (Y Z : Completed C.Lat)

theorem twist_inf : δ +ᵥ (Y ⊓ Z) = (δ +ᵥ Y) ⊓ (δ +ᵥ Z) := by
  by_density Y Z; simp only [← map_inf, vadd_of, lat_vadd_inf]

theorem inf_twist : (δ ⊓ δ') +ᵥ Y = (δ +ᵥ Y) ⊓ (δ' +ᵥ Y) := by
  by_density Y; simp only [← map_inf, vadd_of, lat_inf_vadd]

theorem val_twist : val (δ +ᵥ Y) = val Y + size δ := by by_density Y; simp [vadd_of]

variable (C) in
theorem exists_cut : ∃ f : (Completed C.Lat × Completed C.Lat) × Completed C.Sub → Completed C.Lat,
    Continuous f ∧ ∀ T Y Z, f ((of Y, of Z), of T) = of (C.cut T Y Z) := by
  have first (Y Z : C.Lat) : ∃ f : Completed C.Sub → Completed C.Lat,
      Continuous f ∧ ∀ T, f (of T) = of (C.cut T Y Z) := by
    obtain ⟨K, h⟩ := exists_lipschitzWith_cut Y Z
    exact (denseRange_of.exists_lipschitzWith_extension (C := K) fun S T => by
      simpa only [dist_of] using h.dist_le_mul S T).imp fun f (h : _ ∧ ∀ T, f (of T) = of (C.cut T Y Z)) =>
        ⟨h.1.continuous, h.2⟩
  choose f cont hf using first
  choose g lip hg using fun S => exists_lipschitz_extension₂ isometry_of denseRange_of (f := (f · · S))
    fun Y Y' Z Z' => by by_density S; simpa only [hf, dist_of] using dist_cut_le ..
  exact ⟨fun p => g p.2 p.1, continuous_prod_of_dense_continuous_lipschitzWith _ 2
    (denseRange_of.prodMap denseRange_of) (by rintro _ ⟨⟨Y, Z⟩, rfl⟩; simpa [hg] using cont Y Z) lip,
    by simp [hg, hf]⟩

def part : Completed C.Lat := (exists_cut C).choose ((Y, Z), S)

theorem part_of (T : C.Sub) (Y Z : C.Lat) : part (of T) (of Y) (of Z) = of (C.cut T Y Z) :=
  (exists_cut C).choose_spec.2 T Y Z

@[fun_prop] theorem continuous_part {α : Type*} [TopologicalSpace α] {S : α → Completed C.Sub}
    {Y Z : α → Completed C.Lat} (hS : Continuous S) (hY : Continuous Y) (hZ : Continuous Z) :
    Continuous fun a => part (S a) (Y a) (Z a) := (exists_cut C).choose_spec.1.comp ((hY.prodMk hZ).prodMk hS)

theorem le_part : Z ≤ part S Y Z := by by_density S Y Z; simp [part_of, le_cut]

theorem part_le : part S Y Z ≤ Y ⊔ Z := by by_density S Y Z; simp only [part_of, ← map_sup, of_le_of, cut_le]

theorem part_inf_le : part (S ⊓ T) Y Z ≤ part T Y Z := by
  by_density S T Y Z
  simpa only [part_of, ← map_inf, of_le_of] using cut_mono inf_le_right le_rfl le_rfl

theorem part_eq (Y₀ Z₀) : part S Y Z = part S (Y₀ ⊔ Y) (Z₀ ⊓ (Y ⊓ Z)) ⊓ Y ⊔ Z := by
  by_density S Y Z Y₀ Z₀
  simp only [part_of, ← map_inf, ← map_sup]
  exact congrArg _ (cut_eq _ (inf_le_of_right_le inf_le_left) le_sup_right (inf_le_of_right_le inf_le_right))

theorem twist_part : δ +ᵥ part S Y Z = part S (δ +ᵥ Y) (δ +ᵥ Z) := by
  by_density S Y Z; simp only [part_of, vadd_of, vadd_cut]

theorem val_part (h : 0 ≤ δ) : val (part S (δ +ᵥ of C.unit) (of C.unit)) = size δ * val S := by
  by_density S; simp [part_of, vadd_of, val_cut_vadd _ h]

end

variable (C) in
def bounded : Sublattice (Completed C.Lat) where
  carrier := {Y | ∃ A B, of A ≤ Y ∧ Y ≤ of B}
  supClosed' := fun _ ⟨A, B, h, k⟩ _ ⟨_, B', _, k'⟩ =>
    ⟨A, B ⊔ B', le_sup_of_le_left h, (sup_le_sup k k').trans (map_sup ..).ge⟩
  infClosed' := fun _ ⟨A, B, h, k⟩ _ ⟨A', _, h', _⟩ =>
    ⟨A ⊓ A', B, (map_inf ..).le.trans (inf_le_inf h h'), inf_le_of_left_le k⟩

theorem mem_bounded (Y Z : bounded C) {X} (h : Y.1 ≤ X) (k : X ≤ Z.1) : X ∈ bounded C :=
  let ⟨A, _, hA, _⟩ := Y.2
  let ⟨_, B, _, hB⟩ := Z.2
  ⟨A, B, hA.trans h, k.trans hB⟩

instance : MetricLattice (bounded C) where
  val Y := val Y.1
  val_sup_add_val_inf Y Z := val_sup_add_val_inf Y.1 Z.1
  dist_eq Y Z := MetricLattice.dist_eq Y.1 Z.1

instance : AddAction Λ (bounded C) where
  vadd δ Y := ⟨δ +ᵥ Y.1, by
    obtain ⟨A, B, h, k⟩ := Y.2
    have mono : Monotone fun Y : Completed C.Lat => δ +ᵥ Y := .of_map_inf (twist_inf δ)
    exact ⟨_, _, (vadd_of δ A).ge.trans (mono h), (mono k).trans (vadd_of δ B).le⟩⟩
  zero_vadd _ := Subtype.ext (zero_vadd ..)
  add_vadd _ _ _ := Subtype.ext (add_vadd ..)

def lat : LatticeHom C.Lat (bounded C) where
  toFun Y := ⟨of Y, Y, Y, le_rfl, le_rfl⟩
  map_sup' Y Z := Subtype.ext (map_sup of Y Z)
  map_inf' Y Z := Subtype.ext (map_inf of Y Z)

def degree : Completed C.Sub → ℝ := Function.extend of (fun T => C.deg (C.restrict T C.o)) 0

@[simp] theorem degree_of (T : C.Sub) : degree (of T) = C.deg (C.restrict T C.o) :=
  isometry_of.injective.extend_apply ..

variable (C) in
def bundle : Bundle Λ where
  Sub := Completed C.Sub
  subLattice := .ofBounded _ ((val_of _).trans C.val_bot)
  Lat := bounded C
  o := lat C.unit
  val_o := (val_of _).trans val_unit
  vadd_inf' δ Y Z := Subtype.ext (twist_inf δ Y.1 Z.1)
  inf_vadd' δ δ' Y := Subtype.ext (inf_twist δ δ' Y.1)
  val_vadd' δ Y := show val (δ +ᵥ Y.1) = val Y.1 + size δ * val (of (⊤ : C.Sub)) by
    rw [val_twist, val_of, C.val_top, mul_one]
  bounded' := by
    rintro ⟨Y, A, B, hA, hB⟩
    obtain ⟨a, nonneg, ha, -⟩ := exists_bounded A
    obtain ⟨b, -, -, hb⟩ := exists_bounded B
    exact ⟨a ⊔ b, le_sup_of_le_left nonneg,
      (vadd_of _ C.unit).le.trans ((of_le_of.2 (ha.trans' (vadd_le_vadd (neg_le_neg le_sup_left) le_rfl))).trans hA),
      (hB.trans (of_le_of.2 (hb.trans (vadd_le_vadd le_sup_right le_rfl)))).trans (vadd_of _ C.unit).ge⟩
  isComplete_Icc' Y Z := by
    have : Subtype.val '' Set.Icc Y Z = Set.Icc Y.1 Z.1 :=
      Set.ext fun X => ⟨fun ⟨_, h, eq⟩ => eq ▸ h, fun h => ⟨⟨X, mem_bounded Y Z h.1 h.2⟩, h, rfl⟩⟩
    exact Subtype.isComplete_iff.2 (this ▸ isClosed_Icc.isComplete)
  cut' S Y Z := ⟨part S Y Z, mem_bounded Z (Y ⊔ Z) (le_part ..) (part_le ..)⟩
  cut_eq' S {Y Z Y₀ Z₀} (h₁ : Z₀.1 ≤ Y.1) (h₂ : Y.1 ≤ Y₀.1) (h₃ : Z₀.1 ≤ Z.1) := Subtype.ext <| by
    have := part_eq S Y.1 Z.1 Y₀.1 Z₀.1
    rwa [sup_of_le_left h₂, inf_of_le_left (le_inf h₁ h₃)] at this
  vadd_cut' δ S Y Z := Subtype.ext (twist_part δ S Y.1 Z.1)
  cut_mono' Y Z S T h := by
    have := part_inf_le S T Y.1 Z.1
    rwa [inf_of_le_left h] at this
  val_cut' S δ := val_part δ S
  FinDeg' S := ∃ T, of T = S
  deg' := degree
  finDeg_bot' := ⟨⊥, rfl⟩
  finDeg_top' := ⟨⊤, rfl⟩
  finDeg_sup' := by rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩; exact ⟨_, map_sup of S T⟩
  finDeg_inf' := by rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩; exact ⟨_, map_inf of S T⟩
  deg_bot' := (degree_of ⊥).trans (deg_restrict_bot _)
  dense' := denseRange_of
  isClosed' a := by
    convert ((isComplete_image_iff isometry_of.isUniformInducing).2 (C.isComplete a)).isClosed
    ext S
    exact ⟨by rintro ⟨⟨T, rfl⟩, h⟩; exact ⟨T, by simpa using h, rfl⟩,
      by rintro ⟨T, h, rfl⟩; exact ⟨⟨T, rfl⟩, by simpa using h⟩⟩
  bddAbove' := ⟨0, by rintro _ ⟨T, rfl⟩; simpa using C.deg_nonpos T⟩
  liouville' := by
    rintro _ _ δ ⟨S, rfl⟩ ⟨T, rfl⟩ h
    change _ + (_ - relVal (part (of S) (of C.unit) (-δ +ᵥ of C.unit))
      (part (of T) (of C.unit) (-δ +ᵥ of C.unit))) ≤ degree (of S ⊔ of T) + degree (of S ⊓ of T)
    simpa only [← map_sup, ← map_inf, degree_of, vadd_of, part_of, relVal_of] using liouville S T h

variable (C) in
def completion : C.Completion (bundle C) where
  sub := ⟨of, rfl, rfl⟩
  val_sub := val_of
  finDeg_iff := .rfl
  deg_sub := degree_of
  lat := lat
  denseRange_lat := Metric.denseRange_iff.2 fun (Y : bounded C) => Metric.denseRange_iff.1 denseRange_of Y.1
  val_lat := val_of
  lat_unit := rfl
  lat_vadd δ Y := Subtype.ext (vadd_of δ Y).symm
  lat_cut T Y Z := Subtype.ext (part_of T Y Z).symm
  lat_deg Y T := by
    change degree (of T) +
      (val (part (of T) (of Y) (of C.unit)) - val (part (of T) (of C.unit) (of Y)) + val (of Y)) = _
    simp only [degree_of, part_of, val_of, deg_restrict_eq T Y]

end Complete

theorem exists_completion (C : PreBundle Λ) : ∃ E, Nonempty (C.Completion E) := ⟨_, ⟨Complete.completion C⟩⟩

end FontaineMazurTheory.PreBundle
