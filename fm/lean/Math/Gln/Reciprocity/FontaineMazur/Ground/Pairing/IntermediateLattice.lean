import Gln.Reciprocity.FontaineMazur.Ground.Lattice.BoundedLatticeVolumes
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.AbstractPairings

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration

namespace FontaineMazurTheory.Pairing

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {S T : E.Sub} {x : RealFiltration E.Sub} {δ : Λ}
  {R a b : ℝ} {X Y Z Y' Z' : E.Lat}

def MeetLE (S : E.Sub) (Z Y : E.Lat) : Prop := S.cut Z Y ≤ Y

def JoinGE (S : E.Sub) (Z Y : E.Lat) : Prop := Y ≤ S.cut (Y ⊔ Z) Z

theorem meetLE_iff (h : X ≤ Y) : MeetLE S Z Y ↔ S.cut Z X ≤ Y := by
  rw [Sub.cut_le_iff, and_iff_right h, MeetLE]

theorem joinGE_iff (hY : Y ≤ X) (hZ : Z ≤ X) : JoinGE S Z Y ↔ Y ≤ S.cut X Z := by
  rw [JoinGE, ← inf_eq_right.2 (sup_le hY hZ), ← S.cut_inf X le_sup_right]
  simp

theorem meetLE_of_le (h : Z ≤ Y) : MeetLE S Z Y := (S.cut_of_le h).le

theorem joinGE_of_le (h : Y ≤ Z) : JoinGE S Z Y := h.trans (S.le_cut _ _)

@[simp] theorem meetLE_bot : MeetLE ⊥ Z Y := by simp [MeetLE]

@[simp] theorem joinGE_top : JoinGE ⊤ Z Y := by simp [JoinGE]

@[simp] theorem meetLE_top : MeetLE ⊤ Z Y ↔ Z ≤ Y := by simp [MeetLE]

@[simp] theorem joinGE_bot : JoinGE ⊥ Z Y ↔ Y ≤ Z := by simp [JoinGE]

theorem MeetLE.mono (h : MeetLE S Z Y) (hS : T ≤ S) (hZ : Z' ≤ Z) (hY : Y ≤ Y') : MeetLE T Z' Y' :=
  (meetLE_iff hY).2 <| (Sub.cut_mono hS hZ le_rfl).trans (le_trans h hY)

theorem JoinGE.mono (h : JoinGE S Z Y) (hS : S ≤ T) (hZ : Z ≤ Z') (hY : Y' ≤ Y) : JoinGE T Z' Y' :=
  (joinGE_iff (X := Y ⊔ Z') (hY.trans le_sup_left) le_sup_right).2 <|
    (hY.trans h).trans (Sub.cut_mono hS (sup_le_sup_left hZ _) hZ)

theorem MeetLE.inf (h : MeetLE S Z Y) (h' : MeetLE S Z Y') : MeetLE S Z (Y ⊓ Y') :=
  le_inf ((meetLE_iff inf_le_left).1 h) ((meetLE_iff inf_le_right).1 h')

theorem JoinGE.sup (h : JoinGE S Z Y) (h' : JoinGE S Z Y') : JoinGE S Z (Y ⊔ Y') :=
  sup_le ((joinGE_iff (le_sup_left.trans le_sup_left) le_sup_right).1 h)
    ((joinGE_iff (le_sup_right.trans le_sup_left) le_sup_right).1 h')

theorem MeetLE.vadd (h : MeetLE S Z Y) (δ : Λ) : MeetLE S (δ +ᵥ Z) (δ +ᵥ Y) := by
  rwa [MeetLE, ← Sub.vadd_cut, Lat.vadd_le_vadd_iff]

theorem JoinGE.vadd (h : JoinGE S Z Y) (δ : Λ) : JoinGE S (δ +ᵥ Z) (δ +ᵥ Y) := by
  rwa [JoinGE, ← Lat.vadd_sup, ← Sub.vadd_cut, Lat.vadd_le_vadd_iff]

theorem MeetLE.cut_le (h : MeetLE S Z Y) (X : E.Lat) : S.cut Z X ≤ Y ⊓ Z ⊔ X :=
  (meetLE_iff le_sup_right).1 ((h.inf (meetLE_of_le le_rfl)).mono le_rfl le_rfl le_sup_left)

theorem JoinGE.le_cut (h : JoinGE S Z Y) (le : Z ≤ X) : Y ⊓ X ⊔ Z ≤ S.cut X Z :=
  sup_le ((joinGE_iff inf_le_right le).1 (h.mono le_rfl le_rfl inf_le_left)) (S.le_cut _ _)

theorem ray_mono (hδ : 0 ≤ δ) (h : a ≤ b) : a • δ +ᵥ Y ≤ b • δ +ᵥ Y :=
  Lat.vadd_le_vadd (smul_le_smul_of_nonneg_right h hδ) le_rfl

theorem ray_add (a b : ℝ) (δ : Λ) (Y : E.Lat) : a • δ +ᵥ b • δ +ᵥ Y = (a + b) • δ +ᵥ Y := by
  rw [vadd_vadd, add_smul]

theorem val_cut_ray (hδ : 0 ≤ δ) (h : b ≤ a) (S : E.Sub) :
    val (S.cut (a • δ +ᵥ E.o) (b • δ +ᵥ E.o)) = val (b • δ +ᵥ E.o) + (a - b) * (size δ * val S) := by
  rw [Sub.val_cut, inf_eq_right.2 (ray_mono hδ h)]
  simp; ring

theorem val_clamp (h : Z ≤ X) (Y : E.Lat) : val (Y ⊓ X ⊔ Z) = val Z + (val (Y ⊓ X) - val (Y ⊓ Z)) := by
  have := val_sup_add_val_inf (Y ⊓ X) Z
  rw [inf_assoc, inf_eq_right.2 h] at this
  linarith

theorem exists_strict_bound (hx : x.IsBounded R) : ∃ R > 0, x.IsBounded R ∧ x.step R = ⊥ :=
  ⟨|R| + 1, by positivity, hx.mono (by linarith [le_abs_self R]), hx.bot _ (by linarith [le_abs_self R])⟩

theorem size_mul_mean (hx : x.IsBounded R) (hR : 0 < R) (δ : Λ) :
    size δ * x.mean = val ((-R) • δ +ᵥ E.o) + ∫ t in -R..R, size δ * val (x.step t) := by
  rw [mean, lovasz_eq_intervalIntegral lipschitzWith_val (by linarith) hx.1 hx.2]
  simp; ring

theorem antitone_size_mul (hδ : 0 ≤ δ) (x : RealFiltration E.Sub) : Antitone fun t => size δ * val (x.step t) :=
  (val_mono.comp_antitone x.antitone_step).const_mul (size_nonneg hδ)

theorem le_val_of_meetLE (hδ : 0 ≤ δ) (hx : x.IsBounded R) (h : ∀ a : ℝ, MeetLE (x.step a) (a • δ +ᵥ E.o) Y) :
    size δ * x.mean ≤ val Y := by
  obtain ⟨R, hR, hx, -⟩ := exists_strict_bound hx
  have := integral_le_sub (f := fun a => val (Y ⊓ (a • δ +ᵥ E.o))) (antitone_size_mul hδ x) (fun b a lt => by
    have := val_mono ((h a).cut_le (b • δ +ᵥ E.o))
    rw [val_cut_ray hδ lt.le, val_clamp (ray_mono hδ lt.le)] at this
    linarith) (neg_lt_self hR)
  have low := h (-R)
  rw [hx.top _ le_rfl, meetLE_top] at low
  rw [inf_eq_right.2 low] at this
  linarith [size_mul_mean hx hR δ, val_mono (inf_le_left (a := Y) (b := R • δ +ᵥ E.o))]

theorem val_le_of_joinGE (hδ : 0 ≤ δ) (hx : x.IsBounded R) (h : ∀ a : ℝ, JoinGE (x.step a) (a • δ +ᵥ E.o) Y) :
    val Y ≤ size δ * x.mean := by
  obtain ⟨R, hR, hx, bot⟩ := exists_strict_bound hx
  have := sub_le_integral (f := fun a => val (Y ⊓ (a • δ +ᵥ E.o))) (antitone_size_mul hδ x) (fun b a lt => by
    have := val_mono ((h b).le_cut (ray_mono hδ lt.le))
    rw [val_cut_ray hδ lt.le, val_clamp (ray_mono hδ lt.le)] at this
    linarith) (neg_lt_self hR)
  rw [inf_eq_left.2 (joinGE_bot.1 (bot ▸ h R))] at this
  linarith [size_mul_mean hx hR δ, val_mono (inf_le_right (a := Y) (b := (-R) • δ +ᵥ E.o))]

theorem exists_between (hδ : 0 ≤ δ) (hx : x.IsBounded R) : ∃ Y,
    (∀ a : ℝ, MeetLE (x.step a) (a • δ +ᵥ E.o) Y) ∧ ∀ a : ℝ, JoinGE (x.step a) (a • δ +ᵥ E.o) Y := by
  obtain ⟨R, hR, hx, -⟩ := exists_strict_bound hx
  let f (a : ℝ) := (x.step a).cut (a • δ +ᵥ E.o) ((-R) • δ +ᵥ E.o)
  have key {b : ℝ} (hb : -R ≤ b) : (x.step b).cut (R • δ +ᵥ E.o) (b • δ +ᵥ E.o) ∈ upperBounds (range f) := by
    rintro _ ⟨a, rfl⟩
    rcases le_total a b with h | h
    · exact (Sub.cut_le_sup ..).trans ((sup_le (ray_mono hδ h) (ray_mono hδ hb)).trans (Sub.le_cut ..))
    rcases le_or_gt a R with h' | h'
    · exact Sub.cut_mono (x.antitone_step h) (ray_mono hδ h') (ray_mono hδ hb)
    · simp only [f, hx.bot a h', Sub.bot_cut]
      exact (ray_mono hδ hb).trans (Sub.le_cut ..)
  obtain ⟨Y, hY⟩ := Lat.exists_isLUB (range_nonempty f) ⟨_, key le_rfl⟩
  refine ⟨Y, fun a => (Sub.cut_le_iff.1 (hY.1 ⟨a, rfl⟩)).2, fun b => ?_⟩
  rcases le_total b (-R) with h | h
  · simp [hx.top b h]
  · exact (joinGE_iff ((hY.2 (key h)).trans (Sub.cut_le_sup ..)) le_sup_right).2
      ((hY.2 (key h)).trans (Sub.cut_mono le_rfl le_sup_left le_rfl))

theorem le_of_joinGE_of_meetLE (hδ : 0 ≤ δ) (hx : x.IsBounded R)
    (hY : ∀ a : ℝ, JoinGE (x.step a) (a • δ +ᵥ E.o) Y) (hZ : ∀ a : ℝ, MeetLE (x.step a) (a • δ +ᵥ E.o) Z) :
    Y ≤ Z := by
  obtain ⟨X, meet, join⟩ := exists_between hδ hx
  have : Z ⊓ X = Y ⊔ X := eq_of_le_of_val_le (inf_le_right.trans le_sup_right) <|
    (val_le_of_joinGE hδ hx fun a => (hY a).sup (join a)).trans (le_val_of_meetLE hδ hx fun a => (hZ a).inf (meet a))
  exact le_sup_left.trans (this ▸ inf_le_left)

theorem vadd_red (t s : ℝ) (δ : Λ) (S : E.Sub) :
    t • δ +ᵥ S.red (s • δ) = S.cut (t • δ +ᵥ E.o) ((t - s) • δ +ᵥ E.o) := by
  rw [Sub.red, Sub.vadd_cut, ← neg_smul, ray_add, sub_eq_add_neg]

theorem relVal_clamp_le (Y Y' X Z : E.Lat) : relVal (Y ⊓ X ⊔ Z) (Y' ⊓ X ⊔ Z) ≤ relVal Y Y' := by
  linarith [relVal_sup_sup_le (Y ⊓ X) (Y' ⊓ X) Z, relVal_inf_add_relVal_sup_le Y Y' X X,
    relVal_nonneg (Y ⊔ X) (Y' ⊔ X), relVal_eq_zero_iff.2 (le_refl X)]

end FontaineMazurTheory.Pairing
