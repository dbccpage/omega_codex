import Gln.GaussianModel.RankTwo.Planes.Codes.ReducedTests
import Gln.GaussianModel.RankTwo.Planes.Codes.Sites

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Lattices Pascal Shadow Filter Matrix Topology
open GaussianFoundations.Motives (Qbar)
open Letters (Level reduce)
open scoped MatrixGroups
variable {τ : Scale} {T κ μ : Type} [Finite μ] {α : Qbar} {s w s' w' h h' ε r : ℝ} {L : Lin} [World L] {W : AllFields τ L} (F : Frame W (area τ))
  {V : L.Div} {Λ Λ' : Submodule FldInt Pt} {P Q : Board}

namespace Rows
variable (R : Rows τ T μ Λ)

@[reducible] def ofCells [Fintype T] (Z : T → τ → Finset Pt) (A : ∀ t, Space (area τ) (fun i => Z t i) κ) (ϱ : ℝ)
    (b : ∀ t i, ∀ a ∈ Z t i, ∀ j, ‖(a j : Adele)‖ ≤ ϱ * fldRoot (τ.N i) ^ 2) (m : ∀ t i, ∀ a ∈ Z t i, a ∈ Λ) : Rows τ T (T × κ) Λ where
  ι i := Σ t, Z t i
  space := .pi A
  col := Prod.fst
  pt _ u := u.2.1
  mem _ u := m _ _ _ u.2.2
  bounded := ⟨ϱ, .of_forall fun _ u => b _ _ _ u.2.2⟩
  inj _ _ _ e := Sigma.subtype_ext (congrArg Prod.snd e) (congrArg Prod.fst e)

theorem has_ofCells [Fintype T] {Z : T → τ → Finset Pt} {A ϱ b m} (h : ∀ t, (area τ).Ratio (fun i => (Z t i).card) r) :
    (ofCells (κ := κ) (Λ := Λ) Z A ϱ b m).Has (Fintype.card T * r) := by
  simpa [Has, Width.Ratio, Finset.sum_div] using tendsto_finsetSum .univ fun t _ => h t

@[reducible] def map (A : Matrix (Fin 2) (Fin 2) FldInt) (inj : Function.Injective A.mulVec) (m : ∀ a ∈ Λ, A *ᵥ a ∈ Λ') : Rows τ T μ Λ' where
  __ := R
  pt i u := A *ᵥ R.pt i u
  mem i u := m _ (R.mem i u)
  bounded := let ⟨ϱ, b⟩ := R.bounded
    let ⟨C, l⟩ := Finite.exists_le fun j => (‖(A j 0 : Adele)‖ + ‖(A j 1 : Adele)‖) * ϱ
    ⟨C, b.mono fun i b u j => by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul]
      grw [norm_add_le, norm_mul_le, norm_mul_le, b, b, ← l j]; exact le_of_eq (by ring)⟩
  inj i := (inj.prodMap Function.injective_id).comp (R.inj i)

omit [Finite μ] in
theorem label_map (A inj m i u) : (R.map (Λ' := Λ') A inj m).label i u = (A *ᵥ (R.label i u).1, (R.label i u).2) := rfl

theorem low_map [Heights] (R : Rows τ T μ P.pts) (m : Modulus W V) {A C k} (inj into) (onto : ∀ t ∈ Q.pts, ∃ a ∈ P.pts, A *ᵥ a = t)
    (wt : P.Weights Q A) (wt' : Q.Weights P C)
    (inv : ∀ a, C *ᵥ A *ᵥ a = auxMu ^ (k : ℕ) • a) : (R.map (Λ' := Q.pts) A inj into).low Q.α Q.s Q.w F V = R.low P.α P.s P.w F V := by
  obtain ⟨d⟩ := nonempty_depth m
  refine le_antisymm (iSup_le fun Φ => ?_) (iSup_le fun Φ => ?_) <;> obtain ⟨K, _, n⟩ := Φ.int
  · refine R.le_low F d P.s.pos P.w.pos _ ((R.map A inj into).entries m Φ) K (n.mono fun i n v => ?_)
    obtain ⟨g, I, e⟩ := (n v).transport (k := 0) (leg_pos Q.s.pos i) (leg_pos Q.w.pos i) (fun _ => wt.polys (Nat.cast_pos.2 (τ.N_pos i)))
      fun a h => ⟨_, into a h, by rw [pow_zero, one_smul]⟩
    exact ⟨g, I, fun u => by simpa only [e _ (A *ᵥ R.pt i u) (by rw [pow_zero, one_smul]), mat_apply, sub_self] using d.dvd_zero⟩
  · refine (R.map A inj into).le_low F d Q.s.pos Q.w.pos _ (R.entries m Φ) K (n.mono fun i n v => ?_)
    obtain ⟨g, I, e⟩ := (n v).transport (Λ' := Q.pts) (leg_pos P.s.pos i) (leg_pos P.w.pos i) (fun _ => wt'.polys (Nat.cast_pos.2 (τ.N_pos i)))
      fun t h => (onto t h).imp fun a h => ⟨h.1, h.2 ▸ inv a⟩
    exact ⟨g, I, fun u => by simpa only [e _ _ (inv _), mat_apply, sub_self] using d.dvd_zero⟩

theorem vary_weights [Ample Λ] [Basics] [Heights] (m : Modulus W V) (hs : 0 < s) (hw : 0 < w) (a : s ≤ s') (b : w ≤ w') :
    Vary (s' * w' - s * w) (R.test α s w F V) (R.test α s' w' F V) :=
  (Vary.of_le (coloured_mono _) (R.low_mono F hs hw a b)).weaken (R.excess_low_le F m hs hw a b)

end Rows

namespace Grid
variable (Γ : Grid) {ν : Ideal FldInt} [Letters.Clear ν] (ℓ ℓ' : Level ν)

variable (τ P) in
abbrev rows := Rows.ofCells (fun t i => Γ.tile ℓ P (τ.N i) t) (Γ.space τ ℓ P) _ (fun t _ a h => (Γ.exists_radius P).choose_spec _ t.1 a (Γ.tile_subset h))
  fun _ _ _ h => ((Γ.mem_tile ℓ).1 h).2.2

theorem label_rows {i} (u) : (Γ.rows τ P ℓ).label i u = (u.2.1, u.1) := rfl

variable (P) in
theorem has_rows : (Γ.rows τ P ℓ).Has (Γ.unit P) := by
  rw [← mul_div_cancel₀ (Γ.unit P) (b := (Fintype.card (Γ.Tile ν) : ℝ)) (by positivity)]
  exact Rows.has_ofCells (Z := fun t i => Γ.tile ℓ P (τ.N i) t) (Γ.ratio_tile ℓ P)

theorem vary_inner (α s w) (m : Modulus W V) (P) (R : Rows τ (Γ.Tile ν) μ Λ) (eq : P.pts = Λ) (h : R.Has r) (e : 0 ≤ ε)
    (c : ∀ᶠ i in τ.𝒰, ∀ (t : Γ.Tile ν) a, colour ℓ a = t.2 ∧ a ∈ P.pts → (∀ u, (∀ j, |coord u j - coord (site P (τ.N i) a) j| ≤ ε) → Γ.In t.1 u) → ∃ v, R.label i v = (a, t)) :
    Vary (r - Γ.unit P + 8 * fldDeg * ε / Γ.mesh * Γ.unit P) ((Γ.rows τ P ℓ).test α s w F V) (R.test α s w F V) := by
  classical
  subst eq
  obtain ⟨Z, z, o, k⟩ : ∃ Z : Γ.Tile ν → τ → Finset Pt,
      (∀ t, (area τ).Ratio (fun i => (Z t i).card) (max (Γ.mesh - 2 * ε) 0 ^ (2 * fldDeg) * (P.s * P.w) / Fintype.card (Letters.Colour ν))) ∧
      (∀ {t i a}, a ∈ Z t i → colour ℓ a = t.2 ∧ a ∈ P.pts) ∧ ∀ {t i a}, a ∈ Z t i → ∀ u, (∀ j, |coord u j - coord (site P (τ.N i) a) j| ≤ ε) → Γ.In t.1 u := by
    refine ⟨fun t i => {a ∈ points P (τ.N i) (fun j => t.1 j * Γ.mesh + ε) (Γ.mesh - 2 * ε) | colour ℓ a = t.2 ∧ a ∈ P.pts}, fun t => ?_,
      fun h => (Finset.mem_filter.1 h).2, fun {t i a} h u d j => ?_⟩
    · have := ratio_area (τ := τ) (tendsto_colour ℓ P (fun j => t.1 j * Γ.mesh + ε) (Γ.mesh - 2 * ε) t.2); exact this
    have := mem_points.1 (Finset.mem_filter.1 h).1 j; have := abs_le.1 (d j); constructor <;> linarith
  have l {t i a} (h : a ∈ Z t i) := (Γ.mem_tile ℓ).2 ⟨k h (site P (τ.N i) a) (by simp [e]), o h⟩
  let I := Rows.ofCells Z (fun t => (nonempty_space (t := max (Γ.mesh - 2 * ε) 0 ^ (2 * fldDeg) * (P.s * P.w) / Fintype.card (Letters.Colour ν))
    (by simpa only [Fintype.card_coe] using z t)).some) _ (fun t i a h => (Γ.exists_radius P).choose_spec _ t.1 a (Γ.tile_subset (l h))) fun _ _ _ h => (o h).2
  have H : I.Has _ := Rows.has_ofCells z
  refine (((Γ.rows τ P ℓ).vary_subset α s w F I m (Γ.has_rows P ℓ) H (.of_forall fun i v => ⟨⟨v.1, _, l v.2.2⟩, rfl⟩)).join
    (R.vary_subset α s w F I m h H (c.mono fun i c v => c _ _ (o v.2.2) (k v.2.2))).swap).weaken ?_
  have q := Γ.mesh_pos
  have : 1 + (2 * fldDeg : ℕ) * ((Γ.mesh - 2 * ε) / Γ.mesh - 1) ≤ (max (Γ.mesh - 2 * ε) 0 / Γ.mesh) ^ (2 * fldDeg) :=
    le_trans (by gcongr; exact le_max_left ..) (one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (by positivity)) _)
  rw [div_pow, le_div_iff₀ (by positivity)] at this
  grw [card_mul, ← this, unit, ← Γ.n_mul, mul_pow]
  exact le_of_eq (by push_cast; field)

variable (V P) in
def test (X : Marks (Γ.Tile ν) F.sites V) : ℝ := (Γ.rows τ P ℓ).test P.α P.s P.w F V X / Γ.unit P

variable (V h P Q) in
abbrev Alike : Prop := Vary h (Γ.test F V P ℓ) (Γ.test F V Q ℓ')

variable {ℓ ℓ'} in
theorem alike_one (m : Modulus W V) : Γ.Alike 1 F V P Q ℓ ℓ' :=
  have a (P) (ℓ : Level ν) : Antitone (Γ.test F V P ℓ) := fun _ _ l => div_le_div_of_nonneg_right (Rows.antitone_test _ _ _ F _ l) (Γ.unit_pos P).le
  have b (P) (ℓ : Level ν) X : Γ.test F V P ℓ X ∈ Set.Icc 0 1 :=
    have := Rows.test_le P.α P.s P.w F _ m (Γ.has_rows P ℓ) X
    ⟨div_nonneg this.1 (Γ.unit_pos P).le, div_le_one_of_le₀ this.2 (Γ.unit_pos P).le⟩
  ⟨_, _, a Q ℓ', a P ℓ, fun X => ⟨b Q ℓ' X, b P ℓ X, add_comm ..⟩⟩

theorem unit_eq {A} (wt : P.Weights Q A) : Γ.unit P = Γ.unit Q := by obtain ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ := wt <;> rw [unit, a, b, unit]; ring

variable [Heights]

theorem alike_change (m : Modulus W V) (A : Matrix (Fin 2) (Fin 2) FldInt) {υ : Level ν} (c : υ.1 = A.map Letters.residue)
    (pts : ∀ t, t ∈ Q.pts ↔ ∃ a ∈ P.pts, A *ᵥ a = t) (ax : Q.axes * A.map (toArch ·) = P.axes) (wt : P.Weights Q A) : Γ.Alike 0 F V P Q (ℓ * υ) ℓ := by
  have u := Γ.unit_eq wt
  obtain ⟨inj, k, C, wt', inv⟩ := exists_inverse (fun t => (pts t).1) ax wt
  have into a (h : a ∈ P.pts) := (pts _).2 ⟨a, h, rfl⟩
  let R := Γ.rows τ P (ℓ * υ)
  let R' := R.map A inj into
  have l := R.low_map F m inj into (fun t => (pts t).1) wt wt' inv
  have v := ((Γ.rows τ Q ℓ).vary_subset Q.α Q.s Q.w F R' m (Γ.has_rows Q ℓ) (Γ.has_rows P _) (.of_forall fun i v =>
    ⟨⟨v.1, A *ᵥ v.2.1, by rw [mem_tile, site_mulVec ax, ← colour_mul ℓ c]; exact ((Γ.mem_tile _).1 v.2.2).imp_right (.imp_right (into _))⟩,
      (Γ.label_rows ℓ _).trans (by rw [Rows.label_map, Γ.label_rows])⟩)).swap.divide (Γ.unit_pos Q).le
  rw [show (Γ.unit Q - Γ.unit P) / Γ.unit Q = 0 by rw [u, sub_self, zero_div]] at v
  unfold Alike test Rows.test; rw [← l, u]; exact v

def lip : ℝ := 16 + 8 * fldDeg * speed * Γ.n + 24 / Γ.side ^ (2 * fldDeg)

omit [Heights] in
theorem one_le_lip : 1 ≤ Γ.lip := by
  have := speed_nonneg; have := Γ.side_pos
  rw [lip, add_assoc]; exact le_add_of_le_of_nonneg (by simp) (by positivity)

theorem alike_close [Basics] (m : Modulus W V) {v a b} (ka : ‖a‖ ≤ h) (kb : ‖b‖ ≤ h) (kv : move v ≤ h) (eB : Q.B = v * P.B)
    (es : Q.s = a * P.s) (ew : Q.w = b * P.w) (eα : P.α = Q.α) (eA : Q.area = a * b * P.area) (eI : Q.ideal = P.ideal) : Γ.Alike (Γ.lip * h) F V P Q ℓ ℓ := by
  have z := (norm_nonneg' _).trans ka
  rcases le_total 1 h with l | l
  · exact (Γ.alike_one F m).weaken (one_le_mul_of_one_le_of_one_le Γ.one_le_lip l)
  have near {a : Leg} (k : ‖a‖ ≤ h) : |(a - 1 : ℝ)| ≤ 2 * h := by
    have k : |a.log.1| ≤ h := (norm_fst_le a.log).trans k
    exact (Real.abs_exp_sub_one_le (k.trans l)).trans (by linarith)
  obtain ⟨a₁, a₂⟩ := abs_le.1 (near ka); obtain ⟨b₁, b₂⟩ := abs_le.1 (near kb)
  have ab : |(a * b - 1 : ℝ)| ≤ 8 * h := abs_le.2 ⟨by nlinarith [a.pos, b.pos], by nlinarith [a.pos, b.pos]⟩
  have := Γ.side_pos; have := Γ.mesh_pos; have := speed_nonneg
  have sp {r N x} := exists_speed.choose_spec.2 (P := P) (r := r) (N := N) (x := x) ka kb kv l eB eA
  replace es : (Q.s : ℝ) = a * P.s := es ▸ Leg.coe_mul ..
  replace ew : (Q.w : ℝ) = b * P.w := ew ▸ Leg.coe_mul ..
  have u : Γ.unit Q = a * b * Γ.unit P := by rw [unit, unit, es, ew]; ring
  have pts : P.pts = Q.pts := by rw [Board.pts, ← eI]; rfl
  have v₁ := Γ.vary_inner (ε := speed * h * Γ.side) F ℓ Q.α P.s P.w m P _ pts (Γ.has_rows Q ℓ) (by positivity) <| .of_forall fun i t x y k =>
    ⟨⟨t, x, (Γ.mem_tile ℓ).2 ⟨k _ (sp (k (site P (τ.N i) x) fun _ => by rw [sub_self, abs_zero]; positivity).abs_le), pts ▸ y⟩⟩, rfl⟩
  have v₂ := (Γ.rows τ Q ℓ).vary_weights (α := Q.α) (s' := (1 + 2 * h) * P.s) (w' := (1 + 2 * h) * P.w) F m P.s.pos P.w.pos
    (le_mul_of_one_le_left P.s.pos.le (by linarith)) (le_mul_of_one_le_left P.w.pos.le (by linarith))
  have v₃ := (Γ.rows τ Q ℓ).vary_weights (α := Q.α) (s' := (1 + 2 * h) * P.s) (w' := (1 + 2 * h) * P.w) F m Q.s.pos Q.w.pos
    (es.trans_le (mul_le_mul_of_nonneg_right (by linarith) P.s.pos.le)) (ew.trans_le (mul_le_mul_of_nonneg_right (by linarith) P.w.pos.le))
  unfold Alike test; rw [eα]
  refine ((((v₁.join v₂).join v₃.swap).divide (Γ.unit_pos P).le).join
    (.of_units (Rows.antitone_test _ _ _ F _) (Rows.test_le _ _ _ F _ m (Γ.has_rows Q ℓ)) _ _)).weaken ?_
  have := Γ.unit_pos P
  rw [u, es, ew, abs_sub_comm, show (Γ.unit P)⁻¹ - (a * b * Γ.unit P : ℝ)⁻¹ = (a * b - 1) / (a * b * Γ.unit P) by field, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < a * b * Γ.unit P)]
  calc _ = (a * b - 1 : ℝ) + 8 * fldDeg * speed * Γ.n * h + (8 * h + 8 * h ^ 2 - (a * b - 1)) / Γ.side ^ (2 * fldDeg) + |(a * b - 1 : ℝ)| := by rw [mesh, unit]; field
    _ ≤ 8 * h + 8 * fldDeg * speed * Γ.n * h + 24 * h / Γ.side ^ (2 * fldDeg) + 8 * h := by
        have := abs_le.1 ab; gcongr ?_ + _ + ?_ / _ + ?_ <;> nlinarith only [this.1, this.2, l, z]
    _ = _ := by rw [lip]; ring

end Grid
end RankTwoForms.Planes.Codes
