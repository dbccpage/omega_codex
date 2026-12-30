import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Idempotent
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.ThreeCirclesRegion
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.LogarithmBump
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.OrbitTubes
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Refinement

noncomputable section
namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Leaf.Roots Leaf.Curve Filter Topology Matrix Set
open Leaf.Potential (Modulus Walled Edge Centres circleBoundedFamilies Affine)
open SteinbergForms.Atom (Region)
open scoped NNReal

variable [SteinbergRankThree.Datum] {m r : ℕ} {I O : Type} {𝒰 : Ultrafilter I} {out : I → O} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} {P W : Set (Pt (m + 1))}
  {ρ : Pt (m + 1) → ℝ≥0} {s t : ℝ} {c : ℝ≥0} {D : I → Set (Roots ℂ_[ℓ])}

instance : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩

omit [SteinbergRankThree.Datum] in
theorem uniformly {X : Type} [Nonempty X] {p q : I → X → Prop} (h : ∀ z : I → X, (∀ᶠ i in 𝒰, p i (z i)) → ∀ᶠ i in 𝒰, q i (z i)) : ∀ᶠ i in 𝒰, ∀ z, p i z → q i z :=
  RankTwoForms.Weight.eventually_forall fun z => Ultrafilter.eventually_imp.2 (h z)

theorem bounded_smul (h : Leaf.Bounded W) (d : A.det ≠ 0) : Leaf.Bounded ((A • ·) '' W) := Filling.Cells.bounded_of_tame (h.tame.smul d)

theorem inv_smul_smul' (d : A.det ≠ 0) (z : Pt (m + 1)) : A⁻¹ • A • z = z := by rw [smul_smul, nonsing_inv_mul _ d.isUnit, one_smul]

theorem bounded_comap (h : Leaf.Bounded W) (d : A.det ≠ 0) : Leaf.Bounded {z | A • z ∈ W} :=
  (bounded_smul (A := A⁻¹) h (by simpa)).subset fun z i => ⟨_, i, inv_smul_smul' d z⟩

theorem modulus_comp {φ : Pt (m + 1) → Pt (m + 1)} (l : MapsTo φ W P) (h : ∀ g, Analytic P g → Analytic W (g ∘ φ)) : Modulus P ρ → Modulus W fun z => ρ (φ z)
  | ⟨f, ⟨q, o, k⟩, e⟩ => ⟨f ∘ φ, ⟨q, o, fun ε p => let ⟨g, a, k⟩ := k ε p; ⟨_, h g a, fun _ i => k _ (l i)⟩⟩, fun _ i => e _ (l i)⟩

theorem modulus_smul : Modulus ((A • ·) '' W) ρ → Modulus W fun z => ρ (A • z) := modulus_comp (mapsTo_image ..) fun g ⟨s, h⟩ =>
  (s.exists_comp A 1).imp fun _ k => by simp only [Shtuka.translate_one] at k; exact (k _ g h).subset fun _ => mem_image_of_mem _

def Global (ρ : Pt (m + 1) → ℝ≥0) : Prop := ∀ ⦃W⦄, Leaf.Bounded W → Modulus W ρ

theorem Global.smul (h : Global ρ) (d : A.det ≠ 0) : Global fun z => ρ (A • z) := fun _ b => modulus_smul (h (bounded_smul b d))

theorem Global.transpose (h : Global ρ) : Global (ρ ·.transpose) := fun _ b =>
  modulus_comp (fun _ => id) (fun _ => .imp fun _ => Filling.Cells.Mass.analytic_transpose) (h (Grids.bounded_transpose b))

@[simp] theorem side_transpose (z : Pt (m + 1)) (k) : Shtuka.side z.transpose k = z.side k := by simp [Shtuka.side]

@[simp] theorem scaled_transpose (u k) (z : Pt (m + 1)) (i j) : scaled u k z.transpose i j = scaled u k z j i := by
  simp only [scaled, Shtuka.column, show z.transpose.mat = z.matᵀ from rfl, ← adjugate_transpose]; split <;> rfl

theorem dot_scaled (u k f) (z : Pt (m + 1)) : f ⬝ᵥ scaled u k z 0 = scale m u k * f ⬝ᵥ z.column k 0 := dotProduct_smul (scale m u k) f (z.column k 0)

theorem global_dot (u k f) : Global fun z : Pt (m + 1) => (z.side k).leg (f ⬝ᵥ scaled u k z 0) := fun _ b =>
  ⟨_, b.leading_column k 0 (scale m u k • f), by simp [dot_scaled]⟩

theorem global_pair (u k j a b) : Global fun z : Pt (m + 1) => (z.side k).leg (scaled u k z 0 j * a - b * scaled u k z 0 0) := by
  convert global_dot u k (Pi.single j a - Pi.single 0 b) using 3
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm a]

theorem global_log (c : ℂ_[ℓ]) (a b d : Cl) (j k) : Global fun z : Pt (m + 1) => ‖c * toC (z.log j k * a - b * z.log 0 0 - d)‖₊ := fun W h =>
  have C := (analytic W).algebraMap_mem
  .of_leading ((Leading.const c).mul (.of_analytic (show _ ∈ analytic W from sub_mem (sub_mem (mul_mem ⟨Classical.ofNonempty, h.analytic_log _ j k⟩ (C a)) (mul_mem (C b) ⟨Classical.ofNonempty, h.analytic_log _ 0 0⟩)) (C d))))

theorem region {ι κ : Type} [Finite ι] [Finite κ] {φ : ι → _} {h : κ → _} {g D} {s t d : ℚ} (disc : ∃ (c : _) (q : ℚ), D = {b : Roots ℂ_[ℓ] | ‖b - c‖₊ ≤ pw q})
    (Φ : ∀ i, Global (φ i)) (H : ∀ i, Global (h i)) (G : ∀ W, Leaf.Bounded W → (∀ i, Above W (h i)) → ∀ j, Modulus W ((g : _ → _) j)) (bd : Leaf.Bounded P)
    (eq : ∀ z, z ∈ P ↔ Close r (A • z) ∧ (∀ i, φ i z ≤ pw t) ∧ (∀ i, pw d ≤ h i z) ∧ z.base ∈ D ∧ ∀ j, g j z ≤ pw s)
    (lt : ∀ z ∈ P, (∀ j k, ‖(A • z).log j k‖₊ < pw r * pw 2) ∧ ∀ i, φ i z < pw t) : Region P {z | ∃ i, h i z = pw d} g s := by
  obtain ⟨⟨W, sub, e⟩, c, q, rfl⟩ := And.intro (Edge.exists_of_bounded bd) disc
  have b := e.1.1
  have w₁ := Walled.all (S := P) (B := {z | z ∈ P → ∃ i, h i z = pw d}) ⟨_, e, by simp⟩ (fun p => ⟨.of_analytic (analytic_gap (r := r) A W p), .pw 2, .const (negPower_pos _)⟩)
    fun z _ k p e i => (((lt z i).1 p.1 p.2).ne (by rw [← log_gap, Tight.log_eq (r := r) (by simpa [Tight] using k p)]; simpa using e)).elim
  have w₂ := w₁.all (fun i => ⟨(Φ i b).subset (sep_subset ..), .pw t, .const (negPower_pos _)⟩) fun z _ _ k e i => (((lt z i).2 k).ne e).elim
  refine ⟨_, c, q, w₂.ge (fun _ => d) (fun i => (H i b).subset fun _ h => h.1.1) fun _ _ i e _ => ⟨i, e⟩,
    G _ (b.subset fun _ h => h.1.1.1) fun i => ⟨_, negPower_pos d, fun _ h => h.2 i⟩, Set.ext fun z => ?_⟩
  have := @sub z
  simp only [eq, Close, Tight, mem_ofPred_eq, Prod.forall, Rat.cast_ofNat] at this ⊢; tauto

variable (m c) in
def home : Set (Pt (m + 1)) := {z | (IsNearStandardTorsion z ∧ c ≤ ‖log z.base‖₊) ∧ ∀ k, 2⁻¹ ≤ ‖z.form k ((1 : Potential.Axes m) k 0)‖₊}

theorem bounded_snug_and_le_norm_log (p : 0 < c) : Leaf.Bounded {z : Pt (m + 1) | IsNearStandardTorsion z ∧ c ≤ ‖log z.base‖₊} := by
  obtain ⟨R, l, H⟩ := exists_norm_le Cl (max (pw 3) base)
  refine ⟨R, l, c, p, fun z h => ⟨(pi_norm_le_iff_of_nonempty _).2 fun i => (pi_norm_le_iff_of_nonempty _).2 fun j => H _ ?_, h.2⟩⟩
  rw [← sub_add_cancel (z.entry i j) ((1 : Matrix _ _ ℚ_[ℓ]) i j • unity)]
  exact height_add_le (le_sup_of_le_left (h.1 i j)) (by rw [Matrix.one_apply]; split <;> simp)

theorem leafBounded_region (p : 0 < c) : Leaf.Bounded (home m c) := (bounded_snug_and_le_norm_log p).subset fun _ => And.left
theorem affine_one_region : Affine 1 (home m c) := fun k => ⟨2⁻¹, by simp, fun _ h => h.2 k⟩

variable (m r 𝒰 out c D) in
structure Centre where
  A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]
  u : I → ℂ_[ℓ]
  y : I → Pt (m + 1)
  det : A.det ≠ 0
  big : 3 ≤ r
  pos : 0 < c
  disc (i) : ∃ (c : _) (q : ℚ), D i = {b | ‖b - c‖₊ ≤ pw q}
  off : ∀ᶠ i in 𝒰, c ≤ ‖u i‖₊
  near : ∀ᶠ i in 𝒰, ∀ b ∈ D i, (A.det • b - unity).height ≤ pw 4 ∧ ‖(u i)⁻¹ * log (A.det • b) - 1‖₊ ≤ pw 1
  tiny {δ : O → ℝ≥0} : (∀ o, 0 < δ o) → ∀ᶠ i in 𝒰, ∀ b ∈ D i, ‖A.det • b - (y i).base‖₊ ≤ δ (out i)
  fit : ∃ s ≥ 5, ∀ᶠ i in 𝒰, Fit (m + 1) r s ‖u i‖₊
  close : ∀ᶠ i in 𝒰, Close r (y i)
  central : Central 𝒰 u y

theorem gap_transpose (z : Pt (m + 1)) (j k) : gap z.transpose j k = gap z k j := by simp [gap, one_apply, eq_comm]
theorem Close.transpose {z : Pt (m + 1)} (h : Close r z) : Close r z.transpose := fun j k => gap_transpose z j k ▸ h k j
theorem Close.isNearStandardTorsion_of_close {z : Pt (m + 1)} (h : Close r z) (l : 3 ≤ r) : IsNearStandardTorsion z := fun j k => (h j k).height.trans (negPower_anti (mod_cast l))

theorem idem_transpose (u) (z : Pt (m + 1)) (j k) : idem u z.transpose j k = idem u z k j := by
  rw [idem, idem, of_apply, of_apply, Shtuka.log, Shtuka.log, Shtuka.entry_transpose]

theorem IsNearStandardTorsion.transpose {z : Pt (m + 1)} (h : IsNearStandardTorsion z) : IsNearStandardTorsion z.transpose := fun j k => by rw [gap_transpose]; exact h k j

theorem Central.transpose {l : Filter I} {u} {z : I → Pt (m + 1)} (h : Central l u z) : Central l u (z · |>.transpose) :=
  ⟨⟨⟨h.snug.mono fun _ => IsNearStandardTorsion.transpose, by simpa only [Shtuka.base_transpose] using h.near, fun j k => (h.le k j).congr fun _ => idem_transpose ..,
    by simpa only [Shtuka.base_transpose] using h.base_le⟩, by simpa only [Shtuka.base_transpose] using h.base⟩, h.unit.congr fun _ => by rw [idem_transpose]⟩

theorem form_single {z : Pt (m + 1)} (o : log z.base ≠ 0) (k j) : ‖z.form k ((1 : Potential.Axes m) k j)‖₊ = z.wall k (Pi.single j 1) := by
  rw [z.wall_eq o]; congr; ext i; simp [one_apply, Pi.single_apply, eq_comm]

theorem gap_eq {z : Pt (m + 1)} {u} {j : Fin 2 × Fin m} (o : log z.base ≠ 0) (h : (z.side j.1).leg (scaled u j.1 z 0 0) ≠ 0) (a) :
    ‖Potential.gap 1 j a z‖₊ = (z.side j.1).leg (scaled u j.1 z 0 j.2.succ - a * scaled u j.1 z 0 0) / (z.side j.1).leg (scaled u j.1 z 0 0) := by
  have e (i) : (1 : Potential.Axes m) j.1 i ⬝ᵥ scaled u j.1 z 0 = scaled u j.1 z 0 i := by simp [dotProduct, one_apply]
  rw [← e, dot_scaled, map_mul, z.leg_column o] at h
  rw [← e, ← e, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  simp only [dot_scaled, map_mul, z.leg_column o, Potential.gap, nnnorm_div]
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul h), mul_div_mul_right _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))]

namespace Centre
variable (C : Centre m r 𝒰 out c D) {z : I → Pt (m + 1)}

def transpose : Centre m r 𝒰 out c D :=
  { C with y := (C.y · |>.transpose), tiny := fun h => by simpa using C.tiny h, close := C.close.mono fun _ => Close.transpose, central := C.central.transpose }

def dist (i : I) (p : Fin (m + 1) × Fin (m + 1)) (z : Pt (m + 1)) : ℝ≥0 := ‖idem (C.u i) (C.A • z) p.1 p.2 - idem (C.u i) (C.y i) p.1 p.2‖₊

def ball (i : I) (t : ℝ) : Set (Pt (m + 1)) := {z | IsNearStandardTorsion (C.A • z) ∧ z.base ∈ D i ∧ ∀ p, C.dist i p z ≤ pw t}

theorem ball_anti {i} (l : s ≤ t := by norm_num) : C.ball i t ⊆ C.ball i s := fun _ h => ⟨h.1, h.2.1, fun p => (h.2.2 p).trans (negPower_anti l)⟩

theorem global_dist (i p) : Global (C.dist i p) := by
  simpa [mul_sub] using! (global_log (C.u i)⁻¹ 1 0 ((C.y i).log p.1 p.2) p.1 p.2).smul C.det

theorem like (h : ∀ᶠ i in 𝒰, z i ∈ C.ball i t) : Like 𝒰 C.u t C.y (C.A • z ·) := fun j k => .of_le (h.mono fun _ h => h.2.2 (j, k))

theorem mem_ball (h : ∀ᶠ i in 𝒰, IsNearStandardTorsion (C.A • z i) ∧ (z i).base ∈ D i) (k : Like 𝒰 C.u t C.y (C.A • z ·)) (l : s < t := by norm_num) : ∀ᶠ i in 𝒰, z i ∈ C.ball i s := by
  filter_upwards [h, eventually_all.2 fun p : _ × _ => k p.1 p.2 s l] with i h k using ⟨h.1, h.2, k⟩

theorem logNearIdempotent_of_snug (h : ∀ᶠ i in 𝒰, IsNearStandardTorsion (C.A • z i) ∧ (z i).base ∈ D i) (l : ∀ j k, Wee 𝒰 0 fun i => idem (C.u i) (C.A • z i) j k) : LogBaseAsymptotic 𝒰 C.u (C.A • z ·) := by
  have k := C.near.mp (h.mono fun _ h k => k _ h.2)
  simp only [← Shtuka.base_smul] at k
  have b : Wee 𝒰 1 fun i => (C.u i)⁻¹ * log (C.A • z i).base - 1 := .of_le (k.mono fun _ => And.right)
  exact ⟨⟨h.mono fun _ => And.left, k.mono fun _ => And.left, l, (b.mono.add .one).congr⟩, b⟩

theorem of_ball (h : ∀ᶠ i in 𝒰, z i ∈ C.ball i t) (p : 0 < t := by norm_num) : Central 𝒰 C.u (C.A • z ·) :=
  ⟨C.logNearIdempotent_of_snug (h.mono fun _ h => ⟨h.1, h.2.1⟩) fun j k => (((C.like h j k).mono p.le).add (C.central.le j k)).congr, ((C.like h 0 0).unit p).2 C.central.unit⟩

theorem base_near (h : ∀ᶠ i in 𝒰, z i ∈ C.ball i t) : ∀ δ > 0, ∀ᶠ i in 𝒰, ‖(C.A • z i).base - (C.y i).base‖₊ ≤ δ := fun _ p => by
  filter_upwards [h, C.tiny fun _ => p] with i h k using Shtuka.base_smul (z i) C.A ▸ k _ h.2.1

theorem norm_eq {u b : ℂ_[ℓ]} (h : ‖u⁻¹ * b - 1‖₊ < 1) : ‖b‖₊ = ‖u‖₊ :=
  eq_of_div_eq_one (by simpa [div_eq_inv_mul] using Valuation.map_eq_of_sub_lt NormedField.valuation (x := 1) (y := u⁻¹ * b) (by simpa using h))

theorem norm_log : ∀ᶠ i in 𝒰, ∀ z : Pt (m + 1), z.base ∈ D i → ‖log (C.A • z).base‖₊ = ‖C.u i‖₊ :=
  C.near.mono fun _ h z k => z.base_smul C.A ▸ norm_eq ((h _ k).2.trans_lt (powNeg_lt_one_iff.2 one_pos))

theorem bounded : ∃ B, Leaf.Bounded B ∧ ∀ᶠ i in 𝒰, ∀ z : Pt (m + 1), IsNearStandardTorsion (C.A • z) → z.base ∈ D i → z ∈ B :=
  ⟨_, bounded_comap (bounded_snug_and_le_norm_log C.pos) C.det, by filter_upwards [C.norm_log, C.off] with i e o z a b using ⟨a, o.trans (e z b).ge⟩⟩

theorem mem_baseRegion (h : Central 𝒰 C.u z) : ∀ᶠ i in 𝒰, z i ∈ home m c := by
  filter_upwards [h.snug, h.off, C.off, h.base 2⁻¹ (by norm_num), eventually_all.2 fun k => (h.coord k).eventually_const_le two_inv_lt_one] with i s o l e w
  exact ⟨⟨s, l.trans (norm_eq (e.trans_lt (powNeg_lt_one_iff.2 (by simp)))).ge⟩, fun k => (w k).trans (form_single o ..).ge⟩

theorem log_lt : ∀ᶠ i in 𝒰, ∀ (z : Pt (m + 1)) j k, ‖idem (C.u i) z j k‖₊ ≤ pw (-4) → ‖z.log j k‖₊ < pw r * pw 2 := by
  obtain ⟨s, l, F⟩ := C.fit
  filter_upwards [F, C.off] with i F o z j k h
  rw [idem, of_apply, nnnorm_mul, nnnorm_inv, nnnorm_toC, inv_mul_le_iff₀ (C.pos.trans_le o)] at h
  grw [h, F.hi]; simp only [← pw_add]; exact powNeg_lt_powNeg_iff.2 (by linarith [show (5 : ℝ) ≤ s from mod_cast l])

theorem log_ball : ∀ᶠ i in 𝒰, ∀ z ∈ C.ball i 10⁻¹, ∀ j k, ‖(C.A • z).log j k‖₊ < pw r * pw 2 := uniformly fun _ h =>
  eventually_all.2 fun j => eventually_all.2 fun k => ((C.of_ball h).le j k (-4) (by simp)).mp (C.log_lt.mono fun _ h => h _ j k)

end Centre

variable (m) in
theorem exists_gap (p : 0 < c) : ∃ Λ ≥ 1, ∀ (C : Centre m r 𝒰 out c D) T, ∃ a : I → Centres m Λ, ∀ t ≤ T, ∀ z, Central 𝒰 C.u z → (∀ δ > 0, ∀ᶠ i in 𝒰, ‖(z i).base - (C.y i).base‖₊ ≤ δ) →
    ∀ j, (Wee 𝒰 t fun i => Potential.gap 1 j ((a i).1 j) (z i)) ↔ Faint 𝒰 (z · |>.side j.1 |>.leg) t fun i => cross (C.u i) j.1 (C.y i) (z i) 0 j.2.succ := by
  have b := leafBounded_region (m := m) p
  obtain ⟨Λ, H⟩ := Potential.exists_centred b affine_one_region
  refine ⟨max Λ 1, le_sup_right, fun C T => ?_⟩
  obtain ⟨a, H⟩ : ∃ a : I → Centres m (max Λ 1), ∀ᶠ i in 𝒰, ∀ j, ‖Potential.gap 1 j ((a i).1 j) (C.y i)‖₊ ≤ pw T :=
    Eventually.choice (r := fun i (a : Centres ..) => ∀ j, ‖Potential.gap 1 j (a.1 j) (C.y i)‖₊ ≤ pw T) <| (C.mem_baseRegion C.central).mono fun i k =>
      let ⟨a, h, _⟩ := (H _ (negPower_pos T)).choose_spec _ k; ⟨⟨a, fun j ρ => le_sup_of_le_left ((h j).1 ρ)⟩, (h · |>.2.2)⟩
  refine ⟨a, fun t tT z h near j => ?_⟩
  let N (z : I → Pt (m + 1)) (i) := scaled (C.u i) j.1 (z i) 0 j.2.succ - (a i).1 j * scaled (C.u i) j.1 (z i) 0 0
  have iff {z} (h : Central 𝒰 C.u z) : (Wee 𝒰 t fun i => Potential.gap 1 j ((a i).1 j) (z i)) ↔ Faint 𝒰 (z · |>.side j.1 |>.leg) t (N z) := by
    have T : Tendsto (fun i => ‖((z i).side j.1).sharp (scaled (C.u i) j.1 (z i) 0 0)‖₊) 𝒰 (𝓝 1) := by simpa using h.corner h.1 j.1
    have e : ∀ᶠ i in 𝒰, ‖((z i).side j.1).sharp (scaled (C.u i) j.1 (z i) 0 0) * Potential.gap 1 j ((a i).1 j) (z i)‖₊ = ((z i).side j.1).leg (N z i) := by
      filter_upwards [h.off, (h.corner h.1 j.1).eventually_ne one_ne_zero] with i o k
      rw [nnnorm_mul, gap_eq o k, nnnorm_sharp, mul_div_cancel₀ _ k]
    exact ⟨fun k => (Faint.times (.of_unit T) k).le (e.mono fun _ => Eq.ge), fun k => .cancel T (k.le (e.mono fun _ => Eq.le))⟩
  have small : Faint 𝒰 (z · |>.side j.1 |>.leg) t (N C.y) := fun s o => by
    let X := {i // C.y i ∈ home m c ∧ c ≤ ‖C.u i‖₊}
    have M := Potential.mat_mem_boundedFamilies_of_bounded (l := ⊤) b (z := fun i : X => C.y i.1) (·.2.1)
    have U : (fun i : X => teich (flat (C.u i.1)⁻¹)) ∈ circleBoundedFamilies ⊤ := Potential.mem_circleBoundedFamilies_of_gauss_le (C := c⁻¹) fun i _ => by simpa using inv_anti₀ p i.2.2
    have S (k q) : (fun i : X => scaled (C.u i.1) k (C.y i.1) 0 q) ∈ circleBoundedFamilies ⊤ := by
      fin_cases k; exacts [mul_mem U (M 0 q), mul_mem (pow_mem (neg_mem U) m) (Local.adjugate_mem (circleBoundedFamilies ⊤).toSubring M q 0)]
    obtain ⟨δ, δ0, same⟩ := (Potential.leg_same (f := fun i : X => N C.y i.1) b
      (sub_mem (S j.1 j.2.succ) (mul_mem (Potential.mem_circleBoundedFamilies_of_gauss_le fun i : X => (a i.1).2 j) (S j.1 0))) j.1 (negPower_pos s)).exists_gt
    filter_upwards [near δ δ0, C.mem_baseRegion C.central, C.off, (iff C.central).1 (.of_le (H.mono fun _ h => (h j).trans (negPower_anti tT))) s o] with i d x y l
    exact le_sup_right.trans ((same ⟨i, x, y⟩ _ x _ (Potential.side_le d _)).le.trans (max_le le_rfl l))
  have k := (h.faint j.1 0 0).times small; have T := C.central.corner h.1 j.1
  exact (iff h).trans ⟨fun h => (((Faint.of_unit T).times h).sub k).congr fun _ => by simp only [cross, N]; ring,
    fun h => .cancel T ((h.add k).congr fun _ => by simp only [cross, N]; ring)⟩

end SteinbergForms.Canonical.Graph
