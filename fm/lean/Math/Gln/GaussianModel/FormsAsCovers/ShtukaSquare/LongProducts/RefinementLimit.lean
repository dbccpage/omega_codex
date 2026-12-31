import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.OneSlice
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Volume
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.BoundedSystems

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand.Count Filter Topology Ruled
open Grand.Volume (Exact Monos)

variable {E : Type} [AddCommGroup E] [Module ℚ E] {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {𝒰 : Ultrafilter I} {d e : ℕ} {Λ : ℝ}

theorem Model.Pads.congr {S : Type} [CommMonoid S] {𝓜 : Model k S I} {g 𝒜 l X Y} (p : 𝓜.Pads g 𝒜 l) (e : ∀ᶠ n in 𝓜.𝒰, 𝓜.val X n = 𝓜.val Y n) (z : 0 ≤ Λ) : g X Λ = g Y Λ :=
  have := p.neBot
  tendsto_nhds_unique ((p.tendsto X z).congr fun _ => hullIn_congr (e.mono fun _ e => by simp [e])) (p.tendsto Y z)

theorem Ruled.Tame.long_le {S : Type} [CommMonoid S] {R : Ruled S d} [R.Cuts] {Z} (z : R.Tame Z) (l : 0 ≤ Λ) : R.long e (ray Z 1) Λ ≤ w d (R.cls (Z * R.W)) := by
  have dvd : ray Z 1 * ∏ i ∈ .Ico e d, ray (R.F i) 1 ∣ line (R.cls (Z * R.W)) := by
    rw [line_one (z.mul .W), ray_mul]
    exact mul_dvd_mul_left _ (pi_dvd fun m => by simpa [← R.prod, ← Finset.prod_pow] using Finset.prod_dvd_prod_of_subset _ _ _ fun _ => by simp)
  exact (HullFunction.level_le (R.concave_ray · 1) _ l one_pos).trans (by simpa using (R.fine.dvd dvd l).trans ((z.ample.fine l).trans_le (min_le_left ..)))

namespace Cube
variable [Complete Ω] [Products Ω] [Exact k] {𝓢 : Counting k 𝒰} {𝓜 : Monos E 𝓢.counter} (Q : Cube 𝓜 d) {X Y : ℕ → Fam k 𝒰} {Z : Fam k 𝒰}

def pairs : Model k (ℕ → Fam k 𝒰) (ℕ × I) where
  𝒰 := Q.𝒱.bind fun m => 𝒰.map (m, ·)
  val := ⟨⟨fun X p => (X p.1).1 p.2, rfl⟩, fun _ _ => rfl⟩
  systems X := Eventually.of_forall (f := (Q.𝒱 : Filter ℕ)) fun m => (X m).2
  lift X m := toFam k 𝒰 fun n => X (m, n)
  val_lift {X} h := Eventually.mono (f := (Q.𝒱 : Filter ℕ)) h fun m (h : Systems k 𝒰 fun n => X (m, n)) =>
    Eventually.of_forall (f := (𝒰 : Filter I)) fun n => congrArg (fun X : Fam k 𝒰 => X.1 n) (toFam_eq h)

theorem eventually_pairs {P : ℕ × I → Prop} : (∀ᶠ p in Q.pairs.𝒰, P p) ↔ ∀ᶠ m in Q.𝒱, ∀ᶠ n in 𝒰, P (m, n) := .rfl

def tames : Submonoid (ℕ → Fam k 𝒰) :=
  ⟨⟨{X | ∀ᶠ m in Q.𝒱, Q.ruled.Tame (X m)}, fun x y => (Eventually.and x y).mono fun _ h => h.1.mul h.2⟩, Eventually.of_forall fun _ => .one⟩

theorem exists_base (s : Set (ℕ → Fam k 𝒰)) (c : s.Countable) : ∃ T, Q.pairs.IsBase Q.ruled.coarse T Q.tames s ∧ ∀ m, 𝓢.meter.HullLe₂ (T.sys m) 1 := by
  choose T b _ using fun m => 𝓢.exists_base _ (c.image (· m))
  have pos : ∀ᶠ m : ℕ in Q.𝒱, 0 < m := Q.late (eventually_gt_atTop 0)
  let P : Pad _ (ℕ × I) := ⟨fun m => (T m).sys, fun p => (p.1.toPNat' : ℝ) ^ d * (T p.1).κ p.2, fun p => mul_pos (by positivity) ((T _).pos _)⟩
  refine ⟨P, ⟨coarse_le_of (.of_forall fun m => (b m).trivial), fun {X Λ} x l => ?_, fun {X} x t Y K σ c Λ y z l => ?_⟩, fun m => (b m).trivial⟩
  · refine tendsto_nhds_unique (Q.pairs.tendsto_read P X l) (tendsto_bind (pos.mono fun m p => tendsto_map' ?_) (Q.ruled.tendsto_coarse X l))
    have z : 0 ≤ Λ * m ^ d := by positivity
    refine (((b m).read ⟨X, x, rfl⟩ z ▸ (model k 𝒰).tendsto_read (T m) (X m) z).div_const _).congr fun n => ?_
    simp [P, pairs, p, div_div, mul_assoc, mul_comm ((T m).κ n)]
  refine le_of_tendsto_of_tendsto (Q.ruled.tendsto_coarse X l) (((Q.ruled.tendsto_coarse K l).const_mul σ).add_const c) ?_
  filter_upwards [pos, t, Q.eventually_pairs.1 y] with m p t y
  have := (b m).parts ⟨X, x, rfl⟩ (fun _ => t.finite) (Y := fun n => Y (m, n)) (K := K m) (c := c * m ^ d) (Λ := Λ * m ^ d)
    (y.mono fun n y => by simpa [P, pairs, p, mul_assoc] using y) z (by positivity)
  exact (div_le_div_of_nonneg_right this (by positivity)).trans_eq (by field_simp)

theorem exists_base_mul_cube (e) : ∃ l, Q.pairs.Pads (Q.ruled.long e) Q.tames l ∧ ∀ X, ∀ᶠ T in l, ∃ (P : ℕ → Fam k 𝒰) (B : _) (t : ℝ) (u : ℕ+), (∀ m, 𝓢.meter.HullLe₂ (P m) 1) ∧
    Q.ruled.Tame B ∧ (Q.ruled.long e).HullLe₂ (ray B 1) 1 ∧ t ≤ 1 ∧ T.sys = P * ray B 1 * ray Q.ruled.W t ∧
    ∀ Λ ≥ 0, hullIn k Q.pairs.𝒰 (Q.pairs.val (P * ray B 1 * X)) T.κ Λ = Q.ruled.coarse (ray B 1 * X) (Λ * u) / u := by
  obtain ⟨l, p, read, triv⟩ := Model.exists_pads (𝒜 := Q.tames) (P := fun P : ℕ → Fam k 𝒰 => ∀ m, 𝓢.meter.HullLe₂ (P m) 1) Q.exists_base fun _ => id
  have := p.neBot
  have near : ∀ᶠ t : ℝ in Ultrafilter.of (𝓝[>] (0 : ℝ)), t ∈ Set.Ioo 0 1 := Ultrafilter.of_le _ (Ioo_mem_nhdsGT one_pos)
  have fine : Q.pairs.Pads Q.ruled.fine Q.tames ((Ultrafilter.of (𝓝[>] (0 : ℝ)) : Filter ℝ).bind fun t => l.map (·.mul (ray Q.ruled.W t) 1)) := by
    refine ⟨neBot_bind, fun X Λ z => tendsto_bind (.of_forall fun t => ?_) (Q.ruled.tendsto_fine X z), fun X Λ z => ?_, fun {s} c sub => eventually_bind.2 (near.mono fun t o => ?_)⟩
    · simpa [Function.comp_def, Model.read_mul _ _ _ _ _ z] using p.tendsto _ z
    · have := ((Tame.W (R := Q.ruled)).small ((Ultrafilter.of_le (𝓝[>] 0)).trans nhdsWithin_le_nhds) (f := id)).tendsto d X z
      rw [long_top] at this
      refine tendsto_bind (.of_forall fun t => tendsto_map' (tendsto_const_nhds.congr' (triv.mono fun T h => ?_))) this
      simp only [Function.comp, Pad.mul_sys, mul_assoc, id]
      exact (HullFunction.dvd _ (dvd_mul_left ..) z).antisymm (by simpa only [one_mul] using fine_le_of (R := Q.ruled) (Y := 1) (.of_forall h.2) _ z)
    refine eventually_map.2 ((p.parts (c.image (ray Q.ruled.W t * ·)) (Set.image_subset_iff.2 fun X x =>
      Q.tames.mul_mem (Eventually.of_forall fun _ => Tame.W.pow _) (sub x))).mono fun T h X x Y K σ c Λ y s z => ?_)
    grw [Q.ruled.fine_le X z o.1, ← Q.ruled.coarse_le K z, mul_comm X]
    exact h _ ⟨X, x, rfl⟩ (Y := Y) (by simpa [mul_assoc] using y) s z
  obtain ⟨l', p', h⟩ := fine.level (F := fun i => ray (Q.F i) 1) (Q.ruled.concave_ray · 1) (fun i => Eventually.of_forall fun _ => (Tame.F (R := Q.ruled) i).pow _) (fun i j => by
    choose G t a b s using fun m => Q.doubles i (m * j)
    exact ⟨G, Eventually.of_forall t, fine_le_of (.of_forall (by simpa [pow_mul] using a)), fine_le_of (.of_forall (by simpa [pow_mul] using b)), Q.eventually_pairs.2 (.of_forall s)⟩) d e
  refine ⟨l', p', fun X => h _ fun B m u => eventually_bind.2 (near.mono fun t o => eventually_map.2 ?_)⟩
  obtain ⟨frozen, B, b, rfl⟩ : (Q.ruled.long e).HullLe₂ B 1 ∧ ∃ C, Q.ruled.Tame C ∧ ray C 1 = B := Submonoid.closure_induction
    (by rintro _ ⟨i, m, rfl⟩; exact ⟨HullFunction.frozen (Q.ruled.concave_ray · 1) m.1 m.2, _, .F i, rfl⟩) ⟨.rfl, 1, .one, by simp⟩
    (by rintro _ _ _ _ ⟨a, _, x, rfl⟩ ⟨b, _, y, rfl⟩; exact ⟨by simpa using a.mul b, _, x.mul y, ray_mul ..⟩) m
  filter_upwards [read (ray B 1 * X), triv] with T read triv
  refine ⟨T.sys, B, t, u, triv.2, b, frozen, o.2.le, mul_right_comm .., fun Λ z => ?_⟩
  rw [← read _ (by positivity), mul_comm (ray B 1), ← Model.read_mul _ _ _ _ _ z]; simp [Model.read, Pad.mul]

def evens : Evens k (ℕ × I) where
  𝒰 := Q.pairs.𝒰
  unbounded := ⟨Prod.fst, fun _ h => Q.eventually_pairs.2 (Q.late (mem_of_superset h fun _ m => .of_forall fun _ => m))⟩
  rich := Exact.rich k
  swaps := fun g R c f _ _ X _ ε p =>
    let ⟨_, m, u, l, e⟩ := Exact.exchanges (k := k) {⟨X⟩} (by simp) (by simp) g R c f
    ⟨_, m, Op.lies_iff.1 l, Op.isPacking_graph.2 u, (dist_eq_zero.2 (e _ rfl)).trans_lt p⟩
  even := .map Q.pairs.val ⟨⟨{X | ∃ Z, Q.ruled.Tame Z ∧ ∀ m, 𝓢.meter.HullLe₂ (X m) (Z ^ m) ∧ 𝓢.meter.HullLe₂ (Z ^ m) (X m)},
    fun ⟨Z, z, p⟩ ⟨Z', z', q⟩ => ⟨_, z.mul z', fun m => mul_pow Z Z' m ▸ ⟨(p m).1.mul (q m).1, (p m).2.mul (q m).2⟩⟩⟩, 1, .one, by simpa using .rfl⟩
  systems := by rintro _ ⟨X, -, rfl⟩; exact Q.pairs.systems X

theorem incl_of_dvd : X ∣ Y → Q.evens.Incl (Q.pairs.val X) (Q.pairs.val Y) := by
  rintro ⟨Y, rfl⟩; exact Evens.incl_mul (𝓕 := Q.evens) (Q.pairs.systems X) (Q.pairs.systems Y)

theorem bounded_of_dvd {P : ℕ → Fam k 𝒰} (p : ∀ m, 𝓢.meter.HullLe₂ (P m) 1) (z : Q.ruled.Tame Z) (h : X ∣ P * ray Z 1) : Q.evens.Bounded (Q.pairs.val X) :=
  ⟨Q.pairs.systems X, _, ⟨_, ⟨Z, z, fun m => ⟨by simpa using (p m).mul_right (Z ^ m), .of_dvd (by simp)⟩⟩, rfl⟩, Q.incl_of_dvd h⟩

theorem exists_le_pow {X} (x : Q.evens.Bounded X) : ∃ Z, Q.ruled.Tame Z ∧ ∀ᶠ m in Q.𝒱, 𝓢.meter.HullLe₂ (Q.pairs.lift X m) (ray Z 1 m) := by
  obtain ⟨x, _, ⟨Y, ⟨Z, z, p⟩, rfl⟩, i⟩ := x
  refine ⟨Z, z, (Q.eventually_pairs.1 (i.1.and (Q.pairs.val_lift x))).mono fun m h => .trans (𝓢.le_of_covers (h.mono fun n ⟨i, e⟩ M o Λ l => ?_)) ((p m).1.trans (.of_eq (ray_one Z m).symm))⟩
  rw [← e] at i
  simpa [pairs] using i o le_rfl l

open Classical in
def toPad (T : Pad (ℕ → Fam k 𝒰) (ℕ × I)) : Q.evens.Pad :=
  ⟨if Q.evens.Bounded (Q.pairs.val T.sys) then Q.pairs.val T.sys else 1, T.κ, T.pos, by split_ifs; exacts [‹_›, .one]⟩

def pads (e : ℕ) := (Q.exists_base_mul_cube e).choose

theorem pads_spec (e) : Q.pairs.Pads (Q.ruled.long e) Q.tames (Q.pads e) := (Q.exists_base_mul_cube e).choose_spec.1

instance : (Q.pads e).NeBot := (Q.pads_spec e).neBot

theorem toPad_sys (e) : ∀ᶠ T in Q.pads e, (Q.toPad T).sys = Q.pairs.val T.sys := ((Q.exists_base_mul_cube e).choose_spec.2 1).mono fun _ ⟨_, _, _, _, p, b, _, t, h, _⟩ =>
  ite_eq_left (Q.bounded_of_dvd p (b.mul .W) (by rw [h, ray_mul, ← mul_assoc]; exact mul_dvd_mul_left _ (ray_dvd _ t)))

theorem long_lift (X) (l : 0 ≤ Λ) : Q.ruled.long e (Q.pairs.lift (Q.pairs.val X)) Λ = Q.ruled.long e X Λ := (Q.pads_spec e).congr (Q.pairs.val_lift (Q.pairs.systems X)) l

variable [Unbounded (𝒰 : Filter I)]

theorem exists_flat (e) (p : ∀ m, 𝓢.meter.HullLe₂ (Y m) (Z ^ m) ∧ 𝓢.meter.HullLe₂ (Z ^ m) (Y m)) (z : Q.ruled.Tame Z) :
    ∃ v ≥ 0, ∀ᶠ T in Q.pads e, ∀ X, X ∣ Y → ∀ Λ ≥ v, Q.pairs.read T X Λ ≤ Q.pairs.read T X v := by
  obtain ⟨v, lt⟩ := exists_gt (w d (Q.ruled.cls (Z * Q.ruled.W * Q.ruled.W)))
  have v0 := (w_nonneg ..).trans lt.le
  refine ⟨v, v0, ?_⟩
  have small : Q.ruled.long e (Y * ray Q.ruled.W 1) v < v :=
    ((fine_le_of (R := Q.ruled) (X := Y) (Y := ray Z 1) (.of_forall fun m => by simpa using (p m).1)).level _ v0).trans_lt (by rw [← ray_mul]; exact ((z.mul .W).long_le v0).trans_lt lt)
  filter_upwards [((Q.pads_spec e).tendsto _ v0).eventually_lt_const small, (Q.exists_base_mul_cube e).choose_spec.2 (Y * ray Q.ruled.W 1)]
    with T small ⟨P', B, t, u, _, b, _, t1, sys, read⟩ X x Λ l
  obtain ⟨c, read⟩ : ∃ c, ∀ Λ ≥ 0, hullIn k Q.evens.𝒰 (Q.pairs.val (P' * ray B 1 * (Y * ray Q.ruled.W 1))) T.κ Λ = min c Λ := by
    refine ⟨w d (Q.ruled.cls (B * Z * Q.ruled.W)) / u, fun Λ l => (read Λ l).trans ?_⟩
    have q : 0 ≤ Λ * u := by positivity
    rw [mul_left_comm, (coarse_le_of (R := Q.ruled) (X := Y) (Y := ray Z 1) (.of_forall fun m => by simpa using (p m).1) _ q).antisymm
      (coarse_le_of (.of_forall fun m => by simpa using (p m).2) _ q), mul_left_comm, ← ray_mul, ← ray_mul, ← mul_assoc, (b.mul z).big.coarse q, ← min_div_div_right (by simp)]
    simp
  have lo := (Q.incl_of_dvd (mul_dvd_mul_right (Dvd.intro _ sys.symm) (Y * ray Q.ruled.W 1))).hullIn_le (Q.pairs.systems _) (Q.pairs.systems _) T.pos v0
  have hi := (Q.incl_of_dvd (X := T.sys * X) (Y := P' * ray B 1 * (Y * ray Q.ruled.W 1)) (by
    rw [sys, mul_assoc, mul_comm _ X]; exact mul_dvd_mul_left _ (mul_dvd_mul x (ray_dvd _ t1)))).hullIn_sub (Q.pairs.systems _) (Q.pairs.systems _) T.pos v0 l
  have : c < v := (min_lt_iff.1 ((read v v0 ▸ lo).trans_lt small)).resolve_right (lt_irrefl _)
  rwa [read v v0, read Λ (v0.trans l), min_eq_left this.le, min_eq_left (this.le.trans l), sub_self, sub_nonpos] at hi

def padded : Padded k (ℕ × I) where
  toEvens := Q.evens
  hullOver s X := Q.ruled.long s (Q.pairs.lift X)
  late s := (Q.pads s).map Q.toPad
  tendsto s X Λ x l := tendsto_map' <| ((Q.pads_spec s).tendsto _ l).congr' <| (Q.toPad_sys s).mono fun T e =>
    hullIn_congr ((Q.pairs.val_lift x).mono fun n h => by simp [e, h])
  small s X Λ x l := tendsto_map' <| ((Q.pads_spec s).small _ l).congr' <| (Q.toPad_sys s).mono fun T e =>
    (Q.pads_spec s).congr (((Q.pairs.val_lift x).and (Q.pairs.val_lift ((Q.toPad T).over.mul x))).mono fun n h => by rw [h.2]; simp [e, h.1]) l
  flat s := by
    rintro _ ⟨Y, ⟨Z, z, p⟩, rfl⟩
    obtain ⟨v, v0, flat⟩ := Q.exists_flat (Y := Y * ray Q.ruled.W 1) s (fun m => by rw [mul_pow, Pi.mul_apply, ray_one]; exact (p m).imp (·.mul_right _) (·.mul_right _)) (z.mul .W)
    refine ⟨v, v0, eventually_map.2 ?_⟩
    filter_upwards [flat, Q.toPad_sys s, (Q.exists_base_mul_cube s).choose_spec.2 1] with T h e ⟨P', B, t, _, p', _, b, t1, sys, _⟩ Λ l
    have same (X) {Λ} (l : 0 ≤ Λ) : Q.ruled.long s (Q.pairs.lift (Q.pairs.val (T.sys * X))) Λ = Q.ruled.long s (X * ray Q.ruled.W t) Λ := by
      rw [Q.long_lift _ l, sys, mul_assoc, mul_comm X]
      exact (HullFunction.dvd _ (dvd_mul_left ..) l).antisymm' (by simpa only [one_mul] using HullFunction.HullLe₂.mul (h := Q.ruled.long s) (fine_le_of (Y := 1) (.of_forall p')).level b _ l)
    rw [e, ← map_mul, same _ v0, same _ (v0.trans l)]
    exact ⟨h _ (dvd_mul_right ..) Λ l, le_of_tendsto_of_tendsto ((Q.pads_spec s).tendsto _ (v0.trans l)) ((Q.pads_spec s).tendsto _ v0)
      (flat.mono fun _ h => h _ (mul_dvd_mul_left _ (ray_dvd _ t1)) Λ l)⟩
  parts s X x := eventually_map.2 <| by
    obtain ⟨Z, z, le⟩ := Q.exists_le_pow x
    filter_upwards [Q.toPad_sys s, (Q.pads_spec s).parts (s := {Q.pairs.lift X}) (by simp) (Set.singleton_subset_iff.2 (le.mono fun _ => (z.pow _).of_le))] with T e p Y θ c Λ y t l
    have same := (Q.pairs.val_lift x.over).mono fun n h => show Q.pairs.val (T.sys * Q.pairs.lift X) n = (Q.toPad T).sys n * X n by simp [e, h]
    refine ((p _ rfl).le (Y := Y) (σ := 1) ((same.and y).mono fun n h => h.1 ▸ ⟨h.2.1, h.2.2.2⟩) (tendsto_const_nhds.congr' ?_) t l).trans (by simp)
    filter_upwards [same, y, (Q.toPad T).over.mul x.over] with n e y o
    rw [e, y.2.1]; exact (div_self o.pos.ne').symm

end Cube
end FormsAsCovers.Blur.Long
