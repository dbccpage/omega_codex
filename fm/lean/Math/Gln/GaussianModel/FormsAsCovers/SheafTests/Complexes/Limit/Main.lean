import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.ComplexLimits
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.CutMassBound
import Gln.GaussianModel.FormsAsCovers.Bounds.Lift.NaturalTests
import Gln.GaussianModel.AllRanks.Complexes.ExactFunctorLength

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Mods Filter Topology Real
open scoped NNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r}

def Filtered {R : Type} [Ring R] [BigLength R] (Q : 𝔸.Mod R → Prop) : ℕ → (ℕ → Form 𝒜) → 𝔸.Mod R → Prop
  | 0, _, X => IsZero X ∧ Q X
  | k + 1, y, X => ∃ L I, IsExt L X I ∧ Q L ∧ Kills (y 0) (𝟙 L.obj) ∧ Filtered Q k (fun i => y (i + 1)) I

open Finset in
theorem filtered {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {X : 𝔸.Mod R} {θ p : ℝ} {y : ℕ → Form 𝒜} {d : ℕ → G} {k : ℕ}
    (e : ∀ i, (y i).g = d (i + 1) - d i) (s : ∀ i ≤ k, ∀ j ≤ k, Slight σ 1 (d j - d i)) (b : σ.Between θ (θ + π / 4) X)
    (a : ∀ j ≤ k, σ.above θ ((tw (d j - d 0)).obj X)) (n : Kills (∏ i ∈ range k, y i) (𝟙 X.obj)) (l : σ.proj (θ + π / 4) X ≤ p) :
    Filtered (fun L => σ.Between θ (θ + π / 2) L ∧ σ.mass L ≤ 2 * p) k y X := by
  have le {L} (b : σ.Between θ (θ + π / 2) L) : σ.mass L ≤ 2 * σ.proj (θ + π / 4) L := by
    have := σ.mass_mul_cos_le' (θ := θ + π / 4) (w := π / 3) ⟨b.above.mono, b.below.mono⟩ (by angles) (by angles)
    rw [cos_pi_div_three] at this; linarith
  induction k generalizing X y d with
  | zero => exact ⟨FinPart.isZero_iff.2 ((avoids_one _).isZero (nil_of_kills n)), ⟨b.above, b.below.mono⟩, by linarith [le ⟨b.above, b.below.mono⟩]⟩
  | succ k ih =>
    rw [prod_range_succ', mul_comm] at n
    obtain ⟨L, I, t, ⟨-, kl, bl⟩, -, ki, bi, ai⟩ := Respects.step (K := 1) (Z := ∅) ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, nofun⟩ ⟨avoids_one _, nofun⟩ b
      (e 0 ▸ a 1 (by simp)) (e 0 ▸ s 0 (by simp) 1 (by simp)) (Respects.prod_g (d := fun i => d (i + 1)) (fun i => e (i + 1)) k ▸ s 1 (by simp) (k + 1) le_rfl) n
    have := σ.proj_additive (θ + π / 4) t
    exact ⟨L, I, t, ⟨bl, by linarith [le bl, le ⟨bi.above, bi.below.mono⟩, σ.mass_nonneg I]⟩, kl,
      ih (d := fun i => d (i + 1)) (fun i => e (i + 1)) (fun i _ j _ => s _ (by omega) _ (by omega)) bi
        (fun j _ => ai _ (s _ (by omega) _ (by omega)) (by rw [e, sub_add_sub_cancel']; exact a _ (by omega))) ki (by linarith [le bl, σ.mass_nonneg L])⟩

theorem exists_amplitude [NeZero r] (𝔸 : Axes 𝒜 r) (a : G) : ∃ n : ℕ, ∀ {R : Type} [Ring R] [BigLength R] {s} {σ : Stability (𝔸.Mod R)}, Standard s σ →
    ∀ {E}, σ.Between (-(π / 2)) (π / 2) E → ∀ j : ℤ, n < |j| → E.obj.hl a j = 0 := by
  obtain ⟨C, h⟩ := 𝔸.exists_cohomologyLength_le_sum a
  refine ⟨C + r + 1, fun {R _ _ s σ} st E b j l => nonpos_iff_eq_zero.1 ((h R _ j).trans (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ =>
    Finset.sum_eq_zero fun k m => nonpos_iff_eq_zero.1 ?_)).le)⟩
  have u := st.turns_U.between b
  have := s.le; have := two_le_pi
  have arg z : r * -π ≤ r * Complex.arg z := by gcongr; exact (Complex.neg_pi_lt_arg z).le
  refine le_trans (by simp) ((cohomologyLength_le_up ((𝔸.toSpace.push R).obj E.obj) n (j + k)).trans (le_of_eq ?_))
  obtain c | c : r + 1 < j + k ∨ j + k < -(r + 1) := by grind
  · exact Lines.boxCohomologyVanishesAbove_of_below (c := n) (j := r + 1) u.below (by grw [← arg]; push_cast; linarith) _ (by simp [Lines.box]) _ c
  · exact Lines.boxCohomologyVanishesBelow_of_above (c := n) (j := -(r + 1)) u.above (by grw [Complex.arg_le_pi]; push_cast; linarith) _ (by simp [Lines.box]) _ c

theorem kills_of {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (ModuleCat.{0} R)} {y : Form 𝒜} (z : ∀ a a', M.act a a' y.x = 0) : Kills y (𝟙 ((𝔸.of R).obj M)) :=
  kills_id.2 <| zero_of_comp_mono ((𝔸.twistOf _ _).hom.app M) <|
    (toTwist_of ..).trans ((congrArg (𝔸.of _).map (GrMod.hom_ext (g := 0) fun a => z a _)).trans (Functor.map_zero ..))

theorem norm_of_le {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (ModuleCat.{0} R)} (f) (g : ∀ n : ℕ, 𝔸.Good M (n • 𝔸.h)) :
    ‖(⟨(𝔸.of R).obj M, f⟩ : 𝔸.Mod R)‖ ≤ (r + 1) * ∑ n ∈ .range (r + 1), (elen (M.obj (n • 𝔸.h))).toReal := norm_le_rows _ fun n u =>
  le_trans (by rw [row, funext (cohomologyLength_of_good₂ (g n)), finiteSupportSum, ite_eq_left ⟨0, by simp +contextual⟩, tsum_ite_eq])
    (Finset.single_le_sum (f := fun n : ℕ => (elen (M.obj (n • 𝔸.h))).toReal) (by simp) (Finset.mem_range_succ_iff.2 u))

variable (t : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ) (Y : Form 𝒜)

def IsDegree (y : Form 𝒜) : Prop := ∃ f : G →₀ ℝ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : 𝔸.Mod R), Nil y E.obj →
  Nil Y E.obj ∧ t R E = f.sum fun a x => x * E.obj.chi a

def AddsOn : Prop := ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] ⦃E F K : 𝔸.Mod R⦄, IsExt E F K → Nil Y E.obj → Nil Y K.obj → t R F = t R E + t R K

def IsPiecewise : Prop := AddsOn t Y ∧ ∃ (k : ℕ) (y : ℕ → Form 𝒜), Y ∣ ∏ i ∈ .range k, y i ∧ ∀ i, IsDegree t Y (y i)

variable {t Y} {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0}

theorem Tends.test (add : AddsOn t Y) {Q : ∀ i, 𝔸.Mod (R i) → Prop} {b : ℝ} (l : ∀ᶠ i in U, ∀ E, Q i E → c i * ‖E‖ ≤ b)
    (d : ∀ a, ∃ n : ℕ, ∀ i E, Q i E → ∀ j : ℤ, n < |j| → E.obj.hl a j = 0) {k : ℕ} {y : ℕ → Form 𝒜} (deg : ∀ i, IsDegree t Y (y i))
    {E : ∀ i, 𝔸.Mod (R i)} {N : ∀ L : Lim R U c, 𝔸.Large L.S} (h : Tends (fun i => (E i).obj) N) (f : ∀ i, Filtered (Q i) k y (E i)) :
    ∀ᶠ L in big R U c, (∀ i, Nil Y (E i).obj) ∧ Nil Y (N L) ∧ ∃ f, Tendsto (fun i => c i * t _ (E i)) U (𝓝 (t _ ⟨N L, f⟩)) := by
  have one {y} (deg : IsDegree t Y y) {E : ∀ i, 𝔸.Mod (R i)} {N : ∀ L : Lim R U c, 𝔸.Large L.S} (h : Tends (fun i => (E i).obj) N) (q : ∀ i, Q i (E i))
      (k : ∀ i, Kills y (𝟙 (E i).obj)) : ∀ᶠ L in big R U c, (∀ i, Nil Y (E i).obj) ∧ Nil Y (N L) ∧ ∃ f, Tendsto (fun i => c i * t _ (E i)) U (𝓝 (t _ ⟨N L, f⟩)) := by
    obtain ⟨g, e⟩ := deg
    filter_upwards [h.kills k, h.chi (l.mono fun i l => l _ (q i)) fun a => (d a).imp fun _ z i => z i _ (q i)] with L n ⟨f, χ⟩
    have u i := e _ _ (nil_of_kills (k i))
    have v := e _ ⟨_, f⟩ (nil_of_kills n)
    refine ⟨fun i => (u i).1, v.1, f, ?_⟩
    simp only [(u _).2, v.2, Finsupp.mul_sum]
    exact tendsto_finsetSum _ fun a _ => ((χ a).const_mul _).congr fun _ => mul_left_comm ..
  induction k generalizing y E N with
  | zero => exact one (deg 0) h (fun i => (f i).2) fun i => (FinPart.isZero_iff.1 (f i).1).eq_of_src ..
  | succ k ih =>
    choose A C e q n f using f
    obtain ⟨_, _, u, v, w⟩ := h.ext fun i => FinPart.isExt_iff.1 (e i)
    filter_upwards [w, one (deg 0) u q n, ih (fun _ => deg _) v f] with L w ⟨a, a', f, x⟩ ⟨b, b', g, y⟩
    refine ⟨fun i => .ext (FinPart.isExt_iff.1 (e i)) (a i) (b i), .ext w a' b', w.fin₂ f g, ?_⟩
    rw [@add _ _ _ _ ⟨_, f⟩ ⟨_, w.fin₂ f g⟩ ⟨_, g⟩ (FinPart.isExt_iff.2 w) a' b']
    exact (x.add y).congr fun i => by rw [add _ (e i) (a i) (b i), mul_add]

variable [NeZero r] [Module ℝ G] (A : Ample 𝔸) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)
include A reg

theorem fineAxes : Grand.FineAxes 𝔸 := ⟨NeZero.ne r, fun g => by
  obtain ⟨x, h⟩ := A.absorbs (-g)
  obtain ⟨s, d, k⟩ := A.sections (A.mono h (Nat.le_ceil x))
  refine ⟨⌈x⌉₊, fun i => (k i).imp fun _ e => Ideal.span_mono (Set.range_subset_iff.2 fun j => ?_) e⟩
  exact ⟨by simpa [d, Nat.cast_smul_eq_nsmul, add_comm] using (s j).mem, (s j).central⟩, eventually_atTop.2 ⟨n₀, reg⟩⟩

theorem IsPiecewise.tendsto (h : IsPiecewise t Y) (M : GrMod 𝒜 (Fam R)) (g : ∀ i (n : ℕ), 𝔸.Good (M.map (ev R i)) (n • 𝔸.h)) {m : ℕ}
    (z : ∀ i a a', (M.map (ev R i)).act a a' (Y.x ^ m) = 0) (fin : ∀ i, isFin _ ((𝔸.of _).obj (M.map (ev R i)))) {b : ℝ}
    (l : ∀ᶠ i in U, ∀ n ≤ r, c i * (elen (M.obj (n • 𝔸.h) i)).toReal ≤ b) :
    ∀ᶠ L in big R U c, Nil Y ((𝔸.of _).obj (M.map L.Φ)) ∧ ∃ f, Tendsto (fun i => c i * t _ ⟨_, fin i⟩) U (𝓝 (t _ ⟨(𝔸.of _).obj (M.map L.Φ), f⟩)) := by
  classical
  obtain ⟨add, k, y, dvd, deg⟩ := h
  have := fineAxes A reg
  let d i := ∑ j ∈ .range i, (y j ^ m).g
  obtain ⟨v, ex⟩ := eventually_standard 𝔸 (.image₂ (fun i j => d j - d i) (.Iic k) (.Iic k))
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v⟩
  choose σ st turn using fun i => ex s le_rfl (R i)
  have ε : s.ε = 1 / 10 := rfl
  have := two_le_pi; have := s.one_le_C
  let E i : 𝔸.Mod (R i) := ⟨_, fin i⟩
  have hl i (n : ℕ) : (E i).obj.hl (n • 𝔸.h) = _ := funext (cohomologyLength_of_good₂ (g i n))
  have o i {J : Set ℤ} (j : 0 ∉ J) : (E i).obj.hsum s J = 0 := hsum_eq_zero rfl (by simp +contextual [hl]) j
  have lo i : (σ i).above (-s.ε) (E i) := (σ i).mass_lo_eq_zero.1 (le_antisymm (((st i).mass_lo_le _).trans (by rw [o] <;> simp)) (by simp))
  have hi i : (σ i).below s.ε (E i) := (σ i).mass_hi_eq_zero.1 (le_antisymm (((st i).mass_hi_le _).trans (by rw [o] <;> simp)) (by simp))
  have sl i a (p : a ≤ k) b (q : b ≤ k) : Slight (σ i) 1 (d b - d a) := fun _ _ _ u =>
    ((turn i _ (Finset.mem_image₂_of_mem (Finset.mem_Iic.2 p) (Finset.mem_Iic.2 q))).above u).mono
  have kill i : Kills (Y ^ m) (𝟙 (E i).obj) := kills_of (z i)
  refine (Tends.test (E := E) add (b := s.C * (2 * (s.C * ((r + 1) * ((r + 1) * b))))) (l.mono fun i l X q => ?_) (fun a => ?_)
    (fun j => (deg j).imp fun _ e R _ _ _ E n => e R E (nil_of_pow n)) (tends_of A M g) fun i =>
    filtered (σ := σ i) (θ := -s.ε - π / 8) (y := (y · ^ m)) (d := d) (k := k) (by simp [d, Finset.sum_range_succ]) (sl i) ⟨(lo i).mono, (hi i).mono⟩
      (fun j l => sl i 0 k.zero_le j l (avoids_one _) (lo i)) ((kill i).of_dvd (Finset.prod_pow _ m y ▸ pow_dvd_pow_of_dvd dvd m))
      (((σ i).proj_le _ _).trans ((σ i).norm_Z_le _))).mono fun _ => And.right
  · have : ‖E i‖ ≤ (r + 1) * ∑ n ∈ .range (r + 1), (elen (M.obj (n • 𝔸.h) i)).toReal := norm_of_le _ (g i)
    have sum := Finset.sum_le_sum fun n m => l n (Finset.mem_range_succ_iff.1 m)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ] at sum
    grw [(st i).norm_le X, q.2, (st i).mass_le, this, ← sum]; exact le_of_eq (by ring)
  · exact (exists_amplitude 𝔸 a).imp fun n h i X q => h (st i) ⟨q.1.above.mono, q.1.below.mono⟩

open Bound.Lift in
theorem IsPiecewise.agrees {T : Test 𝔸} (h : IsPiecewise T.t Y) (mem : Y ∈ T.nil) (e : ∀ C : LenCat ℚ, Enlargement C) : T.Agrees e T 0 := by
  intro P I _ _ _ l V W alike b M m m' ε pos
  suffices Tendsto (fun i => (V i).c * T.t _ (complex 𝔸 e (m i).good) - (W i).c * T.t _ (complex 𝔸 e (m' i).good)) l (𝓝 0) by
    simpa using this.abs.eventually (ge_mem_nhds (by simpa using pos))
  refine (tendsto_iff_ultrafilter ..).2 fun U le => ?_
  let Z : Bool → I → View P := fun k => cond k V W
  have deep : ∀ k i, T.Deep b (M.map (Z k i).F) := Bool.forall_bool.2 ⟨m', m⟩
  let F k : P ⥤ Fam fun i => (e (Z k i).C).R := .pi' fun i => (Z k i).F ⋙ (e _).F
  have _ (k : Bool) : (F k).Additive := ⟨funext fun i => ((Z k i).F ⋙ (e _).F).map_add⟩
  let c k i : ℝ≥0 := ⟨_, (Z k i).pos.le⟩
  have lim {X X' : P} (f : X ⟶ X') : ∃ x, ∀ k, Tendsto (fun i => (Z k i).rank f) U (𝓝 x) := by
    obtain ⟨b, u⟩ := alike.bdd X
    obtain ⟨x, -, t : Tendsto _ _ _⟩ := (isCompact_Icc (a := 0) (b := b)).ultrafilter_le_nhds' (U.map fun i => (V i).rank f) (le (u.mono fun i u =>
      have := (V i).pos; ⟨mul_nonneg this.le (len_nonneg _), le_trans (by dsimp only [View.rank]; gcongr; simpa using rank_le_src _) u⟩))
    exact ⟨x, Bool.forall_bool.2 ⟨by simpa [Z] using t.sub ((alike.tendsto f).mono_left le), t⟩⟩
  have bdd k : ∃ x, ∀ n ∈ Set.Iic r, ∀ᶠ i in U, (Z k i).rank (𝟙 (M.obj (n • 𝔸.h))) ≤ x := ((Set.finite_Iic r).eventually_all.2 fun n _ =>
    let ⟨x, t⟩ := lim (𝟙 (M.obj (n • 𝔸.h))); (eventually_gt_atTop x).mono fun _ l => (t k).eventually (ge_mem_nhds l)).exists
  choose x bdd using bdd
  have rk k i {X X' : P} (f : X ⟶ X') : c k i * erank ((F k).map f i) = .ofReal ((Z k i).rank f) := by
    rw [View.rank, ENNReal.ofReal_mul (Z k i).pos.le, RamanujanBound.rank, ← (e _).elen_obj, ← ENNReal.ofReal_coe_nnreal]
    exact congrArg _ (objectLength_congr ((ModuleCat.imageIsoRange _).symm ≪≫ PreservesImage.iso (e _).F ((Z k i).F.map f)))
  obtain ⟨S, _, _, _, Φ, _, _, p, j, nat⟩ := exists_lims (U := U) (c := c) F M.obj
    (fun f => let ⟨x, t⟩ := lim f; ⟨.ofReal x, by simp, fun k => by simpa only [rk] using ENNReal.tendsto_ofReal (t k)⟩) fun k =>
    h.tendsto A reg (M.map (F k)) (fun i n => zero_add (n • 𝔸.h) ▸ Grand.good_transfer (deep k i).good (e _).F n)
      (fun i a a' => (congrArg (e _).F.map ((deep k i).nil Y mem a a')).trans (Functor.map_zero ..)) (fun i => (complex 𝔸 e (deep k i).good).2)
      (((Set.finite_Iic r).eventually_all.2 (bdd k)).mono fun i u n l => le_of_eq_of_le (by
        change (Z k i).c * (elen ((e _).F.obj ((Z k i).F.obj _))).toReal = _
        simp [View.rank, (e _).elen_obj]) (u n l))
  choose _ _ nil f lim using p
  have same := h.1 S (E := ⟨_, f true⟩) (F := ⟨_, f false⟩) ((IsExt.id_zero _ (isZero_zero _)).iso₂ (ObjectProperty.isoMk _ ((𝔸.of S).mapIso
    (GrMod.isoMk j fun a b x => nat a b (M.act a b x))))) (nil _) ((nilClass Y).fin.zero (isZero_zero _))
  rw [← h.1 S (.id_zero ⟨_, f true⟩ (isZero_zero _)) (nil _) ((nilClass Y).fin.zero (isZero_zero _))] at same
  exact sub_eq_zero.2 same.symm ▸ (lim true).sub (lim false)

end FormsAsCovers.Tests.Limit
