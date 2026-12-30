import Gln.GaussianModel.SteinbergForms.Theta.Faithful.Limit
import Gln.GaussianModel.SteinbergForms.Theta.Torus.Main
import Gln.GaussianModel.SteinbergForms.Legs.Points.Basic

noncomputable section
namespace SteinbergForms.CM.Faithful
open NumberField GaussianFoundations Maass Abelian Filter Topology Matrix
open SteinbergForms.Theta hiding Full
open GaussianFoundations.Ideles (Place)
open scoped ComplexOrder Classical

variable [Datum] {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {u : (Full D)ˣ} {C κ : ℝ}

def nsq (a : Mats) : ℝ := ∑ c : Col, ∑ i, ‖a c.1 i c.2‖ ^ 2

theorem normSq_nonneg₂ (a) : 0 ≤ nsq a := by unfold nsq; positivity

theorem normSq_smul₂ (t : ℝ) (a) : nsq (t • a) = t ^ 2 * nsq a := by simp [nsq, Finset.mul_sum, mul_pow]

theorem normSq_mul_le (a b) : nsq (a * b) ≤ nsq a * nsq b := by
  simp only [nsq, Finset.mul_sum _ fun c : Col => ∑ i, ‖b c.1 i c.2‖ ^ 2]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Fintype.sum_prod_type]
  grw [← Finset.single_le_sum (f := fun w => ∑ j, ∑ i, ‖a w i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ c.1), Finset.sum_comm, Finset.sum_mul]
  gcongr with i
  grw [← Finset.sum_mul_sq_le_sq_mul_sq, Pi.mul_apply, Matrix.mul_apply, norm_sum_le]; simp

theorem posSemidef_polar_sub {g h : Mats} {a b : ℝ} (i : IsUnit g) (j : IsUnit h) (l : ∀ x, b * nsq (x * h) ≤ a * nsq (x * g)) : (a • polar ∅ g - b • polar ∅ h).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (((posDef_polar (holo_far _) i).1.smul (.all a)).sub ((posDef_polar (holo_far _) j).1.smul (.all b))) fun z => by
    obtain ⟨x, rfl⟩ := (coords ∅).surjective z
    have e g : star (coords ∅ x) ⬝ᵥ polar ∅ g *ᵥ coords ∅ x = (nsq (x * g) : ℝ) := herm_polar_self (holo_far g) x
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, e, Complex.real_smul, sub_nonneg]; exact mod_cast l x

abbrev variety (g : (Full D)ˣ) (B : GL (Fin n) Qbar) := (polarised ∅ g B).scale 0

theorem variety_pol (g B) : (variety g B).pol = polar ∅ (realMat g.1) := by simp

theorem variety_weight (h : modulus u = 1) (g B) : (variety (g * u) B).weight = (variety g B).weight := by ext; simp [h]

def Preserves (x : Full D) : Prop := ∀ y ∈ integers, y * x ∈ integers

theorem torsion_sub_mem {g a b} (h : a - b ∈ lattice 1) : torsion g a - torsion g b ∈ lattice g :=
  sub_torsion_mem.2 (by simpa using add_mem (torsion_spec g a) (mem_lattice.1 h))

variable [HasAdic W]

theorem ker_eq {a b} (h : a - b ∈ lattice 1) (g B w ν) : (family W ∅ g B 1 0 w).ker (a, ν) = (family W ∅ g B 1 0 w).ker (b, ν) :=
  (variety g B).ker_congr W _ w ν (torsion_sub_mem h)

theorem exists_fills : ∃ c > 0, ∀ g B, (family W ∅ g B 1 0).Fills (Fintype.card Ix) c := by
  obtain ⟨C, r⟩ := exists_round
  refine (Polarised.exists_fills Ix C).imp fun c => .imp_right fun h g B => ?_
  have h := h (r (g := g) (B := B) (.inl rfl) (by simp) 0) W (1 : Motives.GalQ)
  refine ⟨fun p => Pattern.regular_push.1 (h.regular _), fun a b c d v p Y => le_of_eq_of_le ?_ (h.rk_span_le a b c d (torsion g v) (fun k => (torsion g (p k).1, (p k).2)) Y)⟩
  congr 3; exact Config.ext rfl (funext fun k => by cases k <;> rfl)

theorem pulls (one : modulus u = 1) (int : Preserves u) (le : nsq (realMat u.1) ≤ C) {m : D → D} (t : D)
    (h : ∀ a, Alg.of FullAdeleRing a * u.1 + Alg.of FullAdeleRing t - Alg.of FullAdeleRing (m a) ∈ integers) (g B) : (family W ∅ g B 1 0).Pulls (family W ∅ (g * u) B 1 0) m C := by
  intro α _ w w' w0 l p Y
  have c X : (Torus.Hom.id (point ∅)).cls X = X := by simp [Torus.Hom.cls]
  have lat a (m : a ∈ lattice g) : a ∈ lattice (g * u) := mem_lattice.2 (by simpa [mul_assoc] using int _ (mem_lattice.1 m))
  have pos := ((variety g B).posDef.smul (sub_pos.2 l)).add_posSemidef (posSemidef_polar_sub (a := C * w) (b := w) (g.isUnit.map realMat) ((g * u).isUnit.map realMat) fun x => by
    have := normSq_nonneg₂ (x * realMat g.1)
    grw [Units.val_mul, map_mul, ← mul_assoc x, normSq_mul_le _ (realMat u.1), le]; linarith)
  rw [← variety_pol g B, ← variety_pol (g * u) B, sub_smul, sub_add_sub_cancel, ← c (variety (g * u) B).pol] at pos
  have key := Polarised.span_hom W (1 : Motives.GalQ) (y := variety g B) (z := variety (g * u) B) (.id _) lat (by rw [c]; exact Polarised.posDef _) w0
    ((mul_nonneg ((normSq_nonneg₂ _).trans le) w0.le).trans_lt l) (torsion (g * u) t) pos (fun ν f => by simp only [Polarised.mem_ideal, variety_weight one]; simp)
    (fun k => (torsion g (p k).1, (p k).2)) Y
  have site a : torsion g a + torsion (g * u) t - torsion (g * u) (m a) ∈ lattice (g * u) := by
    rw [sub_torsion_mem]; convert add_mem (add_mem (int _ (torsion_spec g a)) (torsion_spec (g * u) t)) (h a) using 1
    rw [map_add, Units.val_mul]; noncomm_ring
  refine le_of_eq_of_le ((Config.equiv_of_ker (funext fun k => ?_)).span_eq Y) key
  exact ((variety (g * u) B).ker_congr W (1 : Motives.GalQ) w (p k).2 (site (p k).1)).symm

theorem exists_determines : ∃ R > 0, ∀ {u : (Full D)ˣ} {κ w ν : ℝ} {α : Type} [Finite α] {p : α → D × ℝ} (a : D), modulus u = 1 → Preserves u → realMat u.1 = κ • 1 → 0 < κ → 0 < w →
    R * w < ν * κ ^ 2 → (∀ d ∈ lattice u, ∃ k, (p k).1 - (a + d) ∈ lattice 1 ∧ ν ≤ (p k).2) → ∀ g B, ((family W ∅ g B 1 0 w).comap p).Determines := by
  obtain ⟨C, r⟩ := exists_round
  replace r g B := r (s := ∅) (g := g) (B := B) (.inl rfl) (by simp) 0
  have := (r 1 1).pos
  refine ⟨64 * Polarised.radius Ix C, by unfold Polarised.radius; positivity, fun {u κ w ν α _ p} a one int real k0 w0 big all g B => ?_⟩
  have q z : quad (variety (g * u) B).pol z = κ ^ 2 * quad (variety g B).pol z := by
    obtain ⟨x, rfl⟩ := (coords ∅).surjective z
    have e g : quad (polar ∅ g) (coords ∅ x) = nsq (x * g) := congr($(herm_polar_self (holo_far g) x).re)
    simp only [variety_pol, e, Units.val_mul, map_mul, real, mul_smul_comm, mul_one, normSq_smul₂]
  have c : (variety g B).Covers (lattice (g * u)) (Polarised.radius Ix C / κ ^ 2) := by
    obtain ⟨long, l, s, l0, ls, x, y, h⟩ := (r (g * u) B).covers
    exact ⟨long, l, s, l0, ls, variety_weight one g B ▸ x, variety_weight one g B ▸ y, fun z => (h z).imp fun _ => .imp_right (.imp fun _ => .imp_right fun h => by
      rw [q, q] at h; rw [le_div_iff₀ (by positivity)]; linarith)⟩
  refine c.determines (ν := ν) W (1 : Motives.GalQ) (p := fun k => (torsion g (p k).1, (p k).2)) w0 (by field_simp; linarith) (torsion g a) fun b m => ?_
  obtain ⟨d, h⟩ := exists_torsion 1 (Alg.of FullAdeleRing b * g.1)
  refine (all d (mem_lattice.2 ?_)).imp fun k => .imp_left fun l => sub_mem_comm_iff.1 (sub_torsion_mem.2 ?_)
  · convert add_mem (int _ h) (mem_lattice.1 m) using 1; simp; noncomm_ring
  · convert sub_mem (sub_mem (torsion_spec g a) h) (mem_lattice.1 l) using 1; simp; noncomm_ring

theorem mass_le {w ν : ℝ} (h : 0 < w) (l : ν ≤ 1) (g B a) : 1 - rk ((family W ∅ g B 1 0 w).ker (a, ν)) ≤ 1 / (w ^ Fintype.card Ix * (polarised ∅ 1 1).size) := by
  have := (excess_mono₃ le_rfl ((variety g B).ker_anti W (1 : Motives.GalQ) w (torsion g a) l)).trans ((variety g B).excess_ker_le W _ h _ le_rfl zero_le_one)
  rw [Polarised.ker_of_nonpos _ _ _ _ _ le_rfl, size_eq (by simp), excess_of_ge₂ le_top] at this
  simpa [-Fintype.card_prod] using! this

variable {v : Place F}

def AtPlace (v : Place F) (a : D) : Prop := ∀ w ≠ v, Alg.of _ a ∈ integersAt w

def powerTorsion (q : ℕ) : AddSubgroup D where
  carrier := {a | ∀ᶠ k in atTop, q ^ k • a ∈ lattice 1}
  zero_mem' := by simp
  add_mem' a b := (a.and b).mono fun _ h => smul_add (M := ℕ) (A := D) .. ▸ add_mem h.1 h.2
  neg_mem' := by simp [-eventually_atTop]

theorem mem_powerTorsion {q k : ℕ} {a} (h : q ^ k • a ∈ lattice 1) : a ∈ powerTorsion q :=
  (eventually_ge_atTop k).mono fun j l => by rw [← Nat.sub_add_cancel l, pow_add, mul_smul]; exact nsmul_mem h _

theorem smul_mem_integersAt {r : v.adicCompletion F} (l : ‖r‖ ≤ 1) {x} (h : x ∈ integersAt v) : r • x ∈ integersAt v :=
  ⟨fun k => by grw [map_smul, norm_smul, l, h.1 k, one_mul], fun k => by grw [reducedNorm_smul₂, norm_mul, norm_pow, l, one_pow, one_mul]; exact h.2 k⟩

theorem preserves_scalar {z} (h : z ∈ Ideles.integral F) : Preserves (algebraMap FullAdeleRing _ (Away.proj ∅ z)) := fun x m => mem_integers_iff.2 fun v k => by
  rw [← Algebra.commutes, ← Algebra.smul_def, Addr.fin_smul, Away.fin_proj]; exact smul_mem_integersAt (h v) (mem_integers_iff.1 m v k)

theorem AtPlace.mem {q : ℕ} {a} (h : AtPlace v a) (m : (q : 𝓞 F) ∈ v.asIdeal) (n : v ∉ primesOverEll) : a ∈ powerTorsion q := by
  have l : ‖(q : v.adicCompletion F)‖ < 1 := by simpa using (FinitePlace.norm_lt_one_iff_mem F v q).2 m
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) l).mul_const ‖Alg.coords (Alg.of (v.adicCompletion F) a)‖).eventually_le_const (u := 1) (by simp)] with k l
  refine mem_lattice.2 (mem_integers_iff.2 fun w _ => ?_)
  rw [Units.val_one, mul_one, Addr.fin_addr, map_nsmul]
  obtain rfl | e := eq_or_ne w v
  · rwa [mem_integersAt n, map_nsmul, ← Nat.cast_smul_eq_nsmul (w.adicCompletion F), norm_smul, Nat.cast_pow, norm_pow]
  exact nsmul_mem (h w e) _

theorem exists_expanding (v : Place F) (C : ℝ) : ∃ (u : (Full D)ˣ) (κ : ℝ), modulus u = 1 ∧ Preserves u ∧ realMat u.1 = κ • 1 ∧ 0 < κ ∧ C < κ ^ 2 ∧ ∀ a ∈ lattice u, AtPlace v a := by
  let π : (Full D)ˣ := central (Units.map (Away.proj ∅).toMonoidHom (Ideles.primeIdele v))
  have mod z : modulus (central (Units.map (Away.proj ∅).toMonoidHom z) : (Full D)ˣ) = Ideles.inorm z ^ n := by
    rw [modulus_central_eq]; congr 2; ext1; simp [Away.val_idele, FullAdeleRing.idem]
  have l : modulus π < 1 := mod _ ▸ pow_lt_one₀ (Ideles.inorm_pos _).le (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Ideles.one_lt_pnorm v))) (NeZero.ne n)
  have t := neg_pos.2 (Real.log_neg (modulus_pos π) l)
  let u := dilate (-Real.log (modulus π)) * π
  have fin w h : Addr.fin w h u.1 = algebraMap _ _ (Ideles.ev w (Ideles.primeIdele v).1) := by simp [u, π, dilate]
  have real : realMat π.1 = 1 := funext fun w => ((realSplit D ∅ w).mat_algebraMap _).trans (by simp [val_realSplit])
  have dil t : realMat (dilate t).1 = Real.exp (t / n / Module.finrank ℚ F) • 1 := funext fun w => by
    change (realSplit D ∅ w).mat (algebraMap FullAdeleRing _ _) = _
    have (r : ℝ) : cmTwist w r = r := by unfold cmTwist; split <;> simp
    rw [Split.mat_algebraMap, val_realSplit, Algebra.algebraMap_eq_smul_one]; simp [neg_div, this, -Complex.ofReal_exp]
  have := NeZero.pos n; have := Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨j, big⟩ := pow_unbounded_of_one_lt C (one_lt_pow₀ (Real.one_lt_exp_iff.2 (show 0 < -Real.log (modulus π) / n / Module.finrank ℚ F by positivity)) two_ne_zero)
  refine ⟨u ^ j, _, ?_, fun y m => mem_integers_iff.2 fun w h => ?_, ?_, by positivity, pow_right_comm (M := ℝ) .. ▸ big, fun a m w ne => ?_⟩
  · rw [map_pow, map_mul, dilate, mod, Ideles.inorm_realIdele, ← Real.exp_nat_mul, neg_neg, mul_neg, mul_div_cancel₀ _ (by positivity), Real.exp_neg,
      Real.exp_log (modulus_pos π), inv_mul_cancel₀ (modulus_pos π).ne', one_pow]
  · rw [map_mul, Units.val_pow_eq_pow_val, map_pow, fin, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def]
    exact smul_mem_integersAt ((norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (by
      obtain rfl | n := eq_or_ne w v
      exacts [by simpa using Nat.cast_inv_le_one _, by simp [Ideles.ev_primeIdele_ne n]]))) (mem_integers_iff.1 m w h)
  · rw [Units.val_pow_eq_pow_val, map_pow, Units.val_mul, map_mul, real, mul_one, dil, smul_pow, one_pow]
  simpa [fin, Ideles.ev_primeIdele_ne ne] using mem_integers_iff.1 (mem_lattice.1 m) w (Finset.notMem_empty w)

theorem exists_suffices {I : Type} (g : I → (Full D)ˣ) (B : I → GL (Fin n) Qbar) : ∃ R > 0, ∀ {u : (Full D)ˣ} {κ w η : ℝ} {S : Set D} (a : D), modulus u = 1 → Preserves u →
    realMat u.1 = κ • 1 → 0 < κ → 0 < w → R * w < η * κ ^ 2 → (∀ d ∈ lattice u, a + d ∈ S) → Suffices (fun i => family W ∅ (g i) (B i) 1 0) S w η := by
  refine (exists_determines W).imp fun R => .imp_right fun det u κ w η S a one int real k0 w0 big h => ?_
  have : Finite ((lattice u).map (lattice 1).mkQ) := Module.finite_of_fg_torsion _ fun ⟨_, d, _, e⟩ =>
    let ⟨N, z, m⟩ := exists_smul_lattice 1 d
    ⟨⟨N, by simpa⟩, by subst e; exact Subtype.ext ((Submodule.Quotient.mk_eq_zero (x := (N : ℤ) • d) _).2 (by rwa [natCast_zsmul]))⟩
  choose s m e' using fun b : (lattice u).map (lattice 1).mkQ => b.2
  exact ⟨_, this, (a + s ·), fun b => h _ (m b), fun i => det (ν := η) a one int real k0 w0 big
    (fun d k => ⟨⟨_, d, k, rfl⟩, by simpa using (Submodule.Quotient.eq _).1 (e' ⟨_, d, k, rfl⟩), le_rfl⟩) ..⟩

theorem suffices_atPlace {I : Type} (g : I → (Full D)ˣ) (B : I → GL (Fin n) Qbar) (v : Place F) {w η : ℝ} (w0 : 0 < w) (e : 0 < η) {S : Set D} (a : D)
    (h : ∀ z, AtPlace v z → a + z ∈ S) : Suffices (fun i => family W ∅ (g i) (B i) 1 0) S w η :=
  let ⟨R, _, det⟩ := exists_suffices W g B
  let ⟨_, _, one, int, real, k0, big, at_v⟩ := exists_expanding v (R * w / η)
  det a one int real k0 w0 ((div_lt_iff₀' e).1 big) fun d m => h d (at_v d m)

end SteinbergForms.CM.Faithful
