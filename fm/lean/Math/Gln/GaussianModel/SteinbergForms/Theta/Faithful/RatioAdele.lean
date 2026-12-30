import Gln.GaussianModel.SteinbergForms.Theta.Faithful.FarFamilies
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.AdelicFarPoint
import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.CoordinateSymmetries

noncomputable section
namespace SteinbergForms.CM.Faithful
open NumberField GaussianFoundations GaussianFoundations.Galois Maass Abelian Filter Topology
open SteinbergForms.Theta hiding Full
open GaussianFoundations.Ideles (Place)
open GaussianFoundations.Integers (constants)
open scoped Classical ComplexOrder

variable [Datum] {O : SteinbergRankThree.Origin} {q : ℕ} {I : Type}

def principal : Fˣ →* (Full D)ˣ := (Alg.unitOf FullAdeleRing).comp (Units.map (algebraMap F D).toMonoidHom)

theorem val_principal (e) : (principal e).1 = Alg.of FullAdeleRing (algebraMap F D e) := rfl

@[simp] theorem modulus_principal (e) : modulus (principal e) = 1 := Full.modulus_unitOf _

theorem exists_natCast {b : ℕ} (z : b ≠ 0) : ∃ u : (Full D)ˣ, modulus u = 1 ∧ Preserves u ∧ realMat u.1 = (b : ℝ) • 1 ∧ ∀ a, a ∈ lattice u ↔ b • a ∈ lattice 1 := by
  have e : (principal (.mk0 (b : F) (mod_cast z))).1 = b := by simp [val_principal]
  exact ⟨_, modulus_principal _, fun y m => e ▸ nsmul_eq_mul' y b ▸ nsmul_mem m b, by simp [e, Nat.cast_smul_eq_nsmul], by simp [mem_lattice, e, Nat.cast_comm]⟩

theorem exists_hasManySolutions (big : 1 < q) {𝒰 : Ultrafilter I} {g : I → (Full D)ˣ} (ratio : ∀ᶠ i in 𝒰, 1 ≤ modulus (g i)) (B : I → GL (Fin n) Qbar) :
    ∃ p : NeutralPattern O, (∀ k, p.site k ∈ powerTorsion q) ∧ (p.map (constants O.L).incl).HasManySolutions 𝒰 (fun i => family O.W ∅ (g i) (B i) 1 0) (Fintype.card Ix) := by
  obtain ⟨R, -, det⟩ := exists_determines O.W
  obtain ⟨w, w0, small⟩ := exists_pos_mul_lt one_half_pos (R * 7)
  have size := (polarised ∅ 1 1).size_pos
  obtain ⟨s, s0, h⟩ := many_solutions O.W (ϱ := w ^ Fintype.card Ix * (polarised ∅ 1 1).size / 2) w0 (by positivity)
  obtain ⟨k, α, _, _, a, Y, grid, card, bal, many⟩ := (h (w ^ Fintype.card Ix * (polarised ∅ 1 1).size * s / 16) (by positivity) q big).exists
  choose Z e using fun j => show ∃ Z, (constants O.L).incl Z = Y j from ⟨_, (constants O.L).incl_toLin (bal.neutral j)⟩
  obtain ⟨S, c, on⟩ := exists_on_family Z
  obtain ⟨label, T, uniform, -, t, d, l⟩ := (rich_top (Ω := (constants O.L).lin)).1.exists_isUniform c
  let f := (Fintype.equivFin α).symm
  obtain ⟨u, one, int, real, mem⟩ := exists_natCast (b := q ^ k) (by positivity)
  have d0 : 0 < w * (q ^ k : ℝ) ^ 2 := by positivity
  refine ⟨⟨_, d0, _, (a <| f ·), 1, (Z <| f ·), 0, 1, one_pos, label, uniform, S, T, c, t, d, fun _ => on _, l⟩, fun _ => mem_powerTorsion (grid.smul _),
    s / 2, by positivity, 1 / ((7 * (w * (q ^ k) ^ 2)) ^ Fintype.card Ix * (polarised ∅ 1 1).size), fun X => ?_, ?_⟩
  · have := bal.le (.id ⊤) X fun _ => trivial
    change _ * ∑ j, rk (X ⊓ (constants O.L).incl (Z (f j))) ≤ _
    simp only [e, f.sum_comp fun j => rk (X ⊓ Y j)]
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity), card] at this
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    push_cast; rw [pow_mul, mul_pow, mul_pow, div_pow]; field
  filter_upwards [Ioo_mem_nhdsGT one_half_pos, nhdsWithin_le_nhds ((ContinuousAt.tendsto (f := fun t => 1 - (w * (q ^ k) ^ 2 / (w * (q ^ k) ^ 2 + t)) ^ Fintype.card Ix)
    (x := 0) (by fun_prop (disch := positivity))).eventually_le_const (u := s / 2) (by simpa [d0.ne']))] with t m near
  filter_upwards [ratio] with i r
  refine ⟨det (ν := 1 / 2) 0 one int real (by positivity) (mul_pos (by norm_num) d0) (by change R * (7 * (w * _)) < _; push_cast; simp only [← mul_assoc]; gcongr)
    (fun d h => let ⟨j, h⟩ := grid.onto d ((mem d).1 h); ⟨f.symm j, show a (f _) - _ ∈ _ by simpa, show _ ≤ 1 - t by linarith [m.2]⟩) ..,
    fun _ => mass_le O.W (mul_pos (by norm_num) d0) (sub_le_self 1 m.1.le) .., ?_⟩
  have le := Polarised.below_of_le O.W (1 : Motives.GalQ) (y := variety (g i) (B i)) (y' := variety (g i) (B i)) d0 (add_pos d0 m.1) rfl
    (by rw [← sub_smul, add_sub_cancel_left]; exact (Polarised.posDef _).posSemidef.smul m.1.le) (fun j => torsion (g i) (a j)) (ν := 1) (ν' := fun _ => 1 - t)
    (fun _ _ z => Polarised.ideal_anti _ (mul_le_mul_of_nonneg_right (sub_le_self 1 m.1.le) z.le)) Y
  rw [Torus.vol_smul, Torus.vol_smul, mul_div_mul_right _ _ (Torus.vol_pos (Polarised.posDef _)).ne', ← div_pow] at le
  refine le_of_le_of_eq (b := ((family O.W ∅ (g i) (B i) 1 0 (w * (q ^ k) ^ 2 + t)).comap fun j => (a j, 1 - t)).count Y)
    (le_of_add_le_add_right ((add_halves s).trans_le (((many _ (B i) 0 r (by simpa)).trans le).trans (add_le_add le_rfl near)))) ?_
  rw [← Config.count_comap _ f fun j => .inr (f.surjective j), ← funext e]; rfl

def Imitates (q : ℕ) (C : ℝ) (b : ℕ) (h : (Full D)ˣ) : Prop := modulus h = 1 ∧ ∃ e e' : Fˣ,
  (Preserves (principal e) ∧ nsq (realMat (principal e).1) ≤ C * b) ∧ (Preserves (h * principal e').1 ∧ nsq (realMat (h * principal e').1) ≤ C * b) ∧
  (∀ x, b • x ∈ integers → x * ((h * principal e').1 - (principal e).1) ∈ integers) ∧
  ∃ v : Place F, (q : 𝓞 F) ∈ v.asIdeal ∧ ∃ y, y * Addr.fin v (Finset.notMem_empty v) ((h * principal e').1 - (principal e).1) = 1

theorem notMem_primesOverEll (cop : q.Coprime ℓ) {v : Place F} (h : (q : 𝓞 F) ∈ v.asIdeal) : v ∉ primesOverEll := mem_primesOverEll.not.2 (v.isPrime.notMem_of_isCoprime_of_mem cop.cast h)

theorem of_smul (e : Fˣ) (a : D) : Alg.of FullAdeleRing (e.1 • a) = Alg.of FullAdeleRing a * (principal e).1 := by rw [val_principal, ← map_mul, ← Algebra.commutes, Algebra.smul_def]

theorem pulls_principal {h : (Full D)ˣ} {e} {C : ℝ} (one : modulus h = 1) (int : Preserves (h * principal e).1) (le : nsq (realMat (h * principal e).1) ≤ C) {m : D → D} (t : D)
    (k : ∀ a, Alg.of FullAdeleRing (m a) - (Alg.of FullAdeleRing a * (h * principal e).1 + Alg.of FullAdeleRing t) ∈ integers) (g B) :
    (family O.W ∅ g B 1 0).Pulls (family O.W ∅ (g * h) B 1 0) m C := by
  intro α _ w w' z l p Y
  have := pulls O.W (by rwa [map_mul, modulus_principal, mul_one]) int le t (fun d => sub_mem_comm_iff.1 (k d)) g B z l p Y
  rwa [← mul_assoc, ((family_scalar O.W z (val_principal e) (g * h) B 1 0).comap _).span_eq] at this

theorem AtPlace.exists_preimage {v : Place F} {z} (h : AtPlace v z) {u : Full D} (int : Preserves u) {x} (inv : x * Addr.fin v (Finset.notMem_empty v) u = 1) :
    ∃ a, AtPlace v a ∧ Alg.of FullAdeleRing a * u - Alg.of FullAdeleRing z ∈ integers := by
  obtain ⟨a, near⟩ := exists_torsion 1 (Addr.single v (Finset.notMem_empty v) (Alg.of _ z * x))
  rw [Units.val_one, mul_one] at near
  have k : Addr.single v (Finset.notMem_empty v) (Alg.of _ z * x) * u - Alg.of FullAdeleRing z ∈ integers := mem_integers_iff.2 fun w _ => by
    rw [Addr.single_mul, mul_assoc, inv, mul_one]
    obtain rfl | n := eq_or_ne w v; exacts [by simp, by simpa [Addr.fin_single_ne _ _ n] using h w n]
  exact ⟨a, fun w n => by simpa [Addr.fin_single_ne _ _ n] using mem_integers_iff.1 near w (Finset.notMem_empty w),
    by simpa only [sub_mul, sub_add_sub_cancel] using add_mem (int _ near) k⟩

theorem eventually_linked (cop : q.Coprime ℓ) (g : I → (Full D)ˣ) (B : I → GL (Fin n) Qbar) (C : ℝ) {M η : ℝ} (m0 : 0 < M) (e0 : 0 < η) :
    ∀ᶠ b : ℕ in atTop, ∀ k h, b = q ^ k → Imitates q C b h → ∃ v : Place F, (q : 𝓞 F) ∈ v.asIdeal ∧ ∀ y ∈ powerTorsion q, ∀ z, AtPlace v z →
      Linked (fun i => family O.W ∅ (g i) (B i) 1 0) (fun i => family O.W ∅ (g i * h) (B i) 1 0) (powerTorsion q) M η y (y + z) := by
  obtain ⟨R, -, det⟩ := exists_suffices O.W g B
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop e0).eventually_gt_atTop (R * M * max C 1)] with b b0 big k h pow
  replace big : R * (M * (max C 1 * b)) < η * b ^ 2 := by linarith [mul_lt_mul_of_pos_right big (Nat.cast_pos.2 b0)]
  have up : C * b ≤ max C 1 * b := by gcongr; exact le_max_left ..
  have c1 : 1 ≤ max C 1 * b := one_le_mul_of_one_le_of_one_le (le_max_right ..) (mod_cast b0)
  rintro ⟨one, e, e', ⟨int, le⟩, ⟨int', le'⟩, agree, v, above, x, inv⟩
  refine ⟨v, above, fun y tor z at_v => ?_⟩
  have lat {a} : a ∈ lattice 1 ↔ Alg.of FullAdeleRing a ∈ integers := by rw [mem_lattice, Units.val_one, mul_one]
  have keep {a} (m : a ∈ powerTorsion q) : e.1 • a ∈ powerTorsion q := Eventually.mono m fun j m => by rw [lat, smul_comm, of_smul]; exact int _ (lat.1 m)
  obtain ⟨a, at_a, near⟩ := at_v.exists_preimage (fun x m => by rw [mul_sub]; exact sub_mem (int' x m) (int x m)) inv
  choose m hm using fun d => exists_torsion 1 (Alg.of FullAdeleRing d * (h * principal e').1 + Alg.of FullAdeleRing (y - e.1 • a))
  simp only [Units.val_one, mul_one] at hm
  have p := pulls_principal (O := O) (h := 1) (e := e) (C := max C 1 * b) (m := fun d => e.1 • d + (y - e.1 • a)) (map_one _) (by rwa [one_mul])
    (by rw [one_mul]; exact le.trans up) (y - e.1 • a) fun d => by rw [one_mul, map_add _ (e.1 • d), of_smul e d, sub_self]; exact zero_mem _
  simp only [mul_one] at p
  have p' := pulls_principal (O := O) one int' (le'.trans up) _ hm
  have diff {d z} (k : Alg.of FullAdeleRing d * ((h * principal e').1 - (principal e).1) - Alg.of FullAdeleRing z ∈ integers) : m d - (e.1 • d + (y - e.1 • a) + z) ∈ lattice 1 := by
    rw [lat, map_sub, map_add, map_add, of_smul e d]
    exact Set.mem_of_eq_of_mem (by rw [mul_sub]; abel) (add_mem (hm d) k)
  refine ⟨fun d => e.1 • d + (y - e.1 • a), m, _, c1, fun i => ⟨p (g i) (B i), p' (g i) (B i)⟩, ⟨a, add_sub_cancel .., fun i => ker_eq O.W (by simpa only [add_sub_cancel] using diff near) _ _⟩, ?_⟩
  obtain ⟨u, one, int, real, mem⟩ := exists_natCast b0.ne'
  refine det 0 one int real (Nat.cast_pos.2 b0) (mul_pos m0 (one_pos.trans_le c1)) big fun d k => ?_
  rw [mem] at k; rw [zero_add]
  have := diff (d := d) (z := 0) (by rw [map_zero, sub_zero]; exact agree _ (by rwa [← map_nsmul, ← lat]))
  rw [add_zero] at this
  exact ⟨add_mem (keep (mem_powerTorsion (pow ▸ k))) (sub_mem tor (keep (at_a.mem above (notMem_primesOverEll cop above)))), fun i => ker_eq O.W this _ _⟩

variable [Sheaves O.L] [Places O.L] (N : TrueCover O) [N.generic.NeBot]

theorem exists_moves (big : 1 < q) (cop : q.Coprime ℓ) {H : Set (Full D)ˣ} {C : ℝ} (h : ∀ᶠ b in atTop, ∃ h ∈ H, Imitates q C b h) :
    ∃ p : NeutralPattern O, (∃ k, q ^ k • p.probe ∈ lattice 1 ∧ ∀ a, q ^ k • p.site a ∈ lattice 1) ∧ ∃ h ∈ H, N.farValue p (h, 0) ≠ N.farValue p (1, 0) := by
  by_contra! fix
  obtain ⟨p, sites, many⟩ := exists_hasManySolutions (O := O) big (𝒰 := .of N.generic) (g := (·.g))
    (by simpa using (N.distant_ratio 1).filter_mono ((Ultrafilter.of_le N.generic).trans inf_le_left)) (·.frame)
  obtain ⟨c, c0, fills⟩ := exists_fills O.W
  refine many.false (T := powerTorsion q) _ c0 (fun _ => fills ..) (fun w w0 η e => ?_) fun M m η e => ?_
  · obtain ⟨_, _, _, _, _, _, _, _, _, v, m, _⟩ := h.exists
    exact suffices_atPlace O.W _ _ v w0 e 0 fun z a => by simpa using a.mem m (notMem_primesOverEll cop m)
  obtain ⟨k, ⟨h, mem, i⟩, link⟩ := ((tendsto_pow_atTop_atTop_of_one_lt big).eventually
    (h.and (eventually_linked (O := O) cop (fun y : N.FarPoint => y.g) (·.frame) C m e))).exists
  obtain ⟨v, m, link⟩ := link k h rfl i
  refine ⟨fun y => family O.W ∅ (y.g * h) y.frame 1 0, fun _ => fills .., fun a t => ?_, fun y t => suffices_atPlace O.W _ _ v (mul_pos (by norm_num) p.degree_pos) e y
    fun z a => ⟨add_mem t (a.mem m (notMem_primesOverEll cop m)), link y t z a⟩⟩
  simpa only [TrueCover.farValue, far, mul_one] using! fix (p.probed a) (Eventually.and t (eventually_all.2 sites)).exists h mem

end SteinbergForms.CM.Faithful
