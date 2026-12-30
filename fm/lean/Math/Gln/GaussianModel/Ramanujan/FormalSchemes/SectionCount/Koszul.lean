import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.FiniteModule
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.FreeFactorisation
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.CousinProblem

namespace RamanujanBound.Formal.Count
open Filter Topology Space
open MvPowerSeries (C)
open MvPolynomial (aeval X)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R]
  {𝔞 𝔟 : 𝔛.Z → Ideal 𝔛.Series} {w l n : ℤ} {x : 𝔛.Z} {g u v : Fn 𝔛} {E : Over 𝔛 R} {F : 𝔛.Z → Over 𝔛 R} {𝒱 : 𝔛.LocalSystem R}

attribute [local instance 2000] Semiring.toNatAlgebra Ring.toIntAlgebra

noncomputable abbrev cut (u : Fn 𝔛) (y : 𝔛.Z) : Ideal 𝔛.Series := 𝔛.idealAt y ⊔ .span {u y}

theorem mem_cut {φ : 𝔛.Series} : φ ∈ cut u x ↔ Ideal.Quotient.mk (𝔛.idealAt x) (u x) ∣ Ideal.Quotient.mk _ φ := by
  rw [cut, sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]

theorem smul_mem_cut (u : Fn 𝔛) (E : Over 𝔛 R) : u • E ∈ null R (cut u) := null_smul (fun _ => mem_cut.2 dvd_rfl) E

theorem null_le_cut : null R 𝔛.idealAt ≤ null R (cut u) := null_mono fun _ => le_sup_left

theorem null_div (r : ∀ y φ, g y * φ ∈ 𝔞 y → φ ∈ 𝔟 y) (h : g • E ∈ null R 𝔞) : E ∈ null R 𝔟 := fun y =>
  mem_nul_iff_slice_mem.2 fun i => r y _ (by simpa using mem_nul_iff_slice_mem.1 (h y) i)

def Pair (u v : Fn 𝔛) : Prop := ∀ y, IsPair (Ideal.Quotient.mk (𝔛.idealAt y) (u y)) (Ideal.Quotient.mk _ (v y))

theorem Pair.left (h : Pair u v) (y φ) : u y * φ ∈ 𝔛.idealAt y → φ ∈ 𝔛.idealAt y := by
  simpa only [← Ideal.Quotient.eq_zero_iff_mem, map_mul] using (h y).left _

theorem Pair.right (h : Pair u v) (y φ) : v y * φ ∈ cut u y → φ ∈ cut u y := by simpa only [mem_cut, map_mul] using (h y).right _

theorem rows_null (h : E ∈ null R 𝔞) : E ∈ rows 𝒱 𝔞 n x := hom_null (.of_forall h)

theorem rows_smul (h : g ∈ sec 𝔞 w) (a : E ∈ rows 𝒱 𝔞 n x) (d : w + n = l := by first | rfl | (push_cast; ring)) : g • E ∈ rows 𝒱 𝔞 l x := hom_smul (h x) a d

theorem Pair.solve (pr : Pair u v) (hu : u ∈ sec 𝔛.idealAt w) (h : ∀ x, u • F x - E ∈ rows 𝒱 𝔛.idealAt (w + n) x) {a : Over 𝔛 R}
    (ha : ∀ x, a ∈ rows 𝒱 𝔛.idealAt (w + n) x) (z : v • (E - a) ∈ null R (cut u)) : ∃ E, ∀ x, F x - E ∈ rows 𝒱 𝔛.idealAt n x :=
  (exists_sub_smul (null_div pr.right z)).imp fun G z x => hom_div (l := w + n) isCoherent_idealAt (hu x) (.of_forall pr.left) <| mem_rows.1 <| by
    convert add_mem (add_mem (h x) (ha x)) (rows_null z) using 1; module

theorem cross_mem (hu : u ∈ sec 𝔞 w) (hv : v ∈ sec 𝔞 w) {G : Over 𝔛 R} (a : ∀ x, u • F x - E ∈ rows 𝒱 𝔞 n x) (b : ∀ x, v • F x - G ∈ rows 𝒱 𝔞 n x) (x) :
    v • E - u • G ∈ rows 𝒱 𝔞 (w + n) x := by
  convert sub_mem (rows_smul hu (b x) rfl) (rows_smul hv (a x) rfl) using 1; module

theorem solve_sum {m : ℕ} {f h : Fin m → Fn 𝔛} (mh : ∀ a, h a ∈ sec 𝔞 (l - w)) (eq : ∀ y, (g - ∑ a, h a * f a) y ∈ 𝔞 y)
    (s : ∀ a, ∃ E, ∀ x, f a • F x - E ∈ rows 𝒱 𝔞 (w + n) x) : ∃ E, ∀ x, g • F x - E ∈ rows 𝒱 𝔞 (l + n) x := by
  choose E s using s
  refine ⟨∑ a, h a • E a, fun x => ?_⟩
  convert add_mem (rows_null (null_smul eq (F x))) (sum_mem (t := .univ) fun a _ => rows_smul (l := l + n) (mh a) (s a x)) using 1
  simp only [sub_smul, smul_sub, Finset.sum_smul, mul_smul, Finset.sum_sub_distrib, sub_add_sub_cancel]

theorem eventually_torsion (c : F ∈ cousin (rows 𝒱 𝔛.idealAt n)) {w : ℕ} (pos : 0 < w) (hg : g ∈ sec 𝔛.idealAt w) :
    ∀ᶠ M : ℕ in atTop, ∃ E, ∀ x, g ^ M • F x - E ∈ rows 𝒱 𝔛.idealAt (M * w + n) x := by
  rw [← pow_one 𝔛.idealAt] at c
  obtain ⟨m, e, f, cov, h⟩ := exists_cover 1 c
  choose z h using h
  obtain ⟨j, pj, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun a => eventually_solve (F := (F · - F (z a))) one_ne_zero (cov.mem a)
    (fun x => (c x).mono fun _ h => by simpa using mem_rows.1 h) fun y u => by simpa using neg_mem (mem_rows.1 (h a y u)))).exists
  rw [pow_one] at cov h
  exact ((cov.pow pj).eventually_sum pos hg).mono fun M ⟨_, mh, eq⟩ => solve_sum mh eq fun a =>
    let ⟨E, _, s⟩ := h a; ⟨f a ^ j • F (z a) + E, fun x => by rw [← sub_sub, ← smul_sub]; exact s x⟩

structure Solves (𝒱 : 𝔛.LocalSystem R) (w : ℤ) (g : Fn 𝔛) : Prop where
  mem : g ∈ sec 𝔛.idealAt w
  out {n : ℤ} {F : 𝔛.Z → Over 𝔛 R} : F ∈ cousin (rows 𝒱 𝔛.idealAt n) → ∃ E, ∀ x, g • F x - E ∈ rows 𝒱 𝔛.idealAt (w + n) x

variable {e : ℕ} {b : Fin (𝔛.r + 1) → ∀ U, 𝔛.O U}

theorem pair_forms (h : 𝔛.IsFiniteMap e b) {w : ℕ} {u v : MvPolynomial _ k} (hu : u.IsHomogeneous w) (hv : v.IsHomogeneous w) (z : u ≠ 0)
    (co : IsRelPrime u v) (M : ℕ) : Pair (aeval (taylorSeriesFamily 𝔛 <| b ·) u ^ M) (aeval (taylorSeriesFamily 𝔛 <| b ·) v ^ M) := fun y => by
  simpa only [← MvPolynomial.comp_aeval_apply, stalk_red, Pi.pow_apply, map_pow] using (isPair_forms h hu hv z co y).pow M M

theorem solves_triv (h : 𝔛.IsFiniteMap e b) (hg : g ∈ sec 𝔛.idealAt w) (kill : Kills (onZ 𝔛) e (red <| taylorSeriesFamily 𝔛 <| b ·) w (red g)) :
    Solves (triv 𝔛 R) w g := by
  refine ⟨hg, fun {n F} c => ?_⟩
  obtain ⟨M, s⟩ := (eventually_all.2 fun i => eventually_torsion c h.pos (taylorSeriesFamily_mem (h.family i))).exists
  choose E s using s
  obtain ⟨l, j, i, lj, li, ji⟩ := (Fintype.two_lt_card_iff (α := Fin (𝔛.r + 1))).1 (by simpa using 𝔛.two_le)
  have pr := pair_forms h (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k i) (MvPolynomial.X_ne_zero j)
    (MvPolynomial.X_prime.irreducible.isRelPrime_iff_not_dvd.2 (mt MvPolynomial.X_dvd_X.1 ji)) M
  have kill := kill i j l li lj M
  have mt (i) := sec_pow (taylorSeriesFamily_mem (h.family i)) M rfl
  obtain ⟨t, et⟩ : ∃ t : _ → Fn 𝔛, ∀ i, taylorSeriesFamily 𝔛 (b i) ^ M = t i := ⟨_, fun _ => rfl⟩
  simp only [MvPolynomial.aeval_X, ← map_pow red, et] at s pr kill mt
  have reg (i j x) := hom_triv.1 (cross_mem (mt i) (mt j) (s i) (s j) x)
  have (a : _) : ∃ z ∈ sec 𝔛.idealAt (M * e + (w + n)), ∀ y, (g * part a (t i • E j - t j • E i) - t i * z) y ∈ cut (t j) y := by
    have m (i j) : red (part a (t j • E i - t i • E j)) ∈ onZ 𝔛 _ := Submodule.mem_map_of_mem (p := sec _ _) fun x => (reg i j x).1 a
    obtain ⟨_, ⟨z, mz, rfl⟩, d⟩ := kill _ _ (m j l) _ (m l i) _ (m j i) <| by
      simp only [← map_mul red, ← map_add red]
      exact congrArg _ (funext fun y => by simp [part]; ring)
    exact ⟨z, by convert mz using 0; ring_nf; rfl, fun y => mem_cut.2 (by simpa using map_dvd (Red.stalk y) d)⟩
  choose z mz d using this
  obtain ⟨T, ex⟩ := eventually_expand (K := .univ) fun x _ => reg j i x
  refine pr.solve (E := g • E j) (mt j) (fun x => by rw [smul_comm, ← smul_sub]; exact rows_smul hg (s j x))
    (fun x => hom_triv.2 (Reg.sum (s := T) fun a => .tmul (mz a x) (base k R a))) fun y => ?_
  convert add_mem (add_mem (Submodule.smul_mem (idealWithCoefficients R (cut (t j) y)) (g y) (Submodule.smul_mono_left le_sup_left (ex y trivial))) (smul_mem_cut (t j) (g • E i) y))
    (sum_mem (t := T) fun a _ => Submodule.smul_mem_smul (d a y) (Submodule.mem_top (x := C (base k R a)))) using 1
  simp only [Pi.smul_apply', Pi.sub_apply, Pi.mul_apply, part, Finset.sum_apply, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  module

theorem Solves.eventually {w : ℕ} (s : Solves (triv 𝔛 R) w g) (pos : 0 < w) (𝒱 : 𝔛.LocalSystem R) :
    ∀ᶠ M : ℕ in atTop, Solves 𝒱 ((M + 1) * w : ℕ) (g ^ (M + 1)) := by
  obtain ⟨P⟩ := nonempty_factor 𝒱 (pow_one 𝔛.idealAt).le
  refine (P.cover.eventually_sum pos s.mem).mono fun M ⟨h, mh, eq⟩ => ⟨sec_pow s.mem _, fun {n F} c => ?_⟩
  simp only [pow_succ, mul_smul, show ((M + 1) * w : ℕ) + n = M * w + (w + n) by push_cast; ring]
  refine solve_sum mh eq fun a => ?_
  obtain ⟨E, t⟩ := s.out (F := (F · * P.col a)) fun x => (c x).mono fun y m => by rw [← sub_mul]; exact hom_mul m (P.col_mem a y) rfl
  refine ⟨E * P.row a, fun x => ?_⟩
  convert sub_mem (mem_rows.2 (hom_mul (l := P.e + (w + n)) (t x) (P.row_mem a x))) (rows_null (P.mul a (g • F x))) using 1
  exact funext fun y => by simp [sub_mul]

theorem exists_solves (𝒱 : 𝔛.LocalSystem R) : ∃ (w : ℕ) (u v : Fn 𝔛), Pair u v ∧ Solves 𝒱 w u ∧ Solves 𝒱 w v := by
  obtain ⟨e, b, h⟩ := 𝔛.exists_finiteMap
  obtain ⟨w, pos, u, v, z, co, all⟩ := (isFinite_onZ h).pair
  have (q) (m : q ∈ [u, v]) : Solves (triv 𝔛 R) (w * e : ℕ) (aeval (taylorSeriesFamily 𝔛 <| b ·) q) := by
    obtain ⟨-, ⟨f, m, eq : red f = _⟩, kill⟩ := all q m
    rw [← MvPolynomial.comp_aeval_apply] at eq kill
    exact solves_triv h (fun x => let ⟨g, a, s⟩ := m x; ⟨g, a, s.mono fun y s => by simpa using add_mem s (red_eq.1 eq y)⟩) kill
  obtain ⟨M, s⟩ := (((this u (by simp)).eventually (mul_pos pos h.pos) 𝒱).and ((this v (by simp)).eventually (mul_pos pos h.pos) 𝒱)).exists
  exact ⟨_, _, _, pair_forms h (all u (by simp)).1 (all v (by simp)).1 z co _, s⟩

end RamanujanBound.Formal.Count
