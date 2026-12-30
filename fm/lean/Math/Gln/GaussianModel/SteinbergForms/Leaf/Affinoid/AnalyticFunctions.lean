import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.GaloisKummerActions

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open Rigid

variable [SteinbergRankThree.Datum] {n : ℕ} {α : Sort*} {s t : Stage} {Y V : Set (Pt n)} {f g : Pt n → Cl}

namespace Stage

theorem Fixes.mono {w : Pt n → α} (h : s.Fixes w) (l : s ≤ t) : t.Fixes w := fun _ _ _ c => let ⟨_, c, _⟩ := c.anti l; h c

theorem functions_mono (l : s ≤ t) (h : f ∈ s.fns n) : f ∈ t.fns n := fun _ _ _ c => let ⟨_, c, e⟩ := c.anti l; (h c).trans (e _)

theorem entry_mem_polys (i j) {a} (h : ‖a‖ ≤ (ℓ : ℝ) ^ s.2) : (·.entry i j a) ∈ s.polys n := Algebra.subset_adjoin ⟨i, j, a, h, rfl⟩

theorem const_mem_polys {c} (h : c ∈ s.1) : (fun _ => c) ∈ s.polys n := (s.polys n).algebraMap_mem ⟨c, h⟩

theorem mono_mem {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, ‖a i j‖ ≤ (ℓ : ℝ) ^ s.2) : Shtuka.mono a ∈ s.polys n := by
  convert (s.polys n).prod_mem (t := .univ) fun j _ => (s.polys n).prod_mem (t := .univ) fun i _ => entry_mem_polys i j (h j i)
  ext; simp [Shtuka.mono]

theorem comp_mem {S : Type} {R : Type*} [CommRing R] [Algebra R Cl] (φ : S → Pt n) {B : Subalgebra R (S → Cl)} (h : f ∈ s.polys n) (c : ∀ c ∈ s.1, (fun _ => c) ∈ B)
    (e : ∀ i j a, ‖a‖ ≤ (ℓ : ℝ) ^ s.2 → (fun x => (φ x).entry i j a) ∈ B) : (fun x => f (φ x)) ∈ B := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨i, j, a, h, rfl⟩ := h; exact e i j a h
  | algebraMap a => exact c a a.2
  | add _ _ _ _ a b => exact B.add_mem a b
  | mul _ _ _ _ a b => exact B.mul_mem a b

theorem polys_mono (l : s ≤ t) (h : f ∈ s.polys n) : f ∈ t.polys n :=
  comp_mem id h (fun _ m => const_mem_polys (l.1 m)) fun i j _ h => entry_mem_polys i j (h.trans (pow_le_pow_right₀ ell_gt.le l.2))

theorem polynomials_le_functions (s : Stage) : s.polys n ≤ s.fns n := Algebra.adjoin_le fun _ ⟨i, j, _, l, e⟩ => e ▸ fun _ _ _ c => c.entry i j l

theorem polys_bdd (h : f ∈ s.polys n) : f ∈ bdd s.1 .univ :=
  comp_mem id h (fun _ _ => mem_bdd fun _ _ => le_rfl) fun _ _ _ _ => mem_bdd (C := 1) fun _ _ => (Roots.norm_apply ..).le

variable (s Y) in
def fractions : Subalgebra s.1.int (Pt n → Cl) where
  carrier := {f | ∃ g ∈ s.polys n, ∃ d ∈ s.polys n, ∀ z ∈ Y, 1 ≤ ‖d z‖₊ ∧ f z * d z = g z}
  algebraMap_mem' c := ⟨_, const_mem_polys c.2.1, 1, one_mem _, by simp⟩
  add_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, c, _, d, k⟩ => ⟨_, add_mem (mul_mem a d) (mul_mem b c), _, mul_mem b d, fun z m =>
    ⟨by simpa using one_le_mul (h z m).1 (k z m).1, by simp only [Pi.add_apply, Pi.mul_apply, ← (h z m).2, ← (k z m).2]; ring⟩⟩
  mul_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, c, _, d, k⟩ => ⟨_, mul_mem a c, _, mul_mem b d, fun z m =>
    ⟨by simpa using one_le_mul (h z m).1 (k z m).1, by simp only [Pi.mul_apply, ← (h z m).2, ← (k z m).2]; ring⟩⟩

theorem _root_.SteinbergForms.Leaf.Rigid.ne_of_le {c : ℝ≥0} {a : Cl} (p : 0 < c) (h : c ≤ ‖a‖₊) : a ≠ 0 := nnnorm_pos.1 (p.trans_le h)

variable (s Y) in
abbrev ring := hull Y (s.fractions Y)

theorem mem_ring : f ∈ s.ring Y ↔ s.Analytic Y f := by
  refine ⟨fun h ε p => ?_, fun h => of_near fun ε p => ?_⟩
  · obtain ⟨e, m, l⟩ := h.2 ε p
    obtain ⟨g, a, d, b, k⟩ := frac_le (le_refl (s.fractions Y)) ⟨_, const_mem_polys (c := (ℓ : Cl)⁻¹) (by simp), 1, one_mem _, by simp⟩ m
    exact ⟨g, a, d, b, fun z m => ⟨(k z m).1, by simpa [← (k z m).2, ne_of_le one_pos (k z m).1] using l z m⟩⟩
  · obtain ⟨g, a, d, b, k⟩ := h ε p
    obtain ⟨C, -, c⟩ := polys_bdd a
    exact ⟨g / d, mem_near (le_frac ⟨g, a, d, b, fun z m => ⟨(k z m).1, div_mul_cancel₀ _ (ne_of_le one_pos (k z m).1)⟩⟩)
      (mem_bdd fun z m => (nnnorm_div ..).trans_le ((div_le_self zero_le (k z m).1).trans (c z trivial))), fun z m => (k z m).2⟩

namespace Analytic

theorem mem (h : s.Analytic Y f) : f ∈ s.ring Y := mem_ring.2 h

theorem comp (h : s.Analytic Y f) {φ : Pt n → Pt n} (k : ∀ g ∈ s.polys n, (fun z => g (φ z)) ∈ t.polys n) (l : Set.MapsTo φ V Y) : t.Analytic V fun z => f (φ z) :=
  fun ε p => let ⟨g, a, d, b, e⟩ := h ε p; ⟨_, k g a, _, k d b, fun _ m => e _ (l m)⟩

theorem mono (h : s.Analytic Y f) (l : s ≤ t) : t.Analytic Y f := h.comp (φ := id) (fun _ => polys_mono l) fun _ => id

theorem subset (h : s.Analytic Y f) (l : V ⊆ Y) : s.Analytic V f := h.comp (φ := id) (fun _ => id) l

theorem congr (h : s.Analytic Y f) (e : Y.EqOn f g) : s.Analytic Y g := mem_ring.1 (near_congr h.mem e)

theorem of_polys (h : f ∈ s.polys n) : s.Analytic Y f := fun _ _ => ⟨f, h, 1, by simp⟩

theorem const {c : Cl} (h : c ∈ s.1) : s.Analytic Y fun _ => c := of_polys (const_mem_polys h)

theorem add (h : s.Analytic Y f) (k : s.Analytic Y g) : s.Analytic Y (f + g) := mem_ring.1 (add_mem h.mem k.mem)

theorem sub (h : s.Analytic Y f) (k : s.Analytic Y g) : s.Analytic Y (f - g) := mem_ring.1 (sub_mem h.mem k.mem)

theorem mul (h : s.Analytic Y f) (k : s.Analytic Y g) : s.Analytic Y (f * g) := mem_ring.1 (mul_mem h.mem k.mem)

theorem pow (h : s.Analytic Y f) (k : ℕ) : s.Analytic Y (f ^ k) := mem_ring.1 (pow_mem h.mem k)

theorem of_near (h : ∀ ε > (0 : ℝ≥0), ∃ g, s.Analytic Y g ∧ ∀ z ∈ Y, ‖f z - g z‖₊ ≤ ε) : s.Analytic Y f :=
  mem_ring.1 (Rigid.of_near fun ε p => (h ε p).imp fun _ => .imp_left mem)

theorem inv (h : s.Analytic Y f) {c : ℝ≥0} (p : 0 < c) (l : ∀ z ∈ Y, c ≤ ‖f z‖₊) : s.Analytic Y f⁻¹ := fun ε o => by
  obtain ⟨g, a, d, b, k⟩ := h (min (c / 2) (ε * (c * c))) (by positivity)
  obtain ⟨N, e⟩ := pow_unbounded_of_one_lt c⁻¹ one_lt_ell
  have u := const_mem_polys (n := n) (s := s) (c := (ℓ ^ N)⁻¹) (inv_mem (pow_mem (natCast_mem ..) _))
  refine ⟨_, mul_mem b u, _, mul_mem a u, fun z m => ?_⟩
  obtain ⟨x, y⟩ := le_min_iff.1 (k z m).2
  have x := eq_left (x.trans_lt ((half_lt_self p).trans_le (l z m)))
  have v := (l z m).trans x.ge
  refine ⟨?_, ?_⟩
  · simpa [p.ne'] using mul_le_mul' (v.trans ((nnnorm_div ..).trans_le (div_le_self zero_le (k z m).1))) e.le
  · rw [Pi.mul_apply, Pi.mul_apply, mul_div_mul_right _ _ (by simp), ← inv_div, Pi.inv_apply, inv_sub_inv (ne_of_le p (l z m)) (ne_of_le p v)]
    grw [nnnorm_div, nnnorm_mul, x, flip_le y, ← l z m, mul_div_cancel_right₀ _ (by positivity)]

theorem exists_le (h : s.Analytic Y f) : ∃ C, ∀ z ∈ Y, ‖f z‖₊ ≤ C := h.mem.1.imp fun _ => And.right

theorem conj (h : s.Analytic Y f) {τ y z} (c : s.Conj τ y z) (u : y ∈ Y) (v : z ∈ Y) : f z = τ (f y) := by
  refine sub_eq_zero.1 (nnnorm_eq_zero.1 (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)))
  obtain ⟨g, a, d, b, k⟩ := h ε p
  refine tri (k z v).2 (flip_le ?_)
  rw [s.polynomials_le_functions a c, s.polynomials_le_functions b c, ← map_div₀, ← map_sub, nnnorm_gal]; exact (k y u).2

theorem indicator_mem (h : s.Analytic Y f) (k : s.Fixes (· ∈ Y)) : Y.indicator f ∈ s.fns n := fun τ y z c => by
  have e : (z ∈ Y) = (y ∈ Y) := k c
  by_cases m : y ∈ Y
  exacts [by simpa [e, m] using h.conj c m (e ▸ m), by simp [e, m]]

end Analytic

theorem analytic_mono {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, ‖a i j‖ ≤ (ℓ : ℝ) ^ s.2) : s.Analytic Y (Shtuka.mono a) := .of_polys (mono_mem h)

variable (s Y) in
def sec (w : Pt n → ℝ≥0) : Submodule s.1.int (Pt n → Cl) where
  carrier := {f | s.Analytic Y f ∧ ∀ z ∈ Y, ‖f z‖₊ ≤ w z}
  zero_mem' := ⟨.const (zero_mem _), by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun z m => add_le (a.2 z m) (b.2 z m)⟩
  smul_mem' c f a := ⟨(Analytic.const c.2.1).mul a.1, fun z m => (nnnorm_mul c.1 (f z)).trans_le (mul_le_of_le_one_of_le c.2.2 (a.2 z m))⟩

theorem mem_sec {w} : f ∈ s.sec Y w ↔ s.Analytic Y f ∧ ∀ z ∈ Y, ‖f z‖₊ ≤ w z := .rfl

theorem exists_comp_mem (s : Stage) (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : ∃ t : Stage, ∀ f ∈ s.polys n, (fun z : Pt n => f (a • z.translate b)) ∈ t.polys n := by
  obtain ⟨N, h⟩ := (eventually_all.2 fun p : (_ × _) × _ × _ => eventually_le_pow (‖b p.1.1 p.1.2‖ * (‖a p.2.1 p.2.2‖ * ℓ ^ s.2))).exists
  refine ⟨(s.1, N), fun f m => comp_mem _ m (fun _ m => const_mem_polys m) fun i j c l => ?_⟩
  convert Subalgebra.prod_mem _ (t := .univ) fun u _ => Subalgebra.prod_mem _ (t := .univ) fun v _ =>
    entry_mem_polys (s := (s.1, N)) u v (a := b v j * (a i u * c)) (by grw [norm_mul, norm_mul, l]; exact h ((v, j), i, u))
  simp [Shtuka.entry_smul, Shtuka.site_apply, Shtuka.entry_translate, Finset.prod_fn]; rfl

theorem exists_comp (s : Stage) (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : ∃ t : Stage, ∀ Y f, s.Analytic Y f →
    t.Analytic {z | a • z.translate b ∈ Y} fun z => f (a • z.translate b) := (s.exists_comp_mem a b).imp fun _ k _ _ h => h.comp k fun _ => id

theorem exists_denominator {ι : Type} [Finite ι] {g : ι → Pt n → Cl} (h : ∀ i, s.Analytic Y (g i)) {ε : ℝ≥0} (p : 0 < ε) :
    ∃ d ∈ s.polys n, (∀ z ∈ Y, 1 ≤ ‖d z‖₊) ∧ ∀ i, ∃ f ∈ s.polys n, ∀ z ∈ Y, ‖g i z - f z / d z‖₊ ≤ ε := by
  classical
  have := Fintype.ofFinite ι
  choose f a d b k l using (h · ε p)
  refine ⟨∏ i, d i, prod_mem fun i _ => b i, fun z m => by simpa using Finset.one_le_prod fun i _ => k i z m, fun i =>
    ⟨f i * ∏ j ∈ .erase .univ i, d j, mul_mem (a i) (prod_mem fun i _ => b i), fun z m => ?_⟩⟩
  rw [← Finset.mul_prod_erase _ d (Finset.mem_univ i), Pi.mul_apply, Pi.mul_apply, mul_div_mul_right]
  exacts [l i z m, by simp [Finset.prod_eq_zero_iff, ne_of_le one_pos (k _ z m)]]

end Stage

theorem Analytic.eventually (h : Analytic Y f) : ∀ᶠ s : Stage in atTop, s.Analytic Y f := let ⟨s, a⟩ := h; (eventually_ge_atTop s).mono fun _ => a.mono

variable (Y) in
def analytic : Subalgebra Cl (Pt n → Cl) where
  carrier := {f | Analytic Y f}
  mul_mem' := fun ⟨s, a⟩ ⟨t, b⟩ => ⟨s ⊔ t, (a.mono le_sup_left).mul (b.mono le_sup_right)⟩
  add_mem' := fun ⟨s, a⟩ ⟨t, b⟩ => ⟨s ⊔ t, (a.mono le_sup_left).add (b.mono le_sup_right)⟩
  algebraMap_mem' c := let ⟨𝕜, h⟩ := (Coef.eventually_mem c).exists; ⟨(𝕜, 0), .const h⟩

theorem analytic_entry (i j a) : Analytic Y fun z => z.entry i j a :=
  let ⟨k, h⟩ := (eventually_le_pow ‖a‖).exists; ⟨(⊥, k), .of_polys (Stage.entry_mem_polys i j h)⟩

end SteinbergForms.Leaf
