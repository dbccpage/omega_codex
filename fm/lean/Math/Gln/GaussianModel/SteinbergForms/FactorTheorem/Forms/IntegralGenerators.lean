import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.NoetherReesTheorem
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Basic

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half SteinbergRankThree.Lam Set
open SteinbergRankThree (ℓ)
open scoped NNReal

noncomputable section

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {𝕜 : Coef}

open Rees in
variable (P) in
theorem exists_model (R : ℕ) : ∃ T ⊆ generators P, T.Finite ∧
    ∀ 𝕜 : Coef, IsModel (region P R) (Algebra.adjoin 𝕜.int ((fun (g : P → Cl) z => (ℓ : Cl) ^ R * g z) '' T)) := by
  obtain ⟨N, sub, fin, net⟩ := exists_net P (2 * R + 1)
  let t := (fun (g : P → Cl) z => (ℓ : Cl) ^ R * g z) '' (range (fun i z => coord z i) ∪ (fun a z => (a (coord z))⁻¹) '' N)
  refine ⟨_, union_subset_union_right _ (image_mono sub), (finite_range _).union (fin.image _), fun 𝕜 => ?_⟩
  have bd : t ⊆ Sec 𝕜 univ (fun z : P => height z / ℓ ^ R) := by
    rintro _ ⟨g, m, rfl⟩
    have m : g ∈ generators P := union_subset_union_right _ (image_mono sub) m
    exact ⟨((isFn_natCast ℓ).pow R).mul (isFn_of_mem m), fun z _ => by
      rw [nnnorm_mul, nnnorm_pow, nnnorm_ell, inv_pow, inv_mul_eq_div]; dsimp only; gcongr; exact le_height m z⟩
  change IsModel _ (Algebra.adjoin 𝕜.int t)
  have fg : (Algebra.adjoin 𝕜.int t).FG := Subalgebra.fg_def.2 ⟨t, ((finite_range _).union (fin.image _)).image _, rfl⟩
  have le : Algebra.adjoin 𝕜.int t ≤ Integral 𝕜 (region P R) := Algebra.adjoin_le fun _ m =>
    Sec_mono (subset_univ _) (fun z m => div_le_one_of_le₀ (mem_region_iff_height.1 m) zero_le) (bd m)
  set A := Algebra.adjoin 𝕜.int t
  let X (i : Var P) : A := ⟨_, Algebra.subset_adjoin ⟨_, .inl ⟨i, rfl⟩, rfl⟩⟩
  let W {v} (m : v ∈ N) : A := ⟨fun z => ℓ ^ R * (v (coord z))⁻¹, Algebra.subset_adjoin ⟨_, .inr ⟨v, m, rfl⟩, rfl⟩⟩
  let ev (z : P) : A →ₐ[𝕜.int] Cl := (Pi.evalAlgHom _ _ z).comp A.val
  have p := pow_ne_zero R ell_ne
  have inv {v} (m : v ∈ N) (φ : A →ₐ[𝕜.int] Cl) (x : Var P → Cl) (h : ∀ i, φ (X i) = ℓ ^ R * x i) : φ (W m) * v x = ℓ ^ R := by
    obtain ⟨a, o, e : ∀ x, _ = affine a x⟩ := Leaf.isWall v (sub m)
    obtain ⟨L, l⟩ := exists_affine (𝕜 := 𝕜) X R o.le
    have k : W m * L = ℓ ^ R * ℓ ^ R := Subtype.ext <| funext fun z => show ℓ ^ R * (v (coord z))⁻¹ * ev z L = ℓ ^ R * ℓ ^ R by
      rw [l _ (coord z) fun _ => rfl, ← e]; field_simp [wall_ne_zero (sub m) z]
    have k := congrArg φ k
    simp only [map_mul, map_pow, map_natCast, l φ x h, ← e] at k
    exact mul_left_cancel₀ p (by linear_combination k)
  have key {w} (m : w ∈ walls (P := P)) : ∃ W u : A, ∀ (φ : A →ₐ[𝕜.int] Cl) (x : Var P → Cl), (∀ i, φ (X i) = ℓ ^ R * x i) →
      φ W * w x = ℓ ^ R * (1 - ℓ * φ u) := by
    obtain ⟨v, m, b, o, e⟩ := net w m
    obtain ⟨L, l⟩ := exists_affine (𝕜 := 𝕜) X R o
    exact ⟨W m, W m * L, fun φ x h => by rw [map_mul, l φ x h, e]; linear_combination inv m φ x h⟩
  refine ⟨fg, le, fun {f} h => ?_, fun φ b => ?_⟩
  · induction h using IsFn.induction with
    | const c m =>
      obtain ⟨n, l⟩ := pow_unbounded_of_one_lt ‖c‖₊ one_lt_ell
      refine ⟨1, one_mem _, by simp, n, ?_⟩; rw [mul_one]
      exact A.algebraMap_mem ⟨ℓ ^ n * c, mul_mem (pow_mem (natCast_mem ..) _) m, by simpa using inv_mul_le_one_of_le₀ l.le zero_le⟩
    | coord i => exact ⟨1, one_mem _, by simp, R, by rw [mul_one]; exact (X i).2⟩
    | wall w m =>
      obtain ⟨W, u, e⟩ := key m
      refine ⟨_, (1 - ℓ * u).2, fun z m => nnnorm_one_sub ((le u.2).2 z m), R, ?_⟩
      convert W.2; ext z
      exact (mul_inv_eq_iff_eq_mul₀ (wall_ne_zero m z)).2 (e (ev z) (coord z) fun _ => rfl).symm
    | add f g _ _ a b =>
      obtain ⟨⟨u, a, c, m, e⟩, v, b, d, n, k⟩ := And.intro a b
      refine ⟨u * v, mul_mem a b, fun z m => by simp [c z m, d z m], m + n, ?_⟩
      convert add_mem (mul_mem e (mul_mem b (pow_mem (natCast_mem A ℓ) n))) (mul_mem k (mul_mem a (pow_mem (natCast_mem A ℓ) m))) using 1
      change _ * (f + g) = _; ring
    | mul f g _ _ a b =>
      obtain ⟨⟨u, a, c, m, e⟩, v, b, d, n, k⟩ := And.intro a b
      refine ⟨u * v, mul_mem a b, fun z m => by simp [c z m, d z m], m + n, ?_⟩
      convert mul_mem e k using 1
      change _ * (f * g) = _; ring
  obtain ⟨x, h⟩ : ∃ x : Var P → Cl, ∀ i, φ (X i) = ℓ ^ R * x i := ⟨_, fun i => (mul_inv_cancel_left₀ p _).symm⟩
  have big {w} (m : w ∈ walls (P := P)) : ‖(ℓ : Cl) ^ R‖₊ ≤ ‖w x‖₊ := by
    obtain ⟨W, u, e⟩ := key m
    have e := congrArg nnnorm (e φ x h)
    rw [nnnorm_mul, nnnorm_mul, nnnorm_one_sub (b u), mul_one] at e
    exact e ▸ mul_le_of_le_one_left' (b W)
  obtain ⟨z, rfl⟩ := (exists_coord x).2 fun w m => nnnorm_pos.1 ((nnnorm_pos.2 p).trans_le (big m))
  refine ⟨z, ⟨fun i => ?_, fun w m => by simpa using inv_anti₀ (nnnorm_pos.2 p) (big m)⟩, AlgHom.congr_fun (φ₂ := ev z) (AlgHom.adjoin_ext ?_)⟩
  · simpa [h, inv_mul_le_one₀ (pow_pos ell_pos R)] using b (X i)
  rintro _ ⟨_, ⟨i, rfl⟩ | ⟨v, m, rfl⟩, rfl⟩
  exacts [h i, (eq_mul_inv_iff_mul_eq₀ (wall_ne_zero (sub m) z)).2 (inv m φ _ h)]

theorem exists_denom {Y : Set P} {A : Subalgebra 𝕜.int (P → Cl)} (M : IsModel Y A) (t : Finset (P → Cl)) (h : ∀ f ∈ t, IsFn 𝕜 f) :
    ∃ c : ℕ, ∃ u ∈ A, ∀ f ∈ t, (1 - ℓ * u) * ℓ ^ c * f ∈ A := by
  have o {u} (a : u ∈ A) (c : ℕ) : (1 - ℓ * u) * ℓ ^ c ∈ A := mul_mem (sub_mem (one_mem _) (mul_mem (natCast_mem ..) a)) (pow_mem (natCast_mem ..) _)
  induction t using Finset.cons_induction with
  | empty => exact ⟨0, 0, zero_mem _, by simp⟩
  | cons f t _ ih =>
    obtain ⟨c, u, a, k⟩ := ih fun f m => h f (by simp [m])
    obtain ⟨v, b, z, e⟩ := M.exists_mul_mem (h f (by simp))
    obtain ⟨w, n, m⟩ := M.zeros (.span {⟨v, b⟩}) 1 fun y m k => (z y m (k _ (Ideal.mem_span_singleton_self _))).elim
    obtain ⟨d, m⟩ := Ideal.mem_span_singleton.1 m
    replace m : (1 - ℓ * w.1) * (ℓ * 1) ^ n = v * d.1 := congrArg Subtype.val m
    refine ⟨c + n, u + w - ℓ * u * w, sub_mem (add_mem a w.2) (mul_mem (mul_mem (natCast_mem ..) a) w.2), fun g i => ?_⟩
    obtain rfl | i := Finset.mem_cons.1 i
    · convert mul_mem (mul_mem (o a c) d.2) e using 1; linear_combination (1 - ℓ * u) * ℓ ^ c * g * m
    · convert mul_mem (o w.2 n) (k g i) using 1; ring

theorem smul_mem_sec {Y : Set P} {ρ τ : P → ℝ≥0} {f} {a : Cl} (m : a ∈ 𝕜) (h : f ∈ Sec 𝕜 Y ρ) (l : ∀ z ∈ Y, ‖a‖₊ * ρ z ≤ τ z) :
    a • f ∈ Sec 𝕜 Y τ :=
  ⟨(isFn_const m).mul h.1, fun z r => (nnnorm_mul a _).trans_le ((mul_le_mul_right (h.2 z r) _).trans (l z r))⟩

theorem exists_scale {Y : Set P} {ρ : P → ℝ≥0} {B f} (p : 0 < B) (h : f ∈ Sec 𝕜 Y fun z => B * ρ z) :
    ∃ a ∈ 𝕜, B ≤ ‖a‖₊ ∧ ‖a‖₊ ≤ ℓ * B ∧ ∃ g ∈ Sec 𝕜 Y ρ, f = a • g := by
  obtain ⟨c, m, z, a, b⟩ := exists_norm_near (mul_pos ell_pos p)
  have l : B ≤ ‖c‖₊ := le_of_mul_le_mul_left (b.trans_eq (mul_comm ..)) ell_pos
  refine ⟨c, m _, l, a, _, smul_mem_sec (inv_mem (m _)) h fun z _ => ?_, (smul_inv_smul₀ z f).symm⟩
  rw [← mul_assoc, nnnorm_inv]; exact mul_le_of_le_one_left' (inv_mul_le_one_of_le₀ l zero_le)

def monomial (T : Finset (P → Cl)) (R : ℕ) (e : (P → Cl) → ℕ) (z : P) : Cl := ∏ g ∈ T, (ℓ ^ R * g z) ^ e g

variable (P) in
theorem exists_monomials (R : ℕ) : ∃ T : Finset (P → Cl), ↑T ⊆ generators P ∧ ∀ 𝕜 : Coef, ∃ C : ℝ≥0, ∀ N : Submodule 𝕜.int (P → Cl),
    (∀ e, monomial T R e ∈ N) → (∃ ε > 0, Sec 𝕜 (region P R) (fun _ => ε) ≤ N) →
      ∀ B > 0, ∀ f ∈ Sec 𝕜 (region P R) fun _ => B, ∃ a ∈ 𝕜, ‖a‖₊ ≤ C * B ∧ ∃ g ∈ N, f = a • g := by
  classical
  obtain ⟨T, sub, fin, M⟩ := exists_model P R
  lift T to Finset (P → Cl) using fin
  refine ⟨T, sub, fun 𝕜 => ?_⟩
  replace M := M 𝕜
  obtain ⟨t, gen⟩ := M.noetherian_one (J := Empty) (s := fun _ => ∅) (by simp) (α := Sec 𝕜 (region P R) 1) (κ := Unit) 0 (fun a _ => a.1)
    fun a _ => by simp
  obtain ⟨c, u, a, k⟩ := exists_denom M (t.image (·.1)) (Finset.forall_mem_image.2 fun f _ => f.2.1)
  refine ⟨ℓ * ℓ ^ c, fun N mon ⟨ε, p, small⟩ B pB f h => ?_⟩
  have le : (Algebra.adjoin 𝕜.int ((fun (g : P → Cl) z => (ℓ : Cl) ^ R * g z) '' T)).toSubmodule ≤ N := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro f m
    suffices ∃ e, monomial T R e = f from this.elim fun e h => h ▸ mon e
    induction m using Submonoid.closure_induction with
    | mem _ m =>
      obtain ⟨g, m : g ∈ T, rfl⟩ := m
      exact ⟨fun f => if f = g then 1 else 0, by ext; simp [monomial, m]⟩
    | one => exact ⟨0, by ext; simp [monomial]⟩
    | mul _ _ _ _ a b =>
      obtain ⟨⟨d, rfl⟩, e, rfl⟩ := And.intro a b
      exact ⟨d + e, by ext; simp [monomial, pow_add, Finset.prod_mul_distrib]⟩
  generalize Algebra.adjoin 𝕜.int (_ : Set (P → Cl)) = A at *
  obtain ⟨d, m, -, l, f, hf, rfl⟩ := exists_scale (ρ := 1) pB (by simpa using h)
  obtain ⟨v, b, e⟩ : ∃ v ∈ A, (1 - ℓ * v) * (ℓ ^ c * f) ∈ A := by
    obtain ⟨w, b, r, s, x, e, o⟩ := gen ⟨f, hf⟩
    refine ⟨u + w - ℓ * u * w, sub_mem (add_mem a b) (mul_mem (mul_mem (natCast_mem ..) a) b), ?_⟩
    have : (1 - ℓ * u) * ℓ ^ c * ((1 - ℓ * w) * f) ∈ A := by
      rw [e (), Finset.mul_sum]
      refine sum_mem fun g i => ?_
      obtain ⟨n, -, o⟩ := o g i
      rw [mul_left_comm]; exact mul_mem (by simpa [Rees.ideal] using o) (k _ (Finset.mem_image_of_mem _ (s i)))
    convert this using 1; ring
  refine ⟨d / ℓ ^ c, div_mem m (pow_mem (natCast_mem ..) _), by simp; grw [l, mul_right_comm], ℓ ^ c * f, ?_, by ext; simp [field, ell_ne_zero]⟩
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ one_lt_ell)
  rw [show ℓ ^ c * f = (∑ i ∈ Finset.range n, (ℓ * v) ^ i) * ((1 - ℓ * v) * (ℓ ^ c * f)) + ℓ ^ n * (v ^ n * ℓ ^ c * f) by
    rw [← mul_assoc _ (1 - _), geom_sum_mul_neg]; ring]
  refine add_mem (le (A.mul_mem (sum_mem fun _ _ => pow_mem (mul_mem (natCast_mem ..) b) _) e)) (small ?_)
  exact smul_mem_sec (a := ℓ ^ n) (pow_mem (natCast_mem ..) _)
    (Integral.mul_mem_Sec (M.le (mul_mem (pow_mem b _) (pow_mem (natCast_mem ..) _))) hf) fun _ _ => by simpa using l.le

variable (𝕜) in
def smallFunctionalSubmodule {V : Type*} [AddCommGroup V] [Module Cl V] (φ : V →ₗ[Cl] Cl) (δ : ℝ≥0) : Submodule 𝕜.int V where
  carrier := {f | ‖φ f‖₊ ≤ δ}
  zero_mem' := by simp
  add_mem' a b := by simpa using nnnorm_add_le_of_le a b
  smul_mem' c f m := by
    change ‖φ (c.1 • f)‖₊ ≤ δ
    rw [map_smul, nnnorm_smul]; exact mul_le_of_le_one_of_le c.2.2 m

variable (P) in
theorem exists_le_of_monomials (R : ℕ) : ∃ T : Finset (P → Cl), ↑T ⊆ generators P ∧ ∀ 𝕜 : Coef, ∃ C : ℝ≥0, ∀ φ : (P → Cl) →ₗ[Cl] Cl,
    (∃ B, ∀ f ∈ Sec 𝕜 (region P R) 1, ‖φ f‖₊ ≤ B) → ∀ δ > 0, (∀ e, ‖φ (monomial T R e)‖₊ ≤ δ) →
      ∀ B > 0, ∀ f ∈ Sec 𝕜 (region P R) fun _ => B, ‖φ f‖₊ ≤ C * B * δ := by
  obtain ⟨T, sub, h⟩ := exists_monomials P R
  refine ⟨T, sub, fun 𝕜 => (h 𝕜).imp fun C h φ ⟨A, b⟩ δ p k B pB f m => ?_⟩
  obtain ⟨ε, pε, l⟩ := exists_pos_mul_lt p (A * ℓ)
  obtain ⟨a, -, l, g, m : ‖φ g‖₊ ≤ δ, rfl⟩ := h (smallFunctionalSubmodule 𝕜 φ δ)
    k ⟨ε, pε, fun f m => (linear_le φ pε b (by simpa using m)).trans l.le⟩ B pB f m
  rw [map_smul, nnnorm_smul]; gcongr

theorem exists_pivots {V α : Type*} [AddCommGroup V] [Module Cl V] (M : Submodule 𝕜.int V) (A : Finset α) (ψ : α → V →ₗ[Cl] Cl) {δ : Cl}
    (k : δ ∈ 𝕜) (h : ∀ a ∈ A, ∃ B, ∀ f ∈ M, ψ a f ∈ 𝕜 ∧ ‖ψ a f‖₊ ≤ B) {N : Set V} (l : ∀ f ∈ M, (∀ a ∈ A, ‖ψ a f‖₊ ≤ ‖δ‖₊) → f ∈ N) :
    ∃ b : α → V, (∀ a, δ • b a ∈ N) ∧ ∀ f ∈ M, f - ∑ a ∈ A, ψ a f • b a ∈ N := by
  classical
  let S (a : α) := smallFunctionalSubmodule 𝕜 (ψ a) ‖δ‖₊
  suffices ∃ b : α → V, (∀ a, δ • b a ∈ M ⊓ A.inf S) ∧ ∀ f ∈ M, f - ∑ a ∈ A, ψ a f • b a ∈ M ⊓ A.inf S by
    have l {f} (m : f ∈ M ⊓ A.inf S) := l f m.1 (Submodule.mem_finsetInf.1 m.2)
    exact this.imp fun b h => ⟨fun a => l (h.1 a), fun f m => l (h.2 f m)⟩
  clear l
  induction A using Finset.induction generalizing M with
  | empty => exact ⟨0, by simp⟩
  | insert a A n ih =>
    obtain ⟨B, bd⟩ := h a (by simp)
    obtain ⟨g, x, y⟩ : ∃ g, δ • g ∈ M ⊓ S a ∧ ∀ f ∈ M, f - ψ a f • g ∈ M ⊓ S a := by
      obtain ⟨r, m, l⟩ := exists_norm_ge (B + 1)
      have z : r ≠ 0 := by rintro rfl; simp at l
      let χ : M →ₗ[𝕜.int] 𝕜.int :=
        { toFun f := ⟨ψ a f / r, div_mem (bd _ f.2).1 (m _), by
            rw [nnnorm_div]; exact div_le_one_of_le₀ ((bd _ f.2).2.trans (le_self_add.trans l)) zero_le⟩
          map_add' _ _ := by ext; simp [add_div]
          map_smul' c f := Subtype.ext (show ψ a (c.1 • f.1) / r = c.1 * _ by simp [mul_div_assoc]) }
      obtain ⟨g, e⟩ := Submodule.IsPrincipal.generator_mem (LinearMap.range χ)
      have top (f) (m : f ∈ M) : ‖ψ a f‖₊ ≤ ‖ψ a g‖₊ := by
        have := Coef.dvd_iff.1 (e ▸ (Submodule.IsPrincipal.mem_iff_generator_dvd (LinearMap.range χ)).1 ⟨⟨f, m⟩, rfl⟩)
        simpa [χ, div_le_div_iff_of_pos_right (nnnorm_pos.2 z)] using this
      obtain l | l := le_or_gt ‖ψ a g‖₊ ‖δ‖₊
      · exact ⟨0, by simp, fun f m => by rw [smul_zero, sub_zero]; exact ⟨m, (top f m).trans l⟩⟩
      have z := nnnorm_pos.1 l.bot_lt
      have i {c} (k : c ∈ 𝕜) (l : ‖c‖₊ ≤ ‖ψ a g‖₊) : c • (ψ a g)⁻¹ • g.1 ∈ M := by
        rw [smul_smul]
        exact M.smul_mem ⟨_, mul_mem k (inv_mem (bd _ g.2).1), by simpa using mul_inv_le_one_of_le₀ l zero_le⟩ g.2
      exact ⟨_, ⟨i k l.le, show ‖_‖₊ ≤ _ by simp [z]⟩, fun f m => ⟨sub_mem m (i (bd f m).1 (top f m)), show ‖_‖₊ ≤ _ by simp [z]⟩⟩
    obtain ⟨b, u, v⟩ := ih (M ⊓ S a) fun c m => (h c (by simp [m])).imp fun _ h f m => h f m.1
    rw [Finset.inf_insert, ← inf_assoc]
    refine ⟨Function.update b a (g - ∑ c ∈ A, ψ c g • b c), (Function.forall_update_iff b fun _ f => δ • f ∈ _).2 ⟨?_, fun c _ => u c⟩, fun f m => ?_⟩
    · simpa only [map_smul, smul_sub, Finset.smul_sum, smul_assoc] using v _ x
    · rw [Finset.sum_insert n, Function.update_self,
        Finset.sum_congr rfl fun c i => congrArg (ψ c f • ·) (Function.update_of_ne (ne_of_mem_of_not_mem i n) (g - ∑ c ∈ A, ψ c g • b c) b)]
      convert v _ (y f m) using 1
      simp only [map_sub, map_smul, sub_smul, smul_sub, Finset.smul_sum, smul_assoc, Finset.sum_sub_distrib]; abel

end

end SteinbergForms.Factor.Forms
