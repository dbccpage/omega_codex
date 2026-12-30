import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.LatticesInPieces
import Gln.GaussianModel.RankTwo.Leaf.Defs

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter RankTwoForms.Integers.Orbits Finset
open scoped Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {v M r σ c d ε η : ℝ} {g : G} {A A' : F.Pt → F.K.Sub Unit} {B : Bounds}

variable (F) in
structure Usually (p : F.Pt → Prop) : Prop where
  fixed (g : G) (k : ℕ) : p (F.fixed g k)
  orbits (g : G) {𝔸 : Type} {a : 𝔸 → F.I → Qbar} : (∀ x, a x ∈ F.integralSequences) → (Pairwise fun x y => F.Apart (a x) (a y)) → ∀ᶠ x in cofinite, p (F.dir g (a x))

theorem Usually.mono {p q : F.Pt → Prop} (h : F.Usually p) (l : ∀ z, p z → q z) : F.Usually q :=
  ⟨fun g k => l _ (h.fixed g k), fun g _ _ a b => (h.orbits g a b).mono fun _ => l _⟩

namespace Polys
variable [Countable F.I] {P : F.Polys} {T : F.K.Sub (Unit ⊕ Unit)} {C C' : F.K.Sub Unit}

variable (P) in
def Sharp (A : F.Pt → F.K.Sub Unit) (σ d : ℝ) : Prop := ∀ M ≥ (0 : ℝ), ∀ η > (0 : ℝ), ∃ ε > 0, ∃ A' : F.Pt → F.K.Sub Unit, (∀ z, On P.low.sitesᶜ (A' z)) ∧
  F.Usually (fun z => exc (A' z) (A z) ≤ η) ∧ ∀ᶠ g in Leaf.long, ∀ V ∈ Set.Icc 0 M, P.RankLe A' g V M (σ * V + d + η) ε

theorem System.cut (h : P.System A B) (o : On P.low.sitesᶜ C) (o' : On P.low.sitesᶜ C') : P.System (fun z => C ⊓ (A z ⊔ C')) B.piece := by
  convert h.relImage (T := C.comap .snd ⊓ C'.comap (.snd - .fst)) (Class.inf _ (Class.comap _ o) (Class.comap _ o')) using 2
  ext y
  rw [Lin.Sub.mem_inf, Lin.Sub.mem_sup, Lin.Sub.mem_relImage]
  simp [Lin.Sub.Rel, ← eq_sub_iff_add_eq']; tauto

theorem Sharp.mono (h : P.Sharp A σ d) (l : d ≤ c) : P.Sharp A σ c := fun M z η p =>
  have ⟨ε, q, A', o, u, k⟩ := h M z η p
  ⟨ε, q, A', o, u, k.mono fun _ k V m => (k V m).mono le_rfl le_rfl (by linarith) le_rfl⟩

theorem Sharp.preimage (h : P.Sharp A σ d) {φ : F.K.Map Unit Unit} (oφ : On P.low.sitesᶜ φ.graph) (l : ∀ z, A z ≤ φ.range) (pos : 0 ≤ σ + (rk φ.range - 1)) :
    P.Sharp (fun z => φ.preimage (A z)) (σ + (rk φ.range - 1)) d := fun M z η p => by
  obtain ⟨γ, q, small⟩ := exists_pos_mul_lt p (M + 2)
  obtain ⟨ε, e, A', o, u, k⟩ := h (M + M) (by positivity) γ q
  refine ⟨ε, e, fun z => φ.preimage (A' z), fun z => Class.relPreimage _ oφ (o z), u.mono fun _ h => (φ.excess_preimage_le₄ ..).trans (by nlinarith),
    k.mono fun g k V m => ?_⟩
  refine (P.spread_fixed.rankLe (σ := σ) (c := d + γ) (d := rk φ.range - 1 + γ) (θ := 0) (M := M) o (Class.relSymm _ oφ) m.1 e q (by linarith)
    (fun u n => (k u ⟨n.1, by linarith [n.2, m.2]⟩).mono le_rfl (by linarith [m.2]) (add_assoc ..).le le_rfl) fun _ x => .of_forall fun j => ?_).mono
      (fun _ => (Lin.Sub.relImage_relSymm ..).le) le_rfl (by nlinarith [m.2]) le_rfl
  rw [Lin.Sub.relImage_relSymm, ← Lin.Map.preimage, Lin.Map.rk_preimage, excess_swap₂, Nat.card_unique, Nat.cast_one]
  linarith [(excess_mono₃ le_rfl (l _)).trans (u.fixed (g * slide 0) j)]

theorem Sharp.rank_le (h : P.Sharp A σ d) (s : P.System A B) (l : σ < r) : ∀ᶠ g in Leaf.long, rank A g < r := by
  obtain ⟨γ, p, small⟩ := exists_pos_mul_lt (sub_pos.2 l) 3
  obtain ⟨n, k⟩ := exists_lt_nsmul p (d + γ)
  obtain ⟨ε, e, A', o, u, h⟩ := h n n.cast_nonneg γ p
  filter_upwards [h] with g h
  obtain ⟨δ, h, q⟩ := (Eventually.and (h n ⟨n.cast_nonneg, le_rfl⟩) (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨S, j, vol, near⟩ := Angle.exists_jordan (0 : Adele) q.1
  obtain ⟨t, m, w, z, e⟩ := exists_mass (frequently_cofinite_iff_infinite.1 ((s.tendsto_rk g 0).eventually_le_const (lt_add_of_pos_right _ p)).frequently) n.cast_nonneg e vol
  have f x := fine_arc (P.spread_fixed.int x) 0 j near z
  specialize h (Fin n) t _ (fun x _ => f x) e.le
  have := (P.high.rk_sections_le (κ := Fin n) (A := fun x => A' (F.fixed (g * slide 0) x)) (fun x _ => F.isMonic_modulus (P.spread_fixed.int x) (f x).density z.1)
    ((P.spread_fixed.coprime 0 j z.1).set_pairwise _) e (by simp) fun _ => P.sites_high ▸ o _).trans
      (sum_le_sum fun x k => mul_le_mul_of_nonneg_left ((rk_le_rk_add_excess ..).trans (add_le_add (m k) (u.fixed ..))) (mul_nonneg z.1 vol.le))
  rw [← sum_mul, e] at this
  rw [excess_eq_rank_sub_rank_inf₂, P.high.rk_polys n.cast_nonneg (by simp)] at h
  rw [nsmul_eq_mul] at k
  simp only [cell, fixed] at h this
  by_contra! bad
  nlinarith [mul_le_mul_of_nonneg_left (show σ + 3 * γ ≤ rank A g by linarith) n.cast_nonneg]

theorem RankLe.rankLe_of_excess_le (h : P.RankLe A' g v M r ε) (o : ∀ z, On P.low.sitesᶜ (A z)) (o' : ∀ z, On P.low.sitesᶜ (A' z)) (p : 0 ≤ η) (l : ∀ z, exc (A' z) (A z) ≤ η) :
    P.RankLe A g v M (r + M * η) ε := Eventually.mono h fun δ h κ _ α s x f m => by
  have k (a) (n : a ∈ s) : exc (P.cell A' κ g (x a)) (P.cell A κ g (x a)) ≤ (x a).order * (x a).length * η := by
    have q := F.isMonic_modulus (f a n).int (f a n).density (f a n).order.1
    unfold cell
    generalize F.dir _ _ = z, F.modulus _ _ _ = m, (x a).order * (x a).length = t at q
    have e (Y) : P.high.cond κ m Y = (P.high.rem κ m).preimage (P.high.polys κ t ⊓ Y.pow κ) := by ext; simp [Acts.cond, P.high.rem_mem_polys q]
    have r {Y : F.K.Sub Unit} (y : On P.low.sitesᶜ Y) := rk_inf_pow (X := P.high.polys κ t) (Q := Y) ⟨_, P.high.on_polys, P.sites_high ▸ y⟩
    rw [e, e]; grw [Lin.Map.excess_preimage_le₄]
    rw [excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_left, show (A' z).pow κ ⊓ (A z).pow κ = (A' z ⊓ A z).pow κ by ext; simp [forall_and], r (o' z), r (Class.inf _ (o' z) (o z)),
      ← mul_sub, ← excess_eq_rank_sub_rank_inf₂, P.high.rk_polys_eq_min q.nonneg]
    exact mul_le_mul (min_le_left ..) (l z) (exc_nonneg ..) q.nonneg
  grw [excess_triangle₄ _ (s.inf fun a => P.cell A' κ g (x a)), h κ s x f m, ← m, sum_mul, ← sum_le_sum k]
  refine add_le_add le_rfl ?_
  clear f m k
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [inf_cons, inf_cons, sum_cons]; grw [excess_inf_inf, ih]

end Polys
end RankTwoForms.Points.Far
