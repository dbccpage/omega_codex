import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.AlgebraicLimits
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.GaloisKummerActions

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Filter Set SteinbergForms.Leaf Mass
open SteinbergForms.Local (ring)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {S T α R : Type} [CommRing R] [Algebra R Cl] {n k : ℕ} {Y : Set S} {u : α → S → Cl} {P : Set (Pt n)} {U : Set T} {A : Subalgebra R (T → Cl)}
  {φ : T → Pt n} {r : ℝ} {𝕜 : Coef} {f : Pt n → Cl}

theorem eventually_polys (h : f ∈ ring (zeta k)) : ∀ᶠ 𝕜 in atTop, f ∈ Stage.polys n (𝕜, k) := by
  induction h using Algebra.adjoin_induction with
  | mem f m => obtain ⟨p, rfl⟩ := m; exact .of_forall fun _ => Stage.entry_mem_polys _ _ (by simp)
  | algebraMap c => exact (Coef.eventually_mem c).mono fun 𝕜 m => (Stage.polys n (𝕜, k)).algebraMap_mem ⟨c, m⟩
  | add _ _ _ _ a b => filter_upwards [a, b] with _ using add_mem
  | mul _ _ _ _ a b => filter_upwards [a, b] with _ using mul_mem

theorem ring_le_ofLevel (P : Set (Pt n)) : ring (zeta k) ≤ ofLevel k P := fun _ h => (eventually_polys h).mono fun _ => .of_polys

theorem mem_ofLevel : f ∈ ofLevel k P ↔ ∃ 𝕜, Stage.Analytic (𝕜, k) P f :=
  ⟨Eventually.exists, fun ⟨𝕜, h⟩ => (eventually_ge_atTop 𝕜).mono fun _ l => h.mono ⟨l, le_rfl⟩⟩

theorem Mass.apply_mem {x : T → Roots Cl} (l : r < 1) (b : ∀ t ∈ U, ‖x t‖ ≤ r) (h : (fun t => x t ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) ∈ closed U A) {a} (o : ‖a‖ ≤ (ℓ : ℝ) ^ k) :
    (x · a) ∈ closed U A := closed.of_near fun ε p => by
  have q := Local.p_pos
  obtain ⟨δ, δ₀, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((Local.tendsto_value Cl 1).eventually_le_const p)
  obtain ⟨j, s⟩ := (Local.eventually_smul_le Cl l δ₀).exists
  have dense (c : ℤ_[ℓ]) : ∃ N : ℕ, ‖(N : ℚ_[ℓ]) - c‖ ≤ (ℓ : ℝ)⁻¹ ^ (k + j) := by
    obtain ⟨N, d⟩ := PadicInt.denseRange_natCast.exists_dist_lt c (pow_pos Local.inv_p_pos (k + j))
    rw [dist_eq_norm', PadicInt.norm_def] at d
    exact ⟨N, mod_cast d.le⟩
  obtain ⟨N, d⟩ : ∃ N : ℕ, ‖(N : ℚ_[ℓ]) - ℓ ^ k * a‖ ≤ (ℓ : ℝ)⁻¹ ^ (k + j) := dense ⟨ℓ ^ k * a, by grw [norm_mul, o]; simp⟩
  refine ⟨_, pow_mem h N, fun t m => ?_⟩
  rw [Pi.pow_apply, ← Roots.apply_nat_mul, show N * (ℓ : ℚ_[ℓ])⁻¹ ^ k = (ℓ : ℚ_[ℓ])⁻¹ ^ k * (N - ℓ ^ k * a) + a by simp [mul_sub, mul_comm (N : ℚ_[ℓ])],
    Roots.apply_add, ← sub_one_mul, norm_mul, Roots.norm_apply, mul_one]
  have := H (mem_closedBall_zero_iff.2 (s _ (b t m)))
  rw [Roots.smul_apply] at this
  exact le_trans (Local.apply_le _ (by grw [norm_mul, d]; simp [pow_add])) this

theorem Mass.polys_mem (l : r < 1) (b : ∀ t ∈ U, ‖(φ t).entry‖ ≤ r) (c : ∀ c ∈ 𝕜, (fun _ => c) ∈ closed U A) (h : ∀ p, (fun t => zeta k p (φ t)) ∈ closed U A)
    (m : f ∈ Stage.polys n (𝕜, k)) : (fun t => f (φ t)) ∈ closed U A :=
  Stage.comp_mem φ m c fun i j _ => apply_mem l (fun t m => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (b t m))) (h (i, j))

theorem closed.inv_mem {c : ℝ} (p : 0 < c) (H : ∀ d ∈ A, (∀ t ∈ U, c ≤ ‖d t‖) → ∃ g ∈ closed U A, ∀ t ∈ U, ‖1 - d t * g t‖ ≤ 1 / 2) {f} (h : f ∈ closed U A)
    (l : ∀ t ∈ U, c ≤ ‖f t‖) : f⁻¹ ∈ closed U A := by
  obtain ⟨d, i, k⟩ := h.2 _ (half_pos p)
  have e (t) (m : t ∈ U) : ‖d t‖ = ‖f t‖ := Local.norm_eq_of_near (by linarith [k t m, l t m])
  obtain ⟨g, a, b⟩ := H d i fun t m => e t m ▸ l t m
  obtain ⟨M, -, o⟩ := h.1
  refine closed.inv h (closed.inv (closed.of_mem i fun t m => (e t m).trans_le (o t m)) a b) fun t m => ?_
  have z := e t m ▸ p.trans_le (l t m)
  rw [Pi.inv_apply, ← div_eq_mul_inv, one_sub_div (norm_pos_iff.1 z), norm_div, div_le_iff₀ z, e t m]
  linarith [k t m, l t m]

theorem Mass.analytic_mem (H : ∀ d ∈ A, (∀ t ∈ U, 1 ≤ ‖d t‖) → ∃ g ∈ closed U A, ∀ t ∈ U, ‖1 - d t * g t‖ ≤ 1 / 2) {s : Stage}
    (h : ∀ f ∈ s.polys n, (fun t => f (φ t)) ∈ closed U A) (m : MapsTo φ U P) (a : s.Analytic P f) : (fun t => f (φ t)) ∈ closed U A := closed.of_near fun ε p =>
  let ⟨g, i, d, j, l⟩ := a ⟨ε, p.le⟩ p
  ⟨_, mul_mem (h g i) (closed.inv_mem one_pos H (h d j) fun _ o => (l _ (m o)).1), fun _ o => (norm_sub_rev ..).trans_le (l _ (m o)).2⟩

theorem fibre_mem {f} (h : f ∈ ring (coords n u k)) (y) : (fun z => f (y, z)) ∈ ring (zeta k) :=
  ring_comp h (Sum.rec (mem_ring _) fun a => algebraMap_mem _ (u a y))

theorem zeta_pow {j} (l : j ≤ k) (p) (z : Pt n) : zeta k p z ^ ℓ ^ (k - j) = zeta j p z := by
  rw [zeta, ← Roots.apply_nat_mul, Nat.cast_pow, pow_sub₀ _ Local.p_ne l, mul_right_comm]; simp [zeta]

theorem coords_mono {j} (l : j ≤ k) : ring (coords n u j) ≤ ring (coords n u k) := Algebra.adjoin_le <| range_subset_iff.2 <| Sum.rec
  (fun p => (funext fun q => zeta_pow l p q.2 : coords n u k (.inl p) ^ _ = coords n u j (.inl p)) ▸ pow_mem (mem_ring _ _) _) fun a => mem_ring (coords n u k) (.inr a)

theorem coords_le {P : S → Set (Pt n)} (h : ∀ a, ∀ y ∈ Y, ‖u a y‖ ≤ 1) : ring (coords n u k) ≤ regular (total Y P) (coords n u k) :=
  ring_le_regular (Sum.rec (fun _ _ _ => (Roots.norm_apply ..).le) fun a _ m => h a _ m.1)

theorem Mass.adjoin_comp (φ : T → S) {G f} (h : f ∈ Algebra.adjoin R (A := S → Cl) G) (k : ∀ g ∈ G, (fun t => g (φ t)) ∈ A) : (fun t => f (φ t)) ∈ A := by
  induction h using Algebra.adjoin_induction with
  | mem g m => exact k g m
  | algebraMap r => exact algebraMap_mem A r
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

def Mass.union {l : Filter α} (B : α → Subalgebra R (T → Cl)) : Subalgebra R (T → Cl) where
  carrier := {f | ∀ᶠ k in l, f ∈ B k}
  algebraMap_mem' c := Eventually.of_forall fun k => algebraMap_mem (B k) c
  add_mem' a b := b.mp (a.mono fun _ => add_mem)
  mul_mem' a b := b.mp (a.mono fun _ => mul_mem)

theorem regular_fst {f} (h : f ∈ regular Y u) (P k) : (fun p => f p.1) ∈ regular (total Y P) (coords n u k) := by
  obtain ⟨s, b, h⟩ := Eventually.exists h
  refine regular.of_closed (s := (s.1, s.2.map .inr)) ⟨b.imp fun _ => .imp_right fun l _ m => l _ m.1, fun ε p => ?_⟩
  obtain ⟨g, i, l⟩ := h ε p
  exact ⟨_, adjoin_comp Prod.fst i (forall_mem_image.2 fun a m => Algebra.subset_adjoin ⟨.inr a, by simpa using m, rfl⟩), fun _ m => l _ m.1⟩

theorem eventually_regular {P : S → Set (Pt n)} (h : ∀ a, ∀ y ∈ Y, ‖u a y‖ ≤ 1) (l : r < 1) (b : ∀ y ∈ Y, ∀ z ∈ P y, ‖z.entry‖ ≤ r) {F} (m : F ∈ both n u) :
    ∀ᶠ k in atTop, F ∈ regular (total Y P) (coords n u k) := by
  let B := Mass.union (l := atTop) fun k => regular (total Y P) (coords n u k)
  replace b (i j p) (m : p ∈ total Y P) : ‖p.2.entry i j‖ ≤ r := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (b _ m.1 _ m.2))
  have z (k p) := coords_le (P := P) (k := k) h (mem_ring _ (.inl p))
  have e (i j a) : (fun p => p.2.entry i j a) ∈ B := (eventually_le_pow ‖a‖).mono fun k o => Eventually.mono (z k (i, j)) fun _ z => apply_mem l (b i j) z o
  refine Algebra.adjoin_le (S := B) (union_subset (range_subset_iff.2 fun a => Eventually.of_forall fun k => coords_le h (mem_ring (coords n u k) (.inr a)))
    (forall_mem_image.2 fun f m => adjoin_comp Prod.snd m ?_)) m
  rintro _ (⟨t, rfl⟩ | ⟨q, rfl⟩)
  · simpa only [Finset.prod_fn, Shtuka.mono] using prod_mem (t := .univ) fun j _ => prod_mem (t := .univ) fun i _ => e i j (t j i)
  refine Eventually.of_forall fun k => Eventually.mono (z k q) fun s z => closed.of_near fun ε p => ?_
  obtain ⟨N, near⟩ := Local.exists_near_log Cl l p
  exact ⟨_, Subalgebra.smul_mem _ (sub_mem (apply_mem l (b q.1 q.2) z ((IsUltrametricDist.norm_natCast_le_one _ N).trans (one_le_pow₀ ell_gt.le))) (one_mem _))
    ⟨(N : Cl)⁻¹, inv_mem (natCast_mem _ N)⟩, fun x m => by simpa [Algebra.smul_def, Shtuka.log] using near _ (b q.1 q.2 x m)⟩

end SteinbergForms.Filling.Cells
