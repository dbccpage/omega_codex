import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Twists

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology MeasureTheory Finset IsUltrametricDist
open scoped NNReal

variable [Datum] {α : Type*}

section

variable {x y : Cl} {c w : ℝ≥0}

theorem nnnorm_add_le_of (a : ‖x‖₊ ≤ w) (b : ‖y‖₊ ≤ w) : ‖x + y‖₊ ≤ w := (nnnorm_add_le_max x y).trans (max_le a b)

theorem nnnorm_sub_le_of (a : ‖x‖₊ ≤ w) (b : ‖y‖₊ ≤ w) : ‖x - y‖₊ ≤ w := sub_eq_add_neg x y ▸ nnnorm_add_le_of a (by simpa)

private theorem pow_near (a : ‖x‖₊ ≤ w) (b : ‖y‖₊ ≤ w) (h : ‖x - y‖₊ ≤ c * w) (k : ℕ) : ‖x ^ k - y ^ k‖₊ ≤ c * w ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x ^ (k + 1) - y ^ (k + 1) = (x ^ k - y ^ k) * x + (x - y) * y ^ k by ring]
    apply nnnorm_add_le_of
    · rw [nnnorm_mul, pow_succ, ← mul_assoc]; gcongr
    · rw [nnnorm_mul, nnnorm_pow, pow_succ', ← mul_assoc]; gcongr

private theorem sum_near {G : Finset α} {x : α → Cl} {a} (m : a ∈ G) (h : ∀ b ∈ G, b ≠ a → ‖x b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * w) {k} (n : k ≠ 0) :
    ‖∑ b ∈ G, x b ^ k - x a ^ k‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * w ^ k := by
  classical
  rw [← sum_erase_eq_sub m]
  refine nnnorm_sum_le_of_forall_le fun b m => ?_
  grw [nnnorm_pow, h b (mem_of_mem_erase m) (ne_of_mem_erase m), mul_pow, pow_le_of_le_one zero_le ell_inv_le_one n]

theorem nnnorm_koszul_le {P ι : Type} [LinearOrder ι] {q : ι → P → Cl} {f : Finset ι → P → Cl} {k : ι → ℕ} {z b} (hq : ∀ a, ‖q a z‖₊ ≤ c * w ^ k a)
    (hf : ∀ S, ‖f S z‖₊ ≤ b * w ^ ∑ a ∈ S, k a) (S) : ‖koszul q f S z‖₊ ≤ c * b * w ^ ∑ a ∈ S, k a := by
  rw [koszul, Finset.sum_apply]
  refine nnnorm_sum_le_of_forall_le fun a m => ?_
  rw [← add_sum_erase S k m, pow_add, mul_mul_mul_comm]; simpa using mul_le_mul' (hq a) (hf _)

end

variable {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]

variable (P H) in
structure Peaks where
  ω : H → P → ℝ≥0
  pos (g z) : 0 < ω g z
  nef (g) : Nef ⊥ (ω g)
  step (R) : IsStep fun g (z : region P R) => ω g z
  m : ℕ
  α : Fin m → Type
  Z (c) : α c → Set H
  θ (c) : α c → P → Cl
  measurable (c a) : MeasurableSet (Z c a)
  isFn (c a) : IsFn ⊥ (θ c a)
  le {c a g} : g ∈ Z c a → ∀ z, ‖θ c a z‖₊ ≤ ω g z
  small (c R) {C ε} : IsCompact C → 0 < ε → ∀ᶠ a in cofinite, (Z c a ∩ C).Nonempty → ∀ z ∈ region P R, ‖θ c a z‖₊ ≤ ε
  cover (g z) : ∃ c a, g ∈ Z c a ∧ ‖θ c a z‖₊ = ω g z
  apart {c a b g z} : g ∈ Z c a → g ∈ Z c b → (ℓ : ℝ≥0)⁻¹ * ω g z < ‖θ c a z‖₊ → (ℓ : ℝ≥0)⁻¹ * ω g z < ‖θ c b z‖₊ → a = b

@[reducible] def Net.peaks [Group Γ] [MulAction Γ P] [MulAction Γ H] (N : Net P Γ H) : Peaks P H where
  __ := N
  ω _ := N.ω
  pos _ := N.pos
  nef _ := N.nef
  step _ := .const _
  α _ := N.α
  le _ := N.le _ _
  small c R _ ε k p := by
    obtain ⟨b, l⟩ := (domain_region ⊥ R).exists_le (N.nef R)
    refine (N.small c R k (ε := ε / (b + 1)) (by positivity)).mono fun a s n z m => ?_
    grw [s n z m, (l z m).trans (le_self_add (b := 1)), div_mul_cancel₀ _ (by positivity)]

namespace Peaks

variable (N : Peaks P H) {C : Set H} {R k : ℕ} {F F' : ∀ c, Finset (N.α c)} {g : H} {z : P} {𝕜 : Coef} {σ : Scale}

theorem isNef : IsNef fun _ : σ => N.ω := IsWeight.isNef ⟨fun R => (N.step R).map fun f _ => f, fun R g => (N.nef g).isWeight.le R g⟩ N.nef

theorem tendsto_colour (c) : Tendsto (fun F : ∀ c, Finset (N.α c) => F c) atTop atTop :=
  Monotone.tendsto_atTop_atTop (fun _ _ h => h c) fun s => ⟨Function.update ⊥ c s, by simp⟩

def Full (C : Set H) (R : ℕ) (F : ∀ c, Finset (N.α c)) : Prop :=
  ∀ c, ∀ a ∉ F c, ∀ g ∈ C, g ∈ N.Z c a → ∀ z ∈ region P R, ‖N.θ c a z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * N.ω g z

theorem eventually_full (h : IsCompact C) (R) : ∀ᶠ F in atTop, N.Full C R F := eventually_all.2 fun c => by
  have : ∀ᶠ a in cofinite, ∀ g ∈ C, ∀ g' ∈ C, g' ∈ N.Z c a → ∀ z ∈ region P R, ‖N.θ c a z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * N.ω g z := by
    refine (N.step R).uniform h le_rfl (fun _ _ _ e h g a b z r => (h g a b z r).trans_eq (congrArg _ (congrFun e ⟨z, r⟩))) fun g _ => ?_
    obtain ⟨b, p, l⟩ := (domain_region ⊥ R).exists_pos (N.nef g R) fun z _ => N.pos g z
    exact (N.small c R h (mul_pos (inv_pos.2 ell_pos) p)).mono fun a s g m k z r => by grw [s ⟨g, k, m⟩ z r, l z r]
  exact ((N.tendsto_colour c).eventually_ge_atTop (eventually_cofinite.1 this).toFinset).mono fun _ l _ n g m =>
    not_not.1 (fun x => n (l ((Set.Finite.mem_toFinset _).2 x))) g m g m

open Classical in
def part (F : ∀ c, Finset (N.α c)) (g : H) (k : ℕ) (c : Fin N.m) (z : P) : Cl := ∑ a ∈ F c with g ∈ N.Z c a, N.θ c a z ^ k

theorem isFn_part (F g k c) : IsFn 𝕜 (N.part F g k c) := .sum fun a _ => ((N.isFn c a).mono bot_le).pow k

theorem part_le (F g k c z) : ‖N.part F g k c z‖₊ ≤ N.ω g z ^ k :=
  nnnorm_sum_le_of_forall_le fun a m => by classical grw [nnnorm_pow, N.le (mem_filter.1 m).2]

theorem isFn_koszul {f : Finset (Fin N.m) → P → Cl} (h : ∀ S, IsFn 𝕜 (f S)) (F g) (k : Fin N.m → ℕ) (S) :
    IsFn 𝕜 (Half.koszul (fun c => N.part F g (k c) c) f S) :=
  mem_Fn.1 (sum_mem fun _ _ => mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (mem_Fn.2 (N.isFn_part _ _ _ _))) (mem_Fn.2 (h _)))

theorem isStep_part (F) : IsStep (N.part F) := by
  classical
  refine (IsStep.pi fun q : Σ c, F c => isStep_mem (N.measurable q.1 q.2)).mono fun g g' e => ?_
  ext k c z; exact sum_congr (filter_congr fun a m => (congrFun e ⟨c, a, m⟩).to_iff) fun _ _ => rfl

theorem part_sub_pow (n : k ≠ 0) (F g c z) : ‖N.part F g k c z - N.part F g 1 c z ^ k‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * N.ω g z ^ k := by
  classical
  rcases {a ∈ F c | g ∈ N.Z c a}.eq_empty_or_nonempty with e | e; · simp [part, e, n]
  obtain ⟨a, m, h⟩ := exists_max_image _ (‖N.θ c · z‖₊) e
  have {k} := sum_near (k := k) (x := (N.θ c · z)) m fun b u v => not_lt.1 fun l =>
    v (N.apart (mem_filter.1 u).2 (mem_filter.1 m).2 l (l.trans_le (h b u)))
  rw [← sub_sub_sub_cancel_right _ _ (N.θ c a z ^ k)]
  exact nnnorm_sub_le_of (this n) (pow_near (by simpa using N.part_le F g 1 c z) (N.le (mem_filter.1 m).2 z) (by simpa [part] using this one_ne_zero) k)

variable {N}

theorem Full.sub_le (h : N.Full C R F) (l : F ≤ F') (m : g ∈ C) (r : z ∈ region P R) (k c) :
    ‖N.part F' g k c z - N.part F g k c z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ k * N.ω g z ^ k := by
  classical
  simp only [part, sum_filter, ← sum_sdiff_eq_sub (l c)]
  refine nnnorm_sum_le_of_forall_le fun a n => ?_
  split_ifs with u; swap; · simp
  grw [nnnorm_pow, h c a (mem_sdiff.1 n).2 g m u z r, mul_pow]

theorem Full.sup_eq (h : N.Full C R F) (m : g ∈ C) (r : z ∈ region P R) : univ.sup (‖N.part F g 1 · z‖₊) = N.ω g z := by
  classical
  obtain ⟨c, a, u, e⟩ := N.cover g z
  have l : (ℓ : ℝ≥0)⁻¹ * N.ω g z < ‖N.θ c a z‖₊ := by rw [e]; exact mul_lt_of_lt_one_left (N.pos g z) (inv_lt_one_of_one_lt₀ one_lt_ell)
  have k : ‖N.part F g 1 c z - _‖₊ ≤ _ := sum_near (x := (N.θ c · z)) (mem_filter.2 ⟨by_contra fun n => l.not_ge (h c a n g m u z r), u⟩)
    (fun b v n => not_lt.1 fun x => n (N.apart (mem_filter.1 v).2 u x l)) one_ne_zero
  refine (Finset.sup_le fun c _ => by simpa using N.part_le F g 1 c z).antisymm (le_sup_of_le (mem_univ c) (not_lt.1 fun x => ?_))
  rw [pow_one, pow_one] at k
  have := nnnorm_sub_le_of (le_max_left ‖N.part F g 1 c z‖₊ _) (le_max_of_le_right k)
  rw [sub_sub_cancel] at this; exact this.not_gt (max_lt (e ▸ x) l)

theorem Full.exact (h : N.Full C R F) (c : IsCompact C) {𝓡 : Finset (P → ℝ≥0)} (nf : ∀ ρ ∈ 𝓡, NefOn 𝕜 (region P R) ρ) :
    ∀ᶠ B : ℝ≥0 in atTop, ∀ g ∈ C, ∀ q ω, q = N.part F g → Set.EqOn (N.ω g) ω (region P R) →
      ∀ ρ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ k : Fin N.m → ℕ, (∀ c, k c ≠ 0) →
      ∀ (m : ℕ) (f : Finset (Fin N.m) → P → Cl), (∀ S, f S ∈ Sec 𝕜 (region P R) fun z => ρ z * ω z ^ ∑ c ∈ S, k c) →
        (∀ S, Half.koszul (fun c => q (k c) c) f S ∈ Sec 𝕜 (region P R) fun z => (ℓ : ℝ≥0)⁻¹ ^ m * ρ z * ω z ^ ∑ c ∈ S, k c) →
          ∃ y : Finset (Fin N.m) → P → Cl, (∀ S, y S ∈ Sec 𝕜 (region P R) fun z => B * ρ z * ω z ^ ∑ c ∈ S, k c) ∧ ∀ S,
            f S - Half.koszul (fun c => q (k c) c) y S ∈ Sec 𝕜 (region P R) fun z => (ℓ : ℝ≥0)⁻¹ ^ m * (B * ρ z) * ω z ^ ∑ c ∈ S, k c := by
  classical
  refine ((N.isStep_part F).prodMk (N.step R)).uniform c le_rfl (fun _ _ _ e h q ω a b => h q ω (a.trans (congrArg Prod.fst e).symm)
    fun z r => (congrFun (congrArg Prod.snd e) ⟨z, r⟩).trans (b r)) fun g mg => ?_
  have d := domain_region (P := P) 𝕜 R
  obtain ⟨n, ex⟩ := (d.koszul_exact (𝓡 := insert (fun _ : P => (ℓ : ℝ≥0)) 𝓡) (forall_mem_insert .. |>.2 ⟨by simpa using Nef.ell 1 R, nf⟩)
    (N.isFn_part F g 1) fun z r => h.sup_eq mg r).exists
  obtain ⟨a, pa, lo⟩ := d.exists_pos (((N.nef g).mono bot_le).pow n R) fun z _ => pow_pos (N.pos g z) n
  obtain ⟨b, hi⟩ := d.exists_le (((N.nef g).mono bot_le).pow n R)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt a⁻¹ one_lt_ell
  filter_upwards [eventually_ge_atTop (ℓ ^ t * b)]
  rintro B hB _ ω rfl eω ρ mρ k pk m f hf hk
  have eq (m s : ℕ) z (r : z ∈ region P R) : ((ℓ : ℝ≥0)⁻¹ ^ m • ((fun _ : P => (ℓ : ℝ≥0)) ^ t * ρ * N.ω g ^ (n + s) : P → ℝ≥0)) z =
    (ℓ : ℝ≥0)⁻¹ ^ m * (ℓ ^ t * (N.ω g ^ n) z * ρ z) * ω z ^ s := by simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, eω r]; ring
  have up (m s : ℕ) z (r : z ∈ region P R) := le_of_le_of_eq (a := (ℓ : ℝ≥0)⁻¹ ^ m * ρ z * ω z ^ s)
    (by grw [← lo z r, ← ht, inv_mul_cancel₀ pa.ne', one_mul]) (eq m s z r).symm
  have down (m s : ℕ) z (r : z ∈ region P R) := (eq m s z r).trans_le (c := (ℓ : ℝ≥0)⁻¹ ^ m * (B * ρ z) * ω z ^ s) (by grw [hi z r, hB])
  obtain ⟨y, u, v⟩ := ex ((fun _ : P => (ℓ : ℝ≥0)) ^ t * ρ) (mul_mem (pow_mem (Submonoid.subset_closure (by simp)) t) (Submonoid.closure_mono (by simp) mρ)) k
    (fun c => N.part F g (k c) c) _ (inv_lt_one_of_one_lt₀ one_lt_ell)
    (fun c => ⟨(N.isFn_part _ _ _ _).sub ((N.isFn_part _ _ _ _).pow _), fun z _ => N.part_sub_pow (pk c) ..⟩) m f
    (fun S => Sec_mono le_rfl (up 0 _) (by simpa using hf S)) fun S => Sec_mono le_rfl (up m _) (hk S)
  exact ⟨y, fun S => by simpa using Sec_mono le_rfl (down 0 _) (u S), fun S => Sec_mono le_rfl (down m _) (v S)⟩

end Peaks

end SteinbergRankThree.Lam
