import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers

noncomputable section
namespace RankTwoForms.Congruence.Rows.Power
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {T : Set Site} {B X Y : K.Mod Unit} {N c : K.Sub Unit} {m m' ε ε' C : ℝ}

structure Near (B X : K.Mod Unit) (m ε : ℝ) : Prop where
  le : X ≲ B
  ge : B ≲ X
  up : len X (twist m B) ≤ ε
  down : len (twist m B) X ≤ ε

namespace Near

protected theorem twist (s) : Near B X m ε → Near B (twist s X) (s + m) ε := fun ⟨_, _, _, _⟩ =>
  ⟨by within, by within, by rwa [← twist_twist, len_twist _ _ _], by rwa [← twist_twist, len_twist _ _ _]⟩

protected theorem trans (x : Near B X m ε) : Near X Y m' ε' → Near B Y (m' + m) (ε + ε') := fun ⟨_, _, _, _⟩ => by
  obtain ⟨_, _, _, _⟩ := x.twist m'
  exact ⟨by within, by within, by linarith [len_triangle Y (twist m' X) (twist (m' + m) B)], by linarith [len_triangle (twist (m' + m) B) (twist m' X) Y]⟩

protected theorem sup : Near B X m ε → Near B Y m' ε' → Near B (X ⊔ Y) (min m m') (ε + ε') := fun ⟨_, _, a, b⟩ ⟨_, _, a', b'⟩ => by
  have e : twist (min m m') B = twist m B ⊔ twist m' B := (antitone_twist B).map_inf m m'
  refine ⟨by within, by within, ?_, ?_⟩ <;> rw [e]
  exacts [(len_sup_sup X Y (twist m B) (twist m' B)).trans (add_le_add a a'), (len_sup_sup (twist m B) (twist m' B) X Y).trans (add_le_add b b')]

theorem abs_len : Near B X m ε → Near B Y m' ε' → |len X Y - max (m' - m) 0 * frk B| ≤ ε + ε' := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by
  have e : len (twist m B) (twist m' B) = max (m' - m) 0 * frk B := by
    obtain h | h := le_total m m'
    · simpa [h] using len_twist_eq_fibreRank (twist m B) (sub_nonneg.2 h)
    · simp [h, len_of_le (twist_le_twist h le_rfl)]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [len_triangle (twist m B) X (twist m' B), len_triangle X Y (twist m' B)]
  · linarith [len_triangle X (twist m B) Y, len_triangle (twist m B) (twist m' B) Y]

end Near

variable (g : ℕ → Equiv.Perm Site) (k : ℕ)

def power (X : K.Mod Unit) : K.Mod Unit := ∏ i ∈ range k, move (g i) X

def kernel (c : K.Sub Unit) : K.Sub Unit := (range k).sup fun i => perm (g i) c

theorem power_twist (s) (X : K.Mod Unit) : power g k (twist s X) = twist (k * s) (power g k X) := by simp [power]

theorem kernel_sup (a c : K.Sub Unit) : kernel g k (a ⊔ c) = kernel g k a ⊔ kernel g k c := by simp [kernel, ← sup_sup, Pi.sup_def]

variable {g} (cp : Copies ∅ T g)
include cp

theorem frk_power_sup_kernel_eq_pow (x : Lies T X) (o : On T c) : frk (power g k X ⊔ sub (kernel g k c)) = frk (X ⊔ sub c) ^ k := by
  rw [power, kernel, finsetProd_target]
  simp only [← move_sub, ← Hom.map_sup, fibreRank_move, prod_const, card_range]

theorem power_mono (x : Lies T X) (y : Lies T Y) (l : X ≤ Y) : power g k X ≤ power g k Y := by
  unfold power; exact finsetProd_mono fun _ _ => (move _).mono l

theorem power_within (x : Lies T X) (y : Lies T Y) : X ≲ Y → power g k X ≲ power g k Y :=
  fun ⟨t, l⟩ => ⟨k * t, power_twist g k t X ▸ power_mono k cp (Lies.twist x t) y l⟩

variable (T g) in
structure IsPower (X Y : K.Mod Unit) : Prop where
  le {M : K.Mod Unit} : Lies T M → X ≤ M → Y ≤ power g k M
  ge {M : K.Mod Unit} : Lies T M → M ≤ X → power g k M ≤ Y
  near {M : K.Mod Unit} {c : K.Sub Unit} {C : ℝ} : Lies T M → On T c → M ≲ ball 0 → X ≤ twist (-C) M → twist C M ≤ X →
    ∃ m, exc (span M) c * m = len M (X ⊔ sub c) - len X (M ⊔ sub c) ∧
      Near (power g k M ⊔ sub (kernel g k c)) (Y ⊔ sub (kernel g k c)) (k * m) (exc (span M) c ^ k * √(k * C ^ 2))

theorem isPower (x : Lies T X) : IsPower T g k X (power g k X) where
  le m := power_mono k cp x m
  ge m := power_mono k cp m x
  near {M c C} m o b l u := by
    have h := concentrated_of_le (M := M ⊔ sub c) (Y := X ⊔ sub c) (a := -C) (b := C) (by grw [l]; simp) (by grw [← u]; simp)
    have H := Concentrated.finsetProd (F := range k) (N := fun i => move (g i) M) (I := fun i => move (g i) X) (A := fun i => perm (g i) c)
      (m := fun _ => expMean (M ⊔ sub c) (X ⊔ sub c)) (v := fun _ => C ^ 2) fun i _ => by simpa using (h.mono (v' := C ^ 2) (by linarith)).move (g i)
    simp only [sum_const, card_range, nsmul_eq_mul] at H
    refine ⟨expMean (M ⊔ sub c) (X ⊔ sub c), ?_, ?_⟩ <;> rw [← fibreRank_sup_sub M c]
    · rw [expMean_eq_integral _ _, ← vol_eq_mean _ _, ValuedField.vol, len_sup_of_le le_sup_right, len_sup_of_le le_sup_right]
    · rw [← frk_power_sup_kernel_eq_pow k cp m o]
      exact ⟨(power_within k cp x m (by within)).sup_sup .rfl, (power_within k cp m x (by within)).sup_sup .rfl, H.len_twist_le, H.twist_len_le⟩

theorem exists_isPower (t : T.Countable) (X : K.Mod Unit) : ∃ Y, IsPower T g k X Y := by
  obtain ⟨U, u, -, x⟩ := exists_lies_union T X
  obtain ⟨f, cf, -⟩ := exists_copies ℕ Set.countable_empty (t.union u) Set.countable_empty (by simp)
  obtain ⟨σ, -, e⟩ := (cf.mono le_rfl Set.subset_union_left).exists_conj cp Set.countable_empty t
  have h := isPower (g := fun i => σ * f i) k ⟨by simp, by simp, fun i j n => by
    simpa only [Equiv.Perm.coe_mul, Set.image_comp, Set.disjoint_image_iff σ.injective] using cf.pairwise n⟩ x
  have pw {M : K.Mod Unit} (m : Lies T M) : power (fun i => σ * f i) k M = power g k M :=
    prod_congr rfl fun i _ => Lies.congr m fun s h => e i s (.inr h)
  have kr {c : K.Sub Unit} (o : On T c) : kernel (fun i => σ * f i) k c = kernel g k c :=
    sup_congr rfl fun i _ => On.congr o fun s h => e i s (.inr h)
  exact ⟨power (fun i => σ * f i) k X, fun m => pw m ▸ h.le (Lies.inl m), fun m => pw m ▸ h.ge (Lies.inl m),
    fun m o => pw m ▸ kr o ▸ h.near (Lies.inl m) (On.inl o)⟩

theorem abs_len_power {M X Y : Bool → K.Mod Unit} (s o : Bool → ℝ) (lies : ∀ b, Lies T (M b)) (on : On T c) (w : ∀ b, M b ≲ ball 0)
    (sp : ∀ b, span (M b) = N) (near : ∀ b b', twist C (M b) ≤ M b') (le : ∀ b, X b ≤ twist (s b) (M b))
    (ge : ∀ b, twist C (twist (s b) (M b)) ≤ X b) (h : ∀ b, IsPower T g k (X b) (Y b)) (C0 : 0 ≤ C) :
    ∃ x m : Bool → ℝ, (∀ b, exc N c * x b = len (M false) (M b ⊔ sub c) - len (M b) (M false ⊔ sub c)) ∧
      (∀ b, exc N c * m b = len (twist (s b) (M b)) (X b ⊔ sub c)) ∧
      |len (univ.sup fun b => twist (k * s b) (power g k (M b))) ((univ.sup fun b => twist (k * o b) (Y b)) ⊔ sub (kernel g k c)) -
        k * max (min (o true + (m true + (s true + x true))) (o false + (m false + (s false + x false))) -
          min (s true + x true) (s false + x false)) 0 * exc N c ^ k| ≤ 6 * (exc N c ^ k * √(k * C ^ 2)) := by
  choose x ex nx using fun b => (isPower k cp (lies b)).near (lies false) on (w _) (twist_le_iff.1 (near _ _)) (near _ _)
  choose m em nm using fun b => (h b).near (Lies.twist (lies b) (s b)) on (by simpa using w b) ((le b).trans (le_twist _ (by simpa))) (ge b)
  simp only [span_twist, sp, power_twist] at ex nx em nm
  replace nx b := (nx b).twist (k * s b)
  simp only [Hom.map_sup, twist_sub] at nx
  replace nm b := ((nx b).trans (nm b)).twist (k * o b)
  refine ⟨x, m, ex, fun b => by rw [em, len_of_le ((le b).trans le_sup_left), sub_zero], ?_⟩
  have H := ((nx true).sup (nx false)).abs_len ((nm true).sup (nm false))
  simp only [Hom.map_sup, twist_sub, ← sup_sup_distrib_right] at H
  rw [len_sup_of_le le_sup_right, frk_power_sup_kernel_eq_pow k cp (lies _) on, fibreRank_sup_sub _ _ (w _), sp] at H
  simp only [Fintype.univ_bool, sup_insert, sup_singleton, mul_max_of_nonneg _ _ k.cast_nonneg, mul_sub, mul_min_of_nonneg _ _ k.cast_nonneg, mul_add, mul_zero]
  linarith

end RankTwoForms.Congruence.Rows.Power
