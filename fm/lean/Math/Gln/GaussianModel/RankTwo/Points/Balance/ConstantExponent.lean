import Gln.GaussianModel.RankTwo.Points.Balance.RandomNets

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Filter Topology
open scoped BigOperators

theorem exists_top {a : Axis} {g : a → ℝ} {B u : ℝ} (h : ∀ c, g c ∈ Set.Icc 0 B) (p : 0 ≤ u) (l : u < a.mass univ) :
    ∃ t, a.mass t ≤ u ∧ u * 𝔼 c, 𝔼 d, max (g c) (g d) ≤ a.ε * ∑ c ∈ t, g c + B * (a.ε + 2 * u ^ 2 / a.mass univ) := by
  have ε := a.pos
  have n : 0 < a.n := by by_contra k; simp [Axis.mass, Nat.eq_zero_of_not_pos k] at l; linarith
  have : Nonempty a := ⟨0, n⟩
  have b := (h ⟨0, n⟩).1.trans (h _).2
  obtain ⟨t, e, best⟩ := exists_max_image (powersetCard #(seg (1 : Equiv.Perm a) 0 u) univ) (∑ c ∈ ·, g c) ⟨_, mem_powersetCard_univ.2 rfl⟩
  rw [mem_powersetCard_univ] at e
  have up : a.mass t ≤ u := by rw [Axis.mass, e]; exact mass_seg_le 1 0 p
  have down : u - a.ε ≤ a.mass t := by rw [Axis.mass, e]; exact le_mass_seg 1 0 l.le
  have one (c) : #t * g c ≤ ∑ d ∈ t, g d + if c ∈ t then #t * B else 0 := by
    split_ifs with m
    · exact le_add_of_nonneg_of_le (sum_nonneg fun d _ => (h d).1) (by gcongr; exact (h c).2)
    · rw [add_zero, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun d k => ?_
      have := best (insert c (t.erase d)) (by rw [mem_powersetCard_univ, ← e, card_insert_of_notMem (by simp [m]), card_erase_add_one k])
      rw [sum_insert (by simp [m]), sum_erase_eq_sub k] at this; linarith
  have two : #t * 𝔼 c, 𝔼 d, max (g c) (g d) ≤ 𝔼 c, 𝔼 d, (∑ d ∈ t, g d + (if c ∈ t then #t * B else 0) + if d ∈ t then #t * B else 0) := by
    simp only [mul_expect]; gcongr with c _ d
    have (c : a) : 0 ≤ if c ∈ t then #t * B else 0 := by positivity
    rcases max_choice (g c) (g d) with e | e <;> rw [e] <;> linarith [one c, one d, this c, this d]
  simp only [expect_add_distrib, Fintype.expect_const] at two
  rw [expect_eq_sum_div_card _ fun c => if c ∈ t then #t * B else 0, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at two
  have lo : 0 ≤ 𝔼 c, 𝔼 d, max (g c) (g d) := expect_nonneg fun c _ => expect_nonneg fun _ _ => le_max_of_le_left (h c).1
  have hi : 𝔼 c, 𝔼 d, max (g c) (g d) ≤ B := expect_le univ_nonempty fun c _ => expect_le univ_nonempty fun d _ => max_le (h c).2 (h d).2
  have : a.ε * (#t * (#t * B) / #(univ : Finset a)) ≤ B * (u ^ 2 / a.mass univ) := by
    have := mass_nonneg a t; have := mass_nonneg a univ
    grw [← up]; exact le_of_eq (by unfold Axis.mass; field_simp)
  exact ⟨t, up, by
    rw [mul_div_assoc 2]; rw [Axis.mass] at down
    linarith [mul_le_mul_of_nonneg_left two ε.le, mul_le_mul_of_nonneg_left hi ε.le, mul_le_mul_of_nonneg_right down lo]⟩

variable {K : Lin} [Tensor K] [ValuedField K] {P Ω ι : Type} [Finite ι] {w : Weight P} {S : Set Site} {I I' : K.Mod Unit} {J : K.Sub Unit}
  {A : P → K.Sub ι} {Y Y' Z : K.Mod ι} {u : ℝ}

private theorem ball_smul_eq (t) (Y : K.Mod ι) : (ball t : K.Mod Unit) • Y = twist t Y := by simp

theorem smul_le_sup (h : I ≤ I' ⊔ sub J) (y : Lies Sᶜ Y) (i : Lies S I) (i' : Lies S I') (j : On S J) : I • Y ≤ I' • Y ⊔ sub (J.pow ι) := by
  refine (smul_le_left h).trans ?_
  rw [sup_smul_eq]; gcongr; simpa using smul_le_span_pow (sub J) Y

theorem len_sup_jets_pow (j : On S J) (y : Lies Sᶜ Y) (z : Lies Sᶜ Z) (v : Y ≲ Z) : len Y (Z ⊔ sub (J.pow ι)) = exc ⊤ J * len Y Z := by
  have h := len_smul_right (lat ⊤ ⊔ sub J) Y Z
  rw [lat_sup_sub, lat_top, sup_smul_eq, sup_smul_eq] at h
  simp only [ball_smul_eq, twist_zero, sub_smul_eq, inf_comm _ (J.pow ι)] at h
  rw [← h, len_sup_of_le (le_sup_of_le_right (sub_le_sub_iff_le.2 (inf_le_inf_left _ v.span_le))), Hom.map_inf,
    ← sup_inf_assoc_of_le _ (le_sub_span Z), len_inf_of_le (span_le_iff.1 v.span_le)]

def wholeLen (C : Grid K P Ω) (A : P → K.Sub ι) (Y Z : K.Mod ι) (r : C.ρ) (ω : Ω) : ℝ :=
  C.γ.ε / C.μ * len Y (univ.inf fun c => Z ⊔ sub (A (C.pt ω r c)) ⊔ sub (((C.cone ω).ker r c).pow ι))

theorem wholeLen_nonneg {C : Grid K P Ω} {r} (ω) : 0 ≤ wholeLen C A Y Z r ω := mul_nonneg (div_pos C.γ.pos C.pos).le (len_nonneg ..)

@[fun_prop] theorem bdd_wholeLen {C : Grid K P Ω} {r} (v : Y ≲ Z) : Bdd (wholeLen C A Y Z r) := .of_mem fun ω => ⟨wholeLen_nonneg ω,
  mul_le_mul_of_nonneg_left (len_mono_right Y (Finset.le_inf fun _ _ => le_sup_of_le_left le_sup_left) v) (div_pos C.γ.pos C.pos).le⟩

theorem wholeLen_add_le (C : Grid K P Ω) (r ω) {t} (m : C.γ.mass t ≤ u) (l : Y' ≤ Y) (h : Z ≤ Y') (v : Y ≲ Z) (a : ∀ z, On C.sitesᶜ (A z))
    (y : Lies C.sitesᶜ Y') (z : Lies C.sitesᶜ Z) :
    wholeLen C A Y (twist u Y') r ω + C.γ.ε * ∑ c ∈ t, len Y' (Z ⊔ sub (A (C.pt ω r c))) ≤ wholeLen C A Y (twist u Z) r ω := by
  let T (Z : K.Mod ι) (c) := twist u Z ⊔ sub (A (C.pt ω r c)) ⊔ sub (((C.cone ω).ker r c).pow ι)
  have k (c) : Y ≲ T Z c := by unfold T; within
  have o := (C.cone ω).on_ker r
  have e (c) : len (twist u Y') (T Z c) = C.μ * len Y' (Z ⊔ sub (A (C.pt ω r c))) := by
    rw [len_sup_jets_pow (o c) (by sites) (by sites) (by within), Cone.exc_ker, ← len_twist u Y' (Z ⊔ sub (A (C.pt ω r c))), Hom.map_sup, twist_sub]
  have key := sum_le_len (U := Y ⊓ univ.inf (T Y')) t (E := fun _ => twist u Y') (fun c => inf_le_left.trans_within (k c)) fun c _ => by
    have m := (mass_mono (erase_subset c t)).trans m
    have m' : C.ρ.mass ∅ ≤ u := by simpa [Axis.mass] using (mass_nonneg ..).trans m
    have F := (C.cone ω).isFunction m' m
    have val := (C.cone ω).value m' m r
    have i := lies_opImage F.on; have int := F.integral
    generalize opImage ((C.cone ω).eqn ∅ (t.erase c) u) (ball 0) = I at *
    refine ⟨I • Y', le_inf ((smul_le_self int).trans l) (Finset.le_inf fun d _ => ?_), ?_, fun d h n => ?_⟩
    · refine (smul_le_sup (I' := ball u) (le_sup_left.trans ((val d).trans_le (by split_ifs <;> simp))) y i (by sites) (o d)).trans ?_
      exact sup_le_sup_right (by simp) _
    · have := smul_le_sup (I := ball u) (I' := I) (by simp [val c]) y (by sites) i (o c)
      exact (ball_smul_eq ..).ge.trans (this.trans (sup_le_sup_left le_sup_right _))
    · exact (smul_le_sup (I' := ⊥) (by simpa [h, n] using val d) y i (by sites) (o d)).trans (sup_le_sup_right (by simp) _)
  have split := len_eq_of_le_right Y (Z := univ.inf (T Z)) (Y := univ.inf (T Y')) (inf_mono_fun fun _ _ => by unfold T; gcongr) (by simp [k])
  have := C.pos
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((add_le_add_right
    (key.trans (len_mono_right _ (inf_mono (subset_univ t)) (inf_le_left.trans_within (by simp [k])))) _).trans split.ge) (div_pos C.γ.pos C.pos).le)
  rw [mul_add]; congr 1; simp only [e, ← mul_sum]; field_simp

variable (G : Grids K w)

def FiniteDeg (A : P → K.Sub ι) (Y : K.Mod ι) : Prop :=
  ∃ b, ∀ Θ ≥ 0, ∀ᶠ C in G.filter, ∀ r, G.mean (wholeLen C A Y (twist Θ Y) r) ≤ w.share A (span Y) * (Θ ^ 2 / 2) + b * (Θ + 1)

def spread (g : P → ℝ) (C : Grid K P G.Ω) (r : C.ρ) : ℝ := 𝔼 c, 𝔼 d, G.mean fun ω => |g (C.pt ω r c) - g (C.pt ω r d)|

def Level (g : P → ℝ) : Prop := ∀ η > 0, ∀ᶠ C in G.filter, ∀ r, spread G g C r ≤ η

theorem mean_expect {α : Type} [Fintype α] (f : α → P → ℝ) : (w fun z => 𝔼 a, f a z) = 𝔼 a, w (f a) := by simp [expect_eq_sum_div_card]

variable {G}

theorem FiniteDeg.sigma {α : Type} [Finite α] {A : α → P → K.Sub ι} (h : ∀ a, FiniteDeg G (A a) (ball 0)) :
    FiniteDeg G (fun z => .sigma (A · z)) (ball 0) := by
  have := Fintype.ofFinite α
  choose b h using h
  refine ⟨∑ a, b a, fun Θ p => (eventually_all.2 (h · Θ p)).mono fun C h r => ?_⟩
  convert sum_le_sum (s := univ) fun a _ => h a r
  · rw [← Weight.map_sum]; refine G.mean.congr fun ω => ?_
    simp only [wholeLen, ← mul_sum]
    rw [← len_sigma _ _ fun _ => by simp only [within_finsetInf_iff]; intros; within, sigma_ball]; congr 2
    generalize (univ : Finset C.γ) = t
    induction t using Finset.cons_induction with
    | empty => ext; simp
    | cons c t _ ih =>
      have (J : K.Sub Unit) : J.pow (Σ _ : α, ι) = .sigma fun _ => J.pow ι := by ext; simp [Sigma.forall]
      simp only [inf_cons, ih, sigma_inf, sigma_sup]; simp only [twist_ball, sigma_ball, this, Lax.map_sigma]
  · simp only [sum_add_distrib, ← sum_mul, Weight.share, ← Weight.map_sum, span_ball, ← excess_sigma]; congr 3; ext; congr 1; ext; simp

variable [HasLim A]

theorem eventually_step (p : 0 ≤ u) (l : Y' ≤ Y) (h : Z ≤ Y') (v : Y ≲ Z) : ∀ᶠ C in G.filter, ∀ r, G.mean (wholeLen C A Y (twist u Y') r) +
    u * ((w fun z => len Y' (Z ⊔ sub (A z))) + spread G (fun z => len Y' (Z ⊔ sub (A z))) C r / 2) ≤ G.mean (wholeLen C A Y (twist u Z) r) + 2 * len Y' Z := by
  obtain ⟨S, c, -, a⟩ := exists_common_sites ⊥ A
  obtain ⟨S₁, c₁, y⟩ := exists_lies Y'
  obtain ⟨S₂, c₂, z⟩ := exists_lies Z
  filter_upwards [G.off c, G.off c₁, G.off c₂, G.law, G.fine one_pos, G.long (u + 1), G.long (2 * u ^ 2)] with C _ _ _ law fine long long' r
  have mem (z) : len Y' (Z ⊔ sub (A z)) ∈ Set.Icc 0 (len Y' Z) := ⟨len_nonneg .., len_mono_right _ le_sup_left⟩
  have step (ω) {t} (m : C.γ.mass t ≤ u) := wholeLen_add_le (A := A) C r ω m l h v (by sites) (by sites) (by sites)
  set g := fun z => len Y' (Z ⊔ sub (A z))
  have b : Bdd g := .of_mem mem
  have : Nonempty C.γ := ⟨0, by by_contra k; simp [Axis.mass, Nat.eq_zero_of_not_pos k] at long; linarith⟩
  have := G.mean.mono (f := fun ω => wholeLen C A Y (twist u Y') r ω + u * 𝔼 c, 𝔼 d, max (g (C.pt ω r c)) (g (C.pt ω r d)))
    (g := fun ω => wholeLen C A Y (twist u Z) r ω + 2 * len Y' Z) (fun ω => by
      obtain ⟨t, m, k⟩ := exists_top (fun c => mem (C.pt ω r c)) p (by linarith)
      have : 2 * u ^ 2 / C.γ.mass univ ≤ 1 := div_le_one_of_le₀ long'.2 (mass_nonneg ..)
      nlinarith [step ω m, len_nonneg Y' Z])
    ((bdd_wholeLen (by within)).add ((Bdd.const u).mul (bdd_expect (bdd_expect ((b.comp _).max (b.comp _)))))) ((bdd_wholeLen (by within)).add (.const _))
  have e (a b : ℝ) : max a b = a / 2 + b / 2 + |a - b| / 2 := by grind
  simpa [mean_expect, e, law _ _ g b, expect_add_distrib, ← expect_div, spread] using this

theorem FiniteDeg.level (h : FiniteDeg G A Y) (l : Y' ≤ Y) (v : Y ≲ Y') (i : Y ≲ ball 0) : Level G fun z => len Y (Y' ⊔ sub (A z)) := fun η e => by
  obtain ⟨k, p, ge⟩ := v.exists_pos
  obtain ⟨b, h⟩ := h
  have total : (w fun z => len Y (Y' ⊔ sub (A z))) + (w fun z => len Y' (twist k Y ⊔ sub (A z))) = k * w.share A (span Y) := by
    rw [← w.map_add, Weight.share, ← w.const_mul]; refine w.congr fun z => ?_
    rw [← fibreRank_sup_sub _ _ i, ← len_twist_eq_fibreRank _ p.le, Hom.map_sup, twist_sub, len_sup_of_le le_sup_right, len_eq_of_le_left l (twist k Y ⊔ sub (A z)),
      ← sup_assoc, sup_eq_left.2 ge]
  set x := w.share A (span Y)
  set c := 2 * len Y Y' + 2 * len Y' (twist k Y)
  have grow (n : ℕ) : ∀ᶠ C in G.filter, ∀ r, n * (n - 1) / 2 * k * (k * x + spread G (fun z => len Y (Y' ⊔ sub (A z))) C r / 2) ≤
      G.mean (wholeLen C A Y (twist (n * k) Y) r) + n * c := by
    induction n with
    | zero => exact .of_forall fun C r => by simpa using G.mean.nonneg wholeLen_nonneg (bdd_wholeLen (within_twist 0 Y))
    | succ n ih =>
      have u : 0 ≤ n * k := by positivity
      filter_upwards [ih, eventually_step (A := A) u le_rfl l v, eventually_step (A := A) u l ge (within_twist ..)] with C ih s t r
      have : 0 ≤ spread G (fun z => len Y' (twist k Y ⊔ sub (A z))) C r :=
        have : Bdd fun z => len Y' (twist k Y ⊔ sub (A z)) := .of_mem fun _ => ⟨len_nonneg .., len_mono_right _ (le_sup_left (a := twist k Y))⟩
        expect_nonneg fun _ _ => expect_nonneg fun _ _ => G.mean.nonneg (fun _ => abs_nonneg _) ((this.comp _).sub (this.comp _)).abs
      push_cast; rw [add_one_mul _ k, ← twist_twist]
      linear_combination ih r + s r + t r + mul_nonneg u this / 2 - n * k * total
  obtain ⟨n, big⟩ := exists_nat_ge (max 1 (4 * (k * k * x / 2 + b * k + |b| + c) / (k * η) + 1))
  rw [max_le_iff, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)] at big
  filter_upwards [grow (n + 1), h ((n + 1 : ℕ) * k) (by positivity)] with C s t r
  have s := s r; have t := t r; push_cast at s t
  have : 0 < (n : ℝ) := by linarith
  refine le_of_mul_le_mul_left (a := (n + 1) * n * k / 4) ?_ (by positivity)
  linear_combination s + t + (n + 1) / 4 * big.2 + le_abs_self b + (by positivity : 0 ≤ n * |b| + (n + 1) * k * η / 4)

end RankTwoForms.Points.Balance
