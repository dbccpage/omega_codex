import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.BoundedSeries

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Abelian Filter Topology IsUltrametricDist Matrix SteinbergForms.Leaf SteinbergForms.Leaf.Roots
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)

section
variable {S E α : Type} [SeminormedAddCommGroup E] {U U' : Set S} {f g : S → E}

def Under (U : Set S) (f : S → E) : Prop := ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ x ∈ U, ‖f x‖ ≤ r

theorem near_one {r : ℝ} (l : r < 1) : ∀ᶠ s in 𝓝[<] (1 : ℝ), r < s ∧ s < 1 := Ioo_mem_nhdsLT l
theorem Under.of_le {r : ℝ} (l : r < 1) (h : ∀ x ∈ U, ‖f x‖ ≤ r) : Under U f := (near_one l).mono fun _ u x m => (h x m).trans u.1.le
theorem Under.out (h : Under U f) : ∃ r, (0 < r ∧ r < 1) ∧ ∀ x ∈ U, ‖f x‖ ≤ r := ((near_one one_pos).and h).exists
theorem Under.subset (h : Under U f) (l : U' ⊆ U) : Under U' f := Eventually.mono h fun _ h x m => h x (l m)
theorem Under.union (h : Under U f) (k : Under U' f) : Under (U ∪ U') f := (h.and k).mono fun _ h x m => m.elim (h.1 x) (h.2 x)
theorem Under.image (h : Under U f) : Under (f '' U) id := Eventually.mono h fun _ h => Set.forall_mem_image.2 h
theorem under_pi [Fintype α] {f : S → α → E} : Under U f ↔ ∀ j, Under U (f · j) :=
  ⟨fun h j => Eventually.mono h fun _ h x m => (norm_le_pi_norm _ j).trans (h x m), fun h =>
    ((near_one one_pos).and (eventually_all.2 h)).mono fun _ h x m => (pi_norm_le_iff_of_nonneg h.1.1.le).2 (h.2 · x m)⟩
variable [IsUltrametricDist E]
theorem Under.add (h : Under U f) (k : Under U g) : Under U fun x => f x + g x :=
  (h.and k).mono fun _ h x m => (norm_add_le_max ..).trans (max_le (h.1 x m) (h.2 x m))
theorem Under.sum [Fintype α] {f : α → S → E} (h : ∀ j, Under U (f j)) : Under U fun x => ∑ j, f j x :=
  ((near_one one_pos).and (eventually_all.2 h)).mono fun _ h x m => norm_sum_le_of_forall_le_of_nonneg h.1.1.le fun j _ => h.2 j x m
end

variable [SteinbergRankThree.Datum] {ι κ μ : Type} [Fintype ι] [Fintype κ] {k : ℕ} {ε : ℝ} {U : Set (Pt ι)} {x y : Pt ι} {a : ι → ℚ_[ℓ]}

theorem one_lt_p : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt
theorem p_pos : (0 : ℝ) < ℓ := one_pos.trans one_lt_p

theorem Under.smul {S} {U : Set S} {f : S → Roots ℂ_[ℓ]} (h : Under U f) (c : ℚ_[ℓ]) : Under U (c • f ·) :=
  let ⟨_, l, h⟩ := h.out; (eventually_smul_bdd ℂ_[ℓ] l.2 c).mono fun _ k x m => k _ (h x m)
theorem under_apply {S} {U : Set S} {f : S → Roots ℂ_[ℓ]} {c} : Under U (f · c - 1) ↔ Under U (c • f ·) :=
  eventually_congr ((near_one (inv_lt_one_of_one_lt₀ one_lt_p)).mono fun _ l => forall₂_congr fun _ _ => apply_le_iff l.1.le)

def lin (B : Matrix μ ι ℚ_[ℓ]) : Pt ι →ₗ[ℚ_[ℓ]] Pt μ := .pi fun i => ∑ k, B i k • .proj k
theorem lin_apply (B : Matrix μ ι ℚ_[ℓ]) (x i) : lin B x i = ∑ k, B i k • x k := by simp [lin]
@[simp] theorem lin_one [DecidableEq ι] (x : Pt ι) : lin 1 x = x := funext fun i => by simp [lin_apply, Matrix.one_apply]
@[simp] theorem lin_smul (c : ℚ_[ℓ]) (B : Matrix μ ι ℚ_[ℓ]) (x) : lin (c • B) x = c • lin B x := funext fun i => by simp [lin_apply, Finset.smul_sum, mul_smul]
theorem lin_mul (A : Matrix μ κ ℚ_[ℓ]) (B : Matrix κ ι ℚ_[ℓ]) (x) : lin (A * B) x = lin A (lin B x) := funext fun i => by
  simp only [lin_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

abbrev Bdd (U : Set (Pt ι)) := Under U id
theorem bdd_single (x : Pt ι) : Bdd {x} := .of_le (pt_lt_one x) (by simp)
theorem bdd_lin (h : Bdd U) (B : Matrix κ ι ℚ_[ℓ]) : Bdd (lin B '' U) :=
  Under.image (under_pi.2 fun i => by simpa only [lin_apply, id] using Under.sum fun k => (under_pi.1 h k).smul (B i k))
theorem bdd_iff (k) : Bdd U ↔ Under U (coordAt k) := under_pi.trans <| .trans (forall_congr' fun j => .trans
  ⟨(·.smul _), fun h => by simpa [smul_smul, p_ne] using h.smul ((ℓ : ℚ_[ℓ]) ^ k)⟩ (under_apply (f := fun x : Pt ι => x j)).symm) under_pi.symm

theorem chr_eq (a) (x : Pt ι) : chr a x = (∑ j, a j • x j) 1 := by simp [chr]
theorem chr_add (a b) (x : Pt ι) : chr (a + b) x = chr a x * chr b x := by simp [chr, apply_add, Finset.prod_mul_distrib]
theorem chr_neg (a) (x : Pt ι) : chr (-a) x = (chr a x)⁻¹ := by simp [chr, apply_neg]
theorem chr_add_pt (a) (x y : Pt ι) : chr a (x + y) = chr a x * chr a y := by simp [chr, Finset.prod_mul_distrib]
@[simp] theorem chr_zero (x : Pt ι) : chr 0 x = 1 := by simp [chr]
@[simp] theorem chr_zero_pt (a) : chr a (0 : Pt ι) = 1 := by simp [chr]
@[simp] theorem norm_chr (a) (x : Pt ι) : ‖chr a x‖ = 1 := by simp [chr]
@[simp] theorem chr_ne_zero (a) (x : Pt ι) : chr a x ≠ 0 := norm_ne_zero_iff.1 (by simp)
@[simp] theorem chr_single [DecidableEq ι] (j c) (x : Pt ι) : chr (Pi.single j c) x = x j c := (Fintype.prod_eq_single j fun i z => by simp [z]).trans (by simp)
theorem chr_lin (a) (B : Matrix κ ι ℚ_[ℓ]) (x) : chr a (lin B x) = chr (a ᵥ* B) x := by
  simp only [chr_eq, lin_apply, vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]; rw [Finset.sum_comm]

theorem coordAt_lt (k) (x : Pt ι) : ‖coordAt k x‖ < 1 := (pi_norm_lt_iff one_pos).2 fun _ => norm_apply_sub_one_lt ..
@[simp] theorem coordAt_zero (k) : coordAt k (0 : Pt μ) = 0 := by ext; simp [coordAt]
theorem coordAt_eq (k) (x : Pt μ) : coordAt k x = coordAt 0 ((ℓ : ℚ_[ℓ])⁻¹ ^ k • x) := by ext; simp [coordAt]
theorem exists_coordAt (k) {t : ι → ℂ_[ℓ]} (l : ‖t‖ < 1) : ∃ x, coordAt k x = t := by
  choose x e using fun j => exists_apply_one (c := t j + 1) (by simpa using (norm_le_pi_norm t j).trans_lt l)
  exact ⟨(ℓ : ℚ_[ℓ]) ^ k • x, by ext; simp [coordAt, p_ne, e]⟩

variable (ι) in
def lev (k : ℕ) : AddSubgroup (ι → ℚ_[ℓ]) where
  carrier := {a | ‖a‖ ≤ (ℓ : ℝ) ^ k}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := (norm_add_le_max ..).trans (max_le a b)
theorem mem_lev : a ∈ lev ι k ↔ ∀ j, ‖a j‖ ≤ (ℓ : ℝ) ^ k := pi_norm_le_iff_of_nonneg (by positivity)
theorem lev_mono : Monotone (lev ι) := fun _ _ l _ h => le_trans h (pow_le_pow_right₀ one_lt_p.le l)
theorem eventually_le_pow (r : ℝ) : ∀ᶠ k in atTop, r ≤ (ℓ : ℝ) ^ k := (tendsto_pow_atTop_atTop_of_one_lt one_lt_p).eventually_ge_atTop r
theorem vecMul_lev {B : Matrix ι κ ℚ_[ℓ]} {m : ℕ} (h : ∀ i j, ‖B i j‖ ≤ (ℓ : ℝ) ^ m) (l : a ∈ lev ι k) : a ᵥ* B ∈ lev κ (k + m) :=
  mem_lev.2 fun j => sum_le (by positivity) fun i _ => pow_add (ℓ : ℝ) k m ▸ norm_mul_le_of_le (mem_lev.1 l i) (h i j)

inductive Ana (𝔞 : AddSubgroup (ι → ℚ_[ℓ])) : (Pt ι → ℂ_[ℓ]) → Prop
  | char {c a} : ‖c‖ ≤ 1 → a ∈ 𝔞 → Ana 𝔞 fun x => c * chr a x
  | add {f g} : Ana 𝔞 f → Ana 𝔞 g → Ana 𝔞 (f + g)
  | lim {f : Pt ι → ℂ_[ℓ]} (g : ∀ U : Set (Pt ι), Bdd U → ∀ ε > (0 : ℝ), Pt ι → ℂ_[ℓ]) : (∀ U b ε p, Ana 𝔞 (g U b ε p)) → (∀ U b ε p, ∀ x ∈ U, ‖f x - g U b ε p x‖ ≤ ε) → Ana 𝔞 f

variable {𝔞 𝔟 : AddSubgroup (ι → ℚ_[ℓ])} {f g : Pt ι → ℂ_[ℓ]}

def Approx (P : (Pt ι → ℂ_[ℓ]) → Prop) (f : Pt ι → ℂ_[ℓ]) : Prop := ∀ U, Bdd U → ∀ ε > 0, ∃ g, P g ∧ ∀ x ∈ U, ‖f x - g x‖ ≤ ε

theorem Ana.of_near (h : Approx (Ana 𝔞) f) : Ana 𝔞 f := by choose g a b using h; exact .lim g a b
theorem Ana.le (h : Ana 𝔞 f) (x) : ‖f x‖ ≤ 1 := by
  induction h with
  | char l => simpa
  | add _ _ a b => exact unitBallSubring₈.add_mem a b
  | lim g _ h k => exact le_of_near (h _ (bdd_single x) 1 one_pos x rfl) (k ..)
theorem Ana.mul_of (h : Ana 𝔞 f) (l : ∀ x, ‖g x‖ ≤ 1) (k : ∀ c a, ‖c‖ ≤ 1 → a ∈ 𝔞 → Ana 𝔞 (g * fun x => c * chr a x)) : Ana 𝔞 (f * g) := by
  induction h with
  | char a b => exact mul_comm g _ ▸ k _ _ a b
  | add _ _ a b => exact add_mul _ _ g ▸ a.add b
  | lim _ _ h k => exact .lim _ k fun U b ε p x m => by simpa [sub_mul] using norm_mul_le_of_le (h U b ε p x m) (l x)

variable (𝔞) in
def characterClosureSubring : Subring (Pt ι → ℂ_[ℓ]) :=
  have mul {f g} (a : Ana 𝔞 f) (b : Ana 𝔞 g) : Ana 𝔞 (f * g) := a.mul_of b.le fun _ _ u v => b.mul_of (Ana.char u v).le fun _ _ s t => by
    convert Ana.char (unitBallSubring₈.mul_mem u s) (add_mem v t) using 2; simp only [Pi.mul_apply, chr_add]; ring
  have const {c} (h : c ∈ unitBallSubring₈) : Ana 𝔞 fun _ => c := by simpa using Ana.char h 𝔞.zero_mem
  { carrier := {f | Ana 𝔞 f}, mul_mem' := mul, add_mem' := .add, one_mem' := const (one_mem _), zero_mem' := const (zero_mem _)
    neg_mem' {f} h := neg_one_mul f ▸ mul (const (neg_mem (one_mem _))) h }

namespace characterClosureSubring

theorem le (h : f ∈ characterClosureSubring 𝔞) (x) : ‖f x‖ ≤ 1 := Ana.le h x
theorem of_near (h : Approx (· ∈ characterClosureSubring 𝔞) f) : f ∈ characterClosureSubring 𝔞 := Ana.of_near h
theorem const {c} (h : ‖c‖ ≤ 1) : (fun _ => c) ∈ characterClosureSubring 𝔞 := by simpa using! Ana.char h 𝔞.zero_mem
protected theorem chr (h : a ∈ 𝔞) : chr a ∈ characterClosureSubring 𝔞 := by simpa using! Ana.char norm_one.le h
theorem mul (a : f ∈ characterClosureSubring 𝔞) (b : g ∈ characterClosureSubring 𝔞) : (fun x => f x * g x) ∈ characterClosureSubring 𝔞 := mul_mem a b
theorem sum {s : Finset μ} {f : μ → Pt ι → ℂ_[ℓ]} (h : ∀ j, f j ∈ characterClosureSubring 𝔞) : (fun x => ∑ j ∈ s, f j x) ∈ characterClosureSubring 𝔞 := Finset.sum_fn s f ▸ sum_mem fun j _ => h j
theorem prod {s : Finset μ} {f : μ → Pt ι → ℂ_[ℓ]} (h : ∀ j, f j ∈ characterClosureSubring 𝔞) : (fun x => ∏ j ∈ s, f j x) ∈ characterClosureSubring 𝔞 := Finset.prod_fn s f ▸ prod_mem fun j _ => h j

@[elab_as_elim] theorem induction {P : ∀ f, f ∈ characterClosureSubring 𝔞 → Prop} (char : ∀ c a (l : ‖c‖ ≤ 1) (m : a ∈ 𝔞), P (fun x => c * chr a x) (Ana.char l m))
    (add : ∀ f g a b, P f a → P g b → P (f + g) (add_mem a b)) (lim : ∀ f a, Approx (fun g => ∃ b, P g b) f → P f a) (h : f ∈ characterClosureSubring 𝔞) : P f h := by
  induction h with
  | char a b => exact char _ _ a b
  | add _ _ a b => exact add _ _ _ _ a b
  | lim g _ h k => exact lim _ _ fun U b ε p => ⟨_, ⟨_, k U b ε p⟩, h U b ε p⟩

theorem comp (h : f ∈ characterClosureSubring 𝔞) {B : Matrix ι κ ℚ_[ℓ]} {𝔠} (l : ∀ a ∈ 𝔞, a ᵥ* B ∈ 𝔠) : (fun x => f (lin B x)) ∈ characterClosureSubring 𝔠 := by
  induction h using induction with
  | char c a u m => simpa only [chr_lin] using mul (const u) (characterClosureSubring.chr (l a m))
  | add _ _ _ _ a b => exact add_mem a b
  | lim f _ h => exact of_near fun U b ε p => let ⟨g, ⟨_, m⟩, n⟩ := h _ (bdd_lin b B) ε p; ⟨_, m, fun x m => n _ ⟨x, m, rfl⟩⟩
theorem mono (h : f ∈ characterClosureSubring 𝔞) (l : 𝔞 ≤ 𝔟) : f ∈ characterClosureSubring 𝔟 := by classical simpa using comp h (B := 1) (𝔠 := 𝔟) (by simpa)
theorem up {m} (h : f ∈ characterClosureSubring (lev ι k)) (l : k ≤ m) : f ∈ characterClosureSubring (lev ι m) := mono h (lev_mono l)
theorem level (h : f ∈ characterClosureSubring (lev ι 0)) {B : Matrix ι κ ℚ_[ℓ]} (l : ∀ i j, ‖B i j‖ ≤ (ℓ : ℝ) ^ k) : (fun x => f (lin B x)) ∈ characterClosureSubring (lev κ k) :=
  comp h fun _ m => by simpa using vecMul_lev l m

theorem under (h : f ∈ characterClosureSubring 𝔞) (b : Bdd U) : Under U (f · - f 0) := by
  induction h using induction with
  | char c a u m =>
    refine Eventually.mono (under_apply.2 ((Under.sum fun j => (under_pi.1 b j).smul (a j)).smul 1)) fun r h x m => ?_
    simpa [chr_eq, mul_sub] using norm_mul_le_of_le u (h x m)
  | add _ _ _ _ a b => simpa [add_sub_add_comm] using a.add b
  | lim f _ h =>
    obtain ⟨g, ⟨_, m⟩, n⟩ := h _ (b.union (bdd_single 0)) _ one_half_pos
    simpa using ((Under.of_le one_half_lt_one fun x m => n x (.inl m)).add m).add
      (.of_le one_half_lt_one fun _ _ => (norm_sub_rev ..).trans_le (n 0 (.inr rfl)))
theorem near (h : f ∈ characterClosureSubring 𝔞) (x) : ‖f x - f 0‖ < 1 := let ⟨_, l, h⟩ := (under h (bdd_single x)).out; (h x rfl).trans_lt l.2
theorem norm_eq (h : f ∈ characterClosureSubring 𝔞) (u : ‖f 0‖ = 1) (x) : ‖f x‖ = 1 := by
  simpa [u, (near h x).le] using norm_add_eq_max_of_norm_ne_norm (x := f x - f 0) (y := f 0) (u ▸ near h x).ne

theorem exists_trunc {t : Pt ι → κ → ℂ_[ℓ]} (h : ∀ j, (t · j) ∈ characterClosureSubring 𝔞) (z : t 0 = 0) {F} (m : F ∈ integral κ) (b : Bdd U) (p : 0 < ε) :
    ∃ q : MvPolynomial κ ℂ_[ℓ], ↑q ∈ integral κ ∧ ∀ x ∈ U, ‖ev F (t x) - q.eval (t x)‖ ≤ ε := by
  obtain ⟨r, l, u⟩ := (under_pi (f := t).2 fun j => by simpa [z] using under (h j) b).out
  obtain ⟨N, n⟩ := exists_pow_lt_of_lt_one p l.2
  obtain ⟨q, i, d⟩ := LocalThetaSections.exists_trunc m N
  refine ⟨q, i, fun x o => ?_⟩
  grw [← ev_coe, ← ev_sub (bdd m) (bdd i) ((u x o).trans_lt l.2), ev_deep (sub_mem m i) ((u x o).trans l.2.le) d, u x o, n]

protected theorem ev {t : Pt ι → κ → ℂ_[ℓ]} (h : ∀ j, (t · j) ∈ characterClosureSubring 𝔞) (z : t 0 = 0) {F} (m : F ∈ integral κ) : (fun x => ev F (t x)) ∈ characterClosureSubring 𝔞 := of_near fun U b ε p => by
  obtain ⟨q, i, n⟩ := exists_trunc h z m b p
  refine ⟨_, ?_, n⟩
  simp only [MvPolynomial.eval_eq']
  exact sum fun d => mul (const (i d)) (prod fun j => pow_mem (h j) _)

theorem inv (h : f ∈ characterClosureSubring 𝔞) (u : ‖f 0‖ = 1) : (fun x => (f x)⁻¹) ∈ characterClosureSubring 𝔞 := of_near fun U b ε p => by
  obtain ⟨r, l, v⟩ := (under h b).out
  obtain ⟨N, n⟩ := exists_pow_lt_of_lt_one p l.2
  have c : (fun _ => (f 0)⁻¹) ∈ characterClosureSubring 𝔞 := const (by simp [u])
  have z (x) : f x ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_eq h u])
  refine ⟨fun x => (f 0)⁻¹ * ∑ j ∈ .range N, ((f 0 - f x) * (f 0)⁻¹) ^ j, mul c (sum fun j => pow_mem (mul (sub_mem (const u.le) h) c) j), fun x m => ?_⟩
  have : (f x)⁻¹ - (f 0)⁻¹ * ∑ j ∈ .range N, ((f 0 - f x) * (f 0)⁻¹) ^ j = (f x)⁻¹ * ((f 0 - f x) * (f 0)⁻¹) ^ N := by
    rw [← eq_sub_iff_add_eq.1 (geom_sum_mul _ N)]
    generalize ∑ j ∈ .range N, ((f 0 - f x) * (f 0)⁻¹) ^ j = s
    field_simp [z]; ring
  simp only [this, norm_mul, norm_inv, norm_pow, norm_eq h u, inv_one, one_mul, mul_one]
  grw [norm_sub_rev, v x m, n]

theorem exists_poly (h : f ∈ characterClosureSubring (lev ι k)) : Approx (· ∈ polys ι k) f := fun U b ε p => by
  induction h using induction with
  | char c a u m => exact ⟨c • chr a, (polys ι k).smul_mem (Algebra.subset_adjoin ⟨a, m, rfl⟩) c, by simp [p.le]⟩
  | add _ _ _ _ a b =>
    obtain ⟨_, a, h⟩ := a; obtain ⟨_, b, k⟩ := b
    exact ⟨_, add_mem a b, fun x m => by simpa [add_sub_add_comm] using (norm_add_le_max ..).trans (max_le (h x m) (k x m))⟩
  | lim f _ h => obtain ⟨_, ⟨_, g, m, u⟩, v⟩ := h U b ε p; exact ⟨g, m, fun x m => near_trans (v x m) (u x m)⟩

theorem coord (k) (j : ι) : (coordAt k · j) ∈ characterClosureSubring (lev ι k) := by
  classical
  convert sub_mem (characterClosureSubring.chr (𝔞 := lev ι k) (a := Pi.single j ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) (show ‖_‖ ≤ _ by simp [Pi.norm_single])) (one_mem _) using 1
  ext; simp [coordAt]

end characterClosureSubring

theorem isSeries_of_near (h : Approx (IsSeries (coordAt k)) f) : IsSeries (coordAt k) f := by
  choose g s near using fun n : ℕ => h {x | ‖coordAt k x‖ ≤ max (1 / 2) (1 - (1 / 2) ^ n)}
    ((bdd_iff k).2 (.of_le (max_lt one_half_lt_one (sub_lt_self _ (by positivity))) fun _ => id)) ((1 / 2) ^ n) (by positivity)
  choose G i s using s
  have e (n x) : ev (G n) (coordAt k x) = g n x := (s n x).tsum_eq
  have c (d : ι →₀ ℕ) : CauchySeq (G · d) := cauchySeq_of_le_geometric (1 / 2) (∏ j, (1 / 2) ^ d j)⁻¹ one_half_lt_one fun n => by
    rw [dist_eq_norm, le_inv_mul_iff₀' (by positivity)]
    refine coeff_le (sub_mem (bdd (i n)) (bdd (i (n + 1)))) (fun _ => one_half_pos) (fun _ => one_half_lt_one.le) (fun t l => ?_) d
    replace l := (pi_norm_lt_iff one_half_pos).2 l
    obtain ⟨x, rfl⟩ := exists_coordAt k (l.trans one_half_lt_one)
    rw [ev_sub (bdd (i _)) (bdd (i _)) (coordAt_lt k x), e, e]
    exact near_trans ((norm_sub_rev ..).trans_le (near n x (le_max_of_le_left l.le)))
      ((near _ x (le_max_of_le_left l.le)).trans (pow_le_pow_of_le_one one_half_pos.le one_half_lt_one.le n.le_succ))
  choose F t using fun d => cauchySeq_tendsto_of_complete (c d)
  obtain ⟨m, t⟩ := tendsto_ev (F := F) (G := G) i t
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) one_half_pos.le one_half_lt_one
  refine ⟨F, m, fun x => ?_⟩
  suffices f x = ev F (coordAt k x) from this ▸ hasSum_ev (bdd m) (coordAt_lt k x)
  refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z)) (t _ (coordAt_lt k x))
  filter_upwards [z.eventually_le_const (sub_pos.2 (coordAt_lt k x))] with n l
  rw [e, norm_sub_rev]; exact near n x (le_max_of_le_right (le_sub_comm.1 l))

theorem isSeries_iff {τ : Pt ι → ι → ℂ_[ℓ]} (l : ∀ x, ‖τ x‖ < 1) : IsSeries τ f ↔ ∃ F ∈ integral ι, ∀ x, ev F (τ x) = f x :=
  ⟨fun ⟨F, i, h⟩ => ⟨F, i, fun x => (h x).tsum_eq⟩, fun ⟨F, i, h⟩ => ⟨F, i, fun x => h x ▸ hasSum_ev (bdd i) (l x)⟩⟩

theorem mem_closure_nat (h : ∀ j, ‖a j‖ ≤ 1) : a ∈ closure (Set.range fun (u : ι → ℕ) j => (u j : ℚ_[ℓ])) :=
  map_mem_closure (f := fun (z : ι → ℤ_[ℓ]) j => (z j).1) (by fun_prop) (DenseRange.piMap (fun _ => PadicInt.denseRange_natCast) fun j => ⟨a j, h j⟩)
    (by rintro _ ⟨u, rfl⟩; exact ⟨u, by ext; simp⟩)

theorem eventually_chr (b : Bdd U) (p : 0 < ε) (a : ι → ℚ_[ℓ]) : ∀ᶠ c in 𝓝 a, ∀ x ∈ U, ‖chr a x - chr c x‖ ≤ ε := by
  obtain ⟨r, l, u⟩ := b.out
  obtain ⟨δ, q, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_value ℂ_[ℓ] 1).eventually_le_const p)
  obtain ⟨k, s⟩ := (eventually_smul_le ℂ_[ℓ] l.2 q).exists
  filter_upwards [Metric.closedBall_mem_nhds a (norm_pos_iff.2 (pow_ne_zero k p_ne))] with c n x m
  rw [chr_eq, chr_eq, ← norm_sub_apply, ← Finset.sum_sub_distrib]
  refine h (mem_closedBall_zero_iff.2 (sum_le q.le fun j _ => ?_))
  rw [← sub_smul, ← div_mul_cancel₀ (a j - c j) (pow_ne_zero k p_ne), mul_smul]
  refine (smul_le ?_ _).trans (s _ ((norm_le_pi_norm x j).trans (u x m)))
  rw [norm_div]; exact div_le_one_of_le₀ ((norm_le_pi_norm (a - c) j).trans (mem_closedBall_iff_norm'.1 n)) (norm_nonneg _)

theorem characterClosureSubring.isSeries (h : f ∈ characterClosureSubring (lev ι k)) : IsSeries (coordAt k) f := by
  induction h using characterClosureSubring.induction with
  | char c a u m =>
    refine isSeries_of_near fun U b ε p => ?_
    have t : Tendsto (fun z : ι → ℚ_[ℓ] => (ℓ : ℚ_[ℓ])⁻¹ ^ k • z) (𝓝 ((ℓ : ℚ_[ℓ]) ^ k • a)) (𝓝 a) :=
      (continuous_const_smul _).tendsto' _ _ (by simp [smul_smul, p_ne])
    obtain ⟨_, n, e, rfl⟩ := mem_closure_iff_nhds.1 (mem_closure_nat fun j => by
      simpa [inv_mul_le_one₀ (pow_pos p_pos k)] using mem_lev.1 m j) _ (t (eventually_chr b p a))
    let q : MvPolynomial ι ℂ_[ℓ] := ∏ j, (.X j + 1) ^ e j
    have i : MvPolynomial.coeToMvPowerSeries.ringHom q ∈ integral ι := by
      rw [map_prod]; exact prod_mem fun j _ => by simpa using pow_mem (add_mem (X_within j) (one_mem (integral ι))) (e j)
    refine ⟨_, (isSeries_iff (coordAt_lt k)).2 ⟨_, smul_within u i, fun _ => rfl⟩, fun x m => ?_⟩
    simpa [-map_prod, q, MvPolynomial.eval_prod, coordAt, mul_sub, chr, mul_comm _ (e _ : ℚ_[ℓ]), apply_nat_mul] using norm_mul_le_of_le u (n x m)
  | add _ _ _ _ a b =>
    obtain ⟨F, a, h⟩ := a; obtain ⟨G, b, k⟩ := b
    exact ⟨F + G, fun d => unitBallSubring₈.add_mem (a d) (b d), fun x => by simpa [add_mul] using (h x).add (k x)⟩
  | lim f _ h => exact isSeries_of_near fun U b ε p => (h U b ε p).imp fun _ h => ⟨h.1.2, h.2⟩

theorem characterClosureSubring.exists_ev (h : f ∈ characterClosureSubring (lev ι k)) : ∃ F ∈ integral ι, ∀ x, ev F (coordAt k x) = f x := (isSeries_iff (coordAt_lt k)).1 (characterClosureSubring.isSeries h)
theorem _root_.SteinbergForms.Local.IsSeries.mem_characterClosureSubring (h : IsSeries (coordAt k) f) : f ∈ characterClosureSubring (lev ι k) :=
  let ⟨_, i, e⟩ := (isSeries_iff (coordAt_lt k)).1 h; funext e ▸ characterClosureSubring.ev (characterClosureSubring.coord k) (coordAt_zero k) i
theorem characterClosureSubring.periodic (h : f ∈ characterClosureSubring (lev ι k)) (e : coordAt k y = coordAt k x) : f y = f x := by
  obtain ⟨F, -, h⟩ := characterClosureSubring.exists_ev h; rw [← h, e, h]

end SteinbergForms.Local.LocalThetaSections
