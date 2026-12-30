import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Defs

noncomputable section

namespace FormsAsCovers.Near.Line
open Grand Grand.Variety GaussianFoundations.Laurent Finset
open Toric (lin)
open Chow (of)
variable {K E : Type} [OpField K] [AddCommGroup E] {d : ℕ} {A B A' B' : Val E → ℝ} {Q Q' : Val (E × ℚ) → ℝ} {s t : ℚ} {G : Val E} {υ c : ℝ}

@[simp] theorem pairVal_apply (φ) : pairVal G υ φ = G φ.1 + φ.2 * υ := rfl

@[simp] theorem pairVal_comp : (pairVal G υ).comp (.inl E ℚ) = G := by ext; simp

@[simp] theorem up_pairVal : up A (pairVal G υ) = A G := by simp [up]

@[simp] theorem band_pairVal_eq_max : band s t (pairVal G υ) = max (s * υ) (t * υ) := by simp [band]

@[fun_prop] theorem isPolytope_up (a : IsPolytope A) : IsPolytope (up A) := a.comp _

@[fun_prop] theorem isPolytope_line_band : IsPolytope (band (E := E) s t) := (Toric.isPolytope_lin _).sup (Toric.isPolytope_lin _)

theorem mixed_mono (Y : Numbers E d) (a : IsPolytope A) (b : IsPolytope B) (a' : IsPolytope A') (b' : IsPolytope B') (l : A ≤ A') (k : B ≤ B') (i j) :
    Y.num (of A ^ i * of B ^ j) ≤ Y.num (of A' ^ i * of B' ^ j) := by
  simpa using Y.prod_mono (s := (univ : Finset (Fin i ⊕ Fin j))) (F := Sum.elim (fun _ => A) fun _ => B) (F' := Sum.elim (fun _ => A') fun _ => B')
    (by simp [*]) (by simp [*]) (by simp [*])

theorem mixed_nonneg (Y : Numbers E d) (a : IsPolytope A) (b : IsPolytope B) {i j} (p : 0 < i + j) : 0 ≤ Y.num (of A ^ i * of B ^ j) := by
  simpa using Y.prod_nonneg (s := (univ : Finset (Fin i ⊕ Fin j))) (F := Sum.elim (fun _ => A) fun _ => B) (card_pos.1 (by simpa using p)) (by simp [*])

theorem num_add_pow (Y : Numbers E d) (x y : Chow E) (n) : Y.num ((x + y) ^ n) = ∑ j ∈ range (n + 1), n.choose j * Y.num (x ^ j * y ^ (n - j)) := by
  simp only [add_pow, map_sum, ← nsmul_eq_mul', map_nsmul, ← nsmul_eq_mul]

variable [Module ℚ E]

theorem exists_pairVal (G : Val (E × ℚ)) : ∃ G' υ, pairVal G' υ = G :=
  ⟨G.comp (.inl E ℚ), G (0, 1), AddMonoidHom.ext fun φ => by rw [pairVal_apply, ← Val.map_rat]; simp [← map_add]⟩

def Level (Q : Val (E × ℚ) → ℝ) (t : ℚ) : Prop := ∀ υ : ℝ, t * υ ≤ Q (pairVal 0 υ)

def slice (Q : Val (E × ℚ) → ℝ) (t : ℚ) (G : Val E) : ℝ := ⨅ υ : ℝ, Q (pairVal G υ) - t * υ

theorem Level.slice (h : Level Q t) (q : IsPolytope Q) : IsPolytope (slice Q t) ∧ ∀ G c, c ≤ slice Q t G ↔ ∀ υ, c + t * υ ≤ Q (pairVal G υ) := by
  classical
  obtain ⟨s, le, ge⟩ := isPolytope_iff.1 q
  let I := {p ∈ s ×ˢ s | p.1.2 ≤ t ∧ t ≤ p.2.2}
  have mean p (m : p ∈ I) : ∃ a b : ℚ, (0 : ℝ) ≤ a ∧ (0 : ℝ) ≤ b ∧ (a + b : ℝ) = 1 ∧ (a * p.1.2 + b * p.2.2 : ℝ) = t :=
    mod_cast (Icc_subset_segment (𝕜 := ℚ) (mem_filter.1 m).2 : ∃ a b : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * p.1.2 + b * p.2.2 = t)
  choose! a b pa pb one eq using mean
  have ne : I.Nonempty := by
    obtain ⟨⟨φ, m, e⟩, ψ, k, f⟩ := And.intro (ge (pairVal 0 (-1))) (ge (pairVal 0 1))
    exact ⟨(φ, ψ), mem_filter.2 ⟨mk_mem_product m k, by simpa using (h _).trans e.ge, by simpa using (h _).trans f.ge⟩⟩
  let A (G : Val E) := I.sup' ne fun p => G (a p • p.1.1 + b p • p.2.1)
  have key G c : c ≤ A G ↔ ∀ υ, c + t * υ ≤ Q (pairVal G υ) := by
    simp only [A, le_sup'_iff, map_add, Val.map_rat]
    refine ⟨fun ⟨p, m, l⟩ υ => ?_, fun l => ?_⟩
    · have k := mem_product.1 (mem_filter.1 m).1
      have x := mul_le_mul_of_nonneg_left (le _ k.1 (pairVal G υ)) (pa p m)
      have y := mul_le_mul_of_nonneg_left (le _ k.2 (pairVal G υ)) (pb p m)
      rw [pairVal_apply] at x y
      linear_combination l + x + y + Q (pairVal G υ) * one p m - υ * eq p m
    by_contra! n
    have mem {φ ψ} (m : φ ∈ s) (k : ψ ∈ s) (x : φ.2 ≤ t) (y : t ≤ ψ.2) : (φ, ψ) ∈ I := mem_filter.2 ⟨mk_mem_product m k, x, y⟩
    obtain ⟨υ, x, y⟩ := Finset.exists_between' (({φ ∈ s | φ.2 < t}).image fun φ => (G φ.1 - c) / (t - φ.2))
      (({φ ∈ s | t < φ.2}).image fun φ => (c - G φ.1) / (φ.2 - t)) <| by
      simp only [forall_mem_image, mem_filter]
      rintro φ ⟨m, x⟩ ψ ⟨k, y⟩
      have i := mem m k x.le y.le
      have n := n _ i; have e := eq _ i; have o := eq_sub_of_add_eq (one _ i)
      have p : (0 : ℝ) < ψ.2 - φ.2 := by simpa using x.trans y
      rw [div_lt_div_iff₀ (by simpa) (by simpa), ← e]
      rw [o] at n ⊢
      linarith [mul_lt_mul_of_pos_left n p]
    simp only [forall_mem_image, mem_filter] at x y
    obtain ⟨φ, m, e⟩ := ge (pairVal G υ)
    replace l := (l υ).trans e.ge
    rw [pairVal_apply] at l
    obtain k | k | k := lt_trichotomy φ.2 t
    · linarith [(div_lt_iff₀ (by simpa)).1 (x ⟨m, k⟩)]
    · have i := mem m m k.le k.ge
      have := n _ i
      rw [← add_mul, one _ i] at this; rw [k] at l; linarith
    · linarith [(lt_div_iff₀ (by simpa)).1 (y ⟨m, k⟩)]
  rw [show Line.slice Q t = A from funext fun G => IsGLB.ciInf_eq (isGLB_iff_le_iff.2 fun c => by simp [key, lowerBounds, le_sub_iff_add_le])]
  exact ⟨IsPolytope.fun_finsetSup' ne fun _ _ => isPolytope_unit _, key⟩

theorem Level.le (h : Level Q t) (q : IsPolytope Q) (G υ) : Line.slice Q t G + t * υ ≤ Q (pairVal G υ) := ((h.slice q).2 G _).1 le_rfl υ

theorem vol_mono (X : Variety K E d) : Monotone X.vol := fun _ _ l => ENNReal.toReal_mono (QuaternionForms.Rk_ne_top (X.fg_Γ _) _) (QuaternionForms.Rk.mono_left (X.Γ_mono l))

theorem vol_add_le (X : Variety K E (d + 1)) (a : IsPolytope A) (b : IsPolytope B) (p : 0 ≤ t) (l : t ≤ 1) :
    X.vol ((t : ℝ) • B + A) ≤ X.vol A + t * X.vol (B + A) := by
  rw [X.vol_eq ((b.ratCast_smul p).add a), X.vol_eq a, X.vol_eq (b.add a), Chow.of_add (b.ratCast_smul p).toric a.toric, Chow.of_add b.toric a.toric,
    Chow.of_ratCast_smul b.toric, num_add_pow, num_add_pow, mul_div_assoc', ← add_div, mul_sum, sum_range_succ', sum_range_succ' _ (d + 1), add_left_comm]
  have pos j := mixed_nonneg X.numbers b a (i := j) (j := d + 1 - j) (by omega)
  replace p : (0 : ℝ) ≤ t := mod_cast p
  gcongr (∑ j ∈ _, ?_ + ?_) / _ with j
  · rw [smul_pow, smul_mul_assoc, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one p (mod_cast l) (by simp)) (mul_nonneg (by positivity) (pos _))
  · simpa using mul_nonneg p (pos 0)

namespace Cylinder
variable {X : Variety K E d} (C : Cylinder X)

theorem num_box (a : IsPolytope A) (l : s ≤ t) : C.Y.numbers.num ((of (up A) + of (band s t)) ^ (d + 1)) = (d + 1) * ((t - s) * X.numbers.num (of A ^ d)) := by
  have := C.vol a l
  rw [C.Y.vol_eq (by fun_prop), X.vol_eq a, Chow.of_add (isPolytope_up a).toric isPolytope_line_band.toric, div_eq_iff (by positivity), Nat.factorial_succ] at this
  rw [this]; push_cast; field_simp

theorem num_up_pow (a : IsPolytope A) : C.Y.numbers.num (of (up A) ^ (d + 1)) = 0 := by
  simpa [band, Prod.mk_zero_zero] using C.num_box a (le_refl 0)

theorem num_map (x) : C.Y.numbers.num (Chow.map (.inl E ℚ) x) = 0 := by
  simpa using congr($(Numbers.eq_smul (Y := C.Y.numbers.comap (.inl E ℚ)) (Z := C.Y.numbers.comap (.inl E ℚ)) (c := 0) fun A a => by
    simpa [Chow.map_of _ a.toric] using! C.num_up_pow a) x)

theorem num_point {ι : Type} [Fintype ι] (e : Fintype.card ι = d) {A : ι → Val E → ℝ} (a : ∀ i, IsPolytope (A i)) :
    C.Y.numbers.num (of (band 0 1) * ∏ i, of (up (A i))) = X.numbers.num (∏ i, of (A i)) := by
  have pow {A} (a : IsPolytope A) : C.Y.numbers.num (of (band 0 1) * of (up A) ^ d) = X.numbers.num (of A ^ d) := by
    have sq : of (band (E := E) 0 1) ^ 2 = 0 := by convert Chow.of_posPart_sq ((0, 1) : E × ℚ); simp [band, Prod.mk_zero_zero, max_comm]
    have e (n : ℕ) : (of (up A) + of (band 0 1)) ^ (n + 1) = of (up A) ^ (n + 1) + (n + 1) • (of (band 0 1) * of (up A) ^ n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih]; simp only [nsmul_eq_mul]; push_cast; linear_combination (n + 1) * of (up A) ^ n * sq
    have := C.num_box a zero_le_one
    rw [e, map_add, C.num_up_pow a, map_nsmul] at this
    simpa [Nat.cast_add_one_ne_zero] using this
  have := Toric.map_prod_eq (C.Y.numbers.num ∘ₗ .mulLeft ℝ (of (band 0 1)) ∘ₗ (Chow.map (.inl E ℚ)).toLinearMap) univ a
  have p (t : Finset ι) : IsPolytope (∑ i ∈ t, A i) := .sum fun _ _ => a _
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_prod, map_pow, Chow.map_of _ (a _).toric, Chow.map_of _ (p _).toric] at this
  rw [Toric.map_prod_eq X.numbers.num univ a]
  exact this.trans (sum_congr rfl fun t _ => by rw [card_univ, e, ← pow (p t)]; rfl)

theorem num_slope {D} (toric : IsToric D) (b' : IsPolytope B') (l : |D - (t : ℝ) • band 0 1| ≤ up B') (a : IsPolytope A) (b : IsPolytope B) {i j} (e : i + j = d) :
    C.Y.numbers.num (of D * (of (up A) ^ i * of (up B) ^ j)) = t * X.numbers.num (of A ^ i * of B ^ j) := by
  let F : Fin i ⊕ Fin j → Val E → ℝ := Sum.elim (fun _ => A) fun _ => B
  have p : ∀ i, IsPolytope (F i) := by simp [F, a, b]
  have z : C.Y.numbers.num (of (up B') * ∏ i, of (up (F i))) = 0 := by
    simpa only [map_mul, map_prod, Chow.map_of _ (p _).toric, Chow.map_of _ b'.toric] using! C.num_map (of B' * ∏ i, of (F i))
  have u := (isPolytope_line_band (E := E) (s := 0) (t := 1)).toric
  have x := C.Y.numbers.mul_prod_mono (s := univ) (toric.sub (u.ratCast_smul t)) (isPolytope_up b').toric ((le_abs_self _).trans l) fun i _ => isPolytope_up (p i)
  have y := C.Y.numbers.mul_prod_mono (s := univ) (toric.sub (u.ratCast_smul t)).neg (isPolytope_up b').toric ((neg_le_abs _).trans l) fun i _ => isPolytope_up (p i)
  rw [Chow.of_neg, neg_mul, map_neg, z, neg_nonpos] at y
  have := (x.trans z.le).antisymm y
  rw [Chow.of_sub toric (u.ratCast_smul t), Chow.of_ratCast_smul u, sub_mul, map_sub, smul_mul_assoc, map_smul, C.num_point (by simpa) p, sub_eq_zero] at this
  simpa [F] using this

theorem num_stack {A : ℕ → Val E → ℝ} {h : ℚ} (pos : 0 ≤ h) {ℓ : ℕ → Val (E × ℚ) → ℝ} (eq : ∀ i, ℓ i = up (A i) + lin (0, s + i * h)) (k : ℕ)
    (a : ∀ i ≤ k, IsPolytope (A i)) (conc : ∀ i, i + 2 ≤ k → ∀ G, A i G + A (i + 2) G ≤ 2 * A (i + 1) G) : IsPolytope (partialSups ℓ k) ∧
    C.Y.numbers.num (of (partialSups ℓ k) ^ (d + 1)) = ∑ i ∈ range k, h * ∑ j ∈ range (d + 1), X.numbers.num (of (A (i + 1)) ^ j * of (A i) ^ (d - j)) := by
  have cl {i} (a : IsPolytope (A i)) : IsPolytope (ℓ i) ∧ of (ℓ i) = of (up (A i)) := eq i ▸ ⟨by fun_prop, Chow.of_add_unit (isPolytope_up a).toric _⟩
  have top i (l : i < k) G (m : ℓ i G < ℓ (i + 1) G) : partialSups ℓ i G = ℓ i G := by
    induction i with
    | zero => simp
    | succ i ih =>
      have : ℓ i G < ℓ (i + 1) G := by obtain ⟨G, υ, rfl⟩ := exists_pairVal G; simp [eq] at m ⊢; linarith [conc i l G]
      rw [partialSups_add_one, Pi.sup_apply, ih (by omega) this, max_eq_right this.le]
  clear conc
  induction k with
  | zero => simp [cl (a 0 le_rfl), C.num_up_pow (a 0 le_rfl)]
  | succ k ih =>
    obtain ⟨p, e⟩ := ih (fun i l => a i (by omega)) fun i l => top i (by omega)
    have a₀ := a k (by omega); have a₁ := a _ le_rfl
    specialize top k (by omega)
    rw [partialSups_add_one, sum_range_succ, ← e, ← sub_eq_iff_eq_add', ← map_sub, ← geom_sum₂_mul, sum_mul, map_sum, mul_sum]
    have ge := le_partialSups ℓ k
    generalize partialSups ℓ k = R at p top ge
    have q := p.sup (cl a₁).1
    refine ⟨q, sum_congr rfl fun j m => ?_⟩
    have x := Chow.of_mul_congr (H := R ⊔ ℓ (k + 1) - R) q.toric (cl a₁).1.toric fun G => by dsimp only [Pi.sub_apply, Pi.sup_apply]; grind
    have y := Chow.of_mul_congr (H := R ⊔ ℓ (k + 1) - R) p.toric (cl a₀).1.toric fun G n => top G (by have := ge G; dsimp only [Pi.sub_apply, Pi.sup_apply] at n; grind)
    have pow {c s t : Chow (E × ℚ)} (h : s * c = t * c) (n : ℕ) : s ^ n * c = t ^ n * c := by
      obtain ⟨q, e⟩ := sub_dvd_pow_sub_pow s t n; linear_combination q * h + c * e
    rw [← Chow.of_sub q.toric p.toric, mul_assoc, pow y, mul_left_comm, pow x, (cl a₀).2, (cl a₁).2, mul_left_comm, ← mul_assoc, mul_comm]
    obtain ⟨B, b, -, l⟩ := (a₁.toric.sub a₀.toric).abs.exists_le
    refine C.num_slope (q.toric.sub p.toric) b (fun G => ?_) a₁ a₀ (by have := mem_range.1 m; omega)
    have e : max (R G) (ℓ (k + 1) G) - R G = max 0 (ℓ (k + 1) G - ℓ k G) := by have := ge G; have := top G; grind
    obtain ⟨G, υ, rfl⟩ := exists_pairVal G
    simp only [Pi.abs_apply, Pi.sub_apply, Pi.sup_apply, Pi.smul_apply, e, band_pairVal_eq_max, up_pairVal, smul_eq_mul, mul_max_of_nonneg _ _ (Rat.cast_nonneg (K := ℝ) |>.2 pos)]
    refine ((abs_max_sub_max_le_max ..).trans (max_le (by simp) (le_of_eq (congrArg _ ?_)))).trans (show |A (k + 1) G - A k G| ≤ _ from l G)
    simp [eq]; ring

theorem vol_le (q : IsPolytope Q) (q' : IsPolytope Q') {M : ℝ} (lev : ∀ t, Level Q' t → Level Q t ∧ |(t : ℝ)| ≤ M) (pos : 0 ≤ c)
    (h : ∀ s t, Level Q' s → Level Q' t → X.vol (slice Q' s ⊔ slice Q s + slice Q' t ⊔ slice Q t) ≤ X.vol (slice Q s + slice Q t) + c) :
    C.Y.vol Q' ≤ C.Y.vol Q + 2 * M * c := by
  obtain ⟨v, le, ge⟩ := isPolytope_iff.1 q'
  have ne : v.Nonempty := (ge 0).imp fun _ => And.left
  obtain ⟨⟨α, mα, low⟩, β, mβ, high⟩ := And.intro (v.exists_min_image Prod.snd ne) (v.exists_max_image Prod.snd ne)
  obtain ⟨δ, p, grid⟩ : ∃ δ > (0 : ℚ), ∀ φ ∈ v, ∃ i : ℕ, φ.2 = α.2 + i * δ := by
    have p : 0 < ∏ φ ∈ v, (φ.2 - α.2).den := prod_pos fun _ _ => Rat.den_pos _
    refine ⟨(↑(∏ φ ∈ v, (φ.2 - α.2).den))⁻¹, by positivity, fun φ m => ?_⟩
    obtain ⟨c, e⟩ := dvd_prod_of_mem (fun φ => (φ.2 - α.2).den) m
    obtain ⟨n, f⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (sub_nonneg.2 (low φ m)))
    refine ⟨n * c, eq_add_of_sub_eq' ((eq_mul_inv_iff_mul_eq₀ (by positivity)).2 ?_)⟩
    rw [e, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, f]; simp
  obtain ⟨k, e⟩ := grid β mβ
  have vertex φ (m : φ ∈ v) : Level Q' φ.2 := fun υ => by simpa using le φ m (pairVal 0 υ)
  have L' i (l : i ≤ k) : Level Q' (α.2 + i * δ) := fun υ => (le_total 0 υ).elim
    (fun z => le_trans (mul_le_mul_of_nonneg_right (Rat.cast_le.2 (by rw [e]; gcongr)) z) (vertex β mβ υ))
    fun z => le_trans (mul_le_mul_of_nonpos_right (Rat.cast_le.2 (le_add_of_nonneg_right (by positivity))) z) (vertex α mα υ)
  have L i l := (lev _ (L' i l)).1
  have stack {Q} (q : IsPolytope Q) (L : ∀ i ≤ k, Level Q (α.2 + i * δ)) := C.num_stack (s := α.2) (A := fun i => slice Q (α.2 + i * δ)) p.le (fun _ => rfl) k
    (fun i l => ((L i l).slice q).1) fun i l G => (div_le_iff₀' two_pos).1 <| (((L (i + 1) (by omega)).slice q).2 ..).2 fun υ => by
      have x := (L i (by omega)).le q G υ
      have y := (L _ l).le q G υ
      push_cast at x y ⊢; linarith
  obtain ⟨⟨r, n⟩, r', n'⟩ := And.intro (stack q L) (stack q' L')
  refine (vol_mono C.Y fun G => ?_).trans (((C.Y.vol_eq r').trans_le ?_).trans (add_le_add ((C.Y.vol_eq r).ge.trans (vol_mono C.Y ?_)) le_rfl))
  · obtain ⟨φ, m, f⟩ := ge G
    obtain ⟨i, g⟩ := grid φ m
    have l : i ≤ k := by simpa [g, e, p] using high φ m
    have top := le_partialSups_of_le (fun i : ℕ => up (slice Q' (α.2 + i * δ)) + lin ((0 : E), α.2 + i * δ)) l
    refine f.ge.trans (le_trans ?_ (top G))
    obtain ⟨G, υ, rfl⟩ := exists_pairVal G
    simpa [← g] using (((vertex φ m).slice q').2 G (G φ.1)).2 fun υ => le φ m (pairVal G υ)
  swap
  · refine partialSups_le _ _ _ fun i l G => ?_
    obtain ⟨G, υ, rfl⟩ := exists_pairVal G
    simpa using (L i l).le q G υ
  have len : k * (δ : ℝ) ≤ 2 * M := by
    have x := (lev _ (vertex α mα)).2; have y := (lev _ (vertex β mβ)).2
    rw [e] at y; push_cast at y; grind
  have step {s t} (x : Level Q' s) (y : Level Q' t) : ∑ j ∈ range (d + 1), X.numbers.num (of (slice Q' s) ^ j * of (slice Q' t) ^ (d - j)) ≤
      ∑ j ∈ range (d + 1), X.numbers.num (of (slice Q s) ^ j * of (slice Q t) ^ (d - j)) + c * (d + 1).factorial := by
    have a := ((lev _ x).1.slice q).1; have b := ((lev _ y).1.slice q).1
    have a' := (x.slice q').1.sup a; have b' := (y.slice q').1.sup b
    have := h s t x y
    rw [X.vol_eq (a'.add b'), X.vol_eq (a.add b), ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity), Chow.of_add a.toric b.toric,
      Chow.of_add a'.toric b'.toric, num_add_pow, num_add_pow, ← sum_sub_distrib] at this
    rw [← sub_le_iff_le_add', ← sum_sub_distrib]
    refine (sum_le_sum fun j m => ?_).trans (this.trans (by gcongr; simp))
    have u := mixed_mono X.numbers a b a' b' le_sup_right le_sup_right j (d - j)
    have w := mixed_mono X.numbers (x.slice q').1 (y.slice q').1 a' b' le_sup_left le_sup_left j (d - j)
    have o : (1 : ℝ) ≤ d.choose j := mod_cast Nat.choose_pos (by simpa [Nat.lt_succ_iff] using m)
    nlinarith only [u, w, o]
  grw [n, n', ← len, div_add' _ _ _ (by positivity)]
  gcongr ?_ / _
  refine (sum_le_sum fun i m => mul_le_mul_of_nonneg_left (step (L' (i + 1) (mem_range.1 m)) (L' i (mem_range.1 m).le)) (by positivity)).trans_eq ?_
  simp only [mul_add (δ : ℝ), sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_assoc]

end Cylinder

end FormsAsCovers.Near.Line
