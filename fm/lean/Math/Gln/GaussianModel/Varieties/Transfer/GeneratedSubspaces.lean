import Gln.GaussianModel.Varieties.Transfer.PolynomialBox
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial Filter Topology

def Rate (n : ℝ → ℕ) (c : ℝ) : Prop := Tendsto (fun u => n u / u) atTop (𝓝 c)

namespace Rate
variable {n n' : ℝ → ℕ} {c c' : ℝ}
theorem ceil (h : 0 ≤ c) : Rate (fun u => ⌈c * u⌉₊) c := tendsto_nat_ceil_mul_div_atTop h
theorem const (k : ℕ) : Rate (fun _ => k) 0 := tendsto_const_nhds.div_atTop tendsto_id
theorem add (h : Rate n c) (h' : Rate n' c') : Rate (fun u => n u + n' u) (c + c') := by simpa [Rate, add_div] using Tendsto.add h h'
theorem mul (k : ℕ) (h : Rate n c) : Rate (fun u => k * n u) (k * c) := by simpa [Rate, mul_div_assoc] using Tendsto.const_mul (k : ℝ) h
theorem sum {ι : Type} [Fintype ι] {n : ι → ℝ → ℕ} {c : ι → ℝ} (h : ∀ i, Rate (n i) (c i)) : Rate (fun u => ∑ i, n i u) (∑ i, c i) := by
  simpa [Rate, Finset.sum_div] using tendsto_finsetSum _ fun i _ => h i
theorem lt (h : Rate n c) (h' : Rate n' c') (l : c < c') : ∀ᶠ u in atTop, n u < n' u := by
  filter_upwards [Tendsto.eventually_lt h h' l, eventually_gt_atTop 0] with u l p using mod_cast (div_lt_div_iff_of_pos_right p).1 l
end Rate

macro "rate" : tactic => `(tactic| repeat with_reducible first
  | assumption | exact Rate.const _ | apply Rate.add | apply Rate.mul | apply Rate.ceil (by with_unfolding_all first | positivity | linarith))

macro "rates" : tactic => `(tactic| (apply Rate.lt; (focus rate); (focus rate)))

variable {𝒪 K L σ : Type} [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [DecidableEq L]

variable (𝒪) in
inductive Made : (ℝ → Submodule K (MvPolynomial L K)) → Prop
  | leaf (b : L → ℝ) (l : L) (β : 𝒪) (t : ℝ) : Made fun u => leaf K (fun l => ⌈b l * u⌉₊) l ((.X - .C (algebraMap 𝒪 K β)) ^ ⌈t * u⌉₊)
  | sup {Y Z} : Made Y → Made Z → Made fun u => Y u ⊔ Z u
  | inf {Y Z} : Made Y → Made Z → Made fun u => Y u ⊓ Z u

namespace Made
variable [Inhabited L] {ι : Type} [Finite ι] {Y : ι → ℝ → Submodule K (MvPolynomial L K)}

protected theorem box (b : L → ℝ) : Made 𝒪 fun u => box K fun l => ⌈b l * u⌉₊ := by
  convert leaf (K := K) b default (0 : 𝒪) 0
  exact left_eq_inf.2 fun G _ => by simp [remOn_apply]

protected theorem iSup (h : ∀ i, Made 𝒪 (Y i)) : Made 𝒪 fun u => ⨆ i, Y i u := by
  convert SupClosed.iSup_mem (s := {Y | Made 𝒪 Y}) (fun _ a _ b => sup a b) _ h using 0
  · simp [← iSup_apply]
  · convert Made.box (𝒪 := 𝒪) (K := K) (0 : L → ℝ) using 1
    exact iff_of_eq (congrArg _ (funext fun _ => (le_bot_iff.1 (box_le (by simp))).symm))

omit [Inhabited L] in
protected theorem iInf [Nonempty ι] (h : ∀ i, Made 𝒪 (Y i)) : Made 𝒪 fun u => ⨅ i, Y i u := by
  simpa [← iInf_apply] using InfClosed.iInf_mem_of_nonempty (s := {Y | Made 𝒪 Y}) (fun _ a _ b => inf a b) h

end Made

variable [Fintype σ] [DecidableEq σ] [CharZero K] {η : ℝ}

theorem pow_mem_sup {R : Type} [CommRing R] {I J : Ideal R} {a b c : R} {m n k : ℕ} (ha : a ^ m ∈ I) (hb : b ^ n ∈ J) (l : m + n < k) (e : a + b = c) : c ^ k ∈ I ⊔ J :=
  e ▸ Ideal.add_pow_mem_of_pow_mem_of_le _ (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hb) (by omega)

theorem mem_of_iSup {ι : Type} {Y : ι → Submodule K (MvPolynomial L K)} {I : Ideal (MvPolynomial L K)} {G} (m : G ∈ ⨆ i, Y i) (h : ∀ i, ∀ G ∈ Y i, G ∈ I) : G ∈ I :=
  iSup_le (a := I.restrictScalars K) h m

theorem sub_eval_pow_mem {R : Type} [CommRing R] (φ : MvPolynomial σ K →+* R) (f : MvPolynomial σ K) (a : σ → K) (n : ℕ) :
    φ (f - C (eval a f)) ^ (Fintype.card σ * n + 1) ∈ ⨆ l, Ideal.span {φ (X l - C (a l)) ^ n} := by
  have : f - C (eval a f) ∈ Ideal.span (.range fun l => X l - C (a l)) := by
    induction f using MvPolynomial.induction_on with
    | C => simp
    | add _ _ x y => convert add_mem x y using 1; simp; ring
    | mul_X f l x =>
      convert add_mem (Ideal.mul_mem_right (X l) _ x) (Ideal.mul_mem_left _ (C (eval a f)) (Ideal.subset_span ⟨l, rfl⟩)) using 1; simp; ring
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
  rw [← e, map_sum]
  refine Ideal.span_le.2 ?_ (Ideal.sum_pow_mem_span_pow _ _ _)
  rintro _ ⟨l, -, rfl⟩
  exact Ideal.mem_iSup_of_mem l (Ideal.mem_span_singleton.2 (pow_dvd_pow_of_dvd_of_le (map_dvd φ (dvd_mul_left ..)) n.le_succ))

theorem exists_graph (f : MvPolynomial σ K) (int : ∀ a : σ → ℕ, ∃ β : 𝒪, algebraMap 𝒪 K β = eval (R := K) (a ·) f) (pos : 0 < η) {b : ℝ} (hb : 0 < b) :
    ∃ Z, Made 𝒪 Z ∧ ∀ᶠ u in atTop, ∀ G : MvPolynomial (Option σ) K,
      ((X none - rename some f) ^ ⌈3 * η * u⌉₊ ∣ G → G.totalDegree < ⌈b * u⌉₊ → G ∈ Z u) ∧ (G ∈ Z u → (X none - rename some f) ^ ⌈η * u⌉₊ ∣ G) := by
  choose β hβ using int
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt pos (Fintype.card σ)
  obtain ⟨M, hM⟩ := exists_lt_nsmul hδ ((f.totalDegree + 1 : ℕ) * (Fintype.card (Option σ) * b))
  let p (u : ℝ) (a : σ → Fin M) (l : Option σ) : Polynomial K := (.X - .C (algebraMap 𝒪 K (l.elim (β (a ·)) (a ·)))) ^ ⌈l.elim (2 * η) (fun _ => δ) * u⌉₊
  have mon (u a l) : (p u a l).Monic := (Polynomial.monic_X_sub_C _).pow _
  refine ⟨fun u => (box K fun _ => ⌈b * u⌉₊) ⊓ ⨅ a, ⨆ l, leaf K (fun _ => ⌈b * u⌉₊) l (p u a l), ?_, ?_⟩
  · have : NeZero M := ⟨by rintro rfl; exact hM.not_ge (by rw [zero_smul]; positivity)⟩
    exact (Made.box _).inf (.iInf fun a => .iSup fun l => .leaf ..)
  filter_upwards [show ∀ᶠ u in atTop, Fintype.card σ * ⌈δ * u⌉₊ + 1 + ⌈2 * η * u⌉₊ < ⌈3 * η * u⌉₊ by rates; linarith,
    show ∀ᶠ u in atTop, Fintype.card σ * ⌈δ * u⌉₊ + 1 + ⌈η * u⌉₊ < ⌈2 * η * u⌉₊ by rates; linarith,
    show ∀ᶠ u in atTop, (f.totalDegree + 1) * (Fintype.card (Option σ) * ⌈b * u⌉₊) < M * ⌈δ * u⌉₊ by rates; simpa using hM] with u l₁ l₂ l₃ G
  let x (l : σ) (a : Fin M) : MvPolynomial (Option σ) K := Polynomial.aeval (X (some l)) ((.X - .C (a : K) : Polynomial K) ^ ⌈δ * u⌉₊)
  have near (a : σ → Fin M) : (rename some f - C (eval (R := K) (a ·) f)) ^ (Fintype.card σ * ⌈δ * u⌉₊ + 1) ∈ ⨆ l, Ideal.span {x l (a l)} := by
    simpa [x] using sub_eval_pow_mem (rename some).toRingHom f (a ·) ⌈δ * u⌉₊
  have eq (a) : ⨆ l, Ideal.span {Polynomial.aeval (X l : MvPolynomial _ K) (p u a l)} =
      .span {(X none - C (eval (R := K) (a ·) f)) ^ ⌈2 * η * u⌉₊} ⊔ ⨆ l, Ideal.span {x l (a l)} := by simp [iSup_option, p, x, hβ]
  refine ⟨fun d l => ?_, fun ⟨b, m⟩ => ?_⟩
  · have b := mem_box_of_totalDegree fun _ => l
    refine ⟨b, (Submodule.mem_iInf _).2 fun a => mem_iSup_leaf (mon u a) b (eq a ▸ Ideal.mem_of_dvd _ d ?_)⟩
    rw [sup_comm]
    exact pow_mem_sup (a := -1 * (rename some f - C (eval (R := K) (a ·) f))) (by rw [mul_pow]; exact Ideal.mul_mem_left _ _ (near a)) (Ideal.mem_span_singleton_self _) l₁ (by ring)
  have := mem_of_grid (x := x) (G := G) (Z := .span {(X none - rename some f) ^ ⌈η * u⌉₊}) (fun a => by
    have : G ∈ ⨆ l, Ideal.span {Polynomial.aeval (X l : MvPolynomial _ K) (p u a l)} := mem_of_iSup ((Submodule.mem_iInf _).1 m a)
      fun l _ e => Ideal.mem_iSup_of_mem l (Ideal.mem_span_singleton.2 ((remOn_eq_zero (mon u a l)).1 e.2))
    refine (eq a).trans_le (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) le_sup_left) this
    exact pow_mem_sup (near a) (Ideal.mem_span_singleton_self _) l₂ (by ring))
    fun l a b ne => ((Polynomial.pairwise_coprime_X_sub_C ((Nat.cast_injective (R := K)).comp Fin.val_injective) ne).pow).map (Polynomial.aeval _).toRingHom
  let s (f : MvPolynomial σ K) := aeval (R := K) fun l : Option σ => l.elim (X none + rename some f) (X <| some ·)
  have fix (f g) : s f (rename some g) = rename some g := by simp only [s, aeval_rename]; rw [rename_eq_aeval]; rfl
  have inv : (s (-f)).comp (s f) = .id .. := algHom_ext fun l => by
    have := fix (-f) f
    cases l <;> simp [s] at this ⊢; simp [this]
  suffices X none ^ ⌈η * u⌉₊ ∣ s f G by simpa [↓show s (-f) (s f G) = G from congr($inv G), s, sub_eq_add_neg] using map_dvd (s (-f)) this
  let q (l : Option σ) : Polynomial K := l.elim (.X ^ ⌈η * u⌉₊) fun _ => ∏ a : Fin M, (.X - .C (a : K)) ^ ⌈δ * u⌉₊
  have mq (l) : (q l).Monic := l.rec (Polynomial.monic_X_pow _) fun _ => Polynomial.monic_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_sub_C _).pow _
  have bx : s f G ∈ box K fun _ => M * ⌈δ * u⌉₊ := mem_box_of_totalDegree fun _ => by
    grw [totalDegree_aeval_le (d := f.totalDegree + 1), totalDegree_le_of_mem_box b]
    · simpa using l₃
    · rintro (_ | l) <;> simp
      grw [totalDegree_add, totalDegree_rename_le]; simp
  refine Ideal.mem_span_singleton.1 (mem_of_iSup (mem_iSup_leaf mq bx ?_) ?_)
  swap
  · rintro (_ | l) H ⟨b, z⟩
    · simpa [q, Ideal.mem_span_singleton] using (remOn_eq_zero (mq _)).1 z
    have : remOn (some l) (q (some l)) H = H := by
      rw [remOn_apply, (Polynomial.modByMonic_eq_self_iff ((mq _).map _)).2, eval_along]
      rw [(mq _).degree_map]
      simpa [q, Polynomial.degree_prod, -map_natCast] using degree_along_lt (l := some l) b
    simp [this.symm.trans z]
  · refine Ideal.mem_comap.1 (SetLike.le_def.1 (sup_le (iSup_le fun l => ?_) ?_) this) <;> rw [Ideal.span_singleton_le_iff_mem]
    · exact Ideal.mem_iSup_of_mem (some l) (Ideal.subset_span (by simp [s, q, x]))
    · exact Ideal.mem_iSup_of_mem none (Ideal.subset_span (by simp only [map_pow, map_sub, fix]; simp [s, q]))

theorem exists_denominator [IsFractionRing 𝒪 K] (f : MvPolynomial σ K) : ∃ (d : 𝒪) (g : MvPolynomial σ 𝒪), algebraMap 𝒪 K d ≠ 0 ∧
    map (algebraMap 𝒪 K) g = C (algebraMap 𝒪 K d) * f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, d⟩, e⟩ := IsLocalization.surj (nonZeroDivisors 𝒪) a
    exact ⟨d, C x, (IsLocalization.map_units K d).ne_zero, by simp [← show _ = algebraMap 𝒪 K x from e, mul_comm]⟩
  | add _ _ x y =>
    obtain ⟨d, g, n, e⟩ := x; obtain ⟨d', g', n', e'⟩ := y
    exact ⟨d * d', C d' * g + C d * g', by rw [map_mul]; exact mul_ne_zero n n', by simp [e, e']; ring⟩
  | mul_X _ l x => obtain ⟨d, g, n, e⟩ := x; exact ⟨d, g * X l, n, by simp [e, mul_assoc]⟩

variable (𝒪) in
theorem exists_principal [IsFractionRing 𝒪 K] (f : MvPolynomial σ K) (pos : 0 < η) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    ∃ Y, Made 𝒪 Y ∧ ∀ᶠ u in atTop, (∀ G ∈ Y u, rename some f ^ ⌈c * u⌉₊ ∣ G) ∧
      ∀ g, f ^ ⌈(c + 6 * η) * u⌉₊ ∣ g → g.totalDegree < ⌈b * u⌉₊ → ∀ j < ⌈η * u⌉₊, rename some g * X none ^ j ∈ Y u := by
  wlog int : ∃ g, MvPolynomial.map (algebraMap 𝒪 K) g = f generalizing f
  · obtain ⟨d, g, n, e⟩ := exists_denominator (𝒪 := 𝒪) f
    simpa only [map_mul, rename_C, mul_pow, ((n.isUnit.map C).pow _).mul_left_dvd] using this _ ⟨g, e⟩
  let B := (f.totalDegree + 1 : ℕ) * (c + 6 * η) + b + η + 1
  obtain ⟨Z, mZ, hZ⟩ := exists_graph (𝒪 := 𝒪) f (fun a => int.elim fun g e => ⟨eval (R := 𝒪) (a ·) g, by simp [← e, map_eval, Function.comp_def]⟩) pos (b := B) (by positivity)
  have lf {n k G} : G ∈ leaf K n (none : Option σ) ((.X - .C (algebraMap 𝒪 K 0)) ^ k) ↔ G ∈ box K n ∧ X none ^ k ∣ G := by
    simp [leaf, remOn_eq_zero]
  refine ⟨_, (Made.box (·.elim η fun _ => b)).inf ((Made.leaf (fun _ => B) none 0 (c + 2 * η)).sup mZ), ?_⟩
  filter_upwards [hZ, show ∀ᶠ u in atTop, ⌈c * u⌉₊ + ⌈η * u⌉₊ < ⌈(c + 2 * η) * u⌉₊ by rates; linarith,
    show ∀ᶠ u in atTop, ⌈(c + 2 * η) * u⌉₊ + ⌈3 * η * u⌉₊ < ⌈(c + 6 * η) * u⌉₊ by rates; linarith,
    show ∀ᶠ u in atTop, (f.totalDegree + 1) * ⌈(c + 6 * η) * u⌉₊ + ⌈b * u⌉₊ + ⌈η * u⌉₊ < ⌈B * u⌉₊ by rates; simp [B]] with u hZ l₁ l₂ l₃
  have fr (g : MvPolynomial σ K) := rename_mem_free Option.some_ne_none g
  refine ⟨fun G ⟨b, m⟩ => ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 m
    suffices _ by simpa [Ideal.mem_span_singleton] using thin (Set.singleton_subset_iff.2 (pow_mem (fr f) ⌈c * u⌉₊)) (one_mem _) (fr f) b this
    rw [one_mul]
    refine add_mem (Ideal.mem_of_dvd _ (lf.1 hx).2 ?_) (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ((hZ y).2 hy)))
    exact pow_mem_sup (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _) l₁ (add_sub_cancel ..)
  intro g d l j hj
  obtain rfl | ne := eq_or_ne g 0
  · simp
  refine ⟨mem_box_of_degreeOf fun k => (degreeOf_mul_le ..).trans_lt ?_, ?_⟩
  · cases k
    · have : (rename some g).degreeOf none = 0 := by_contra fun n => by simpa using mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.2 n)
      simpa [this]
    · grw [degreeOf_rename_of_injective (Option.some_injective _), degreeOf_le_totalDegree g, degreeOf_pow_le]; simpa [degreeOf_X]
  obtain ⟨g, rfl⟩ := d
  replace l := (totalDegree_le_of_dvd_of_isDomain (dvd_mul_left ..) ne).trans_lt l
  have dz : (rename some f - X none).totalDegree ≤ f.totalDegree + 1 := by grw [totalDegree_sub, totalDegree_rename_le]; simp
  rw [map_mul, map_pow, ← add_sub_cancel (X none) (rename some f), add_pow, Finset.sum_mul, Finset.sum_mul]
  refine sum_mem fun i m => ?_
  generalize ⌈(c + 6 * η) * u⌉₊ = n at *
  obtain ⟨k, rfl⟩ := exists_add_of_le (Finset.mem_range_succ_iff.1 m)
  have deg : (X none ^ i * (rename some f - X none) ^ (i + k - i) * ((i + k).choose i : MvPolynomial _ K) * rename some g * X none ^ j).totalDegree < ⌈B * u⌉₊ := by
    have mul {a b : MvPolynomial (Option σ) K} {m n} (x : a.totalDegree ≤ m) (y : b.totalDegree ≤ n) := (totalDegree_mul a b).trans (add_le_add x y)
    rw [← C_eq_coe_nat, Nat.add_sub_cancel_left]
    refine (mul (mul (mul (mul (totalDegree_X_pow ..).le ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ dz))) (totalDegree_C _).le)
      (totalDegree_rename_le ..)) (totalDegree_X_pow ..).le).trans_lt ?_
    linarith only [Nat.zero_le (f.totalDegree * i), l, hj, l₃]
  by_cases e : ⌈(c + 2 * η) * u⌉₊ ≤ i
  · refine Submodule.mem_sup_left (lf.2 ⟨mem_box_of_totalDegree fun _ => deg, ?_⟩)
    iterate 4 apply dvd_mul_of_dvd_left
    exact pow_dvd_pow _ e
  · refine Submodule.mem_sup_right ((hZ _).1 ?_ deg)
    iterate 3 apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow_of_dvd_of_le (dvd_sub_comm.1 dvd_rfl) (by omega)

end GaussianVarieties.Transfer
