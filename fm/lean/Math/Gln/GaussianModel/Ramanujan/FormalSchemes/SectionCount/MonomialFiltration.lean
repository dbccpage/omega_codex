import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.ScalarSections
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.FreeInCodimensionOne
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.RegularSequence

namespace RamanujanBound.Formal.Count
open TopologicalSpace Filter Topology Space IsLocalRing
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {c : ℕ}

noncomputable def wt : (Fin c →₀ ℕ) →+ ℕ := Finsupp.weight fun j : Fin c => c - j.1

@[simp] theorem wt_single (j : Fin c) : wt (.single j 1) = c - j := by simp [wt, Finsupp.weight_single]

@[elab_as_elim] theorem exponent_induction {P : (Fin c →₀ ℕ) → Prop} (α) (zero : P 0) (succ : ∀ α j, P α → P (α + .single j 1)) : P α := by
  induction α using Finsupp.induction₂ with
  | zero => exact zero
  | add_single j n α _ _ h => exact n.rec (by simpa) fun n h => by simpa [add_assoc] using succ _ j h

theorem wt_bounds (α : Fin c →₀ ℕ) : α.degree ≤ wt α ∧ wt α ≤ c * α.degree := by
  induction α using exponent_induction with
  | zero => simp
  | succ α j h => simp [mul_add]; omega

variable (c) in
def up (n : ℕ) : Set (Fin c →₀ ℕ) := {β | n ≤ wt β}

structure IsNext (s : Set (Fin c →₀ ℕ)) (α : Fin c →₀ ℕ) : Prop where
  notMem : α ∉ s
  lt : up c (wt α + 1) ⊆ s
  le : s ⊆ up c (wt α)

theorem next_induction {P : Set (Fin c →₀ ℕ) → Prop} {m n : ℕ} (l : m ≤ n) (zero : P (up c m))
    (step : ∀ s α, IsNext s α → m ≤ wt α → P (insert α s) → P s) : P (up c n) := by
  induction n, l using Nat.le_induction with
  | base => exact zero
  | succ n l h =>
    have fin : {α : Fin c →₀ ℕ | wt α = n}.Finite := (Finsupp.finite_of_degree_le n).subset fun α e => (wt_bounds α).1.trans e.le
    rw [show up c (n + 1) = up c n \ {α | wt α = n} by ext; simp [up]; omega]
    refine Set.Finite.induction_on_subset (motive := fun t _ => P (up c n \ t)) _ fin (by simpa) fun {α t} (e : _ = n) sub out i => ?_
    subst e
    refine step _ α ⟨by simp, fun β (b : _ ≤ _) => ⟨Nat.le_of_succ_le b, ?_⟩, Set.sdiff_subset⟩ l ?_
    · rintro (rfl | j)
      · omega
      · have : _ = _ := sub j; omega
    · convert i using 1; ext β; by_cases d : β = α <;> simp [d, out, up]

variable {s : Set (Fin 𝔛.c →₀ ℕ)} {α β : Fin 𝔛.c →₀ ℕ} {x : 𝔛.Z} {U : Opens 𝔛.Z} {m n : ℕ} {φ ψ : 𝔛.Series}

def mon {A : Type*} [CommMonoid A] (t : Fin c → A) (α : Fin c →₀ ℕ) : A := ∏ j, t j ^ α j

@[simp] theorem mon_zero {A : Type*} [CommMonoid A] (t : Fin c → A) : mon t 0 = 1 := by simp [mon]

@[simp] theorem mon_add {A : Type*} [CommMonoid A] (t : Fin c → A) (α β) : mon t (α + β) = mon t α * mon t β := by simp [mon, pow_add, Finset.prod_mul_distrib]

@[simp] theorem mon_single {A : Type*} [CommMonoid A] (t : Fin c → A) (j) : mon t (.single j 1) = t j := by simp [mon, Finsupp.single_apply]

variable (𝔛) in
noncomputable def lay (s : Set (Fin 𝔛.c →₀ ℕ)) (x : 𝔛.Z) : Ideal 𝔛.Series := .span (mon (𝔛.tAt x) '' s)

variable (𝔛) in
noncomputable abbrev fil (n : ℕ) := lay 𝔛 (up 𝔛.c n)

theorem mon_mem (h : α ∈ s) : mon (𝔛.tAt x) α ∈ lay 𝔛 s x := Ideal.subset_span ⟨α, h, rfl⟩

theorem monomial_layer_mono {t} (h : s ⊆ t) : lay 𝔛 s ≤ lay 𝔛 t := fun _ => Ideal.span_mono (Set.image_mono h)

theorem fil_anti (h : m ≤ n) : fil 𝔛 n ≤ fil 𝔛 m := monomial_layer_mono fun _ => h.trans

theorem fil_zero : fil 𝔛 0 x = ⊤ := (Ideal.eq_top_iff_one _).2 (mon_zero (𝔛.tAt x) ▸ mon_mem (Nat.zero_le _))

theorem fil_mul : fil 𝔛 m x * fil 𝔛 n x ≤ fil 𝔛 (m + n) x := by
  rw [fil, fil, lay, lay, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨α, a, rfl⟩, _, ⟨β, b, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨α + β, (Nat.add_le_add a b).trans (map_add wt α β).ge, mon_add ..⟩

theorem tAt_mem {j : Fin 𝔛.c} (h : n ≤ 𝔛.c - j) : 𝔛.tAt x j ∈ fil 𝔛 n x := mon_single (𝔛.tAt x) j ▸ mon_mem (h.trans (wt_single j).ge)

theorem idealAt_le_fil : 𝔛.idealAt x ≤ fil 𝔛 1 x := Ideal.span_le.2 (Set.range_subset_iff.2 fun _ => tAt_mem (by omega))

theorem pow_le_fil (n : ℕ) : 𝔛.idealAt ^ n ≤ fil 𝔛 n := fun x =>
  n.rec (le_top.trans fil_zero.ge) fun n h => (pow_succ (𝔛.idealAt x) n).trans_le ((Ideal.mul_mono h idealAt_le_fil).trans fil_mul)

theorem mon_mem_pow (α) : mon (𝔛.tAt x) α ∈ 𝔛.idealAt x ^ α.degree :=
  exponent_induction α (by simp) fun α j h => by simpa [pow_succ] using Ideal.mul_mem_mul (J := 𝔛.idealAt x) h (Ideal.subset_span ⟨j, rfl⟩)

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] in
theorem le_degree (h : (𝔛.c + 1) * n ≤ wt α) : n ≤ α.degree := by nlinarith [wt_bounds α]

theorem fil_le_pow (h : (𝔛.c + 1) * n ≤ m) : fil 𝔛 m ≤ 𝔛.idealAt ^ n := fun _ =>
  Ideal.span_le.2 (Set.image_subset_iff.2 fun α l => Ideal.pow_le_pow_right (le_degree (h.trans l)) (mon_mem_pow α))

theorem spread_mon (c : 𝔛.IsChart U) (i : x ∈ U) (α) : spread (mon (𝔛.t U) α) x - mon (𝔛.tAt x) α ∈ fil 𝔛 (wt α + 1) x := by
  rw [spread_eq i]
  induction α using exponent_induction with
  | zero => simp
  | succ α j h =>
    obtain ⟨V, l, v, o⟩ := 𝔛.exists_chart (U := U ⊓ 𝔛.chart x) ⟨i, 𝔛.mem_chart x⟩
    have d := Ideal.mem_map_of_mem (𝔛.series o) (sub_mem (𝔛.t_res (l.trans inf_le_left) j c v) (𝔛.t_res (l.trans inf_le_right) j (𝔛.isChart_chart x) v))
    rw [𝔛.map_span_series v o (isLowerSet_Iio j), sub_sub_sub_cancel_right, map_sub, series_res, series_res] at d
    have d : 𝔛.series i (𝔛.t U j) - 𝔛.tAt x j ∈ fil 𝔛 (𝔛.c - j + 1) x :=
      Ideal.span_le.2 (Set.image_subset_iff.2 fun i (l : i < j) => tAt_mem (by omega)) d
    have t := add_mem (fil_anti (Nat.le_succ _) x d) (tAt_mem (j := j) le_rfl)
    convert add_mem (fil_anti (m := wt (α + .single j 1) + 1) (by rw [map_add, wt_single]; omega) x (fil_mul (Ideal.mul_mem_mul h t)))
      (fil_anti (by rw [map_add, wt_single]; omega) x (fil_mul (m := wt α) (Ideal.mul_mem_mul (mon_mem (α := α) (le_refl (wt α))) d))) using 1
    simp; ring

variable (𝔛) in
noncomputable def dg : (Fin 𝔛.c →₀ ℕ) →+ ℕ := Finsupp.weight 𝔛.weight

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] in
theorem degree_le_dg_le_sup_weight_mul (α : Fin 𝔛.c →₀ ℕ) : α.degree ≤ dg 𝔛 α ∧ dg 𝔛 α ≤ Finset.univ.sup 𝔛.weight * α.degree := by
  induction α using exponent_induction with
  | zero => simp
  | succ α j h =>
    have := And.intro (𝔛.weight_pos j) (Finset.le_sup (f := 𝔛.weight) (Finset.mem_univ j))
    simp only [dg, map_add, Finsupp.degree_single, Finsupp.weight_single, one_smul, mul_add] at h ⊢; omega

theorem isGerm_mon (x α) : 𝔛.IsGerm (dg 𝔛 α) x (spread (mon (𝔛.t (𝔛.chart x)) α)) := isGerm_spread (𝔛.mem_chart x) <|
  exponent_induction α (by simpa using SetLike.one_mem_graded (𝔛.deg _)) fun α j h => by
    simpa [dg, Finsupp.weight_single] using SetLike.mul_mem_graded h (𝔛.t_mem j (𝔛.isChart_chart x))

theorem eventually_spread (h : up 𝔛.c (wt α + 1) ⊆ s) (x) : ∀ᶠ y in 𝓝 x, spread (mon (𝔛.t (𝔛.chart x)) α) y - mon (𝔛.tAt y) α ∈ lay 𝔛 s y :=
  ((𝔛.chart x).2.eventually_mem (𝔛.mem_chart x)).mono fun y i => monomial_layer_mono h y (spread_mon (𝔛.isChart_chart x) i α)

theorem isCoherent_lay_of_up_subset (h : ∀ α ∈ s, up 𝔛.c (wt α + 1) ⊆ s) : IsCoherent (lay 𝔛 s) := fun x => Ideal.span_mono <| Set.image_subset_iff.2 fun α m =>
  ⟨_, _, isGerm_mon x α, (eventually_spread (h α m) x).mono fun _ d => (Submodule.sub_mem_iff_left _ (mon_mem m)).1 d, by
    simp [spread_eq (𝔛.mem_chart x), mon, tAt]⟩

theorem isCoherent_fil (n) : IsCoherent (fil 𝔛 n) := isCoherent_lay_of_up_subset fun _ a _ b => Nat.le_trans a (Nat.le_of_succ_le b)

theorem lay_insert_eq_sup_span : lay 𝔛 (insert α s) = fun x => lay 𝔛 s x ⊔ .span {mon (𝔛.tAt x) α} :=
  funext fun x => by simp [lay, Set.image_insert_eq, Ideal.span_insert, sup_comm]

namespace IsNext

theorem isCoherent (h : IsNext s α) : IsCoherent (lay 𝔛 s) := isCoherent_lay_of_up_subset fun _ a _ b => h.lt (Nat.le_trans (Nat.succ_le_succ (h.le a)) b)

theorem mem_sec (h : IsNext s α) : (fun x => mon (𝔛.tAt x) α) ∈ sec (lay 𝔛 s) (dg 𝔛 α) := fun x => ⟨_, isGerm_mon x α, eventually_spread h.lt x⟩

theorem mul_mem (h : IsNext s α) (m : φ ∈ 𝔛.idealAt x) : mon (𝔛.tAt x) α * φ ∈ lay 𝔛 s x :=
  monomial_layer_mono h.lt x (fil_mul (Ideal.mul_mem_mul (mon_mem (le_refl (wt α))) (idealAt_le_fil m)))

theorem of_mul (h : IsNext s α) (x φ) (m : mon (𝔛.tAt x) α * φ ∈ lay 𝔛 s x) : φ ∈ 𝔛.idealAt x := by
  obtain ⟨e, b, f⟩ := 𝔛.exists_finiteMap
  obtain ⟨i, n⟩ := f.covers x
  have fl := (f.isParameters (𝔛.isChart_chart x) (𝔛.mem_chart x) n).flat Sum.inl_injective
  rw [Sum.elim_comp_inl] at fl
  have ev (β) : MvPolynomial.aeval (𝔛.tAt x) (.monomial β (1 : k)) = mon (𝔛.tAt x) β := by simp [mon, MvPolynomial.aeval_monomial]
  have := mem_map_of_flat fl (J := .span ((MvPolynomial.monomial · 1) '' s)) (K := .span (MvPolynomial.X '' .univ)) (a := .monomial α 1) (φ := φ)
    (fun z m => MvPolynomial.mem_ideal_span_X_image.2 fun γ g => ?_) (by simpa [Ideal.map_span, Set.image_image, ev, lay] using m)
  · simpa [Ideal.map_span, ← Set.range_comp', idealAt] using this
  obtain ⟨β, mem, l⟩ := exists_le_of_monomial_mul m g
  by_contra! z
  obtain rfl : γ = 0 := Finsupp.ext fun j => z j trivial
  obtain ⟨δ, rfl⟩ := exists_add_of_le (add_zero α ▸ l)
  have : wt (β + δ) ≤ wt β := h.le mem
  have : δ = 0 := (Finsupp.degree_eq_zero_iff δ).1 (by have := wt_bounds δ; rw [map_add] at *; omega)
  exact h.notMem (by simpa [this])

end IsNext
end RamanujanBound.Formal.Count
