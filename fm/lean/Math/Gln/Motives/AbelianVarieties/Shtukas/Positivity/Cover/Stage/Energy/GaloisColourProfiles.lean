import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Stage.Energy.ProfileBound

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

variable {Λ : CompositumGroupData G₀ Γ} {π : Onto 𝒵 (Z.flow Λ.G)} {p : Nat.Primes} {a b e h r u w A δ η ξ : ℝ} {U V : Set (Z Λ.G)} {P : Z Λ.G → ℝ}

namespace Seed
variable (S : Seed c Λ π r A)

def key (a : ℝ) (z : Z Λ.G) : ℕ × S.ι × Γ := (⌊4 * (z.t - a) / r⌋₊, S.cell (Λ.φ z.g), Λ.κ z.g)

theorem one_of_key {y z : Z Λ.G} (hy : a ≤ y.t) (hz : a ≤ z.t) (e : S.key a y = S.key a z) : S.P (y⁻¹ * z) = 1 := by
  simp only [key, Prod.mk.injEq] at e
  have k {t} (h : a ≤ t) := (Nat.floor_eq_iff (a := 4 * (t - a) / r) (div_nonneg (by linarith) S.pos.le)).1 rfl
  have u := k hy
  have v := k hz
  rw [e.1] at u
  rw [le_div_iff₀ S.pos, div_lt_iff₀ S.pos] at u v
  exact S.one (abs_lt.2 ⟨by linarith, by linarith⟩) e.2.1 e.2.2

theorem count {T : Set Γ} (f : T.Finite) (o : ∀ z ∈ U, z.t ∈ Icc a b) (m : ∀ z ∈ U, Λ.κ z.g ∈ T) (ab : a ≤ b) :
    (S.key a '' U).Finite ∧ (S.key a '' U).ncard ≤ (4 * (b - a) / r + 1) * (A * T.ncard) := by
  have := S.pos
  have := sub_nonneg.2 ab
  have sub : S.key a '' U ⊆ Iic ⌊4 * (b - a) / r⌋₊ ×ˢ univ ×ˢ T :=
    image_subset_iff.2 fun z h => ⟨Nat.floor_le_floor (by gcongr; exact (o z h).2), trivial, m z h⟩
  have fin := (finite_Iic ⌊4 * (b - a) / r⌋₊).prod ((finite_univ (α := S.ι)).prod f)
  refine ⟨fin.subset sub, (Nat.cast_le.2 (ncard_le_ncard sub fin)).trans ?_⟩
  rw [ncard_prod, ncard_prod, ncard_Iic_nat, ncard_univ, Nat.card_eq_fintype_card]
  push_cast
  gcongr
  exacts [Nat.floor_le (by positivity), S.card]

theorem between (o : ∀ z ∈ U, z.t ∈ Icc a b) (f : (S.key a '' U).Finite)
    (le : (S.key a '' U).ncard * (Real.exp b * (Λ.unit * A)) ≤ e) : ∃ P, Between c Λ π r U P e := by
  have : ∀ k ∈ f.toFinset, ∃ y ∈ U, S.key a y = k := fun k m => f.mem_toFinset.1 m
  choose! y mem key using this
  have A0 := mul_nonneg (unit_nonneg (Λ := Λ)) ((Nat.cast_nonneg _).trans S.card)
  have bd := bd_sup (s := f.toFinset) (e := Real.exp b * (Λ.unit * A)) fun k m => ⟨(S.bd.left (y k)).fin, (S.bd.left (y k)).le.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (o _ (mem k m)).2) A0)⟩
  rw [← ncard_eq_toFinset_card _ f] at bd
  have top (z) : peak f.toFinset (fun k z => S.P ((y k)⁻¹ * z)) z ≤ 1 := peak_le zero_le_one fun _ _ => S.le _
  refine ⟨peak f.toFinset fun k z => S.P ((y k)⁻¹ * z), le.trans' (by positivity), .of bd.1 (bd.2.trans (add_le_add le le_rfl)),
    fun {z} m => (top z).antisymm ?_, top, fun {z} pos => ?_⟩
  · have k := f.mem_toFinset.2 ⟨z, m, rfl⟩
    exact (S.one_of_key (o _ (mem _ k)).1 (o z m).1 (key _ k)).ge.trans (le_peak (B := fun k z => S.P ((y k)⁻¹ * z)) k)
  · obtain ⟨k, m, pos⟩ := peak_pos pos
    exact ⟨_, mem k m, S.near pos⟩

include S

theorem plain (o : ∀ z ∈ U, z.t ∈ Icc (b - 1) b) (plain : Λ.Plain U) (r1 : r ≤ 1) :
    ∃ P, Between c Λ π r U P (Real.exp b * Λ.unit * (5 / r * A ^ 2)) := by
  obtain ⟨g, e⟩ := exists_colour plain
  obtain ⟨f, le⟩ := S.count (finite_singleton (Λ.κ g)) o e (by linarith)
  have A0 := (Nat.cast_nonneg _).trans S.card
  have := unit_nonneg (Λ := Λ)
  refine S.between o f ?_
  grw [le, ncard_singleton, sub_sub_cancel, mul_one, (one_le_div S.pos).2 r1]
  exact le_of_eq (by push_cast; ring)

theorem family {ι : Type} {s : Finset ι} {U : ι → Set (Z Λ.G)} (o : ∀ i ∈ s, ∀ z ∈ U i, z.t ∈ Icc a b) (ab : a ≤ b)
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Λ.thick r (U i)) (Λ.thick r (U j))) :
    ∃ e : ι → ℝ, ∑ i ∈ s, e i ≤ Real.exp b * (4 * (b - a) / r + 1) * A ^ 2 ∧ ∀ i ∈ s, ∃ P, Between c Λ π r (U i) P (e i) := by
  have one : (range Λ.κ).ncard * Λ.unit = 1 := by rw [← index_mul_unit (Λ := Λ), Subgroup.index_ker]; rfl
  obtain ⟨f, le⟩ := S.count (U := ⋃ i ∈ s, U i) (T := range Λ.κ) (finite_of_ncard_ne_zero fun h => by simp [h] at one)
    (fun z m => let ⟨i, hi, m⟩ := mem_iUnion₂.1 m; o i hi z m) (fun _ _ => mem_range_self _) ab
  rw [image_iUnion₂] at f le
  have fin (i) (m : i ∈ s) := f.subset (subset_iUnion₂ i m)
  refine ⟨_, ?_, fun i m => S.between (o i m) (fin i m) le_rfl⟩
  have e := s.finite_toSet.ncard_biUnion fin fun i hi j hj ne => disjoint_left.2 <| by
    rintro _ ⟨z, m, rfl⟩ ⟨y, n, e⟩
    exact disjoint_left.1 (d i hi j hj ne) ⟨z, m, S.near (one_pos.trans_eq (S.one_of_key (o i hi z m).1 (o i hi z m).1 rfl).symm)⟩
      ⟨y, n, S.near (one_pos.trans_eq (S.one_of_key (o j hj y n).1 (o i hi z m).1 e).symm)⟩
  rw [finsum_mem_coe_finset] at e
  have A0 := (Nat.cast_nonneg _).trans S.card
  have := unit_nonneg (Λ := Λ)
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← e]
  refine (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq ?_
  linear_combination Real.exp b * (4 * (b - a) / r + 1) * A ^ 2 * one

end Seed

variable (Λ) in
open Classical in
def colour (a : ℝ) (σ : Γ) (z : Z Λ.G) : ℝ := if z.t ∈ Ioo 0 a ∧ Λ.κ z.g = σ then 1 else 0

theorem colour_le {σ z} : colour Λ a σ z ≤ 1 := by unfold colour; split_ifs <;> simp

theorem colour_pos {σ z} (pos : 0 < colour Λ a σ z) : z.t ∈ Ioo 0 a ∧ Λ.κ z.g = σ :=
  not_not.1 fun n => by simp [colour, n, -mem_Ioo] at pos

theorem one_le_genus (E : Type) [Field E] [NumberField E] : 1 ≤ Motives.genus E := le_add_of_nonneg_right (Real.log_nonneg (by
  rw [NumberField.rootDiscr_def]; exact Real.one_le_rpow (mod_cast Int.one_le_abs (NumberField.discr_ne_zero E)) (by positivity)))

theorem bd_colour {γ : 𝒵 →ₜ* GalQ} (m : Motives.Conductors.Matches γ c) : ∃ C ≥ (0 : ℝ),
    ∀ {G₀ : QGroup} {Γ : Type} [Group Γ] (π₀ : Onto 𝒵 (Z.flow G₀)) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E]
      (Λ : CompositumGroupData G₀ Γ) (π : Onto 𝒵 (Z.flow Λ.G)), IsLevel γ π₀ E Λ π → ∀ a ∈ Ioc (0 : ℝ) (1 / 2), ∀ g,
      Bd c π (colour Λ a (Λ.κ g)) (Λ.unit * (C * Motives.genus E)) := by
  obtain ⟨C, bound⟩ := Motives.Conductors.Strips.out m
  refine ⟨6 * |C|, by positivity, fun π₀ E _ _ Λ π l a ha g => ?_⟩
  obtain ⟨y, hy⟩ := π.surjective (⟨0, g⟩ : Z Λ.G)
  obtain ⟨f, le⟩ := bound E (γ y) 0 1 one_pos a ha
  have e : constIndicatorProfile 1 {z | 𝒵.pos z ∈ Ioo 0 (0 + a) ∧ (γ y)⁻¹ * γ z ∈ E.fixingSubgroup} = colour Λ a (Λ.κ g) ∘ π := by
    ext z
    have t : (π z).t = 𝒵.pos z := π.pos_hom z
    have k : Λ.κ (π z).g = Λ.κ g ↔ (γ y)⁻¹ * γ z ∈ E.fixingSubgroup := by
      rw [← map_inv, ← map_mul, ← l.galois, map_mul, map_inv, hy, eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
      rfl
    rw [zero_add]
    by_cases q : (π z).t ∈ Ioo 0 a ∧ Λ.κ (π z).g = Λ.κ g
    · exact (indicator_of_mem (by exact ⟨t ▸ q.1, k.1 q.2⟩) _).trans (if_pos q).symm
    · exact (indicator_of_notMem (fun n => q ⟨t ▸ n.1, k.2 n.2⟩) _).trans (if_neg q).symm
  rw [e] at f le
  have μ := mass_le_colour (a := 0) (b := a) g f.profile ha.1.le (fun _ => colour_le) fun _ pos =>
    (colour_pos pos).imp_left (Ioo_subset_Icc_self ·)
  have ν := comass_le (a := 0) (b := 1) f.profile (fun z pos => π.pos_hom z ▸
    ⟨(colour_pos pos).1.1.le, (colour_pos pos).1.2.le.trans (by linarith [ha.2])⟩) μ
  have ν0 := comass_nonneg f.profile
  refine .of f (le.trans ?_)
  generalize comass _ = n at *
  obtain ⟨a0, a1⟩ := ha
  have u := unit_nonneg (Λ := Λ)
  have E1 := one_le_genus E
  have i : 0 ≤ Real.log a⁻¹ := Real.log_nonneg ((one_le_inv₀ a0).2 (by linarith))
  have j : a * (Motives.genus E + Real.log a⁻¹) ≤ 2 * Motives.genus E := by
    grw [Real.log_le_self (inv_pos.2 a0).le, mul_add, mul_inv_cancel₀ a0.ne']
    nlinarith
  rw [sub_zero] at ν
  calc _ ≤ |C| * 1 * (3 * (a * Λ.unit * 1)) * (Motives.genus E + Real.log a⁻¹) := by
        grw [le_abs_self C, ν, Real.exp_one_lt_three]
    _ = 3 * |C| * Λ.unit * (a * (Motives.genus E + Real.log a⁻¹)) := by ring
    _ ≤ 3 * |C| * Λ.unit * (2 * Motives.genus E) := by gcongr
    _ = _ := by ring

theorem seed_of_colours {π₀ : Onto 𝒵 (Z.flow G₀)} {D : ℝ} (real : ∀ z, Λ.φ (π z).g = (π₀ z).g) (hr : r ∈ Ioc 0 1) (D0 : 0 ≤ D)
    (col : ∀ g, Bd c π (colour Λ (r / 2) (Λ.κ g)) (Λ.unit * D)) (B : Bump c π₀ (r / 2) A) (le : A * (A + D + 3) ≤ e) :
    Nonempty (Seed c Λ π r e) := by
  classical
  have one : Nat.card Λ.κ.range * Λ.unit = 1 := by rw [← index_mul_unit (Λ := Λ), Subgroup.index_ker]
  have : Finite Λ.κ.range := Nat.finite_of_card_ne_zero fun h => by rw [h] at one; simp at one
  have := Fintype.ofFinite Λ.κ.range
  rw [Nat.card_eq_fintype_card] at one
  have n : (0 : ℝ) < Fintype.card Λ.κ.range := by simpa using Fintype.card_pos
  have : ∀ σ : Λ.κ.range, ∃ g, Λ.κ g = σ := fun σ => σ.2
  choose s hs using this
  replace col (σ : Λ.κ.range) : Bd c π (colour Λ (r / 2) σ) (Λ.unit * D) := hs σ ▸ col (s σ)
  let P (z : Z Λ.G) := B.P ⟨z.t, Λ.φ z.g⟩
  have eP : B.P ∘ π₀ = P ∘ π := funext fun z => congrArg B.P (Z.ext ((π₀.pos_hom z).trans (π.pos_hom z).symm) (real z).symm)
  have p : Bd c π P A := .of (eP ▸ B.bd.fin) (eP ▸ B.bd.le)
  let 𝓔 (σ : Λ.κ.range) := c.square.E (P ∘ π ⊓ colour Λ (r / 2) σ ∘ π)
  have total : ∑ σ, 𝓔 σ ≤ A + D + 3 := by
    obtain ⟨f, bd⟩ := sum_energy_le (s := .univ) p.fin (fun σ _ => ⟨(col σ).fin, (col σ).le⟩) fun σ τ z a b =>
      Subtype.ext ((colour_pos a).2.symm.trans (colour_pos b).2)
    have s (z) (pos : 0 < (P ∘ π ⊔ peak .univ fun σ : Λ.κ.range => colour Λ (r / 2) σ ∘ π) z) : 𝒵.pos z ∈ Icc 0 1 := by
      rw [← π.pos_hom]
      obtain pos | pos := lt_max_iff.1 pos
      · exact Ioo_subset_Icc_self (B.mem pos)
      obtain ⟨σ, -, pos⟩ := peak_pos pos
      exact ⟨(colour_pos pos).1.1.le, (colour_pos pos).1.2.le.trans (by linarith [hr.2])⟩
    have m := mass_le_strip f.profile zero_le_one (fun z => max_le (B.le _) (peak_le zero_le_one fun σ _ => colour_le)) s
    rw [Finset.card_univ, ← mul_assoc, one, one_mul] at bd
    change _ + ∑ σ, 𝓔 σ ≤ _ at bd
    linarith [mul_le_mul m (comass_le f.profile s m) (comass_nonneg f.profile) (by simp), Real.exp_one_lt_three, f.nonneg, p.le]
  have : Nonempty B.ι := ⟨B.cell 1⟩
  have N : (0 : ℝ) < Fintype.card B.ι := by simpa using Fintype.card_pos
  have A0 := N.trans_le B.card
  obtain ⟨i, big⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card (fun σ => B.cell (Λ.φ (s σ))) (b := Fintype.card Λ.κ.range / A)
    (by grw [nsmul_eq_mul, B.card, mul_div_cancel₀ _ A0.ne'])
  set T : Finset Λ.κ.range := {σ | B.cell (Λ.φ (s σ)) = i}
  obtain ⟨τ, hτ⟩ : T.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((div_pos n A0).trans_le big))
  have fin (σ) := (p.fin.lattice (col σ).fin).2.1
  have u : Λ.unit = 1 / Fintype.card Λ.κ.range := by rw [eq_div_iff n.ne', mul_comm, one]
  obtain ⟨σ, hσ, small⟩ : ∃ σ ∈ T, 𝓔 (τ⁻¹ * σ) ≤ Λ.unit * e := by
    refine Finset.exists_le_of_sum_le ⟨τ, hτ⟩ ((Finset.sum_le_univ_sum_of_nonneg fun _ => (fin _).nonneg).trans
      ((Equiv.sum_comp (.mulLeft τ⁻¹) 𝓔).trans_le (total.trans ?_)))
    grw [Finset.sum_const, nsmul_eq_mul, u, ← le, ← big]
    exact le_of_eq (by field_simp)
  have cell : B.cell (Λ.φ (s τ)) = B.cell (Λ.φ (s σ)) := (Finset.mem_filter.1 hτ).2.trans (Finset.mem_filter.1 hσ).2.symm
  let x : Z Λ.G := ⟨r / 4, (s τ)⁻¹ * s σ⟩
  let Q (z : Z Λ.G) := (P ⊓ colour Λ (r / 2) (τ⁻¹ * σ : Λ.κ.range)) (x⁻¹⁻¹ * z)
  have val (y z : Z Λ.G) : Q (y⁻¹ * z) =
      min (B.P ⟨r / 4 + (z.t - y.t), (Λ.φ (s τ))⁻¹ * Λ.φ (s σ) * ((Λ.φ y.g)⁻¹ * Λ.φ z.g)⟩)
        (if r / 4 + (z.t - y.t) ∈ Ioo 0 (r / 2) ∧ Λ.κ y.g = Λ.κ z.g then 1 else 0) := by
    simp [Q, colour, P, x, hs, neg_add_eq_sub, inv_mul_eq_one]
  have q : Bd c π Q (Real.exp (-(r / 4)) * (Λ.unit * e)) :=
    (Bd.of (π := π) (P := P ⊓ colour Λ (r / 2) (τ⁻¹ * σ : Λ.κ.range)) (fin _) small).left x⁻¹
  refine ⟨hr.1, B.ι, B.cell, B.card.trans (by nlinarith), Q,
    .of q.fin (q.le.trans (mul_le_of_le_one_left ((fin _).nonneg.trans small) (Real.exp_le_one_iff.2 (by linarith [hr.1])))),
    fun z => (min_le_left ..).trans (B.le _), fun {z y} pos => ?_, fun {z y} t e k => ?_⟩
  · rw [val, lt_min_iff] at pos
    split_ifs at pos with h
    swap; exact pos.2.false.elim
    refine ⟨abs_lt.2 ⟨by linarith [h.1.1, hr.1], by linarith [h.1.2, hr.1]⟩, ?_, h.2.symm⟩
    have d := (dist_triangle_right _ _ 1).trans_lt (add_lt_add (B.near pos.1)
      (B.near (one_pos.trans_eq (B.one (t := 1 / 2) (b := Λ.φ y.g) (by norm_num) cell rfl).symm)))
    rwa [dist_mul_left, dist_mul_left, add_halves] at d
  · have m : r / 4 + (z.t - y.t) ∈ Ioo 0 (r / 2) := by constructor <;> linarith [abs_lt.1 t]
    simp only [val, B.one ⟨m.1, by linarith [m.2, hr.2]⟩ cell e, m, k, and_self, ↓reduceIte, min_self]

theorem exists_seed {γ : 𝒵 →ₜ* GalQ} (m : Motives.Conductors.Matches γ c) : ∃ C ≥ (0 : ℝ),
    ∀ {G₀ : QGroup} {Γ : Type} [Group Γ] (π₀ : Onto 𝒵 (Z.flow G₀)) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E]
      (Λ : CompositumGroupData G₀ Γ) (π : Onto 𝒵 (Z.flow Λ.G)), IsLevel γ π₀ E Λ π → ∀ r ∈ Ioc (0 : ℝ) 1, ∀ A e, Bump c π₀ (r / 2) A →
      A * (A + C * Motives.genus E + 3) ≤ e → Nonempty (Seed c Λ π r e) :=
  let ⟨C, C0, col⟩ := bd_colour m
  ⟨C, C0, fun π₀ E _ _ Λ π l r hr _ _ => seed_of_colours l.real hr (mul_nonneg C0 (zero_le_one.trans (one_le_genus E)))
    (col π₀ E Λ π l _ ⟨half_pos hr.1, by linarith [hr.2]⟩)⟩

end AbelianMotives.Cloth
