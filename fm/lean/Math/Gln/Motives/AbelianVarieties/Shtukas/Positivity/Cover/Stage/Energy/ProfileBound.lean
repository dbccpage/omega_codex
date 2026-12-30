import Gln.Motives.AbelianVarieties.Covers.Curve.PolynomialEnergy

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

variable {Λ : CompositumGroupData G₀ Γ} {π : Onto 𝒵 (Z.flow Λ.G)} {p : Nat.Primes} {a b e h r u w A δ η ξ : ℝ} {U V : Set (Z Λ.G)} {P : Z Λ.G → ℝ}

theorem unit_nonneg : 0 ≤ Λ.unit := measureReal_nonneg
theorem unit_le_one : Λ.unit ≤ 1 := measureReal_le_one

theorem haar_colour (g : Λ.G) : Λ.G.haar.real {x | Λ.κ x = Λ.κ g} = Λ.unit := by
  rw [CompositumGroupData.unit, measureReal_def, ← measure_preimage_mul _ g]
  congr 2 with x
  simp

theorem isOpen_colour (g : Λ.G) : IsOpen {x | Λ.κ x = Λ.κ g} := by
  convert Λ.isOpen_ker.preimage (continuous_id.mul (continuous_const (y := g⁻¹))) using 1
  ext x
  simp [mul_inv_eq_one]

theorem exists_colour (plain : Λ.Plain U) : ∃ g, ∀ z ∈ U, Λ.κ z.g = Λ.κ g :=
  U.eq_empty_or_nonempty.elim (fun e => ⟨1, by simp [e]⟩) fun ⟨y, m⟩ => ⟨y.g, fun z k => plain z k y m⟩

theorem index_mul_unit : Λ.κ.ker.index * Λ.unit = 1 := by
  have := Λ.κ.ker.quotient_finite_of_isOpen Λ.isOpen_ker
  have := Λ.κ.ker.finiteIndex_of_finite_quotient
  simpa [CompositumGroupData.unit, measureReal_def] using
    congrArg ENNReal.toReal (Λ.κ.ker.index_mul_measure Λ.isOpen_ker.measurableSet Λ.G.haar)

theorem isOpen_thick (r U) : IsOpen (Λ.thick r U) := by
  have := Λ.continuous
  rw [show Λ.thick r U = ⋃ y ∈ U, {z | Λ.Near r z y} by ext; simp [CompositumGroupData.thick]]
  exact isOpen_biUnion fun y _ => (isOpen_lt (by fun_prop) continuous_const).and
    ((isOpen_lt (by fun_prop) continuous_const).and ((isOpen_colour y.g).preimage Z.continuous_g))

theorem thick_mem (o : ∀ z ∈ U, z.t ∈ Icc a b) (z) : z ∈ Λ.thick r U → z.t ∈ Icc (a - r) (b + r) :=
  fun ⟨y, m, n⟩ => by constructor <;> linarith [(o y m).1, (o y m).2, abs_lt.1 n.1]

theorem thick_mono {s} (le : r ≤ s) (sub : U ⊆ V) : Λ.thick r U ⊆ Λ.thick s V :=
  fun _ ⟨y, m, a, b, c⟩ => ⟨y, sub m, a.trans_le le, b.trans_le le, c⟩

theorem comass_le {B : 𝒵 → ℝ} (o : IsProfile B) (s : ∀ z, 0 < B z → 𝒵.pos z ∈ Icc a b) (m : mass B ≤ e) : comass B ≤ Real.exp b * e := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (Real.exp_pos b).le)
  rw [← mass_smul]
  refine integral_mono (o.integrable_mul 𝒵.continuous_exp) (o.smul (Real.exp_pos b).le).2 fun z => ?_
  obtain e | pos := (o.1 z).eq_or_lt
  · simp [← e]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (s z pos).2) pos.le

theorem mass_le_strip {B : 𝒵 → ℝ} (o : IsProfile B) (ab : a ≤ b) (le : ∀ z, B z ≤ h) (s : ∀ z, 0 < B z → 𝒵.pos z ∈ Icc a b) :
    mass B ≤ (b - a) * h := by
  have m := 𝒵.measurable_pos (measurableSet_Icc (a := a) (b := b))
  refine (mass_mono o (.const m (𝒵.isCompact_preimage_pos isCompact_Icc).isBounded ((o.1 1).trans (le 1))) fun z =>
    le_indicator_apply (fun _ => le z) fun n => not_lt.1 (mt (s z) n)).trans_eq ?_
  rw [mass, integral_indicator_const _ m, measureReal_def, 𝒵.volume_preimage_pos measurableSet_Icc, ← measureReal_def,
    Real.volume_real_Icc_of_le ab, smul_eq_mul]

theorem kappa_rect {G : QGroup} {I : Set ℝ} {V : Set G} (hI : MeasurableSet I) (hV : MeasurableSet V) :
    (kappa G).real {z | z.t ∈ I ∧ z.g ∈ V} = volume.real I * G.haar.real V :=
  (kappa_toProd.measureReal_preimage (hI.prod hV).nullMeasurableSet).trans (measureReal_prod_prod ..)

theorem le_lift {π : Onto 𝒵 𝒵'} {U : Set 𝒵'} {z} (m : π z ∈ U → a ≤ h) (n : π z ∉ U → a ≤ 0) : a ≤ lift π h U z :=
  le_indicator_apply (s := π ⁻¹' U) (g := fun _ => h) m n

theorem lift_le {π : Onto 𝒵 𝒵'} {U : Set 𝒵'} {z} (m : π z ∈ U → h ≤ a) (n : 0 ≤ a) : lift π h U z ≤ a :=
  indicator_apply_le' (s := π ⁻¹' U) (f := fun _ => h) m fun _ => n

theorem mass_le_colour (g : Λ.G) (o : IsProfile (P ∘ π)) (ab : a ≤ b) (le : ∀ z, P z ≤ h)
    (s : ∀ z, 0 < P z → z.t ∈ Icc a b ∧ Λ.κ z.g = Λ.κ g) : mass (P ∘ π) ≤ (b - a) * Λ.unit * h := by
  have v := (isOpen_colour g).measurableSet
  have m : MeasurableSet {z : Z Λ.G | z.t ∈ Icc a b ∧ z.g ∈ {x | Λ.κ x = Λ.κ g}} :=
    (Z.measurable_t measurableSet_Icc).inter (Z.measurable_g v)
  refine (mass_mono o (profile_lift (π := π) m (fun _ k => k.1) ((o.1 1).trans (le _))) fun z =>
    le_lift (fun _ => le (π z)) fun n => not_lt.1 (mt (s (π z)) n)).trans_eq ((mass_lift m).trans ?_)
  rw [← Real.volume_real_Icc_of_le ab, ← haar_colour g, ← kappa_rect measurableSet_Icc v, kappa_eq_volume, mul_comm]
  rfl

def peak {ι X : Type} (s : Finset ι) (B : ι → X → ℝ) (z : X) : ℝ := s.fold max 0 (B · z)

section
variable {ι X : Type} {s : Finset ι} {B : ι → X → ℝ} {z : X}

theorem peak_empty : peak ∅ B = 0 := rfl
theorem peak_cons {i} (n : i ∉ s) : peak (.cons i s n) B = B i ⊔ peak s B := funext fun _ => Finset.fold_cons n
theorem le_peak {i} (m : i ∈ s) : B i z ≤ peak s B z := (Finset.le_fold_max _).2 (.inr ⟨i, m, le_rfl⟩)
theorem peak_le (n : 0 ≤ h) (le : ∀ i ∈ s, B i z ≤ h) : peak s B z ≤ h := (Finset.fold_max_le _).2 ⟨n, le⟩
theorem peak_pos (pos : 0 < peak s B z) : ∃ i ∈ s, 0 < B i z := ((Finset.lt_fold_max _).1 pos).resolve_left (lt_irrefl _)

end

section
variable {C : Square L 𝒵} [C.Wide] {ι : Type} {s : Finset ι} {B : ι → 𝒵 → ℝ} {φ ψ : 𝒵 → ℝ}
omit [Sheaves L] [Places L]

theorem mass_mul_comass_mono (o : IsProfile φ) (k : IsProfile ψ) (l : φ ≤ ψ) : mass φ * comass φ ≤ mass ψ * comass ψ :=
  mul_le_mul (mass_mono o k l) (comass_mono o k l) (comass_nonneg o) (mass_nonneg k)

theorem bd_sup (b : ∀ i ∈ s, C.Fin (B i) ∧ C.E (B i) ≤ e) :
    C.Fin (peak s B) ∧ C.E (peak s B) ≤ s.card * e + mass (peak s B) * comass (peak s B) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.zero, by simp [peak_empty]⟩
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at b
    obtain ⟨f, f', le⟩ := b.1.1.lattice (ih b.2).1
    rw [peak_cons, Finset.card_cons, Nat.cast_succ]
    exact ⟨f, by linarith [f'.nonneg, mass_mul_comass_mono f'.profile b.1.1.profile inf_le_left, b.1.2, (ih b.2).2]⟩

theorem sum_energy_le (f : C.Fin φ) (b : ∀ i ∈ s, C.Fin (B i) ∧ C.E (B i) ≤ e) (d : ∀ i j z, 0 < B i z → 0 < B j z → i = j) :
    C.Fin (φ ⊔ peak s B) ∧ C.E (φ ⊔ peak s B) + ∑ i ∈ s, C.E (φ ⊓ B i) ≤
      C.E φ + s.card * e + mass (φ ⊔ peak s B) * comass (φ ⊔ peak s B) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [peak_empty, sup_eq_left.2 f.1.1]
    exact ⟨f, by simpa using mul_nonneg (mass_nonneg f.profile) (comass_nonneg f.profile)⟩
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at b
    obtain ⟨g, g', le⟩ := (ih b.2).1.lattice b.1.1
    have : peak s B ⊓ B i ≤ φ ⊓ B i := fun z => le_trans (not_lt.1 fun pos => by
      obtain ⟨j, m, k⟩ := peak_pos (lt_min_iff.1 pos).1
      exact hi (d j i z k (lt_min_iff.1 pos).2 ▸ m)) ((f.1.inf b.1.1.1).1 z)
    rw [inf_sup_right, sup_eq_left.2 this] at le g'
    rw [peak_cons, Finset.card_cons, Nat.cast_succ, Finset.sum_cons, sup_comm (B i), ← sup_assoc]
    exact ⟨g, by linarith [mass_mul_comass_mono g'.profile b.1.1.profile inf_le_right, b.1.2, (ih b.2).2]⟩

theorem fin_left (f : C.Fin φ) (y : 𝒵) : C.Fin (fun z => φ (y⁻¹ * z)) ∧ C.E (fun z => φ (y⁻¹ * z)) = 𝒵.exp y * C.E φ := by
  have pos := 𝒵.exp_pos y
  have k := f.adj.shift y⁻¹
  have := k.1.adj.smul pos.le
  rw [Square.E_adj k.1.1, k.2, Square.E_adj f.1, adj_shift, adj_adj,
    show 𝒵.exp y • 𝒵.pullback y⁻¹ φ = fun z => φ (y⁻¹ * z) by ext; simp [Flow.pullback, pos.ne']] at this
  exact ⟨this.1, by rw [this.2, Flow.exp_inv]; field_simp⟩

end

theorem open_of_comp {π : Onto 𝒵 𝒵'} {P : 𝒵' → ℝ} (o : IsOpenProfile (P ∘ π)) : IsOpenProfile P where
  nonneg := π.surjective.forall.2 o.1
  lsc := lowerSemicontinuous_iff_isOpen_preimage.2 fun y =>
    π.isOpenQuotientMap.isQuotientMap.isOpen_preimage.1 (o.2.isOpen_preimage y)
  bdd := π.surjective.range_comp P ▸ o.3
  compact := .intro (o.4.isCompact.image (map_continuous π.hom)) (π.surjective.forall.2 fun z n =>
    image_eq_zero_of_notMem_tsupport (f := P ∘ π) fun m => n ⟨z, m, rfl⟩)

theorem Bd.of {π : Onto 𝒵 𝒵'} {P : 𝒵' → ℝ} (f : c.square.Fin (P ∘ π)) (le : c.square.E (P ∘ π) ≤ a) : Bd c π P a :=
  ⟨open_of_comp f.1, f, le⟩

theorem Bd.left {π : Onto 𝒵 𝒵'} {P : 𝒵' → ℝ} (k : Bd c π P a) (y : 𝒵') : Bd c π (fun z => P (y⁻¹ * z)) (𝒵'.exp y * a) := by
  obtain ⟨y, rfl⟩ := π.surjective y
  have := fin_left k.fin y
  rw [show (fun z => (P ∘ π) (y⁻¹ * z)) = (fun z => P ((π y)⁻¹ * z)) ∘ π by ext; simp] at this
  exact .of this.1 (by rw [this.2, π.exp_hom]; exact mul_le_mul_of_nonneg_left k.le (𝒵.exp_pos y).le)

namespace Between
variable (B : Between c Λ π r U P e)
include B

theorem fin (n : 0 ≤ u) : c.square.Fin (u • P ∘ π) := (B.bd.fin.smul n).1

theorem ge (n : 0 ≤ u) : lift π u U ≤ u • P ∘ π := fun z =>
  lift_le (fun m => le_mul_of_one_le_right n (B.one m).ge) ((B.fin n).1.1 z)

theorem le_thick (n : 0 ≤ u) : u • P ∘ π ≤ lift π u (Λ.thick r U) := fun _ =>
  le_lift (fun _ => mul_le_of_le_one_right n (B.le _)) fun m => mul_nonpos_of_nonneg_of_nonpos n (not_lt.1 (mt B.near m))

theorem mass_le (o : ∀ z ∈ U, z.t ∈ Icc a b) (plain : Λ.Plain U) (ab : a ≤ b) (hr : 0 ≤ r) (n : 0 ≤ u) :
    mass (u • P ∘ π) ≤ (b - a + 2 * r) * Λ.unit * u := by
  obtain ⟨g, k⟩ := exists_colour plain
  rw [mass_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((mass_le_colour g B.bd.fin.profile (by linarith) B.le fun z pos =>
    ⟨thick_mem o z (B.near pos), let ⟨y, m, n⟩ := B.near pos; n.2.2.trans (k y m)⟩).trans_eq ?_) n
  ring

theorem low [Arith c] (n : 0 ≤ u) (m : w ∈ Icc 0 1) :
    Bdl (kf c p (u • P ∘ π) w) ∧ ht (kf c p (u • P ∘ π) w) ≤ w * comass (u • P ∘ π) + u ^ 2 * e := by
  have f := B.fin n
  have k := ht_kf (p := p) f m.2
  refine ⟨k.1, ?_⟩
  obtain le | le := le_total w (mass (u • P ∘ π))
  · have : kf c p (u • P ∘ π) w = ⊥ := not_not.1 fun ne => by
      have := rk_strictMono (bot_lt_iff_ne_bot.2 ne)
      rw [rk_kf f.profile m, min_eq_left le, rk_bot, sub_self] at this
      exact this.false
    rw [this, ht_bot]
    exact add_nonneg (mul_nonneg m.1 (comass_nonneg f.profile)) (mul_nonneg (sq_nonneg u) B.nonneg)
  · have E : c.square.E (u • P ∘ π) ≤ u ^ 2 * (e + mass (P ∘ π) * comass (P ∘ π)) :=
      (B.bd.fin.smul n).2.trans_le (mul_le_mul_of_nonneg_left B.bd.le (sq_nonneg u))
    rw [max_eq_left (sub_nonneg.2 le)] at k
    have := k.2
    rw [mass_smul, comass_smul] at *
    linarith

end Between

end AbelianMotives.Cloth
