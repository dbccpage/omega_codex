import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticField.Adeles
import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.NormForm
import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Quadratic
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_one_iff Valued.toNormedField.norm_le_iff
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {v : Place E} {w : Place L}

def Digits {k : Type} (s : k → Loc v) : Prop := (∀ a, ‖s a‖ ≤ 1) ∧ (∀ a b, ‖s a - s b‖ < 1 → a = b) ∧ ∀ x, ‖x‖ ≤ 1 → ∃ a, ‖s a - x‖ < 1

theorem Digits.card {k : Type} {s : k → Loc v} (d : Digits s) : Nat.card k = v.asIdeal.absNorm := by
  obtain ⟨O, k', _, _, _, card, ι, π, onto, lift, zero⟩ := exists_residue v
  have (x y : O) : ‖ι x - ι y‖ < 1 ↔ π x = π y := by rw [← map_sub, ← zero, map_sub, sub_eq_zero]
  choose t e using fun a => (lift _).1 (d.1 a)
  exact (Nat.card_eq_of_bijective (π ∘ t) ⟨fun a b h => d.2.1 a b (by rwa [← e, ← e, this]),
    onto.forall.2 fun x => (d.2.2 _ ((lift _).2 ⟨x, rfl⟩)).imp fun a l => (this ..).1 (by rwa [e])⟩).trans card

variable (v) in
theorem exists_digits : ∃ (k : Type) (s : k → Loc v), Digits s := by
  obtain ⟨O, k, _, _, _, -, ι, π, onto, lift, zero⟩ := exists_residue v
  choose s e using onto
  simp only [Digits, lift]
  have (x y : O) : ‖ι x - ι y‖ < 1 ↔ π x = π y := by rw [← map_sub, ← zero, map_sub, sub_eq_zero]
  exact ⟨k, fun a => ι (s a), by simp [this, e]⟩

variable {c : Loc v} (l : ‖c‖ ≤ 1) (u : ‖1 + 4 * c‖ = 1) (no : ∀ r, r * r ≠ c + r)

include l u no in
theorem norm_norm (z : Quad c) : ‖z.norm‖ = ‖(first z, z.re)‖ ^ 2 := by
  rw [show z.norm = form c ![first z, -z.im] by simp [form, first, QuadraticAlgebra.norm_def]; ring, norm_form l u no]
  change max ‖first z‖ ‖-z.im‖ ^ 2 = max ‖first z‖ ‖z.re‖ ^ 2
  congr 1
  refine le_antisymm (max_le (le_max_left ..) ?_) (max_le (le_max_left ..) ?_)
  · exact le_of_eq_of_le (by simp [first]) (norm_sub_le_max ..)
  · exact le_of_eq_of_le (by simp [first]) (IsUltrametricDist.norm_add_le_max ..)

include l u no in
theorem exists_inert (f : Loc w ≃+* Quad c) (cont : Continuous fun x => (first (f x), (f x).re)) : ∃ I : Inert c w, I.equiv = f := by
  let m : AbsoluteValue (Loc w) ℝ :=
    { toFun x := ‖(first (f x), (f x).re)‖
      map_mul' x y := by
        rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow]
        simp only [← norm_norm l u no, map_mul, norm_mul]
      nonneg' _ := norm_nonneg _
      eq_zero' x := by
        rw [norm_eq_zero, Prod.mk_eq_zero, ← f.map_eq_zero_iff]
        exact ⟨fun h => ext_first (h.1.trans (add_zero 0).symm) h.2, fun h => by simp [h, first]⟩
      add_le' x y := by simpa only [map_add, first_add, QuadraticAlgebra.re_add, ← Prod.mk_add_mk] using norm_add_le .. }
  have e : (NormedField.toAbsoluteValue (Loc w)).IsEquiv m := by
    refine AbsoluteValue.isEquiv_of_lt_one_imp ⟨_, norm_pos_iff.1 ((inv_pos.2 (pnorm_pos w)).trans_eq (norm_uniformiser w).symm),
      (norm_uniformiser w).trans_ne (inv_ne_one.2 (one_lt_pnorm' w).ne')⟩ fun x h => ?_
    have := ((show Continuous m from cont.norm).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)
    simpa [Function.comp_def, abs_of_nonneg (m.nonneg x)] using this
  have le (x) : ‖x‖ ≤ 1 ↔ ‖first (f x)‖ ≤ 1 ∧ ‖(f x).re‖ ≤ 1 := e.le_one_iff.trans max_le_iff
  have lt (x y) : ‖x - y‖ < 1 ↔ ‖first (f x) - first (f y)‖ < 1 ∧ ‖(f x).re - (f y).re‖ < 1 :=
    e.lt_one_iff.trans (max_lt_iff.trans (by simp only [first, map_sub, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, sub_add_sub_comm]))
  obtain ⟨k, s, d⟩ := exists_digits v
  have : Digits fun a : k × k => f.symm (pair c (s a.1) (s a.2)) := by
    simp only [Digits, le, lt, f.apply_symm_apply, first_pair, re_pair]
    exact ⟨fun _ => ⟨d.1 _, d.1 _⟩, fun _ _ h => Prod.ext (d.2.1 _ _ h.1) (d.2.1 _ _ h.2), fun _ h => ⟨(_, _), (d.2.2 _ h.1).choose_spec, (d.2.2 _ h.2).choose_spec⟩⟩
  exact ⟨⟨f, le, by rw [← this.card, ← d.card, Nat.card_prod, sq]⟩, rfl⟩

theorem exists_completion {C : Adele E} (no : ∀ r, r * r ≠ ev v C + r) (Φ : Adele L ≃+* Quad C) (inf : Φ (both L (1, 0)) = algebraMap _ _ (both E (1, 0))) :
    ∃ (w : Place L) (f : Loc w ≃+* Quad (ev v C)), ∀ x, Φ (adeleAt w x) = pair _ (adeleAt v (first (f x))) (adeleAt v (f x).re) := by
  let σ (z : Quad (ev v C)) := Φ.symm ⟨adeleAt v z.re, adeleAt v z.im⟩
  let ρ (x : Adele L) : Quad (ev v C) := ⟨ev v (Φ x).re, ev v (Φ x).im⟩
  have inv (z) : ρ (σ z) = z := by simp [ρ, σ]
  have add (y z) : σ (y + z) = σ y + σ z := Φ.injective (by ext : 1 <;> simp [σ])
  have mul (x z) : x * σ z = σ (ρ x * z) := Φ.injective <| by
    simp only [σ, map_mul Φ, Φ.apply_symm_apply]
    ext : 1 <;> exact Adele.ext (by simp) fun p => by rcases eq_or_ne p v with rfl | ne; exacts [by simp [ρ], by simp [ne]]
  have zero : σ 0 = 0 := by simpa using add 0 0
  obtain ⟨w, ne⟩ : ∃ w, ev w (σ 1) ≠ 0 := by
    by_contra! h
    have a := congrArg arch (mul (both L (1, 0)) 1)
    rw [show ρ (both L (1, 0)) = 0 by ext <;> simp [ρ, inf], zero_mul, zero] at a
    have := inv 1
    rw [show σ 1 = 0 from Adele.ext (by simpa using a) (by simpa using h), ← zero, inv] at this
    exact zero_ne_one this
  have one : ev w (σ 1) = 1 := mul_left_cancel₀ ne (by rw [← map_mul, mul, inv, mul_one, mul_one])
  let g : Quad (ev v C) →+* Loc w := .mk' ⟨⟨fun z => ev w (σ z), one⟩, fun y z => show ev w _ = ev w _ * ev w _ by rw [← map_mul, mul, inv]⟩
    fun y z => show ev w _ = ev w _ + ev w _ by rw [add, map_add]
  have fixed (x) : adeleAt w x = σ (ρ (adeleAt w x)) := by
    rw [← mul_one (ρ _), ← mul]
    exact Adele.ext (by simp) fun p => by rcases eq_or_ne p w with rfl | ne; exacts [by simp [one], by simp [ne]]
  have right (x) : g (ρ (adeleAt w x)) = x := (congrArg (ev w) (fixed x)).symm.trans (ev_adeleAt x)
  have bij : Function.Bijective g := ⟨have : Fact (∀ r, r ^ 2 ≠ ev v C + 1 * r) := ⟨by simpa [sq] using no⟩; g.injective, fun x => ⟨_, right x⟩⟩
  refine ⟨w, (RingEquiv.ofBijective g bij).symm, fun x => ?_⟩
  rw [(RingEquiv.ofBijective g bij).symm_apply_eq.2 (right x).symm]
  refine (congrArg Φ (fixed x)).trans ?_
  simp [σ, pair, first]

end RamanujanBound.Change.Quadratic
