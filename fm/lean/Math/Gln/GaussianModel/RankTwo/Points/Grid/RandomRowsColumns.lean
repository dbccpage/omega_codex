import Gln.GaussianModel.RankTwo.Points.FarLegs

noncomputable section
namespace RankTwoForms
open Filter Function

namespace Weight
variable {P Q : Type*} (w : Weight P) {n : ℕ}

theorem eventually_prod {v : Weight Q} {p : P × Q → Prop} (h : ∀ᶠ z in w.ae, ∀ᶠ y in v.ae, p (z, y)) : ∀ᶠ z in (w.prod v).ae, p z :=
  w.ae_bind (by simpa only [ae_map, eventually_map])

variable [Inhabited P] [w.IsMean]

def sequence : Weight (ℕ → P) := (ultrafilterLimitMean (hyperfilter ℕ)).bind fun m => (w.pow m).map fun z k => if h : k < m then z ⟨k, h⟩ else default

instance : w.sequence.IsMean := by unfold sequence; infer_instance

theorem sequence_apply (f : (Fin n → P) → ℝ) : (w.sequence fun z => f (z ·)) = w.pow n f := by
  refine ultrafilterLimitMean_eq <| tendsto_const_nhds.congr' <| Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun m l => ?_
  change _ = w.pow m fun z => f fun k => if h : k.1 < m then z ⟨k, h⟩ else default
  induction m, l using Nat.le_induction with
  | base => simp
  | succ m l ih =>
    have a (k : Fin n) := k.2.trans_le l; have b (k) := Nat.lt_add_one_of_lt (a k)
    rw [ih, pow_succ_apply']; simp [a, b, Fin.snoc, -Order.lt_add_one_iff]

theorem sequence_eval (k : ℕ) (f : P → ℝ) : (w.sequence fun z => f (z k)) = w f :=
  (w.sequence_apply fun z => f (z (Fin.last k))).trans (w.pow_eval f _)

theorem eventually_sequence {p : (Fin n → P) → Prop} (h : ∀ᶠ z in (w.pow n).ae, p z) : ∀ᶠ z in w.sequence.ae, p (z ·) :=
  (ae_iff _).2 (.trans (w.sequence_apply ({z | ¬p z}.indicator fun _ => 1)) ((ae_iff _).1 h))

end Weight

namespace Points.Grid
open GaussianFoundations Maass Planes Topology

theorem prob_slopes_le (p : RayPrime) (y : ZMod p) : (slopes p).prob {x | (x : ZMod p) = y} ≤ ((p : ℕ) : ℝ)⁻¹ := by
  have := Fact.mk p.2; have := p.2.pos
  obtain ⟨k, e⟩ : p.1 ∣ p.1 ^ p.1 := dvd_pow_self _ p.2.ne_zero
  have h : (Finset.univ.filter fun x : Fin (p.1 ^ p.1) => (x.1 : ZMod p) = y).card ≤ (Finset.range k).card :=
    Finset.card_le_card_of_injOn (·.1 / p) (fun x _ => Finset.mem_range.2 (Nat.div_lt_of_lt_mul (x.2.trans_eq e))) fun a m b n h => Fin.ext <|
      Nat.ext_div_modEq h ((ZMod.natCast_eq_natCast_iff ..).1 (by simp_all))
  have : 0 < k := Nat.pos_of_mul_pos_left (e ▸ pow_pos this _)
  refine (Weight.prob_ofFinset _ _ _ fun x : Fin (p.1 ^ p.1) => (x.1 : ZMod p) = y).trans_le ?_
  grw [Finset.sum_const, nsmul_eq_mul, h]; simp [e, this.ne']

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) {n : ℕ}

theorem ae_ne (y : F.I → ℕ) : ∀ᶠ x in F.slope.ae, ∀ᶠ i in F.𝒰, (x i : ZMod (F.p i)) ≠ y i :=
  (Weight.ae_ulim_iff_tendsto_prob_zero _ (p := fun i (x : ℕ) => (x : ZMod (F.p i)) ≠ y i)).2 <| squeeze_zero (by simp) (fun i => by simpa using prob_slopes_le (F.p i) (y i))
    (tendsto_inv_atTop_nhds_zero_nat.comp F.tendsto)

def Distinct {α : Type} (y : α → F.I → ℕ) : Prop := Pairwise fun a b => ∀ᶠ i in F.𝒰, (y a i : ZMod (F.p i)) ≠ y b i

variable {F} in
theorem Distinct.eventually {α : Type} [Finite α] {y : α → F.I → ℕ} (h : Distinct F y) : ∀ᶠ i in F.𝒰, Injective fun a => (y a i : ZMod (F.p i)) := by
  simpa only [injective_iff_pairwise_ne, Pairwise, eventually_all, eventually_imp_distrib_left] using! h

theorem ae_distinct : ∀ n, ∀ᶠ y in (F.slope.pow n).ae, Distinct F y
  | 0 => .of_forall fun _ a => a.elim0
  | n + 1 => by
    rw [Weight.pow, Weight.ae_map, eventually_map]
    refine Weight.eventually_prod _ (.of_forall fun z => ?_)
    filter_upwards [ae_distinct n, F.slope.ae_pow (ae_ne F z)] with y d h
    exact pairwise_fin_succ_iff.2 ⟨h, fun k => (h k).mono fun _ => .symm, d⟩

abbrev Draw : Type := ((F.I → Lattices.Lat) × (ℕ → F.I → ℕ) × (ℕ → F.I → ℕ)) × (F.I → ℕ)

def drawMean : Weight (Draw F) := (F.lattice.prod (F.slope.sequence.prod F.slope.sequence)).prod F.slope

instance : (drawMean F).IsMean := by unfold drawMean; infer_instance

namespace Draw
variable {F} (ω : Draw F) (n : ℕ)

abbrev rows (r : Fin n) : F.I → ℕ := ω.1.2.1 r
abbrev cols (c : Fin n) : F.I → ℕ := ω.1.2.2 c
abbrev pt (r c : Fin n) : F.Pt := F.point ω.1.1 (ω.rows n r) (ω.cols n c)
abbrev Good : Prop := Distinct F (Sum.elim (ω.rows n) (ω.cols n))

end Draw

theorem drawMean_apply (f : _ → _ → _ → ℝ) :
    (drawMean F fun ω => f ω.1.1 (ω.rows n) (ω.cols n)) = F.lattice fun l => F.slope.pow n fun y => F.slope.pow n (f l y) := by
  unfold Draw.rows Draw.cols; simp [drawMean, ← Weight.sequence_apply]

theorem drawMean_pt (r c : Fin n) (f) : (drawMean F fun ω => f (ω.pt n r c)) = F.w f := by
  rw [drawMean_apply F fun l y x => f (F.point l (y r) (x c)), F.w_apply]
  refine Weight.congr _ fun l => .trans (Weight.congr _ fun y => ?_) (Weight.pow_eval _ _ r)
  exact F.slope.pow_eval (fun x => f (F.point l (y r) x)) c

variable (n) in
theorem ae_good : ∀ᶠ ω in (drawMean F).ae, ω.Good n := by
  refine Weight.eventually_prod _ <| Weight.eventually_prod _ <| .of_forall fun _ => Weight.eventually_prod _ ?_
  have := F.slope.eventually_sequence (ae_distinct F n)
  filter_upwards [this] with y a
  filter_upwards [this, F.slope.eventually_sequence (n := n) (F.slope.ae_pow (eventually_all.2 fun r : Fin n => ae_ne F (y r)))] with x b h
  refine .of_forall fun _ => ?_
  rintro (r | c) (r' | c') ne
  exacts [a (by simpa using ne), (h c' r).mono fun _ => .symm, h c r', b (by simpa using ne)]

theorem plane_point (l y x) : F.plane (F.point l y x) = limUnder F.𝒰 l := by
  simp only [Far.plane, crossing, rowBasis, Lattices.mk_mul_ofInt, Lattices.mk_basis]

end Points.Grid
end RankTwoForms
