import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.SmallPolydiscs

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open MvPolynomial (eval)
open Curve (tilt)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n m N : ℕ} {ι : Type} {q C : ℝ≥0}

scoped instance instNeBotNNRealNhdsWithinOfNatIio : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩

theorem free_sum {S α : Type} {l : Filter S} {t : ι → S → Cl} (h : Free l t) {d : α → ι →₀ ℕ} (i : d.Injective) (c : α → Cl) {s : Finset α} {a} (m : a ∈ s) :
    ∀ᶠ z in l, ‖c a‖₊ ≤ ‖∑ a ∈ s, c a * (d a).prod (t · z ^ ·)‖₊ := by
  classical
  by_cases o : c a = 0; · simp [o]
  filter_upwards [h.nnnorm_eval (∑ a ∈ s, .monomial (d a) (c a))] with z e
  simp only [map_sum, MvPolynomial.eval_monomial] at e
  have k : (∑ a ∈ s, MvPolynomial.monomial (d a) (c a)).coeff (d a) = c a := by simp [MvPolynomial.coeff_sum, i.eq_iff, m]
  exact e ▸ Finset.le_sup_of_le (MvPolynomial.mem_support_iff.2 (k.trans_ne o)) (by rw [k])

theorem moves_eval {S : Type} {l : Filter S} {e : S → Cl} (h : Moves l e) (P : Polynomial Cl) (j) : ∀ᶠ z in l, ‖P.coeff j‖₊ ≤ ‖P.eval (e z)‖₊ := by
  by_cases o : P.coeff j = 0; · simp [o]
  simpa [Polynomial.eval_eq_sum, Polynomial.sum] using free_sum h (Finsupp.single_injective ()) P.coeff (Polynomial.mem_support_iff.2 o)

theorem Good.exists_coeff [Fintype ι] {H : MvPolynomial (Option ι) Cl} (h : Good n N H) : ∃ j, Good n N ((H.optionEquivLeft Cl ι).coeff j) := by
  obtain ⟨d, u⟩ := h.unit
  refine ⟨d none, .of_unit (d := d.some) (fun e => ?_) ((MvPolynomial.totalDegree_coeff_optionEquivLeft_le ..).trans h.degree)
    (by rwa [MvPolynomial.optionEquivLeft_coeff_some_coeff_none])⟩
  rw [MvPolynomial.optionEquivLeft_coeff_coeff]; exact h.int _

theorem Sparse.partner [Fintype ι] {𝒯 𝒮 g a} {Y Z : Set (Pt n)} (h : Sparse (pieces (Option ι) 𝒯) Z g a) (o : q < 1) (k : ∀ t ∈ 𝒮, (∀ j, t j ∈ 𝒯) ∧ ∀ z ∈ Y, (∀ j, ‖t j z‖₊ ≤ 1) →
    ∃ 𝒰 : Ultrafilter (Pt n), Moves 𝒰.1 (t none) ∧ ∀ᶠ y in 𝒰, y ∈ Z ∧ ‖g z - g y‖₊ ≤ a ∧ ∀ j, ‖t (some j) z - t (some j) y‖₊ ≤ q) :
    Sparse (genericPieceFilter (@some ι) (𝒮 : Set (Option ι → Pt n → Cl))) Y g a := fun η p => by
  obtain ⟨N, κ, l, h⟩ := h η p
  refine ⟨N, _, max_lt l o, fun t m => ?_⟩
  obtain ⟨H, good, h⟩ := h t (k t m).1
  obtain ⟨j, G⟩ := good.exists_coeff
  obtain ⟨C, c, v, h⟩ := h _ fun _ => id
  refine ⟨_, G, fun S s => ⟨C, c, v, fun z u y big => ?_⟩⟩
  obtain ⟨b, s⟩ := s z u
  obtain ⟨𝒰, f, e⟩ := (k t m).2 z y b
  obtain ⟨y, e, one, w⟩ := (e.and ((f.eventually_norm ()).and (moves_eval f ((H.optionEquivLeft Cl ι).map (eval fun j => t (some j) z)) j))).exists
  rw [← MvPolynomial.optionEquivLeft_elim_eval, Polynomial.coeff_map] at w
  have le : ∀ j : Option ι, ‖j.elim (t none y) fun j => t (some j) z‖₊ ≤ 1 := Option.rec one.le fun _ => b _
  have near : ∀ j : Option ι, ‖j.elim (t none y) (fun j => t (some j) z) - t j y‖₊ ≤ q := Option.rec (by simp) e.2.2
  have same := Rigid.eq_left (e.2.1.trans_lt big)
  obtain ⟨s, w⟩ := max_lt_iff.1 (s.trans_le w)
  exact same ▸ h y ⟨fun j => (nn_le_iff ((near j).trans o.le)).1 (le j), s.trans_eq (Rigid.eq_left ((good.near le o.le near).trans_lt w)).symm⟩ e.1 (same ▸ big)

variable {M : Axes m} {B V : Set (Pt (m + 1))} {z : Pt (m + 1)} {d : ℚ × ℚ} {y : Roots ℂ_[ℓ]} {a : Fin 2 × Fin m → Curve}

variable (M d y a) in
def coords : Option (Fin 2 × Fin m) → Pt (m + 1) → Cl
  | none, z => drop (untilt (tilt (z.base - y) - 1) / toC (scalar d.2))
  | some j, z => drop (gap M j (a j) z / toC (scalar d.1))

theorem nn_coords : ‖coords M d y a none z‖₊ = ‖z.base - y‖₊ / pw d.2 := by simp only [coords, nn_drop, nnnorm_div, nnnorm_untilt, Curve.nnnorm_tilt_sub]; simp
@[simp] theorem coords_none : ‖coords M d y a none z‖₊ ≤ 1 ↔ ‖z.base - y‖₊ ≤ pw d.2 := by rw [nn_coords, div_le_one (negPower_pos _)]
@[simp] theorem coords_some {j} : ‖coords M d y a (some j) z‖₊ ≤ 1 ↔ ‖gap M j (a j) z‖₊ ≤ pw d.1 := by simp [coords, div_le_one]
theorem coords_le : (∀ j, ‖coords M d y a j z‖₊ ≤ 1) ↔ ‖z.base - y‖₊ ≤ pw d.2 ∧ ∀ j, ‖gap M j (a j) z‖₊ ≤ pw d.1 := by simp [Option.forall]
@[simp] theorem coords_smul (γ : SL(m + 1, ℚ_[ℓ])) (j) : coords M d y a j (γ • z) = coords M d y a j z := by cases j <;> simp [coords]
theorem card_coords : Fintype.card (Option (Fin 2 × Fin m)) = 2 * (m + 1) - 1 := by simp; omega

def radii : Filter (ℚ × ℚ) := atTop.curry atTop

instance : radii.NeBot := frequently_true_iff_neBot _ |>.1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))

theorem tendsto_powNeg_atTop_zero : Tendsto (fun q : ℚ => pw q) atTop (𝓝 0) := NNReal.nhds_zero_basis.tendsto_right_iff.2 fun _ p =>
  let ⟨q, _, l⟩ := exists_btwn p; (eventually_ge_atTop q).mono fun _ k => l.trans_le' (by simpa)

theorem radii_first {P : ℝ≥0 → Prop} (h : ∀ᶠ δ in 𝓝 0, P δ) : ∀ᶠ d in radii, P (pw d.1) := eventually_curry_iff.2 ((tendsto_powNeg_atTop_zero.eventually h).mono fun _ h => .of_forall fun _ => h)
theorem radii_second {P : ℚ → ℝ≥0 → Prop} (h : ∀ q, ∀ᶠ δ in 𝓝 0, P q δ) : ∀ᶠ d in radii, P d.1 (pw d.2) := eventually_curry_iff.2 (.of_forall fun q => tendsto_powNeg_atTop_zero.eventually (h q))
theorem radii_le : ∀ᶠ d in radii, pw d.2 ≤ pw d.1 := radii_second fun q => eventually_le_nhds (negPower_pos q)

variable (M V) in
structure Plain : Prop where
  bounded : Bounded V
  affine : Affine M V
  factor (k) : ∃ i, Above V (·.factor k i)

theorem Plain.subset (h : Plain M V) (l : B ⊆ V) : Plain M B := ⟨h.1.subset l, h.2.subset l, fun k => (h.3 k).imp fun _ h => h.subset l⟩

theorem fine_plain (b : Bounded B) (A : Affine M B) : ∀ᶠ V in fine B, Plain M V := by
  filter_upwards [fine_bounded b, eventually_all.2 fun k => (slow_form b k _).above (A k), eventually_all.2 (fine_factor b)] with V using .mk

variable (M B N C d) in
def system : Set (Pt (m + 1) → Cl) := {f | ∃ x ∈ B, ∃ a, (∀ j, a j ∈ sums N C) ∧ ∃ j, f = coords M d x.base a j}

theorem Plain.spanned (h : Plain M V) (b : Bounded B) : ∀ᶠ q in 𝓝[<] 1, Spanned V (system N C M B d) q := by
  choose i l using h.factor
  filter_upwards [eventually_all.2 fun k => spanned_gap h.1 h.2 (l k) N C d.1, Ico_mem_nhdsLT (powNeg_lt_one_iff.2 one_pos)] with q k o
  refine ((spanned_base h.1 (y := fun x : B => x.1.base) (by simpa using b.family_base.bdd) d.2 o).union ((k 0).union (k 1))).imp fun _ => .imp_right fun h => ?_
  rintro _ ⟨x, m, a, s, _ | ⟨k, i⟩, rfl⟩ <;> apply h
  · exact .inl ⟨⟨x, m⟩, rfl⟩
  · fin_cases k; exacts [.inr (.inl ⟨⟨i, _, s _⟩, rfl⟩), .inr (.inr ⟨⟨i, _, s _⟩, rfl⟩)]

theorem Rel.symm {ε a b} (h : Rel q ε a b) (l : q < 1) : Rel q ε b a := by rwa [Rel, max_eq_of_near l h, ← nnnorm_neg, neg_sub]

theorem Plain.leading (h : Plain M V) (j a) : Leading V (gap M j a) := let ⟨_, l⟩ := h.factor j.1; h.bounded.leading_ratio l _ (h.affine _)

theorem hasAnalyticLeadingTerm₂_drop {V : Set (Pt n)} {f} (h : Leading V f) (c) : HasAnalyticLeadingTerm V fun z => drop (f z / c) :=
  let ⟨_, o, k⟩ := h.mul (.const c⁻¹)
  (k 1 one_pos).imp fun _ => .imp_right fun k z m => akin_toC.1 ((akin_drop one_pos).symm.trans (.of_le one_pos o (k z m)))

theorem Plain.hasAnalyticLeadingTerm₂ (h : Plain M V) : ∀ j, HasAnalyticLeadingTerm V (coords M d y a j)
  | none => hasAnalyticLeadingTerm₂_drop (h.bounded.leading_tilt y) _
  | some _ => hasAnalyticLeadingTerm₂_drop (h.leading ..) _

theorem Plain.edge {S T} (h : Plain M V) (e : Edge S V T) (d y a) : Edge S {z ∈ V | ∀ j, ‖coords M d y a j z‖₊ ≤ 1} (T ∪ range (coords M d y a)) := by
  simpa only [forall_mem_range] using e.all (finite_range (coords M d y a)) (forall_mem_range.2 h.hasAnalyticLeadingTerm₂)

variable (b : Bounded B) (A : Affine M B) {s : Stage} {g : Pt (m + 1) → Cl} (hg : g ∈ s.polys _) {r : ℝ≥0} (p : 0 < r)
include b A hg p

theorem eventually_vertex (C) (v : V ∈ around B) : ∀ᶠ d in radii, ∀ z ∈ B, ∀ y a, Centred M z (pw d.1) C a → ‖z.base - y‖₊ ≤ pw d.2 →
    ∃ 𝒰 : Ultrafilter _, Free 𝒰.1 (coords M d y a) ∧ ∀ᶠ w in 𝒰, w ∈ V ∧ ‖g z - g w‖₊ ≤ r ∧ ∀ j, ‖coords M d y a j w‖₊ ≤ 1 := by
  obtain ⟨Z, u, b', A'⟩ := A.around b
  obtain ⟨δ, q, T, h⟩ := eventually_contact b' A' C (tight_near hg (half_pos p))
  filter_upwards [radii_le, radii_first (eventually_le_nhds q), radii_first (eventually_splits b A C ((fine_plain b A).and (fine_subset (inter_mem u v))))]
    with d l o split z hz y a c near
  obtain ⟨t, -, cover, split⟩ := split z hz a c
  obtain ⟨W, i, w⟩ := cover hz
  obtain ⟨⟨plain, sub⟩, edge⟩ := split W i
  obtain ⟨q, lo, hi⟩ := exists_btwn (max_lt (half_lt_self p) ((Finset.sup_lt_iff (s := {γ ∈ T | ‖g z - g (γ • z)‖₊ < r}) p).2 fun _ m => (Finset.mem_filter.1 m).2))
  rw [max_lt_iff] at lo
  have base {w : Pt (m + 1)} (h : ‖w.base - y‖₊ ≤ pw d.2) : ‖w.base - z.base‖₊ ≤ pw d.1 := by simpa using (nn_sub_le h near).trans l
  have E := (((plain.edge edge d y a).subset (V := univ) fun w m => (coords_le.1 m.1.2).imp_left base).le (e := fun w => (g z - g w) / scalar q)
    (.of_analytic (analytic_mul₂ ((analytic _).sub_mem (analytic_const _) ⟨s, .of_polys hg⟩) (analytic_const _)))).drop fun w k _ => k.2.lt_of_ne fun e => by
      replace e : ‖g z - g w‖₊ = pw q := eq_of_div_eq_one (by simpa using e)
      obtain ⟨x, y⟩ := coords_le.1 k.1.2
      obtain ⟨γ, i, h⟩ := h z (subset_of_around u hz) w (sub k.1.1).1 ((base x).trans o) a fun j => ⟨(c j).1, (c j).2.2.trans o, (y j).trans o⟩
      have : ‖g z - g (γ • z)‖₊ = pw q := e ▸ Rigid.eq_right (by simpa [e] using lt_trans h lo.1)
      exact lo.2.not_ge (Finset.le_sup_of_le (Finset.mem_filter.2 ⟨i, this.trans_lt hi⟩) this.ge)
  obtain ⟨𝒰, t, i, f, h⟩ := (E.toProper (subset_univ _)).shilov_exists_max_at_free_vertex E.affinoid (analytic_const 0) ⟨z, ⟨w, coords_le.2 ⟨near, fun j => (c j).2.2⟩⟩, by simp⟩
  exact ⟨𝒰, free_of_range f (by simpa only [empty_union] using i) (by simp; omega), h.mono fun w h => ⟨(sub h.1.1.1).2, hi.le.trans' (by simpa [div_le_one] using h.1.2), h.1.1.2⟩⟩

theorem eventually_partner (C) (v : V ∈ around B) : ∃ q < 1, ∀ᶠ d in radii, ∀ z ∈ B, ∀ y, ∀ a : Centres m C, ‖z.base - y‖₊ ≤ pw d.2 →
    ∃ 𝒰 : Ultrafilter _, Moves 𝒰.1 (coords M d y a none) ∧ ∀ᶠ w in 𝒰, w ∈ V ∧ ‖g z - g w‖₊ ≤ r ∧ ∀ j, Rel q (pw d.1) (gap M j (a.1 j) z) (gap M j (a.1 j) w) := by
  obtain ⟨Z, u, b', A'⟩ := A.around b
  obtain ⟨q, o, blur⟩ := b'.blur_le
  obtain ⟨D, centre⟩ := exists_centred b A
  have T : Tendsto (Prod.map (· + 1) id) radii radii := fun _ h => eventually_curry_iff.2 ((tendsto_atTop_add_const_right _ 1 tendsto_id).eventually (eventually_curry_iff.1 h))
  refine ⟨q, o, ?_⟩
  filter_upwards [T.eventually (eventually_vertex b A hg p D (inter_mem u v)), radii_second fun d => eventually_all.2 fun j : Fin 2 × Fin m =>
    leg_lead b (f := fun p : Centres m D × Centres m C => p.1.1 j - p.2.1 j) (sub_mem (comp_mem_circleBoundedFamilies (centres_mem_boundedFamilies j) Prod.fst ⊤) (comp_mem_circleBoundedFamilies (centres_mem_boundedFamilies j) Prod.snd ⊤)) j.1 (negPower_pos (d + 1 : ℚ))]
    with d h lead z m y a near
  obtain ⟨_, c⟩ := centre _ (negPower_pos (d.1 + 1 : ℚ))
  obtain ⟨a', c, -⟩ := c z m
  obtain ⟨𝒰, f, h⟩ := h z m y a' c near
  refine ⟨𝒰, free_moves f none, h.mono fun w ⟨i, e, h⟩ => ⟨i.2, e, fun j => ?_⟩⟩
  have m' := subset_of_around u m
  have key {w} (i : w ∈ Z) (k : ‖w.base - z.base‖₊ ≤ pw d.2) (h : ‖gap M j (a' j) w‖₊ ≤ pw (d.1 + 1 : ℚ)) :
      Rel q (pw d.1) (untilt ((z.side j.1).lead (a' j - a.1 j))) (gap M j (a.1 j) w) := by
    have l (t) : pw (d.1 + 1 : ℚ) ≤ q * max (pw d.1) t := by grw [← le_max_left, ← blur z m', ← Roots.le_blur]; simp [pw_add, mul_comm]
    rw [Rel, ← nnnorm_neg, neg_sub, nnnorm_untilt]
    exact gap_near (b'.log_ne i) (A'.ne i _) (h.trans (l _)) ((lead j (⟨a', fun j => (c j).1⟩, a) z m w k).trans (max_le (l _) (mul_le_mul' (blur z m') (by simp))))
      (mul_le_mul' (blur w i) (le_max_right ..))
  obtain ⟨k, h⟩ := coords_le.1 h
  exact ((key m' (by simp) (c j).2.2).symm o).trans (key i.1 (by simpa using nn_sub_le k near) (h j)) o.le

theorem eventually_sparse (C) : ∀ᶠ d in radii, ∀ N, Sparse (genericPieceFilter some
    {t | ∃ x ∈ B, ∃ a, (∀ j, a j ∈ sums N C) ∧ ∃ c : _ → Cl, c none = 1 ∧ (∀ j, ‖c j‖₊ ≤ 1) ∧ t = fun j z => c j * coords M d x.base a j z}) B g r := by
  obtain ⟨t, f, plain, v, -⟩ := exists_cover b (fine_plain b A)
  obtain ⟨q, o, h⟩ := eventually_partner b A hg p C v
  have l := max_lt o (powNeg_lt_one_iff.2 one_pos)
  refine h.mono fun d h N => .partner (𝒯 := multiples (system N C M B d)) (.sUnion f fun V m => ?_) l ?_
  · obtain ⟨q, k, o⟩ := (((plain V m).2.spanned b).and self_mem_nhdsWithin).exists
    exact k.multiples.sparse o (plain V m).2.bounded card_coords ⟨s, .of_polys hg⟩ p
  rintro _ ⟨x, m, a, s, c, one, le, rfl⟩
  refine ⟨fun j => ⟨_, le j, _, ⟨x, m, a, s, j, rfl⟩, rfl⟩, fun z m k => ?_⟩
  obtain ⟨𝒰, f, h⟩ := h z m x.base ⟨a, fun j => gauss_sums (s j)⟩ (by simpa [one] using k none)
  refine ⟨𝒰, by simpa only [one, one_mul], h.mono fun w h => ⟨h.1, h.2.1, fun j => ?_⟩⟩
  have D (a) : Rel (max q (pw 1)) 1 a (toC (drop a)) := .of_le (drop_near a) (le_max_right ..)
  have := ((((D _).symm l).trans (Rel.mul (c := (toC (scalar d.1))⁻¹) (le_trans (h.2.2 j) (mul_le_mul_left (le_max_left ..) _)) (by simp)) l.le).trans (D _) l.le).mul
    (c := toC (c (some j))) (r := 1) (by simpa using le _)
  simp only [Rel, ← map_mul, ← map_sub, nnnorm_toC, mul_comm _ (c _)] at this
  exact this.trans (mul_le_of_le_one_right' (max_le le_rfl (k (some j))))

end SteinbergForms.Leaf.Potential
