import Gln.GaussianModel.RankTwo.Leaf.Tube.VanishingPolynomials
import Gln.GaussianModel.RankTwo.Leaf.Tube.JetsAndValues
import Gln.GaussianModel.RankTwo.Leaf.Tube.RandomTubePoint

noncomputable section
namespace RankTwoForms.Leaf.Tube
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Lattices ValuedField MeasureTheory Congruence.Rows

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (V : Place 𝓛.toFunctions K) (P : Ultrafilter Pt)
  (X : Marked 𝓛) (m : ℕ) (ρ : ℚ) {M L L' L'' : K.Mod Unit} {R : K.Sub Unit} {g : G} {h e b : ℝ}

def jetLen (R : K.Sub Unit) (L L' : K.Mod Unit) (g : G) : ℝ :=
  len (L • V.polyLat m ρ) (L' • V.polyLat m ρ ⊔ sub (V.emb (X.jet g m) ⊔ R.pow (Fin m))) / m

def gap (R : K.Sub Unit) (L L' : K.Mod Unit) (g : G) : ℝ := jetLen V X m ρ R L L' g - tubeLen P (fun z => V.tube X z ⊔ R) L L' g

variable (𝒜) in
structure Layer (e : ℝ) (L L' : K.Mod Unit) : Prop where
  nonneg : 0 ≤ e
  le : L' ≤ L
  ge : twist e L ≤ L'
  off : Lies 𝒜.sitesᶜ L
  off' : Lies 𝒜.sitesᶜ L'

def Compares (M : K.Mod Unit) (h : ℝ) (g : G) (b : ℝ) : Prop := ∀ ⦃S R e L L'⦄, Lies S M → On (𝒜.sites ∪ X.sites ∪ S)ᶜ R → Layer 𝒜 e L L' →
  twist h M ≤ L' → twist h L ≤ M → |gap V P X m ρ R L L' g| ≤ e * (1 - rk R) * b

def error (M : K.Mod Unit) (h : ℝ) (g : G) : ℝ := sInf {b | 0 ≤ b ∧ Compares V P X m ρ M h g b}

variable {V P X m ρ}

@[simp] theorem gap_lower_int {a : FldInt} : gap V P X m ρ R L L' (g * slide (a : Adele)) = gap V P X m ρ R L L' g := by simp [gap, jetLen, tubeLen]

@[simp] theorem error_lower_int {a : FldInt} : error V P X m ρ M h (g * slide (a : Adele)) = error V P X m ρ M h g := by simp [error, Compares]

theorem gap_bot : gap V P X m ρ ⊥ L L' g =
    len (L • V.polyLat m ρ) (L' • V.polyLat m ρ ⊔ sub (V.emb (X.jet g m))) / m - tubeLen P (V.tube X) L L' g := by simp [gap, jetLen]

namespace Layer
variable (l : Layer 𝒜 e L L')
include l

theorem swap : Layer 𝒜 e L' (twist e L) := ⟨l.nonneg, l.ge, by simpa using l.le, l.off', by simpa using l.off⟩

theorem smul_le : L' • V.polyLat m ρ ≤ L • V.polyLat m ρ ∧ L • V.polyLat m ρ ≲ L' • V.polyLat m ρ :=
  have := V.lies_polyLat m ρ; have ⟨_, a, b, _, _⟩ := l
  ⟨smul_le_left a, e, twist_smul e L (V.polyLat m ρ) ▸ smul_le_left b⟩

theorem continuous_gap (p : (P : Filter Pt) ≤ generic) : Continuous (gap V P X m ρ R L L') := by
  refine .sub (.div_const ?_ _) (continuous_tubeLen P ((tubeContinuous V X p).sup (.const R)) ⟨e, l.ge⟩)
  obtain ⟨d, q, k⟩ := (l.smul_le (V := V) (m := m) (ρ := ρ)).2.exists_pos
  have := (LipschitzWith.of_dist_le' (f := fun A => len (L • V.polyLat m ρ) (L' • V.polyLat m ρ ⊔ sub A)) (abs_len_sup_sub_le q.le k)).continuous
  exact this.comp (f := fun g => V.emb (X.jet g m) ⊔ R.pow _) (by fun_prop)

theorem jetLen_add (l' : Layer 𝒜 h L' L'') : jetLen V X m ρ R L L' g + jetLen V X m ρ R L' L'' g = jetLen V X m ρ R L L'' g := by
  rw [jetLen, jetLen, ← add_div, values_add l.smul_le.1 l'.smul_le.1 (l.smul_le.2.trans l'.smul_le.2), jetLen]

theorem tubeLen_add (l' : Layer 𝒜 h L' L'') (A) : tubeLen P A L L' g + tubeLen P A L' L'' g = tubeLen P A L L'' g := by
  simp only [tubeLen, ← Weight.map_add, values_add l.le l'.le (Within.trans ⟨e, l.ge⟩ ⟨h, l'.ge⟩)]

theorem add_swap (p : (P : Filter Pt) ≤ generic) (n : 1 ≤ m) (w : L ≲ ball 0 ∧ ball 0 ≲ L) (r : On (𝒜.sites ∪ X.sites)ᶜ R) (g) :
    jetLen V X m ρ R L L' g + jetLen V X m ρ R L' (twist e L) g = e * (1 - rk R) * X.r g ∧
    tubeLen P (fun z => V.tube X z ⊔ R) L L' g + tubeLen P (fun z => V.tube X z ⊔ R) L' (twist e L) g = e * (1 - rk R) * X.r g := by
  have s : span L = ⊤ := by simpa using w.2.span_le
  rw [l.jetLen_add l.swap, l.tubeLen_add l.swap]
  constructor
  · rw [jetLen, twist_smul, len_twist_values _ _ l.nonneg (smul_polyLat_within V w l.off m ρ).1]
    have := rk_sup_pow (On.indep_compl (V.emb.on (X := X.jet g m) (Class.reindex _ (X.on_jets g m 0))) r)
    simp [s, exc, this, rk_jet]; field_simp; ring
  refine ultrafilterLimitMean_eq (((tendsto_excess_tube V X p g).const_mul _).congr fun z => ?_)
  rw [len_twist_values _ _ l.nonneg w.1, s]
  simp [exc, (On.indep_compl (On.inr (V.on_tube X (g, z))) r).rk_sup]; ring

end Layer

section
variable (p : (P : Filter Pt) ≤ generic) (n : 1 ≤ m) (w : M ≲ ball 0 ∧ ball 0 ≲ M)
include p n w

theorem compares_of_le (k : ∀ ⦃S R e L L'⦄, Lies S M → On (𝒜.sites ∪ X.sites ∪ S)ᶜ R → Layer 𝒜 e L L' → e ≤ 2 * |h| → twist h M ≤ L → twist h L ≤ M →
    -gap V P X m ρ R L L' g ≤ e * (1 - rk R) * b) (z : 0 ≤ b) : Compares V P X m ρ M h g b := by
  intro S R e L L' s r l a c
  have l' : Layer 𝒜 (min e (2 * |h|)) L L' := ⟨le_min l.nonneg (by positivity), l.le,
    min_rec' (twist · L ≤ L') l.ge (by grw [← a, ← c, twist_twist]; exact twist_le_twist (by linarith [le_abs_self h]) le_rfl), l.off, l.off'⟩
  have x := k s r l' (min_le_right ..) (a.trans l.le) c
  have y := k s r l'.swap (min_le_right ..) a ((twist_le_twist le_rfl l.le).trans c)
  have := l'.add_swap (V := V) (X := X) (ρ := ρ) (R := R) p n ⟨.trans ⟨h, c⟩ w.1, w.2.trans ⟨h, a.trans l.le⟩⟩ (by sites) g
  have u := mul_le_mul_of_nonneg_right (min_le_left e (2 * |h|)) (mul_nonneg (sub_nonneg.2 (rk_le_one R)) z)
  unfold gap at *
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem compares_r : Compares V P X m ρ M h g (X.r g) := by
  refine compares_of_le p n w (fun S R e L L' s r l _ a c => ?_) (X.r_mem g).1
  have := l.add_swap (V := V) (X := X) (ρ := ρ) (R := R) p n ⟨.trans ⟨h, c⟩ w.1, w.2.trans ⟨h, a⟩⟩ (by sites) g
  have : 0 ≤ jetLen V X m ρ R L L' g := div_nonneg (len_nonneg ..) m.cast_nonneg
  unfold gap; linarith [(tubeLen_mem P (fun z => V.tube X z ⊔ R) g ⟨e, l.swap.ge⟩).1]

theorem error_le_iff : error V P X m ρ M h g ≤ b ↔ 0 ≤ b ∧ Compares V P X m ρ M h g b := by
  have B : BddBelow {b | 0 ≤ b ∧ Compares V P X m ρ M h g b} := ⟨0, fun _ => And.left⟩
  refine ⟨fun l => ?_, fun k => csInf_le B k⟩
  have ⟨a, c⟩ := IsClosed.csInf_mem (s := {b | 0 ≤ b ∧ Compares V P X m ρ M h g b}) (by
    simp only [Compares, Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_Ici.inter (by (iterate 10 refine isClosed_iInter fun _ => ?_); exact isClosed_le (by fun_prop) (by fun_prop)))
    ⟨_, (X.r_mem g).1, compares_r p n w⟩ B
  exact ⟨a.trans l, fun S R e L L' s r k x y => (c s r k x y).trans (mul_le_mul_of_nonneg_left l (mul_nonneg k.nonneg (sub_nonneg.2 (rk_le_one R))))⟩

theorem compares_error : Compares V P X m ρ M h g (error V P X m ρ M h g) := ((error_le_iff p n w).1 le_rfl).2

theorem error_mem (g) : error V P X m ρ M h g ∈ Set.Icc 0 (X.r g) :=
  ⟨((error_le_iff p n w).1 le_rfl).1, (error_le_iff p n w).2 ⟨(X.r_mem g).1, compares_r p n w⟩⟩

theorem bdd_error : Bdd (error V P X m ρ M h) := .of_mem fun g => ⟨(error_mem p n w g).1, (error_mem p n w g).2.trans (X.r_mem g).2⟩

theorem measurable_error : Measurable (error V P X m ρ M h) := measurable_of_Iic fun b => IsClosed.measurableSet <| by
  simp only [Set.preimage, Set.mem_Iic, error_le_iff p n w, Compares, Set.ofPred_and, Set.ofPred_forall]
  refine isClosed_const.inter ?_
  iterate 10 refine isClosed_iInter fun _ => ?_
  exact isClosed_le (Layer.continuous_gap ‹_› p).abs continuous_const

end

theorem Compares.sup (c : Compares V P X m ρ M h g b) {S} (o : Lies 𝒜.sitesᶜ M) (s : Lies S M) (r : On (𝒜.sites ∪ X.sites ∪ S)ᶜ R) (l : Layer 𝒜 e L L')
    (z : 0 ≤ h) (x : twist h M ⊔ sub R ≤ L') (y : twist h L ≤ M ⊔ sub R) : |gap V P X m ρ ⊥ L L' g| ≤ e * (1 - rk R) * b := by
  have ⟨_, _, _, _, _⟩ := l
  have := V.lies_polyLat m ρ
  have E {N} (a : L' ≤ N) (b : N ≤ L) : N = N ⊓ twist (-h) M ⊔ sub R := by
    rw [inf_sup_assoc_of_le _ ((le_sup_right.trans x).trans a), inf_of_le_left (b.trans (by simpa using twist_le_iff.1 y))]
  have k {ι : Type} [Finite ι] (A B : K.Mod ι) (R J : K.Sub ι) : len (A ⊔ sub R) (B ⊔ sub R ⊔ sub J) = len A (B ⊔ sub (J ⊔ R)) := by
    rw [len_sup_of_le (le_sup_of_le_left le_sup_right), Hom.map_sup, sup_right_comm, sup_assoc]
  convert c s r (L := L ⊓ twist (-h) M) (L' := L' ⊓ twist (-h) M) ⟨l.nonneg, inf_le_inf_right _ l.le,
    (Hom.map_inf ..).trans_le (inf_le_inf l.ge (twist_le _ l.nonneg)), by sites, by sites⟩
    (le_inf (le_sup_left.trans x) (twist_le_twist (by linarith) le_rfl)) (twist_le_iff.2 inf_le_right) using 2
  conv_lhs => rw [E l.le le_rfl, E le_rfl l.le]
  rw [gap_bot, sup_smul_eq, sup_smul_eq]
  simp only [sub_smul_eq, V.span_polyLat, top_inf_eq, k, gap, jetLen, tubeLen]

variable {H : Heights 𝓛.toFunctions} {O : Origin V} (S : Sheets H O) (link : O.Linked) {k : ℕ}
include link

theorem integral_error_le (n : 1 ≤ m) (w : M ≲ ball 0 ∧ ball 0 ≲ M) (o : Lies 𝒜.sitesᶜ M) (z : 0 ≤ h) (u : 4 * h < k * (ρ - S.critical)) :
    ∃ C, ∀ (X : Marked 𝓛) g δ c, H.Near (X.fn g) δ c →
      ∫ φ in Adele.cell 1, error V (S.point ρ) X m ρ M h (g * slide φ) ≤ X.r g * k / m + 2 * (2 * X.r g + c + C * δ) / k := by
  have q : (0 : ℝ) < k := k.cast_nonneg.lt_of_ne fun e => by rw [← e] at u; linarith
  obtain ⟨t, a, b⟩ := exists_rat_btwn (show S.critical < ρ - 4 * h / k by linarith [(div_lt_iff₀' q).2 u])
  have d : (0 : ℝ) < ρ - t := by linarith [show 0 ≤ 4 * h / k by positivity]
  replace b : 4 * h ≤ k * (ρ - t) := (div_le_iff₀' q).1 (by linarith)
  have p := (S.over ρ).generic
  obtain ⟨C, T⟩ := schwarz (t' := ρ) S w o n q.le a (by simpa using d)
  refine ⟨C, fun X g δ c near => le_of_forall_pos_le_add fun η e => ?_⟩
  obtain ⟨Y, y, on, ex, short⟩ := exists_relations X g link n k
  obtain ⟨j, ε, e, e', J, short⟩ := short (η * k / 2) (by positivity)
  specialize T near e e' y short
  have W := smul_polyLat_within V w o m ρ
  have σc := continuous_length_inf (V := V) (fn_withPolys (X.fn_fn g) m e) p y (within_twist (k * (ρ - t)) (M • V.polyLat m ρ)) W.1
  have σt (θ) := V.tendsto_length (withPolys 𝒜 m ε (X.fn g)) (S.point ρ) (M • V.polyLat m ρ ⊓ sub (V.emb (Y θ))) (twist (k * (ρ - t)) (M • V.polyLat m ρ)) θ
  obtain ⟨σ, E⟩ : ∃ σ : Angle → ℝ, ∀ θ, V.length (withPolys 𝒜 m ε (X.fn g)) (S.point ρ) (M • V.polyLat m ρ ⊓ sub (V.emb (Y θ)))
    (twist (k * (ρ - t)) (M • V.polyLat m ρ)) θ = σ θ := ⟨_, fun _ => rfl⟩
  simp only [E] at T σc σt
  trans ∫ θ, (X.r g * k / m + 2 / (k * ε) * (σ θ / (ρ - t))); swap
  · grw [integral_add (integrable_const _) (integrable_circle _), integral_const_mul, T, integral_const, volume_circle, one_smul]
    apply le_of_eq; field_simp; ring
  rw [integral_circle]
  refine integral_mono_of_nonneg (.of_forall fun _ => (error_mem p n w _).1) (integrable_cell (by fun_prop)) (.of_forall fun φ => ?_)
  have := (X.r_mem g).1
  have := ge_of_tendsto' (σt φ) fun _ => len_nonneg ..
  refine (error_le_iff p n w).2 ⟨by positivity, compares_of_le p n w (fun U R D L L' s r l D' x x' => ?_) (by positivity)⟩
  rw [abs_of_nonneg z] at D'
  have := V.lies_polyLat m ρ
  have v := values_le (S.over ρ) e (e'.trans (mod_cast n)) J l.off l.off' (.trans ⟨h, x'⟩ w.1) l.le l.nonneg l.ge
    (a := fun z => V.tube X (g * slide φ, z) ⊔ R) (fun z => by sites [V.on_tube X (g * slide φ, z), X.disjoint])
    (V.emb (jetAt X g m φ) ⊔ R.pow _) (V.emb (Y φ) ⊔ R.pow _) (((σt φ).const_mul (2 * D * (1 - rk R))).div_const (k * (ρ - t))) fun z => by
      rw [le_div_iff₀' (by positivity)]
      simpa [withPolys, V.tube_lower, sup_assoc, pow_sup] using loss_le (S := 𝒜.sites ∪ X.sites ∪ U) (h := h) (L := L • V.polyLat m ρ) (M := M • V.polyLat m ρ)
        (Y := V.emb (Y φ)) (B := V.emb (𝒜.zeros m z.2 ε) ⊔ (V.tube X (g * slide φ, z)).pow _)
        (have := l.off; twist_smul h M (V.polyLat m ρ) ▸ smul_le_left x) (have := l.off; twist_smul h L (V.polyLat m ρ) ▸ smul_le_left x') l.nonneg (by linarith) b W.1
        (by simpa using W.2.span_le) (by sites) (On.inl (V.emb.on (on φ))) (by sites [V.on_tube X (g * slide φ, z), V.emb.on (on_zeros 𝒜 m z.2 ε)]) r
  have := sub_nonneg.2 (rk_le_one R)
  have := l.nonneg
  grw [excess_sup_pow₂ (On.indep_compl (On.inl (V.emb.on (X := jetAt X g m φ) (Class.reindex _ (X.on_jets g m φ)))) r) (On.indep_compl (On.inl (V.emb.on (on φ))) r),
    show exc (V.emb (jetAt X g m φ)) (V.emb (Y φ)) ≤ k * X.r g by simpa using ex φ, ← le_div_iff₀' (by positivity)] at v
  grw [gap, neg_sub, tubeLen, v, jetLen, jet_lower, eq_div_of_mul_eq e.ne' J]
  apply le_of_eq; field_simp; ring

theorem long_error_le {d : G → ℝ} (x : X.Sharp H d) (n : 1 ≤ m) (w : M ≲ ball 0 ∧ ball 0 ≲ M) (o : Lies 𝒜.sitesᶜ M) (z : 0 ≤ h)
    (u : 4 * h < k * (ρ - S.critical)) (η : ℝ) (e : 0 < η) :
    ∀ᶠ g in long, ∫ φ in Adele.cell 1, error V (S.point ρ) X m ρ M h (g * slide φ) ≤ X.r g * (k / m + 2 * (d g + 2) / k) + η := by
  obtain ⟨C, c⟩ := integral_error_le S link n w o z u
  obtain ⟨δ, -, l, x⟩ := x.near (2 * (1 + C) / k) e
  exact x.mono fun g x => (c X g _ _ x).trans (by linear_combination l)

theorem mean_error_le {d : ℝ} {𝒰 : Ultrafilter ℝ} (U : (𝒰 : Filter ℝ) ≤ atTop) (x : X.Sharp H fun _ => d) (n : 1 ≤ m) (w : M ≲ ball 0 ∧ ball 0 ≲ M)
    (o : Lies 𝒜.sitesᶜ M) (z : 0 ≤ h) (u : 4 * h < k * (ρ - S.critical)) :
    mean 𝒰 (error V (S.point ρ) X m ρ M h) ≤ mean 𝒰 X.r * (k / m + 2 * (d + 2) / k) :=
  have p := (S.over ρ).generic
  (mean_le_of_long U (fun _ _ => error_lower_int) (long_error_le S link x n w o z u) (measurable_error p n w) (bdd_error p n w)).trans_eq (Weight.mul_const ..)

theorem integral_gap_le (X : Marked 𝓛) (u : S.critical < ρ) {η : ℝ} (q : 0 < η) : ∀ᶠ m in atTop, ∀ g e L L', Layer 𝒜 e L L' → L ≲ ball 0 ∧ ball 0 ≲ L →
    ∫ φ in Adele.cell 1, |gap V (S.point ρ) X m ρ ⊥ L L' (g * slide φ)| ≤ η * e := by
  have p := (S.over ρ).generic
  have t (c : ℝ) : ∀ᶠ k : ℕ in atTop, c / k ≤ η / 2 := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const (half_pos q)
  obtain ⟨k, a, b⟩ := ((t (2 * (2 + X.size))).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 u)).eventually_gt_atTop (4 * 1))).exists
  filter_upwards [t k, eventually_ge_atTop 1] with m c n g
  have i {e L L'} (l : Layer 𝒜 e L L') : IntegrableOn (fun φ : Adele => |gap V (S.point ρ) X m ρ ⊥ L L' (g * slide φ)|) (Adele.cell 1) :=
    integrable_cell ((l.continuous_gap p).comp (by fun_prop)).abs
  have thin {e L L'} (l : Layer 𝒜 e L L') (w : L ≲ ball 0 ∧ ball 0 ≲ L) (o : e ≤ 1) :
      ∫ φ in Adele.cell 1, |gap V (S.point ρ) X m ρ ⊥ L L' (g * slide φ)| ≤ η * e := by
    obtain ⟨C, h⟩ := integral_error_le S link n w l.off zero_le_one b
    refine (integral_mono (g := fun φ => error V (S.point ρ) X m ρ L 1 (g * slide φ) * e) (i l)
      ((integrable_leaf g (measurable_error p n w) (bdd_error p n w)).mul_const e) fun φ => ?_).trans ?_
    · simpa [mul_comm] using compares_error p n w (lies_univ L) (Class.bot _) l ((twist_le_twist o le_rfl).trans l.ge) (twist_le L zero_le_one)
    have := l.nonneg
    grw [integral_mul_const, h X g 0 _ (.of_le (X.fn_fn g) le_rfl (H.le_size (X.size_fn g))), (X.r_mem g).2]
    gcongr; linear_combination a + c
  intro e
  obtain ⟨j, o⟩ := exists_nat_ge e
  induction j generalizing e with
  | zero => exact fun _ _ l w => thin l w (o.trans (by simp))
  | succ j ih => ?_
  intro L L' l w
  obtain x | x := le_total e 1; · exact thin l w x
  have s : Lies 𝒜.sitesᶜ (L' ⊔ twist 1 L) := by sites [l.off, l.off']
  have l₁ : Layer 𝒜 1 L (L' ⊔ twist 1 L) := ⟨zero_le_one, sup_le l.le (twist_le _ zero_le_one), le_sup_right, l.off, s⟩
  have l₂ : Layer 𝒜 (e - 1) (L' ⊔ twist 1 L) L' := ⟨sub_nonneg.2 x, le_sup_left, by simp [twist_twist, l.ge, twist_le _ (sub_nonneg.2 x)], s, l.off'⟩
  refine (integral_mono (i l) ((i l₁).add (i l₂)) fun φ => .trans ?_ (abs_add_le ..)).trans ?_
  · simp only [gap, ← add_sub_add_comm, l₁.jetLen_add l₂, l₁.tubeLen_add l₂, le_rfl]
  rw [integral_add' (i l₁) (i l₂)]
  linarith [thin l₁ w le_rfl, ih _ (by simpa using o) _ _ l₂ ⟨l₁.le.trans_within w.1, w.2.trans ⟨1, l₁.ge⟩⟩]

end RankTwoForms.Leaf.Tube
