import Gln.GaussianModel.SteinbergForms.Theta.Torus.Defs
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Main

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology Maass Abelian Matrix
open Fintype (card)
open scoped ComplexOrder Matrix.Norms.Elementwise Pointwise

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] (A : Torus V ι) (Λ : Submodule ℤ V) {τ : Scale} {L L' X : Matrix ι ι ℂ} {H H' : τ → Matrix ι ι ℂ}

theorem eventually_posDef (p : L.PosDef) : ∀ᶠ X in 𝓝 L, X.IsHermitian → X.PosDef := by
  have c : Continuous fun q : Matrix ι ι ℂ × (ι → ℂ) => (star q.2 ⬝ᵥ q.1 *ᵥ q.2).re := by fun_prop
  filter_upwards [(isCompact_sphere (0 : ι → ℂ) 1).eventually_forall_of_forall_eventually (P := fun X z => 0 < (star z ⬝ᵥ X *ᵥ z).re) fun z m =>
    (c.tendsto (L, z)).eventually_const_lt (p.re_dotProduct_pos (ne_zero_of_mem_unit_sphere ⟨z, m⟩))] with X h k
  refine .of_dotProduct_mulVec_pos k fun z n => Complex.pos_iff.2 ⟨?_, (k.im_star_dotProduct_mulVec_self z).symm⟩
  simpa [mulVec_smul, n] using h (‖z‖⁻¹ • z) (by simp [norm_smul, n])

def classes : AddSubgroup (Matrix ι ι ℂ) := .ofSub {H | H.IsHermitian ∧ A.Divisible Λ H 24} ⟨0, isHermitian_zero, fun _ _ _ _ => ⟨0, by simp⟩⟩
  fun _ a _ b => sub_eq_add_neg (G := Matrix ι ι ℂ) .. ▸ ⟨a.1.sub b.1, a.2.sub b.2⟩

structure Classes (L : Matrix ι ι ℂ) (H : τ → Matrix ι ι ℂ) : Prop where
  mem : ∀ᶠ i in τ.𝒰, H i ∈ classes A Λ
  tendsto : Tendsto (fun i => (τ.N i : ℝ)⁻¹ • H i) τ.𝒰 (𝓝 L)

variable [Λ.IsLattice ℚ]

theorem exists_round : ∃ R, ∀ X ∈ Submodule.span ℝ {H | A.Rational H}, ∃ H ∈ classes A Λ, ‖H - X‖ ≤ R ∧ (X ∈ classes A Λ → H = X) := by
  obtain ⟨v, m, s, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (classes A Λ : Set (Matrix ι ι ℂ))
  refine ⟨∑ k, ‖v k‖, fun X h => ?_⟩
  by_cases z : X ∈ classes A Λ
  · exact ⟨X, z, by rw [sub_self, norm_zero]; positivity, fun _ => rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (s.ge ((Submodule.span_le (s := {H | A.Rational H})).2 (fun H (r : A.Rational H) =>
    let ⟨k, p, d⟩ := r.exists_divisible Λ 24 (by simp)
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ) |>.2 p.ne')).1 (Submodule.subset_span (by exact ⟨r.1.smul (.all _), by rwa [Nat.cast_smul_eq_nsmul]⟩))) h))
  refine ⟨∑ k, ⌊c k⌋ • v k, sum_mem fun k _ => zsmul_mem (m k) _, ?_, (z · |>.elim)⟩
  rw [norm_sub_rev, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun k _ => ?_
  grw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Int.self_sub_floor, Real.norm_eq_abs, Int.abs_fract, Int.fract_lt_one, one_mul]

theorem finite_classes (X) (R) : {H ∈ classes A Λ | ‖H - X‖ ≤ R}.Finite := by
  obtain ⟨n, b, rfl, -⟩ := A.exists_basis Λ
  let f (H : Matrix ι ι ℂ) (p : Fin n × Fin n) := A.form H (b p.1) (b p.2)
  refine .of_finite_image (f := f) ((Set.Finite.pi' fun p => ((isCompact_closedBall X R).image (f := (f · p)) (by unfold f Torus.form herm; fun_prop)
    |> Int.isClosedEmbedding_coe_real.isCompact_preimage |>.finite_of_discrete).image ((↑) : ℤ → ℝ)).subset ?_) fun H _ H' _ e => ?_
  · rintro _ ⟨H, ⟨m, l⟩, rfl⟩ p
    obtain ⟨k, e⟩ := m.2.int (Submodule.subset_span ⟨p.1, rfl⟩) (Submodule.subset_span ⟨p.2, rfl⟩)
    exact ⟨k, ⟨H, mem_closedBall_iff_norm.2 l, e⟩, e.symm⟩
  have im z w : (herm H z w).im = (herm H' z w).im := by
    rw [← (A.realBasis b).sum_repr z, ← (A.realBasis b).sum_repr w]
    simp only [herm, star_sum, star_smul, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, Complex.im_sum, Complex.smul_im,
      Torus.realBasis_apply]
    congr! 4 with j _ k; exact congr($e (_, _))
  classical
  ext j k; exact Complex.ext (by simpa [herm] using im (Pi.single k .I) (Pi.single j 1)) (by simpa [herm] using im (Pi.single k 1) (Pi.single j 1))

theorem exists_classes (τ) (h : L ∈ Submodule.span ℝ {H | A.Rational H}) : ∃ H, Classes (τ := τ) A Λ L H := by
  obtain ⟨R, r⟩ := exists_round A Λ
  choose H m l _ using fun i : τ => r _ (Submodule.smul_mem _ (τ.N i : ℝ) h)
  refine ⟨H, .of_forall m, tendsto_sub_nhds_zero_iff.1 ((τ.tendsto_cast.inv_tendsto_atTop.zero_smul_isBoundedUnder_le (isBoundedUnder_of ⟨R, l⟩)).congr fun i => ?_)⟩
  simp [smul_sub, (τ.N_pos i).ne']

variable {A Λ}

theorem tendsto_vol (t : Tendsto (fun i => (τ.N i : ℝ)⁻¹ • H i) τ.𝒰 (𝓝 L)) : Tendsto (fun i => A.vol Λ (H i) / τ.N i ^ card ι) τ.𝒰 (𝓝 (A.vol Λ L)) := by
  simpa [Function.comp_def, Torus.vol_smul, inv_mul_eq_div] using (Continuous.tendsto (f := A.vol Λ) (by classical unfold Torus.vol; fun_prop) L).comp t

namespace Classes
section
omit [Λ.IsLattice ℚ]

theorem add (a : Classes A Λ L H) (b : Classes A Λ L' H') : Classes A Λ (L + L') fun i => H i + H' i :=
  ⟨(a.1.and b.1).mono fun _ h => add_mem h.1 h.2, by simpa only [smul_add] using a.2.add b.2⟩

theorem sub (a : Classes A Λ L H) (b : Classes A Λ L' H') : Classes A Λ (L - L') fun i => H i - H' i :=
  ⟨(a.1.and b.1).mono fun _ h => sub_mem h.1 h.2, by simpa only [smul_sub] using a.2.sub b.2⟩

theorem nsmul (a : Classes A Λ L H) (k : ℕ) : Classes A Λ (k • L) fun i => k • H i :=
  ⟨a.1.mono fun _ h => nsmul_mem h k, by simpa only [smul_comm k] using a.2.nsmul k⟩

theorem eventually_le (h : Classes A Λ L H) {w : ℝ} (x : X.IsHermitian) (p : (w • X - L).PosDef) : ∀ᶠ i in τ.𝒰, ((w * τ.N i) • X - H i).PosSemidef := by
  filter_upwards [h.1, (h.2.const_sub _).eventually (eventually_posDef p)] with i m p
  simpa [(τ.N_pos i).ne', smul_sub, smul_smul, mul_comm] using (p ((x.smul (.all _)).sub (m.1.smul (.all _)))).posSemidef.smul (Nat.cast_nonneg (α := ℝ) (τ.N i))

theorem ample (h : Classes A Λ L H) (p : L.PosDef) : ∀ᶠ i in τ.𝒰, A.Ample Λ (H i) := by
  filter_upwards [h.1, h.2.eventually (eventually_posDef p)] with i m p
  exact ⟨by simpa [(τ.N_pos i).ne'] using (p (m.1.smul (.all _))).smul (Nat.cast_pos (α := ℝ) |>.2 (τ.N_pos i)), m.2⟩
end

theorem exists_pieces (τ : Scale) (p : L.PosDef) : ∃ S : Set (Matrix ι ι ℂ), S.Finite ∧ (∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, A.Ample Λ (X + Y - Z)) ∧
    ∀ {w : ℝ} {H}, 0 < w → Classes A Λ (w • L) H → ∀ᶠ i in τ.𝒰, ∃ n : ℕ, n + 1 ≤ w * τ.N i ∧ ∃ X : ℕ → Matrix ι ι ℂ, (∀ k, X k ∈ S) ∧ ∑ k ∈ .range (n + 2), X k = H i := by
  obtain ⟨R, r⟩ := exists_round A Λ
  obtain ⟨ε, e0, e⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_posDef p)
  obtain ⟨m, m0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const e0).eventually_ge_atTop (12 * R))).exists
  refine ⟨_, finite_classes A Λ ((m : ℝ) • L) (m * ε / 3), fun X x Y y Z z => ?_, fun {w H} w0 h => ?_⟩
  · have c := sub_mem (add_mem x.1 y.1) z.1
    refine ⟨by simpa [m0.ne'] using (e (x := (m : ℝ)⁻¹ • _) (by
      rw [mem_closedBall_iff_norm, show (m : ℝ)⁻¹ • (X + Y - Z) - L = (m : ℝ)⁻¹ • (X - (m : ℝ) • L + (Y - (m : ℝ) • L) - (Z - (m : ℝ) • L)) by match_scalars <;> field]
      grw [norm_smul, norm_sub_le, norm_add_le, x.2, y.2, z.2, norm_inv, Real.norm_natCast]; exact le_of_eq (by field)) (c.1.smul (.all _))).smul (Nat.cast_pos (α := ℝ) |>.2 m0), c.2⟩
  have t := (τ.tendsto_cast.const_mul_atTop w0).atTop_div_const (Nat.cast_pos.2 m0)
  have u := (((tendsto_nat_floor_div_atTop.comp t).inv₀ one_ne_zero).const_mul (m / w)).smul h.2
  rw [inv_one, mul_one, smul_smul, div_mul_cancel₀ _ w0.ne'] at u
  filter_upwards [h.1, t.eventually_ge_atTop 2, u (Metric.closedBall_mem_nhds _ (show 0 < m * ε / 6 by positivity))] with i mem two near
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) two)
  have N := τ.N_pos i
  replace near : ‖(n + 2 : ℝ)⁻¹ • H i - (m : ℝ) • L‖ ≤ m * ε / 6 := by
    convert mem_closedBall_iff_norm.1 near using 3 <;> simp [e, smul_smul]; congr 1; field_simp
  choose G c l fix using fun k : ℕ => r _ (Submodule.smul_mem _ (k / (n + 2) : ℝ) (Submodule.subset_span (mem.2.rational mem.1)))
  refine ⟨n, le_trans (by rw [e]; simp) ((Nat.floor_le (zero_le_two.trans two)).trans (div_le_self (by positivity) (mod_cast m0))),
    fun k => G (k + 1) - G k, fun k => ⟨sub_mem (c _) (c _), ?_⟩, ?_⟩
  · refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_add_le_of_le (norm_sub_le_of_le (l (k + 1)) (l k)) near).trans (by linarith))
    push_cast; module
  have z : (n + 2 : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_range_sub, fix, fix] <;> simp [z, mem]

theorem exists_products (τ : Scale) (p : L.PosDef) {P : Matrix ι ι ℂ → Set (V → MvPowerSeries ι Qbar) → Prop}
    (base : ∀ X, A.Ample Λ X → ∃ s : Set _, s.Finite ∧ s ⊆ A.Θ Λ X ∧ P X s)
    (mul : ∀ X Y s t, A.Ample Λ X → A.Ample Λ Y → (Y - X).PosDef → P X s → P Y t → P (X + Y) (s * t)) :
    ∃ T : Set (_ × _), T.Finite ∧ (∀ x ∈ T, A.Ample Λ x.1 ∧ x.2 ∈ A.Θ Λ x.1) ∧ ∀ {w : ℝ} {H}, 0 < w → Classes A Λ (w • L) H → ∃ s : τ → Set (V → MvPowerSeries ι Qbar),
      Monomials A Λ H (fun i (F : s i) => F) ∧ ∀ᶠ i in τ.𝒰, P (H i) (s i) ∧ s i ⊆ Submonoid.closure (Prod.snd '' T) := by
  obtain ⟨S, fin, amp, h⟩ := exists_pieces (A := A) (Λ := Λ) τ p
  choose! g f m q using base
  have one {X} (x : X ∈ S) : A.Ample Λ X := by simpa using amp X x X x X x
  have two : ∀ X ∈ S ∪ (S + S), A.Ample Λ X := by rintro _ (x | ⟨_, x, _, y, rfl⟩); exacts [one x, (one x).add (one y)]
  let T := {x : _ × _ | x.1 ∈ S ∪ (S + S) ∧ x.2 ∈ g x.1}
  let M (n : ℝ) (X) := {F | ∃ m : Multiset _, (∀ x ∈ m, x ∈ T) ∧ m.card ≤ n ∧ (m.map Prod.fst).sum = X ∧ (m.map Prod.snd).prod = F}
  have fin : T.Finite := ((fin.union (fin.add fin)).biUnion fun X x => (f X (two X x)).image (X, ·)).subset fun x h => by exact Set.mem_biUnion h.1 ⟨_, h.2, rfl⟩
  have sec x (h : x ∈ T) : A.Ample Λ x.1 ∧ x.2 ∈ A.Θ Λ x.1 := ⟨two _ h.1, m _ (two _ h.1) h.2⟩
  refine ⟨T, fin, sec, fun {w H} w0 c => ?_⟩
  suffices ∀ᶠ i in τ.𝒰, ∃ s ⊆ M (w * τ.N i) (H i), P (H i) s from this.choice.imp fun s h => ⟨⟨T, w, fin, sec, h.mono fun _ h u => h.1 u.2⟩, h.mono fun _ h =>
    ⟨h.2, fun _ k => let ⟨_, a, _, _, e⟩ := h.1 k; e ▸ multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun x k => Submonoid.subset_closure ⟨x, a x k, rfl⟩)⟩⟩
  filter_upwards [h w0 c] with i
  rintro ⟨n, l, X, x, e⟩
  suffices (∀ Z ∈ S, A.Ample Λ (H i - Z)) ∧ ∃ s ⊆ M (n + 1) (H i), P (H i) s from
    this.2.imp fun _ => .imp_left fun h _ k => (h k).imp fun _ => .imp_right (.imp_left (le_trans · l))
  rw [← e]; clear e l
  induction n with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have k : X 0 + X 1 ∈ S ∪ (S + S) := .inr (Set.add_mem_add (x 0) (x 1))
    exact ⟨amp _ (x 0) _ (x 1), _, fun F m => ⟨{(X 0 + X 1, F)}, by simpa using ⟨k, m⟩⟩, q _ (two _ k)⟩
  | succ n ih =>
    obtain ⟨a, s, l, p⟩ := ih
    rw [Finset.sum_range_succ_comm]
    refine ⟨fun Z z => add_sub_assoc (X _) _ Z ▸ (one (x _)).add (a Z z), _, Set.mul_subset_iff.2 fun F f G g => ?_,
      mul _ _ _ _ (one (x _)) (by simpa using (a _ (x 0)).add (one (x 0))) (a _ (x _)).1 (q _ (one (x _))) p⟩
    obtain ⟨m, a, b, c, d⟩ := l g
    exact ⟨(X (n + 2), F) ::ₘ m, Multiset.forall_mem_cons.2 ⟨⟨.inl (x _), f⟩, a⟩, by simp [b, c, d]⟩

variable [A.Algebraic]

theorem tendsto_finrank (h : Classes A Λ L H) (p : L.PosDef) :
    Tendsto (fun i => (Module.finrank Qbar (A.Θ Λ (H i)) / τ.N i ^ card ι : ℝ)) τ.𝒰 (𝓝 (A.vol Λ L)) :=
  (tendsto_vol h.2).congr' ((h.ample p).mono fun _ a => by simp only [Torus.finrank_Θ a.1 a.even])

theorem exists_unit (h : Classes A Λ L H) (p : L.PosDef) (t : Finset V) :
    ∃ u : τ → V → MvPowerSeries ι Qbar, Monomials A Λ H (fun i (_ : Unit) => u i) ∧ ∀ᶠ i in τ.𝒰, ∀ a ∈ t, (u i a).constantCoeff ≠ 0 := by
  obtain ⟨_, -, -, k⟩ := exists_products (A := A) (Λ := Λ) τ p (P := fun _ s => ∃ F ∈ s, ∀ a ∈ t, (F a).constantCoeff ≠ 0)
    (fun X x => let ⟨F, m, h⟩ := A.exists_Θ_unit x.1 x.even t; ⟨{F}, by simpa using ⟨m, h⟩⟩)
    fun _ _ _ _ _ _ _ ⟨F, f, a⟩ ⟨G, g, b⟩ => ⟨_, Set.mul_mem_mul f g, fun v m => by simp [a v m, b v m]⟩
  obtain ⟨s, ⟨T, C, f, a, m⟩, h⟩ := k (H := H) one_pos (by rwa [one_smul])
  obtain ⟨u, h⟩ := (h.mono fun _ => And.left).choice
  exact ⟨u, ⟨T, C, f, a, by filter_upwards [m, h] with i m h _ using m ⟨_, h.1⟩⟩, h.mono fun _ => And.right⟩

end Classes

variable [A.Algebraic]

theorem Polarised.exists_generators (y : Polarised A) (τ) : ∃ T : Set (_ × _), T.Finite ∧ (∀ x ∈ T, A.Ample y.Λ x.1 ∧ x.2 ∈ A.Θ y.Λ x.1) ∧ ∀ {w : ℝ} {H}, 0 < w →
    Classes A y.Λ (w • y.pol) H → ∃ b : y.Basis τ w, b.cls = H ∧ ∀ᶠ i in τ.𝒰, ∀ u, b.sec i u ∈ Submonoid.closure (Prod.snd '' T) := by
  obtain ⟨S, fin, sec, k⟩ := Classes.exists_products (A := A) (Λ := y.Λ) τ y.posDef (P := fun X s => .span Qbar s = A.Θ y.Λ X)
    (fun X x => let ⟨s, e⟩ := Module.Finite.iff_fg.1 (A.finite_Θ x.1 x.even); ⟨s, s.finite_toSet, e ▸ Submodule.subset_span, e⟩)
    fun _ _ _ _ x y p a b => by rw [← Submodule.span_mul_span, a, b, x.Θ_mul y p]
  refine ⟨S, fin, sec, fun {w H} h c => ?_⟩
  obtain ⟨s, ⟨T, C, f, a, m⟩, k⟩ := k h c
  obtain ⟨F, e⟩ := Filter.skolem.1 <| show ∀ᶠ i in τ.𝒰, ∃ F : Fin (Module.finrank Qbar (A.Θ y.Λ (H i))) → _, (∀ u, F u ∈ s i) ∧ LinearIndependent Qbar F by
    filter_upwards [k, c.ample (y.posDef.smul h)] with i k a
    have : Module.Finite Qbar (Submodule.span Qbar (s i)) := k.1 ▸ A.finite_Θ a.1 a.even
    exact k.1 ▸ (Submodule.exists_fun_fin_finrank_span_eq Qbar (s i)).imp fun _ => .imp_right And.right
  exact ⟨⟨_, H, F, c.2, Torus.vol_smul (A := A) w ▸ c.tendsto_finrank (y.posDef.smul h), ⟨T, C, f, a, by filter_upwards [m, e] with i m e u using m ⟨_, e.1 u⟩⟩,
    e.mono fun _ => And.right⟩, rfl, by filter_upwards [k, e] with i k e u using k.2 (e.1 u)⟩

theorem Classes.exists_basis {y : Polarised A} {w : ℝ} (c : Classes A y.Λ (w • y.pol) H) (h : 0 < w) : ∃ b : y.Basis τ w, b.cls = H :=
  let ⟨_, _, _, k⟩ := y.exists_generators τ; (k h c).imp fun _ => And.left

theorem Polarised.nonempty_basis (y : Polarised A) {w : ℝ} (τ) (h : 0 < w) : Nonempty (y.Basis τ w) :=
  let ⟨_, c⟩ := exists_classes A y.Λ τ (Submodule.smul_mem _ w y.real); (c.exists_basis h).nonempty

end SteinbergForms.Theta
