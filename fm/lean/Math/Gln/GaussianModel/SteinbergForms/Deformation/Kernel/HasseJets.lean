import Gln.GaussianModel.SteinbergForms.Deformation.Kernel.SpanningFunctions
import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.Corank
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteGrid

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half SteinbergRankThree.Lam IsUltrametricDist MulOpposite
open SteinbergRankThree (AdicField Bop monomialAt)
open MvPowerSeries (coeff)
open scoped NNReal Classical

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {P ι κ μ : Type} [Leaf P] [Fintype ι] [Fintype κ] [Fintype μ]
  {𝕜 : Coef} {f g : P → Cl} {y z : P} {b : ℝ≥0} {θ t u : ℝ}

def smallLat {ι : Type} [Finite ι] (F : ι → Bop K) (θ : ℝ) : K.Mod Unit := (@Finset.univ ι (.ofFinite _)).inf fun j => (F j).val.submodulePreimage (ball θ)

def jointLen {ι : Type} [Finite ι] (F : ι → Bop K) (θ : ℝ) : ℝ := len (ball 0) (smallLat F θ)

theorem lattice_le_ball_iff {c : Bop K} : c.lattice ≤ ball θ ↔ ‖c‖ ≤ (ℓ : ℝ) ^ (-θ) := Bop.norm_le_iff.symm

theorem le_smallLat {F : ι → Bop K} {c : Bop K} : c.lattice ≤ smallLat F θ ↔ ∀ j, ‖F j * c‖ ≤ (ℓ : ℝ) ^ (-θ) := by
  simp only [smallLat, Finset.le_inf_iff, ← act_le_iff, ← Bop.lattice_mul, lattice_le_ball_iff, Finset.mem_univ, forall_const]

omit [SteinbergRankThree.Datum] in
theorem smallLat_add (F : ι → Bop K) (θ t) : smallLat F (θ + t) = twist t (smallLat F θ) := by
  simp only [smallLat, Hom.map_finsetInf, ← preact_twist, twist_ball, add_comm]

theorem within_smallLat (F : ι → Bop K) (θ) : ball 0 ≲ smallLat F θ := by
  obtain ⟨t, h⟩ := (eventually_all.2 fun j => (tendsto_ell_rpow.comp tendsto_neg_atTop_atBot |>.const_mul ‖F j‖).eventually_le_const
    (u := (ℓ : ℝ) ^ (-θ)) (by simpa using Real.rpow_pos_of_pos ell_pos_real _)).exists
  exact Fibre.within_of_le (θ := t) (by simpa [Bop.lattice] using (le_smallLat (F := F) (θ := θ) (c := (Bop.power K t).1)).2 fun j => (norm_mul_le ..).trans (by simpa using h j))

theorem jointLen_le_add {F : ι → Bop K} {G : κ → Bop K} {H : μ → Bop K} {θ'} (h : ∀ c : Bop K, ‖c‖ ≤ 1 → (∀ j, ‖G j * c‖ ≤ (ℓ : ℝ) ^ (-θ')) →
    (∀ j, ‖H j * c‖ ≤ (ℓ : ℝ) ^ (-θ')) → ∀ j, ‖F j * c‖ ≤ (ℓ : ℝ) ^ (-θ)) : jointLen F θ ≤ jointLen G θ' + jointLen H θ' := by
  obtain ⟨c, e⟩ := Bop.exists_lattice (ball 0 ⊓ (smallLat G θ' ⊓ smallLat H θ'))
  have l := e.le
  simp only [le_inf_iff, le_smallLat, ← Bop.norm_le_one_iff] at l
  have := within_smallLat G θ'; have := within_smallLat H θ'
  exact (len_mono_right (ball 0) (e ▸ le_smallLat.2 (h c l.1 l.2.1 l.2.2))).trans (by rw [inf_comm, len_inf_of_le le_rfl]; exact len_inf_le ..)

theorem jointLen_le {F : ι → Bop K} {G : κ → Bop K} {θ'} (h : ∀ c : Bop K, ‖c‖ ≤ 1 → (∀ j, ‖G j * c‖ ≤ (ℓ : ℝ) ^ (-θ')) → ∀ j, ‖F j * c‖ ≤ (ℓ : ℝ) ^ (-θ)) :
    jointLen F θ ≤ jointLen G θ' := (jointLen_le_add (H := Empty.elim) fun c n l _ => h c n l).trans (by simp [jointLen, smallLat])

def hasse (d : Var P →₀ ℕ) (f : P → Cl) (z : P) : Cl := coeff d (taylor z f) * ((ℓ : Cl) ^ 4) ^ d.degree

theorem nnnorm_hasse (d) (f : P → Cl) (z) : ‖hasse d f z‖₊ = ‖coeff d (taylor z f)‖₊ * ((ℓ : ℝ≥0)⁻¹ ^ 4) ^ d.degree := by
  simp only [hasse, nnnorm_mul, nnnorm_pow, nnnorm_ell]

theorem hasse_le (m : z ∈ region P 3) (h : f ∈ Sec 𝕜 (region P 3) fun _ => b) (d) : ‖hasse d f z‖₊ ≤ b :=
  have l := inv_pow_mul_height_lt m (lt_add_one 3)
  nnnorm_hasse d f z ▸ (h.1.cauchy l).1 (fun y k => h.2 y (disc_subset_region m l k)) d

def Tiny (D : Finset (Var P →₀ ℕ)) (z : P) (b : ℝ≥0) (f : P → Cl) : Prop := ∀ d ∈ D, ‖hasse d f z‖₊ ≤ b

theorem Tiny.mul {D} (h : Tiny D z b f) (m : z ∈ region P 3) (l : IsLowerSet (D : Set (Var P →₀ ℕ))) (a : IsFn 𝕜 f) (c : IsFn 𝕜 g)
    (o : ∀ y ∈ region P 3, ‖g y‖₊ ≤ 1) : Tiny D z b (g * f) := fun d k => by
  rw [hasse, c.taylor_mul a, MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine nnnorm_sum_le_of_forall_le fun p e => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 e
  refine le_of_eq_of_le ?_ ((mul_le_mul' (hasse_le m ⟨c, o⟩ p.1) (h p.2 (l le_add_self k))).trans_eq (one_mul b))
  simp only [hasse, nnnorm_mul, map_add, pow_add]; ring

theorem coeff_hasse (m : z ∈ region P 3) (h : f ∈ Integral 𝕜 (region P 3)) (d e) :
    ((ℓ : Cl) ^ 4) ^ e.degree * coeff e (taylor z (hasse d f)) = (∏ v, (d v + e v).choose (d v) : ℕ) * hasse (d + e) f z := by
  have l := inv_pow_mul_height_lt m (by simp : 3 < 5)
  have := cauchy_of_sums (r := (ℓ : ℝ≥0)⁻¹ ^ 5) (B := 0)
    (F := fun e => coeff e (taylor z fun y => coeff d (taylor y f)) - (∏ v, (d v + e v).choose (d v) : ℕ) * coeff (d + e) (taylor z f)) (fun x k => by
      obtain ⟨y, p, q⟩ := exists_mem_disc l k
      have a := ((add_right_injective d).hasSum_iff fun a n => by
        obtain ⟨v, l⟩ := not_forall.1 fun l : d ≤ a => n ⟨_, add_tsub_cancel_of_le l⟩
        rw [SteinbergRankThree.Hermite.coeff_monomialAt, Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Nat.choose_eq_zero_of_lt (not_le.1 l)]), mul_zero]).2
        (SteinbergRankThree.Hermite.hasSum_coeff (B := 1) h.1 h.2 m p d)
      refine ⟨_, (((h.1.coeff_taylor d).hasSum_taylor l p).sub a).congr_fun fun e => (sub_mul ..).trans ?_, by simp⟩
      simp [SteinbergRankThree.Hermite.coeff_monomialAt, q, Finset.prod_mul_distrib]; ring) e
  rw [nonpos_iff_eq_zero, mul_eq_zero_iff_right (by have := one_pos.trans one_lt_ell; positivity), nnnorm_eq_zero] at this
  unfold hasse; rw [(((h.1.coeff_taylor d).hasTaylor z).mul (hasTaylor_const ..)).eq, MvPowerSeries.coeff_mul_C, sub_eq_zero.1 this, map_add]; ring

variable [AdicField σ K] (J : Jets K P) {D D' : σ → Finset (Var P →₀ ℕ)} {n : ℕ} {i : σ}

def reader (D : σ → Finset (Var P →₀ ℕ)) (e : ∀ i, J.Idx i → Var P →₀ ℕ) (z : P) (i : σ) (f : P → Cl) : P → Cl :=
  poly J z fun u => if e i u ∈ D i then hasse (e i u) f z else 0

theorem isOper_jetOperator (m : z ∈ region P 3) (D e) : IsOper (reader J D e z) := by
  obtain ⟨𝕜, has⟩ := eventually_atTop.1 (Coef.eventually_has z)
  refine ⟨⟨𝕜, .of_forall fun i 𝕜 l => ⟨fun h => ?_, fun h k => ?_, fun _ h => ?_⟩⟩, fun R => ⟨3, ((3 ⊔ R) * Fintype.card (Var P) : ℕ), .of_forall fun i 𝕜 f h y k => ?_⟩⟩
  · rw [reader, poly, Finset.sum_fn]
    exact .sum fun v _ => (isFn_const (by split_ifs; exacts [mul_mem (h.coeff_mem (has 𝕜 l) _) (pow_mem (pow_mem (natCast_mem ..) _) _), zero_mem _])).mul (isFn_monomial (has 𝕜 l) _)
  · simp only [reader, poly, hasse, h.taylor_add k, map_add, add_mul, ite_add_zero, add_smul, Finset.sum_add_distrib]
  · simp [reader, poly, hasse, h.taylor_smul, Finset.smul_sum, mul_smul]
  simp only [reader, poly, Finset.sum_apply]; refine nnnorm_sum_le_of_forall_le fun v _ => ?_
  rw [Pi.smul_apply, nnnorm_smul]; refine mul_le_of_le_one_of_le (by split_ifs; exacts [hasse_le m h _, by simp]) ?_
  refine (Dim.monomial_le (region_mono le_sup_left m) (region_mono le_sup_right k) _).trans ((Finset.prod_le_pow_card _ _ _ fun j _ =>
    pow_le_pow_right' (one_le_pow₀ one_lt_ell.le) (J.deg_lt i v j).le).trans_eq ?_)
  simp only [size_natCast, Finset.card_univ]; ring

theorem nnnorm_jet_jetOperator_le_iff {e} : ‖J.jet i z (reader J D e z i f)‖₊ ≤ b ↔ ∀ u, e i u ∈ D i → ‖hasse (e i u) f z‖₊ ≤ b := by
  rw [reader, jet_poly, pi_nnnorm_le_iff]; refine forall_congr' fun u => ?_; split_ifs <;> simp [*]

def block (r : Var P → Fin n) (i : σ) (u : J.Idx i) : Var P →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => n * J.deg i u v + r v

def Short (n : ℕ) (D : σ → Finset (Var P →₀ ℕ)) : Prop := ∀ᶠ i in σ.𝒰, ∀ d ∈ D i, d.degree < n * σ.N i

theorem Short.sdiff [DecidableEq (Var P)] (h : Short n D) (E : σ → _) : Short n fun i => D i \ E i := Eventually.mono h fun _ h d m => h d (Finset.sdiff_subset m)

theorem Short.covers (h : Short n D) : ∀ᶠ i in σ.𝒰, ∀ d ∈ D i, ∃ (r : Var P → Fin n) (u : _), block J r i u = d := Eventually.mono h fun i h d m => by
  have p := Nat.pos_of_mul_pos_right (h d m).pos
  obtain ⟨u, e⟩ := J.exists_deg i (d := Finsupp.equivFunOnFinite.symm (d · / n)) (Nat.lt_of_mul_lt_mul_left ((h d m).trans_le' (by
    simp only [Finsupp.degree_eq_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => Nat.mul_div_le ..)))
  exact ⟨fun v => ⟨d v % n, Nat.mod_lt _ p⟩, u, by ext; simp [block, e, Nat.div_add_mod]⟩

def coefs (n : ℕ) (D : σ → Finset (Var P →₀ ℕ)) (z : P) (s : J.Fun) (r : Var P → Fin n) : Bop K := J.app (reader J D (block J r) z) s z

theorem coefs_mul (s r) (c : Bop K) : coefs J n D z s r * c = coefs J n D z (op c • s) r := by simp [coefs]

def Small (n : ℕ) (D : σ → Finset (Var P →₀ ℕ)) (z : P) (t : ℝ) (s : J.Fun) : Prop := ∀ r, ‖coefs J n D z s r‖ ≤ (ℓ : ℝ) ^ t

theorem Short.tiny (h : Short n D) : ∀ᶠ i in σ.𝒰, ∀ {z b f}, (∀ r : Var P → Fin n, ‖J.jet i z (reader J D (block J r) z i f)‖₊ ≤ b) → Tiny (D i) z b f :=
  (h.covers J).mono fun i h z b f l d m => by obtain ⟨r, u, rfl⟩ := h d m; exact (nnnorm_jet_jetOperator_le_iff J).1 (l r) u m

variable {J} {s : J.Fun}

theorem Small.among {A} (h : Small J n D z t (J.app A s)) (a : IsOper A) (m : z ∈ region P 3) (k : Short n D) :
    Among J (fun i => {f | Tiny (D i) z (size t i) (A i f)}) s :=
  (among_of_le (z := z) (t := t) (fun r : Var P → Fin n => (isOper_jetOperator J m D (block J r)).comp a) fun r => by
    rw [Jets.app_comp (isOper_jetOperator J m ..) a]; exact h r).mono ((k.tiny J).mono fun _ h _ _ _ => h)

theorem Among.small {A Λ} (h : Among J Λ s) (a : IsOper A) (m : z ∈ region P 3) (l : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → f ∈ Λ i → Tiny (D i) z (size t i) (A i f)) :
    Small J n D z t (J.app A s) := fun r => by
  rw [coefs, ← Module.End.mul_apply, ← Jets.app_comp (isOper_jetOperator J m ..) a]
  exact h.norm_le ((isOper_jetOperator J m ..).comp a) (l.mono fun i l 𝕜 f a b => (nnnorm_jet_jetOperator_le_iff J).2 fun _ => l 𝕜 f a b _)

theorem Small.union [DecidableEq (Var P)] {n' n''} (h : Small J n D z t s) (k : Small J n' (fun i => D' i \ D i) z t s) (m : z ∈ region P 3) (a : Short n D) (b : Short n' D') :
    Small J n'' D' z t s := fun r => (among_of_le (z := z) (t := t) (s := s) (A := Sum.elim (fun r : _ → Fin n => reader J D (block J r) z)
      fun r : _ → Fin n' => reader J (fun i => D' i \ D i) (block J r) z) (by rintro (_ | _) <;> exact isOper_jetOperator J m ..) (Sum.rec h k)).norm_le (isOper_jetOperator J m ..) <| by
  filter_upwards [a.tiny J, (b.sdiff D).tiny J] with i a b _ f _ h
  exact (nnnorm_jet_jetOperator_le_iff J).2 fun u m => (em (block J r i u ∈ D i)).elim (a (fun r => h (.inl r)) _) fun o => b (fun r => h (.inr r)) _ (Finset.mem_sdiff.2 ⟨m, o⟩)

theorem Small.of_bdd (h : Small J n D z t s) (b : J.Bdd 4 0 s) (m : z ∈ region P 3) (m' : y ∈ region P 3) (k : Short n D)
    (l : ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region P 3) fun _ => 1, Tiny (D i) z (size t i) f → Tiny (D' i) y (size t i) f) {n'} : Small J n' D' y t s := fun r => by
  have o : ∀ j : Option (Var P → Fin n), IsOper (j.elim (reader J D' (block J r) y) fun r => reader J D (block J r) z) :=
    Option.rec (isOper_jetOperator J m' ..) fun _ => isOper_jetOperator J m ..
  refine norm_le_of_spanned (impose (E := fun _ _ => True) o (spanned_app b o (·.elim y fun _ => z)) some
    (fun r => ⟨0, fun u => .of_forall fun i f ⟨_, h⟩ => (nnnorm_jet_jetOperator_le_iff J).2 fun _ _ => by simpa using hasse_le m h _⟩) h (by simp)) none ?_
  filter_upwards [l, k.tiny J] with i l k f ⟨⟨𝕜, _, a⟩, b⟩ using (nnnorm_jet_jetOperator_le_iff J).2 fun _ => l 𝕜 f (by simpa using a) (k b) _

open MeasureTheory in
theorem jointLen_le_mul {H : Type} [TopologicalSpace H] [MeasureSpace H] {L : Cuts K P H} {s : L.Fun} {Z ρ} (b : L.Bdd 4 0 s) (m : z ∈ region P 3)
    (h : MeasurableSet Z) (k : Lam.Lists.IsShape D ρ) (p : 0 ≤ θ) : jointLen (coefs L.toJets n D z (L.only Z s)) θ ≤ θ * (L.unit * volume.real (Z ∩ L.window) * ρ) := by
  have a := (k.isProjection z).1
  let Φ := L.only Z * L.app fun i => Lam.Lists.expand (D i) z
  let π : Bop K →ₗ[(Bop K)ᵐᵒᵖ] L.Fun := ⟨⟨(op · • s), by simp [add_smul]⟩, by simp [mul_smul]⟩
  obtain ⟨c, -, -, e⟩ := Bop.exists_proj (opSpan (LinearMap.ker (Φ ∘ₗ π)))
  have zero (r) : coefs L.toJets n D z (L.only Z s) r * c = 0 := by
    have o := isOper_jetOperator L.toJets m D (block L.toJets r)
    have x : Φ (op c • s) = 0 := (Full.ker (Φ ∘ₗ π)).mem_iff.2 e.le
    rw [coefs_mul, coefs, Jets.app_congr o (o.comp a) (.of_forall fun i f _ => by simp +contextual [reader, hasse, Lam.Lists.coeff_expand]), Jets.app_comp o a,
      Module.End.mul_apply, ← map_smul, ← Cuts.only_app _ a]
    exact congr(L.app _ $x z).trans (by simp)
  have int : ball 0 ≤ smallLat (coefs L.toJets n D z (L.only Z s)) 0 := by
    refine le_of_eq_of_le (by simp [Bop.lattice]) ((le_smallLat (c := 1)).2 fun r => ?_)
    have := b.mul_left (L.off_cut Z) (u := 0) (by simpa using L.norm_cut Z)
    rw [← Cuts.coe_only, add_zero] at this
    rw [mul_one, neg_zero]
    exact norm_le_of_spanned (spanned_app this (fun _ => isOper_jetOperator L.toJets m ..) fun _ => z) () (.of_forall fun i f h => (nnnorm_jet_jetOperator_le_iff _).2 fun _ _ => hasse_le m h _)
  have le : ball θ ⊔ lat c.val.range ≤ smallLat (coefs L.toJets n D z (L.only Z s)) θ := sup_le (by simpa [← smallLat_add] using (twist θ).mono int) <|
    Finset.le_inf fun r _ => act_le_iff.1 ((act_mono _ inf_le_left).trans (by rw [act_sub, ← Bop.range_mul, zero]; simp))
  refine (len_mono_right _ le).trans ?_
  have top : dim (⊤ : Submodule (Bop K)ᵐᵒᵖ (Bop K)) ≠ ⊤ := by simp [dim_eq_rk_opSpan]
  have x := realModuleDim_map_add_ker top (Φ ∘ₗ π)
  have y := realModuleDim_mono₂ (B := LinearMap.range Φ) (by simp [Φ, L.dim_range h (k.isProjection z)]) (LinearMap.map_le_range.trans (π.range_comp_le_range Φ) : Submodule.map _ ⊤ ≤ _)
  rw [L.rdim_range_of_isProjection h (k.isProjection z)] at y
  have eq (I : Submodule (Bop K)ᵐᵒᵖ (Bop K)) : realModuleDim₂ I = rk (opSpan I) := by simp [realModuleDim₂, dim_eq_rk_opSpan, rk_nonneg]
  rw [top_inf_eq, eq, eq, ← e] at x
  rw [len_ball_sup (N := lat _) inf_le_right p, len_lat_ball _ p]; nlinarith [show 1 ≤ rk (opSpan (K := K) ⊤) by simpa using rk_mono (le_opSpan (a := (1 : Bop K)) Submodule.mem_top)]

end SteinbergForms.Deform
