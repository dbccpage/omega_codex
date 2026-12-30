import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.ProductJets
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.SlowlyVaryingPolynomials

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Function Filter Topology MeasureTheory SteinbergForms.Lam.Lists
open SteinbergRankThree (AdicField Bop Jet monomialAt)
open SteinbergRankThree.Lam.Wronskian (Fills decays_only)
open MvPowerSeries (coeff)
open scoped NNReal
open Finset
variable [Datum] {σ : Scale} {J : Type} [Fintype J] {𝕜 : Coef} {t q : Width} {h : ℝ}

section
variable {P : Type} [Leaf P]

def ofLeaves (d : J → Var P →₀ ℕ) : Var (Option J → P) →₀ ℕ := Finsupp.sigmaFinsuppEquivPiFinsupp.symm (Option.elim' 0 d)

theorem split_symm {ι : Type} [Fintype ι] (d : ι → Var P →₀ ℕ) : (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d).split = d :=
  Finsupp.sigmaFinsuppEquivPiFinsupp.apply_symm_apply d

theorem isFn_elim {Q : Type} [Leaf Q] {f : Q → P} {g : Q → J → P} (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) : IsFn 𝕜 fun z => Option.elim' (f z) (g z) :=
  isFn_pi (Option.rec a fun j => (isFn_apply j).comp b)

theorem coeff_outer {f : Option J → P → Cl} (h : ∀ a, IsFn 𝕜 (f a)) (d x y) :
    coeff (ofLeaves d) (taylor (Option.elim' x y) (outer f)) = f none x * ∏ a : J, coeff (d a) (taylor (y a) (f a)) :=
  (IsFn.coeff_taylor_pi h ..).trans (by simp [ofLeaves, split_symm, (h _).constantCoeff_taylor])

theorem coeff_slice {f : (Option J → P) → Cl} {x : P} (h : IsFn 𝕜 f) (k : 𝕜.Has x) (d y) : coeff (ofLeaves d) (taylor (Option.elim' x y) f) =
    coeff (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d) (taylor y fun z : J → P => f (Option.elim' x z)) := by
  have s {f : (Option J → P) → Cl} (h : IsFn 𝕜 f) : IsFn 𝕜 fun z : J → P => f (Option.elim' x z) := h.comp (isFn_elim (isFn_point k) isFn_id)
  refine outer_induction (P := fun _ : Option J => P) (f := f) h (fun c _ f h => ?_) fun f g h k a b => ?_
  · rw [(isFn_outer h).taylor_smul, map_smul, coeff_outer h]
    simp only [Pi.smul_apply, outer, Fintype.prod_option, Option.elim', smul_eq_mul, ← mul_assoc]
    erw [(isFn_outer fun a : J => h a).taylor_const_mul, map_smul, IsFn.coeff_taylor_pi fun a : J => h a, split_symm]; rfl
  · simp only [Pi.add_apply, h.taylor_add k, map_add, a, b]; rw [← map_add, ← (s h).taylor_add (s k)]; rfl

def jetsIn (D : Finset (Var P →₀ ℕ)) (y : P) (M : Submodule Cl (P → Cl)) : Submodule Cl (P → Cl) where
  carrier := {f | (∀ᶠ 𝕜 in atTop, IsFn 𝕜 f) ∧ expand D y f ∈ M}
  zero_mem' := ⟨.of_forall fun _ => isFn_zero, by simp⟩
  add_mem' a b := ⟨(a.1.and b.1).mono fun _ h => h.1.add h.2, by
    obtain ⟨𝕜, p, u, v⟩ := ((Coef.eventually_has y).and (a.1.and b.1)).exists
    exact Set.mem_of_eq_of_mem ((isLinear_expand (isFn_point p) D).add u v) (add_mem a.2 b.2)⟩
  smul_mem' c f a := ⟨(a.1.and (Coef.eventually_has c)).mono fun _ h => (isFn_point h.2).mul h.1, by
    obtain ⟨𝕜, p, u, v⟩ := ((Coef.eventually_has y).and (a.1.and (Coef.eventually_has c))).exists
    exact Set.mem_of_eq_of_mem ((isLinear_expand (isFn_point p) D).smul (v ()) u) (M.smul_mem c a.2)⟩

end

def grow (t q : Width) (i : σ) (z : Option J → Hs₂) : ℝ≥0 := ∏ j, growth (expo (t j / (m + 1)) i) (expo (q j) i) (z none j) fun a : J => z a j

theorem isWeight_grow (H : Type) [TopologicalSpace H] [MeasurableSpace H] (t q) : IsWeight fun (i : σ) (_ : H) => grow (J := J) t q i := by
  have b {R} {z : Option J → Hs₂} (r : z ∈ region _ R) (a j) := (height_slot z a j).trans (mem_region_iff_height.1 r)
  refine .prod fun j _ => .mul (.power (.of_bounded fun R => ⟨_, fun z r => b r _ _⟩) (.expo _)) <| .prod fun a _ =>
    .power (.of_bounded fun R => ⟨((ℓ ^ R * ℓ ^ R) ^ 2) ^ (m + 1) * (ℓ ^ R) ^ (m + 1), fun z r => ?_⟩) (.expo _)
  grw [div_eq_mul_inv, inv_canon_le, spread_le_height, b r none, b r a]

theorem eventually_succ_mul_exponent_div (t : ℝ) : ∀ᶠ i : σ in σ.𝒰, (m + 1) * expo (t / (m + 1)) i = expo t i := by
  filter_upwards [eventually_exponent_nat_mul (m + 1) (t / (m + 1))] with i e
  rw [← e, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]

variable (σ J) in
structure Slow (t q : Width) (h : ℝ) where
  pos : t.Pos
  y : Hs₂
  mem : y ∈ region _ 0
  𝕜 : Coef
  has : 𝕜.Has y
  Q : σ → (J → Var Hs₂ →₀ ℕ) → (J → Hs₂) → Cl
  rows : ∀ᶠ i in σ.𝒰, Rows J 𝕜 y (fun j => expo (t j / (m + 1)) i) (fun j => expo (q j) i) h (Q i)

theorem eventually_slow (p : 0 < h) : ∀ᶠ n : ℕ in atTop, ∀ σ (t q : Width), t.Pos → (h * n) • t ≤ q → Nonempty (Slow σ (Fin n) t q (2 * h)) := by
  obtain ⟨y, r⟩ := exists_vertex (m := m)
  obtain ⟨𝕜, has⟩ := (Coef.eventually_has fun _ : Fin 2 => y).exists
  have r := mem_region_pi.2 fun _ : Fin 2 => r
  filter_upwards [eventually_rows r has p, eventually_gt_atTop 0] with n H z σ t q pos l
  obtain ⟨Q, k⟩ := Filter.Eventually.choice ((eventually_all (l := σ.𝒰.toFilter) (p := fun j (i : σ) => h * n * expo (t j / (m + 1)) i ≤ expo (q j) i).2 fun j => by
    have := pos j
    have k : h * n * (t j / (m + 1)) < q j := lt_of_lt_of_le (mul_lt_mul_of_pos_left (div_lt_self this (by simpa using 𝔾.m_pos)) (by positivity)) (l j)
    filter_upwards [((tendsto_exponent_div (σ := σ) (by positivity)).const_mul (h * n)).eventually_lt (tendsto_exponent_div (k.le.trans' (by positivity))) k] with i k
    contrapose! k; rw [← mul_div_assoc]; gcongr).mono fun i => H (fun j => expo (t j / (m + 1)) i) fun j => expo (q j) i)
  exact ⟨pos, _, r, 𝕜, has, Q, k⟩

namespace Slow
variable [DecidableEq J] (S : Slow σ J t q h)

def op (i : σ) (f : (Option J → Hs₂) → Cl) (z : Option J → Hs₂) : Cl := ∑ d ∈ Fintype.piFinset fun _ => staircaseJets m {t} i,
  coeff (ofLeaves d) (taylor (Option.elim' (z none) fun _ => S.y) f) * S.Q i d fun a => z a

theorem op_le : ∀ᶠ i in σ.𝒰, ∀ {𝕜 f B} z, IsFn 𝕜 f → (∀ x ∈ region _ 0, ‖f (Option.elim' (z none) x)‖₊ ≤ B) → ‖S.op i f z‖₊ ≤ B * grow t q i z := by
  filter_upwards [S.rows] with i r 𝕜 f B z F l
  obtain ⟨𝕜', k, p⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has (z none))).exists
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => (nnnorm_mul ..).trans_le (mul_le_mul' ?_ ((r.1 d (z none)).2 _ trivial))
  rw [coeff_slice (F.mono k) p]
  exact coeff_le_of_zero (mem_region_pi.2 fun _ => S.mem) ⟨(F.mono k).comp (isFn_elim (isFn_point p) isFn_id), l⟩ _

omit [DecidableEq J] in
theorem elim_mem {R} {z : Option J → Hs₂} {x : J → Hs₂} (a : z ∈ region _ R) (b : x ∈ region _ 0) : Option.elim' (z none) x ∈ region _ R :=
  mem_region_pi.2 (Option.rec (mem_region_pi.1 a none) (mem_region_pi.1 (region_mono R.zero_le b)))

theorem isOper : IsOper S.op where
  linear := ⟨S.𝕜, S.rows.mono fun i r 𝕜 k => ⟨fun a => .sum fun d _ =>
    ((a.coeff_taylor _).comp (isFn_elim (isFn_apply none) (isFn_pi fun _ => (isFn_point S.has).mono k))).mul
      (((r.1 d S.y).1.mono k).comp (isFn_pi fun _ => isFn_apply _)),
    fun a b => by ext; simp [op, a.taylor_add b, add_mul, sum_add_distrib], fun _ a => by ext; simp [op, a.taylor_smul, mul_sum, mul_assoc]⟩⟩
  le R := ⟨R, ((isWeight_grow (σ := σ) (J := J) Unit t q).le R ()).imp fun u l => by
    filter_upwards [S.op_le, l] with i k l 𝕜 f a z r
    exact (k z a.1 (B := 1) fun x b => a.2 _ (elim_mem r b)).trans ((one_mul _).trans_le (l z r))⟩

theorem rankLe (T : Option J → Finset Width) (e : ∀ a : J, T a = {t}) :
    RankLe (fun i f => boxOp (fun _ => S.y) T i (f - S.op i f)) (h * ∏ a, mass 𝔾 (T a) / m.factorial ^ 2) := by
  classical
  intro r l
  have d := tendsto_finsetProd univ fun j _ => SteinbergRankThree.Lam.tendsto_card_jet (σ := σ) (P := Hs m) (n := fun i => expo (t j) i + 1)
    (by simpa [add_div] using (tendsto_exponent_div (S.pos j).le).add (tendsto_inv_atTop_nhds_zero_nat.comp σ.tendsto_N)) (S.pos j)
  have c := ((isShape_stair 𝔾 (T none)).tendsto.mul ((d.pow (Fintype.card J)).const_mul h)).eventually_le_const (u := r) (l.trans_eq' (by
    simp only [Fintype.prod_option, e, mass_singleton S.pos.le, DimGroup.vol, prod_const, card_univ, Fin.prod_univ_two, Fintype.card_fin, show 𝔾.m = m from rfl]; ring))
  filter_upwards [((isOper_boxOp (fun _ => S.y) T).comp (IsOper.id.sub S.isOper)).eventually] with 𝕜 o
  filter_upwards [S.rows, o.1, c, eventually_all.2 fun j => eventually_succ_mul_exponent_div (t j)] with i ⟨_, B, few, fn, bad⟩ o c E
  simp only [E] at few bad
  let up (g : Hs₂ → Cl) : ((J → Hs₂) → Cl) →ₗ[Cl] (Option J → Hs₂) → Cl := .mulLeft Cl (fun z => g (z none)) ∘ₗ .funLeft Cl Cl fun z a => z (some a)
  have U (g b) : up g (outer b) = outer (Option.elim' g b) := by ext; simp [up, outer]
  have X {𝕜} {f : Option J → Hs₂ → Cl} (h : ∀ a, IsFn 𝕜 (f a)) : expand (piJets fun a => staircaseJets m (T a) i) (fun _ => S.y) (outer f) =
      up (expand (staircaseJets m (T none) i) S.y (f none)) (outer fun a : J => expand (staircaseJets m {t} i) S.y (f a)) :=
    funext fun z => (expand_outer h ..).trans (by simp [up, outer, e])
  let C := (staircaseJets m (T none) i ×ˢ B).image fun p => up (monomialAt S.y p.1) (outer fun a => expand (staircaseJets m {t} i) S.y (p.2 a))
  refine ⟨C, ?_, fun f F => outer_induction (P := fun _ : Option J => Hs₂) (f := f) F (fun c k f F => ?_)
    fun f g a b u v => Set.mem_of_eq_of_mem (o.add a b) (add_mem u v)⟩
  · have N : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
    grw [card_image_le, card_product, Nat.cast_mul, few, ← c]
    apply le_of_eq
    simp only [pow_card_pi (P := Hs₂), pow_card_pi (P := Hs m), Fintype.prod_option, prod_const, card_univ, prod_div_distrib, div_pow, show 𝔾.m = m from rfl]
    rw [Fintype.card_option]; field_simp; ring
  refine Set.mem_of_eq_of_mem (o.smul k ((isFn_outer F).mono bot_le)) (Submodule.smul_mem _ _ ?_)
  let M := jetsIn (piJets fun a => staircaseJets m (T a) i) (fun _ => S.y) (.span Cl C)
  have ev {𝕜} {f : (Option J → Hs₂) → Cl} (h : IsFn 𝕜 f) : ∀ᶠ 𝕜 in atTop, IsFn 𝕜 f := (eventually_ge_atTop 𝕜).mono fun _ => h.mono
  have low : Submodule.span Cl (outer '' (B : Set (J → Hs₂ → Cl))) ≤ M.comap (up (f none)) := Submodule.span_le.2 <| Set.forall_mem_image.2 fun b k => by
    have G : ∀ a, IsFn ⊥ (Option.elim' (f none) b a) := Option.rec (F _) (fn b k)
    rw [SetLike.mem_coe, Submodule.mem_comap, U]
    refine ⟨ev (isFn_outer G), ?_⟩
    convert sum_mem (t := staircaseJets m (T none) i) fun d p => Submodule.smul_mem _ (coeff d (taylor S.y (f none)))
      (Submodule.subset_span (s := (C : Set ((Option J → Hs₂) → Cl))) (mem_image_of_mem _ (mk_mem_product p k)))
    rw [X G]; ext; simp [up, expand.eq_1 (staircaseJets m (T none) i), sum_mul, mul_assoc]
  let g (a : J) := expand (staircaseJets m {t} i) S.y (f a)
  have G : ∀ a, IsFn S.𝕜 (Option.elim' (f none) g a) := Option.rec ((F _).mono bot_le) fun a => (isLinear_expand (isFn_point S.has) _).isFn ((F _).mono bot_le)
  have F' := (isFn_outer F).mono (bot_le (a := S.𝕜))
  have high : outer f - up (f none) (outer g) ∈ M := U .. ▸ ⟨ev (F'.sub (isFn_outer G)), by
    refine Set.mem_of_eq_of_mem ((isLinear_expand (isFn_pi fun _ => isFn_point S.has) _).sub F' (isFn_outer G)) ?_
    simp only [X F, X G, Option.elim', g, expand_eq_iff.2 fun _ => coeff_expand, sub_self, SetLike.mem_coe, zero_mem]⟩
  convert (add_mem high (sum_mem (t := Fintype.piFinset fun _ : J => staircaseJets m {t} i) fun d k => M.smul_mem (∏ a, coeff (d a) (taylor S.y (f a)))
    (low (bad d fun a j => by obtain ⟨_, e, l⟩ := mem_staircaseJets.1 (Fintype.mem_piFinset.1 k a); exact (mem_singleton.1 e ▸ l j).le)))).2 using 1
  refine congrArg _ (funext fun z => ?_)
  simp only [Pi.sub_apply, op, coeff_outer F]
  simp [up, outer, g, expand, prod_univ_sum, prod_mul_distrib, mul_sum, mul_sub, mul_assoc, mul_left_comm _ (f none (z none))]

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K (Option J → Hs₂) (Option J → LeafGroup)} {s : L.Fun}

theorem op_mem {y : Option J → Hs₂} {τ : Option J → Width} (k : s ∈ pointsIdeal L (Option.elim' (y none) fun _ => S.y) (Option.elim' (τ none) fun _ => t)) :
    L.app S.op s ∈ pointsIdeal L y τ := by
  refine map_mem _ k (Option.rec (fun j s ⟨ρ, w, l⟩ => mem_pointsIdeal none j ?_) fun a j s k => Set.mem_of_eq_of_mem
    (Wronskian.app_eq_zero S.isOper k (.of_forall fun i f g e => funext fun z => sum_congr rfl fun d k => ?_)) (Submodule.zero_mem _))
  swap
  · obtain ⟨_, u, l⟩ := mem_staircaseJets.1 (Fintype.mem_piFinset.1 k a)
    rw [e (Option.elim' (z none) fun _ => S.y) rfl]; simpa [ofLeaves, split_symm, mem_singleton.1 u] using l j
  choose b k using fun R => (w.eventually_le R L.bounded).exists
  refine ⟨_, (isMetric_stair b).1.mul (isWeight_grow _ t q), l.app (w.mul (isWeight_of_le_one fun _ _ => pow_le_one' (by simp) _)) S.isOper
    (.of_forall fun 𝕜 R ε p => ⟨R, ?_⟩)⟩
  filter_upwards [S.op_le, (Set.finite_Iic R).eventually_all.2 fun R _ => k R] with i o k g c f F z r
  refine le_mul_of_one_le_of_le (one_le_size.2 p.le) ((o z F.1 fun x v => (F.2 _ (elim_mem r v)).trans ?_).trans_eq (mul_right_comm ..))
  exact mul_le_mul' (k _ (SteinbergRankThree.Lam.level_le.2 r) g (subset_closure c) _ (elim_mem (SteinbergRankThree.Lam.level_le.1 le_rfl) v)) le_rfl

end Slow

end SteinbergForms.Lam.Wronskian
