import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Defs

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
variable {u : ℕ → ℕ} {n : ℕ} {Λ : ℝ}

section
variable {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] {𝓕 : Varieties Ω (Fin 2)} {X B : ∀ i, Sys (Ω i)} {κ : ℕ → ℝ}

theorem tendsto_termHull {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {a : ι → ℝ} (x : 𝓕.Over X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    Tendsto (fun i => Stable.termHull 𝓕 i (X i) a Λ) 𝓕.𝒰 (𝓝 (𝓕.hullAt X a Λ)) := by
  refine tendsto_nhds_limUnder (((isCompact_Icc (a := -1) (b := Λ + 1)).ultrafilter_le_nhds (𝓕.𝒰.map _) (le_principal_iff.2 (x.mono fun i o => ?_))).imp fun _ => And.right)
  obtain ⟨W, κ, b, z, h⟩ := Stable.exists_near (𝓕 := 𝓕) i {()} (fun _ => X i) (fun _ => Λ) (fun _ => 1) p one_pos (by simp)
  have near := abs_le.1 (h () (by simp) o l)
  have lo := div_nonneg (((∏ i, W i) * X i).hull_nonneg (k := 𝓕.const i) (mul_nonneg l z.le)) z.le
  have hi := (div_le_iff₀ z).2 (((Sys.Over.prod (s := .univ) fun i _ => b.over i).mul o).hull_le (mul_nonneg l z.le))
  constructor <;> linarith

variable (𝓕 X κ)

def IsAbsorbedByBox : Prop := ∀ ε > 0, ∀ᶠ i in 𝓕.𝒰, ∃ W, ∃ t > 0, Lasts (𝓕.term i) W (fun _ => t * 𝓕.unit i) (ε * 𝓕.unit i) ε ∧
  (X i * ∏ j, W j).hull (𝓕.const i) ((1 + ε) * (κ i * t ^ 2) / ε) ≤ (1 + ε) * (κ i * t ^ 2)

variable {𝓕 X κ}

theorem _root_.Maass.Varieties.Box.lasts {a} (b : 𝓕.Box B a) (p : ∀ i, 0 ≤ a i) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in 𝓕.𝒰, ∃ W, Lasts (𝓕.term i) W (a · * 𝓕.unit i) (ε * 𝓕.unit i) ε ∧ ∏ j, W j = B i :=
  let ⟨δ, d, h⟩ := exists_lasts p e; (b δ d).mono fun i => .imp fun W => .imp_left (h _ (𝓕.unit_pos i) W)

variable [∀ i, Complete (Ω i)]

theorem _root_.Maass.Varieties.Swallows.soaks (h : 𝓕.Swallows X κ) (x : 𝓕.Over X) (p : ∀ i, 0 < κ i) : IsAbsorbedByBox 𝓕 X κ := fun ε e => by
  obtain ⟨k, B, z, b, h⟩ := h
  obtain ⟨δ, d, d₁, d₂⟩ := Slopes.exists_small ((Slopes.small (ε := 1) id).and (Slopes.small (ε := ε) (132 * ·)))
  have l : 0 ≤ (1 + ε) / ε := by positivity
  filter_upwards [b 2 _ (pow_pos d 2), Stable.eventually_hull_le (x.mul (b.box z).even.over) (fun i => by have := p i; have := z i; positivity) l
    ((h _ l).trans_lt (lt_add_of_pos_right _ e))] with i ⟨W, w, eq⟩ h
  have u := 𝓕.unit_pos i
  have k1 : (1 : ℝ) ≤ k i := Nat.one_le_cast.2 (z i)
  have s := div_le_self d.le k1
  rw [← div_pow] at w
  refine ⟨W, k i, by positivity, ⟨2 * (k i * 𝓕.unit i), δ / k i, ⟨by positivity, s.trans d₁⟩, fun _ => ⟨by positivity, lt_two_mul_self (by positivity)⟩, ?_, by linarith,
    w.mono (by gcongr; nlinarith) le_rfl⟩, by rwa [eq, mul_div_right_comm]⟩
  field_simp; linarith

theorem _root_.Maass.Varieties.Fits.soaks (h : 𝓕.Fits B X κ) (b : 𝓕.Box B 1) (x : 𝓕.Over X) (p : ∀ i, 0 < κ i) : IsAbsorbedByBox 𝓕 X κ := fun ε e => by
  obtain ⟨m, m0, h⟩ := ((eventually_gt_atTop 0).and (h (ε / (1 + ε)) (by positivity))).exists
  replace b := Stable.box_pow b m
  have lt : (1 + ε / (1 + ε)) * m ^ 2 < (1 + ε) * m ^ 2 := by gcongr; exact div_lt_self e (by simpa)
  filter_upwards [b.lasts (by simp) e, Stable.eventually_hull_le (x.mul b.even.over) p (by positivity) (h.trans_lt lt)] with i ⟨W, w, eq⟩ h
  exact ⟨W, m, by positivity, by simpa using w, by rw [eq, ← Pi.mul_apply X]; convert h using 1; exacts [congrArg _ (by field_simp), by ring]⟩

end

theorem _root_.RankTwoForms.Surf.IsChange.toChange_sysMap {E k : Lin} [Tensor E] [Tensor k] [Complete E] [Complete k] {S : Surf E} {T : Surf k} {f} (h : S.IsChange T f) (X) :
    h.toChange.sys X = (Fun.map f).sysMap X := congrArg₂ sys (h.toChange_apply _) (h.toChange_apply _)

namespace Multi
variable (A : Multi) {B : Multi}

theorem isProduct (n) : A.IsProduct (A.var n) := by unfold var; exact (A.exists_product n).choose_spec

theorem var_const (n) : (A.var n).const = (MultiSurfaceFunctions.const n A.k).range := (A.isProduct n).const_eq

theorem var_field (n) : (A.var n).field = A.field n := (A.isProduct n).field_eq

variable {A} {X T : Fin n → ℕ → Sys (Fun A.k)} {κ : Fin n → ℕ → ℝ} {a : Fin n → Fin 2 → ℝ} {L : Fin n → ℝ}

theorem prod_hull_le {X : Fin n → Sys (Fun A.k)} (x : ∀ j, (X j).Over (A.S j).V.const (A.S j).V.field) (l : ∀ j, 0 ≤ L j) :
    ∏ j, (X j).hull (A.S j).V.const (L j) ≤ (MultiSurfaceFunctions.prod X).hull (A.var n).const (∏ j, L j) := A.var_const n ▸ prod_hull_le' x l

theorem over_prods (x : ∀ j : Fin n, ((A.S j).V.family.scale u).Over (X j)) : (A.scaled u n).Over fun i => MultiSurfaceFunctions.prod (X · i) :=
  (eventually_all (l := (hyperfilter ℕ).toFilter) |>.2 x).mono fun _ x => (over_prod x).mono (A.var_const n).ge (A.var_field n).ge

theorem prod_hullIn_le (x : ∀ j : Fin n, ((A.S j).V.family.scale u).Over (X j)) (p : ∀ j i, 0 < κ j i) (l : ∀ j, 0 ≤ L j) :
    ∏ j : Fin n, ((A.S j).V.family.scale u).hullIn (X j) (κ j) (L j) ≤ (A.scaled u n).hullIn (fun i => MultiSurfaceFunctions.prod (X · i)) (fun i => ∏ j, κ j i) (∏ j, L j) := by
  refine le_of_tendsto_of_tendsto (b := (hyperfilter ℕ).toFilter) (tendsto_finsetProd _ fun j _ => tendsto_hullIn (x j) (p j) (l j))
    (tendsto_hullIn (over_prods x) (fun i => Finset.prod_pos fun j _ => p j i) (Finset.prod_nonneg fun j _ => l j)) ((eventually_all (l := (hyperfilter ℕ).toFilter) |>.2 x).mono fun i x => ?_)
  dsimp only
  rw [Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  exact div_le_div_of_nonneg_right (prod_hull_le x fun j => mul_nonneg (l j) (p j i).le) (Finset.prod_nonneg fun j _ => (p j i).le)

theorem prod_stable_le (x : ∀ j : Fin n, ((A.S j).V.family.scale u).Over (X j)) (l : ∀ j, 0 ≤ L j) :
    ∏ j : Fin n, ((A.S j).V.family.scale u).hull (X j) (L j) ≤ (A.scaled u n).hull (fun i => MultiSurfaceFunctions.prod (X · i)) (∏ j, L j) := by
  have : Nonempty {a : Fin n × Fin 2 → ℝ // ∀ i, 0 < a i} := ⟨1, by simp⟩
  refine le_ciInf fun ⟨a, p⟩ => (Finset.prod_le_prod₀ (fun j _ => hull_nonneg (x j) (l j)) fun j _ => hull_le_hullAt (x j) (fun i => p (j, i)) (l j)).trans ?_
  refine le_of_tendsto_of_tendsto (b := (hyperfilter ℕ).toFilter) (tendsto_finsetProd _ fun j _ => tendsto_termHull (x j) (fun i => p (j, i)) (l j))
    (tendsto_termHull (over_prods x) p (Finset.prod_nonneg fun j _ => l j)) ((eventually_all (l := (hyperfilter ℕ).toFilter) |>.2 x).mono fun i x => ?_)
  have z := (A.scaled u n).unit_pos i
  have h := (A.isProduct n).le_hull x (fun j => mul_pos (p j) z) fun j => mul_nonneg (l j) (pow_pos z 2).le
  rw [Finset.prod_mul_distrib, Fin.prod_const] at h
  simp only [Stable.termHull, Finset.prod_div_distrib, Fintype.card_prod, Fintype.card_fin, pow_mul']
  exact (div_le_div_of_nonneg_right h (Finset.prod_nonneg fun _ _ => sq_nonneg _)).trans_eq (congrArg _ (Fin.prod_const n ((A.scaled u n).unit i ^ 2)))

theorem box_prod (b : ∀ j : Fin n, ((A.S j).V.family.scale u).Box (T j) (a j)) (p : ∀ j i, 0 ≤ a j i) :
    (A.scaled u n).Box (fun i => MultiSurfaceFunctions.prod (T · i)) fun i => a i.1 i.2 := fun ε e =>
  (eventually_all (l := (hyperfilter ℕ).toFilter) |>.2 fun j => (b j).lasts (p j) e).mono fun i h => by
    choose W w eq using h
    exact ⟨_, (A.isProduct n).isBox (t := ε * (A.scaled u n).unit i) w, by simp only [MultiSurfaceFunctions.prod_prod, eq]⟩

variable (t : ∀ j : Fin n, ((A.S j).V.family.scale u).IsPad (T j) (κ j) (a j))
include t

theorem full_prod : letI v := ∏ i : Fin n × Fin 2, a i.1 i.2; (A.scaled u n).hullIn (fun i => MultiSurfaceFunctions.prod (T · i)) (fun i => ∏ j, κ j i) v = v := by
  have l j := Finset.prod_nonneg (s := .univ) fun i _ => ((t j).pos i).le
  have o j := (t j).box.even.over
  rw [Fintype.prod_prod_type]
  exact (hullIn_le (over_prods o) (fun i => Finset.prod_pos fun j _ => (t j).unit_pos i) (Finset.prod_nonneg fun j _ => l j)).antisymm
    ((Finset.prod_congr rfl fun j _ => (t j).full.symm).trans_le (prod_hullIn_le o (fun j => (t j).unit_pos) l))

theorem absorbed_prod {Y} (x : ∀ j : Fin n, ((A.S j).V.family.scale u).Over (X j)) (s : ∀ j, IsAbsorbedByBox ((A.S (j : Fin n)).V.family.scale u) (T j * X j) (κ j))
    (y : (A.scaled u n).Over Y) (c : (A.scaled u n).Covers (fun i => MultiSurfaceFunctions.prod (X · i)) Y) : (A.scaled u n).Absorbed ((fun i => MultiSurfaceFunctions.prod (T · i)) * Y) fun i => ∏ j, κ j i := by
  have p i := Finset.prod_pos (s := .univ) fun j _ => (t j).unit_pos i
  refine absorbed_of_mean (box_prod (fun j => (t j).box) fun j i => ((t j).pos i).le) (fun i => (t _).pos _) p (full_prod t) y fun Λ l ε e => ?_
  obtain ⟨δ, d, d₁, d₂⟩ := Slopes.exists_small ((Slopes.small (·) e).and (Slopes.small (ε := 1 + ε) (fun δ => (1 + n * δ * Λ + δ * Λ) * (1 + δ) ^ n) (by simpa)))
  filter_upwards [c δ d, eventually_all (l := (A.scaled u n).𝒰.toFilter) |>.2 fun j => (t j).box.even.over.and ((x j).and (s j δ d))] with i c h
  choose o x W r r0 b le using h
  refine ⟨_, fun j => r j.1, fun j => r0 _, ((A.isProduct n).isBox (t := δ * (A.scaled u n).unit i) b).mono (mul_le_mul_of_nonneg_right d₁ ((A.scaled u n).unit_pos i).le) d₁, ?_⟩
  have hi := hull_prod_le (fun j => ((o j).mul (x j)).mul (b j).isOver) l.le (fun j => by have := r0 j; have := (t j).unit_pos i; positivity) d le
  rw [Finset.prod_mul_distrib, Fin.prod_const, Finset.prod_mul_distrib, ← MultiSurfaceFunctions.prod_mul, ← MultiSurfaceFunctions.prod_mul] at hi
  rw [show (A.scaled u n).const i = _ from A.var_const n] at c ⊢
  simp only [MultiSurfaceFunctions.prod_prod, Fintype.prod_prod_type (f := fun i : _ × Fin 2 => r i.1), Fin.prod_const, Pi.mul_apply]
  have v0 : 0 ≤ (∏ j, κ j i) * ∏ j, r j ^ 2 := by have := p i; positivity
  generalize (∏ j, κ j i) * ∏ j, r j ^ 2 = v at *
  replace c := c _ ((over_prod o).mul (over_prod fun j => (b j).isOver)).top (Λ * ((1 + δ) ^ n * v)) (by positivity)
  rw [mul_assoc (MultiSurfaceFunctions.prod _), mul_left_comm (MultiSurfaceFunctions.prod _)] at hi ⊢
  exact (Sys.hull_mono (Λ' := Λ * ((1 + δ) ^ n * v)) (by positivity) (by grw [← d]; simp)).trans (by linear_combination c + hi + v * d₂)

theorem isPad_prod (s : ∀ j, IsAbsorbedByBox ((A.S (j : Fin n)).V.family.scale u) (T j) (κ j)) : (A.scaled u n).IsPad (fun i => MultiSurfaceFunctions.prod (T · i)) (fun i => ∏ j, κ j i) fun i => a i.1 i.2 :=
  ⟨fun _ => (t _).pos _, fun i => Finset.prod_pos fun j _ => (t j).unit_pos i, box_prod (fun j => (t j).box) fun j i => ((t j).pos i).le, full_prod t, by
    simpa using absorbed_prod t (X := 1) (Y := 1) (fun _ => .one) (by simpa) .one fun ε e => .of_forall fun _ _ _ _ l => by simpa [MultiSurfaceFunctions.prod] using mul_nonneg e.le l⟩

omit t
variable (f : A.Hom B) {Y : ℕ → Sys (MultiSurfaceFunctions n B.k)}

theorem Hom.exists_covering (y : (B.scaled u n).Over Y) :
    ∃ Z : Fin n → _, (∀ j : Fin n, ((A.S j).V.family.scale u).Over (Z j)) ∧ (B.scaled u n).Covers (fun i => f.sys (MultiSurfaceFunctions.prod (Z · i))) Y := by
  choose! Z z c using fun (i : ℕ) (y : (Y i).Over (B.var n).const (B.var n).field) =>
    f.exists_covers (ε := 1 / (i + 1)) (y.mono (B.var_const n).le (B.var_field n).le) (by positivity)
  refine ⟨fun j i => Z i j, fun j => y.mono fun i y => z i y j, fun ε e => ?_⟩
  rw [← var_const] at c
  filter_upwards [y, Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e)] with i y s M m Λ l
  exact (c i y M m Λ l).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right s l))

theorem Hom.eventually_pad_product (y : (B.scaled u n).Over Y) : ∀ᶠ T in Filter.pi fun j : Fin n => ((A.S j).V.family.scale u).late .univ,
    letI P i := f.sys (MultiSurfaceFunctions.prod fun j => (T j).sys i); letI κ i := ∏ j, (T j).κ i
    (B.scaled u n).IsPad P κ (fun i => (T i.1).width i.2) ∧ (B.scaled u n).Absorbed (P * Y) κ := by
  obtain ⟨Z, z, c⟩ := f.exists_covering y
  let e (j : Fin n) := (f.change j).toChange.family.scale u
  have eq (j X i) : (e j).sys X i = (Fun.map f.emb).sysMap (X i) := (f.change j).toChange_sysMap _
  filter_upwards [eventually_pi fun j => (e j).eventually_isPad₂ .univ, eventually_pi fun j => eventually_swallows_sys_mul .univ (z j)] with T t s
  replace s j : ((B.S (j : Fin n)).V.family.scale u).Swallows ((e j).sys (T j).sys * (e j).sys (Z j)) (T j).κ := by
    convert (e j).absorbs_baseChange ((T j).over.mul (z j)) (T j).κ_pos (s j); ext; simp [eq]
  have o j := (t j).box.even.over
  have x j := (e j).over (z j)
  have a := isPad_prod t fun j => ((s j).of_mul (o j) (x j) (T j).κ_pos).soaks (o j) (T j).κ_pos
  have b := absorbed_prod t x (fun j => (s j).soaks ((o j).mul (x j)) (T j).κ_pos) y
  simp only [eq, Hom.sys_prod] at a b c ⊢
  exact ⟨a, b c⟩

theorem Hom.tendsto_product (y : (B.scaled u n).Over Y) (l : 0 ≤ Λ) :
    Tendsto (fun T => (B.scaled u n).hullIn ((fun i => f.sys (MultiSurfaceFunctions.prod fun j => (T j).sys i)) * Y) (fun i => ∏ j, (T j).κ i) Λ)
      (Filter.pi fun j : Fin n => ((A.S j).V.family.scale u).late .univ) (𝓝 ((B.scaled u n).hull Y Λ)) := by
  refine tendsto_order.2 ⟨fun c h => (f.eventually_pad_product y).mono fun T t => h.trans_le (t.1.hull_le y l), fun c h => ?_⟩
  have := nonempty_of_neBot ((B.scaled u n).late .univ)
  obtain ⟨S, h⟩ := exists_lt_of_ciInf_lt ((hullOver_univ y l).trans_lt h)
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 h) Λ
  obtain ⟨δ, d, later⟩ := Stable.exists_corankDominated (B.scaled u n) e
  have p i := mul_pos d (S.width_pos i)
  filter_upwards [f.eventually_pad_product S.over, eventually_pi fun j : Fin n => Stable.eventually_width_le_and_le_width (𝓕 := (A.S j).V.family.scale u) (s := .univ) (fun i _ => p (j, i)) 0] with T t w
  have := (later .univ S.isPad t.1 .one (by simpa using t.2) (fun i _ => ⟨(w i.1).1 i.2 (by simp), by simpa using (p i).le⟩) (by simp)).hullIn_le y l
  simp only [Finset.compl_univ, Finset.prod_empty, mul_one, Pad.unit_univ] at this lt
  linarith

end Multi
end RankTwoForms.Hybrid
