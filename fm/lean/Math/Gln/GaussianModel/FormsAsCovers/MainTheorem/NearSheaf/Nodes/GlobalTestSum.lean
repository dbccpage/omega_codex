import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.SignedRestrictions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Basic

noncomputable section

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter Topology
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
open GaussianFoundations.Ideles (Place)
open MvPolynomial (X)
open Exact (Class Term)

variable {P : Type} [Divisors P] {d m : ℕ} [NeZero d] {G D W Z : P → ℝ} {ζ : Class P} {c : ℝ}

variable (ζ) in
def degree (T : Sheaves P) (D : P → ℝ) (j : ℕ) : Module.End ℝ (T.Ob → ℝ) := ((ζ.terms j).map fun t => signedRestriction T (t.first D) * T.op t.Θ).sum

omit [Divisors P] in
theorem degree_apply {T j χ M} : degree ζ T D j χ M = ((ζ.terms j).map fun t => signedRestriction T (t.first D) (T.op t.Θ χ) M).sum := by
  rw [degree]; induction ζ.terms j using Multiset.induction <;> simp [*]

theorem first_small {t : Term P} (h : t.IsValid m) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (b : Below D Z) : t.first D ∈ (whole P).small .univ Z := by
  obtain ⟨c, l⟩ := h.bounded
  refine mem_small.2 ⟨h.first div pos, .trans ⟨|c|, abs_nonneg c, fun p => ?_⟩ b⟩
  exact (abs_mul ..).trans_le (mul_le_mul ((l p).trans (le_abs_self c)) ((abs_of_nonneg (le_min (pos p) (h.nonneg p))).trans_le (min_le_left ..)) (abs_nonneg _) (abs_nonneg c))

omit [Divisors P] in
theorem eventually_terms {α : Type*} {l : Filter α} [CountableInterFilter l] {Q : Term P → α → Prop} (h : ∀ j, ∀ t ∈ ζ.terms j, ∀ᶠ a in l, Q t a) :
    ∀ᶠ a in l, ∀ j, ∀ t ∈ ζ.terms j, Q t a := eventually_countable_forall.2 fun j => (ζ.terms j).finite_toSet.eventually_all.2 (h j)

theorem degree_eq (h : ζ.IsValid m) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) :
    ∀ᶠ T in (whole P).rich, ∀ ⦃Q χ M⦄, T.IsThick Q → T.Additive Q χ → Q M → ∀ j, degree ζ T D j χ M = T.op (ζ.poly D j) χ M := by
  filter_upwards [eventually_terms fun j t k => eventually_small (first_small (h j t k) div pos (.of_le pos le_rfl))] with T s Q χ M q a k j
  rw [degree_apply, Multiset.map_congr rfl fun t i => signedRes_eq_op q (s j t i) (q.additive_op a _) k, Class.poly]
  induction ζ.terms j using Multiset.induction <;> simp [Term.poly, *]

theorem additive_degree (h : ζ.IsValid m) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (g : G ∈ (whole P).Div) :
    ∀ᶠ T in (whole P).rich, ∀ ⦃χ⦄, T.Additive (T.LiesOn (G ⊓ D)) χ → ∀ j, T.Additive (T.LiesOn G) (degree ζ T D j χ) := by
  filter_upwards [eventually_terms fun j t k => eventually_small (first_small (h j t k) div pos (.of_le pos le_rfl)), eventually_inf g div] with T s inf χ a j A B C e x y z
  simp only [degree_apply, ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl fun t i => ?_)
  have {E} (k : T.Eff E ∧ Below E D) := (thick_liesOn G).additive_res k.1 (((thick_liesOn _).additive_op a t.Θ).mono fun N n => inf N n.1 (n.2.of_isBelow k.2))
  exact (this (s j t i).pos).sub (this (s j t i).neg) e x y z

variable (d ζ W Z) in
def Computes (Φ : Operator P) : Prop := ∀ ⦃D⦄, D ∈ (whole P).Div → 0 ≤ D → D ≤ W ⊔ 0 → ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
  ∀ M, T.LiesOn Z M ∨ Below D Z → Tendsto (degree ζ T D · χ M) atTop (𝓝 (T.res D (Φ T χ) M))

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {pr : P → Pair n} {s : Finset (Place (Fld n))} {𝔭 𝔮 : Place (Fld n)} {p : P}

omit [Divisors P] in
theorem leg_unique (a : 0 < leg pr 𝔭 p) (b : 0 < leg pr 𝔮 p) : 𝔭 = 𝔮 := by
  have {𝔭} (a : 0 < leg pr 𝔭 p) : 𝔭 = (pr p).det.prime := not_not.1 fun z => a.ne' (mul_eq_zero_of_left ((pr p).det.zFin_of_ne z) _)
  exact (this a).trans (this b).symm

theorem map_special (s : Finset (Place (Fld n))) (p) {f : ℝ → ℝ} (z : f 0 = 0) : f (∑ 𝔭 ∈ s, special pr 𝔭 p) = ∑ 𝔭 ∈ s, f (special pr 𝔭 p) := by
  by_cases! h : ∀ 𝔭 ∈ s, special pr 𝔭 p = 0
  · simp +contextual [h, z]
  obtain ⟨𝔭, m, ne⟩ := h
  have pos {𝔭} (ne : special pr 𝔭 p ≠ 0) := (lt_min_iff.1 ((special_nonneg p).lt_of_ne' ne)).1
  have e (𝔮) (_ : 𝔮 ∈ s) (n : 𝔮 ≠ 𝔭) : special pr 𝔮 p = 0 := not_not.1 fun k => n (leg_unique (pos k) (pos ne))
  rw [Finset.sum_eq_single_of_mem 𝔭 m e, Finset.sum_eq_single_of_mem 𝔭 m fun 𝔮 k n => by rw [e 𝔮 k n, z]]

variable (pr s G D c) in
structure Meet : Prop where
  family : IsFamily pr
  left : G ∈ (whole P).Div
  div : D ∈ (whole P).Div
  nonneg : 0 ≤ D
  pos : 0 ≤ c
  le : G ⊓ D ≤ c • ∑ 𝔭 ∈ s, special pr 𝔭

namespace Meet

variable (h : Meet G D c pr s)
include h

theorem special_div (𝔭) : special pr 𝔭 ∈ (whole P).Div := (isNode_special h.family 𝔭).div

theorem liesOn {T : Sheaves P} {M} (k : T.LiesOn (G ⊓ D) M) : T.LiesOn (∑ 𝔭 ∈ s, special pr 𝔭) M := k.of_le c (fun p _ => h.le p) h.pos

theorem part (𝔭) : D ⊓ c • special pr 𝔭 ∈ (whole P).Div ∧ 0 ≤ D ⊓ c • special pr 𝔭 ∧ Below (D ⊓ c • special pr 𝔭) (special pr 𝔭) :=
  have n := le_inf h.nonneg (smul_nonneg h.pos (special_nonneg (pr := pr) (𝔭 := 𝔭)))
  ⟨inf_div h.div (Submodule.smul_mem _ _ (h.special_div 𝔭)), n, below_of_le n c (fun _ => min_le_right ..) h.pos⟩

theorem deep_div : G - c • ∑ 𝔭 ∈ s, special pr 𝔭 ∈ (whole P).Div := by have := h.left; have := h.special_div; divisor

theorem deep_le : G - c • ∑ 𝔭 ∈ s, special pr 𝔭 ≤ G := sub_le_self _ (smul_nonneg h.pos (Finset.sum_nonneg fun _ _ => special_nonneg))

theorem le_deep (q : 0 < (G - c • ∑ 𝔭 ∈ s, special pr 𝔭) p) : D p ≤ c * ∑ 𝔭 ∈ s, special pr 𝔭 p := by
  simpa using (min_le_iff.1 (h.le p)).resolve_left (sub_pos.1 q).not_ge

theorem res_deep : ∀ᶠ T in (whole P).rich, ∀ ⦃t u⦄, Glues pr T s t u → ∀ ⦃M⦄, T.LiesOn (G - c • ∑ 𝔭 ∈ s, special pr 𝔭) M →
    T.res D u M = ∑ 𝔭 ∈ s, T.res (D ⊓ c • special pr 𝔭) (t 𝔭) M := by
  filter_upwards [signedRes_sum h.deep_div h.div s (fun 𝔭 => mem_small.2 ⟨(h.part 𝔭).1, .of_le (h.part 𝔭).2.1 inf_le_left⟩) (mem_small.2 ⟨h.div, .of_le h.nonneg le_rfl⟩)
    fun p q => (min_eq_left (h.le_deep q)).symm.trans (map_special s p (f := fun x => min (D p) (c * x)) (by simpa using h.nonneg p)), signedRes_eq_res_of_nonneg h.div h.nonneg h.deep_div,
    s.eventually_all.2 fun 𝔭 _ => (signedRes_eq_res_of_nonneg (h.part 𝔭).1 (h.part 𝔭).2.1 h.deep_div).and (eventually_div (h.part 𝔭).1)] with T sum e each t u g M k
  have a := g.1.mono fun _ k => h.liesOn (Objects.LiesOn.mono k fun p _ => inf_le_inf_right D h.deep_le p)
  rw [← e a k, sum a k]
  refine Finset.sum_congr rfl fun 𝔭 i => ((each 𝔭 i).1 (a.mono fun _ k => k.mono fun _ _ => min_le_min_left _ (min_le_left ..)) k).trans ?_
  exact thick_top.res_congr ⟨(each 𝔭 i).2, (h.part 𝔭).2.1⟩ (fun N _ k => g.eq i (k.of_isBelow (h.part 𝔭).2.2)) trivial

theorem tendsto (valid : ζ.IsValid m) {Φ : _ → Operator P} (ext : ∀ 𝔭 ∈ s, Computes d W (special pr 𝔭) ζ (Φ 𝔭)) (le : D ≤ W ⊔ 0) :
    ∀ᶠ T in theories P d, ∀ ⦃χ u⦄, T.Additive (T.LiesOn (∑ 𝔭 ∈ s, special pr 𝔭)) χ → (∀ 𝔭 ∈ s, ∃ a, T.IsTest (T.LiesOn (special pr 𝔭)) a χ) →
      Glues pr T s (Φ · T χ) u → ∀ M, T.LiesOn G M → Tendsto (degree ζ T D · χ M) atTop (𝓝 (T.res D u M)) := by
  filter_upwards [eventually_theories_of_rich (eventually_induct s h.special_div h.left c h.pos), eventually_theories_of_rich h.res_deep, eventually_theories_of_rich (additive_degree valid h.div h.nonneg h.left),
    eventually_theories_of_rich (eventually_inf h.left h.div), eventually_theories_of_rich (eventually_div h.div),
    s.eventually_all.2 fun 𝔭 i => (ext 𝔭 i h.div h.nonneg le).and (ext 𝔭 i (h.part 𝔭).1 (h.part 𝔭).2.1 (inf_le_left.trans le)),
    eventually_theories_of_rich (eventually_terms fun j t k => signedRes_sum h.deep_div h.div s (fun 𝔭 => first_small (valid j t k) (h.part 𝔭).1 (h.part 𝔭).2.1 (.of_le (h.part 𝔭).2.1 inf_le_left))
      (first_small (valid j t k) h.div h.nonneg (.of_le h.nonneg le_rfl)) fun p q => (congrArg (t.f p * min · (t.e p)) (min_eq_left (h.le_deep q)).symm).trans
        (map_special s p (f := fun x => t.f p * min (min (D p) (c * x)) (t.e p)) (by simp [show 0 ≤ D p from h.nonneg p, show 0 ≤ t.e p from (valid j t k).nonneg p])))]
    with T induct deep add inf div each split χ u a tests g
  have a' := a.mono fun _ => h.liesOn
  refine induct _ (fun A B C e x y z p q => ?_) (fun 𝔭 i M _ k => ?_) fun M _ k => ?_
  · rw [(thick_liesOn G).additive_res ⟨div, h.nonneg⟩ (g.1.mono fun N k => h.liesOn (inf N k.1 k.2)) e x y z]
    exact (p.add q).congr fun j => (add a' j e x y z).symm
  · rw [(thick_liesOn _).res_congr ⟨div, h.nonneg⟩ (fun N k _ => g.eq i k) k]
    exact (each 𝔭 i).1 (tests 𝔭 i).choose_spec M (.inl k)
  rw [deep g k]
  refine (tendsto_finsetSum s fun 𝔭 i => (each 𝔭 i).2 (tests 𝔭 i).choose_spec M (.inr (h.part 𝔭).2.2)).congr fun j => ?_
  simp only [degree_apply, ← Multiset.sum_map_sum]
  exact congrArg _ (Multiset.map_congr rfl fun t i => (split j t i ((thick_liesOn _).additive_op (a'.mono fun _ k => k.mono fun p _ => inf_le_inf_right D h.deep_le p) _) k).symm)

end Meet

end FormsAsCovers.Summit.Near
