import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Limit
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.SubfieldMatrices
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Defs

noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open NumberField Module Finset Filter Topology TestsBoundedBy
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] (i : K →+* Qbar) {n : ℕ}

def below (v : Spot (layer n)) : Spot K := v.map fun w => under i (Function.surjInv (under_surjective (algebraMap (layer n) Qbar)) w)

omit [NumberField K] [NumberField E] in
theorem below_comp (f : E →+* K) (v : Spot (layer n)) : below (i.comp f) v = (below i v).map (under f) := by cases v <;> rfl

omit [NumberField K] in
theorem below_eq (f : K →+* layer n) (v) : below ((algebraMap _ Qbar).comp f) v = v.map (under f) := by
  rw [below_comp]; simp [below, Function.surjInv_eq]

theorem finite_below (u : Spot K) : {v : Spot (layer n) | below i v = u}.Finite :=
  let ⟨s, h, _⟩ := exists_fibre (Rat.castHom (layer n)) (u.map (under (Rat.castHom K)))
  s.finite_toSet.subset fun v (e : _ = u) => (h v).2 (by rw [← e, ← below_comp, ← below_eq]; congr 1; exact Subsingleton.elim ..)

def fibre (n : ℕ) (u : Spot K) : Finset (Spot (layer n)) := (finite_below i u).toFinset

@[simp] theorem mem_fibre {u v} : v ∈ fibre i n u ↔ below i v = u := Set.Finite.mem_toFinset _

theorem eventually_factors : ∀ᶠ n in atTop, ∃ f : K →+* layer n, (algebraMap _ Qbar).comp f = i := by
  let b := finBasis ℚ K
  choose N h using fun k => exists_mem_layer (i (b k))
  refine (eventually_all.2 fun k => eventually_ge_atTop (N k)).mono fun n l => ⟨i.codRestrict (layer n) fun x => ?_, rfl⟩
  simp only [← congrArg i (b.sum_repr x), map_sum, Rat.smul_def, map_mul, map_ratCast]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem ..) (layer_mono (l k) (h k))

theorem inf_eq_zero {L : Lin} [World L] {U V : L.Div} (u : 0 ≤ U) (v : 0 ≤ V) : U ⊓ V = 0 ↔ U.1 * V.1 = 0 :=
  Subtype.ext_iff.trans <| funext_iff.trans <| .trans (forall_congr' fun x => show min (U.1 x) (V.1 x) = 0 ↔ U.1 x * V.1 x = 0 by
    have : 0 ≤ U.1 x ∧ 0 ≤ V.1 x := ⟨u x, v x⟩
    rw [mul_eq_zero]; grind) funext_iff.symm

variable {L : ℕ → Lin} [∀ n, World (L n)] (𝓜 : ∀ n, LargeMatrices (layer n) (L n))

def above (u : Spot K) (n : ℕ) : (L n).Div := ∑ v ∈ fibre i n u, (weight v : ℝ) • (𝓜 n).div v

theorem above_nonneg (u n) : 0 ≤ above i 𝓜 u n := sum_nonneg fun v _ x => mul_nonneg (Nat.cast_nonneg _) ((𝓜 n).div_nonneg v x)

theorem above_mul {u u'} (h : u ≠ u') : (above i 𝓜 u n).1 * (above i 𝓜 u' n).1 = 0 := by
  simp only [above, Submodule.coe_sum, sum_mul_sum, Submodule.coe_smul, smul_mul_smul_comm]
  refine sum_eq_zero fun v m => sum_eq_zero fun v' m' => ?_
  rw [(inf_eq_zero ((𝓜 n).div_nonneg v) ((𝓜 n).div_nonneg v')).1 ((𝓜 n).div_inf (by rintro rfl; simp_all)), smul_zero]

theorem sum_above (f : E →+* K) {u} {s : Finset (Spot K)} (h : ∀ v, v ∈ s ↔ v.map (under f) = u) : ∑ v ∈ s, above i 𝓜 v n = above (i.comp f) 𝓜 u n := by
  classical
  unfold above
  rw [← sum_biUnion fun a _ b _ ne => disjoint_left.2 fun v m k => ne (((mem_fibre i).1 m).symm.trans ((mem_fibre i).1 k))]
  exact sum_congr (by ext; simp only [mem_biUnion, mem_fibre, exists_eq_right', h, below_comp]) fun _ _ => rfl

theorem eventually_divisorDegree_above (u) : ∀ᶠ n in atTop, ddeg (above i 𝓜 u n) = finrank ℚ (layer n) / finrank ℚ K * weight u := by
  filter_upwards [eventually_factors i]
  rintro n ⟨f, rfl⟩
  obtain ⟨s, h, e⟩ := exists_fibre f u
  have := finrank_pos (R := ℚ) (M := K)
  rw [above, show fibre _ n u = s by ext; rw [mem_fibre, below_eq, h]]
  simp only [map_sum, map_smul, PrimeDivisors.divisorDegree_div, smul_eq_mul, mul_one]
  field_simp; rw [mul_comm]; exact mod_cast e

theorem limit_matrices {𝒰 c} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 L c L') (hc : ∀ n, finrank ℚ (layer n) / finrank ℚ K = c n) :
    ∃ 𝓜' : LargeMatrices K L', ∀ u n, Λ.term n (𝓜'.div u) = (weight u : ℝ)⁻¹ • above i 𝓜 u n := by
  have pos u n : 0 ≤ (weight u : ℝ)⁻¹ • above i 𝓜 u n := fun x => mul_nonneg (by positivity) (above_nonneg i 𝓜 u n x)
  choose V term p d using fun u => Λ.exists_div_of_tendsto (C := 1) (pos u) (tendsto_nhds_of_eventually_eq (Λ.le_atTop
    ((eventually_divisorDegree_above i 𝓜 u).mono fun n e => by have := Λ.pos n; have := weight_pos u; rw [map_smul, e, hc, smul_eq_mul]; field)))
  have ne n : Nonempty (Large K → Large (layer n)) := ⟨fun _ => ⟨0, (Large _).zero_mem⟩⟩
  obtain ⟨φ, hom⟩ := (skolem (F := (𝒰 : Filter ℕ)) (P := fun n (φ : Large K → Large (layer n)) => ∃ ψ : Large K →+* Large (layer n), φ = ψ ∧
      (∀ (a b : Large K) k, a.1 k = b.1 k → (φ a).1 k = (φ b).1 k) ∧ ∀ {a : Large K} {D}, SizeLe a.1 D →
        deg (Sum.elim (fun _ => 0) fun _ => Λ.term n (Finsupp.linearCombination ℝ V D)) ((𝓜 n).graph (φ a)) = 0)).1 <| by
    filter_upwards [Λ.le_atTop (eventually_factors i)]
    rintro n ⟨f, e⟩
    obtain ⟨ψ, h, k⟩ := exists_restrict f (𝓜 n) (s := fibre i n) fun u v => by rw [mem_fibre, ← e, below_eq]
    exact ⟨ψ, ψ, rfl, fun a b k e => by rw [h, h, e], by simpa only [Finsupp.apply_linearCombination, Function.comp_def, term] using! @k⟩
  let g n := Equiv.swap (𝓜 n).site (𝓜 0).site
  have rep n : IsRep fun a => perm (g n) ((𝓜 n).graph a) := IsRep.hom ⟨(𝓜 n).act, (𝓜 n).mem_graph⟩ (perm (g n)).toHom
  let W (D : Spot K →₀ ℝ) : Unit ⊕ Unit → L'.Div := Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ V D
  have low {a : Large K} {D} (h : SizeLe a.1 D) : ∀ᶠ n in 𝒰, let G := perm (g n) ((𝓜 n).graph (φ n a))
      Bdl G ∧ ht G / c n ≤ vol (fun k => Λ.term n (W D k)) G / c n := hom.mono fun n ⟨_, _, _, k⟩ => ⟨(subbundle_perm_iff _).2 ((𝓜 n).bdl_graph _), by
    rw [ht_perm _ ((𝓜 n).bdl_graph _), vol_perm, ← sub_eq_zero.1 (k h)]; apply le_of_eq; congr 2; funext k; cases k <;> simp [W]⟩
  choose G a graph t using fun a => exists_graph Λ (fun n => (rep n).isGraph (φ n a)) <| by
    obtain ⟨D, h⟩ := exists_size a
    obtain ⟨C, l⟩ := (Λ.tendsto_divisorDegree (0 ⊔ W D (.inr ()))).isBoundedUnder_le
    refine .of_ht_le (C := C) (((low h).and l).mono fun n ⟨⟨b, h⟩, l⟩ => ⟨b, h.trans (le_trans (div_le_div_of_nonneg_right ?_ (Λ.pos n).le) l)⟩)
    exact (vol_mono (D' := fun _ => Λ.term n (0 ⊔ W D (.inr ()))) (by simp [W, Λ.term_sup]) _).trans (by rw [vol_const, ((rep n).isGraph _).rk_eq, one_mul])
  have m x : MapsTo Λ (fun n => (rep n).op (φ n x)) (a x) := ⟨_, _, fun n => (rep n).isGraph _, graph x, t x⟩
  have b {a : Large K} {D} (h : SizeLe a.1 D) := (t a).ht_le_of_tendsto (low h) ((t a).tendsto_vol _)
  exact ⟨{
    div := V, div_nonneg := p, divisorDegree_div := d, site := (𝓜 0).site, graph := G, mem_graph := graph
    div_inf h := Λ.div_ext fun n => by rw [Λ.term_inf, term, term, map_zero, inf_eq_zero (pos _ n) (pos _ n)]; simp [above_mul i 𝓜 h]
    act := .mk' ⟨⟨a, (m 1).unique .one (hom.mono fun n ⟨_, e, _⟩ => by simp [e])⟩,
      fun x y => (m _).unique ((m x).mul (m y)) (hom.mono fun n ⟨_, e, _⟩ => by simp [e])⟩
      fun x y => (m _).unique ((m x).add (m y)) (hom.mono fun n ⟨_, e, _⟩ => by simp [e])
    on_graph x := Λ.on_of_to (t x) fun n => by simpa [g] using On.image ((𝓜 n).on_graph (φ n x)) (g n)
    bdl_graph x := (b (exists_size x).choose_spec).1
    act_congr {x y} h := eq_of_isGraph (graph x) (((t x).congr (hom.mono fun n ⟨_, _, e, _⟩ => congrArg _
      (IsGraph.unique ((𝓜 n).mem_graph _) (by rw [(𝓜 n).act_congr (h.mono (e x y))]; exact (𝓜 n).mem_graph _)))).unique (t y) ▸ graph y)
    deg_graph {x D} h := le_antisymm (by simpa [(graph x).map_fst] using deg_le_map (D := W D) .fst (b h).1 (graph x).inj) (sub_nonneg.2 (b h).2) }, term⟩

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
