import Gln.Reciprocity.FontaineMazur.JetTransfer.ContactComparison
import Gln.Reciprocity.FontaineMazur.JetTransfer.FamilyGeneratesFibres

open Finset Filter Topology MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {Λ : DepthSpace} {G : Ground Λ} {T : Type}

variable [Fintype T] [DecidableEq T] {C ι ι' : Type} {p : Pencil G C} {δ₀ : Λ} {l : Filter ι} {l' : Filter ι'} [l'.NeBot]
  {u : ι → ℝ} {u' : ι' → ℝ} {R : ι → ℝ → T → ℝ → G.Sub} {P : ι' → T → ℝ → G.Sub} {z : T → C}

def Separated (δ₀ : Λ) (l : Filter ι) (u : ι → ℝ) (J : ι → T → ℝ → G.Sub) (s : Finset T) : Prop :=
  ∀ ⦃a δ ε : ℝ⦄, 0 < a → 0 < δ → 0 < ε → ∀ᶠ i in l, contact (δ • δ₀) (s.inf (J i · a)) (sᶜ.inf (J i · a)) ≤ u i * ε

theorem separated_curve (pos : 0 < δ₀) (curve : p.OnCurve δ₀ l u R z) (line : p.OnLine δ₀ l' u' P z) {s : Finset T}
    (h : Separated δ₀ l' u' P s) : Separated δ₀ l u (R · 1) s := by
  intro a δ ε ha hδ hε
  have d := depth_smul_pos pos hδ
  have := size_pos d
  have := p.degree_pos
  obtain ⟨κ, hκ, e, he, le, meet⟩ := p.exists_meet T ha (θ := ε / (size (δ • δ₀) * (Fintype.card T + 1) * (1 + 4 * a))) (by positivity)
  filter_upwards [curve hκ ha hδ one_pos ha hδ he] with i ⟨hR, Γ, gen, _, fR⟩
  have := hR.pos
  obtain ⟨n, ⟨hP, H, -, fP⟩, apart⟩ := ((line hκ ha hδ he).and (h (ε := size (δ • δ₀) * u i * e) ha hδ (by positivity))).exists
  have := hP.pos
  have key := (meet hR hP fR (fun γ => (fP γ).1) _ le_rfl).contact_le (s := s) d le_rfl
    ⟨gen.mono hR.pos.le le, fun γ _ => (cod_anti d _ le_sup_right).trans ((fP γ).2.trans 
      (mul_le_mul_of_nonneg_left (add_le_add_right le _) hP.pos.le))⟩
  simp only [cond_true, cond_false, div_le_iff₀ (size_pos d)] at key
  exact (key (by grw [apart, le]; exact le_of_eq (by ring))).trans_eq (by field_simp)

theorem dependence_parts_le {δ : Λ} (h : 0 < δ) {a u : ℝ} {J : T → ℝ → G.Sub} (hJ : IsJets a u J) (ha : 0 ≤ a)
    (clusters : Finpartition (univ : Finset T)) {N : Finset T → G.Red h} (le : ∀ s, G.reduce h (G.tensor.left (s.inf (J · a))) ≤ N s)
    {ε : ℝ} (apart : ∀ s ∈ clusters.parts, contact δ (s.inf (J · a)) (sᶜ.inf (J · a)) ≤ u * (size δ * ε)) :
    dependence clusters.parts N ≤ #clusters.parts * (u * ε) := by
  suffices ∀ t ⊆ clusters.parts, dependence t N ≤ #t * (u * ε) from this _ subset_rfl
  intro t sub
  induction t using cons_induction with
  | empty => simp
  | cons s t out ih =>
    rw [cons_subset] at sub
    have rest : G.reduce h (G.tensor.left (sᶜ.inf (J · a))) ≤ t.inf N := Finset.le_inf fun s' mem =>
      (Bundle.reduce_mono h (G.tensor.left_mono (inf_mono (subset_compl_iff_disjoint_right.2
        (clusters.disjoint (sub.2 mem) sub.1 (ne_of_mem_of_not_mem mem out)))))).trans (le s')
    have h1 := val_mono (sup_le_sup (le s) rest)
    have h2 := val_sup_add_val_inf (s.inf (J · a)) (sᶜ.inf (J · a))
    have h3 := (div_le_iff₀' (size_pos h)).2 ((apart s sub.1).trans_eq (mul_left_comm ..))
    simp only [Tensor.reduce_left, ← SupHomClass.map_sup (G.tensor.redLeft h), Tensor.val_redLeft, G.dim_eq,
      Bundle.val_reduce_sup_reduce, ← inf_union, hJ.val_full ha, card_union_of_disjoint (disjoint_compl_right (a := s)), Nat.cast_add] at h1 h2
    simp only [dependence_cons, val_red_top, card_cons, Nat.cast_succ]
    linarith [ih sub.2]

theorem cod_le_cod_add {δ : Λ} (h : 0 < δ) (Γ X B B₀ : G.Sub) : cod δ Γ (G.tensor.left X ⊔ G.tensor.right B) ≤
    cod δ Γ (G.tensor.left X ⊔ G.tensor.right B₀) + (1 - val X) * (lengthMod δ B₀ B / size δ) := by
  rw [← Bundle.relVal_reduce h, ← val_sub_top (G := G), ← G.tensor.relVal_reduce_inf_redRight h _ _ le_top]
  simp only [cod_eq h, reduce_left_sup, ← Tensor.reduce_right, TopHomClass.map_top, Bundle.reduce_top, top_inf_eq]
  have (g x b c : G.Red h) : 1 - val (g ⊔ (x ⊔ b)) ≤ 1 - val (g ⊔ (x ⊔ c)) + relVal c (x ⊔ b) := by
    linarith [relVal_mono (le_refl c) (le_sup_right (a := g) (b := x ⊔ b)), relVal_eq_val_sup_sub c (g ⊔ (x ⊔ b)),
      val_mono (show g ⊔ (x ⊔ c) ≤ c ⊔ (g ⊔ (x ⊔ b)) by order)]
  exact this ..

theorem cod_cluster_le {δ : Λ} (h : 0 < δ) {a u Δ η : ℝ} {J : T → ℝ → G.Sub} (hJ : IsJets a u J) (ha : 0 ≤ a) (η0 : 0 ≤ η)
    (clusters : Finpartition (univ : Finset T)) {Γ X B₀ : G.Sub} {B : T → G.Sub}
    (apart : ∀ s ∈ clusters.parts, contact δ (s.inf (J · a)) (sᶜ.inf (J · a)) ≤ u * (size δ * η))
    (lower : ∀ s : Finset T, ∀ γ ∈ s, u * (Δ - η) ≤ 1 - val (Γ ⊔ (G.tensor.left (s.inf (J · a)) ⊔ G.tensor.right (B γ))))
    (near : ∀ γ, Fintype.card T * a * (lengthMod δ B₀ (B γ) / size δ) ≤ η) (fermat : X.red δ ≤ (univ.inf (J · a)).red δ)
    (total : cod δ Γ (G.tensor.left X ⊔ G.tensor.right B₀) ≤ u * (#clusters.parts * (Δ + η) + η)) :
    ∀ s ∈ clusters.parts, ∀ γ ∈ s,
      cod δ Γ (G.tensor.left (s.inf (J · a)) ⊔ G.tensor.right (B γ)) ≤ u * (Δ + (4 * #clusters.parts + 1) * η) := by
  intro s hs γ hγ
  have hu := hJ.pos
  let N (s : Finset T) := G.reduce h Γ ⊔ G.reduce h (G.tensor.left (s.inf (J · a)) ⊔ G.tensor.right B₀)
  have move (s : Finset T) (γ) : cod δ Γ (G.tensor.left (s.inf (J · a)) ⊔ G.tensor.right (B γ)) ≤ 1 - val (N s) + u * η := by
    have := div_nonneg (lengthMod_nonneg δ B₀ (B γ)) (size_pos h).le
    grw [cod_le_cod_add h _ _ _ B₀, hJ.val_full ha, sub_sub_cancel, s.card_le_univ, mul_assoc u, near, cod_eq h]
  have h1 := dependence_parts_le h hJ ha clusters (N := N) (fun _ => le_sup_of_le_right (Bundle.reduce_mono h le_sup_left)) apart
  have h2 : G.reduce h Γ ⊔ G.reduce h (G.tensor.left X ⊔ G.tensor.right B₀) ≤ clusters.parts.inf N := Finset.le_inf fun s _ => by
    simp only [N, reduce_left_sup, Tensor.reduce_left]
    exact sup_le_sup_left (sup_le_sup_right (OrderHomClass.mono _
      ((Bundle.reduce_le_reduce.2 fermat).trans (Bundle.reduce_mono h (inf_mono s.subset_univ)))) _) _
  have h3 := single_le_sum (f := fun s => 1 - val (N s) - u * (Δ - 2 * η)) (fun s hs => by
    obtain ⟨γ, hγ⟩ := clusters.nonempty_of_mem_parts hs
    linarith [((lower s γ hγ).trans (le_cod h ..)).trans (move s γ)]) hs
  simp only [dependence, val_red_top, sum_sub_distrib, sum_const, nsmul_eq_mul, cod_eq h] at h1 h3 total
  linarith [val_mono h2, move s γ, mul_nonneg hu.le η0]

theorem con_short (pos : 0 < δ₀) (curve : p.OnCurve δ₀ l u R z) (line : p.OnLine δ₀ l' u' P z)
    (clusters : Finpartition (univ : Finset T)) (apart : ∀ s ∈ clusters.parts, Separated δ₀ l u (R · 1) s)
    {B₀ : G.Sub} {v : ℝ} (valuation : ∀ γ, p.HasValuation δ₀ B₀ (z γ) v) (count : Fintype.card T * v ≤ #clusters.parts)
    (fermat : ∃ᶠ r in 𝓝[>] (0 : ℝ), ∀ a > 0, ∀ b > 0, ∀ᶠ i in l,
      (univ.inf (R i r · (a + b))).red ((r * b) • δ₀) ≤ (univ.inf (R i 1 · a)).red ((r * b) • δ₀))
    {a δ ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i in l ×ˢ l', ∀ y : T → RealFiltration G.Sub, (∀ γ, (y γ).step (-a) = ⊤) →
      |con (δ • δ₀) univ (fun γ => sections (R i.1 1 γ) (y γ)) / u i.1 -
        ∑ s ∈ clusters.parts, con (δ • δ₀) s (fun γ => sections (P i.2 γ) (y γ)) / u' i.2| ≤ ε := by
  have d := depth_smul_pos pos hδ
  have := size_pos d
  have := size_pos pos
  have := p.degree_pos
  obtain ⟨n, hn⟩ : ∃ n : ℝ, Fintype.card T + 1 = n := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt hε
    (size (δ • δ₀) * #clusters.parts * (1 + n * (1 + 4 * a * n) * (4 * #clusters.parts + 1)))
  obtain ⟨κ, hκ, e, he, le, meet⟩ := p.exists_meet T ha hθ
  have η0 := he.trans_le le
  have hb : 0 < a / θ := by positivity
  have below {c : ℝ} (hc : 0 < c) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * (a / θ) ≤ c :=
    nhdsWithin_le_nhds (((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).eventually_le_const hc)
  choose t t0 near using fun γ => (valuation γ).near κ hκ (size δ₀ * e / (n * a)) (by positivity)
  obtain ⟨r, fermat, hr : 0 < r, rδ, rt⟩ := (fermat.and_eventually (eventually_mem_nhdsWithin.and
    ((below hδ).and (eventually_all.2 fun γ => below (t0 γ))))).exists
  have hδ' := mul_pos hr hb
  have d' := depth_smul_pos pos hδ'
  filter_upwards [(curve hκ ha hδ hr (add_pos ha hb) hδ' he).prod_inl l', (line hκ ha hδ he).prod_inr l,
    (fermat a ha _ hb).prod_inl l',
    ((eventually_all_finset _).2 fun s hs => apart s hs ha hδ (mul_pos (size_pos d) hθ)).prod_inl l',
    ((eventually_all_finset _).2 fun s hs => apart s hs ha hδ' (mul_pos (size_pos d') η0)).prod_inl l']
    with ⟨i, j⟩ ⟨hR, Γ, gen, gen', fR⟩ ⟨hP, H, genP, fP⟩ fermat apart apart' y hy
  dsimp only at *
  have := hR.pos
  have := hP.pos
  specialize meet hR hP fR fun γ => (fP γ).1
  have zeros := cod_cluster_le (Γ := Γ) (B₀ := B₀) (B := fun γ => p.B κ (z γ)) d' hR ha.le η0.le clusters apart'
    (fun _ _ => (meet _ le_rfl).lower_inf true) (fun γ => by
      have h1 := (mul_lengthMod_smul_le pos.le hδ'.le (rt γ) ..).trans (mul_le_mul_of_nonneg_left (near γ) hδ'.le)
      rw [← mul_assoc, mul_comm (t γ), mul_le_mul_iff_left₀ (t0 γ)] at h1
      grw [size_smul, h1, show (Fintype.card T : ℝ) ≤ n by linarith, ← le]
      exact le_of_eq (by field_simp)) fermat <| by
      have each (γ) : cod ((r * (a / θ)) • δ₀) (p.A (κ * r) (z γ)) B₀ ≤ v * (θ * κ * p.degree / a) :=
        ((le_div_iff₀' hδ').2 ((valuation γ).cod_le _ (mul_pos hκ hr) _ hδ')).trans_eq (by field_simp)
      grw [gen'.cod_le d', sum_le_sum fun γ _ => each γ, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc _ v, count, le]
      exact le_of_eq (by field_simp; ring)
  have more : θ * (κ * p.degree) ≤ (4 * #clusters.parts + 1) * (θ * (κ * p.degree)) := le_mul_of_one_le_left η0.le (by simp)
  replace le := le.trans more
  have compare (b) := sum_le_sum fun s hs => (meet _ more).dependence_le (s := s) d hn.le (Bool.forall_bool.2
    ⟨⟨univ, s.subset_univ, gen.mono hR.pos.le le, fun γ _ => (cod_anti d _ le_sup_right).trans
        ((fP γ).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right le _) hP.pos.le))⟩,
      s, subset_rfl, (genP s).mono hP.pos.le le, fun γ hγ => (cod_smul_le pos _ _ hδ' rδ).trans (zeros s hs γ hγ)⟩) hy b
  let U (γ) := G.reduce d (sections (R i 1 γ) (y γ))
  have split : dependence univ U = ∑ s ∈ clusters.parts, dependence s U + dependence clusters.parts (·.inf U) := by
    nth_rw 1 [← clusters.biUnion_parts]
    simp only [dependence, sum_biUnion clusters.disjoint, inf_biUnion, id, sum_sub_distrib (s := clusters.parts)]
    ring
  have h3 := dependence_parts_le d hR ha.le clusters (N := (·.inf U)) (fun s => Finset.le_inf fun γ mem =>
    Bundle.reduce_mono d ((G.tensor.left_mono (inf_le mem)).trans (le_sections (hy γ) _))) apart
  rw [mul_left_comm, ← div_le_iff₀' hR.pos] at h3
  have h4 : 0 ≤ dependence clusters.parts (·.inf U) / u i := div_nonneg dependence_nonneg hR.pos.le
  have h1 := compare false
  have h2 := compare true
  simp only [cond_true, cond_false, Bool.not_true, Bool.not_false, sum_sub_distrib, ← sum_div _ _ (u i), sum_const, nsmul_eq_mul,
    show ∀ x y, x * (y * (θ * (κ * p.degree))) / (κ * p.degree) = x * y * θ from fun _ _ => by field_simp] at h1 h2
  simp only [con_eq d, hR.dependence_eq ha.le _ G.tensor.left (by simp) fun γ => le_sections (hy γ) _,
    hP.dependence_eq ha.le _ G.tensor.left (by simp) fun γ => le_sections (hy γ) _, sub_zero, mul_div_assoc, ← mul_sum]
  rw [split, abs_le]
  constructor
  · linear_combination size (δ • δ₀) * (h1 + h3 + 2 * h4) + small.le
  · linear_combination size (δ • δ₀) * (h2 + h3) + small.le

end FontaineMazurTheory.Transfer
