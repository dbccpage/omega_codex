import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.DualGenerators
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.JetBounds
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Main

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P]
  [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [X : IsLamination P Γ H] {L : Label K P Γ H} {j : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0} {S : Set Site} {s : L.Fun} {a : Bop K}

theorem Cuts.avoids {L : Cuts K P H} (o : a.On Sᶜ) (l : L.allSites ⊆ S := by exact le_rfl) : L.Avoids a := ⟨_, o, disjoint_compl_left.mono_right l⟩

namespace Label

theorem exists_sites (m : s ∈ L.sections j) : ∃ S : Set Site, S.Countable ∧ ∀ z, (s z).On S := by
  obtain ⟨F, k⟩ := L.exists_controls j
  obtain ⟨U, u, o⟩ := Bop.exists_on_family fun z : F => s z
  refine ⟨_, L.countable_allSites.union u, fun z => ⟨_, le_rfl, L.countable_allSites.union u, fun g f => ?_⟩⟩
  obtain ⟨t, n, e⟩ := exists_shuffle m fun x m => f x (.inl m)
  obtain rfl : t = s := k.ext n m fun z m => (e z).trans ((o ⟨z, m⟩).fixed fun x m => f x (.inr m))
  simpa using congr((Bop.val $(e z)).graph).symm

theorem exists_shuffle_lat {g : Equiv.Perm Site} (m : s ∈ L.lat j ρ) (f : ∀ x ∈ L.allSites, g x = x) : ∃ s' ∈ L.lat j ρ, ∀ z, s' z = g • s z := by
  obtain ⟨m, t, l, -, 𝕜, b⟩ := m
  obtain ⟨s', n, e⟩ := exists_shuffle m f
  refine ⟨s', ⟨n, t, l, (mem_sections.1 n).1, 𝕜, fun R Z τ m l => ?_⟩, e⟩
  have := Spanned.perm_of_fixed (b R Z τ m l) fun x m => f x (.inr m)
  simp only [smul_mul', (L.cut_on_allSites Z).fixed f, ← e] at this
  exact this

theorem mem_T_iff_dilate : s ∈ L.T j ρ ↔ ∃ t, op (dilate K t) • s ∈ L.lat j ρ := by
  have := X.transversal.borel
  rw [neg_surjective.exists]
  simp only [dilate_neg_mem_lat, mem_lat_bulk, exists_and_left]
  exact and_congr_right' (Cuts.mem_span_le.trans ⟨fun ⟨t, h⟩ => ⟨_, t, lt_add_one t, h⟩, fun ⟨_, t, _, h⟩ => ⟨t, h⟩⟩)

theorem dilate_neg_smul {M : Type*} [MulAction (Bop K)ᵐᵒᵖ M] (t) (s : M) : op (dilate K (-t)) • op (dilate K t) • s = s := by
  rw [smul_smul, ← op_mul, ← dilate_add]; simp

variable (L) in
theorem span_lat (j) (ρ : σ → H → P → ℝ≥0) : .span (Bop K)ᵐᵒᵖ (L.lat j ρ : Set L.Fun) = L.T j ρ :=
  le_antisymm (Submodule.span_le.2 fun s m => mem_T_iff_dilate.2 ⟨0, by simpa⟩) fun s m =>
    let ⟨t, m⟩ := mem_T_iff_dilate.1 m; dilate_neg_smul (K := K) t s ▸ Submodule.smul_mem _ _ (Submodule.subset_span m)

theorem mem_T_of_lat (m : s ∈ L.lat j ρ) : s ∈ L.T j ρ := (L.span_lat j ρ).le (Submodule.subset_span m)

theorem nonempty_gens (f : IsNefApproximable j ρ) : Nonempty (L.Gens j ρ) := by
  obtain ⟨F, C⟩ := L.exists_controls j
  have full := C.full_map (L.full_sections j)
  set U := (L.sections j).map (L.jetsAt F)
  obtain ⟨G, mem, jets⟩ : ∃ G : (F → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] L.Fun, (∀ c, G c ∈ L.sections j) ∧ ∀ c ∈ U, ∀ z : F, G c z = c z := by
    obtain ⟨p, -, -, r, fix⟩ := exists_proj_matrix (X := colSpan U) Set.countable_empty (by sites)
    choose v m e using fun k => full.mem (le_colSpan_iff.1 (r k))
    refine ⟨combine K v, fun c => sum_mem fun k _ => Submodule.smul_mem _ _ (m k), fun c m z => .trans ?_ (congrFun (fix c (le_colSpan m)) z)⟩
    simp [← e]
  have inv {s} (m : s ∈ L.sections j) : G (L.jetsAt F s) = s := C.ext (mem _) m fun z n => jets _ ⟨s, m, rfl⟩ ⟨z, n⟩
  obtain ⟨r, R⟩ := (eventually_all.2 fun z : F => L.exists_norm_jet_le (j := j) ((IsNearWeight.bulk 1).mul f.near) z).exists
  obtain ⟨B, S⟩ := exists_schwarz f C
  let α := {φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K // ∀ s ∈ L.lat j ρ, ‖φ s‖ ≤ 1}
  have polar {c} {t v : ℝ} (h : ∀ φ : α, ‖φ.1 (G c)‖ ≤ (ℓ : ℝ) ^ t) (l : t < v) := mem_lat_of_forms f (mem c) (fun φ k => h ⟨φ, k⟩) l
  obtain ⟨u, b, m, h⟩ := exists_dual full (fun φ : α => φ.1 ∘ₗ G) (r := -r) (B := B)
    (fun c m h z => by rw [neg_neg, ← jets c m]; exact R z _ (polar (by simpa using h) one_pos)) fun c m t h l φ => by
      obtain ⟨n, k⟩ := pow_unbounded_of_one_lt t one_lt_ell_real
      have := dilate_mem_lat (t := B) |>.2 (polar (t := n) (fun φ => (h φ).trans (by simpa using k.le)) (lt_add_one _))
      rw [bulk_bulk] at this
      refine φ.2 _ (dilate_mem_lat.1 (S _ _ this fun z n => ?_))
      grw [Jets.smul_apply, unop_op, norm_mul_dilate, jets c m ⟨z, n⟩, l, ← Real.rpow_add ell_pos_real]; simp
  choose T c o using fun k => exists_sites (mem (u k))
  obtain ⟨T', c', o'⟩ := Bop.exists_on_family fun p : F × F => b p.1 p.2
  have val (s k) : ∑ m : F, b m k * s m.1 = colMap b (L.jetsAt F s) k := (colMap_apply ..).symm
  replace h {s} (m : s ∈ L.lat j ρ) := h (L.jetsAt F s) ⟨s, m.1, rfl⟩ fun φ => φ.2 _ (by rwa [inv m.1])
  refine ⟨⟨L.allSites ∪ ((⋃ k, T k) ∪ T'), L.countable_allSites.union ((Set.countable_iUnion c).union c'), Set.subset_union_left, F, fun k => G (u k), (↑),
    fun k m => b m k, fun k z => (o k z).mono fun _ m => .inr (.inl (Set.mem_iUnion_of_mem k m)), fun k m => (o' (m, k)).mono fun _ m => .inr (.inr m),
    fun k c l => ?_, fun m k => ?_, fun {s} m => ?_⟩⟩
  · obtain ⟨x, l, n⟩ := exists_between l
    obtain ⟨t, rfl⟩ := Bop.exists_rpow ((norm_nonneg _).trans_lt l)
    have p : 0 < t := by simpa using (Real.rpow_lt_rpow_left_iff (z := 0) one_lt_ell_real).1 (n.trans_eq (by simp))
    simpa [bulk_bulk] using smul_mem_lat (polar (by simpa using (m k).2) p) l.le
  · let φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ∑ z : F, b z k • L.jetAt z.1
    have e (s) : φ s = colMap b (L.jetsAt F s) k := by rw [← val]; simp [φ]
    rw [val, ← e, ← Real.rpow_zero ℓ]
    exact norm_form_lt (j := j) (ρ := ρ) (fun _ m => by rw [e]; exact (h m).1 k) (by simpa using m)
  · simp only [val, ← map_smul, ← map_sum]; exact (congrArg G (h m).2).trans (inv m.1)

variable (L) in
theorem exists_gens (f : IsNefApproximable j ρ) (c : S.Countable) (d : Disjoint L.allSites S) : ∃ G : L.Gens j ρ, Disjoint G.sites S := by
  obtain ⟨G⟩ := L.nonempty_gens f
  obtain ⟨g, f, d⟩ := exists_perm_disjoint L.countable_allSites G.countable c d.symm
  refine ⟨⟨g '' G.sites, G.countable.image g, fun x m => ⟨x, G.subset m, f x m⟩, G.Idx, fun k => (G.sec k).shuffle fun x m => f x (.inr m), G.pt,
    fun k m => g • G.inv k m, fun k z => (G.on_sec k z).perm g, fun k m => (G.on_inv k m).perm g, fun k c l => ?_, fun {s} m k => ?_, fun {s} m => ?_⟩, d.symm⟩
  · obtain ⟨s, m, e⟩ := exists_shuffle_lat (G.smul_mem k (c := g⁻¹ • c) (by simpa)) f
    convert m; ext1; simp [e]
  all_goals obtain ⟨s', n, e⟩ := exists_shuffle_lat (g := g⁻¹) m fun x m => g.symm_apply_eq.2 (f x m).symm
  · rw [← Bop.norm_perm g⁻¹]; simpa [e, Finset.smul_sum] using G.norm_lt n k
  · ext1 z; simpa [e, Finset.smul_sum] using congr(g • $(G.generates n) z)

namespace Gens
variable (G : L.Gens j ρ)

theorem openLat_eq : openLat K G.sec = L.lat j ρ := Submodule.ext fun _ => mem_openLat.trans
  ⟨fun ⟨_, l, e⟩ => e ▸ sum_mem fun k _ => G.smul_mem k (l k), fun m => ⟨_, G.norm_lt m, G.generates m⟩⟩

theorem dilate_mem (k) {t : ℝ} (l : t < 0) : op (dilate K t) • G.sec k ∈ L.lat j ρ :=
  G.smul_mem k ((norm_dilate t).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg one_lt_ell_real l))

theorem sec_mem (k) : G.sec k ∈ L.T j ρ := mem_T_iff_dilate.2 ⟨_, G.dilate_mem k neg_one_lt_zero⟩

theorem sum_eq (m : s ∈ L.T j ρ) : ∑ k, op (∑ m, G.inv k m * s (G.pt m)) • G.sec k = s := by
  obtain ⟨t, m⟩ := mem_T_iff_dilate.1 m
  have := congr(op (dilate K (-t)) • $(G.generates m))
  simpa only [Finset.smul_sum, Jets.smul_apply, unop_op, ← mul_assoc, ← Finset.sum_mul, op_mul _ (dilate K t), mul_smul, dilate_neg_smul] using this

end Gens

variable (L)

theorem exists_openLat (f : IsNefApproximable j ρ) (c : S.Countable) (d : Disjoint L.allSites S) :
    ∃ (n : ℕ) (t : Fin n → L.Fun), (∀ k, IsOff S (t k)) ∧ openLat K t = L.lat j ρ :=
  let ⟨G, d⟩ := L.exists_gens f c d
  ⟨_, G.sec ∘ (Fintype.equivFin _).symm, fun _ _ => (G.on_sec ..).mono d.subset_compl_right, by rw [← G.openLat_eq, openLat, EquivLike.range_comp]; rfl⟩

theorem isLat_lat (f : IsNefApproximable j ρ) : IsLat (L.lat j ρ) := let ⟨G⟩ := L.nonempty_gens f; G.openLat_eq ▸ isLat_openLat _

theorem map_family {α : Type} [Fintype α] (t : α → L.Fun) : (openLat K t).map L.family = openLat K fun k => ⇑(t k) := by
  have e (c : α → Bop K) : L.family (∑ k, op (c k) • t k) = ∑ k, op (c k) • ⇑(t k) := map_sum ..
  ext; simp only [Submodule.mem_map, mem_openLat, ← e, exists_exists_and_eq_and]

theorem offLat_lat (f : IsNefApproximable j ρ) (c : S.Countable) (d : Disjoint L.allSites S) : OffLat S ((L.lat j ρ).map L.family) :=
  let ⟨n, t, o, e⟩ := L.exists_openLat f c d; ⟨n, _, o, by rw [← e, map_family]⟩

theorem actsOff (c : S.Countable) (l : L.allSites ⊆ S) : ActsOff K L.Fun S :=
  .of_forms c L.jetAt (fun _ h => Jets.Fun.ext h) fun z _ o s => (Cuts.avoids o l).off.left_apply s z

theorem stableOff_lat (l : L.allSites ⊆ S) : StableOff S (L.lat j ρ) := fun a o n s m => by
  change L.left a s ∈ _; simpa using left_mem_lat (t := 0) (Cuts.avoids o l) (by simpa) m

end Label
end SteinbergRankThree.Lam
