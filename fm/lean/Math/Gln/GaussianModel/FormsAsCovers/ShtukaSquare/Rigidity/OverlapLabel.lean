import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Rigidity.OperatorSize
import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace FormsAsCovers.Blur.Rigid
open GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal

variable {R X K E 𝔾 I : Type} [Ring R] [OpField K] [VField E] {q : ℕ} {s : ℝ} {p : 𝒪 E}

theorem exists_sum_eq {D : 𝒪 E} (h : 1 ≤ q * rks s (D : E)) (deep : s ≤ v (p : E)) : ∃ a b : Fin q → 𝒪 E, ∑ i, a i * D * b i = p := by
  obtain ⟨w, S⟩ := exists_splits s (D : E)
  obtain ⟨u, c, -, r, e⟩ := 𝒪.exists_conj_const (e := .mk _ S.left) (𝒪.ext S.idem_left)
  obtain ⟨a, b, sum⟩ := exists_compression (x := c) (n := q) (by rwa [r, 𝒪.coe_mk, S.rank_left])
  have (b : 𝒪 E) : ∃ t, D * t = .mk _ S.left * b * p :=
    ⟨.mk (w * (b * p)) (le_v_mul_of_le (r := 0) S.inv (deep.trans (v_le_mul_left b.v_nonneg _)) (by simp)), 𝒪.ext (show (D : E) * (w * (b * p)) = D * w * b * p by simp [mul_assoc])⟩
  choose t eq using this
  refine ⟨fun i => 𝒪.ofConst E (a i) * ↑u⁻¹, fun i => t (u * 𝒪.ofConst E (b i)), ?_⟩
  simp only [mul_assoc _ D, eq, ← mul_assoc (𝒪.mk _ _), e]
  simpa [mul_assoc, Finset.sum_mul] using congrArg (𝒪.ofConst E · * p) sum

variable (R X) in
structure Glue where
  hom : (X → R) →+* R
  const (a : R) : hom (fun _ => a) = a

namespace Glue
instance : CoeFun (Glue R X) fun _ => (X → R) → R := ⟨(·.hom)⟩
attribute [simp] const
variable (Φ Ψ : Glue R X) (r : Size R)

theorem sub (f g : X → R) : Φ (fun h => f h - g h) = Φ f - Φ g := map_sub Φ.hom f g
theorem add (f g : X → R) : Φ (fun h => f h + g h) = Φ f + Φ g := map_add Φ.hom f g
theorem mul (f g : X → R) : Φ (fun h => f h * g h) = Φ f * Φ g := map_mul Φ.hom f g

def prod : Glue R (X × X) :=
  ⟨.mk' ⟨⟨fun f => Φ fun h => Ψ fun k => f (h, k), by simp⟩, by simp [mul]⟩ (by simp [add]), fun a => by change Φ (fun _ => Ψ fun _ => a) = a; simp⟩

theorem prod_apply (f) : Φ.prod Ψ f = Φ fun h => Ψ fun k => f (h, k) := rfl

def part (A : Set X) : R := Φ (A.indicator 1)

theorem part_mul (A B : Set X) : Φ.part A * Φ.part B = Φ.part (A ∩ B) := by simp only [part, Set.inter_indicator_one, map_mul]

theorem part_mono {A B : Set X} (l : A ⊆ B) : r (Φ.part A) ≤ r (Φ.part B) := by
  simpa [part_mul, Set.inter_eq_left.2 l] using r.mul_le_right (Φ.part A) (Φ.part B)

theorem part_union (A B : Set X) : r (Φ.part (A ∪ B)) ≤ r (Φ.part A) + r (Φ.part B) := by
  rw [← Set.union_sdiff_self, part, Set.indicator_union_of_disjoint Set.disjoint_sdiff_right, add]
  exact (r.add_le ..).trans (add_le_add le_rfl (Φ.part_mono r Set.sdiff_subset))

theorem le_mul (o : 𝒪 E →+* R) {D : X → 𝒪 E} {A : Set X} (big : ∀ h ∈ A, 1 ≤ q * rks s (D h : E)) (deep : s ≤ v (p : E)) :
    r (Φ.part A * o p) ≤ q * r (Φ fun h => o (D h)) := by
  have (h : X) : ∃ a b : Fin q → R, A.indicator 1 h * o p = ∑ i, a i * o (D h) * b i := by
    by_cases m : h ∈ A
    · obtain ⟨a, b, e⟩ := exists_sum_eq (big h m) deep
      exact ⟨o ∘ a, o ∘ b, by simp [m, ← e]⟩
    · exact ⟨0, 0, by simp [m]⟩
  choose a b e using this
  have : Φ.part A * Φ (fun _ => o p) = ∑ i, Φ (a · i) * Φ (fun h => o (D h)) * Φ (b · i) := by
    simp only [part, ← map_mul, ← map_sum]; congr 1; ext h; simp [e]
  rw [const] at this
  grw [this, r.sum_le, Finset.sum_le_sum fun i _ => r.mid_le ..]; simp

theorem le_part_add (z : K →+* R) (d : X → K) (c : K) {A : Set X} (small : ∀ h ∉ A, ‖d h‖ ≤ ‖c‖) : r (Φ fun h => z (d h)) ≤ r (Φ.part A) + r (z c) := by
  have (h : X) : ∃ a b, z (d h) = A.indicator 1 h * z (d h) + a * z c * b := by
    by_cases m : h ∈ A
    · exact ⟨0, 0, by simp [m]⟩
    · obtain ⟨a, b, e⟩ := exists_factor (small h m)
      exact ⟨z a, z b, by simp [m, ← e]⟩
  choose a b e using this
  rw [funext e]; simp only [add, mul, const]
  grw [r.add_le, r.mid_le _ (z c), r.mul_le_left]; rfl

end Glue

theorem norm_point (y : K →ᵣ 𝒪 E) (a : K) : ‖(y a : E)‖ = ‖a‖ :=
  tendsto_nhds_unique (tendsto_rks_atTop _) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ l => (y.rks_field a l).symm))

theorem continuous_point (y : K →ᵣ 𝒪 E) : Continuous fun a => (y a : E) :=
  (Isometry.of_dist_eq fun a b => by simp [dist_eq_norm, ← norm_point y]).continuous

variable [Group 𝔾] [TopologicalSpace 𝔾] [IsTopologicalGroup 𝔾] [MulSemiringAction 𝔾 K] {β : Set 𝔾}

theorem exists_label (cont : ∀ a : K, Continuous fun g : 𝔾 => g • a) (cpt : IsCompact β) (y x : K →ᵣ 𝒪 E) (o : 𝒪 E →+* R) (z : K →+* R)
    {l : Filter I} [l.NeBot] (Φ : I → Glue R (β × β)) (ℓ : Size R) (r : I → Size R) (pos : ℓ 1 ≠ 0) (idem : ∀ i e, e * e = e → ℓ e ≤ r i e)
    (thin : ∀ a, Tendsto (fun i => r i (Φ i fun h => o (y (h.1.1⁻¹ • a) - x (h.2.1⁻¹ • a)))) l (𝓝 0)) :
    ∃ g : 𝔾, (∃ h ∈ β, h * g ∈ β) ∧ (∀ a, rks 0 ((y a : E) - x (g • a)) = 0) ∧
      ∀ a c : K, c ≠ 0 → ∀ ε > 0, ∀ᶠ i in l, ℓ (Φ i fun h => z (h.1.1 • a - h.2.1 • g • a)) ≤ ε + ℓ (z c) := by
  have := isCompact_iff_compactSpace.1 cpt
  let 𝓕 : Filter (β × β) := .comk (fun A => Tendsto (fun i => ℓ ((Φ i).part A)) l (𝓝 0)) (by simp [Glue.part, tendsto_const_nhds])
    (fun A t B s => tendsto_nhds_bot_mono' t fun i => (Φ i).part_mono ℓ s)
    fun A t B u => tendsto_nhds_bot_mono' (by simpa using t.add u) fun i => (Φ i).part_union ℓ A B
  have : 𝓕.NeBot := ⟨fun e => pos (by simpa [𝓕, Glue.part] using empty_mem_iff_bot.2 e)⟩
  have key {h} (c : ClusterPt h 𝓕) (a) : rks 0 ((y a : E) - x ((h.2.1⁻¹ * h.1.1) • a)) = 0 := by
    refine (rks_nonneg ..).eq_or_lt.elim Eq.symm fun p => ?_
    obtain ⟨q, big⟩ := exists_lt_nsmul p 1
    let D (k : β × β) := y (k.1.1⁻¹ • h.1.1 • a) - x (k.2.1⁻¹ • h.1.1 • a)
    have d : Continuous fun k => (D k : E) :=
      ((continuous_point y).comp ((cont _).comp (by fun_prop))).sub ((continuous_point x).comp ((cont _).comp (by fun_prop)))
    let A := {k | 1 < q * rks 0 (D k : E)}
    have near : A ∈ 𝓝 h := (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa [D, mul_smul] using big)
    have null : Aᶜ ∈ 𝓕 := by
      rw [mem_comk, compl_compl]
      refine tendsto_nhds_bot_mono' (f := fun i => q * r i (Φ i fun k => o (D k)))
        (by simpa [D] using ENNReal.Tendsto.const_mul (a := q) (thin (h.1.1 • a)) (by simp)) fun i => (idem i _ (by simp [Glue.part_mul])).trans ?_
      simpa using (Φ i).le_mul (r i) o (p := 1) (A := A) (s := 0) (D := D) (q := q) (fun _ m => le_of_lt m) (by simp)
    simpa using clusterPt_iff_nonempty.1 c near null
  obtain ⟨h, c⟩ := exists_clusterPt_of_compactSpace 𝓕
  refine ⟨_, ⟨h.2, h.2.2, by simp⟩, key c, fun a b ne ε p => ?_⟩
  set g := h.2.1⁻¹ * h.1.1
  have : {k : β × β | ‖k.1.1 • a - k.2.1 • g • a‖ < ‖b‖} ∈ 𝓕 := by
    refine isCompact_univ.adherence_nhdset (by simp)
      (isOpen_lt (((cont _).comp (by fun_prop)).sub ((cont _).comp (by fun_prop))).norm continuous_const) fun k _ d => ?_
    have := rks_sub_le 0 ((y a : E) - x (g • a)) ((y a : E) - x ((k.2.1⁻¹ * k.1.1) • a))
    rw [key c, key d, sub_sub_sub_cancel_left, ← 𝒪.coe_sub, ← map_sub, x.rks_field _ le_rfl, add_zero, norm_le_zero_iff, sub_eq_zero] at this
    simp [← this, mul_smul, ne]
  filter_upwards [(mem_comk.1 this).eventually_le_const p] with i le
  exact ((Φ i).le_part_add ℓ z _ b fun k m => le_of_lt (not_not.1 m)).trans (add_le_add le le_rfl)

end FormsAsCovers.Blur.Rigid
