import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.SeveralCopiesGraphs

namespace SteinbergForms.Lam.Turn
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts SteinbergForms.Rotation Filter Function
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {k R : ℕ} {T : DisjointFramings K (Fin 3)}

variable (k T) in
def Forces {κ : Type} (A : κ → σ → ((Fin 3 → Hs₂) → Cl) → (Fin 3 → Hs₂) → Cl) (B : σ → ((Fin 3 → Hs₂) → Cl) → (Fin 3 → Hs₂) → Cl) : Prop :=
  ∀ c (f : σ → Reg (Fin k → Fin 3 → Hs₂)), (∀ R, ∀ᶠ i in σ.𝒰, ∀ y ∈ region _ R, ‖(f i).1 y‖₊ ≤ size c i * ∏ l, ∏ a, ∏ j, canon (y l a j) ^ expo ((T a).w j) i) →
    (∀ γ, IsNull fun i => onFactors (fun _ => A γ i) (f i).1) → IsNull fun i => onFactors (fun _ => B i) (f i).1

namespace Forces
variable {κ : Type} [Countable κ] {A : κ → _} {B} (h : Forces k T A B) (a : ∀ γ, IsOper (A γ)) (b : IsOper B) (lin : ∀ᶠ 𝕜 in atTop, ∀ γ i, IsLinear 𝕜 (A γ i))
include h a b lin

theorem sub_le {L : Label K (Fin k → Fin 3 → Hs₂) (Fin k → Fin 3 → Γ) (Fin k → Fin 3 → LeafGroup)} (S : L.Source (.pi fun _ => T.cocycle)) {Y} (y : MeasurableSet Y) :
    S.space ⊓ ⨅ γ, S.sub (LinearMap.ker (L.only Y * L.app fun i => onFactors fun _ => A γ i)) ≤ S.sub (LinearMap.ker (L.only Y * L.app fun i => onFactors fun _ => B i)) := by
  rw [← S.sub_iInf fun _ => .ker _, ← S.sub_sections_inf]
  refine S.sub_mono ?_
  rintro s ⟨sec, zero⟩
  have metric := IsMetric.pi fun _ : Fin k => T.isMetric
  obtain ⟨c, l⟩ := Label.exists_le_of_mem sec metric (Cocycle.Keeps.pi fun _ : Fin k => T.keeps)
  have op {A : σ → _} (o : IsOper A) := IsOper.onFactors (P := fun _ : Fin k => Fin 3 → Hs₂) fun _ => o
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, Module.End.mul_apply, only_app _ (op (a _)), only_app _ (op b)] at zero ⊢
  replace l : L.Le (L.only Y s) _ := l.only y fun _ => .of_forall fun _ _ _ _ _ => le_rfl
  generalize L.only Y s = s at l zero
  refine ((Models.var (L := L.toCuts) ()).app (op b)).eq_zero (s := fun _ => s) (fun _ => (IsMetric.size c).1.mul metric.1) (fun _ => l) ?_
  filter_upwards [eventually_forall_ge_atTop.2 lin] with 𝕜 lin
  have null (ρ γ) := ((Models.var (L := L.toCuts) ()).app (op (a γ))).null_over (𝕜 := 𝕜) (ρ := ρ) (s := fun _ => s) (zero γ)
    (.of_forall fun i _ _ f => (isLinear_onFactors (lin · · γ i) le_rfl).isFn (f ()))
  refine ((shadow_obeys 𝕜 L.toCuts _ _).and (eventually_countable_forall.2 (null _))).mono ?_
  rintro x ⟨⟨-, fn, bd⟩, null⟩
  exact h c (fun i => ⟨x.f i (), (fn i ()).isReg⟩) (fun R => (bd () R).mono fun _ h => h.2) null

theorem copies_le {Y} (y : MeasurableSet Y) {π : Fin k → Equiv.Perm Site} (d : Pairwise fun a b => Disjoint (T.source.copy (π a)).sites (T.source.copy (π b)).sites) :
    (⨅ l, perm (π l) T.source.space) ⊓ ⨅ γ, ⨆ l, perm (π l) (T.source.sub (LinearMap.ker (T.label.only Y * T.label.app (A γ)))) ≤
      ⨆ l, perm (π l) (T.source.sub (LinearMap.ker (T.label.only Y * T.label.app B))) := by
  have ker {A} (o : IsOper A) := (Label.Source.sub_ker_pi (fun l => T.source.copy (π l)) d (fun _ => y) fun _ => o).trans
    (congrArg _ (iSup_congr fun l => T.source.sub_ker_copy (π l) Y o))
  have top := (Label.Source.space_pi _ d).trans (iInf_congr fun l => T.source.space_copy (π l))
  exact le_trans (le_inf (inf_le_of_left_le top.ge) (le_iInf fun γ => (inf_le_inf top.ge (iInf_le _ γ)).trans (ker (a γ)).ge))
    ((h.sub_le a b lin (Label.Source.pi _ d) (.univ_pi fun _ => y)).trans ((ker b).trans_le inf_le_right))

theorem excess_pow_le₃ {ι : Type} [Fintype ι] {Y} (y : MeasurableSet Y) {Q : ι → K.Sub Unit} {X} (x : X ≤ T.source.space)
    (le : ∀ γ, ∃ u, Q u ≤ T.source.sub (LinearMap.ker (T.label.only Y * T.label.app (A γ)))) :
    exc X (T.source.sub (LinearMap.ker (T.label.only Y * T.label.app B))) ^ k ≤ ∑ u, exc X (Q u) ^ k := by
  choose sites _ count own using fun X : K.Sub Unit => On.exists_countable (on_univ X)
  obtain ⟨π, d, -⟩ := exists_copies (Fin k) Set.countable_empty (T.source.countable.union ((count X).union (Set.countable_iUnion fun u => count (Q u))))
    Set.countable_empty (by simp)
  replace d := d.pairwise
  have pow {Z} (o : On (T.source.sites ∪ (sites X ∪ ⋃ u, sites (Q u))) Z) : exc (⨅ l, perm (π l) X) (⨆ l, perm (π l) Z) = exc X Z ^ k := by
    rw [exc_iInf_iSup_eq_prod d (fun l => on_image_perm.2 (On.mono (own X) (Set.subset_union_left.trans Set.subset_union_right))) fun l => on_image_perm.2 o]; simp
  rw [← pow (On.mono (T.source.on_sub_ker (T.source.on_only_app _ b)) Set.subset_union_left)]
  refine (exc_le_of_inf_le₂ (N := ⨅ l, perm (π l) T.source.space) (iInf_mono fun l => by simpa using x) ?_).trans
    ((exc_finsetInf_le_sum₄ _ Finset.univ fun u => ⨆ l, perm (π l) (Q u)).trans_eq (Finset.sum_congr rfl fun u _ =>
      pow (On.mono (own _) fun _ k => .inr (.inr (Set.mem_iUnion_of_mem u k)))))
  refine (inf_le_inf_left _ (le_iInf fun γ => ?_)).trans (h.copies_le a b lin y
    (d.mono fun _ _ => .mono (Set.image_mono Set.subset_union_left) (Set.image_mono Set.subset_union_left)))
  obtain ⟨u, le⟩ := le γ
  exact (Finset.inf_le (Finset.mem_univ u)).trans (iSup_mono fun l => by simpa using le)

end Forces

theorem ker_le_node {x γ t a Y ψ} (y : MeasurableSet Y) (h : ∀ p ∈ Y, ((edge x a).addr (turned γ a) p, t a) ∈ ψ) :
    (edge x a).ker T.label.toCuts ψ ≤ LinearMap.ker (T.label.only Y * T.label.app (node x γ t)) := fun s k => by
  have o := isOper_along (σ := σ) x γ t
  have keep {s a} (b) (l : a < b) (k : s ∈ T.label.boxIdeal ((edge x a).dist (turned γ a)) (t a)) :
      T.label.app (along x γ t b) s ∈ T.label.boxIdeal ((edge x a).dist (turned γ a)) (t a) := (isBox_edge x γ b).app_mem k (Edge.dist_le_one _ _)
    (fun _ _ => (edge x b).dist_slot (edge x a) (by simp [edge, show a ≠ 2 by omega]) (fun e => (l.ne e).elim) _) (t b) 0
  have kill {s} (a) (k : s ∈ T.label.boxIdeal ((edge x a).dist (turned γ a)) (t a)) : T.label.app (along x γ t a) s = 0 := (isBox_edge x γ a).app_eq_zero k 0
  replace k := Edge.mem_ker.1 k _ _ Y y h
  rw [LinearMap.mem_ker, Module.End.mul_apply, only_app _ (isOper_node x γ t)]; unfold node
  rw [Jets.app_comp (o 0) ((o 1).comp (o 2)), Jets.app_comp (o 1) (o 2), Module.End.mul_apply, Module.End.mul_apply]
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  · rw [kill 0 (keep 1 (by decide) (keep 2 (by decide) k))]
  · rw [kill 1 (keep 2 (by decide) k), map_zero]
  · rw [kill 2 k, map_zero, map_zero]

theorem exists_translate (p : 1 ≤ R) : ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : DisjointFramings K (Fin 3))
    {ι : Type} [Fintype ι] {k n n' : ℕ} (J : ℕ) {g z j D X} {ψ : Fin 3 → Cell 𝔾} (χ : ι → Fin 3 → Cell 𝔾) {w η : Width} (ξ : Fin m → Fin n) (ζ : Fin m → Fin n'),
    z ∈ region Hs₂ R → 0 < k → (∀ a, ψ a ≠ 0) → X ≤ T.source.space → (ψ 0).peak j + (ψ 2).peak j ≤ D →
    (∀ j, (m + 1) * ((T 1).w j + (T 2).w j) ≤ w j ∧ ∑ a, (ψ a).peak j ≤ w j ∧ θ ^ J * (C * (k * w j)) < η j) →
    (∀ h : LocalSL, ∃ γ : Γ, (∀ j, ((Γ.toSL γ)⁻¹ * h) j ∈ Rotation.level (2 * R + 1 + J + 1)) ∧ ∃ u, ∀ p : Fin 3 → LeafGroup, (∀ a, p a ∈ leavesOf g (ψ a).supp) →
      ∀ a, ((edge (g, z) a).addr (turned γ a) p, if a = 0 then (ψ a).peak else (ψ a).peak + η) ∈ χ u a) →
    exc X (chartKer T g z ψ (tilt z j D ξ ζ)) ^ k ≤ ∑ u, exc X (⨆ a, T.ofEdge (edge (g, z) a) (χ u a)) ^ k := by
  obtain ⟨C, c, θ, o, h⟩ := exists_graphs p
  refine ⟨C, c, θ, o, fun {σ K _ _ _} T ι _ k n n' J g z j D X ψ χ w η ξ ζ v pk ne x le big dense => ?_⟩
  have y := MeasurableSet.univ_pi fun a => measurable_leavesOf g (ψ a)
  have cut := IsOper.onFactors (P := fun _ => Hs₂) fun a => isOper_cutOff (σ := σ) z (ψ a).peak
  let t (a) := if a = 0 then (ψ a).peak else (ψ a).peak + η
  rw [chartKer, jetsAll, mul_assoc, ← Jets.app_comp cut (isOper_tilt ..)]
  let Δ := {γ // ∃ u, ∀ p : Fin 3 → LeafGroup, (∀ a, p a ∈ leavesOf g (ψ a).supp) → ∀ a, ((edge (g, z) a).addr (turned γ a) p, t a) ∈ χ u a}
  have forces : Forces k T (fun γ : Δ => node (g, z) γ.1 t) fun i f => onFactors (fun a => cutOff z (ψ a).peak i) (tilt z j D ξ ζ i f) := fun c f bd null =>
    h J (g := g) ξ ζ f v pk (fun a => Cell.peak_pos.2 (ne a)) (fun a => (T a).pos) le big bd fun s => (dense s).imp fun γ => .imp_right fun k => null ⟨γ, k⟩
  exact forces.excess_pow_le₃ (fun γ => isOper_node (g, z) γ.1 t) (cut.comp (isOper_tilt z j D ξ ζ)) ((Coef.eventually_has z).mono fun _ h γ => isLinear_node h γ.1 t) y x
    fun γ => γ.2.imp fun u k => iSup_le fun a => T.source.sub_mono (ker_le_node y fun p h => k p (Set.mem_univ_pi.1 h) a)

end SteinbergForms.Lam.Turn
