import Gln.GaussianModel.Varieties.Product.RowsAndColumns
import Gln.GaussianModel.Varieties.Product.OmegaIntersection

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Function CategoryTheory Family TensorProduct Marked
open Omega (rows)
open Fintype (card)

variable {F R σ κ κ' : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype σ] [LinearOrder σ] [Fintype κ] [Fintype κ'] {X : Variety Qbar} {S : Blocks}
  [e : Embedded X S] {γ : Germs F R} {o : Order ℕ} {x : ℕ → X.System σ} {A B C : Family X R ℕ}

variable (o x A B) in
def Close : Prop := Near o x A B ∧ (A.RegularFrom o 0 x ↔ B.RegularFrom o 0 x)

theorem Close.symm (h : Close o x A B) : Close o x B A := ⟨h.1.symm, h.2.symm⟩

theorem Close.trans (h : Close o x A B) (k : Close o x B C) : Close o x A C := ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem Close.of (u : ∀ i, A i ⟶ B i) (a : SmallFrom o 0 x ⟨fun i => Rep.ker (u i)⟩) (b : SmallFrom o 0 x ⟨fun i => Rep.coker (u i)⟩) : Close o x A B := by
  refine ⟨.of u (eventually_atTop.2 ⟨0, a⟩) (eventually_atTop.2 ⟨0, b⟩), ?_, ?_⟩ <;> refine fun h j l => o.le (o.add (o.add (a.regular j l) (b.regular j l)) (h j l)) fun i => ?_ <;>
    have := (seq_image (u i)).defect (x i).form (j • (x i).deg) <;> have k := (seq_coker (u i)).defect (x i).form (j • (x i).deg) <;> dsimp only <;> linarith [this.2.1, this.2.2, k.1, k.2.1]

theorem le_defect_pow (M : X.Rep R) [Spaced M] (z : σ → X.Form) (g) : card κ * defect M z g ≤ defect (Rep.pi fun _ : κ => M) z g := by
  let j : (κ → Finset σ → M) →ₗ[R] Finset σ → Rep.pi fun _ : κ => M := ⟨⟨swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have := Omega.homology_map (d := (diff M z).compLeft κ) (d' := diff (Rep.pi fun _ : κ => M) z) (j := j) swap_bijective.1
    (fun v => funext₂ fun T k => congrFun (Jets.kos_comp (f := (Rep.piProj (fun _ : κ => M) k).lin) (y := fun j => Class.op M (z j).val) (fun _ _ => rfl) (j v)) T) (.pi .univ fun _ => chains M z g)
  rw [show Submodule.map j _ = chains (Rep.pi fun _ : κ => M) z g from le_antisymm (by rintro _ ⟨v, m, rfl⟩ T t; exact Mod.mem_pi.2 (m · t T t))
    (by exact fun v m => ⟨swap v, fun k _ T t => Mod.mem_pi.1 (m T t) k, rfl⟩)] at this
  rw [(defect_eq ..).2, (defect_eq ..).2]
  refine this.ge.trans' ?_
  rw [Omega.homology, map_pi,
    GaussianVarieties.rdim_pi_univ_eq_sum, GaussianVarieties.rdim_pi_univ_eq_sum]
  simp [mul_sub, mul_left_comm]

theorem twist_twist (M : X.Rep R) {a b c} (h : b + a = c) : (M.twist a).twist b = M.twist c := by
  subst h; unfold Variety.Rep.twist Mod.twist; congr! 3 <;> simp [add_assoc]

theorem realises_comp {M : X.Rep R} {V ι} (r : Realises (κ := κ) M V ι) (ε : κ' ≃ κ) {V' : Submodule R _} (h : ∀ v, v ∈ V ↔ v ∘ ε ∈ V') : ∃ ι, Realises M V' ι :=
  ⟨.funLeft R _ ε ∘ₗ ι, ε.surjective.injective_comp_right.comp r.inj, fun _ _ _ => r.smul .., fun g => by
    rw [Submodule.map_comp, r.level]
    exact le_antisymm (by rintro _ ⟨v, m, rfl⟩; exact ⟨fun _ t => m.1 _ t, (h v).1 m.2⟩) fun v m =>
      ⟨v ∘ ε.symm, ⟨fun _ t => m.1 _ t, (h _).2 (by simpa [comp_def] using m.2)⟩, funext (by simp)⟩⟩

theorem close_of_errors {κ κ' : ℕ → Jets.Idx} {V : ∀ i, Submodule R (κ i → _)} {V' : ∀ i, Submodule R (κ' i → _)} (r : ∀ i, ∃ ι, Realises (A i) (V i) ι)
    (r' : ∀ i, ∃ ι, Realises (B i) (V' i) ι) (φ : ∀ i, (κ i → R ⊗[Qbar] S.Ring) →ₗ[R] κ' i → R ⊗[Qbar] S.Ring) (ψ : ∀ i, (κ' i → R ⊗[Qbar] S.Ring) →ₗ[R] κ i → R ⊗[Qbar] S.Ring)
    (mul : ∀ i f v k, φ i (v · * 1 ⊗ₜ f) k = φ i v k * 1 ⊗ₜ f) (deg : ∀ i g, ∀ v ∈ rows S R _ g, φ i v ∈ rows S R _ g)
    (deg' : ∀ i g, ∀ v ∈ rows S R _ g, ψ i v ∈ rows S R _ g) (d : ℕ → S.ι → ℤ)
    (h : ∀ j : ℕ, letI g (i k) := d i k + j * γ.un S i k
      (o fun i => exc (rows S R _ (g i) ⊓ V i) ((V' i).comap (φ i)) + rdim R ↥(rows S R _ (g i) ⊓ V i ⊓ (φ i).ker)) ∧
        o fun i => exc (rows S R _ (g i) ⊓ V' i) ((V i).comap (ψ i)) + rdim R ↥(rows S R _ (g i) ⊓ V' i ⊓ (ψ i).ker)) :
    Close (R := R) o (axesAt X γ id) ⟨fun i => (A i).twist (e.degree (d i))⟩ ⟨fun i => (B i).twist (e.degree (d i))⟩ := by
  choose ι r using r
  choose ι' r' using r'
  choose N _ u v _ inj eq using fun i => (r i).exists_sum (r' i) (φ i) (mul i) (d := 0) (by simpa only [add_zero] using deg i)
  have key (j : ℤ) (l : 0 ≤ j) : ∃ η, o η ∧ ∀ i, ∀ g, g = j • (axesAt X γ id i).deg + e.degree (d i) →
      Class.dim (Rep.ker (u i)) g ≤ η i ∧ Class.dim (Rep.coker (u i)) g ≤ η i ∧ Class.dim (Rep.coker (v i)) g ≤ η i ∧ Class.dim (Rep.ker (v i)) g ≤ η i := by
    lift j to ℕ using l
    refine ⟨_, o.add (h j).1 (h j).2, fun i g q => ?_⟩
    obtain rfl : g = e.degree fun k => d i k + j * γ.un S i k := q.trans ((add_comm ..).trans (.trans (by rw [map_zsmul]; rfl) (map_add e.degree (d i) ((j : ℤ) • fun k => (γ.un S i k : ℤ))).symm))
    beta_reduce
    generalize (fun k => d i k + j * γ.un S i k) = g
    have k {κ κ' : Type} [Fintype κ] [Fintype κ'] (f : (κ → R ⊗[Qbar] S.Ring) →ₗ[R] κ' → R ⊗[Qbar] S.Ring) (h : ∀ v ∈ rows S R _ g, f v ∈ rows S R _ g) (V V' : Submodule R _) :
        rdim R ((rows S R _ g ⊓ V).map f) - rdim R ↥((rows S R _ g ⊓ V).map f ⊓ (rows S R _ g ⊓ V')) = exc (rows S R _ g ⊓ V) (V'.comap f) := by
      rw [← excess_map_eq_excess_comap, exc, ← inf_assoc, inf_of_le_left (b := rows S R κ' g) (by rintro _ ⟨v, m, rfl⟩; exact h v m.1)]
    rw [dim_ker, dim_ker, dim_coker, dim_coker, linearMapRealRank_of_injective (Rep.part_injective (inj i) _), ← Class.dim, dim_twist, (eq i g).1, (eq i g).2, ← map_add, add_zero, (r i).dim, (r' i).dim]
    have a := k _ (deg i g) (V i) (V' i)
    have b := k _ (deg' i g) (V' i) (V i)
    have := realModuleDim_sup_add_inf ((rows S R _ g ⊓ V i).map (φ i)) (rows S R _ g ⊓ V' i)
    have := realModuleDim_inf_ker_add_map (φ i) (rows S R _ g ⊓ V i)
    have := realModuleDim_inf_ker_add_map (ψ i) (rows S R _ g ⊓ V' i)
    have := realModuleDim_mono (inf_le_right (a := (rows S R _ g ⊓ V' i).map (ψ i)) (b := rows S R _ g ⊓ V i))
    and_intros <;> linarith [excess_nonneg₅.trans a.ge, excess_nonneg₅.trans b.ge, realModuleDim_nonneg (R := R) (M := ↥(rows S R _ g ⊓ V i ⊓ (φ i).ker)), realModuleDim_nonneg (R := R) (M := ↥(rows S R _ g ⊓ V' i ⊓ (ψ i).ker))]
  choose η a b using key
  have tw {M N : X.Rep R} (u : M ⟶ N) (d g) : Class.dim (Rep.ker (Rep.twistMap u d)) g = Class.dim (Rep.ker u) (g + d) ∧ Class.dim (Rep.coker (Rep.twistMap u d)) g = Class.dim (Rep.coker u) (g + d) :=
    ⟨dim_twist (Rep.ker u) d g, dim_twist (Rep.coker u) d g⟩
  rw [show (⟨fun i => (B i).twist (e.degree (d i))⟩ : Family X R ℕ) = ⟨fun i => ((B i).twist (e.degree 0)).twist (e.degree (d i))⟩ by congr 1; exact funext fun i => (twist_twist _ (by simp)).symm]
  exact .trans (B := ⟨fun i => (N i).twist (e.degree (d i))⟩)
    (.of (fun i => Rep.twistMap (u i) _) (fun j l => o.le (a j l) fun i => (tw ..).1.trans_le (b j l i _ rfl).1) fun j l => o.le (a j l) fun i => (tw ..).2.trans_le (b j l i _ rfl).2.1)
    (.symm (.of (fun i => Rep.twistMap (v i) _) (fun j l => o.le (a j l) fun i => (tw ..).1.trans_le (b j l i _ rfl).2.2.2) fun j l => o.le (a j l) fun i => (tw ..).2.trans_le (b j l i _ rfl).2.2.1))

theorem isCycle {W : Problem S F κ} {a} (h : γ.RegularFrom a W) : γ.IsCycle W := eventually_atTop.2 ⟨fun _ => a, h.2⟩

theorem has_smul [IsHard (lin R)] [AlgClosed R] {w v : ℕ → ℝ} {x : Λ X γ} (h : Has A w x) {c : ℝ} (p : 0 < c) (q : ∀ i, w i = v i * c) : Has A v (c • x) := by
  have k {o : Order ℕ} {f} : o.times w f → o.times v f := fun ⟨g, a, b⟩ => ⟨_, o.mul p.le a, fun i => (b i).trans_eq (by rw [q, mul_assoc])⟩
  exact ⟨fun i => pos_of_mul_pos_left (q i ▸ h.pos i) p.le, (k <| h.regular · ·), (k <| h.small · ·), fun {μ L} m => L.map_smul c x ▸ ((h.tendsto m).const_mul c).congr fun i => by rw [q]; field_simp⟩

end GaussianVarieties.Product
