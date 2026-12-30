import Gln.GaussianModel.SteinbergForms.Leaf.Montel.EdgeJetBounds
import Gln.GaussianModel.SteinbergForms.Leaf.Montel.StableReadings

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open Filling (Divisor)
open scoped NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K (m + 1) Γ G) (v : Vertex m) {A : Annulus} {μ : ℝ} {W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))}
  {D : Divisor (m + 1)} {Y : Set (Pt (m + 1))}

theorem frequently_jets (two : 2 ≤ m) {V : Finset Rim} (a : (V : Set Rim).Pairwise Rim.Apart) {d : Side → ℝ} (p : ∀ k, 0 < d k) :
    ∃ᶠ X in L.long v V, ∀ T : Set Site, T.Countable → L.sites ⊆ T → (T \ L.sites).Infinite → ∃ π, Nonempty (X.Jets d T 1 π) := by
  obtain ⟨κ, o, h⟩ := L.exists_listing two
  obtain ⟨_, -, h⟩ := h v V a _ le_rfl L.isOpen_window L.nonempty_window
  obtain ⟨C, q, big⟩ := ((eventually_gt_atTop 0).and (V.eventually_all.2 fun c _ => eventually_gt_atTop (κ * c.volume m d))).exists
  refine ((h _ univ_mem 1 one_pos).and_eventually (eventually_share (inv_pos.2 q))).mono fun X ⟨⟨e, _⟩, s⟩ T c l i => ?_
  have pos (j) : 0 < (X.rim j).volume m d := mul_pos (pow_pos (mul_pos (p _) (p _)) _) (p _)
  have small (j) : X.unit * X.share (X.leaves j) * (X.rim j).volume m d < 1 := by
    have := pos j
    grw [e, mul_right_comm, (s j).2, mul_inv_lt_iff₀ q, one_mul]; exact big _ (X.node j).1.2
  choose π _ proj r using fun j => Bop.exists_proj_rank (K := K) countable_empty (mul_nonneg (mul_nonneg (e ▸ o.le) (s j).1) (pos j).le) (small j).le
  obtain ⟨S, U, u, j, k⟩ := i.exists_union_disjoint_cardinal_eq_of_infinite
  have f : S.Infinite ↔ U.Infinite := by simp only [← infinite_coe_iff, Cardinal.infinite_iff, k]
  rw [← u, infinite_union, f, or_self] at i
  obtain ⟨g, -, on⟩ := Filling.Cells.exists_perm_on π countable_empty (empty_subset S) (by simpa using f.2 i)
  have le : L.sites ∪ S ⊆ T := union_subset l fun _ m => (u.le (.inl m)).1
  exact ⟨fun j => g • π j, Classical.nonempty_pi.2 fun x => X.nonempty_jet p x 1 (X.measurable x) (X.leaves_subset x) (c.mono le) subset_union_left le
    (i.mono fun x m => by have := u.le (.inr m); grind) .one ((proj x).perm g) (by simp) ((on x).mono subset_union_right) (by simp [r]) (small x)⟩

theorem montel (two : 2 ≤ m) (p : 0 < μ) (d : HasPoles W D) (n : 0 ≤ D.deg) (h : A.Inner μ W Y) (θ : ℝ) : ∃ (k : ℕ) (Y' : _) (θ' : ℝ), A.Inner 0 W Y' ∧ 0 ≤ θ' ∧
    ∀ T : Set Site, T.Countable → L.sites ⊆ T → (T \ L.sites).Infinite → ∃ r : Fin k → L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K,
      (∀ i (c : Bop K) φ, c.On Tᶜ → r i (L.left c φ) = c * r i φ) ∧ ∀ S : L.Fun, S.IsSection Y' θ' → S.IsBoundedByPow univ Y' (v.bound D 0) →
        (∀ i, Deep 0 (r i S)) ∧ ((∀ i, Deep θ' (r i S)) → S.IsBoundedByPow univ Y fun _ => pw θ) := by
  obtain rfl | ⟨z, i⟩ := Y.eq_empty_or_nonempty; · exact ⟨0, ∅, 0, Grids.inner_empty, by simp [Fun.IsBoundedByPow.empty]⟩
  obtain ⟨⟨b, c, o, l⟩, ν, p, le⟩ := And.intro h (exists_rat_btwn (half_pos p))
  have w (x) (m : x ∈ W) : x.2 ≠ 0 := fun e => o.not_ge (by simpa only [e, Grids.wall_zero] using (l i).2 x m)
  obtain ⟨_, q, up⟩ := Grids.above_bound v (A := A) (D := -D) (β := 0) ⟨d.1, by simpa only [Finsupp.support_neg] using d.2⟩ o
  obtain ⟨t, rfl⟩ := Narrow.exists_negPower_eq q
  obtain ⟨V, apart, holds, h⟩ := L.exists_edges two A p
  obtain ⟨e, pos, h⟩ := h v W D d n (θ + t + 1)
  obtain ⟨a, a0, zone⟩ := (V.eventually_all.2 fun c i => Grids.margin_zone v (holds c i) p w).exists_gt
  obtain ⟨H, eq⟩ := eventually_bound (L := L) (v := v) (V := V) D 0
  obtain ⟨X, jets, h, eq, zone⟩ := ((L.frequently_jets v two apart pos).and_eventually ((h 1 one_pos).and (eq.and
    (eventually_generic (p := fun _ z => z ∈ A.zone 0 W a) fun c i => Grids.generic_le (zone c i))))).exists
  obtain ⟨Y', θ', y, h⟩ := h Y ⟨b, c, o, l.trans (A.zone_mono (by linarith) le_rfl)⟩
  let E := Fintype.equivFin X.J
  refine ⟨Fintype.card X.J, _, 0 ⊔ θ' ⊔ (θ + t + 1), Grids.inner_union y (Grids.inner_iUnion fun j => ⟨(X.affinoid j).1, a, a0, zone j⟩), by simp, fun T c s i => ?_⟩
  obtain ⟨π, ⟨R⟩⟩ := jets T c s i
  let ρ (j) : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := .mulLeft _ (Bop.power K (H (X.rim j)))⁻¹.1 ∘ₗ (R j).read
  refine ⟨ρ ∘ E.symm, ?_⟩
  simp only [E.surjective.forall, Function.comp_apply, E.symm_apply_apply]
  simp only [ρ, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  refine ⟨fun j c φ o => ?_, fun S f g => ⟨fun j => (Deep.power_inv _).mul (Narrow.deep_iff.2 ((R j).le (g.mono (by simp)
    (fun _ i => .inr (mem_iUnion_of_mem j i.1)) fun z i => (eq j z i.1).le))) (by simp), fun r => ?_⟩⟩
  · rw [(R j).read_left _ o]; exact (Commute.units_inv_left (congrFun (Filling.power_comm₂ _ fun _ : Unit => c) ())).left_comm _
  refine (h R S (f.mono subset_union_left (by simp)) (g.mono (by simp) subset_union_left (by simp)) fun j => ?_).mono (by simp) le_rfl fun z i => ?_
  · rw [eq j _ (X.point_mem j).2, ← pw_add, ← Narrow.deep_iff]
    simpa using (Deep.power (H (X.rim j))).mul (r j) (show θ + t + 1 + H (X.rim j) ≤ _ by simp [add_comm (H _)])
  · grw [add_sub_cancel_right, pw_add, up z (A.zone_mono (by linarith) le_rfl (l i)), mul_assoc]
    refine mul_le_of_le_one_right' ?_
    simpa [Vertex.bound, Finsupp.prod, NNReal.rpow_neg] using inv_mul_le_one (a := v.bound D 0 z)

theorem exists_extension (two : 2 ≤ m) (p : 0 < μ) (d : HasPoles W D) (n : 0 ≤ D.deg) (h : A.Inner μ W Y) (θ : ℝ) {ε : ℝ} (q : 0 < ε) :
    ∃ Y' θ', A.Inner 0 W Y' ∧ ∀ S : L.Fun, S.IsSection Y' θ' → S.IsBoundedByPow univ Y' (v.bound D 0) → ∀ Y'', A.Inner 0 W Y'' → ∀ θ'', ∃ (x : Bop K) (S' : L.Fun),
      Shrinks x ε ∧ S'.IsSection Y'' θ'' ∧ S'.IsBoundedByPow univ Y'' (v.bound D 0) ∧ (S' - op x • S).IsBoundedByPow univ Y fun _ => pw θ := by
  obtain ⟨k, U, t, u, -, h⟩ := L.montel v two p d n h θ
  obtain ⟨T, c, i, j⟩ := Filling.Stage.exists_room L.countable
  obtain ⟨r, -, h⟩ := h _ (L.countable.union c) subset_union_left (i.mono (by grind))
  let P (U t) : AddSubgroup L.Fun := .ofSub {S | S.IsSection U t ∧ S.IsBoundedByPow univ U (v.bound D 0)} ⟨0, .zero, .zero⟩ fun _ a _ b =>
    sub_eq_add_neg (G := L.Fun) .. ▸ ⟨a.1.sub b.1, a.2.sub b.2⟩
  have anti {U V s t} (a : U ⊆ V) (b : s ≤ t) : P V t ≤ P U s := fun _ h => ⟨h.1.mono a b, h.2.mono (by simp) a (by simp)⟩
  have mul {U t S} {x : Bop K} (h : S ∈ P U t) (l : ‖x‖₊ ≤ 1) : op x • S ∈ P U t :=
    ⟨h.1.smul (by simpa), (h.2.smul x).mono (by simp) le_rfl fun _ _ => mul_le_of_le_one_left' l⟩
  let α := {a : _ × ℝ // A.Inner 0 W a.1 ∧ P a.1 a.2 ≤ P U t}
  have : Nonempty α := ⟨(U, t), u, le_rfl⟩
  obtain ⟨⟨⟨V, s⟩, i, l⟩, k⟩ := Montel.exists_stable r (fun a : α => P a.1.1 a.1.2) (fun a S m => (h S (a.2.2 m).1 (a.2.2 m).2).1) t q
  refine ⟨V, s, i, fun S a b V' j s' => ?_⟩
  have le : P (V ∪ V') (s ⊔ s') ≤ P V s := anti le_sup_left le_sup_left
  obtain ⟨J, _, F, f, k⟩ := k ⟨(_, _), Grids.inner_union i j, le.trans l⟩ le
  obtain ⟨x, y, o, e, k⟩ := k S ⟨a, b⟩
  replace f := sum_mem (t := .univ) fun j _ => mul (f j) (e j)
  have g := l (sub_mem (mul (S := S) ⟨a, b⟩ o.1) (le f))
  exact ⟨x, _, o, (anti le_sup_right le_sup_right f).imp_right (⟨·, by simpa using ((h _ g.1 g.2).2 k).neg⟩)⟩

end SteinbergForms.Leaf.Setting
